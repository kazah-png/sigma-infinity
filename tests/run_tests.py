#!/usr/bin/env python3
"""Test harness for the Sigma Infinity Agda development.

Three layers are exercised:

1.  Type checking of every module (through `Everything.agda`) and of the
    ground-test module `Sigma/Tests/Runnable.agda`, whose `refl` proofs are
    executed by the type checker itself.
2.  Evaluation: a list of closed expressions is normalised by the Agda
    type checker (via the interaction protocol, since no GHC backend is
    assumed) and compared against an expected shape.
3.  Reporting.

No result is invented: every check is a subprocess run whose output is
parsed, and the exit status of the script reflects the outcome.
"""
import argparse
import os
import subprocess
import sys

try:                                            # keep unicode output readable
    sys.stdout.reconfigure(encoding="utf-8", errors="replace")
except Exception:                               # pragma: no cover
    pass

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def default_agda():
    env = os.environ.get("AGDA")
    if env:
        return env
    for cand in ("agda/agda.exe", "agda/agda"):
        path = os.path.join(ROOT, ".toolchain", *cand.split("/"))
        if os.path.exists(path):
            return path
    return "agda"
NORMAL_FORM = '*Normal Form*'

# (module, expression, [substrings that must occur in the normal form])
EVALUATIONS = [
    ("Sigma/Examples/UnaryIncrement.agda", "R.run 4 (scan , inp 2)",
     ["halt", "mrk ∷ mrk ∷ mrk ∷ []"]),
    ("Sigma/Examples/UnaryIncrement.agda", "R.run 5 (scan , inp 2)",
     ["nothing"]),
    ("Sigma/Examples/Erase.agda", "R.run 4 (scan , inp 2)",
     ["halt", "bnk ∷ bnk ∷ bnk ∷ []"]),
    ("Sigma/Examples/Spinner.agda", "R.run 1000 (spin , mkTape [] bnk [])",
     ["just", "spin"]),
    ("Sigma/Ordinals/OmegaSquared.agda", "1ᵒ +ᵒ ωᵒ", ["1"]),
    ("Sigma/Ordinals/OmegaSquared.agda", "ωᵒ +ᵒ 1ᵒ", ["1"]),
    ("Sigma/Ordinals/Finite.agda", "2 +ᵒ 3", ["5"]),
    ("Sigma/Computability/Accelerating.agda", "duration discrete 7", ["fin 7"]),
    ("Sigma/Tests/Runnable.agda", "ORI.run 5 (EmbInc.injᶜ (U.scan , U.inp 2))",
     ["nothing"]),
    ("Sigma/Tests/Runnable.agda",
     "USp.space (mkTape (mrk ∷ []) mrk (end ∷ []))", ["3"]),
    ("Sigma/Examples/RightWalker.agda", "R.run 3 start",
     ["walk", "bnk ∷ bnk ∷ bnk ∷ []"]),
    ("Sigma/Ordinals/Multiples.agda", "(0 , 3) *ⁿ 4", ["0 , 12"]),
    ("Sigma/Ordinals/Multiples.agda",
     "division-components (*ⁿ-divide-infinite 1 5 (4 , 1))",
     ["1 , 2 , 1"]),
    ("Sigma/Ordinals/Multiples.agda",
     "division-components (*ⁿ-divide-infinite 1 5 (4 , 9))",
     ["2 , 0 , 4"]),
    ("Sigma/Ordinals/Multiples.agda",
     "division-components (*ⁿ-divide-finite 96 12345)",
     ["127 , 0 , 26"]),
    ("Sigma/Ordinals/Multiples.agda",
     "finite-division-components (0 , 7) (0 , 48)",
     ["just", "6 , 0 , 6"]),
    ("Sigma/Ordinals/Multiples.agda",
     "finite-division-components (0 , 7) (1 , 0)",
     ["nothing"]),
    ("Sigma/Tests/Runnable.agda",
     "Mul.division-components (proj₁ from-bounds-finite)",
     ["6 , 0 , 6"]),
    ("Sigma/Tests/Runnable.agda",
     "Mul.division-components (proj₁ from-bounds-previous)",
     ["1 , 2 , 1"]),
    ("Sigma/Tests/Runnable.agda",
     "division-order-branch (Mul.*ⁿ-division-lex-reflect division-previous-start (proj₁ from-bounds-previous) test-div-lex-same-block)",
     ["false"]),
    ("Sigma/Tests/Runnable.agda",
     "division-order-branch (Mul.*ⁿ-division-lex-reflect (proj₁ from-bounds-previous) division-boundary test-div-lex-next-block)",
     ["true"]),
    ("Sigma/Tests/Runnable.agda", "Mul.division-components shifted-finite",
     ["9 , 0 , 6"]),
    ("Sigma/Tests/Runnable.agda", "Mul.division-components shifted-infinite",
     ["4 , 2 , 1"]),
    ("Sigma/Tests/Runnable.agda", "Mul.division-components unshifted-infinite",
     ["1 , 2 , 1"]),
    ("Sigma/Tests/Runnable.agda", "Mul.division-components appended-finite",
     ["8 , 0 , 0"]),
    ("Sigma/Tests/Runnable.agda", "Mul.division-components appended-infinite",
     ["2 , 1 , 3"]),
    ("Sigma/Tests/Runnable.agda", "Mul.division-components unappended-infinite",
     ["1 , 1 , 3"]),
    ("Sigma/Examples/QueryMachine.agda", "R.run always-yes 2 (ask , input)",
     ["stop", "mrk ∷ mrk ∷ []", "mrk"]),
    # The data behind the README figures (`scripts/gen-figures.py` reads the
    # same terms): pin the numbers here so the figures cannot drift either.
    ("Sigma/Tests/Traces.agda", "walker-spaces", ["1", "2", "3", "4", "5", "6", "7", "8", "9"]),
    ("Sigma/Tests/Traces.agda", "ordinals", ["1", "0", "1", "1", "2", "0", "1", "0"]),
    ("Sigma/Tests/Traces.agda", "multiples", ["3", "0", "0", "3", "6", "5", "0", "12"]),
]


def run_agda_check(agda, flags, module):
    cmd = [agda] + flags + [module]
    proc = subprocess.run(cmd, cwd=ROOT, capture_output=True)
    out = (proc.stdout + proc.stderr).decode("utf-8", "replace")
    ok = proc.returncode == 0 and "error:" not in out
    return ok, out


def evaluate(agda, libs, module, expression):
    """Normalise `expression` in `module` using Agda's interaction protocol."""
    cmd = [agda, "--interaction", "--library-file=" + libs, "-l", "sigma-infinity"]
    proc = subprocess.Popen(cmd, cwd=os.path.join(ROOT, "agda"),
                            stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT)
    script = "\n".join([
        'IOTCM "%s" NonInteractive Indirect (Cmd_load "%s" [])' % (module, module),
        'IOTCM "%s" NonInteractive Indirect (Cmd_compute_toplevel DefaultCompute "%s")'
        % (module, expression),
    ]) + "\n"
    raw = proc.communicate(script.encode("utf-8"))[0].decode("utf-8", "replace")
    marker = NORMAL_FORM + '" "'
    i = raw.find(marker)
    if i < 0:
        return None, raw
    start = i + len(marker)
    end = raw.find('" nil', start)
    return raw[start:end], raw


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--agda", default=default_agda())
    ap.add_argument("--libs", default=os.environ.get(
        "SIGMA_LIBRARIES", os.path.join(ROOT, ".build", "libraries")))
    ap.add_argument("--no-typecheck", action="store_true",
                    help="skip step 1 (useful when iterating)")
    args = ap.parse_args()

    flags = ["--library-file=" + args.libs, "-l", "sigma-infinity",
             "--warning=noUnsupportedIndexedMatch"]
    failures = []

    if not args.no_typecheck:
        for module in ["agda/Everything.agda", "agda/Sigma/Tests/Runnable.agda"]:
            print("== typecheck:", module)
            ok, out = run_agda_check(args.agda, flags, module)
            print("   " + ("OK" if ok else "FAILED"))
            if not ok:
                failures.append(module)
                print(out[-4000:])

    print("== evaluation")
    for module, expression, expected in EVALUATIONS:
        nf, raw = evaluate(args.agda, args.libs, module, expression)
        if nf is None:
            print("   FAILED (no normal form): %s :: %s" % (module, expression))
            failures.append(expression)
            print(raw[-1500:])
            continue
        missing = [e for e in expected if e not in nf]
        status = "OK  " if not missing else "FAIL"
        print("   %s %-34s %-34s => %s" % (status, os.path.basename(module), expression, nf[:150]))
        if missing:
            print("        missing:", missing)
            failures.append(expression)

    print()
    if failures:
        print("FAILED %d check(s): %s" % (len(failures), failures))
        return 1
    print("All checks passed.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
