# Examples

The runnable examples are Agda modules, because an example that is not
type checked is not an example:

| Machine | Module | What is shown |
| --- | --- | --- |
| Unary increment | `agda/Sigma/Examples/UnaryIncrement.agda` | `inc-spec` (correct for **all** input lengths), `inc-halts` (explicit halting bound), `inc-spec-gen` (the generalised statement over the visited prefix) |
| Parity (decider with memory) | `agda/Sigma/Examples/ParityTest.agda` | `parity-verdict`, `accepts-even`, `rejects-odd` |
| Mark ends (four symbols) | `agda/Sigma/Examples/MarkEnds.agda` | `mark-one`, `mark-many`; writes where it does not read |
| Round trip | `agda/Sigma/Examples/RoundTrip.agda` | `forward` + `back` composed with `run-add`; out and back in one run |
| Rewind (moves left) | `agda/Sigma/Examples/Rewind.agda` | `rewind-marks`, `copy-spec`; the only example that uses `moveL` |
| Unary addition | `agda/Sigma/Examples/UnaryAdd.agda` | `sum-from` (any mark/blank word), one ground test for `2 + 3` |
| Erase | `agda/Sigma/Examples/Erase.agda` | `erase-spec` (correct for **all** input lengths), `erase-halts`; the same scan/rewrite/stop pattern with a real write |
| Spinner | `agda/Sigma/Examples/Spinner.agda` | `spin-run` (the configuration never changes), `spin-diverges`, `spin-¬halts` (non-termination for all bounds) |
| Ground tests | `agda/Sigma/Tests/Runnable.agda` | eight `refl`-checked evaluations of the step function |
| Ordinals | `agda/Sigma/Ordinals/OmegaSquared.agda` | `1 + ω = ω`, `ω + 1 ≠ ω`, cofinal fundamental sequences |

## Evaluating an expression by hand

With the toolchain installed (`scripts/bootstrap.sh`), from the repository
root:

```bash
source scripts/env.sh
cd agda
"$AGDA" --interaction --library-file="$SIGMA_LIBRARIES" -l sigma-infinity
```

then send, on stdin:

```
IOTCM "Sigma/Examples/UnaryIncrement.agda" NonInteractive Indirect (Cmd_load "Sigma/Examples/UnaryIncrement.agda" [])
IOTCM "Sigma/Examples/UnaryIncrement.agda" NonInteractive Indirect (Cmd_compute_toplevel DefaultCompute "R.run 4 (scan , inp 2)")
```

`tests/run_tests.py` does exactly this and parses the `*Normal Form*`
answers.

## Writing a new example machine

1. Pick (or define) an alphabet in `Sigma/Examples/Alphabets.agda`.
2. Define a `Sigma.Machines.Classical.TM` record: states, a decidable
   `halt?`, and `δ`.
3. State a specification and prove it.  Prefer a theorem quantified over
   all inputs (`inc-spec`) to a single `refl` on a fixed input.
4. If the machine is meant to diverge, prove `Diverges` and derive
   `¬ Halts` via `halts-¬diverges` — do not leave it at a bounded
   observation.
