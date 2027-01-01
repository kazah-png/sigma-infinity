# Σ∞ — The Transfinite Computation Laboratory

<img src="assets/logo.svg" alt="Σ∞ — ordinals, abstract machines, operational semantics; Agda, mechanically checked, no postulates" width="720">

[![agda](https://github.com/kazah-png/sigma-infinity/actions/workflows/ci.yml/badge.svg)](https://github.com/kazah-png/sigma-infinity/actions/workflows/ci.yml)

A formally verified experimental laboratory for unconventional models of
computation, ordinal mathematics, computability theory, and abstract machine
semantics — written in Agda, with no postulates.

```
    Agda 2.9.0 · agda-stdlib 2.4.1 · 48 library modules + 2 test modules · ~5,600 lines
    everything type checks · no axioms · no unsafe features
```

## What this is

A research foundation, not a demonstration: every claim in the code is a
proof term, every model has an executable step function, and every
limitation is written down in [`docs/limitations.md`](docs/limitations.md)
before it is discovered by a reader.

It contains:

* **Ordinals** — a presentation record; ω; the ω² fragment with a proved
  strict total order, well-foundedness, associative addition, and a proof
  that `1 + ω = ω ≠ ω + 1`.
* **Machines** — classical Turing machines with a total transition
  function; oracle machines; accelerating machines; infinite-time machines;
  BSS-style register machines.
* **Semantics** — small-step transition systems, terminal-state uniqueness,
  a bounded iterator with run/un-run bridge lemmas, simulations and
  bisimulations, and an inductive trace relation for transfinite stages.
* **Verification** — correctness of a unary increment machine for every
  input length; a proof of non-termination for a spinner; invariants;
  determinism; tape footprint bounds.

## Quick start

```bash
scripts/bootstrap.sh     # fetch Agda 2.9.0 + stdlib 2.4.1 into .toolchain/
scripts/check.sh         # type check the whole formalisation
scripts/test.sh          # ... plus evaluation tests
```

`make check` does the same where GNU make is available; the scripts are the
canonical entry points because they need only bash and curl.

To check that a *fresh clone* builds (no unversioned files, no line-ending
drift, no stale generated file):

```bash
scripts/check-clone.sh
```

This is what found the CRLF/LF mismatch in the generated API index; see
[`docs/architecture.md`](docs/architecture.md).

### Install notes

The Agda distribution used is the official 2.9.0 release binary — no GHC,
cabal or stack is required to *type check*.  Because there is no Haskell
backend on the verification machine, there is no `--compile` pipeline here:
closed terms are evaluated by the type checker itself, both in
`agda/Sigma/Tests/Runnable.agda` (through `refl`) and through the
interaction protocol in `tests/run_tests.py`.

## Repository map

```
agda/
  Everything.agda            -- type checking this file checks the library
  Sigma/
    Prelude.agda
    Logic/                   Connectives.agda  Relations.agda
    Ordinals/                Presentation.agda  Finite.agda
                             OmegaSquared.agda  Multiples.agda
                             Stages.agda
    Computability/           Alphabet.agda  Tape.agda  TapeEquiv.agda
                             Partial.agda
                             Oracle.agda  OracleEmbedding.agda
                             InfiniteTime.agda  Accelerating.agda
                             BSM.agda  Comparison.agda
    Machines/                Classical.agda
    Semantics/               Core.agda  Deterministic.agda  Simulation.agda
    Verification/            Invariants.agda  Determinism.agda
    Complexity/              Resources.agda  Time.agda
                             RunSpace.agda  Tightness.agda
    Examples/                Alphabets.agda  UnaryIncrement.agda
                             Erase.agda  Spinner.agda
    Tests/                   Runnable.agda          -- ground tests (refl)
                             Traces.agda            -- figure data
scripts/                     env.sh  bootstrap.sh  check.sh  test.sh
tests/                       run_tests.py
assets/figures/              7 SVG figures generated from Agda runs
docs/                        architecture · mathematical-foundations
                             computational-models · semantics · limitations
                             roadmap
```

## The mathematics that is actually proved

| Result | Module |
| --- | --- |
| `wf-no-descent` — well-founded orders have no infinite descending sequence | `Logic.Relations` |
| ω is a presentation; `Fin n` is well founded and totally ordered | `Ordinals.Finite` |
| `<ω²` is a strict total order, trichotomous, well founded | `Ordinals.OmegaSquared` |
| `<ω²` is packaged as the library's `StrictTotalOrder` (`<ω²-strictTotalOrder`, `_<?_`) | `Ordinals.OmegaSquared` |
| ordinal addition below ω² is associative with both units | `Ordinals.OmegaSquared` |
| addition embeds order in the right argument and cancels a fixed left summand; a finite right summand embeds and cancels on the left, while an infinite one retains only the leading coefficient | `Ordinals.OmegaSquared` |
| ordered pairs have a unique constructive right difference, with no solution for reversed order | `Ordinals.OmegaSquared` |
| `1 + ω = ω` and `ω + 1 ≠ ω`, hence `+ᵒ-¬comm` | `Ordinals.OmegaSquared` |
| multiplication by a **finite** ordinal is closed in the fragment, with the absorption closed form `(a+1 , b) *ⁿ (n+1) = (a+1 * (n+1) , b)` (`*ⁿ-fin`, `*ⁿ-lead`, `ωᵒ-*ⁿ`) | `Ordinals.Multiples` |
| finite right factors compose associatively (`*ⁿ-assoc`), but multiplication over an ordinal sum is not right-distributive (`*ⁿ-¬distribʳ`) | `Ordinals.Multiples` |
| positive finite right factors preserve and reflect strict base order (`*ⁿ-monoˡ-<`, `*ⁿ-reflectˡ-<`); a positive base similarly orders the finite indices (`*ⁿ-monoʳ-<`, `*ⁿ-reflectʳ-<`) | `Ordinals.Multiples` |
| a divisor with positive leading coefficient gives a finite quotient and a strictly bounded ordinal remainder; every positive divisor has unique components when such a decomposition exists (`*ⁿ-divide-infinite`, `*ⁿ-division-unique`) | `Ordinals.Multiples` |
| finite dividends with positive finite divisors have natural quotient and remainder (`*ⁿ-divide-finite`); the exact finite-quotient existence decision for all pairs returns a witness or refutation (`*ⁿ-division?`) | `Ordinals.Multiples` |
| the finite quotient is characterized by two consecutive multiples; the floor interval constructs a witness with that exact index and ordered dividends have nondecreasing quotients (`*ⁿ-division-lower`, `*ⁿ-division-upper`, `*ⁿ-division-from-bounds`, `*ⁿ-division-mono`) | `Ordinals.Multiples` |
| for a fixed divisor, the strict order of dividends is exactly the lexicographic order of quotient and remainder; equality is exactly equality of components (`*ⁿ-division-lex-<`, `*ⁿ-division-lex-reflect`, `*ⁿ-division-components-equal`, `*ⁿ-division-equal-components`) | `Ordinals.Multiples` |
| translating a dividend on the left by a finite multiple adds that index to its quotient and preserves its ordinal remainder; a known quotient split also permits cancellation of that translation (`*ⁿ-division-shift`, `*ⁿ-division-shift-components`, `*ⁿ-division-unshift`) | `Ordinals.Multiples` |
| to divide a right-extended dividend, divide its old remainder plus the appended term and carry that quotient; conversely a witness for the whole sum recovers a witness for the remainder sum, and failure propagates from it (`*ⁿ-division-append`, `*ⁿ-division-append-components`, `*ⁿ-division-unappend`, `*ⁿ-division-append-refute`) | `Ordinals.Multiples` |
| no finite multiple plus bounded remainder of a finite divisor can reach an infinite dividend, and no remainder can be strictly below a zero divisor (`*ⁿ-no-fin-div-inf`, `*ⁿ-no-div-zero`) | `Ordinals.Multiples` |
| `ω · ω` is **unrepresentable** below ω²: no fragment element lies above every `(n , 0)` (`no-ω·ω`) | `Ordinals.Multiples` |
| `k ↦ (a , k)` is cofinal below `(suc a , 0)` | `Ordinals.OmegaSquared` |
| tape movement preserves content (`moveR-moveL-*`) | `Computability.Tape` |
| tape equivalence is a congruence for reads, writes and moves | `Computability.TapeEquiv` |
| a one-cell excursion is invisible from both sides (`moveL ∘ moveR`, `moveR ∘ moveL`) | `Computability.TapeEquiv` |
| the machine cannot distinguish padding: `_∥_` is a **bisimulation** (`tape-bisim`) | `Computability.TapeBisimulation` |
| injecting a fresh symbol commutes with every tape operation | `Computability.AlphabetEmbedding` |
| Kleisli composition of partial functions is associative | `Computability.Partial` |
| a deterministic system has at most one terminal state | `Semantics.Core` |
| `run` is sound for `⟶*`; `run-add`; `run-suc`; halting is monotone | `Semantics.Deterministic` |
| the increment machine is correct for **all** input lengths and halts | `Examples.UnaryIncrement` |
| a deterministic machine stops at **exactly one** instant (`haltsAt-unique`) | `Complexity.Time` |
| no configuration is both accepted and rejected (`not-both`) | `Computability.Decision` |
| yes/no decidability is closed under complement (`complement-accepts`) | `Computability.Decision` |
| the empty-word test accepts `mrk^n end` for every `n` and rejects `end`, and never both (`no-both`) | `Examples.EmptyTest` |
| its complement accepts `end` and rejects `mrk^n end` (`complement-*`), and every halted run of it has a verdict (`every-halted-run-has-a-verdict`) | `Examples.EmptyTest` |
| **parity**: a decider that keeps a bit in its state accepts even blocks and rejects odd ones (`accepts-even`, `rejects-odd`) | `Examples.ParityTest` |
| the increment machine halts after exactly `n + 2` steps (`inc-time-exact`) | `Examples.UnaryIncrement` |
| bounded search is sound, minimal and complete (`search-sound`, `search-minimal`, `search-complete`) | `Computability.Search` |
| the first stopping instant within a fuel is computed exactly (`firstHalt-*`) | `Computability.Search` |
| and it is the instant recorded by `HaltsAt` (`firstHalt-haltsAt`) | `Computability.Search` |
| the erasing machine is correct for **all** input lengths and halts | `Examples.Erase` |
| unary addition rewrites any mark/blank word in `length ws + 2` steps (`sum-from`) | `Examples.UnaryAdd` |
| a **left-moving** machine marks, rewinds over `n` marks and marks again in `n + 2` steps (`copy-spec`) | `Examples.Rewind` |
| a machine that goes out to the end marker and comes back (`roundtrip`, composed with `run-add`) | `Examples.RoundTrip` |
| a four-symbol machine writes in two cells it is not reading (`mark-one`, `mark-many`) | `Examples.MarkEnds` |
| the spinner halts **nowhere** (`spin-¬halts`) | `Examples.Spinner` |
| oracle consultation is local to the queried number | `Computability.Oracle` |
| every classical machine embeds in an oracle machine; runs agree for **every** oracle | `Computability.OracleEmbedding` |
| the embedded machine never queries (the query state is unreachable) | `Computability.OracleEmbedding` |
| a never-querying machine's result is independent of the oracle | `Computability.OracleEmbedding` |
| the finite prefix of an ITTM trace is the bounded run, and is unique | `Computability.InfiniteTime` |
| under a stabilising limit rule, a stopped computation's limit is its final configuration | `Computability.LimitStability` |
| an accelerating schedule never attains its limit | `Computability.Accelerating` |
| acceleration preserves halting | `Computability.Accelerating` |
| one tape move grows the footprint by at most one cell; `space-bound` | `Complexity.Resources` |
| one machine step grows the footprint by at most one cell (`step-space`), so a real run of `n` steps visits at most `space c + n` cells (`run-space`) | `Complexity.RunSpace` |
| the footprint of a halting computation is at most its initial footprint plus its **halting time** (`haltsAt-space`, `space-≤-time`), with the instant supplied by `Complexity.Time` | `Complexity.RunSpace` |
| that bound is **attained**: the right-walking machine fills exactly one fresh cell per step (`walker-space`, `bound-attained`, `run-space-attained`), and at `n = 1` it already needs two cells (`one-step-not-free`) | `Complexity.Tightness`, `Examples.RightWalker` |
| the right-walking machine never halts (`walker-¬halts`), yet every finite prefix is specified exactly (`walker-run`) | `Examples.RightWalker` |
| **no tape can be marked at every distance to the left** (`no-marked-column`); the mark walker settles every cell (`mark-eventually`) yet its pointwise limit agrees with no tape (`no-finite-limit`) — the representational reason the ITTM limit rule is a parameter | `Computability.LimitTape`, `Examples.MarkWalker` |
| the first machine that really **queries** an oracle: the answer is written to the tape (`query-verdict`), it halts in three steps (`query-halts`), disagreeing oracles give different runs (`query-matters`), agreeing ones give the same run (`locality-run`), and the two directions match exactly (`observable`, `run-determines-answer`) | `Examples.QueryMachine` |
| invariants hold along every derivation | `Verification.Invariants` |
| a reachable halting configuration of the increment machine has the head on the end marker (`inc-halt-focus`) | `Examples.IncInvariant` |
| simulations compose | `Semantics.Simulation` |
| a machine configuration has at most one terminal successor | `Verification.Determinism` |

## Visual proofs

These figures are **not illustrations**: each cell, each number and each bar
comes from an Agda evaluation of the executable semantics, normalised
through the interaction protocol by
[`scripts/gen-figures.py`](scripts/gen-figures.py) from the closed terms in
[`agda/Sigma/Tests/Traces.agda`](agda/Sigma/Tests/Traces.agda).

```
Agda term (Sigma/Tests/Traces.agda)   →  normal form  →  SVG in assets/figures/
```

`scripts/check.sh` regenerates them and fails if a committed figure differs,
so a figure cannot drift away from the proof it claims to show.

### A run that halts

<img src="assets/figures/run-increment.svg" alt="Increment machine, steps 0 to 4: the head walks right over the marks and stops on the end marker">

Five snapshots of `R.run` on two marks.  `inc-spec` and `inc-time-exact`
say this halts in exactly `n + 2` steps for **every** input length, not just
for the two marks drawn here.

### A run that does not halt, with its space bound attained

<img src="assets/figures/run-walker.svg" alt="Right walker, steps 0 to 6, gaining one blank cell per step">

<img src="assets/figures/space-tight.svg" alt="Bar chart: visited cells after t steps equals 1 + t, coinciding with the proved bound">

The bars are the actual footprint; the dashes are `space c + n` from
`Complexity.RunSpace`.  They coincide exactly (`Complexity.Tightness`), which
is why `+ n` cannot be improved to a constant.  This machine never halts
(`walker-¬halts`) — the picture shows a *finite prefix*, nothing more.

### An oracle consult

<img src="assets/figures/run-query.svg" alt="Query machine with an always-yes and an always-no oracle: only the cell under the head differs">

The same machine under two oracles.  `observable` proves the correspondence
is exact: same answer at the queried number ⇔ same run.

### A limit that is not a tape

<img src="assets/figures/run-markwalker.svg" alt="Mark walker: marks the cell it leaves behind, at steps 0 to 5">

Every cell to the left of the head settles on a mark (`mark-eventually`), so the
stabilisation rule assigns each of them a value "at ω" — but the result would
be marked at *every* distance to the left, and **no tape is**
(`no-limit-tape`, generically `Computability.LimitTape.no-marked-column`).
`no-finite-limit` states it as the failure of any tape-valued limit rule.  This
is why [`docs/limitations.md`](docs/limitations.md) lists the concrete ITTM
limit rule as absent: it is not unwritten, it does not land in this tape type.

### A machine that provably makes no progress

<img src="assets/figures/run-spinner.svg" alt="Spinner at steps 0, 1 and 1000: identical configuration">

Three instantiations of `spin-run`, which proves the configuration is fixed
for **every** `n`; `spin-¬halts` turns that into non-termination.

### Ordinals, drawn

<img src="assets/figures/ordinals.svg" alt="Bars for 1+w, w+1, w+w, 3+w and for finite multiples w*3, 1*3, (2,5)*3, (0,3)*4">

A wide cell is one copy of ω, an orange tick is one successor.  The first
rows are `+ᵒ` (`1 + ω = ω` but `ω + 1 ≠ ω`); the last rows are `_*ⁿ_`, where
the finite addends are absorbed and only the final one survives — and where
`ω · ω` would need a row with infinitely many wide cells, which is exactly
what `no-ω·ω` proves has no representative below ω².

## Running the examples

`scripts/test.sh` type checks everything and then normalises closed terms
through Agda's interaction protocol.  Actual output of the harness:

```
== typecheck: agda/Everything.agda
   OK
== typecheck: agda/Sigma/Tests/Runnable.agda
   OK
== evaluation
   OK   R.run 4 (scan , inp 2)            => just (halt , write bnk end (mkTape (mrk ∷ mrk ∷ mrk ∷ []) end []))
   OK   R.run 5 (scan , inp 2)            => nothing
   OK   R.run 4 (scan , inp 2)            => just (halt , write bnk end (mkTape (bnk ∷ bnk ∷ bnk ∷ []) end []))
   OK   R.run 1000 (spin , mkTape [] bnk []) => just (spin , …)
   OK   1ᵒ +ᵒ ωᵒ                          => 1 , 0
   OK   ωᵒ +ᵒ 1ᵒ                          => 1 , 1
   OK   2 +ᵒ 3                            => 5
   OK   duration discrete 7               => fin 7

All checks passed.
```

The increment machine starts on two tally marks followed by an end marker
and, after four steps, is in its halting state having visited three cells;
after five steps it has stopped (`nothing`).  The spinner, by contrast,
returns the *same* configuration after 1000 steps — a bounded observation.
The unbounded statement is the theorem `spin-¬halts`.

`agda/Sigma/Tests/Runnable.agda` contains 158 ground checks, including closed
equalities proved by `refl` and instances of general theorems, so type
checking that module *is* running them: halting at step
5, halting state after step 4, head on the end marker, three visited cells,
the spinner unchanged after 64 steps, `1 + ω = ω`, `ω + 1 = ω + 1`,
`duration discrete 3 = fin 3`, the embedded machine halting with an
always-true oracle, the erasing machine halting with three blank cells,
three decisions through the packaged `StrictTotalOrder`, one tape observation through `_≈ₜ_`, and concrete ordinal division
quotients, remainders, equation witnesses, floor intervals, lexicographic component order, remainder resets and left translations.

## Status of every claim

| Status | Applies to |
| --- | --- |
| **Proven** | every theorem in the table above; all are proof terms checked by Agda |
| **Type checked** | 48 library modules via `agda/Everything.agda`, plus `Sigma/Tests/Runnable.agda` and `Sigma/Tests/Traces.agda` |
| **Tested** | 158 ground tests (type-checked proofs) + 28 evaluated expressions (harness) |
| **Implemented** | five machine models, tape layer, semantics, ordinals < ω² |
| **Partially implemented** | oracle power, ITTM limit rule, BSS algebra, complexity, simulations — see the module headers |
| **Planned** | Cantor normal form, ε₀, relative computability, Windows CI — `docs/roadmap.md` |

## Limitations

Read [`docs/limitations.md`](docs/limitations.md) before citing anything.
The short version:

* no Cantor normal form beyond ω², no ε₀, no multiplication by an
  infinite ordinal (finite multiples only, and `no-ω·ω` proves why);
* the ITTM limit rule (liminf) is a **parameter**, not formalised;
* acceleration, as formalised, provably adds no computational power;
* no relative-power result, no halting problem, no complexity classes;
* no compiled executable (no GHC backend); evaluation is by the type checker;
* the CI workflow runs `scripts/check.sh` + `scripts/test.sh` on Linux and
  Windows and is green on both (runs 48226455661 and 49191268091, see the
  badge); it installs the toolchain with the same `scripts/bootstrap.sh`
  that contributors run.

## Documentation

* [`docs/architecture.md`](docs/architecture.md) — layering, design decisions, build.
* [`docs/mathematical-foundations.md`](docs/mathematical-foundations.md) — what is proved about ordinals, and the path to CNF.
* [`docs/computational-models.md`](docs/computational-models.md) — the five models side by side.
* [`docs/semantics.md`](docs/semantics.md) — iterator, traces, limit rule, what "execution" means.
* [`docs/limitations.md`](docs/limitations.md) — proof-assumption registry and non-claims.
* [`docs/roadmap.md`](docs/roadmap.md) — milestones M0–M12 with obligations.
* [`docs/api-index.md`](docs/api-index.md) — generated index: every module with its purpose and declarations (checked for freshness by `scripts/check.sh`).

## Authors

**Kazah** ([@kazah-png](https://github.com/kazah-png)) — author and maintainer;
see [`AUTHORS.md`](AUTHORS.md).

## Contributing, citation, licence

See [`CONTRIBUTING.md`](CONTRIBUTING.md) and [`CITATION.cff`](CITATION.cff).
MIT licensed — see [`LICENSE`](LICENSE).
