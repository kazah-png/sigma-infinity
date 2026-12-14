# Limitations and proof-assumption registry

This file is the authoritative list of what the repository does **not**
establish.  It is meant to be read before citing anything from the code.

## No postulates

`grep -rn postulate agda/` finds only prose.  There are no axioms, no
`trustMe`, no `{-# NON_TERMINATING #-}` and no unsolved metas.  Agda's
termination and positivity checkers are on.

Where an assumption is mathematically necessary it is a **field of a
record**, so that every theorem depending on it is visibly conditional.

## Proof-assumption registry

| # | Assumption | Where | What breaks without it |
| --- | --- | --- | --- |
| A1 | `halt? : Q → Bool` with `halt?-halt : halt? q-halt ≡ true` | `TM`, `Machine` (oracle), `Machine` (ITTM) | `step-halt` and hence every halting proof (`inc-halts`) |
| A2 | `lim-rule : (ℕ → Config) → Config` | `InfiniteTime.Machine` | nothing is proved about limit stages; the standard liminf rule is *not* formalised (existence and uniqueness of the limit configuration are open) |
| A3 | `Schedule` fields: strict increase (`mono`) and bound (`bounded`) | `Accelerating.Schedule` | `limit-not-attained`; no geometric schedule is proved to satisfy them (only the `discrete` instance is proved) |
| A4 | `Field` record with `plus`, `times`, `minus`, `0#`, `1#`, `le` | `BSM.Field` | the BSS step function exists but *no algebraic law* is assumed or proved |
| A5 | `readout : Tape Symbol → ℕ` | `Oracle.Machine` | the oracle model's question encoding is machine-specific by design |
| A6 | `DecEq Q` | all machine records | not used by the classical `step` (which branches on `halt?`), so no computation rule is assumed for the decision procedure |

## Not formalised

* **Ordinal notation beyond ω².** No Cantor normal form, no ε₀, no
  exponentiation, and no multiplication by an infinite ordinal.
  `Sigma.Ordinals.OmegaSquared` stops at `ω·a + n`;
  `Sigma.Ordinals.Multiples` adds multiplication by a *finite* ordinal
  (`_*ⁿ_`) and proves by `no-ω·ω` that multiplication by ω itself cannot be
  represented in the fragment — the obstruction, not an unfinished proof.
* **General suprema.** Only the one cofinality result `fs-cofinal` at
  limits of the form `(suc a , 0)`.
* **Transfinite recursion as a principle.** The transfinite part of the
  semantics is an inductive *relation* over the stage syntax, not a
  recursive function on ordinals.
* **The standard ITTM limit rule.** See A2 and `docs/semantics.md`; the
  rule is stated in prose, deliberately not postulated.  There is now a
  *theorem* behind that decision: `Computability.LimitTape.no-marked-column`
  proves that no `Tape` can be marked at every distance to the left, and
  `Examples.MarkWalker.no-finite-limit` exhibits a machine whose cells all
  settle (`mark-eventually`) while no tape agrees with those settled values.
  A concrete rule therefore need not land in `Tape Symbol`, which is why
  the model carries `lim-rule` as a parameter.
* **Relative computability.** There *is* a proved simulation direction:
  every classical machine embeds in an oracle machine and the runs agree
  for every oracle (`Computability.OracleEmbedding`).  What is missing is
  the other direction of the comparison: no separation, no relativised
  halting problem, no universal machine, no diagonal argument.
* **Complexity classes.** `Sigma.Complexity.Resources` and
  `Sigma.Complexity.RunSpace` prove footprint bounds for the tape
  representation — `space-bound` for an abstract sequence, `run-space` for
  a genuine `run` — and `Resources` provides an `Overhead` interface.  These
  are *upper* bounds on a syntactic measure (cells explicitly stored), not
  class separations; no lower bound, overhead theorem or machine-independent
  measure is proved.
* **Extraction to an executable.** The verification machine has no GHC, so
  there is no `agda --compile` pipeline.  Evaluation of closed terms goes
  through the type checker (see `tests/run_tests.py`); this is stated in
  the README and is not presented as a compiled binary.
* **CI execution.** `.github/workflows/ci.yml` mirrors `scripts/check.sh`
  and `scripts/test.sh` on clean Linux **and** Windows runners.  It has been executed
  (run 48226455661 on `main`: install, type check, tests — all green,
  51 s).  The local verification on Windows was done with the same
  script, not with GitHub's runner.

## Open technical obstacles

Three pieces of *mathematics* are not the problem in three pending areas; the
obstacle is Agda's elaboration or the shape of the model.  They are recorded
here because each was attempted, measured, and abandoned rather than faked.

### 1. Numeric codification (M3)

`decode : ℕ → List Bool` must invert `encode (b ∷ bs) = 2 * encode bs + bit b`,
which needs division by two.  `decode` defined with `Nat.<-rec` does not
reduce on the neutral term `encode bs`, so `decode-encode` cannot be proved by
induction on `bs`: the recursor has no computation rule for variables.
Defining `decode` structurally needs `halve`, which is structural, but the
recursive call `decode (halve n)` is not on a subterm.  Both routes through
`Data.Nat.DivMod` require the same unfolding lemma.

*Consequence:* no numeric enumeration of machines, hence no relativised
halting problem and no diagonal argument.  `Computability.OracleEmbedding`
gives the simulation direction only.

### 2. Machine-level alphabet transport (M9-i)

Building a `TM` record over a *different* alphabet leaves unsolved metas.
Six cases were reproduced in ten-line modules:

| state type | alphabet | elaborates? |
| --- | --- | --- |
| `⊤` | any | yes |
| `Bool`, `Fin 2`, a local two-constructor `data` | parameter | no |
| local two-constructor `data` | `Tally` | no |
| three-constructor `data` | `Tally` | yes |

Agda reports only "unsolved metas", so the differing feature has not been
isolated.  The tape-level half is proved (`AlphabetEmbedding`).

### 3. A metric for schedules (M6)

`Schedule` orders time but has no distance.  Every schedule with countably
many stages below a limit is order-isomorphic to `discrete`, so a geometric
schedule proves nothing new: what distinguishes a Zeno machine is that the
durations converge, which is a model extension (`ℚ`-valued durations plus a
convergence proof), not a definition.
