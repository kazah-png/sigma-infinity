# Changelog

All notable changes to this project are documented here.
The format follows [Keep a Changelog](https://keepachangelog.com/), and the
project adheres to semantic versioning.

## [Unreleased]

### Added

- `Sigma.Ordinals.Multiples`: divide a right-extended dividend
  by dividing its old remainder plus the appended term, then carry
  the resulting finite index. Prove agreement with an independent
  whole-sum witness, recover the remainder-sum witness through
  quotient monotonicity and left cancellation, and propagate
  impossibility. Eleven ground checks and three interaction
  evaluations cover finite carries, absorption, exact boundaries,
  zero and refutation. No new axioms or ordinal operations.

- `Sigma.Ordinals.Multiples`: translate finite-quotient division by
  adding a multiple on the left. The quotient increases by the added
  index and the remainder is preserved, including an infinite remainder.
  Prove the same component law for independent witnesses and cancel the
  translation when a quotient split is supplied. Ten ground checks and
  three interaction evaluations cover finite, infinite, exact and
  zero-index cases in both directions. No new axioms or operations.

- `Sigma.Ordinals.Multiples`: characterize strict dividend order for a
  fixed divisor by lexicographic order of quotient and remainder, with
  both directions proved. Inside a block, remainder order is preserved
  and reflected; across blocks the remainder can reset. Characterize
  equality by equality of both components, independent of proof fields.
  Thirteen ground checks and two interaction evaluations include finite,
  infinite and zero-index remainders, the boundary reset and both
  constructive comparison branches. No new axioms or ordinal operations.

- `Sigma.Ordinals.Multiples`: characterize finite-quotient witnesses by
  consecutive ordinal multiples and construct a witness with a requested
  quotient from the two interval bounds. Derive divisor positivity from
  a witness, strict dividend order from strict quotient order, and
  nondecreasing quotients for ordered dividends. Seventeen ground
  checks and two interaction evaluations include independent floor
  reconstruction, exact lower endpoints, infinite remainders and
  same-block monotonicity. No extension of the ordinal fragment.

- `Sigma.Ordinals.Multiples`: lift natural quotient and remainder
  witnesses for positive finite divisors and finite dividends through
  the ordinal multiplication closed form. Prove the zero-divisor
  obstruction and expose the constructive decision for every pair
  below ω², with evidence of a decomposition or its impossibility.
  Nineteen ground checks and three interaction evaluations exercise
  all branches, including zero, exact and nonexact division, and
  uniqueness against a separately constructed witness. The quotient
  remains finite; no new axioms or infinite products.

- `Sigma.Ordinals.Multiples`: construct a finite quotient and strictly
  bounded ordinal remainder for any dividend with an infinite divisor
  below ω². The algorithm decreases the dividend by its right difference
  and uses the existing well-founded order. Prove uniqueness for any
  positive divisor when a finite-quotient decomposition exists, the
  left-successor law and the finite-divisor/infinite-dividend obstruction.
  Sixteen ground checks and two interaction evaluations include the
  previous-block case at the next multiple's smaller finite tail.
  No infinite multiplication, new axioms or extension of the fragment.

- `Sigma.Ordinals.OmegaSquared`: construct the unique right difference
  for ordered endpoints, prove the converse bound and expose explicit
  noncommutativity and fundamental-sequence witnesses previously listed
  in the documentation. Thirteen ground checks cover equality, finite
  tails, crossing limits, the no-solution direction and both cofinal
  branches. The carrier and ordinal operations are unchanged.

- `Sigma.Ordinals.OmegaSquared`: eight constructive addition theorems.
  A fixed left summand embeds the strict order of the right argument
  and cancels; a fixed finite right summand embeds and cancels on the
  left. With a fixed infinite right summand, equality of sums is
  equivalent to equality of leading coefficients (finite tails are
  absorbed). Thirteen ground checks exercise finite tails, crossing a
  limit, leading coefficients, reflection, cancellation and distinct
  absorbed bases. No extension of the ordinal fragment.

- Strict monotonicity and order reflection for the finite multiplication
  fragment: positive right factors embed ordinal base order, and positive
  bases embed natural index order. Ten ground checks include mixed finite
  and infinite bases, equal and unequal leading coefficients, zero
  indices and the zero-factor/base degeneracies. No new axioms or
  extension beyond ω².

## [0.7.0] — 2026-12-14

### Added

- `Computability.LimitTape`: the representational reason the ITTM limit rule is
  a parameter, stated as a theorem.  `lookup-length` (everything beyond the
  stored cells is blank) yields `no-marked-column`: for any symbol type, **no
  tape is marked at every distance to the left**.

- `Examples.MarkWalker`: a machine that marks a fresh cell and steps right
  forever.  `mark-run` gives the exact configuration after `n` steps,
  `mark-eventually` proves every cell settles from some stage on, and
  `no-limit-tape` / `no-finite-limit` prove that nevertheless **no tape**
  agrees with those settled values — a cell-respecting limit rule cannot
  return a `Tape`.  `docs/limitations.md`, `docs/roadmap.md` (M5) and the
  model table now cite the theorem instead of only asserting the obstacle.

- A seventh figure, `assets/figures/run-markwalker.svg`, drawn from the same
  Agda evaluation pipeline.

- Two ground tests (43 total).

## [0.6.0] — 2026-12-14

### Added

- `Sigma.Examples.QueryMachine`: the first example whose **query state is
  reachable**.  `Computability.OracleEmbedding` proved that its embedding
  never asks, so until now the oracle branch of `Oracle.step` was dead code
  in every example.  Here the machine starts in the query state, reads the
  mark count as its question, and writes the answer:

  * `query-step` (one step, tape untouched), `query-verdict` (two steps, the
    answer is on the tape, for *every* oracle), `query-halts` (three steps);
  * `query-matters` — oracles disagreeing at the queried number give
    different runs, so the answer is not decorative;
  * `locality-run` — oracles agreeing at the queried number give the same
    run, lifting `Oracle.step-locality` from steps to runs;
  * `question-is-two` — the question really is "is 2 in the set?".

- Three ground tests (40 total) and a thirteenth harness evaluation for the
  query machine.

- `Complexity.RunSpace.ForRun`: the two resource measures meet.
  `haltsAt-space` and `space-≤-time` combine `Complexity.Time.HaltsAt` (the
  unique instant at which a machine stops) with `run-space`, giving
  `space d ≤ space c + n` for a run *known to halt* at `n` — the familiar
  `space ≤ time + initial footprint`, with the halting time supplied as a
  witness instead of assumed.  One ground test (41 total).

- `Examples.QueryMachine.observable`: the correspondence is exact in both
  directions.  `run-determines-answer` (with `verdict-inj`) shows that two
  oracles producing the same run must have agreed at the queried number, so
  the cell the machine writes *is* the oracle bit.  With `query-matters`
  and `locality-run` this gives "same answer ⇔ same run".

- **Figures generated from Agda runs** (`assets/figures/`, six SVGs).  The new
  test-side module `Sigma.Tests.Traces` exposes machine runs as plain natural
  numbers (a tape is `lenL, codesL…, focus, lenR, codesR…`), and
  `scripts/gen-figures.py` normalises those closed terms through the
  interaction protocol and draws them.  Nothing is hand-drawn and nothing is
  re-implemented in Python: the cells come from `R.run`.

  The six figures show: the increment machine halting in four steps; the
  right walker gaining one cell per step; the walker's footprint against the
  bound of `Complexity.RunSpace` (they coincide — tightness); the query
  machine under an always-yes and an always-no oracle; the spinner unchanged
  at steps 0, 1 and 1000; and ordinals drawn as `ω` blocks plus successors
  (`1 + ω = ω`, `ω + 1 ≠ ω`, `ω · 3`, the absorption `(2,5) · 3 = (6,5)`).

- `scripts/gen-figures.py --check`, wired into `scripts/check.sh`, fails when
  a committed figure differs from a fresh rendering, so a figure cannot drift
  from the proof it illustrates.  `scripts/check.sh` also type checks
  `Sigma.Tests.Traces`, whose `selfcheck-window`/`selfcheck-codes` pin the
  encoding with `refl`.

- Three new harness evaluations (16 total) pin the numbers read by the
  generator (`walker-spaces`, `ordinals`, `multiples`).

### Changed

- CI and docs now also verify the figures (see above); README
  reorganised with a *Visual proofs* section.

## [0.5.0] — 2026-12-14

### Added

- `Sigma.Complexity.RunSpace`: the footprint bound is now a theorem about an
  **actual run**, not about an abstract sequence.
  * `step-space` — one machine step grows the visited region by at most one
    cell, for any machine (`step-space`), obtained by cases on `halt?` and
    `δ`, using `space-write` and `space-moveL/R`.
  * `space-move` — a move in any direction costs at most one cell.
  * `run-space` — a run of `n` steps ends in a configuration whose tape visits
    at most `space c + n` cells; `run-space′` restates it with the initial
    configuration as an ordinary argument.
  * Note on the proof: `suc a + n` computes to `suc (a + n)` while
    `a + suc n` is stuck, so the two are only propositionally equal; the
    induction therefore rewrites the goal with `subst` instead of chaining
    `≤-trans`.

- Two new ground tests (31 total): `test-space-values` (the measure on a
  concrete tape) and `test-space-bound` (the theorem applied to a real run of
  the increment machine), plus a tenth harness evaluation normalising a tape
  footprint.

- `Sigma.Examples.RightWalker`: a machine that writes a blank and steps right
  at every step.  `walker-run` specifies the exact configuration after `n`
  steps (`mkTape (replicate n bnk) bnk []`), `walker-diverges` derives
  `Diverges` and `walker-¬halts` proves it never halts — a non-halting
  machine whose *finite prefixes* are still completely described.

- `Sigma.Complexity.Tightness`: the footprint bound of `RunSpace` is sharp.
  `walker-space` gives the closed form `space = suc n`, `bound-attained`
  shows `space d ≡ space c + n` for a run that genuinely happens
  (`run-space-attained` packages the configuration with its run equation),
  and `one-step-not-free` shows that `+ n` cannot be weakened to a constant:
  after one step the walker already needs two cells.

- Three ground tests (34 total) for the walker, and an eleventh harness
  evaluation normalising `R.run 3 start`.

- `Sigma.Ordinals.Multiples`: multiplication by a **finite** ordinal inside
  the ω² fragment.  `_*ⁿ_` is `n` copies added on the right;
  `*ⁿ-zero/one/suc` and `*ⁿ-add` (the index distributes over addition) are
  proved, plus two closed forms: `*ⁿ-fin` (`(0 , b) *ⁿ n ≡ (0 , b * n)`) and
  `*ⁿ-lead`, the absorption law (`(a+1 , b) *ⁿ (n+1) ≡ (a+1 * (n+1) , b)`),
  with `ωᵒ-*ⁿ` and `1ᵒ-*ⁿ` as instances.

- `Sigma.Ordinals.Multiples.no-ω·ω`: the fragment is **not** closed under
  multiplication by an infinite ordinal.  No element of it lies above every
  `(n , 0)`, so `ω · ω` has no representative below ω² — the actual
  obstruction, stated as a theorem rather than as a missing proof.

- Three ground tests (37 total) and a twelfth harness evaluation for
  multiples; `docs/mathematical-foundations.md`, `docs/limitations.md`,
  `docs/roadmap.md` (M4) and the `OmegaSquared` header updated to say
  exactly which multiplication exists.

- **CI on Windows.** The development platform is Windows but only Linux was
  checked.  A Windows job was first run manually (49190910794, green) and
  then folded into `ci.yml` as a matrix with Linux (key run 49191268091:
  both jobs green).  It surfaced a real bug: `scripts/bootstrap.sh` assumed
  `unzip`, which the runner's Git Bash lacks; it now falls back to Python's
  `zipfile` and then PowerShell's `Expand-Archive`.  CI installs the
  toolchain with the same script contributors use.

## [0.4.0] — 2026-12-11

### Added

- `Sigma.Examples.MarkEnds`: the first machine over a **four-symbol** alphabet
  (blank, mark, dot, end-of-word) and the first that writes in cells it is
  not reading.  `mark-one` (three steps) and `mark-many` (`suc k + 3` steps)
  annotate both ends of a block; `sweep` is the shared walk.
- `Sigma.Prelude.replicate-shift`: the list identity behind those inductions,
  now generic over the element type (`Alphabets.rep-shift` stays as the
  `TallySymbol` instance).

- `scripts/check-modules.py`, wired into `scripts/check.sh`: fails when a
  module exists on disk but is not imported by `Everything.agda`, which would
  silently leave it unchecked.  Verified in both directions (it reports
  `Sigma.Examples.RoundTrip` when its import is removed).

- `Sigma.Examples.RoundTrip`: the first machine that goes out and comes back
  in one run.  `forward` (walk right to the end marker) and `back` (walk
  left to the blank padding) are separate inductions, composed with
  `run-add` into `roundtrip`.

- `Sigma.Examples.Rewind`: the first machine that moves **left**.  `q0` marks
  the cell and steps left, `q1` walks left over marks and marks the first
  non-mark; `rewind-marks` and `copy-spec` prove that starting on a blank
  with `n` marks to the left it halts in `n + 2` steps with `n + 1` marks to
  the right.

- `Sigma.Examples.UnaryAdd`: a fourth verified machine, unary addition.  The
  theorem `sum-from` covers *any* word of marks and blanks before the end
  marker: after `length ws + 2` steps the machine has halted with
  `length ws + 1` marks behind the head.

- `Examples.EmptyTest`: the complement instantiated (`complemented`,
  `complement-accepts-empty`, `complement-rejects-marks`,
  `complement-agrees`), plus `stops-at-halt` and the instantiated
  `verdict-total` (`every-halted-run-has-a-verdict`).
- `docs/roadmap.md`: the machine-level alphabet transport is recorded with the
  full measured behaviour of `record { … } : TM` (fourteen-line table, six
  reproduced cases): `⊤` works, `Bool`/`Fin 2`/two-constructor data do not,
  and one three-constructor case does.
- One more ground test: `firstHalt 10 (scan , inp 1) = just 4` for the erasing
  machine.
- `docs/semantics.md`: why there is no geometric schedule — `Schedule` has an
  order but no metric, so all countably-staged schedules are order-isomorphic
  to `discrete`; a Zeno schedule needs distances, which is a model extension.

## [0.3.0] — 2026-12-11

### Added

- `Sigma.Complexity.Time`: `HaltsAt` (halting after exactly `n` steps),
  `run-halted`, `run-halted⁺`, `haltsAt-halts` and **`haltsAt-unique`** —
  a deterministic machine stops at exactly one instant, which makes
  "time to halt" well defined.
- `UnaryIncrement.inc-halts-at` and **`inc-time-exact`**: the increment
  machine halts after exactly `n + 2` steps, not merely "at some bound".
- `Sigma.Computability.AlphabetEmbedding`: the alphabet `Embed A` (one extra
  symbol), tape transport by injection, and its commutation with focus,
  write and both moves.
- `Sigma.Computability.TapeBisimulation`: `step-cong` (one step respects
  `_≈ₜ_`) and **`tape-bisim`**, a bisimulation of the machine with itself
  modulo padding.  `Classical.step` is now a single `if` with `runInstr`,
  which keeps `δ M q (focus t)` a rewritable subterm.
- `Sigma.Examples.EmptyTest`: a concrete decider (the empty-word test) with
  a proved `Decider`, `accepts-marks` (every non-empty unary word),
  `rejects-empty`, and `no-both` obtained from the generic exclusivity
  theorem.
- `Sigma.Computability.LimitStability`: the `Stabilising` hypothesis on a
  limit rule, and **`halting-limit`** — if a run stops after `k` steps,
  the limit of the configuration sequence is exactly the final
  configuration (conditional on the hypothesis, which is stated, not
  postulated).
- `Sigma.Computability.Search`: verified bounded search (`searchFrom`) with
  `search-sound`, `search-true`, `search-minimal` and `search-complete`;
  `ForMachine.firstHalt` computes the first stopping instant within a
  fuel, with `firstHalt-halts`, `firstHalt-bound` and `firstHalt-first`.
- `Sigma.Computability.Decision`: deciders (accept/reject states), `Accepts`,
  `Rejects`, **`not-both`** (a configuration is never both accepted and
  rejected, via `haltsAt-unique`), **`complement`** with the four
  correspondence lemmas (closure under complement), and `verdict-total`
  under an explicit hypothesis on where the machine may stop.
- `Sigma.Examples.IncInvariant`: a safety property of the increment
  machine (`P`: every reachable configuration is still scanning, or is
  halting *with the head on the end marker*), proved by feeding `P` to the
  generic `invariant-along`; corollary `inc-halt-focus`.
- `Sigma.Computability.TapeEquiv`: observational equivalence of tapes
  (`_≈ₜ_`), proved to be an equivalence relation, a congruence for
  `write`/`move`, and satisfied by `moveL (moveR t) ≈ₜ t`.

- `OmegaSquared`: `<ω²-asym`, `<ω²-toTri`, `<ω²-isStrictTotalOrder` and the
  bundle `<ω²-strictTotalOrder : StrictTotalOrder 0ℓ 0ℓ 0ℓ`, so the order
  can be consumed through the standard-library interface.
- Three ground tests exercising `_<?_` from that bundle.
- `AUTHORS.md`, and authorship of every commit is now Kazah (@kazah-png).

## [0.2.0] — 2026-12-09

### Added

- `Sigma.Computability.OracleEmbedding`: every classical machine embeds in
  an oracle machine whose control is `Q ⊎ ⊤`; `run-agrees` proves the runs
  coincide for *every* oracle, halting is transported in both directions
  (`classical-halts-implies-oracle-halts`,
  `oracle-halts-implies-classical`), the query state is proved unreachable
  (`never-queries`), and `oracle-independence` shows a machine that never
  asks is insensitive to the oracle.
- `Sigma.Semantics.Simulation._∘ˢ_`: composition of simulations.
- `classicalSimulation`: the oracle embedding is a `Simulation` object, so
  `simulates*` lifts it to whole derivations
  (`classical-derivations-simulate`).
- `Sigma.Examples.Erase`: a second terminating machine, with `erase-spec`
  (correct for every input length), `erase-halts`, and three ground tests;
  `rep-shift` in `Examples.Alphabets` is now shared by both examples.
- Ground test `test-oracle-embed` (the embedded increment machine halts in
  five steps with an oracle that always answers `true`).
- Documentation: oracle section of `docs/computational-models.md`, M3/M9
  entries in `docs/roadmap.md`, relative-computability entry in
  `docs/limitations.md`.

## [0.1.0] — 2026-12-09

First milestone: a complete, type-checked mathematical foundation.

### Added

- Foundations: curated `Prelude`, decidable connective plumbing, relation
  vocabulary, `wf-irreflexive` and `wf-no-descent`.
- Ordinals: `OrdinalPresentation`; finite ordinals and ω (`NatOrd`);
  ordinals below ω² with a proved strict total order, well-foundedness,
  associative ordinal addition with both identities, a proof that addition
  is *not* commutative (1 + ω = ω ≠ ω + 1), and a cofinal fundamental
  sequence at limit ordinals.
- Computability: alphabets, two-way infinite tapes with content laws,
  partial functions with an associativity proof, oracle machines,
  infinite-time machines (trace relation), accelerating machines
  (schedules), and BSS-style register machines.
- Semantics: generic transition systems, terminal-state uniqueness for
  deterministic systems, a `Maybe`-stepped iterator with run/un-run bridge
  lemmas (`run-sound`, `run-add`, `run-suc`, `halt-mono`), simulations and
  bisimulations.
- Machines: classical Turing machines with a total step function.
- Examples: `UnaryIncrement` with a correctness theorem for every input
  length and a halting proof; `Spinner` with a proof of non-termination.
- Verification: invariants (`invariant-along`), machine determinism
  (`terminal-unique`).
- Complexity: tape footprint bounds (`space-moveR`, `space-moveL`,
  `space-bound`) and a simulation-overhead interface.
- Tooling: `scripts/bootstrap.sh`, `scripts/check.sh`, `scripts/test.sh`,
  `tests/run_tests.py` (type checks + evaluation through Agda's interaction
  protocol), Makefile, CI workflow.
- Documentation: architecture, mathematical foundations, computational
  models, semantics, limitations and proof-assumption registry, roadmap,
  this changelog.

### Notes

- No postulates.  No `trustMe`, no `--allow-unsolved-metas`.
- Verified with Agda 2.9.0 and agda-stdlib 2.4.1 on Windows (MSYS2) and
  designed to build unchanged on Linux/macOS via `scripts/bootstrap.sh`.
