# Research roadmap

Status legend: **[done]** implemented and type checked · **[partial]** some
proved content · **[planned]** not started.

| Id | Milestone | Status |
| --- | --- | --- |
| M0 | Mathematical foundation | [done] |
| M1 | Finite ordinal arithmetic | [done] |
| M2 | Classical computability | [done] |
| M3 | Oracle machines | [partial] |
| M4 | Transfinite ordinal frameworks | [partial] |
| M5 | Infinite-time Turing machines | [partial] |
| M6 | Accelerating Turing machines | [partial] |
| M7 | Blum–Shub–Smale models | [partial] |
| M8 | Comparative computability theory | [planned] |
| M9 | Simulation and bisimulation | [partial] |
| M10 | Advanced formal verification | [planned] |
| M11 | Complexity and resource analysis | [partial] |
| M12 | Research-grade reproducibility | [partial] |

## M0 — Mathematical foundation [done]

*Delivered:* `Prelude`, `Logic.Connectives`, `Logic.Relations` with
`wf-irreflexive` and `wf-no-descent`.
*Prerequisites:* Agda 2.9 + stdlib 2.4.
*Obligations:* none outstanding.

## M1 — Finite ordinal arithmetic [done]

*Delivered:* `OrdinalPresentation`; ω as `NatOrd`; `Fin` re-exports;
finite addition with associativity, both identities and commutativity
(flagged as finite-only); `no-finite-descent`.
*Obligations:* none.

## M2 — Classical computability [done]

*Delivered:* alphabets, tapes with content laws, classical TMs, the
executable iterator, `UnaryIncrement`, `Erase`, `UnaryAdd`, `Rewind`,
`RoundTrip` (out and back), `MarkEnds` (four-symbol alphabet) and
`ParityTest` (a decider with memory) with correctness theorems for all input
lengths, `Spinner` with a non-termination proof.
*Obligations:* none for the model; further machines (a binary successor, a
copier) would be routine applications of the same pattern.

## M3 — Oracle machines [partial]

*Delivered:* model, determinism, oracle locality; **embedding of every
classical machine into an oracle machine** with `run-agrees` (the runs
agree for *every* oracle), halting transported in both directions, the
query state proved unreachable (`never-queries`), and
`oracle-independence` (a machine that never asks gets the same result from
any oracle); the embedding is also packaged as a `Simulation` object, so
`simulates*` applies to whole derivations.
*Prerequisites for completion:* an enumeration of machines (or of
programs) as data.
*Obligations:* (i) the relativised halting set `∅'` as a concrete oracle,
(ii) a machine computing it, (iii) a formalised diagonal argument showing
that the classical halting set is not decidable by any total machine —
none of which is claimed today.

## M4 — Transfinite ordinal frameworks [partial]

*Delivered:* ω² fragment with total order, well-foundedness, associative
addition, non-commutativity, cofinal fundamental sequence; the order packaged
as a `StrictTotalOrder`; stage syntax. Addition's strict order embeddings
and exact cancellation/absorption boundary for finite versus infinite
right summands are proved.
*Prerequisites for completion:* a quotient-free representation of finitely
supported functions (for the CNF exponent measure).
*Delivered since:* multiplication by a **finite** ordinal
(`Sigma.Ordinals.Multiples`: `_*ⁿ_`, `*ⁿ-add`, `*ⁿ-assoc`, `*ⁿ-¬distribʳ`, `*ⁿ-fin`, `*ⁿ-lead`,
`ωᵒ-*ⁿ`, `1ᵒ-*ⁿ`), strict preservation and reflection of order for positive
finite right factors and positive bases, and the impossibility result `no-ω·ω` that explains why
multiplication by ω is not merely unwritten but unrepresentable below ω².
The ordered-pair right difference now carries its equality proof, with
uniqueness by left cancellation and a converse excluding reversed order.
The fundamental sequence has explicit below-limit, increasing and
cofinality witnesses in Agda.
*Obligations:* (i) Cantor normal form up to any fixed exponent tower,
(ii) ordinal multiplication in CNF, (iii) general cofinality, (iv) ε₀.

## M5 — Infinite-time Turing machines [partial]

*Delivered since:* the obstruction that keeps the limit rule a parameter is
now a theorem, not a remark — `Computability.LimitTape.no-marked-column`
(no tape is marked at every distance to the left) and
`Examples.MarkWalker.no-finite-limit` (a machine whose every cell settles yet
no tape agrees with the settled values).

*Delivered:* trace relation, finite-prefix theorems, uniqueness at finite
stages, no successor after halting; and, conditionally on a *stabilising*
limit rule, `halting-limit`: the limit of a stopped computation is its
final configuration.
*Prerequisites:* an order on symbols and on control states for `liminf`.
*Obligations:* (i) formalise the liminf limit rule, (ii) prove existence
and uniqueness of limit configurations, (iii) prove the standard
stabilisation results, (iv) only then discuss power.

## M6 — Accelerating machines [partial]

*Delivered:* schedules, `limit-not-attained`, inhabited instance, halting
equivalence with classical machines.
*Obligations:* (i) a **metric** on time, not just an order: `Schedule` is
ordered but has no distance, so every schedule with countably many stages and
a limit is order-isomorphic to `discrete` and a geometric one adds no
theorem.  Extending the record with `ℚ`-valued durations plus a convergence
proof is the prerequisite; (ii) a model with an explicit limit action (if one
is to be studied at all); (iii) a statement of which physical assumptions
such a model would need.

## M7 — Blum–Shub–Smale models [partial]

*Delivered:* instruction semantics over an abstract structure, determinism.
*Obligations:* (i) an instantiation at a concrete ordered field,
(ii) a decision problem and a machine solving it, (iii) only then any
complexity-theoretic statement.

## M8 — Comparative computability theory [planned]

*Delivered so far:* the algebra of yes/no machines — `Decides`, exclusivity
of the verdict, and closure under complement; plus a concrete instance
(`Examples.EmptyTest`) both as a decider and as its complement, with the
totality of the verdict instantiated.
*Prerequisites:* M3, M5, M7 giving semantics for the models compared.
*Obligations:* for each comparison, a proved simulation or a proved
separation; the `ModelProfile` table is the place to record the outcome and
`provedHere` must stay `false` until the proof exists.

## M9 — Simulation and bisimulation [partial]

*Delivered:* simulations, `simulates*`, **composition of simulations**
(`_∘ˢ_`), bisimulations, `Bisim-sym`; **observational equivalence of tapes**
(`TapeEquiv`: equivalence relation, congruence for reads/writes/moves, and
`moveL ∘ moveR` is the identity up to it); and **`tape-bisim`**: the machine
is bisimilar to itself modulo padding (`_∥_`), via `step-cong`.
*Obligations:* (i) a concrete simulation between two *different* machine
models — the tape-level half is done (`AlphabetEmbedding`: transport through
an injection commutes with every tape operation); the machine-level half is
blocked by an elaboration problem, not by mathematics.  Measured behaviour of
`record { … } : TM` in Agda 2.9.0, each row reproduced in a ten-line module:

| state type | alphabet | record elaborates? |
| --- | --- | --- |
| `⊤` | any (parameter, `Tally`, `Embed Tally`) | yes |
| `Bool`, `Fin 2`, a local two-constructor `data` | parameter | no (unsolved metas) |
| local two-constructor `data` | `Tally` | no |
| three-constructor `data` (local) | `Tally` | yes (`Examples.EmptyTest`) |

The pattern is not "how many constructors" nor "is the alphabet concrete";
the working and failing cases differ only in details we have not isolated.
Since Agda reports nothing but "unsolved metas", the next step is to reduce
the two working examples to a common minimal form (or to ask on the Agda
issue tracker) before re-attempting the machine-level transport.
(ii) using `_≈ₜ_` to state the tape laws of the ITTM limit rule.

## M10 — Advanced formal verification [partial]

*Delivered:* a machine-checked safety invariant for the increment machine
(`Examples.IncInvariant`: reachable halting configurations have the head on
the end marker), derived from the generic `invariant-along`.
*Obligations:* simulation-based correctness for a non-trivial machine pair;
invariant *generation*; a proof that the increment machine computes the
successor function on an encoded numeral representation.

## M11 — Complexity and resource analysis [partial]

*Delivered:* footprint bounds (`space-moveR`, `space-moveL`, `space-bound`);
the same bound for an **actual run** (`step-space`, `run-space`: `n` steps
visit at most `space c + n` cells); `Overhead` interface; **time accounting**: `HaltsAt`, `haltsAt-unique`
(a machine stops at exactly one instant) and `inc-time-exact` (the increment
machine halts after exactly `n + 2` steps); verified bounded search
(`search-sound/minimal/complete`) and `firstHalt` for the first stopping
instant within a fuel.
*Obligations:* (i) a proved overhead bound for a concrete simulation,
(ii) a machine-independent resource measure, (iii) a space *lower* bound
— `run-space` is an upper bound only.

## M12 — Research-grade reproducibility [partial]

*Delivered:* pinned toolchain bootstrap, `scripts/check.sh`,
`scripts/test.sh`, evaluation harness, CI workflow file, documentation.
*Delivered:* the CI workflow has been executed on GitHub's Linux runner
(run 48226455661, green: install → type check → tests) and now runs as a
**matrix** on Linux *and* Windows (run 49191268091: both jobs green, 1 m
16 s).  The Windows job was proved separately first (manual run 49190910794)
and only then promoted; it also forced a real fix in `scripts/bootstrap.sh`,
which assumed `unzip`.  CI installs the toolchain with the same
`scripts/bootstrap.sh` a contributor runs, so the two cannot drift.
*Obligations:* (i) publish a tagged release, (ii) add a Nix or Docker pin
for the toolchain, (iii) a Windows CI job — **done**.
*Remaining for M12:* (i) and (ii).

## Open research questions

These are questions the current formalisation raises but does not answer.
None of them is claimed anywhere in the code.

1. **Which fragment of the ω² order theory survives without decidability?**
   `Nat.<-cmp` is used for trichotomy and for the cofinality proof.  Is
   there a constructive formulation of the fundamental-sequence theorem
   that avoids deciding `b < a`?
2. **Can the ITTM limit rule be given without an order on symbols?**
   The cell rule is order-free (stabilisation), but state and head need a
   `liminf`.  A formulation using "cofinitely often" plus a *decidable*
   finite control might avoid postulating an arbitrary order.
3. **What is the exact strength of the accelerating model?**
   Under the semantics formalised here, acceleration provably adds nothing.
   Characterising the least strengthening of the schedule that *would*
   add power is an open modelling question.
4. **Is there a quotient-free presentation of Cantor normal form up to ε₀?**
   The planned route (see `docs/mathematical-foundations.md`) avoids
   quotients by using finitely supported functions; whether the proofs stay
   manageable at ε₀ is unknown.
5. **Which simulation overheads are provable with the current tape
   measure?**  `space-bound` (abstract sequence) and `run-space` (an actual
   run) now give a linear footprint bound, but no theorem relates two
   machines' footprints, and nothing bounds space from below.
