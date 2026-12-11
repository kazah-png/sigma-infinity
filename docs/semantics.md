# Semantics

## Two views, kept consistent

Every machine has

1. a **functional** view: `step : Config → Maybe Config`, total, the only
   thing a computer can actually run;
2. a **relational** view: `_⟶_ c d := step c ≡ just d`, with closure
   `Closure _⟶_` (the standard reflexive-transitive `Star`).

The relational view is where theorems are stated, because derivations are
first-class objects: they can be inverted, composed and inducted on.  The
functional view is where execution happens.  The bridge is

```
run-sound : run n c ≡ just d  →  c ⟶* d
```

and its converses for the specific machines.

## The iterator

```
run 0       c = just c
run (suc n) c = maybe (λ c' → run n c') nothing (step c)
```

`run` is written with `maybe` rather than a `with` clause precisely so that
`step c` remains a visible subterm; this makes the rewriting lemmas direct
instead of requiring `inspect`.  Consequences:

| Lemma | Statement |
| --- | --- |
| `run-sound` | `run n c ≡ just d → c ⟶* d` |
| `run-suc` | `run n c ≡ just d → step d ≡ just d' → run (suc n) c ≡ just d'` |
| `run-add` | `run (n + k) c ≡ maybe (run k) nothing (run n c)` |
| `halt-mono` | `run n c ≡ nothing → run (suc n) c ≡ nothing` |
| `halt-mono⁺` | `run n c ≡ nothing → run (k + n) c ≡ nothing` |
| `run-unique` | `run n c ≡ just d → run n c ≡ just e → d ≡ e` |

`Halts c := ∃ n, run n c ≡ nothing` and `Diverges c := ∀ n, ∃ c', run n c ≡ just c'`.
`halts-¬diverges` proves the two are incompatible; `Spinner` uses it to
derive a genuine non-termination result.

### What "non-termination" means here

A bounded run that returns `just` is **not** a proof of divergence: it only
says the machine had not stopped after `n` steps.  The repository keeps
these apart explicitly:

* `Sigma.Tests.Runnable.test-spin-64` — a bounded observation (64 steps);
* `Sigma.Examples.Spinner.spin-¬halts` — a proof for **all** bounds.

The second is derived from `spin-diverges`, which itself comes from
`spin-run : ∀ n, run n c ≡ just c`, proved by induction.

## Terminal states and determinism

`Terminal c := ∀ c', ¬ (c ⟶ c')`.  For any deterministic system:

```
det-terminal : c ⟶* d → Terminal d → c ⟶* e → Terminal e → d ≡ e
```

i.e. a configuration has at most one terminal configuration reachable from
it.  `Sigma.Verification.Determinism` instantiates this for classical
machines as `terminal-unique`.

## Traces for transfinite time

`Sigma.Ordinals.Stages` defines the stage syntax

```
Stage ::= st-zero | st-suc Stage | st-lim (ℕ → Stage)
```

with `nat : ℕ → Stage` for finite stages and `omega := st-lim nat`.

`Sigma.Computability.InfiniteTime` then defines, for a machine `M` and
initial configuration `c`, the inductive family

```
TraceFrom M c : Stage → Config M → Set
```

with constructors

* `trace-here : TraceFrom M c st-zero c`;
* `trace-step : TraceFrom M c s d → step M d ≡ just d' → TraceFrom M c (st-suc s) d'`;
* `trace-limit : (∀ n → TraceFrom M c (f n) (seq n)) → TraceFrom M c (st-lim f) (lim-rule M seq)`.

Proved:

| Lemma | Statement |
| --- | --- |
| `step-inv` | a trace at `st-suc s` is a trace at `s` followed by one step |
| `trace-finite-is-run` | `TraceFrom M c (nat n) d → run n c ≡ just d` |
| `trace-finite-unique` | traces agree at every finite stage |
| `halted-finite-stop` | a halting configuration has no successor at a finite stage |

## The conventional ITTM limit rule (specification only)

For a sequence `(c_n)` of configurations, the standard rule (Hamkins–Lewis
2000) defines the limit configuration `c_ω` as follows.

* **Cells.** A cell `i` keeps its value `v` at the limit if there is `N`
  with `cell(c_n, i) = v` for all `n ≥ N`; otherwise the cell holds the
  blank symbol.
* **Head.** The head position at the limit is the least position visited
  cofinitely often (`liminf` of the head positions), or `0` if the head
  escapes to infinity.
* **State.** The state at the limit is the `liminf` of the state sequence
  with respect to a fixed linear order on the finite control, and a
  distinguished limit state if no state occurs cofinitely often.

**This rule is not formalised in the repository.**  Taking a `liminf`
requires an order on symbols and on control states, which the abstract
alphabet deliberately does not provide.  Instead, `lim-rule` is a field of
the machine record:

```
lim-rule : (ℕ → Q × Tape Symbol) → (Q × Tape Symbol)
```

Consequences, stated plainly:

* every theorem about limit stages is conditional on the parameter;
* the repository proves nothing about the standard rule's *existence*,
  its *uniqueness*, or the resulting computational power;
* formalising it is the first obligation of milestone M5 (see
  `docs/roadmap.md`), and it is recorded in the assumptions registry in
  `docs/limitations.md`.

## Accelerating machines

`Sigma.Computability.Accelerating` models a schedule, not a limit
operation:

* `Schedule` has `Time`, a strict order, `duration : ℕ → Time`, `limit`,
  `mono` (strictly increasing durations) and `bounded` (every duration is
  below the limit);
* `limit-not-attained` proves no finite stage *is* the limit;
* `discrete` proves the record is inhabited;
* `zeno-halts-is-classical` proves that, with the finite prefix as the only
  observable, halting under acceleration is classical halting.

So acceleration, as formalised, is a change of *timing*, not of
computational power.  A model in which the machine could inspect its own
limit configuration is not formalised and is not claimed.

### Why there is no "geometric" schedule in the code

A second, geometric schedule was attempted: stages at `1 - 2^-(n+1)` on the
dyadic rationals.  Building it revealed a limitation of the *model*, not of
the proof:

* `Schedule` orders time but has no notion of distance.  Every schedule with
  countably many stages and a limit above them is order-isomorphic, so
  `discrete` (finite stages `fin 0 < fin 1 < … < beyond`) already realises
  that order type;
* what distinguishes a Zeno machine is the *metric* — the durations shrink —
  and a metric is not part of the record.

Consequently a geometric schedule would add no theorem beyond `mono` and
`bounded` unless the record is extended with a distance (e.g. `ℚ`-valued
durations and a proof that the sum converges).  That is a genuine extension
of the model, recorded as an obligation in `docs/roadmap.md` (M6) rather than
smuggled in as a definition.

## What an execution is

Nothing in this repository executes infinitely many steps, and nothing
claims to.  There are exactly three things:

1. **Evaluation** — the type checker normalising a closed term such as
   `run 4 (scan , inp 2)`; this performs finitely many steps;
2. **Bounded simulation** — the iterators `run n`, with explicit `n`;
3. **Proof** — statements quantified over all `n`, or over stages, proved
   by induction or by well-founded recursion.

The distinction is maintained in the documentation, in the test harness
(which reports bounds), and in the names of the theorems.
