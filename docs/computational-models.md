# Computational models

Five models are formalised, at deliberately different levels of detail.
The rule of the repository is: **a model is only "formalised" as far as it
is executed by the type checker**.  The table below is the honest summary;
`Sigma.Computability.Comparison` contains the same information as data.

| Model | Module | Executable step | What is proved | What is not |
| --- | --- | --- | --- | --- |
| Classical TM | `Sigma.Machines.Classical` | yes (total `step`, `run`) | determinism; correctness of the increment machine for all inputs; halting bound | nothing about complexity classes |
| Oracle TM | `Sigma.Computability.Oracle`, `.OracleEmbedding` | yes (`step` is a function given `O`) | determinism; oracle locality; classical machines embed and runs agree for **every** oracle; the embedding never queries | no separation, no relativised halting problem |
| Accelerating (Zeno) | `Sigma.Computability.Accelerating` | finite prefix only | `limit-not-attained`; `zeno-halts-is-classical`; schedule record inhabited | no limit-stage action, no hypercomputation |
| Infinite-time (ITTM) | `Sigma.Computability.InfiniteTime` | finite prefix only | trace relation; finite prefix = bounded run; trace uniqueness at finite stages; no successor after halting; `LimitTape.no-marked-column` + `MarkWalker.no-finite-limit` show a cell-respecting rule need not land in `Tape` | the liminf limit rule is a parameter, not formalised (and provably cannot always be a `Tape`-valued function here) |
| Blum–Shub–Smale | `Sigma.Computability.BSM` | yes (`step` is a function) | instruction semantics; determinism | no field axioms, no decision problems over ℝ |

## Classical machines

A machine is `Q`, a start state, a halting state with a decidable test
`halt? : Q → Bool` and a transition function

```
δ : Q → Symbol → Maybe (Q × Symbol × Dir)
```

`nothing` means "no transition for this (state, symbol) pair".  Two
different ways of stopping are distinguished in the model:

* **halting** — `halt? q` is `true`, the step function returns `nothing`;
* **being stuck** — `δ` returns `nothing` in a non-halting state.

Both make `run` return `nothing`, but only the first is a correct
termination with a result.  The examples use the end-marker discipline so
that the increment machine never gets stuck.

The step function is *total* and deterministic by construction; the
relational semantics is derived from it, so determinism theorems are
inherited rather than reproved.

## Oracle machines

An oracle is a total `answer : ℕ → Bool`.  The machine has a distinguished
query state; entering it does not move the head, and the next state is
`query-yes` or `query-no` according to the oracle's answer to the number
computed by `readout : Tape Symbol → ℕ`.

Assumptions, all explicit in the record:

* the oracle is total (partial oracles are not modelled);
* `readout` is part of the machine description — the encoding of questions
  is not fixed by the model;
* every query costs one step.

`step-locality` says that two oracles agreeing on the queried number give
the same step.  That is the formal counterpart of "the machine consults the
oracle at exactly one point per step", and it is what any relativisation
argument would have to build on.

`Sigma.Computability.OracleEmbedding` pushes this to whole computations.
For a classical `M` it builds the oracle machine `OM` whose control is
`Q ⊎ ⊤` — the extra point is the query state, and no transition ever
reaches it — and proves, for **every** oracle `O`:

```
run^O n (inj c) = map inj (run^M n c)
```

so halting is transported in both directions, the query state is
unreachable (`never-queries`), and a machine that never asks gets the same
answer from any oracle (`oracle-independence`).  This is a *simulation*
result: it shows the embedding is faithful, not that oracles are weak.

The query branch is exercised for real in `Sigma.Examples.QueryMachine`,
which starts *in* the query state, asks whether the number of marks on its
left is in the set, and writes the answer into the cell under the head:
`query-verdict` (two steps), `query-halts` (three), `query-matters`
(disagreeing oracles give different runs) and `locality-run` (agreeing
oracles give the same run).  One query, not a relative-power result.

## Accelerating machines

A `Schedule` assigns to each finite step an instant in a linearly ordered
time, strictly increasing and bounded by a limit.  Theorems:

* `limit-not-attained` — no finite stage sits at the limit instant;
* `discrete` — the schedule record is inhabited (finite stages
  `fin 0 < fin 1 < … < beyond`), so the specification is not vacuous;
* `zeno-halts-is-classical` — with the observable behaviour being the
  finite prefix, halting under acceleration coincides with classical
  halting.

The last point is deliberately anti-climactic: it is the formal statement
that **this formalisation of acceleration adds no computational power**.
That is the honest outcome, because a limit-of-computation device would
need an operation of "acting at the limit", which is not modelled.

## Infinite-time machines

See `docs/semantics.md` for the trace relation and the precise statement of
the conventional liminf limit rule.  The key design decision: the limit
rule is a **parameter** `lim-rule : (ℕ → Config) → Config` of the machine
record.  Everything proved is therefore conditional on the parameter, which
is stated in the module header.

## Blum–Shub–Smale machines

A `Field` record supplies a carrier `K` with `plus`, `times`, `minus`,
constants `0#`, `1#`, and a Boolean comparison `le`.  **No axiom of a field
is assumed or proved**: the module formalises the machine, not real numbers.
Instructions are `load`, `copy`, `add`, `sub`, `mul`, `jump≤`, `stop`;
registers form a total map `ℕ → K`; the program is a finite list.

Proved: the step function is total and deterministic.  Not attempted: any
decision problem over the reals, any complexity result, or any comparison of
the algebraic model with the Turing model.

## Comparing the models

`Sigma.Computability.Comparison` encodes each model as a `ModelProfile`:

```
name, inputDomain, outputDomain, transitionModel,
haltingSemantics, strength, provedHere, notes
```

`provedHere` is `true` only where this repository contains the proof of the
stated relation:

* classical TM — `equivalent`, proved (its own semantics);
* oracle TM — `assumes-extra`, `provedHere = false` (no power result);
* accelerating — `equivalent`, proved (`zeno-halts-is-classical`);
* ITTM — `specified-only`, `provedHere = false` (limit rule is a parameter);
* BSS — `specified-only`, `provedHere = false` (no algebraic results).

A reader looking for "model X is stronger than a Turing machine" will not
find it here, and that is intentional: the repository does not contain such
a proof, so it does not claim one.
