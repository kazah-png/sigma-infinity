# Architecture

## Layering

Dependencies point strictly downwards:

```
                        Everything
                            |
   +------------------------+------------------------+
   |                        |                        |
Verification            Complexity              Examples / Tests
   |                        |                        |
   +-----------+------------+-----------+------------+
               |                        |
           Semantics                Machines
               |                        |
        +------+------+-----------------+
        |             |
   Computability    Ordinals
        |             |
        +------+------+
               |
            Logic
               |
            Prelude
```

* `Sigma.Prelude` — curated re-exports; no project logic.
* `Sigma.Logic.*` — connectives, relations, well-foundedness corollaries.
* `Sigma.Ordinals.*` — presentations (ω, finite ordinals, ω², stage syntax).
* `Sigma.Computability.*` — alphabets, tapes, partial functions, and the
  four non-classical models.
* `Sigma.Semantics.*` — transition systems, the `Maybe`-stepped iterator,
  simulation and bisimulation.  Independent of any particular machine.
* `Sigma.Machines.Classical` — classical TMs, instantiated at an alphabet.
* `Sigma.Examples.*` / `Sigma.Tests.*` — concrete machines, including the
  ground tests whose `refl` proofs run at type-checking time.
* `Sigma.Verification.*`, `Sigma.Complexity.*` — reusable properties;
  `Complexity.Time` defines the stopping instant and proves it unique.

## Design decisions

**Records over modules for models.**  A machine is a record, so machines can
be quantified over, stored in lists (`Comparison.profiles`) and passed to
generic theorems.  Modules only parameterise over *fixed* alphabets.

**`Maybe`-valued steps.**  One representation serves both "halted" and
"stuck", and the difference is recovered from `halt?`.  This keeps the
semantics total and the theorems simple, at the cost of remembering to
state halting with `halt?`.

**`maybe` rather than `with` in the iterator.**  With a `with` clause,
`step c` disappears from the goal and every rewriting lemma needs
`inspect`.  With `maybe` it stays a subterm, and `run-suc`/`run-add` are
direct.

**Content laws for tapes.**  `moveL (moveR t)` is not definitionally `t`
(it may materialise a blank cell), so the tape laws are stated through
`leftAt`/`rightAt`, which are the observations that matter.

**Alphabet as a record, tape indexed by a plain type.**  Projections do not
unify (`Symbol ?A =?= Symbol A` fails), so `Tape` is indexed by the symbol
type and `blank` is an explicit parameter.  This keeps inference syntactic.

**Assumptions as record fields.**  See `docs/limitations.md`.

## Build

```
scripts/bootstrap.sh    # Agda 2.9.0 + agda-stdlib 2.4.1 into .toolchain/
scripts/check.sh        # type check Everything.agda + ground tests
scripts/test.sh         # the above plus evaluation tests
make check              # same as scripts/check.sh, where GNU make exists
```

`scripts/env.sh` generates `.build/libraries` (Agda 2.9 lists absolute
paths to `.agda-lib` files, one per line) and exports `AGDA`,
`SIGMA_FLAGS`.  Interfaces (`*.agdai`) are cached next to the sources and
ignored by git.

## Testing strategy

1. **Type checking** — the primary verification method.  A theorem that
   does not type check does not exist.  `scripts/check-modules.py` first
   confirms that `Everything.agda` imports every module on disk, so no
   module escapes the build.
2. **Ground tests** — `Sigma/Tests/Runnable.agda`, whose eight `refl`
   proofs are evaluated by the type checker.
3. **Evaluation harness** — `tests/run_tests.py` normalises closed terms
   through Agda's interaction protocol and compares them with expected
   shapes, because no GHC backend is assumed.
4. **Fresh-clone check** — `scripts/check-clone.sh` clones the repository into
   a temporary directory, builds it with the toolchain and runs the tests.
   It found that the generated API index was committed with CRLF (Python's
   text-mode stdout translates newlines on Windows), which made `check.sh`
   fail for anyone cloning the repo; the generator now writes bytes.
