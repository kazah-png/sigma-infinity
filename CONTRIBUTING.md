# Contributing to Σ∞

## Ground rules

1. **No postulates.** Every claim must be proved. If a statement needs an
   assumption, put it in a record field and document it in
   `docs/limitations.md` (the proof-assumption registry).
2. **No `trustMe`, no `{-# NON_TERMINATING #-}`, no unsolved metas.**
   `scripts/check.sh` must pass.
3. **State scope honestly.** If a module only covers a fragment (finite
   ordinals, ordinals below ω², a limit rule taken as a parameter), say so
   in the module header, in `docs/`, and in the README.
4. **No fabricated results.** Never document a theorem, benchmark or CI run
   that has not been executed.

## Workflow

```bash
scripts/bootstrap.sh      # once: fetches Agda 2.9.0 + stdlib 2.4.1
scripts/check.sh          # type check everything
scripts/test.sh           # type check + evaluation tests
scripts/check-clone.sh    # before a release: build a fresh clone
```

Add new modules to `agda/Everything.agda` (and to the test module if they
carry ground tests). Keep module boundaries small and purposeful.

`scripts/check.sh` fails if a module exists on disk but is missing from
`Everything.agda` (`scripts/check-modules.py`), so a forgotten import cannot
slip through — that module would otherwise never be type checked.  It also
fails when `docs/api-index.md` is stale; regenerate it with

```bash
python3 scripts/gen-api-index.py > docs/api-index.md
```

## Style

- One concept per module; headers explain what is *not* claimed.
- Prefer the standard library's abstractions (`Star`, `WellFounded`,
  `Data.Nat.Properties`) over local reinventions.
- Every non-obvious proof step deserves a comment saying why it is true
  mathematically, not just what was done.
- Names: `x-y-z` for lemmas (`inc-spec-gen`), operators with `_`, and
  `ᵒ`/`ᵗ` suffixes for ordinal/time variants.

## Pull requests

- Describe the mathematical content, the module touched, and which
  verification obligations remain.
- Update `CHANGELOG.md` and, if scope changed, `docs/limitations.md`.
