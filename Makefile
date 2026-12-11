# Sigma Infinity — build orchestration
#
# GNU make is *not* required: every target delegates to scripts/, which work
# with plain bash (MSYS/Git Bash on Windows, or any POSIX shell).  On a
# machine without GNU make, run:
#
#     scripts/check.sh      # type check everything
#     scripts/test.sh       # type check + evaluation tests
#
# With make available, `make check` is the canonical command.

SHELL := /bin/bash

.PHONY: all check test check-fresh check-clone bootstrap clean

all: check

## Type check the whole formalisation (fast path: reuse .agdai interfaces).
check:
	./scripts/check.sh

## Type check + run the evaluation harness.
test:
	./scripts/test.sh

## Clone the repository into a temporary directory and build it there.
## Catches unversioned files, line-ending drift and stale generated files.
check-clone:
	./scripts/check-clone.sh

## Ignore cached interfaces and re-check from scratch (slow).
check-fresh:
	./scripts/check.sh --fresh

## Download the pinned Agda 2.9.0 + agda-stdlib 2.4.1 toolchain.
bootstrap:
	./scripts/bootstrap.sh

## Remove build artefacts (keeps the toolchain).
clean:
	find agda -name '*.agdai' -delete
	rm -rf .build
