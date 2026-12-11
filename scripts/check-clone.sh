#!/usr/bin/env bash
# Reproducibility check: clone this repository into a temporary directory,
# build it there with the current toolchain, and run the full check.
#
# This catches problems that a working tree hides: files that are not
# versioned, platform-dependent line endings, and stale generated files.
# It found (and now guards against) a CRLF/LF mismatch in
# `docs/api-index.md`.
#
# Usage: scripts/check-clone.sh
set -euo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
WORK="${TMPDIR:-/tmp}/sigma-clone-$$"
TOOLCHAIN="${SIGMA_TOOLCHAIN:-$ROOT/.toolchain}"

cleanup() { rm -rf "$WORK"; }
trap cleanup EXIT

echo "== cloning into $WORK"
git clone -q "$ROOT" "$WORK"

cd "$WORK"
export SIGMA_TOOLCHAIN="$TOOLCHAIN"

echo "== type checking a fresh clone"
./scripts/check.sh

echo "== running the tests from the clone"
# `env.sh` resolves the toolchain (from SIGMA_TOOLCHAIN) and the library file
# for *this* checkout, so the harness gets explicit paths.
# shellcheck source=./env.sh
source "$WORK/scripts/env.sh" >/dev/null
PYTHON=python3
command -v "$PYTHON" >/dev/null 2>&1 || PYTHON=python
"$PYTHON" tests/run_tests.py --no-typecheck --agda "$AGDA" --libs "$SIGMA_LIBRARIES"

echo "== the clone builds and passes"
