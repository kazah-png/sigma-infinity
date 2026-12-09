#!/usr/bin/env bash
# Shared environment for the Sigma Infinity build scripts.
# Resolves the repository root, the local Agda toolchain and the Agda standard library,
# and writes an Agda "libraries" file pointing at both.
set -euo pipefail

SIGMA_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
export SIGMA_ROOT

# Toolchain location. Override with SIGMA_TOOLCHAIN=/path/to/toolchain
export SIGMA_TOOLCHAIN="${SIGMA_TOOLCHAIN:-$SIGMA_ROOT/.toolchain}"

if [ -x "$SIGMA_TOOLCHAIN/agda/agda.exe" ]; then
  AGDA="$SIGMA_TOOLCHAIN/agda/agda.exe"
elif [ -x "$SIGMA_TOOLCHAIN/agda/agda" ]; then
  AGDA="$SIGMA_TOOLCHAIN/agda/agda"
elif command -v agda >/dev/null 2>&1; then
  AGDA="$(command -v agda)"
else
  echo "error: no Agda executable found. Run scripts/bootstrap.sh, or set SIGMA_TOOLCHAIN." >&2
  exit 127
fi
export AGDA

STDLIB_LIB="$(ls "$SIGMA_TOOLCHAIN"/stdlib/standard-library.agda-lib 2>/dev/null | head -1 || true)"
if [ -z "$STDLIB_LIB" ]; then
  echo "error: Agda standard library not found under $SIGMA_TOOLCHAIN/stdlib." >&2
  echo "       Run scripts/bootstrap.sh." >&2
  exit 127
fi
export STDLIB_LIB
export STDLIB_SRC="$SIGMA_TOOLCHAIN/stdlib/src"

# Agda's "libraries" file: one absolute path to a .agda-lib file per line.
# Generated on every invocation so the repository stays portable.
mkdir -p "$SIGMA_ROOT/.build"
case "$(uname -s)" in
  MSYS*|MINGW*|CYGWIN*)
    to_native() { cygpath -w "$1"; }
    ;;
  *) to_native() { printf '%s' "$1"; } ;;
esac
{
  to_native "$SIGMA_ROOT/agda/sigma-infinity.agda-lib"
  echo
  to_native "$STDLIB_LIB"
  echo
} > "$SIGMA_ROOT/.build/libraries"
export SIGMA_LIBRARIES="$SIGMA_ROOT/.build/libraries"

# Agda prints unicode; make sure the Windows console can encode it.
if command -v chcp.com >/dev/null 2>&1; then
  chcp.com 65001 >/dev/null 2>&1 || true
fi

# Common flags: project library + stdlib, UTF-8 safe output on Windows consoles.
SIGMA_FLAGS=(--library-file="$SIGMA_LIBRARIES" -l sigma-infinity --warning=noUnsupportedIndexedMatch)
export SIGMA_FLAGS
