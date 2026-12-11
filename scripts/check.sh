#!/usr/bin/env bash
# Type check the whole formalisation.
#
# Usage: scripts/check.sh [--fresh]
#   --fresh  ignore existing .agdai interfaces and re-check everything
#            (slow: the standard library is re-checked too).
set -euo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
# shellcheck source=./env.sh
source "$ROOT/scripts/env.sh"

FRESH=()
if [ "${1:-}" = "--fresh" ]; then
  FRESH=(--ignore-interfaces)
fi

cd "$ROOT"
echo "== Agda: $("$AGDA" --version | head -1)"
echo "== type checking agda/Everything.agda"
"$AGDA" "${SIGMA_FLAGS[@]}" "${FRESH[@]}" agda/Everything.agda
echo "== type checking agda/Sigma/Tests/Runnable.agda (ground tests)"
"$AGDA" "${SIGMA_FLAGS[@]}" "${FRESH[@]}" agda/Sigma/Tests/Runnable.agda
echo "== checking that Everything.agda imports every module on disk"
PYTHON=python3
command -v "$PYTHON" >/dev/null 2>&1 || PYTHON=python
"$PYTHON" "$ROOT/scripts/check-modules.py"
echo "== OK"
