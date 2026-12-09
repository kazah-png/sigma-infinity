#!/usr/bin/env bash
# Run the test harness: type checks plus evaluation of closed expressions.
set -euo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
# shellcheck source=./env.sh
source "$ROOT/scripts/env.sh"
cd "$ROOT"
exec python tests/run_tests.py "$@"
