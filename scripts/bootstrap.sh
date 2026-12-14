#!/usr/bin/env bash
# Install the Agda toolchain used by Sigma Infinity into .toolchain/.
#
# Pinned versions (the ones this repository was developed and verified with):
#     Agda          2.9.0
#     agda-stdlib   v2.4.1
#
# The script downloads the official Agda release binary (no GHC required to
# type check) and the standard library sources.  Nothing is written outside
# the repository.
set -euo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
TC="${SIGMA_TOOLCHAIN:-$ROOT/.toolchain}"
AGDA_VERSION=2.9.0
STDLIB_TAG=v2.4.1

mkdir -p "$TC"
cd "$TC"

case "$(uname -s)" in
  Linux*)               AGDA_ASSET="Agda-v${AGDA_VERSION}-linux.tar.xz" ;;
  Darwin*arm64*)        AGDA_ASSET="Agda-v${AGDA_VERSION}-macOS-arm64.tar.xz" ;;
  Darwin*)              AGDA_ASSET="Agda-v${AGDA_VERSION}-macOS-x64.tar.xz" ;;
  MSYS*|MINGW*|CYGWIN*) AGDA_ASSET="Agda-v${AGDA_VERSION}-win64.zip" ;;
  *) echo "unsupported platform: $(uname -s)" >&2; exit 1 ;;
esac

if [ ! -d agda ]; then
  echo "== downloading $AGDA_ASSET"
  curl -sSL -o agda-download "https://github.com/agda/agda/releases/download/v${AGDA_VERSION}/${AGDA_ASSET}"
  mkdir -p agda
  case "$AGDA_ASSET" in
    *.zip)
      # the Windows asset contains `agda.exe` at the top level.
      # `unzip` is not always present (Git Bash on the GitHub windows runner
      # has no `unzip`), so fall back to Python's zipfile and then PowerShell.
      if command -v unzip >/dev/null 2>&1; then
        unzip -o -q agda-download -d agda
      elif command -v python >/dev/null 2>&1; then
        python -m zipfile -e agda-download agda
      else
        powershell.exe -NoProfile -Command "Expand-Archive -Force agda-download agda"
      fi
      ;;
    *.tar.xz)
      # the Linux/macOS assets contain the bare binary, with no top-level
      # directory: do *not* use --strip-components here
      tar xJf agda-download -C agda
      chmod +x agda/agda
      ;;
  esac
  rm -f agda-download
fi

if [ ! -d stdlib ]; then
  echo "== downloading agda-stdlib $STDLIB_TAG"
  curl -sSL -o stdlib.tar.gz "https://codeload.github.com/agda/agda-stdlib/tar.gz/refs/tags/${STDLIB_TAG}"
  mkdir -p stdlib
  tar xzf stdlib.tar.gz -C stdlib --strip-components=1
  rm -f stdlib.tar.gz
fi

echo "== toolchain ready in $TC"
"$TC/agda/agda" --version 2>/dev/null || "$TC/agda/agda.exe" --version
