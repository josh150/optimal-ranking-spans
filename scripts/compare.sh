#!/bin/bash
# Use a fresh checkout on Linux with bubblewrap for sandboxed comparison.
set -euo pipefail
cd "$(dirname "$0")/.."
if [[ ${1:-} == --local-macos && $(uname -s) == Darwin && $# == 1 ]]; then
  echo 'Local macOS diagnostic only. Comparator sandbox disabled for this trusted checkout.'
  exec lake comparator --config comparator.json --paranoid --inadvisably-no-sandbox
fi
if [[ $# != 0 ]] || ! command -v bwrap >/dev/null; then
  echo 'Use Linux with bubblewrap, or pass --local-macos on a trusted Mac checkout.' >&2
  exit 1
fi
exec lake comparator --config comparator.json --paranoid
