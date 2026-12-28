#!/bin/sh
set -eu
cd "$(dirname "$0")"
lean_bin=${LEAN:-lean}
version=$("$lean_bin" --version)
case "$version" in
  "Lean (version 4.19.0,"*) ;;
  *) echo "Lean 4.19.0 required. Found $version" >&2; exit 1 ;;
esac
echo "$version"
python3 -B check.py
"$lean_bin" -j1 -DwarningAsError=true Cut.lean
"$lean_bin" -j1 -DwarningAsError=true Gap.lean
echo "All Python and Lean checks passed."
