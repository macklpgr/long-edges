#!/bin/sh
# Replay the exact computations and each project proof file from source.
set -eu
cd "$(dirname "$0")/.."
: "${MATHLIB_ROOT:?Set MATHLIB_ROOT to the compiled checkout described in lean/README.md}"
shasum -a 256 -c SHA256SUMS
python3 -B checks/run.py
work=$(mktemp -d "${TMPDIR:-/tmp}/long-edges-verify.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
python3 -B lean/replay.py > "$work/current.txt" || {
    cat "$work/current.txt"
    exit 1
}
# The first line names the host platform. The runner checks the Lean commit.
tail -n +2 "$work/current.txt" > "$work/current-portable.txt"
tail -n +2 evidence/lean.txt > "$work/expected.txt"
diff -u "$work/expected.txt" "$work/current-portable.txt"
tail -1 "$work/current.txt"
