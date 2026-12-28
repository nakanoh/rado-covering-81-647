#!/usr/bin/env bash
set -euo pipefail
export LEAN_NUM_THREADS=1
ulimit -s 65536

# leanchecker expands a module prefix to all its compiled submodules.
log=$(mktemp)
trap 'rm -f "$log" "$log.expected"' EXIT
for prefix in Rado Solution Challenge; do
  leanchecker --verbose "$prefix" | tee -a "$log"
done

# Missing oleans must fail even if another module under the same prefix exists.
git ls-files -- '*.lean' | sed -e 's/\.lean$//' -e 's|/|.|g' | LC_ALL=C sort > "$log.expected"
sed -n 's/^replaying //p' "$log" | LC_ALL=C sort | diff -u "$log.expected" -
echo "Checked all $(wc -l < "$log.expected") modules."
