#!/bin/sh
# Report proof counts and median check time for each example.
# Usage: scripts/bench.sh [runs]   (default 15 runs per file)
set -e
RUNS=${1:-15}
cargo build --release --quiet
BIN=target/release/attesa
printf "%-12s %12s %8s %9s %8s %12s\n" file obligations proven runtime failed median_ms
for f in examples/*.atsa; do
  json=$($BIN check "$f" --json || true)
  get() { printf "%s" "$json" | sed -n "s/.*\"$1\": \([0-9.]*\).*/\1/p" | head -1; }
  times=$(i=0; while [ $i -lt "$RUNS" ]; do
    $BIN check "$f" --json 2>/dev/null | sed -n 's/.*"total_ms": \([0-9.]*\).*/\1/p'
    i=$((i + 1))
  done | sort -n)
  median=$(printf "%s\n" "$times" | sed -n "$(( (RUNS + 1) / 2 ))p")
  printf "%-12s %12s %8s %9s %8s %12s\n" "$(basename "$f" .atsa)" "$(get obligations)" "$(get proven)" "$(get runtime_checked)" "$(get failed)" "$median"
done
