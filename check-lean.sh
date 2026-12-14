#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
LEAN="${LEAN:-lean}"
"$LEAN" --version
for cert in Lean/*.lean maeda/Lean/*.lean partition-parity/Lean/*.lean; do
  printf '\n=== %s ===\n' "$cert"
  "$LEAN" "$cert"
done
