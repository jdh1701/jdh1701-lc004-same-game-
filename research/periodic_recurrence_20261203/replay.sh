#!/usr/bin/env bash
# Recreate the two new degree tests from the 27-entry census.
# Pass "census" to recompute all 27 activity counts as well.
set -euo pipefail
cd "$(dirname "$0")"
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
export OMP_NUM_THREADS=${OMP_NUM_THREADS:-8}
flags=(-O3 -std=c++17 -fopenmp -march=native)
if [[ ${1:-} == census ]]; then
  g++ "${flags[@]}" activity.cpp -o "$dir/activity"
  "$dir/activity" 27 >"$dir/a" 2>"$dir/log"
  diff -u active27.txt "$dir/a"
  diff -u activity27.log "$dir/log"
fi
g++ "${flags[@]}" extend.cpp -o "$dir/extend"
g++ "${flags[@]}" quotient.cpp -o "$dir/quotient"
"$dir/extend" 7 <active27.txt >"$dir/R20"
"$dir/extend" 8 <active27.txt >"$dir/R21"
"$dir/quotient" <active27.txt >"$dir/alt"
diff -u degree20-all-five.log "$dir/R20"
diff -u degree21-five.log "$dir/R21"
diff -u quotient.log "$dir/alt"
python3 -B verify.py
