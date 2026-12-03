# Same Game research audit and replay

The accompanying report is dated 3 December 2026. Start with pages 1–3 for the correction, 8–12 for the analytic deductions, and 15–18 for the recurrence proof and orbit counts. The report and scripts were prepared for this review. No code from the original project needs to be installed for the quick check.

## Quick check

Run these commands from the directory containing the extracted `audit` folder. Use Python 3.10+ without optimization so assertions run. The second check requires a C++17 compiler and performs 244,140,625 initial assignments.

```sh
python -B audit/check.py
mkdir -p tmp
g++ -O3 -std=c++17 audit/factored_sieve.cpp -o tmp/factored
tmp/factored <audit/active25.log >tmp/factored.log
diff -u audit/factored.log tmp/factored.log
python -B audit/powers.py
python -B audit/orbit_correction.py
python -B audit/boundary.py >tmp/boundary.csv
```

For direct maximal-run play of the fifth power run `python -B audit/powers.py --fifth`. This optional test caches 5,599,230 strings. The record is in `fifth.log`. The interval calculation for all eight powers runs in the default command. The algebraic tests use exact integers or rational numbers. The logarithmic lower bound in the boundary cross-check uses floating point with tolerance 1e-7. The paper proof of that bound uses no rounding.

## Full input

Use the original `samegame-handoff-2026-12-03.zip`, SHA-256 `6c581970a3ccd0df2b103e7fc5ba0685d05de50daa3a4f2fde136ec26704c061`. Its author’s papers and source bundle are separate. Unzip into the current directory to obtain `samegame-handoff/`. Unzip `samegame-handoff/original_handoff/Same-Game-context-checkpoint_3.zip` into `nested/` to obtain `nested/research/`. The following examples assume Bash, GCC/G++, Python, NumPy, SymPy, and OpenMP for the parallel run. Use a fresh temporary directory for data regeneration. An exact comparison of hash manifests only applies before any copies are changed.

```sh
mkdir -p tmp
cp audit/{inventory,recover,bridge,orbit_correction,powers}.py tmp/
cp audit/{delayed15.txt,wstat19.txt,fresh*.ck} tmp/
python -B tmp/inventory.py upload/samegame-handoff-2026-12-03.zip
python -B tmp/recover.py samegame-handoff
python -B tmp/bridge.py samegame-handoff
diff -u audit/mask-counts.csv tmp/mask-counts.csv
python -B audit/nested_checks.py nested/research
```

The inventory script expects the ZIP under `upload/` in that example. The other scripts take extracted directories. The two fourth-order cumulant inputs in `bridge.py` come from LC004. The polynomial check is conditional on them.

## Active census and recurrence lower bound

```sh
g++ -O3 -std=c++17 -march=native nested/research/active_necklace.cpp -o tmp/necklace
tmp/necklace 22 >tmp/serial22.log
python -B audit/parallel_active.py nested/research tmp
g++ -O3 -std=c++17 -fopenmp -march=native -Inested/research tmp/parallel.cpp -o tmp/parallel
OMP_NUM_THREADS=8 tmp/parallel 25 >tmp/active25.log
diff -u audit/active25.log tmp/active25.log
g++ -O3 -std=c++17 -march=native nested/research/gauss_order.cpp -o tmp/sieve
tmp/sieve tmp/active25.log 18 7 6 -1 >tmp/sieve.log
tmp/sieve tmp/active25.log 19 5 6 -1 >tmp/sieve19.log
diff -u audit/sieve.log tmp/sieve.log
diff -u audit/sieve19.log tmp/sieve19.log
python -B nested/research/gauss_lift.py tmp/active25.log tmp/sieve.log 7 --level 3 --unique-trace
python -B audit/lift18_check.py
python -B audit/quadratic.py nested/research tmp/sieve19.log 5
```

The direct C++ factored test above independently generates the degree-19 candidates with the required factor. The Python route starts from the unrestricted degree-19 residues. Both use the same 25 activity counts. The wrapper only changes how the necklace generator partitions its work. To avoid OpenMP, run the serial command at 25. No result here has been kernel-checked in Lean.

## Physical census

The eleven fresh checkpoint files are included. To regenerate them, use a **new** directory. The program appends batches and can silently reuse old work. Large runs need substantial memory and time. Thread count and batch order may vary.

```sh
dir=$(mktemp -d)
cp audit/{recover.py,wstat19.txt} "$dir/"
g++ -std=c++17 -O3 -march=native -pthread samegame-handoff/code/part1/census4.cpp -o tmp/census
for n in 15 18 19 22 23 26 27 29; do
  tmp/census "$n" $(((n+3)/2)) 1400 2 7 "$dir/fresh$n.ck"
done
tmp/census 30 17 980 4 7 "$dir/fresh30.ck"
tmp/census 32 18 1000 5 7 "$dir/fresh32.ck"
tmp/census 33 18 1400 4 7 "$dir/fresh33.ck"
python -B "$dir/recover.py" samegame-handoff
diff -u audit/cyclic-counts.csv "$dir/cyclic-counts.csv"
```

The combined table covers lengths 4–36. Other rows use the submitted batches. The length-36 modular check uses the following commands. The half-turn program is from the inner checkpoint. The third- and sixth-turn tests use the new interval code.

```sh
g++ -O3 -march=native nested/research/twisted_square.cpp -o tmp/twist
tmp/twist 18 >tmp/twist18.log
g++ -O3 audit/symmetry.cpp -o tmp/symmetry
awk '{print $7,$10}' tmp/twist18.log | tmp/symmetry
```

## Powers, orbit corrections and selected additional tests

```sh
g++ -O3 nested/research/delayed_powers.cpp -o tmp/delayed
tmp/delayed 15 >tmp/delayed15.txt
tmp/delayed 20 >tmp/delayed20.tmp
python -B nested/research/delayed_powers.py tmp/delayed20.tmp 20
python -B tmp/orbit_correction.py tmp/delayed20.tmp
diff -u audit/orbit-corrections.csv tmp/orbit-corrections.csv
g++ -O3 -march=native audit/exception_search.cpp -o tmp/search
tmp/search <tmp/delayed15.txt
export PYTHONPATH="$PWD/samegame-handoff/code/part4:$PWD/samegame-handoff/code/part5:$PWD/samegame-handoff/code/part9"
python -B samegame-handoff/code/part5/lemx.py 11
python -B samegame-handoff/code/part5/thm3.py
python -B samegame-handoff/code/part4/dual.py 11
python -B samegame-handoff/code/part11/hardblock.py
python -B samegame-handoff/code/part9/pda.py
python -B samegame-handoff/code/part1/freecount2.py 600
g++ -O3 samegame-handoff/code/part4/fam.cpp -o tmp/fam
tmp/fam 8
g++ -O3 -march=native samegame-handoff/code/part5/wstat.cpp -o tmp/wstat
tmp/wstat 19
gcc -O3 -march=native samegame-handoff/code/part9/irr3.c -o tmp/irr3
for n in 15 16 17; do tmp/irr3 "$n"; done
```

## Scope

`inventory.csv` covers the 582 outer and 122 inner entries. `github-branches.csv` is the comparison snapshot at the main commit recorded in the report. The fresh files, adjacent logs and CSV files are inputs and receipts, not claims of independent implementations. Rerunning every historic script, reconstructing the missing preceding growth certificate and computing a second complete length-36 census are outside the verified results. `report.py` regenerates the PDF with ReportLab and the DejaVu fonts in a standard Linux font directory.
