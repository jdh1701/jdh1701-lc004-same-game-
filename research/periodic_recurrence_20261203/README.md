# Winning words, active periods and eventual recurrences

3 December 2026 · John D. Holden III · LC004 research branch

- [Findings since the handoff](LC004-Findings-for-Co-Researcher.pdf) is written for the collaborating researcher.
- [Comprehensive paper](LC004-Comprehensive-2026-12-03.pdf) gives the proofs, prior project context and evidence boundaries.
- [Editable manuscript sources](LC004-Paper-Sources.zip) includes the build scripts.
- [Original review](audit/Same-Game-Research-Audit.pdf) and [preserved first replay](Same-Game-Replay.zip) record the earlier stage. Their order floor of 23 is superseded below.

The original game deletes an entire maximal constant run of at least two letters. A word is active if at least one positive power wins. The two counts differ. The general ternary enumeration, full growth and density questions remain open in the verified record.

## Results and attribution

The nested checkpoint supplied six exceptional templates, a periodic phase chart and the earlier order-21 sieve. The external ZIP is identified by SHA-256 in [the original replay guide](audit/README.md) and has not been redistributed here. The earlier LC004 volume already gives an effective cofinality theorem, rationality implying exponential density one, and the defect criterion. The present analysis sharpens the return threshold, corrects the primitive-root decomposition, proves the Hamming boundary inequality and normalized-loss obstruction, and raises the recurrence order floor to 25.

The [successful family proof](https://github.com/jdh1701/jdh1701-lc004-same-game-/actions/runs/47178109758) at `bcc56c8f1421478a3f93e06467f2f50eb0b65a27` proves an exact spectrum at every length from 15, verifies individual repair witnesses and proves partial color projection. [PeriodicRepair.lean](PeriodicRepair.lean) connects these results to maximal-run play. [Arithmetic.lean](Arithmetic.lean) covers the finite quadratic classification and order bookkeeping with explicit hypotheses. [The seed run](lean-run.txt) and [the extended run](lean-family.txt) preserve selected output.

The [final Lean run](https://github.com/jdh1701/jdh1701-lc004-same-game-/actions/runs/47178810150) at `83e0eb39dac973a414b762187e443cc075fb69b3` rechecks those files and [ReturnChain.lean](ReturnChain.lean). The theorem `LC004.ReturnChain.close` checks the noncommutative group identity in the sharper stabilization argument. Its [axiom report](lean-chain.txt) lists only propext and Quot.sound. The reduction from signed words and the residue bound remain paper proofs. The [phase-chart replay](root-formula.log) recovers the two scalar sequences through 12 and checks all six exceptional spectra.

The recurrence bound combines paper proofs with finite C++ computations. No theorem asserts those enumeration totals as Lean-verified facts. Both searches use the same census, rotation condition and root bounds. The full table is [active27.txt](active27.txt). Read [degree20-all-five.log](degree20-all-five.log), [degree21-five.log](degree21-five.log) and [quotient.log](quotient.log) together.

## Reproduce from this directory

Use Python 3.10 or newer without optimization and GCC with C++17 and OpenMP. The large steps perform billions of assignments. Keep assertions enabled. No third-party ZIP is needed for the main results.

```sh
python3 -B verify.py
python3 -B return_chain.py > /tmp/lc004-returns.txt
diff -u return-chain.log /tmp/lc004-returns.txt
python3 -B root_formula.py 12 > /tmp/lc004-roots.txt
diff -u root-formula.log /tmp/lc004-roots.txt
bash replay.sh                 # two arithmetic programs using the supplied table
bash replay.sh census          # also regenerate the table and orbit statistics
```

The quick check verifies consistency, provenance, precomputed counts and a physical trace. It does not repeat the large runs. In the second arithmetic implementation the input is read twice from a regular file. Use redirection as in the script. Each run compares survivor counts at every modulus. A failed development version of the derivative index was detected by the degree-19 regression. The retained implementation passes that regression and agrees with literal finite differences in all six final rows.

The shorter 26-entry degree-20 search at prime five hit a configured resource limit with 46,282 candidates. Its [log](degree20-short-unresolved.log) is a negative control. Only the separate complete searches can be used for exclusion. For the earlier order floors and the negative control, after compiling `extend.cpp` as `/tmp/lc004-extend`, run

```sh
/tmp/lc004-extend 4 < audit/active25.log     # replicate the degree-19 factor rows
/tmp/lc004-extend 2 < active26.txt          # unrestricted degree 19 at seven
/tmp/lc004-extend 3 < active26.txt          # degree-20 factor rows at five
/tmp/lc004-extend 7 < active26.txt          # unresolved shorter-input control
```

The optional second chart implementation requires the collaborator's unmodified nested source directory. The recorded [second output through 27](active27-second.txt) matches every row. It omits the reflection reduction and changes the iteration order in the monotone closure. The script generates a private build directory, keeping the source archive separate.

```sh
tmp=$(mktemp -d)
python3 -B second_activity.py /path/to/nested/research "$tmp"
g++ -O3 -std=c++17 -march=native -fopenmp "$tmp/parallel.cpp" -o "$tmp/independent"
OMP_NUM_THREADS=8 "$tmp/independent" 26 >"$tmp/second26.txt"
diff -u active26.txt "$tmp/second26.txt"
OMP_NUM_THREADS=8 "$tmp/independent" 27 >"$tmp/second27.txt"
diff -u active27.txt "$tmp/second27.txt"
```

## Lean replay from the repository root

```sh
lake exe cache get
lake build LC004.FusionStack
for f in research/periodic_recurrence_20261203/*.lean; do
  lake env lean -DwarningAsError=true "$f" || exit 1
done
python3 scripts/check_provenance.py
```

The research modules are checked separately to preserve the existing main import tree. The original review records 79 pre-review branch tips. That snapshot predates this research branch. The source ZIP, older controller tables and earlier manuscript volumes are not bundled into this directory.
