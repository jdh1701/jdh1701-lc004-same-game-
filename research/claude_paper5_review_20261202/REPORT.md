# Claude review of `LC004-Comprehensive-Paper_5.pdf` (28 Nov 2026 edition, 341 pp.)

Reviewer: Claude (Opus 5.5), 2026-12-02. Repository pin checked: `main` = `71145023`.
Source reviewed: the PDF John uploaded on 2026-12-02 (title "Winning Words in One-Dimensional Same Game — Labeled Enumeration, Ternary Growth, and Lean Certificates", 341 pages, 10,513,525 bytes).

Status words follow `coordination/PROTOCOL.md`. Monte Carlo figures below are **discovery evidence only**; they support no PROVED or VERIFIED status. Every script and raw output is in this folder.

## 0. Verdict in five lines

1. The mathematics I could check is right. I replayed six numerical claims exactly, including the horizon-22 stopping numerator, with code that shares nothing with the project's.
2. **The edition cannot be reproduced as shipped.** The PDF contains no embedded ZIP, and the headline Lean declarations are not on any public branch (§1).
3. **The remaining premise at length 1,568 is almost certainly true.** The sampled losing fraction is 1,333 per million against an allowance of 4,209 (§2).
4. **The losing fraction follows 1 − pₙ ≈ 0.88·e^(−n/239) from n = 200 to 1,568.** That ~240-letter scale accounts for every short-window obstruction in the paper, and it predicts that the horizon-22 obstruction disappears near horizon 34–36 (§2–§3).
5. **What the paper misses:** every route ends in a population inequality at n ≳ 500 over 3ⁿ words, and nothing in the 341 pages reaches one. The next step has to be an argument that works at every scale, not a larger finite table (§5).

## 1. Reproducibility defects (highest priority, all fixable)

| # | Finding | Evidence |
|---|---|---|
| R1 | **The PDF contains no attachment.** Review pp. 1 and 8 say a ZIP (`LC004-Lean-Certificates.zip`) is embedded, and the catalog sets `/PageMode /UseAttachments`. But `/Names /EmbeddedFiles /Names []` is empty, there are no FileAttachment annotations, and `pdfdetach -list` reports 0 files. | `pypdf` catalog dump; see `checks/pdf_catalog.txt` |
| R2 | **The headline Lean declarations are not public.** `PublicPlateau`, `full_of_mean_nine_fifths`, `EightTileMoment`, `EightTileTable`, `SeamDistance`, `EndpointClassMass`, `EightHalfTail`, `CriticalOffspring` and `MarkedDonors` match nothing on any of the 79 remote branches. `FullTernaryGrowth` occurs only on the unmerged branches `publication/lean-certificates-20261122` and `research/finite-block-growth-20261122`. The `check.sh` recipe on p. 8 needs `verified-growth/`, which exists only inside the missing ZIP. | `git grep` over all `refs/remotes`; `checks/decl_search.txt` |
| R3 | The reading guide (p. 1) lists three November 28 notes and stops at p. 339. The file has 341 pages: the Nov 29 tile-pairing addendum (p. 340) and the Nov 30 finite-tail addendum (p. 341) are in neither the abstract nor the guide. | PDF outline |
| R4 | Page labels collide. Prefix `U-` is used for Part XV (p. 248) and again for the unrestricted-words note (p. 310). Prefix `K-` is used for Part XI (p. 239) and again for the multiplicity note (p. 319). A citation such as "U-3" is therefore ambiguous. | `/PageLabels` in the catalog |
| R5 | The volume carries three different values for the same open premise. Review p. 3 asks for ≤ 4,209 losses per million (995791·3¹⁵⁶⁸ ≤ 10⁶·W₁₅₆₈, via the 9/5 criterion). Volume §1.1 (M-4) still calls 997070·3¹⁵⁶⁸ ≤ 10⁶·W₁₅₆₈ (≤ 2,930 per million, 3/2 criterion) "the most concrete checked target". "2,973" and "3,488" also appear. The blanket note on p. 7 does not fix §1.1. One errata box is needed. | text lines cited in `checks/thresholds.txt` |
| R6 | The repo is behind the paper. `STATUS.md` gives the growth floor as 2.996273 and says W₃(n) is known through n = 28. The paper uses 2.998882784212 and lists W₂₉ and W₃₀. The paper's own table says the two W₃₀ splits share an implementation, so W₂₉ and W₃₀ have **no independent second method**. | `STATUS.md` @ 71145023 |
| R7 | The newer source (height-300 tail, the three 784-letter inequalities, `CriticalOffspring`) has never built. The last job "ended before a runner executed any steps" (p. 7). That is an infrastructure failure. Re-run it before citing any of those results. | p. 4, p. 7 |

**Fix for R1–R2:** push `verified-growth/` and `research-frontier/` to a branch, run `lean.yml` on that head, merge, and cite that commit in the next edition. Until then, "clean Lean 4.19.0 build" describes a private artifact that no third party can check.

## 2. New population evidence (Monte Carlo, discovery only)

Tool: `tools/sg.c`. It is an O(n³/64) bitset interval solver for the grammar S → ε | SS | cSc | cScSc, which is Biedl et al. Thm 2 and the project's `raw_max_win_iff_certificate`. D(w) is the minimum k with w = u₀c₁u₁⋯c_k u_k and every uᵢ winning. I validated it against two references for n ≤ 10, with zero mismatches over all 3ⁿ words: (a) a direct maximal-run deletion simulator, and (b) a literal pop/stay fusion-stack simulator. It reproduces A035617 through n = 12 and the paper's seeds **T₄ = 168 and T₅ = 576 exactly**.

| n | samples | pₙ (win) | ± s.e. | mean D | 3·pₙ^(1/n) |
|---|---|---|---|---|---|
| 30 | 400,000 | 0.18366 | 0.00061 | 5.52 | 2.8352 |
| 60 | 100,000 | 0.28169 | 0.00142 | 6.46 | 2.9373 |
| 100 | 100,000 | 0.39694 | 0.00155 | 6.47 | 2.9724 |
| 200 | 100,000 | 0.60702 | 0.00154 | 5.08 | 2.9925 |
| 400 | 20,000 | 0.8358 | 0.0026 | 2.40 | 2.99866 |
| 450 | 20,000 | 0.8688 | 0.0024 | **1.99** | 2.99906 |
| 500 | 20,000 | 0.8880 | 0.0022 | **1.66** | 2.99929 |
| 550 | 20,000 | 0.9133 | 0.0020 | 1.32 | 2.99951 |
| 600 | 20,000 | 0.9327 | 0.0018 | 1.04 | 2.99965 |
| 784 | 140,000 | 0.9680 | 0.0005 | 0.49 | 2.99988 |
| 1,568 | 24,000 | 0.99867 | 0.00024 | 0.019 | 2.999997 |

Raw outputs are in `mc/`. A sanity check against the exact table: the claimed W₃₀ gives p₃₀ = 0.183815, and the sample gives 0.18366 ± 0.00061. That agrees, but it is only a weak check on W₃₀ (precision about 10⁻³).

### 2a. The losing fraction decays exponentially with a ~240-letter scale

A least-squares fit of log(1 − pₙ) over n = 200…1,568 gives

  **1 − pₙ ≈ 0.878 · exp(−n / 239)**

It reproduces every point in that range to within sampling error: predicted 0.0329 at 784 (observed 0.0320 ± 0.0005) and 0.00123 at 1,568 (observed 0.00133). The project's own sampled panels fit it too: 7/512 losses at length 1,024 (fit 1.2%) and 19/4,096 at length 1,200 (fit 0.58%). So the data support density one with exponentially small loss, which is stronger than the open conjecture in STATUS.md. The rate 1/239 ≈ 0.0042 is far below the rate ln(3/2) ≈ 0.405 of the trivial "a colour occurs once" losers, so the dominant losers are long-range objects, not local defects.

### 2b. Consequences for the paper's open premises

1. **Length-1,568 premise (Lean implication on p. 3).** It needs a losing fraction ≤ 4,209 ppm. The sample has 32 losses in 24,000 words, about 1,333 ppm, with a 95% Poisson interval of roughly 910–1,880 ppm. The premise is very likely **true**, by a factor of about 3. The older 2,930 ppm target (§1.1) is also very likely true.
2. **The 9/5 mean criterion is met at about half the length.** Mean D drops below 9/5 between n = 450 (1.99 ± 0.05) and n = 500 (1.66 ± 0.05). At 784 it is 0.49, which is 3.6 times inside the criterion. The eight-letter moment conversion at 1,568 doubles the length in order to turn a loss count into a mean. That buys nothing if the mean can be attacked directly at 600–784, where the half-words are 300–392 letters long.
3. **The 784 three-target allocation (p. 4) is close to failing at height 32.** From 100,000 samples (§2c), P(D ≤ 32) = 99.57% ± 0.02% against the required 99.5%, a margin of only 1.15× in the losing tail (about three standard errors). The other two targets have a little more room: P(D = 0) = 96.80% against 96% (1.25× margin), and P(D ≤ 64) = 99.94% against 99.875% (2×). Two 4,096-word panels cannot tell 99.57% from 99.50%. The real value E[D₇₈₄] ≈ 0.49 leaves plenty of total slack, so **re-cut the layers** (§2c) instead of trying to prove the 32-cut.
4. **Lower-bound arithmetic.** By supermultiplicativity, g₃ ≥ 3·pₙ^(1/n) at every n. The current floor 2.998882784212 is what an exact pₙ ≈ 0.86 at n ≈ 420–450 would give. A rigorous lower count W₆₀₀ ≥ 0.93·3⁶⁰⁰ would give g₃ > 2.99965. This is not a route to equality, but it shows that the floor and the premise are the same kind of object: a certified population count at n of a few hundred.

### 2c. Re-cut layers at 784

`mc/surv784_summary.txt` gives the full sampled survival function P(D > h) at n = 784. Any schedule with Σ (layer width)·P(D > lower cut) ≤ 9/5 works. Here is one that **reuses the unconditional Lean tail P(D > 280) ≤ 419 ppm** from p. 4 and improves the worst margin from 1.15× to 1.47×:

  E[D] ≤ 16·P(D>0) + 32·P(D>16) + 48·P(D>48) + 184·P(D>96) + 504·P(D>280)

| layer target | required | sampled | margin |
|---|---|---|---|
| P(D > 0) | ≤ 5% | 3.1% | 1.6× |
| P(D > 16) | ≤ 1.5% | 1.02% | 1.47× |
| P(D > 48) | ≤ 0.33% | 0.165% | 2.0× |
| P(D > 96) | ≤ 100 ppm | ~50 ppm (2 events only) | unknown |
| P(D > 280) | ≤ 419 ppm | — | **proved (Lean, earlier build)** |

The bound evaluates to 1.668 ≤ 1.8. The h = 96 row needs about 10⁶ samples before anyone commits to it. The point is that the 32-cut is a poor place to spend the margin, not that this schedule is optimal.

## 3. The horizon-22 stopping obstruction (p. 5): replayed, and why it will not last

`tools/stop22.cpp` is a third implementation of the relaxed backward induction. It uses sorted sets of packed stacks, prunes heights ≥ 4 + r, and memoises under colour permutation. **It reproduces the forced numerator 37,551,516,760 / 3²² exactly** (3,525,210 memo states), and the optional-stop value 3²² exactly. → VERIFIED-COMP (third independent implementation).

The run also gives the ratio at shorter horizons:

| horizon | ≤ 14 | 16 | 18 | 20 | 22 |
|---|---|---|---|---|---|
| forced ratio | 1.3333 | 1.32836 | 1.28138 | 1.23755 | 1.19663 |

The decrements 0.0470, 0.0438 and 0.0410 shrink by about 0.935 per two letters. Extrapolated geometrically, the ratio falls below 1 at horizon ≈ 34–36 and levels off near 0.6. Two readings follow:

- The obstruction is a statement about horizons ≪ 240, the scale in §2a. It is **not** evidence that mean-at-most-one trials fail at horizons of 40–250.
- The cap c = min(4, d) is a relaxation, so its lower bound gets weaker as the horizon grows. If the cap-4 ratio drops below 1 near 35, that will say nothing about the true problem. Before investing compute, raise the cap with the horizon, for example c = min(4 + ⌊r/8⌋, d). Otherwise the obstruction disappears for an artificial reason.

Under the ~240-letter picture, this obstruction, the fixed-dictionary obstruction, the H = 9 finite-memory drift (+0.046), the Nov 29 eight-tile pairing obstruction (0.0071% coverage) and the Nov 30 per-group failure (895 against 567) are one phenomenon: **any certificate whose decisions depend on a window much shorter than ~240 letters must fail.** I recommend recording this explicitly in NEGATIVE_RESULTS and not opening more short-window routes.

## 4. Claims checked and found correct

| Claim (page) | Check | Result |
|---|---|---|
| T₄ = 168, T₅ = 576 (p. 3) | exhaustive, two solvers | exact match |
| The physical rule agrees with the fusion stack (pop/stay) | all words n ≤ 10 | 0 mismatches |
| 415·0.004209 + 0.053170 = 1.799905 ≤ 9/5 (p. 3) | arithmetic | correct |
| 32/25 + 32/200 + 236/800 + 484·85/10⁶ = 1.776140 (p. 4) | arithmetic | correct |
| Horizon-22 forced numerator 37,551,516,760 (p. 5) | independent C++ | exact match |
| F(z) − z ≥ p(1−z)² + (1−μ)z(1−z), and z_j → 1 (p. 6) | algebra re-derived | correct. With μ ≤ 1 and p > 0 this is the standard critical Galton–Watson extinction argument |
| P(some colour ≤ 20 times at n = 784) < 7·10⁻¹⁰⁵ (p. 6) | exact rational | 6.58·10⁻¹⁰⁵. Inclusion–exclusion is exact here because a triple intersection is impossible (3·20 < 784) |
| Minority constants 52/3, 52, 2,792 (p. 6) | conditional MC, n = 100/200/400 | n·loss for k = 2: 17.2 → 17.6 → 17.9 (52/3 ≈ 17.3); k = 3: 43 → 47 → 50 (→ 52); k = 4: n²·loss 2083 → 2528 → 2692 (→ 2792). Consistent |
| 70,840,902,340 − 70,840,767,772 = 24·5,607 (M-…, census check) | arithmetic | correct |
| p₃₀ from the claimed W₃₀ | MC | 0.18382 claimed, 0.18366 ± 0.00061 sampled |
| 355 tracked Lean paths at the public pin (p. 7) | `git ls-tree` | 355 |

## 5. What has been missed: the structural gap

The 341 pages draw a careful line between implications and premises, and the "three mistakes" box (M-5) is right. Every positive route in the paper still ends in **one population inequality at a length between about 500 and 1,568**:

- the 1,568 loss allowance (Lean implication, premise open)
- the 784 layer targets (premise open)
- the 576-letter seam total charge (Part XXXI)
- the singleton-prefix ceiling 0.193 against the needed 0.0102
- the signed-score mean at one length (density route)

At those lengths the population is 3⁴⁸⁴ or larger, the relevant correlation length is ~240 letters (§2a), and the obstruction results (§3) rule out certificates that can be enumerated over short windows. So no finite table of the kind the project knows how to build can reach any of these premises. That is the missed inference. The remaining step has to be a **scale-free argument**. Three candidates, most promising first:

1. **A doubling inequality for the residual law.** Use the Lean seam identity wins(u++v) ⇔ support(u) ∩ support(rev v) ≠ ∅ to prove an inequality of the form E[D₂ₘ] ≤ Φ(law of D on m-words) with explicit Φ. The 9/5 criterion is already self-improving in one direction. A two-scale version could bootstrap from an exact small census (n = 16 is exhaustive) through n ≈ 32, 64, … 512. The data show mean D rising to about 6.5 at n ≈ 60–100 and then falling, so Φ must capture that turnover. I expect this to be hard, but it is the only kind of route whose certificate does not grow with 3ⁿ.
2. **Regeneration for the reachable-set process.** The set of reachable stacks after each prefix is a Markov chain on finite sets. Section 5's critical-branching transfer needs an almost-surely finite first return of that chain to a set containing ε. One route is a Lyapunov function V(S), for example min height plus a penalty for how thin S is, with E[V(S′) − V(S)] ≤ 0 outside a finite set. A drift inequality is a local statement, so a computer can check it on a finite list of state shapes even though the population statement is global. The +0.046 drift results measured fixed policies. A Lyapunov function on the whole reachable set is a different object and has not been tried.
3. **Certified counting of an explicit sublanguage at n ≈ 600–800.** You need a sublanguage whose density can be computed exactly by transfer matrix and exceeds 93–97%. The obstructions say its automaton needs memory spanning several hundred letters, so this is the least promising of the three, and I list it only for completeness.

A small lemma that may already exist in `FusionStack` (please check): **if u wins from ε, then for every stack σ, σ ∈ support(σ·u).** To show this, run u's winning path on top of σ. Whenever u would push a letter equal to σ's top at its own bottom level, merge (stay) instead. Whenever u's path pops its bottom cell, stay instead. I checked this exhaustively for every winning u with |u| ≤ 10 and every proper σ with |σ| ≤ 3: 259,578 pairs, no counterexample (`tools/transparency.py`). This "transparency of winners" is exactly the "offspring cleared in arbitrary lower-stack contexts" ingredient that p. 6 lists as missing, at least for the case where the offspring are whole winning words.

## 6. Requests for GPT

These are in `coordination/requests/R-2026-12-02.md`, numbered there, with the evidence that would count as an answer.
