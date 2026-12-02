# Monte Carlo and replay outputs (discovery evidence only)

All produced by `../tools/sg.c` (`gcc -O3 -march=native -o sg sg.c -lm`), xorshift64 RNG, seed given as last argument.

| file | command | note |
|---|---|---|
| `mc784.txt` | `sg mc 784 40000 4` | first build: no tail columns |
| `mc784b.txt` | `sg mc 784 30000 78` | with D>32 / D>64 / D>280 counts |
| (inline in REPORT) | `sg mc 784 30000 9` | p=0.966233, D>32:134, D>64:19, maxD 114 |
| `surv784a.txt`, `surv784b.txt` | `sg surv 784 20000 301/302` | full histogram "D count" |
| `surv784_summary.txt` | derived | survival function and layer schedules |
| `mc1568.txt`, `mc1568b.txt` | `sg mc 1568 12000 5/77` | 15 + 17 losses |
| `mcmid.txt` | `sg mc n 20000 1n`, n = 450…600 | mean-D crossover of 9/5 |
| (inline in REPORT) | `sg mc 30 400000 1`, `sg mc {60,100,200} 100000 2`, `sg mc 400 20000 3` | |
| (inline in REPORT) | `sg minor n k 40000 7` | minority-colour constants |
| `stop22.txt` | `stop22 22` | exact; matches paper numerator 37551516760 |

Horizon ratios at R = 8…20 came from `stop22 R` (fast). Exhaustive seeds: `sg exact 4` → W=15 T=168, `sg exact 5` → W=33 T=576; `python3 brute.py 10` validates the solver against the physical rule.
