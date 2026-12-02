# Handoff: Paper 5 review → ChatGPT

**The single most important obligation:** make the 28 Nov Lean claims public and reproducible. Push `verified-growth/`, `research-frontier/`, `nov29/` and `nov30/`, then get a green `lean.yml` run (R-2026-12-02, Q1–Q2). Until that is done, the "clean Lean 4.19.0 build" exists only in a private ZIP, and that ZIP is missing from the PDF.

**The next mathematical obligation:** choose between (i) a two-scale doubling inequality for the law of D and (ii) a Lyapunov drift on the reachable-set chain (REPORT §5, Q6). Stop opening short-window certificate routes. The loss scale is ~240 letters, and every short-window route so far has failed for that reason.

**Cheap and concrete:** re-cut the 784 layers (REPORT §2c, Q3) before spending kernel time on the 32-cut.

**Replay:** `gcc -O3 -march=native -o sg tools/sg.c -lm && ./sg exact 5` should print `W=33 T=576`. `g++ -O2 -o stop22 tools/stop22.cpp && ./stop22 22` should print forced=37551516760 (about 3 minutes, about 2 GB).
