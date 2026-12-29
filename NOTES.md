# Research Notes and Prior-Art Log — Erdős Problem #74

## 1. Initial Candidate Screening (2026-12-29 / 2026-12-30)

Screened four assigned 3-point prize candidates (`#74`, `#182`, `#86`, `#552`):
- `#74`: `ops/mm.py 74` -> `open for partials | counted partials: 0 | set aside: 0`. `ops/status.py 74` -> `status: solved | claim: disproved | claims 2: 1982_12_01_rodl, 2026_09_03_adamczewski`. Zero counted partials in `COUNTED.md`.
- `#182`: `ops/mm.py 182` -> `open for partials | counted partials: 2`. `ops/status.py 182` -> `status: solved | claim: proved`. Counted submissions: `6v78q2` (small values `ex(n, 3-reg)` for `n <= 9`), `f3q9ha` (cutoff for `regular_cover` in `d`-regular graphs for odd `d` and `k` a power of 2, citing Sivashankar `arXiv:2609.19777`).
- `#86`: `counted partials: 6 | set aside: 2` (crowded; recent verified submissions `69b153`, `lue5fv`, `qv8p8v`, `66bnsp`, `c3u7pu`).
- `#552`: `counted partials: 8` (crowded; recent verified submissions `1rhdoe`, `exzh01`, `8ytp0n`, `y6euv5`, `x9bmgn`, `vhk3na`).

## 2. Prior-Art Queries and Outputs

All queries below were run before writing and again with our exact theorem terms before finalizing:

1. **Formal Conjectures & Erdős Problem a Day:**
   - `FormalConjectures/ErdosProblems/74.lean`: states `erdos_74` (disproved, pointing to `tadamcz/erdos74`) and `erdos_74.variants.sqrt` (marked open in that file).
   - `erdosproblemaday.com/problem/74`: lists DISPROVED (LEAN), no counted submissions; `erdosproblemaday.com/report/74` returned Not found.
   - `plasma-ai/erdos`: inspected `wiki/problems/graph_coloring/E0074/_index.md`, `library/graph_coloring/adamczewski_2026_erdos74/{theorem_1_1,lemma_2_1,proposition_4_1,lemma_5_1,proposition_5_2}.md`, and `library/graph_coloring/erdos_1982_almost_bipartite_large_chromatic_graphs/{_index,problem_3}.md`. Confirmed `EHS82` Section 3 defines $f_G^3(n, r)$ (our $b_G^{(r)}(n)$) and proves $f_G^3(n, r) \le n^{1+\varepsilon}$ for uncountable chromatic numbers, while leaving countable/finite sharp exponents for general $r \ge 2$ untouched.

2. **`ops/ghtree.py 74` and `sh ops/ghprior.sh 74`:**
   - Found `tadamcz/erdos74` (Lean 4 disproof of #74 by GPT-6 Astra; branches: `main` plus 3 dependabot branches), `jaredwilder/erdos74-bipartite-defect` (bounded-defect $\chi \le 2^{B+1}$ Lean theorem; branch: `main`), `lefttosolve2/open-math-agents` and `oneski/left-to-solve-dossiers/dossiers/Erdos74.erdos_74.variants.sqrt.md` (Lean 4 disproof of `variants.sqrt`, Nov/Dec 2026).

3. **`ops/prior.py 'Erdős Problem 74' 'chromatic number bipartite deleting edges'` and `ops/ztitle.py 74`:**
   - Found `doi:10.5281/zenodo.25091168` (`Local edge deletions and finite chromatic number: a classification of bipartisation budgets`, Anonymous, 2026-12-11, GitHub repo `ipitchford/local-edge-deletion-chromatic-budgets`, branch `main` only).
   - Read the full 17-page PDF of `zenodo.25091168`: classifies bipartization budgets ($r = 2$) via $\beta(f)$, proves Corollary 2.3 ($\chi_e = \lfloor t \rfloor + 3$ for $O(n^{1-1/t})$ at $r=2$), Theorem 5.1 (expanding layers at $r=2$), Theorem 5.3 ($\alpha_k^{(2)} = 1 - 1/(k-3)$), Theorem 6.1 (signed graphs), Proposition 7.1 ($c_d n^{1-1/d}/\log n$ at $r=2$). Does NOT treat $r$-colourable edge deletion $b^{(r)}$ for $r \ge 3$ anywhere.

4. **`ops/hexagrep.py '74' 'bipartite'` and `grep ops/nistal.txt`:**
   - No matching results for Erdős #74 or $r$-colourable edge-deletion budgets.

5. **arXiv checks via `ops/axget.py`:**
   - `arXiv:2210.17090` (Kamal & Karasev, *Systolic inequalities and chromatic number*): read full 10-page PDF; proves discrete systolic lower bound of order $g^{\lfloor (\chi-1)/2 \rfloor}$ via bipartite complements. Inspired our closed-neighbourhood adaptation (Lemma 4.2–4.3) that achieves the full Kierstead–Szemerédi–Trotter exponent $p - 2$ self-contained with an explicit hockey-stick binomial formula.
   - `arXiv:2509.07724` (Wang, *An Erdős–Gallai conjecture for signed graphs*): abstract checked; concerns signed negative girth, not $b^{(r)}(H)$.
   - `arXiv:2609.19777` (Sivashankar, *Nearly Spanning Regular Subgraphs*, checked during #182 screening): read full 11-page PDF.

6. **Section-4 exact-term prior-art searches before finalizing:**
   - `sh ops/ghname.sh 'Kierstead odd' 'bipartisation budget' 'Erdos 74' 'Gallai Lovasz' 'expanding layers' 'antipodal chromatic'`: found `TWildberger/erdos-921-kst-odd-girth-chromatic` (Erdős #921, KST formalization), `ipitchford/local-edge-deletion-chromatic-budgets` ($r=2$ only), `tadamcz/erdos74`, `jaredwilder/erdos74-bipartite-defect`, `Carptopus/MathExplore-Notes` (checked README: unrelated topics). No repo treats $b^{(r)}$ for $r \ge 3$ or our simplex-cone anti-separation theorem.
   - `gh api -X GET search/issues` (both `repo:1337isnot1337/solved-conjectures 74` and `"Erdos 74" OR "Erdős 74" bipartite`): only `lefttosolve2/open-math-agents` issues on `variants.sqrt` and unrelated PRs/issues.
   - `python3 -I ops/dcs.py` with `"bipartisation"`, `"Erdős 74"`, `"almost bipartite"`, `"odd girth" AND "chromatic"`, `"r-colourable" OR "r-colorable"`, `Kierstead`, `Csorba`: returned `zenodo.25091167` ($r=2$ only), `zenodo.25269409` (small triangle-free / Mycielski edge bipartization), and unrelated items. Zero prior art on our $r$-colourable edge-deletion theorems, sharp anti-separation constant $r-1$, deterministic $K_r$ constants on $B_{r-1,M}$, exact odd-girth order $\Theta_{k,r}(g^{k-r-1})$, or expanding-layer exponent $1 - (r-1)/(k-3)$.

## 3. Failed Attempts and Discarded Routes

1. **On #182 (Sivashankar Conjectures 5.1 and 5.2):**
   - Attempted to prove Conjecture 5.1 ($\delta_k(r) = \Theta_k(r^{-2})$ for even $k \ge 4$, odd $r$) by peeling edge-disjoint 2-factors and applying Edmonds' $b$-factor polytope with $k/2$ parallel loops. Found two obstructions: (a) deleting vertices uncovered by a later 2-factor breaks cycles of earlier 2-factors and can cascade; (b) $k/2$ parallel loops allow intermediate even degrees $\{2, 4, \dots, k-2\}$ rather than forcing $\{0, k\}$, and repairing intermediate degrees at large graph distance does not close without a separate augmentation mechanism.
   - Attempted Conjecture 5.2 ($\delta_k(r) = \Theta_k(r^{-1})$ for odd $k \ge 3$, even $r$) via Vizing matching + 2-factorization and via Edmonds' $k$-factor cut condition ($x_e = k/r$ fails only on odd cuts of size $< r/k$). Deleting a vertex from an odd cut introduces degree deficiency $r$, blocking a direct single-shot bound. Discarded #182 in favour of #74.

2. **On #74 ($r = 2$, Open Problems 1–3 of `zenodo.25091168`):**
   - Tested removing the $\log n$ loss in Proposition 7.1 (Appendix B of `zenodo.25091168`) by replacing $Q_0$-hop distance with ambient $H$-distance in Lemma B.1. Found that a single $Q_0$-edge between roots $x(v), x(w)$ can jump ambient distance $2b + 3 = \Theta(\log n)$, forcing removed separator shells of thickness $\Theta(\log n)$ and reproducing the exact same $\log n$ loss.
   - Tested improving Adamczewski–Bloom's Lemma 2.1 hitting-set witness size $B(L, d) \approx L^d$ (Open Problem 2). Constructed nested parallel-path replacements of an odd cycle $C_L$ showing that minimal witnesses with $b(H) = d$ and witness cycles of length $O(L)$ can require $\Omega((L/d)^d)$ vertices, so Lemma 2.1's order cannot be beaten purely via odd-cycle hitting sets.
   - Tested forcing $\chi_e(G) \le 3$ on sparse-jump staircases with $\beta(f) < 1$ (Open Problem 3). Caught a subtle index shift in Adamczewski–Bloom's Proposition 4.1: the odd girth $L_{k-1}$ needed at stage $k$ must exceed the *next* deletion size $|S_k| = 2 C_k$, which fails when $C_k = N_k^{1-\beta}$ jumps ahead of $L_{k-1}$. Also noted that separating $\chi^*$ at integer $1/\beta$ already follows from `zenodo.25091168`'s own Corollary 2.3 + Proposition 7.1 (too close to a corollary to claim as a standalone result).

3. **Caught and fixed small issues during our #74 ($r \ge 2$) proof & verification:**
   - Initial constant in Lemma 2.1 was $(r-1)^2$; exact grid testing revealed the true maximum ratio is $r - 1$, leading to the sharper Subcase 2b proof and explicit strict-interior sharpness witnesses $z_\varepsilon, w_\varepsilon$ proving $r - 1$ is best possible.
   - Caught the $D = \emptyset$ edge case in Lemma 4.1 ($\chi(H) \le r - 1 + 0$ would fail if $D = \emptyset$ and $\chi(H) = r$); tightened hypothesis to nonempty $D$ (automatic whenever $\chi(H) \ge r + 1$).
   - Caught that for least-index tie-breaking at $m = 2, 3$, all $K_3 = 9$ and $K_4 = 31$ monochromatic edges happen to lie inside $[-1, 1]^m$ (explaining why $K_2 = 3, K_3 = 9, K_4 = 31$ hold already for $M \ge 2$), whereas greatest-index tie-breaking realizes $\|z\|_\infty = 2$ monochromatic edges at $m = 2$.

## 4. Doubts and Open Limits

- All proofs in `PROOF.md` are self-contained and checked step-by-step, with finite computations confirmed by two independent stdlib scripts (`verify_all.py` and `verify_independent.py`).
- Main open limit stated honestly in Section 6 of `PROOF.md`: for $r \ge 3$, we establish the exact odd-girth order $\Theta_{k,r}(g^{k-r-1})$ (Theorem 4.4) and the hereditary upper bound $\alpha_k^{(r)} \le 1 - (r-1)/(k-3)$ (Corollary 5.2), but whether $\alpha_k^{(r)} = 1 - (r-1)/(k-3)$ is tight for $r \ge 3$ and whether $b_G^{(r)}(n) = O(n^{1-\varepsilon})$ forces finite chromatic number for $r \ge 3$ remain open.
