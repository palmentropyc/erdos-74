# Erdős Problem #74 — Local $r$-Colourable Edge-Deletion Distance, Exact Odd-Girth Exponents, and Expanding-Layer Thresholds

The printed Erdős Problem #74 ($r = 2$, bipartite edge deletion) was already disproved in 2026 by Adamczewski and Bloom in Lean 4, and bipartization budgets at $r = 2$ were classified in `doi:10.5281/zenodo.25091168` (December 2026). This repository contains a self-contained partial result extending the quantitative theory to general $r$-colourable edge deletion $b_G^{(r)}(n)$ ($r \ge 2$), the function $f_G^3(n,r)$ introduced in Erdős–Hajnal–Szemerédi (1982).

## Main results (`PROOF.md`)
- **Sharp Simplex-Cone Anti-Separation & Antipodal Lattice Bound** (Lemma 2.1, Theorem 3.1, Proposition 3.2): sharp constant $r-1$ for zero-sum cone colouring in $\mathbb{R}^{r-1}$, giving $b^{(r)}(H) \le 3^d ((r-1)(d+1)/M)^{r-1} |V(H)|$ on $B_{d,M}$ and deterministic constant costs $K_2=3$, $K_3=9$, $K_4=31$ on $B_{r-1,M}$ for all $M \ge 2$.
- **Exact Odd-Girth Exponent** (Theorem 4.4): $\min\{b^{(r)}(H) : \chi(H)\ge k,\, \operatorname{og}(H)\ge g\} = \Theta_{k,r}(g^{k-r-1})$ for all $r \ge 2$ and $k \ge r+1$, via Chromatic-Deletion Descent and a self-contained hockey-stick proof of the Kierstead–Szemerédi–Trotter bound.
- **Expanding-Layer Graphs for $r \ge 2$** (Theorem 5.1, Corollaries 5.2–5.3): $\chi_e(G)\ge r+2$ at $b_G^{(r)}(n) = O_r(\log(2+n))$ (with non-attainment of $O(1)$), $\alpha_k^{(r)} \le 1 - (r-1)/(k-3)$ for $k \ge r+2$, and $\chi_e(G) \ge \lfloor (r-1)t \rfloor + 3$ under $O(n^{1-1/t})$.

## Reproduction
Run `sh run_all.sh` (pure Python 3 standard library, runs in under 1 second) to execute both `verify_all.py` and the independently written `verify_independent.py`, saving logs to `logs/`.

## Use of AI
The proofs, exposition, and Python verification scripts in this repository were drafted by Google Gemini in Antigravity at Daniel Seijo's request, and checked with two independent pure-Python verification scripts (`verify_all.py` and `verify_independent.py`). This work has not been reviewed by a human mathematician and has not been formally verified in a proof assistant.
