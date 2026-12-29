**Note on status.** The printed Erdős Problem #74 was already disproved in 2026 by Adamczewski and Bloom (in Lean 4, `tadamcz/erdos74`), the square-root variant $f(n)=\sqrt{n}$ was disproved in Lean 4 on Left to Solve (November 2026), and an unrefereed preprint (`doi:10.5281/zenodo.25091168`, December 2026) classified bipartization budgets ($r=2$). This submission claims no credit for those resolutions; it proves new, completely self-contained all-$n$ theorems for the general $r$-colourable edge-deletion distance $b_G^{(r)}(n)$ ($r \ge 2$) introduced alongside Problem #74 in Erdős–Hajnal–Szemerédi (1982).

Repository: https://github.com/palmentropyc/erdos-74

## Statement

For a finite graph $H$ and integer $r \ge 2$, let $b^{(r)}(H)$ be the minimum number of edges whose deletion leaves an $r$-colourable graph, and put $b_G^{(r)}(n) = \max\{b^{(r)}(G[X]) : X \subseteq V(G),\, |X| \le n\}$ (written $f_G^3(n,r)$ in Erdős–Hajnal–Szemerédi 1982). Problem #74 asks whether every divergent $f(n)\to\infty$ admits a graph of infinite chromatic number with $b_G^{(2)}(n) \le f(n)$. Write $\chi_e(G) = \min\{\chi(G - D) : D \subseteq E(G),\, |D| < \infty\}$ for the essential chromatic number and $\operatorname{og}(H)$ for the odd girth of $H$.

## Known

- Erdős, Hajnal, and Szemerédi (1982) posed Problem 3 ($r=2$), noted Lovász's finite $k$-chromatic graphs with $b^{(2)}(H) = O(|V(H)|^{1-1/(k-2)})$, and proved $f_G^3(n,r) \le n^{1+\varepsilon}$ for uncountable chromatic numbers.
- Rödl (1982) gave $\chi(G)=\aleph_0$ with $b_G^{(2)}(n) \le \varepsilon n$ for every $\varepsilon>0$.
- Adamczewski and Bloom (2026) disproved Problem #74 in Lean 4 ($\chi(G)\le 3$ for a slow budget); Left to Solve (November 2026) disproved the $\sqrt{n}$ variant in Lean 4.
- `doi:10.5281/zenodo.25091168` (December 2026, unrefereed) classified bipartization budgets ($r=2$) via $\beta(f)$ and used expanding-layer graphs at $r=2$ to prove the finite Gallai–Lovász exponent $1-1/(k-3)$ for $r=2$.
- Kierstead, Szemerédi, and Trotter (1984) proved that $\chi(H)\ge p \ge 3$ and $\operatorname{og}(H)\ge g$ force $|V(H)| = \Omega_p(g^{p-2})$.

## Result

All theorems below are proved by hand in `PROOF.md` for every integer $r \ge 2$:

1. **Sharp Simplex-Cone Anti-Separation (Lemma 2.1) & Antipodal Lattice Bound (Theorem 3.1, Proposition 3.2).** Colouring $\mathbb{R}^{r-1}$ by the maximizing index among $L_j(z)=z_j$ ($1\le j\le r-1$) and $L_r(z)=-\sum_{j=1}^{r-1} z_j$ satisfies $\|z\|_\infty \le (r-1)\|z+w\|_\infty$ whenever $c(z)=c(w)$, with best-possible constant $r-1$. Applying $r-1$ independent uniform projections to the antipodal lattice graph $B_{d,M}$ ($\chi\ge d+2$, $\operatorname{og}\ge 2M+1$) gives, for every finite subgraph $H\subseteq B_{d,M}$,
   $$b^{(r)}(H) \le 3^d \left(\frac{(r-1)(d+1)}{M}\right)^{r-1} |V(H)|.$$
   At $d=r-1$, a single deterministic coordinate projection yields a constant bound $b^{(r)}(B_{r-1,M}) \le K_r$ independent of $M$ for all $M \ge r$, with exact values $K_2=3$, $K_3=9$, $K_4=31$ (already holding for all $M\ge 2$).

2. **Exact Odd-Girth Exponent for $b^{(r)}(H)$ (Theorem 4.4).** Every finite graph $H$ with $\chi(H) \ge k \ge r+2$ and $\operatorname{og}(H) \ge g \ge 5$ satisfies
   $$b^{(r)}(H) \ge \frac{1}{2}\binom{\lfloor (g-5)/6 \rfloor + k - r - 1}{k - r - 1},$$
   and $b^{(r)}(H) \ge \lceil g/2 \rceil$ at $k = r+2$. Combined with Theorem 3.1 ($d=k-2$), this determines the exact extremal order for every fixed $r \ge 2$ and $k \ge r+1$:
   $$\min\bigl\{b^{(r)}(H) : \chi(H)\ge k,\; \operatorname{og}(H)\ge g\bigr\} = \Theta_{k,r}\!\left(g^{\,k-r-1}\right).$$

3. **Expanding-Layer Graphs for $r$-Colourable Deletion (Theorem 5.1, Corollaries 5.2–5.3).** For every $r \ge 2$ and $a \ge r-1$, there exists a countable locally finite graph $G$ (disjoint union of finite blocks with $\operatorname{og}\to\infty$) with $\chi_e(G) \ge a+3$ and $b_G^{(r)}(n) = O_r(\log(2+n))$ for $a=r-1$ ($\chi_e \ge r+2$), or $b_G^{(r)}(n) = O_{a,r}(n^{1-(r-1)/a})$ for $a \ge r$. This improves the uniform hereditary $r$-partite Gallai–Lovász exponent to $\alpha_k^{(r)} \le 1 - (r-1)/(k-3)$ for all $k \ge r+2$ (strictly beating $1-(r-1)/(k-2)$ and the $r=2$ fallback $1-1/(k-3)$ for all $r\ge 3$), shows non-attainment of exponent $0$ at $k=r+2$, and gives $\chi_e(G) \ge \lfloor (r-1)t\rfloor + 3$ under $O(n^{1-1/t})$ ($\ge 2r+1$ colours under $O(\sqrt{n})$, $\ge 2r$ under $\le \sqrt{n}$ with coefficient $1$).

## Method

- Pure linear-algebraic anti-separation on the zero-sum functionals $(L_1,\dots,L_r)$ plus $r-1$ independent uniform random projections on $B_{d,M}$ and expanding-layer blocks $G(a,M,R)$.
- A 4-line Chromatic-Deletion Descent Lemma ($\chi(H)\le r-1+\chi(H[V(D)])$) combined with a self-contained closed-neighbourhood systolic induction ("hockey-stick" proof of the Kierstead–Szemerédi–Trotter bound).
- Self-contained Fan antipodal parity proof in Appendix A.

## How to check

Run `sh run_all.sh` (pure Python 3 stdlib, `< 1` second). It runs `verify_all.py` and the independently written `verify_independent.py` (exact `Fraction` arithmetic, quotient-box cross-check of $K_2=3, K_3=9, K_4=31$, bitmask-DP check on all 1024 five-vertex graphs and Grötzsch, DSATUR checks on $B_{1,2}, B_{1,3}, B_{2,2}$, expanding-layer and Kuhn-sphere parity checks, plus negative controls).

## What is not ours

The disproof of #74 (Adamczewski–Bloom), the $\sqrt{n}$ refutation (Left to Solve), the $r=2$ classification, $B_{d,M}$/Kuhn–Fan exposition, Lemma 3.2 cover lemma, and $r=2$ expanding-layer graphs (`doi:10.5281/zenodo.25091168`), Fan's parity count (1952), and Kierstead–Szemerédi–Trotter (1984).

## Status

Partial result (new all-$n$, all-$r$ theorems generalizing the quantitative edge-deletion theory of Erdős Problem #74 to $r$-colourability). Whether $b_G^{(r)}(n)=O(n^{1-\varepsilon})$ forces finite chromatic number for $r\ge 3$ remains open.
