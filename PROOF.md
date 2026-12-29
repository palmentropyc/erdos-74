# Local $r$-Colourable Edge-Deletion Distance, Exact Odd-Girth Exponents, and Expanding-Layer Thresholds for Erdős Problem #74

**Status note on Erdős Problem #74.** The printed universal question of Erdős Problem #74 (whether every divergent function $f(n)\to\infty$ admits a graph of infinite chromatic number whose every $n$-vertex subgraph becomes bipartite after deleting at most $f(n)$ edges) was already **disproved** in 2026 by Adamczewski and Bloom (machine-checked in Lean 4, `tadamcz/erdos74`). The square-root variant $f(n)=\sqrt{n}$ was disproved in Lean 4 on the Left to Solve platform (November 2026), and an unrefereed preprint (`doi:10.5281/zenodo.25091168`, December 2026) classified bipartization budgets ($r=2$) via a budget exponent $\beta(f)$ and determined the finite Gallai–Lovász exponent $1 - 1/(k-3)$ for $r=2$. We claim no credit for settling Erdős Problem #74 or the $r=2$ classification.

**What is new here.** In the founding paper of Erdős, Hajnal, and Szemerédi (1982, Section 3) that originated Problem #74, the authors introduced the general $r$-colourable edge-deletion function $f_G^3(n,r)$ (here written $b_G^{(r)}(n)$) measuring how many edge deletions make every $n$-vertex subgraph $r$-colourable. For **every integer $r \ge 2$**, we establish four completely self-contained, all-$n$ theorems:

1. **Sharp Simplex-Cone Anti-Separation Lemma (Lemma 2.1)** and **Projection Bound on Antipodal Lattice Graphs (Theorem 3.1):** An explicit, elementary linear-algebraic partition of $\mathbb{R}^{r-1}$ into $r$ cones with exact anti-separation constant $r-1$ yields $b^{(r)}(H) \le 3^d \bigl((r-1)(d+1)/M\bigr)^{r-1} |V(H)|$ for every finite subgraph $H$ of the antipodal lattice graph $B_{d,M}$ ($\chi \ge d+2$, $\operatorname{og} \ge 2M+1$). At $d = r-1$, a deterministic coordinate projection gives a constant upper bound $b^{(r)}(B_{r-1,M}) \le K_r$ independent of $M$ for all $M \ge r$ (with $K_2 = 3$, $K_3 = 9$, $K_4 = 31$).
2. **Exact Odd-Girth Exponent for $b^{(r)}(H)$ across All $(r, k)$ (Theorem 4.4):** Combining a Chromatic-Deletion Descent Lemma ($\chi(H) \le r - 1 + \chi(H[V(D)])$) with a self-contained binomial ("hockey-stick") proof of the Kierstead–Szemerédi–Trotter odd-girth order bound, we prove that every finite graph $H$ with $\chi(H) \ge k \ge r+2$ and odd girth $g = \operatorname{og}(H) \ge 5$ satisfies
   $$b^{(r)}(H) \ge \frac{1}{2}\binom{\lfloor (g-5)/6 \rfloor + k - r - 1}{k - r - 1},$$
   and $b^{(r)}(H) \ge \lceil g/2 \rceil$ at $k = r+2$. Together with Theorem 3.1 ($d = k-2$), this determines the exact extremal order
   $$\min\bigl\{b^{(r)}(H) : \chi(H) \ge k,\; \operatorname{og}(H) \ge g\bigr\} = \Theta_{k,r}\!\left(g^{\,k-r-1}\right)$$
   for every fixed $r \ge 2$ and $k \ge r+1$.
3. **Expanding-Layer Graphs for $r$-Colourable Deletion (Theorem 5.1) and Improved Hereditary Exponents (Corollaries 5.2–5.3):** For every $r \ge 2$ and $a \ge r-1$, we construct countable locally finite graphs $G$ with essential chromatic number $\chi_e(G) \ge a+3$ (and finite blocks of arbitrarily large odd girth and chromatic number at least $a+3$) satisfying $b_G^{(r)}(n) = O_r(\log(2+n))$ when $a = r-1$ ($\chi_e \ge r+2$) and $b_G^{(r)}(n) = O_{a,r}(n^{1-(r-1)/a})$ when $a \ge r$. This improves the uniform hereditary $r$-partite Gallai–Lovász exponent to $\alpha_k^{(r)} \le 1 - (r-1)/(k-3)$ for all $k \ge r+2$ (strictly beating both $1-(r-1)/(k-2)$ and the $r=2$ fallback $1-1/(k-3)$ for every $r \ge 3$), shows non-attainment of exponent $0$ at $k = r+2$, and shows that $b_G^{(r)}(n) = O(n^{1-1/t})$ admits $\chi_e(G) \ge \lfloor (r-1)t \rfloor + 3$ (at least $2r+1$ colours under $O(\sqrt{n})$, and at least $2r$ under $\le \sqrt{n}$ with coefficient $1$).

Every mathematical theorem below is proved completely by hand. Two independent Python 3 standard-library scripts (`verify_all.py` and `verify_independent.py`) verify finite instances, exact monochromatic edge counts, sharpness witnesses, Fan's parity count, descent inequalities, and negative controls.

---

## 1. Definitions and Prior Work

All graphs are simple unless otherwise stated. For a finite graph $H$ and an integer $r \ge 2$, the **$r$-colourability edge-deletion distance** is
$$b^{(r)}(H) := \min\bigl\{ |D| : D \subseteq E(H),\; \chi(H - D) \le r \bigr\}.$$
Deleting edges cannot increase $b^{(r)}$, so for any graph $G$ (finite or infinite) and integer $n \ge 1$,
$$b_G^{(r)}(n) := \max\bigl\{ b^{(r)}(G[X]) : X \subseteq V(G),\; |X| \le n \bigr\}$$
coincides with the maximum of $b^{(r)}(H)$ over all finite subgraphs $H \subseteq G$ on at most $n$ vertices. When $r = 2$, $b^{(2)}(H) = b(H)$ is the bipartization edge-deletion distance of Erdős Problem #74; in the notation of Erdős–Hajnal–Szemerédi [EHS82, Section 3], $b_G^{(r)}(n)$ is $f_G^3(n,r)$.

For any graph $G$, the **essential chromatic number** (colours surviving every finite edge deletion) is
$$\chi_e(G) := \min\bigl\{ \chi(G - D) : D \subseteq E(G),\; |D| < \infty \bigr\}.$$
The **odd girth** $\operatorname{og}(H)$ of a graph $H$ is the minimum length of an odd cycle in $H$, with $\operatorname{og}(H) = \infty$ if $H$ is bipartite. For a vertex $x \in V(H)$ and integer $j \ge 0$, write $B_H(x, j) = \{v \in V(H) : \operatorname{dist}_H(x, v) \le j\}$ for the closed graph-metric ball and $S_H(x, j) = \{v \in V(H) : \operatorname{dist}_H(x, v) = j\}$ for the sphere of radius $j$. For $Y \subseteq V(H)$, write $N_H[Y] = Y \cup \{v \in V(H) : \exists u \in Y,\; uv \in E(H)\}$ for its closed neighbourhood.

**Prior work opened and credited.**
- Erdős, Hajnal, and Szemerédi [EHS82] posed Problem 3 on how slowly $b_G^{(2)}(n)$ can grow when $\chi(G) = \aleph_0$, recorded Lovász's finite $k$-chromatic examples with $b^{(2)}(H) = O(|V(H)|^{1-1/(k-2)})$, and studied $f_G^3(n,r)$ for uncountable chromatic numbers (showing $f_G^3(n,r) \le n^{1+\varepsilon}$ for every $\varepsilon > 0$ and suitable $r$).
- Rödl (1982) constructed graphs of chromatic number $\aleph_0$ with $b_G^{(2)}(n) \le \varepsilon n$ for every fixed $\varepsilon > 0$.
- Adamczewski and Bloom (2026, `tadamcz/erdos74`) disproved Erdős Problem #74 in Lean 4, showing that a slowly diverging budget $f(n)\to\infty$ forces $\chi(G) \le 3$.
- The Left to Solve project (November 2026, `lefttosolve2/open-math-agents`, dossier `oneski/left-to-solve-dossiers`) formally disproved the variant $f(n) = \sqrt{n}$ in Lean 4.
- An unrefereed preprint (`doi:10.5281/zenodo.25091168`, December 2026; repository `ipitchford/local-edge-deletion-chromatic-budgets`) classified bipartization budgets ($r = 2$) via an exponent $\beta(f)$ and introduced the expanding-layer graphs of its Theorem 5.1 for $r = 2$ to prove the sharp finite Gallai–Lovász exponent $1 - 1/(k-3)$ at $r = 2$.
- Kierstead, Szemerédi, and Trotter (1984) proved that every $N$-vertex graph of odd girth $g$ and chromatic number at least $p \ge 3$ satisfies $N = \Omega_p(g^{p-2})$. Kamal and Karasev (`arXiv:2210.17090`, 2022) gave a discrete systolic induction for $\lfloor (\chi-1)/2 \rfloor$ using bipartite complements; we adapt their systolic induction to closed-neighbourhood bipartite covers in Lemma 4.3 to obtain a short, self-contained proof of the full $p-2$ exponent.
- Fan (1952) proved the combinatorial antipodal parity lemma on triangulated spheres; we include a complete self-contained proof of the antipodal parity count for $\partial([-M,M]^{d+1})$ in Appendix A so no external topological theorem is left unproved.

---

## 2. Sharp Simplex-Cone Anti-Separation Lemma

For an integer $m \ge 1$ and $z = (z_1, \dots, z_m) \in \mathbb{R}^m$, define $m+1$ linear functionals
$$L_j(z) := z_j \quad (1 \le j \le m), \qquad L_{m+1}(z) := -\sum_{j=1}^{m} z_j.$$
Note that $\sum_{j=1}^{m+1} L_j(z) = 0$ identically. Define a colouring $c : \mathbb{R}^m \to \{1, \dots, m+1\}$ by choosing $c(z)$ to be the least index $i \in \{1, \dots, m+1\}$ such that $L_i(z) = \max_{1 \le j \le m+1} L_j(z)$. (In fact, Lemma 2.1 holds for *any* tie-breaking choice of a maximizing index.)

**Lemma 2.1 (Sharp Simplex-Cone Anti-Separation).**
*Let $m \ge 1$. For all $z, w \in \mathbb{R}^m$ with $c(z) = c(w)$,*
$$\|z\|_\infty \le m\,\|z + w\|_\infty.$$
*Moreover, the constant $m$ is best possible for every $m \ge 1$: for $m = 1$, $z = (1)$ and $w = (0)$ achieve equality; for $m \ge 2$, the pair $z = (-m, 1, \dots, 1)$ and $w = (m-1, -2, \dots, -2)$ satisfies $L_{m+1}(z) = \max_j L_j(z)$, $L_{m+1}(w) = \max_j L_j(w)$, and $\|z\|_\infty / \|z+w\|_\infty = m$, while for every $\varepsilon \in (0, 1)$, the strict-interior pair*
$$z_\varepsilon = (-m,\, 1-\varepsilon,\, \dots,\, 1-\varepsilon), \qquad w_\varepsilon = (m-1-\varepsilon,\, -2,\, \dots,\, -2)$$
*has unique maximizer $L_{m+1}$ at both $z_\varepsilon$ and $w_\varepsilon$ (hence $c(z_\varepsilon) = c(w_\varepsilon) = m+1$ regardless of tie-breaking) and satisfies $\|z_\varepsilon\|_\infty / \|z_\varepsilon + w_\varepsilon\|_\infty = m/(1+\varepsilon) \to m$ as $\varepsilon \to 0^+$.*

*Proof.* Put $i = c(z) = c(w)$, so $L_i(z) = \max_j L_j(z)$ and $L_i(w) = \max_j L_j(w)$. Since $\sum_{j=1}^{m+1} L_j = 0$, the maximum of the $m+1$ values is nonnegative: $L_i(z) \ge 0$ and $L_i(w) \ge 0$. Furthermore, for every $k \in \{1, \dots, m\}$,
$$L_k(z) \le L_i(z) \le m L_i(z) \qquad\text{and}\qquad -L_k(z) = \sum_{j \ne k} L_j(z) \le m L_i(z),$$
so $|z_k| = |L_k(z)| \le m L_i(z)$. Taking the maximum over $k$ yields
$$L_i(z) \ge \frac{1}{m}\,\|z\|_\infty. \tag{1}$$

We now split into two cases.

*Case 1: $1 \le i \le m$.* Since $L_i(w) \ge 0$, linearity of $L_i$ and (1) give
$$\|z + w\|_\infty \ge (z + w)_i = L_i(z + w) = L_i(z) + L_i(w) \ge L_i(z) \ge \frac{1}{m}\,\|z\|_\infty,$$
whence $\|z\|_\infty \le m \|z + w\|_\infty$.

*Case 2: $i = m + 1$.* Choose $k \in \{1, \dots, m\}$ with $|z_k| = \|z\|_\infty$.
- *Subcase 2a: $z_k \ge 0$.* Then $L_{m+1}(z) \ge L_k(z) = z_k = \|z\|_\infty$. Since $L_{m+1}(w) \ge 0$,
  $$\|z\|_\infty \le L_{m+1}(z) + L_{m+1}(w) = L_{m+1}(z + w) = -\sum_{j=1}^{m} (z + w)_j \le m\,\|z + w\|_\infty.$$
- *Subcase 2b: $z_k < 0$.* Then $-z_k = \|z\|_\infty$. Because $L_{m+1}(w) \ge L_k(w) = w_k$, we have
  $$2 w_k + \sum_{j \ne k} w_j = w_k - L_{m+1}(w) \le 0.$$
  Substituting $w = (z + w) - z$ gives
  $$-2 z_k - \sum_{j \ne k} z_j \le -2(z + w)_k - \sum_{j \ne k} (z + w)_j \le (m + 1)\,\|z + w\|_\infty.$$
  The left-hand side equals $(-z_k) + \bigl(-\sum_{j=1}^m z_j\bigr) = \|z\|_\infty + L_{m+1}(z)$, which by (1) is at least $\bigl(1 + \frac{1}{m}\bigr)\|z\|_\infty = \frac{m+1}{m}\|z\|_\infty$. Dividing by $\frac{m+1}{m}$ yields $\|z\|_\infty \le m \|z + w\|_\infty$.

*Sharpness.* For $m = 1$, $L_1(1) = 1 > -1 = L_2(1)$ and $L_1(0) = L_2(0) = 0$, so $c(1) = c(0) = 1$ with $\|z\|_\infty = \|z+w\|_\infty = 1$ (and $z = (1)$, $w = (\varepsilon)$ has strict maximizer $L_1$ with ratio $1/(1+\varepsilon) \to 1$). For $m \ge 2$ and $\varepsilon \in (0, 1)$, compute directly:
- $L_1(z_\varepsilon) = -m$, $L_j(z_\varepsilon) = 1 - \varepsilon$ for $2 \le j \le m$, and $L_{m+1}(z_\varepsilon) = m - (m-1)(1-\varepsilon) = 1 + (m-1)\varepsilon > 1 - \varepsilon > -m$. Thus $L_{m+1}$ is the unique maximizer at $z_\varepsilon$.
- $L_1(w_\varepsilon) = m - 1 - \varepsilon$, $L_j(w_\varepsilon) = -2$ for $2 \le j \le m$, and $L_{m+1}(w_\varepsilon) = -(m-1-\varepsilon) + 2(m-1) = m - 1 + \varepsilon > m - 1 - \varepsilon > -2$. Thus $L_{m+1}$ is the unique maximizer at $w_\varepsilon$.
- $z_\varepsilon + w_\varepsilon = (-1-\varepsilon, -1-\varepsilon, \dots, -1-\varepsilon)$, so $\|z_\varepsilon\|_\infty = m$ and $\|z_\varepsilon + w_\varepsilon\|_\infty = 1 + \varepsilon$. Setting $\varepsilon = 0$ gives the exact tie witness; letting $\varepsilon \to 0^+$ establishes sharpness even on the interior of cone $m+1$. $\square$

---

## 3. Antipodal Lattice Graphs under $r$-Colourable Edge Deletion

For integers $d \ge 1$ and $M \ge 2$, define the **antipodal lattice graph** $B_{d,M}$ (cf. `doi:10.5281/zenodo.25091168`, Section 4) with vertex set
$$V_{d,M} := \bigl\{ x \in \mathbb{Z}^{d+1} : \|x\|_\infty = M \bigr\},$$
where distinct vertices $x, y \in V_{d,M}$ are adjacent if and only if $\|x + y\|_\infty \le 1$.

**Basic parameters of $B_{d,M}$ (proved here for completeness):**
1. *Order:* $|V_{d,M}| = (2M+1)^{d+1} - (2M-1)^{d+1} = 2\sum_{j=0}^{d} (2M+1)^j (2M-1)^{d-j} \le 2(d+1)(2M+1)^d$.
2. *Maximum degree:* For any $x \in V_{d,M}$, choose a coordinate $i^*$ with $|x_{i^*}| = M$. Any neighbour $y$ satisfies $y_j \in \{-x_j - 1, -x_j, -x_j + 1\}$ for every $j$, and since $|y_{i^*}| \le M$, the value $-x_{i^*} - \operatorname{sgn}(x_{i^*})$ (which has magnitude $M+1$) is forbidden. Thus at most $2$ choices remain for $y_{i^*}$ and at most $3$ for each other coordinate, giving $\Delta(B_{d,M}) \le 2 \cdot 3^d$.
3. *Odd girth:* Let $x_0, x_1, \dots, x_{2t+1} = x_0$ be any odd closed walk in $B_{d,M}$. Put $w_j = (-1)^j x_j$ for $0 \le j \le 2t+1$. Then $w_0 = x_0$, $w_{2t+1} = -x_0$, and $\|w_{j+1} - w_j\|_\infty = \|x_{j+1} + x_j\|_\infty \le 1$. By the triangle inequality,
   $$2M = \|x_0 - (-x_0)\|_\infty \le \sum_{j=0}^{2t} \|w_{j+1} - w_j\|_\infty \le 2t + 1.$$
   Since $2M$ is even and $2t+1$ is odd, $2t + 1 \ge 2M + 1$. Thus $\operatorname{og}(B_{d,M}) \ge 2M + 1$.
4. *Chromatic number:* $\chi(B_{d,M}) \ge d + 2$. A complete self-contained proof via Fan's antipodal parity count on the Kuhn triangulation of $\partial([-M,M]^{d+1})$ is given in Appendix A.

**Theorem 3.1 ($r$-Colourable Edge-Deletion Bound for $B_{d,M}$).**
*For every integer $r \ge 2$, every $d \ge 1$, every $M \ge 2$, and every finite subgraph $H \subseteq B_{d,M}$,*
$$b^{(r)}(H) \le 3^d \left(\frac{(r-1)(d+1)}{M}\right)^{r-1} |V(H)|.$$
*In particular:*
1. *Every subgraph $H \subseteq B_{d,M}$ with $|V(H)| < 3^{-d}\bigl(M / ((r-1)(d+1))\bigr)^{r-1}$ is $r$-colourable ($b^{(r)}(H) = 0$).*
2. *For $d = k - 2 \ge r - 1$, since $|V(B_{k-2,M})| \le 2(k-1)(2M+1)^{k-2}$, every subgraph $H \subseteq B_{k-2,M}$ satisfies*
   $$b^{(r)}(H) \le C_{k,r}\,|V(H)|^{\,1 - \frac{r-1}{k-2}}, \qquad\text{and}\qquad b^{(r)}(B_{k-2,M}) = O_{k,r}\!\left(M^{\,k - r - 1}\right).$$

*Proof.* Put $m = r - 1 \ge 1$. Draw $m$ independent random vectors $a^{(1)}, \dots, a^{(m)}$ uniformly from $[-1, 1]^{d+1}$. For each vertex $x \in V_{d,M}$, define
$$z(x) := \bigl(a^{(1)} \cdot x,\; \dots,\; a^{(m)} \cdot x\bigr) \in \mathbb{R}^m,$$
and assign $x$ the colour $c(z(x)) \in \{1, \dots, r\}$ from Section 2.

Fix any edge $xy \in E(H)$. Since $\|x + y\|_\infty \le 1$ and $\|a^{(j)}\|_1 \le d + 1$ for every $j \in \{1, \dots, m\}$,
$$\bigl|z_j(x) + z_j(y)\bigr| = \bigl|a^{(j)} \cdot (x + y)\bigr| \le \|a^{(j)}\|_1\,\|x + y\|_\infty \le d + 1,$$
so $\|z(x) + z(y)\|_\infty \le d + 1$. If $xy$ is monochromatic under $c(z(\cdot))$, then Lemma 2.1 gives
$$\|z(x)\|_\infty \le m\,\|z(x) + z(y)\|_\infty \le m(d + 1),$$
meaning that $|a^{(j)} \cdot x| \le m(d + 1)$ holds simultaneously for all $j = 1, \dots, m$.

Fix an index $i^* \in \{1, \dots, d+1\}$ with $|x_{i^*}| = M$. Conditioning on all coordinates of $a^{(j)}$ except $a^{(j)}_{i^*}$, the inequality $|a^{(j)} \cdot x| \le m(d+1)$ restricts $a^{(j)}_{i^*} \in [-1, 1]$ to an interval of length at most $2m(d+1)/M$ inside $[-1,1]$ (which has length $2$). Hence
$$\mathbb{P}\bigl(|a^{(j)} \cdot x| \le m(d+1)\bigr) \le \frac{m(d+1)}{M}.$$
By independence of $a^{(1)}, \dots, a^{(m)}$,
$$\mathbb{P}\bigl(c(z(x)) = c(z(y))\bigr) \le \left(\frac{m(d+1)}{M}\right)^m = \left(\frac{(r-1)(d+1)}{M}\right)^{r-1}.$$
Because $|E(H)| \le \frac{1}{2}\Delta(B_{d,M})|V(H)| \le 3^d |V(H)|$, linearity of expectation gives
$$\mathbb{E}\bigl[\#\{\text{monochromatic edges of } H\}\bigr] \le 3^d \left(\frac{(r-1)(d+1)}{M}\right)^{r-1} |V(H)|.$$
Therefore there exists a choice of $(a^{(1)}, \dots, a^{(m)})$ whose induced $r$-colouring has at most that many monochromatic edges; deleting them leaves an $r$-colourable graph, establishing the main inequality.

Consequence (1) follows because $b^{(r)}(H)$ is a nonnegative integer strictly less than $1$. For Consequence (2), let $d = k - 2$; since $M \ge 2$ and $|V(H)| \le |V_{d,M}| \le 2(d+1)(2M+1)^d \le 2(d+1)(3M)^d$, we have $M \ge \frac{1}{3}\bigl(|V(H)|/(2(d+1))\bigr)^{1/d}$, and substituting this into the main inequality gives $b^{(r)}(H) \le C_{k,r} |V(H)|^{1 - (r-1)/d}$, while substituting $|V(B_{d,M})| = O_d(M^d)$ gives $b^{(r)}(B_{d,M}) = O_{d,r}(M^{d - (r-1)}) = O_{k,r}(M^{k-r-1})$. $\square$

At the critical dimension $d = r - 1$ ($\chi(B_{r-1,M}) \ge r + 1$), a single **deterministic** coordinate projection achieves a constant edge-deletion cost independent of $M$.

**Proposition 3.2 (Deterministic Constant-Cost $r$-Colouring of $B_{r-1,M}$).**
*Let $r \ge 2$, $m = r - 1$, and $M \ge r$. Colour each $x = (x_1, \dots, x_m, x_{m+1}) \in V_{m,M}$ by $c(x_1, \dots, x_m) \in \{1, \dots, r\}$ (breaking ties by least index). Then every monochromatic edge $xy \in E(B_{m,M})$ satisfies*
$$\|(x_1, \dots, x_m)\|_\infty \le m, \qquad \|(y_1, \dots, y_m)\|_\infty \le m, \qquad \{x_{m+1}, y_{m+1}\} = \{M, -M\}.$$
*Consequently, the number of monochromatic edges is an exact constant $K_r$ independent of $M$ for all $M \ge r$, satisfying $b^{(r)}(B_{r-1,M}) \le K_r \le (2r-1)^{r-1} 3^{r-1}$. Exact values are $K_2 = 3$, $K_3 = 9$, and $K_4 = 31$ (already holding for all $M \ge 2$).*

*Proof.* Let $xy \in E(B_{m,M})$ be monochromatic, and write $z = (x_1, \dots, x_m)$ and $w = (y_1, \dots, y_m)$. Then $\|z + w\|_\infty \le \|x + y\|_\infty \le 1$. By Lemma 2.1, $\|z\|_\infty \le m \|z + w\|_\infty \le m$, and symmetrically $\|w\|_\infty \le m$. Since $M \ge r = m + 1 > m$ and $\|x\|_\infty = \|y\|_\infty = M$, we must have $|x_{m+1}| = |y_{m+1}| = M$. Finally, $|x_{m+1} + y_{m+1}| \le 1 < 2M$ forces $y_{m+1} = -x_{m+1}$. Orienting each monochromatic edge from $x_{m+1} = M$ to $y_{m+1} = -M$ identifies the monochromatic edges bijectively with pairs $(z, w) \in \{-m, \dots, m\}^m \times \{-m, \dots, m\}^m$ satisfying $\|z + w\|_\infty \le 1$ and $c(z) = c(w)$, a finite set independent of $M$ of size at most $(2m+1)^m 3^m = (2r-1)^{r-1} 3^{r-1}$. Direct enumeration of this finite set (confirmed independently in `verify_all.py` and `verify_independent.py`) yields $K_2 = 3$, $K_3 = 9$, and $K_4 = 31$. Moreover, for $r \in \{3, 4\}$ under least-index tie-breaking, this exhaustive enumeration over $\{-m,\dots,m\}^m$ shows that every monochromatic pair $(z, w)$ actually satisfies $\|z\|_\infty \le 1$ and $\|w\|_\infty \le 1$, so $|x_{m+1}| = |y_{m+1}| = M$ and the exact counts $K_3 = 9$ and $K_4 = 31$ already hold for all $M \ge 2$. $\square$

---

## 4. Exact Odd-Girth Exponent for $b^{(r)}(H)$

We now prove matching lower bounds on $b^{(r)}(H)$ in terms of chromatic number and odd girth, completely from first principles.

**Lemma 4.1 (Chromatic-Deletion Descent; extending the $r = 2, \chi(H[Y]) = 2$ case of `doi:10.5281/zenodo.25091168`, Theorem 5.3).**
*Let $r \ge 2$ be an integer, let $H$ be a finite graph, and let $D \subseteq E(H)$ be a nonempty edge set such that $\chi(H - D) \le r$. Let $Y = V(D)$ be the set of endpoints of edges in $D$ (so $|Y| \le 2|D|$). Then*
$$\chi(H) \le r - 1 + \chi(H[Y]).$$
*In particular, whenever $\chi(H) \ge r + 1$, any edge set $D$ of minimum size $|D| = b^{(r)}(H)$ with $\chi(H - D) \le r$ is nonempty, so $Y = V(D)$ satisfies $|Y| \le 2 b^{(r)}(H)$ and $\chi(H[Y]) \ge \chi(H) - r + 1$.*

*Proof.* Since $D$ is nonempty, $H[Y]$ contains at least one edge, so $q := \chi(H[Y]) \ge 2$. Let $I_1, \dots, I_q$ be the colour classes of a proper $q$-colouring of $H[Y]$. Because $I_q$ is independent in $H[Y]$, no edge of $D$ has both endpoints in $I_q$; hence every edge of $D$ has at least one endpoint in $U := I_1 \cup \dots \cup I_{q-1}$. Therefore $H - U \subseteq H - D$ has a proper $r$-colouring using colours $\{1, \dots, r\}$. Assigning colour $r + j$ to every vertex of the independent set $I_j$ ($1 \le j \le q - 1$) produces a proper $(r + q - 1)$-colouring of $H$. When $\chi(H) \ge r + 1$, no empty deletion set leaves an $r$-colourable graph, so $D \ne \emptyset$ holds automatically. $\square$

**Lemma 4.2 (Closed-Neighbourhood Cover-to-Colouring; refining Lemma 3.2 of `doi:10.5281/zenodo.25091168` by relaxing one closed-neighbourhood condition to bipartiteness).**
*Let $H$ be a finite graph and $m \ge 0$ an integer. Suppose $V(H) = Y_0 \cup Y_1 \cup \dots \cup Y_m$, where $H[Y_0]$ is bipartite and $H[N_H[Y_j]]$ is bipartite for every $1 \le j \le m$. Then $\chi(H) \le m + 2$.*

*Proof.* For each $1 \le j \le m$, fix a proper bipartition $N_H[Y_j] = P_j \sqcup Q_j$ of $H[N_H[Y_j]]$. Each $P_j$ is an independent set in $H$. Assign each vertex $v \in \bigcup_{j=1}^m P_j$ the colour $2 + j(v)$, where $j(v)$ is the least index with $v \in P_j$; this uses at most $m$ colours $\{3, \dots, m+2\}$ and is proper on $P := \bigcup_{j=1}^m P_j$. Let $R := V(H) \setminus P$. Any vertex $v \in R \cap (Y_1 \cup \dots \cup Y_m)$ lies in $Y_j \setminus P_j \subseteq Q_j$ for some $j$, so every $H$-neighbour of $v$ lies in $N_H[Y_j] \setminus Q_j = P_j \subseteq P$; thus $v$ is isolated in $H[R]$. Every remaining vertex of $R$ lies in $Y_0$, and $H[Y_0]$ is bipartite. Hence $H[R]$ is bipartite and can be properly coloured with $\{1, 2\}$, giving a proper $(m+2)$-colouring of $H$. $\square$

**Lemma 4.3 (Self-Contained Hockey-Stick Odd-Girth Order Bound).**
*Let $p \ge 3$ and $g \ge 5$ be integers. Every finite graph $H$ with $\chi(H) \ge p$ and $\operatorname{og}(H) \ge g$ satisfies*
$$|V(H)| \ge \binom{\left\lfloor \frac{g - 5}{6} \right\rfloor + p - 2}{p - 2}.$$

*Proof.* Put $s := \lfloor (g - 1) / 2 \rfloor \ge 2$, so $2s + 1 \le g$ and every odd cycle in $H$ has length at least $2s + 1$. Set $r_0 := s - 2 = \lfloor (g - 5) / 2 \rfloor \ge 0$. Notice that for every vertex $x \in V(H)$ and every $0 \le j \le r_0$, the ball $B_H(x, j + 1)$ induces a bipartite graph: an edge between two vertices at equal distance $d \le j + 1$ from $x$ would close an odd closed walk of length at most $2(j + 1) + 1 \le 2s - 1 < g$, contradicting $\operatorname{og}(H) \ge g$, so parity of $\operatorname{dist}_H(x, \cdot)$ properly 2-colours $H[B_H(x, j + 1)]$.

For any subset $Z \subseteq V(H)$ and integer $m \ge 0$, say that $Z$ is **$m$-obstinate** (in $H$) if $Z$ cannot be covered by sets $Y_0, Y_1, \dots, Y_m \subseteq V(H)$ such that $H[Y_0]$ is bipartite and $H[N_H[Y_j]]$ is bipartite for every $1 \le j \le m$. We prove by induction on $m \ge 0$ the following claim:

> **Claim.** *If $Z \subseteq V(H)$ is $m$-obstinate, then there exists a vertex $x \in Z$ such that*
> $$|B_H(x, i) \cap Z| \ge \binom{\lfloor i / 3 \rfloor + m + 1}{m + 1} \qquad \text{for all } 0 \le i \le r_0.$$

*Base case $m = 0$.* If $Z$ is $0$-obstinate, then $H[Z]$ is not bipartite, so $H[Z]$ contains an odd cycle $C$ of length $L \ge g \ge 2s + 1$. Pick any vertex $x \in V(C)$. For every $0 \le i \le r_0 = s - 2$, we have $2i + 1 \le 2s - 3 < L$, so the $2i + 1$ vertices of $C$ at $C$-distance at most $i$ from $x$ are pairwise distinct, lie in $Z$, and have $H$-distance at most $i$ from $x$. Thus
$$|B_H(x, i) \cap Z| \ge 2i + 1 \ge \lfloor i / 3 \rfloor + 1 = \binom{\lfloor i / 3 \rfloor + 1}{1}.$$

*Induction step $m - 1 \to m$ ($m \ge 1$).* Assume the claim holds for $m - 1$, and let $Z \subseteq V(H)$ be $m$-obstinate. Choose a subset $Z_1 \subseteq Z$ of **minimum cardinality** such that $Y := Z \setminus Z_1$ has $H[N_H[Y]]$ bipartite (such $Z_1$ exists since $Z_1 = Z$ gives $Y = \emptyset$). Then $Z_1$ is $(m-1)$-obstinate: if $Z_1$ were covered by $Y_0, Y_1, \dots, Y_{m-1}$, then $Z = Z_1 \cup Y$ would be covered by $Y_0, Y_1, \dots, Y_{m-1}, Y$, contradicting that $Z$ is $m$-obstinate.

By the induction hypothesis applied to $Z_1$, there exists $x \in Z_1$ such that
$$|B_H(x, i) \cap Z_1| \ge \binom{\lfloor i / 3 \rfloor + m}{m} \qquad \text{for all } 0 \le i \le r_0. \tag{2}$$
Fix any $i \in \{0, 1, \dots, r_0\}$, and set $t := \lfloor i / 3 \rfloor$. For every integer $q$ with $0 \le q \le t - 1$, put $j = 3q$ (note $j + 3 \le 3t \le i \le r_0$) and define the three-layer shell
$$T_q := S_H(x, 3q + 1) \cup S_H(x, 3q + 2) \cup S_H(x, 3q + 3),$$
together with the modified subset of $Z$,
$$Z_1' := \bigl(Z_1 \setminus B_H(x, 3q)\bigr) \cup (Z \cap T_q), \qquad Y' := Z \setminus Z_1'.$$
One checks directly that
$$Y' = \bigl(Z \cap B_H(x, 3q)\bigr) \cup \bigl(Y \setminus B_H(x, 3q + 3)\bigr).$$
Let $A := N_H[Z \cap B_H(x, 3q)] \subseteq B_H(x, 3q + 1)$ and $B := N_H[Y \setminus B_H(x, 3q + 3)]$. By the triangle inequality, every vertex of $B$ has $H$-distance at least $3q + 3$ from $x$, while every vertex of $A$ has $H$-distance at most $3q + 1$ from $x$. Therefore $A$ and $B$ are disjoint and have no edges between them in $H$. Moreover, $H[A]$ is bipartite (since $A \subseteq B_H(x, 3q + 1)$ and $3q \le r_0$) and $H[B]$ is bipartite (since $B \subseteq N_H[Y]$). Hence $H[N_H[Y']] = H[A \cup B]$ is bipartite.

By minimality of $|Z_1|$, we have $|Z_1| \le |Z_1'|$. Because $Z_1 \cap B_H(x, 3q)$ is disjoint from $T_q$,
$$|Z_1'| = |Z_1| - |B_H(x, 3q) \cap Z_1| + |(Z \setminus Z_1) \cap T_q|,$$
and therefore
$$|(Z \setminus Z_1) \cap T_q| \ge |B_H(x, 3q) \cap Z_1| \ge \binom{q + m}{m}.$$
The shells $T_0, T_1, \dots, T_{t-1}$ are pairwise disjoint subsets of $B_H(x, 3t) \subseteq B_H(x, i)$. Summing and applying (2) together with the hockey-stick identity gives
$$|B_H(x, i) \cap Z| \ge |B_H(x, i) \cap Z_1| + \sum_{q=0}^{t-1} |(Z \setminus Z_1) \cap T_q| \ge \binom{t + m}{m} + \sum_{q=0}^{t-1} \binom{q + m}{m} = \binom{t + m + 1}{m + 1},$$
completing the induction.

Finally, if $\chi(H) \ge p \ge 3$, then Lemma 4.2 shows that $V(H)$ is $(p - 3)$-obstinate. Applying the Claim with $m = p - 3$ and $i = r_0 = \lfloor (g - 5) / 2 \rfloor$, and using $\lfloor \lfloor (g-5)/2 \rfloor / 3 \rfloor = \lfloor (g-5)/6 \rfloor$, gives
$$|V(H)| \ge |B_H(x, r_0)| \ge \binom{\lfloor (g - 5) / 6 \rfloor + p - 2}{p - 2}. \qquad \square$$

**Theorem 4.4 (Exact Odd-Girth Order of $b^{(r)}(H)$).**
*Let $r \ge 2$ and $k \ge r + 2$ be integers. Every finite graph $H$ with $\chi(H) \ge k$ and odd girth $g = \operatorname{og}(H) \ge 5$ satisfies*
$$b^{(r)}(H) \ge \frac{1}{2}\binom{\left\lfloor \frac{g - 5}{6} \right\rfloor + k - r - 1}{k - r - 1},$$
*and at $k = r + 2$ satisfies the sharper bound $b^{(r)}(H) \ge \lceil g / 2 \rceil$.*
*Combining this with Theorem 3.1 ($d = k - 2$), for every fixed $r \ge 2$ and $k \ge r + 1$,*
$$\min\bigl\{ b^{(r)}(H) : \chi(H) \ge k,\; \operatorname{og}(H) \ge g \bigr\} = \Theta_{k,r}\!\left(g^{\,k - r - 1}\right) \qquad (g \to \infty).$$

*Proof.* Let $D \subseteq E(H)$ achieve $|D| = b^{(r)}(H)$ with $\chi(H - D) \le r$, and set $Y = V(D)$, so $|Y| \le 2 b^{(r)}(H)$. Since $\chi(H) \ge k \ge r + 2$, $D$ is nonempty and Lemma 4.1 gives $\chi(H[Y]) \ge k - r + 1 \ge 3$. Moreover, $\operatorname{og}(H[Y]) \ge \operatorname{og}(H) = g$.
- At $k = r + 2$, $\chi(H[Y]) \ge 3$ means $H[Y]$ contains an odd cycle, so $2 b^{(r)}(H) \ge |Y| \ge g$, whence $b^{(r)}(H) \ge \lceil g / 2 \rceil$.
- For general $k \ge r + 2$, applying Lemma 4.3 to $H[Y]$ with $p = k - r + 1 \ge 3$ gives
  $$2 b^{(r)}(H) \ge |Y| \ge \binom{\lfloor (g - 5)/6 \rfloor + k - r - 1}{k - r - 1},$$
  which is $\Omega_{k,r}(g^{k - r - 1})$.

For the matching upper bound when $k \ge r + 2$, take $H = B_{k-2, M}$ with $M = \lceil g / 2 \rceil \ge 2$. Then $\chi(H) \ge k$, $\operatorname{og}(H) \ge 2M + 1 > g$, and Theorem 3.1 gives $b^{(r)}(H) = O_{k,r}(M^{k - r - 1}) = O_{k,r}(g^{k - r - 1})$. At $k = r + 1$, $k - r - 1 = 0$: every graph with $\chi(H) \ge r + 1$ has $b^{(r)}(H) \ge 1$, while Proposition 3.2 gives $B_{r-1, M}$ with $\chi \ge r + 1$, $\operatorname{og} \ge 2M + 1 > g$, and $b^{(r)}(B_{r-1, M}) \le K_r = O_r(1)$. $\square$

---

## 5. Expanding-Layer Graphs for $r$-Colourable Local Edge Deletion

We now extend the expanding-layer construction (introduced for $r = 2$ in `doi:10.5281/zenodo.25091168`, Theorem 5.1, via Csorba's box-complex homomorphism) to general $r \ge 2$ using Lemma 2.1.

### Construction of one expanding-layer block $G(a, M, R)$

Fix integers $a \ge 1$, $M \ge 4$, and $R \ge 2$. Put $L_j := 2^j M$ for $0 \le j \le R$. Define a finite graph $G(a, M, R)$ as follows:
- **Vertices:** For each height $h \in \{-R, \dots, R\}$, include all pairs $(u, h)$ with $u \in L_{|h|}^{-1}\mathbb{Z}^{a+1}$ and $\|u\|_\infty = 1$. Add two pole vertices $P_+$ and $P_-$.
- **Edges:**
  1. $P_+$ is adjacent to $P_-$, $P_+$ is adjacent to every $(u, -R)$, and $P_-$ is adjacent to every $(u, R)$.
  2. Two distinct non-pole vertices $(u, h)$ and $(v, k)$ are adjacent if and only if
     $$|h + k| \le 1 \qquad\text{and}\qquad \|u + v\|_\infty \le \frac{3}{\min(L_{|h|},\, L_{|k|})}. \tag{3}$$

Notice that $|h + k| \le 1$ implies $\bigl||h| - |k|\bigr| \le 1$, so every non-pole edge joins absolute heights differing by at most $1$.

**Properties of $G(a, M, R)$:**
1. *Chromatic number $\chi(G(a, M, R)) \ge a + 3$.* Consider the boundary of the $(a+2)$-dimensional box $[-1, 1]^{a+1} \times [-R - 1, R + 1]$ with an antipodally symmetric Kuhn triangulation: on the side faces use horizontal mesh $1/L_R$ and vertical step $1$, and on the top and bottom faces ($h = \pm(R+1)$) use horizontal mesh $1/L_R$. Define a map $\pi$ from its vertices to $V(G(a, M, R))$ by sending the face $h = R + 1$ to $P_+$, the face $h = -R - 1$ to $P_-$, and each vertex $(w, h)$ with $|h| \le R$ to $(u, h)$, where each coordinate of $u \in L_{|h|}^{-1}\mathbb{Z}^{a+1}$ is a nearest grid point to the corresponding coordinate of $w$, breaking ties towards $0$. Then $\pi(-x) = -\pi(x)$ (with $-P_\pm = P_\mp$) and $\|u\|_\infty = 1$ since coordinates $\pm 1$ belong to $L_{|h|}^{-1}\mathbb{Z}$. If $x, y$ lie in a common simplex of the triangulation, then $\pi(x)$ and $-\pi(y)$ are distinct and adjacent in $G(a, M, R)$:
   - if both are non-poles, their heights $h, k$ satisfy $|h - k| \le 1$, so $|h + (-k)| \le 1$; before rounding $\|x_{\mathrm{hor}} - y_{\mathrm{hor}}\|_\infty \le 1/L_R$, and the two roundings add at most $\frac{1}{2L_{|h|}} + \frac{1}{2L_{|k|}} \le \frac{1}{\min(L_{|h|}, L_{|k|})}$, so $\|\pi(x)_{\mathrm{hor}} + (-\pi(y))_{\mathrm{hor}}\|_\infty \le \frac{1}{L_R} + \frac{1}{\min(L_{|h|}, L_{|k|})} \le \frac{2}{\min(L_{|h|}, L_{|k|})} < \frac{3}{\min(L_{|h|}, L_{|k|})}$, and they cannot coincide since if $\pi(x) = -\pi(y)$ then $\pi(x)_{\mathrm{hor}} = -\pi(y)_{\mathrm{hor}}$ and $\|\pi(x)_{\mathrm{hor}} + (-\pi(y))_{\mathrm{hor}}\|_\infty = \|2\pi(x)_{\mathrm{hor}}\|_\infty = 2 > 2/M$ (as $M \ge 4$);
   - if $x$ lies on the top face $h = R + 1$, then $y$ lies at height $R + 1$ or $R$, so $\pi(x) = P_+$ and $-\pi(y)$ is either $P_-$ or lies at height $-R$, both adjacent to $P_+$; the bottom face is symmetric.
   Hence any proper $(a+2)$-colouring of $G(a, M, R)$ pulls back via $\pi$ to a colouring of the triangulated $(a+1)$-sphere with no simplex containing two vertices whose images are antipodal of the same colour, contradicting Fan's antipodal parity count in Appendix A. Thus $\chi(G(a, M, R)) \ge a + 3$.

2. *Height-$0$ bipartization cost.* Deleting all edges incident with height $0$ leaves a bipartite graph: colour $P_+$ and all vertices with $h > 0$ by colour $1$, and colour $P_-$ and all vertices with $h < 0$ by colour $2$. Every remaining edge joins opposite signs. How many edges are incident with height $0$? There are $|V_{a,M}| \le 2(a+1)(2M+1)^a \le 2(a+1)(3M)^a$ vertices at height $0$. A vertex $(u, 0)$ has neighbours only at heights $k \in \{-1, 0, 1\}$, with $\|u + v\|_\infty \le 3/M$: at height $0$ (mesh $1/M$) there are at most $7^{a+1}$ neighbours, and at each height $\pm 1$ (mesh $1/(2M)$) there are at most $13^{a+1}$ neighbours. Thus deleting at most $D_a M^a$ edges (with $D_a := 2(a+1)3^a(7^{a+1} + 2 \cdot 13^{a+1})$) makes the entire block bipartite, hence $r$-colourable for every $r \ge 2$.

3. *Odd girth.* Because every edge not incident with height $0$ joins opposite signs, every odd cycle must visit height $0$. Any odd cycle visiting a pole (which connects only to $|h| = R$ and the other pole) must traverse from height $0$ to $|h| = R$ and back, taking at least $2R$ steps. Any odd cycle avoiding poles satisfies $\|u_{t+1} + u_t\|_\infty \le 3/M$ on every step; reversing the sign of every second vertex gives a walk from $u_0$ to $-u_0$ ($\ell_\infty$-distance $2$) with steps of $\ell_\infty$-length at most $3/M$, requiring at least $\lceil 2M/3 \rceil$ steps. Thus $\operatorname{og}(G(a, M, R)) \ge \min(2R, \lceil 2M/3 \rceil)$.

4. *Small-subset $r$-colourable deletion bound.* Let $r \ge 2$ and let $X \subseteq V(G(a, M, R))$ satisfy $|X| = m < R$. Since $m < R$, some absolute height $h_0 \in \{1, \dots, R\}$ is unused by $X$ (neither $+h_0$ nor $-h_0$ appears in $X$). No edge of $G[X]$ joins a vertex of absolute height $> h_0$ (including poles) to a vertex of absolute height $< h_0$.
   - On vertices of $X$ with $|h| > h_0$ (including poles): colour by the sign of $h$ using colours $\{1, 2\} \subseteq \{1, \dots, r\}$, producing $0$ monochromatic edges.
   - On vertices of $X$ with $|h| < h_0$: draw $r - 1$ independent uniform vectors $a^{(1)}, \dots, a^{(r-1)} \in [-1, 1]^{a+1}$, set $z(u) = (a^{(1)} \cdot u, \dots, a^{(r-1)} \cdot u) \in \mathbb{R}^{r-1}$, and colour $(u, h)$ by $c(z(u)) \in \{1, \dots, r\}$.
   Consider an edge $e = (u, h)(v, k)$ with $|h|, |k| < h_0$, and let $j = \min(|h|, |k|)$, assuming without loss of generality $|h| = j$. By (3), $\|u + v\|_\infty \le 3 / L_j$, so $\|z(u) + z(v)\|_\infty \le 3(a+1)/L_j$. By Lemma 2.1, if $e$ is monochromatic then $\|z(u)\|_\infty \le 3(r-1)(a+1)/L_j$. Since $\|u\|_\infty = 1$, conditioning on the remaining coordinates of each $a^{(t)}$ and using independence yields
   $$\mathbb{P}(e \text{ is monochromatic}) \le \left(\frac{3(r-1)(a+1)}{L_j}\right)^{r-1}.$$
   Charge $e$ to its endpoint at the smaller absolute height $j$. Each vertex $(u, h)$ with $|h| = j$ has at most $7^{a+1}$ neighbours at height $-h$ (mesh $L_j$) and at most $2 \cdot 13^{a+1}$ neighbours at absolute height $j + 1$ (mesh $2L_j$). Setting $E_{a,r} := (7^{a+1} + 2 \cdot 13^{a+1})\bigl(3(r-1)(a+1)\bigr)^{r-1}$ and letting $m_j$ denote the number of vertices of $X$ at absolute height $j$, linearity of expectation gives
   $$b^{(r)}(G(a, M, R)[X]) \le E_{a,r} \sum_{j=0}^{h_0 - 1} \frac{m_j}{L_j^{r-1}}, \qquad m_j \le K_a L_j^a, \qquad \sum_{j=0}^{h_0 - 1} m_j \le m, \tag{4}$$
   where $K_a := 4(a+1)3^a$ (since at most two heights $\pm j$ contribute $|V_{a, L_j}| \le 2(a+1)(3L_j)^a$ each).

**Theorem 5.1 (Expanding-Layer Graphs for $r$-Colourable Edge Deletion).**
*For every integer $r \ge 2$ and every integer $a \ge r - 1$, there exists a countable, locally finite graph $G$ (a disjoint union of finite blocks $G(a, M_i, R_i)$ with $\operatorname{og} \to \infty$) such that $\chi_e(G) \ge a + 3$ and:*
- *for $a = r - 1$ ($\chi_e(G) \ge r + 2$): $b_G^{(r)}(n) \le A_r \log_2(2 + n)$ for all $n \ge 1$;*
- *for $a \ge r$ ($\chi_e(G) \ge a + 3$): $b_G^{(r)}(n) \le A_{a,r}\, n^{1 - \frac{r-1}{a}}$ for all $n \ge 1$;*
*where $A_r$ and $A_{a,r}$ depend only on $(a, r)$. Moreover, for any prescribed order $n_0 \ge 1$, $G$ can be chosen so that $b_G^{(r)}(n) = 0$ for all $1 \le n \le n_0$.*

*Proof.* Choose an initial base mesh $M_1 \ge 4$ (chosen large enough below if $b_G^{(r)}(n) = 0$ for $n \le n_0$ is desired). For each $i \ge 1$, set
$$R_i := \begin{cases} 2^{\,M_i^{r-1}} & \text{if } a = r - 1, \\[4pt] \left\lceil M_i^{\,\frac{a^2}{a - (r - 1)}} \right\rceil & \text{if } a \ge r, \end{cases}$$
and choose $M_{i+1} \ge 2^{R_i + 1} M_i$ recursively. Let $G$ be the vertex-disjoint union of the blocks $G_i := G(a, M_i, R_i)$ for $i \ge 1$. Each $G_i$ is finite, so $G$ is countable and locally finite. Any finite edge set $D \subseteq E(G)$ meets only finitely many blocks, leaving all remaining blocks untouched; since $\chi(G_i) \ge a + 3$, we have $\chi_e(G) \ge a + 3$.

Because $M_{i+1} \ge 2^{R_i + 1} M_i = 2 L_{R_i}^{(i)}$, the collection $\mathcal{L} = \{L_j^{(i)} : i \ge 1,\; 0 \le j \le R_i\}$ of all mesh scales across all blocks forms a strictly increasing sequence growing by at least a factor of $2$ at every step. Also $M_{i+1}^a \ge 2 M_i^a$.

Let $X \subseteq V(G)$ have $|X| = n \ge 1$, and put $n_i = |X \cap V(G_i)|$, so $\sum_{i \ge 1} n_i = n$.
1. *Large intersections ($n_i \ge R_i$):* Delete all edges incident with height $0$ in $G_i$, at cost at most $D_a M_i^a$. Let $i^*$ be the largest index with $n_i \ge R_i$ (if any). Since $M_{i+1}^a \ge 2 M_i^a$, the sum over all such $i$ is at most $2 D_a M_{i^*}^a$:
   - If $a = r - 1$, then $M_{i^*}^{r-1} = \log_2 R_{i^*} \le \log_2 n_{i^*} \le \log_2 n$, giving total cost at most $2 D_{r-1} \log_2 n$.
   - If $a \ge r$, then $M_{i^*}^a \le R_{i^*}^{1 - \frac{r-1}{a}} \le n^{1 - \frac{r-1}{a}}$, giving total cost at most $2 D_a n^{1 - \frac{r-1}{a}}$.
2. *Small intersections ($n_i < R_i$):* Apply (4) to each such block $G_i$ and sum over all distinct mesh scales $L \in \mathcal{L}$ represented in those blocks (with $m_L \le K_a L^a$ and $\sum_L m_L \le n$). Split at the threshold $T := n^{1/a}$:
   - *Scales $L > T$:* $\sum_{L > T} \frac{m_L}{L^{r-1}} \le \frac{1}{T^{r-1}} \sum_{L > T} m_L \le \frac{n}{n^{(r-1)/a}} = n^{1 - \frac{r-1}{a}}$ (which equals $1$ when $a = r - 1$).
   - *Scales $L \le T$:*
     - If $a = r - 1$: each scale contributes $m_L / L^{r-1} \le K_{r-1}$. Because the scales in $\mathcal{L}$ grow by at least a factor of $2$ starting from $M_1 \ge 4$, since $s \ge 1$ such scales satisfy $4 \cdot 2^{s-1} \le T$ (so $s \le \log_2 T - 1 < \log_2 n$, while $s = 0 \le \log_2 n$ holds trivially for $n \ge 1$), the number of scales $L \le T = n^{1/(r-1)}$ is at most $\log_2 n$, giving total contribution at most $E_{r-1,r} K_{r-1} \log_2 n$.
     - If $a \ge r$: each scale contributes $m_L / L^{r-1} \le K_a L^{a - (r-1)}$. Since $a - (r - 1) \ge 1$ and the scales double at each step, this geometric sum is bounded by $2 K_a T^{a - (r-1)} = 2 K_a n^{1 - \frac{r-1}{a}}$.

Adding the contributions yields $b^{(r)}(G[X]) \le A_r \log_2(2 + n)$ when $a = r - 1$ and $b^{(r)}(G[X]) \le A_{a,r} n^{1 - (r-1)/a}$ when $a \ge r$, with explicit constants $A_r = 2 D_{r-1} + E_{r-1,r}(K_{r-1} + 1)$ and $A_{a,r} = 2 D_a + E_{a,r}(2 K_a + 1)$ independent of $M_1$. Finally, if $n \le n_0$ and we choose $M_1$ so that $R_1 > n_0$ and $E_{a,r} n_0 / M_1^{r-1} < 1$, then every $X$ of size $n \le n_0$ has $n_i < R_i$ for all $i$ and $b^{(r)}(G[X]) \le E_{a,r} n / M_1^{r-1} < 1$, so $b^{(r)}(G[X]) = 0$. $\square$

**Corollary 5.2 (Improved Finite $r$-Partite Gallai–Lovász Exponent and Non-Attainment at $k = r + 2$).**
*For integers $r \ge 2$ and $k \ge r + 2$, let $\alpha_k^{(r)}$ be the infimum of all $\alpha \ge 0$ for which there exist a constant $C$ and finite graphs $H$ of chromatic number at least $k$ and arbitrarily large odd girth satisfying $b^{(r)}(H') \le C |V(H')|^\alpha$ for every nonempty subgraph $H' \subseteq H$. Then:*
$$\alpha_k^{(r)} \le 1 - \frac{r - 1}{k - 3}.$$
*In particular, for every $r \ge 3$ and $k \ge r + 2$, this strictly improves both the antipodal lattice exponent $1 - (r-1)/(k-2)$ of Theorem 3.1 and the $r = 2$ fallback $1 - 1/(k-3)$. At $k = r + 2$, we have $\alpha_{r+2}^{(r)} = 0$: this infimum is **not attained** by any constant budget (since Theorem 4.4 forces $b^{(r)}(H) \ge \lceil \operatorname{og}(H)/2 \rceil$), yet is approached logarithmically ($b^{(r)}(H') = O_r(\log(2 + |V(H')|))$).*

*Proof.* Take the individual blocks $G(a, M_i, R_i)$ of Theorem 5.1 with $a = k - 3 \ge r - 1$. Their chromatic numbers are at least $a + 3 = k$, their odd girths satisfy $\operatorname{og}(G(a, M_i, R_i)) \ge \min(2R_i, \lceil 2M_i/3 \rceil) \to \infty$, and every nonempty subgraph $H'$ inherits the uniform bound $O_r(\log(2 + |V(H')|))$ (for $k = r + 2$) or $O_{k,r}(|V(H')|^{1 - (r-1)/(k-3)})$ (for $k \ge r + 3$). Non-attainment of $\alpha = 0$ at $k = r + 2$ follows immediately from Theorem 4.4: if $b^{(r)}(H) \le C$ and $\operatorname{og}(H) > 2C$, then $\chi(H) \le r + 1 < r + 2$. $\square$

**Corollary 5.3 (Power-Budget Chromatic Survival Lower Bound for $b_G^{(r)}$).**
*For every integer $r \ge 2$ and real number $t > 1$:*
1. *There exists a countable locally finite graph $G$ with $b_G^{(r)}(n) = O_{r,t}(n^{1 - 1/t})$ and $\chi_e(G) \ge \lfloor (r - 1)t \rfloor + 3$.*
2. *For any fixed coefficient $c > 0$, there exists a countable locally finite graph $G$ with $b_G^{(r)}(n) \le c\, n^{1 - 1/t}$ for all $n \ge 1$ and $\chi_e(G) \ge \lceil (r - 1)t \rceil + 2$.*

*In particular, under a square-root budget ($t = 2$): $b_G^{(r)}(n) = O(\sqrt{n})$ permits $\chi_e(G) \ge 2r + 1$, and $b_G^{(r)}(n) \le \sqrt{n}$ with coefficient $1$ permits $\chi_e(G) \ge 2r$.*

*Proof.* For (1), set $a = \lfloor (r - 1)t \rfloor \ge r - 1$ (since $t > 1$). Then $1 - (r-1)/a \le 1 - 1/t$ (and for $a = r - 1$ the bound is $O_r(\log(2+n)) = o(n^{1-1/t})$), so Theorem 5.1 gives $\chi_e(G) \ge a + 3 = \lfloor (r-1)t \rfloor + 3$. For (2), set $a = \lceil (r - 1)t \rceil - 1$. If $(r - 1)t \le r$, then $a = r - 1$ and Theorem 5.1 gives $b_G^{(r)}(n) \le A_r \log_2(2 + n)$; if $(r - 1)t > r$, then $a \ge r$ and $a < (r-1)t$, so $1 - (r-1)/a < 1 - 1/t$ and $b_G^{(r)}(n) \le A_{a,r} n^{1 - (r-1)/a}$. In both cases the uniform bound is $o(n^{1-1/t})$ independently of $M_1$. Fix $n_0$ so that this bound is at most $c\, n^{1-1/t}$ for all $n > n_0$, and choose $M_1$ so large in Theorem 5.1 that $b_G^{(r)}(n) = 0 \le c\, n^{1-1/t}$ for all $1 \le n \le n_0$. Then $b_G^{(r)}(n) \le c\, n^{1-1/t}$ for all $n \ge 1$, and $\chi_e(G) \ge a + 3 = \lceil (r-1)t \rceil + 2$. $\square$

---

## 6. Limits and Open Questions

- **Upper bounds on $\chi_e(G)$ for $r \ge 3$:** Theorem 4.4 gives the exact odd-girth order $\Theta_{k,r}(g^{k-r-1})$ for $b^{(r)}(H)$, and Theorem 5.1 gives the upper bound $\alpha_k^{(r)} \le 1 - (r-1)/(k-3)$ on the hereditary subgraph exponent. For $r = 2$, the matching lower bound $\alpha_k^{(2)} \ge 1 - 1/(k-3)$ and the finiteness of $\chi_e(G)$ under $b_G^{(2)}(n) = O(n^{1-\varepsilon})$ rely on the fact that every small-radius ball without short odd cycles is $2$-colourable. For $r \ge 3$, a ball of radius $2$ can contain an arbitrarily high-girth non-$r$-colourable graph at distance $2$ from its centre, so whether $b_G^{(r)}(n) = O(n^{1-\varepsilon})$ forces finite chromatic number for $r \ge 3$—and whether $\alpha_k^{(r)} = 1 - (r-1)/(k-3)$ is exact for $r \ge 3$—remains open.
- **Computational scope:** The accompanying verification scripts (`verify_all.py` and `verify_independent.py`) check finite instances, exact monochromatic edge counts ($K_2=3, K_3=9, K_4=31$), sharpness of Lemma 2.1, exact chromatic numbers of small $B_{d,M}$, Fan's parity count on triangulated spheres $S^1, S^2$, the height-$0$ bipartization and odd-girth bounds of small expanding-layer blocks, Lemma 4.1, and Lemma 4.3 on finite graphs. Asymptotic and all-$n$ statements rest on the proofs above.

---

## Appendix A. Self-Contained Proof of Fan's Antipodal Parity Count

To make this note completely self-contained, we prove $\chi(B_{d,M}) \ge d + 2$ (and the analogous lower bound for $G(a, M, R)$) using Fan's (1952) combinatorial parity count on the Kuhn triangulation of the boundary of $[-M, M]^{d+1}$ (following the Kuhn-triangulation exposition in `doi:10.5281/zenodo.25091168`, Appendix A).

**Triangulation.** For any integer $M \ge 2$ and $d \ge 1$, the boundary $\Sigma_d = \partial([-M, M]^{d+1})$ is a union of unit $d$-cubes (each having one coordinate fixed at $\pm M$ and the remaining $d$ coordinates ranging over unit integer intervals $[c_j, c_j+1]$). Triangulate each unit $d$-cube into $d!$ Kuhn $d$-simplices by starting at its coordinatewise minimum corner and increasing its $d$ free coordinates by $1$ one at a time, in all $d!$ orders. These triangulations agree on all shared lower-dimensional faces, and the antipodal map $x \mapsto -x$ maps every simplex to a simplex (reversing the order of coordinate steps). For $0 \le j \le d$, intersecting $\Sigma_d$ with $\{x_{j+2} = \dots = x_{d+1} = 0\}$ gives a triangulated $j$-sphere $\Sigma_j$ (at $j = 0$, $\Sigma_0 = \{(\pm M, 0, \dots, 0)\}$ consists of two $0$-simplices). Cutting $\Sigma_j$ by the hyperplane $x_{j+1} = 0$ splits $\Sigma_j$ into the positive hemisphere $H_j^+ = \Sigma_j \cap \{x_{j+1} \ge 0\}$ and negative hemisphere $H_j^- = -H_j^+$, which meet in $\Sigma_{j-1}$.

*(Exact check for the box $[-1,1]^{a+1} \times [-R-1, R+1]$ in Theorem 5.1.)* Rescaling horizontal coordinates by $L_R$ turns $[-1,1]^{a+1} \times [-R-1, R+1]$ into the integer box $[-L_R, L_R]^{a+1} \times [-R-1, R+1]$, whose boundary has the exact same Kuhn triangulation into unit $(a+1)$-cubes and nested spheres $\Sigma_0 \subset \Sigma_1 \subset \dots \subset \Sigma_{a+1}$.

**Antipodal labelling from a colouring.** Suppose a proper $(d+1)$-colouring $\kappa : V(\Sigma_d) \to \{1, \dots, d+1\}$ satisfies $\kappa(x) \ne \kappa(-y)$ whenever $x, y$ belong to a common simplex of $\Sigma_d$. (For $B_{d,M}$, any $x, y$ in a common unit cube satisfy $\|x - y\|_\infty \le 1$, so $\|x + (-y)\|_\infty \le 1$; they cannot satisfy $x = -y$ since $M \ge 2$ forces $2M \ge 4 > 1$, so $x$ and $-y$ are adjacent in $B_{d,M}$, hence $\kappa(x) \ne \kappa(-y)$. For $G(a, M, R)$, the same holds for the pulled-back colouring $\kappa = \kappa_0 \circ \pi$ by property (1) of Section 5.)

Define $\ell : V(\Sigma_d) \to \{\pm 1, \dots, \pm d\}$ by
$$\ell(x) := \begin{cases} +\kappa(x) & \text{if } \kappa(x) < \kappa(-x), \\ -\kappa(-x) & \text{if } \kappa(x) > \kappa(-x). \end{cases}$$
Since $x$ lies in a common simplex with itself, $\kappa(x) \ne \kappa(-x)$, so $\ell$ is well-defined, satisfies $\ell(-x) = -\ell(x)$, and has $|\ell(x)| = \min(\kappa(x), \kappa(-x)) \le d$ (as two distinct elements of $\{1, \dots, d+1\}$ have minimum at most $d$). Moreover, no simplex contains two vertices $x, y$ with $\ell(x) = -\ell(y)$: if $\ell(x) = +c$ and $\ell(y) = -c$, then $\kappa(x) = c = \kappa(-y)$, contradicting $\kappa(x) \ne \kappa(-y)$.

**Parity count.** Call a $j$-simplex $\sigma$ *alternating* if the $j + 1$ labels on its vertices have pairwise distinct magnitudes $m_0 < m_1 < \dots < m_j$ and their signs alternate; call $\sigma$ *positive alternating* if the smallest magnitude $m_0$ has positive sign, and *negative alternating* otherwise. Note that $-\sigma$ swaps positive and negative alternating $j$-simplices.

For any $j$-simplex $\sigma$ ($j \ge 1$) with no opposite labels $\{+c, -c\}$, count its positive alternating $(j-1)$-facets:
- If two vertices of $\sigma$ share the same magnitude, they must have the same sign (since opposite labels are forbidden); deleting either copy leaves the same multiset of labels, so the number of positive alternating facets is $0$ or $2$ (even).
- If all $j+1$ labels have distinct magnitudes $m_0 < \dots < m_j$:
  - If $\sigma$ is alternating (positive or negative), deleting any interior $m_i$ ($0 < i < j$) creates an equal-sign adjacency, while deleting $m_0$ flips the sign of the smallest magnitude and deleting $m_j$ keeps it; hence exactly **one** of the two end deletions yields a positive alternating facet.
  - If $\sigma$ is not alternating, deleting one vertex can leave an alternating sequence only if $\sigma$ has exactly one equal-sign adjacent pair $(m_i, m_{i+1})$ and the remaining sign pattern makes the resulting facet positive alternating; in that case deleting either $m_i$ or $m_{i+1}$ produces a positive alternating facet, giving $0$ or $2$ (even).

Thus, modulo $2$, the number of positive alternating $(j-1)$-facets of $\sigma$ equals $1$ if and only if $\sigma$ is alternating (of either sign).

Now induct on $j = 0, 1, \dots, d$ to prove that the number of positive alternating $j$-simplices in $\Sigma_j$ is **odd**:
- For $j = 0$, $\Sigma_0 = \{v, -v\}$ has one positive label and one negative label, hence exactly $1$ positive alternating $0$-simplex.
- For $j \ge 1$, count incidences $(\sigma, \tau)$ where $\sigma$ is a $j$-simplex of $H_j^+$ and $\tau$ is a positive alternating $(j-1)$-facet of $\sigma$. Every interior $(j-1)$-simplex of $H_j^+$ lies in exactly two $j$-simplices of $H_j^+$, while every boundary $(j-1)$-simplex lies in $\Sigma_{j-1}$ and belongs to exactly one $j$-simplex of $H_j^+$. Hence, modulo $2$, the number of alternating $j$-simplices in $H_j^+$ equals the number of positive alternating $(j-1)$-simplices in $\Sigma_{j-1}$, which is odd by induction. Because negation bijects negative alternating $j$-simplices of $H_j^+$ with positive alternating $j$-simplices of $H_j^-$, the total number of positive alternating $j$-simplices in $\Sigma_j = H_j^+ \cup H_j^-$ equals the total number of alternating $j$-simplices in $H_j^+$, which is odd.

At $j = d$, $\Sigma_d$ must contain at least one alternating $d$-simplex, requiring $d + 1$ distinct magnitudes in $\{1, \dots, d\}$—a contradiction. Therefore $\chi(B_{d,M}) \ge d + 2$ (and likewise $\chi(G(a, M, R)) \ge a + 3$). $\square$
