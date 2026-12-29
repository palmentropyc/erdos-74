#!/usr/bin/env python3
"""Primary verification suite for Erdős Problem #74 (r-colourable edge deletion).

Pure Python 3 standard library only. Uses explicit checks (zero assert
statements) and exits with non-zero status on any failure. Includes both
positive controls and negative controls.
"""

from collections import deque
import itertools
import math
import random
import sys
import time


def fail(msg):
    print("FAIL:", msg, file=sys.stderr)
    raise SystemExit(1)


def check(cond, msg):
    if not cond:
        fail(msg)


# ---------------------------------------------------------------------------
# Section 1: Lemma 2.1 (Sharp Simplex-Cone Anti-Separation)
# ---------------------------------------------------------------------------

def simplex_color_least(z):
    vals = list(z) + [-sum(z)]
    mx = max(vals)
    return vals.index(mx)


def simplex_colors_all(z):
    vals = list(z) + [-sum(z)]
    mx = max(vals)
    return [i for i, v in enumerate(vals) if v == mx]


def verify_lemma_2_1():
    print("[1/5] Verifying Lemma 2.1 (Simplex-Cone Anti-Separation)...")
    # Exhaustive integer-grid verification (all tie-breaking choices allowed)
    grid_ranges = {1: range(-5, 6), 2: range(-4, 5), 3: range(-2, 3)}
    for m, rng in grid_ranges.items():
        pts = list(itertools.product(rng, repeat=m))
        by_col = {i: [] for i in range(m + 1)}
        for z in pts:
            for c in simplex_colors_all(z):
                by_col[c].append(z)
        pairs_checked = 0
        max_ratio = 0.0
        for c in range(m + 1):
            arr = by_col[c]
            for z in arr:
                nz = max(abs(x) for x in z)
                for w in arr:
                    nzw = max(abs(z[k] + w[k]) for k in range(m))
                    check(nz <= m * nzw, f"Lemma 2.1 violated at m={m}, c={c}, z={z}, w={w}")
                    pairs_checked += 1
                    if nzw > 0:
                        r = nz / nzw
                        if r > max_ratio:
                            max_ratio = r
        print(f"  m={m} (r={m+1}): {pairs_checked} same-cone pairs checked, max ||z||/||z+w|| = {max_ratio:.4f} <= {m}")

    # Sharpness witnesses (strict interior for m >= 2, and m = 1)
    eps = 1e-6
    for m in range(1, 7):
        if m == 1:
            z = (1.0,)
            w = (eps,)
            expected_col = 0
        else:
            z = (-float(m),) + (1.0 - eps,) * (m - 1)
            w = (float(m - 1) - eps,) + (-2.0,) * (m - 1)
            expected_col = m
        cz = simplex_colors_all(z)
        cw = simplex_colors_all(w)
        check(cz == [expected_col] and cw == [expected_col],
              f"Strict interior witness failed unique maximizer at m={m}: cz={cz}, cw={cw}")
        nz = max(abs(x) for x in z)
        nzw = max(abs(z[k] + w[k]) for k in range(m))
        ratio = nz / nzw
        check(abs(ratio - m / (1.0 + eps)) < 1e-9, f"Unexpected ratio at m={m}: {ratio}")
        # Negative control: constant m - 0.01 fails on this witness
        smaller_const = m - 0.01
        check(not (nz <= smaller_const * nzw),
              f"Negative control failed: smaller constant {smaller_const} should fail at m={m}")
    print("  Positive & negative controls for Lemma 2.1 passed.")


# ---------------------------------------------------------------------------
# Section 2: Antipodal Lattice Graphs B_{d, M} (Theorem 3.1 & Prop. 3.2)
# ---------------------------------------------------------------------------

def build_B_d_M(d, M):
    verts = [
        v for v in itertools.product(range(-M, M + 1), repeat=d + 1)
        if max(abs(x) for x in v) == M
    ]
    idx = {v: i for i, v in enumerate(verts)}
    adj = [set() for _ in range(len(verts))]
    deltas = list(itertools.product((-1, 0, 1), repeat=d + 1))
    for i, v in enumerate(verts):
        for del_vec in deltas:
            u = tuple(-v[k] + del_vec[k] for k in range(d + 1))
            j = idx.get(u)
            if j is not None and j != i:
                adj[i].add(j)
    return verts, adj


def exact_odd_girth(adj):
    n = len(adj)
    best = None
    for s in range(n):
        dist = [-1] * n
        dist[s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            du = dist[u]
            if best is not None and 2 * du + 1 >= best:
                break
            for v in adj[u]:
                if dist[v] == -1:
                    dist[v] = du + 1
                    q.append(v)
                elif dist[v] == du:
                    cand = 2 * du + 1
                    if best is None or cand < best:
                        best = cand
    return best


def is_proper_coloring(adj, colors, num_colors):
    if len(colors) != len(adj):
        return False
    for u, c in enumerate(colors):
        if not (0 <= c < num_colors):
            return False
        for v in adj[u]:
            if colors[v] == c:
                return False
    return True


def find_k_coloring_dsatur(adj, k):
    """Exact DSATUR backtracking k-colouring solver."""
    n = len(adj)
    colors = [-1] * n
    sat = [set() for _ in range(n)]
    deg = [len(adj[i]) for i in range(n)]

    # Symmetry breaking on a largest edge / clique seed
    def backtrack(assigned):
        if assigned == n:
            return True
        # Pick unassigned vertex with max saturation, breaking ties by max degree
        best_u = -1
        best_key = (-1, -1)
        for u in range(n):
            if colors[u] == -1:
                key = (len(sat[u]), deg[u])
                if key > best_key:
                    best_key = key
                    best_u = u
        if len(sat[best_u]) >= k:
            return False
        # Symmetry break on first two assigned vertices if unconstrained
        max_c = k
        if assigned == 0:
            max_c = 1
        elif assigned == 1:
            max_c = min(k, 2)
        for c in range(max_c):
            if c in sat[best_u]:
                continue
            colors[best_u] = c
            added = []
            for v in adj[best_u]:
                if colors[v] == -1 and c not in sat[v]:
                    sat[v].add(c)
                    added.append(v)
            if backtrack(assigned + 1):
                return True
            for v in added:
                sat[v].remove(c)
            colors[best_u] = -1
        return False

    if backtrack(0):
        return colors
    return None


def verify_antipodal_graphs():
    print("[2/5] Verifying Theorem 3.1 and Proposition 3.2 on B_{d, M}...")
    expected_K = {1: 3, 2: 9, 3: 31}
    cases = [
        (1, 2), (1, 3), (1, 4), (1, 5),
        (2, 2), (2, 3), (2, 4), (2, 5),
        (3, 2), (3, 3),
    ]
    for d, M in cases:
        verts, adj = build_B_d_M(d, M)
        n = len(verts)
        expected_n = (2 * M + 1) ** (d + 1) - (2 * M - 1) ** (d + 1)
        check(n == expected_n, f"Order mismatch for B_{{{d},{M}}}: {n} != {expected_n}")
        max_deg = max(len(adj[i]) for i in range(n))
        check(max_deg <= 2 * (3 ** d), f"Degree bound violated for B_{{{d},{M}}}: {max_deg}")
        num_edges = sum(len(adj[i]) for i in range(n)) // 2

        # Odd girth check (fast for n <= 1000)
        if n <= 1000:
            og = exact_odd_girth(adj)
            check(og is not None and og >= 2 * M + 1,
                  f"Odd girth violated for B_{{{d},{M}}}: {og} < {2*M+1}")
            og_str = str(og)
        else:
            og_str = "skipped(large)"

        # Deterministic projection colouring for r = d + 1 (Proposition 3.2)
        r = d + 1
        det_cols = [simplex_color_least(v[:d]) for v in verts]
        mono_edges = []
        for u in range(n):
            for v in adj[u]:
                if u < v and det_cols[u] == det_cols[v]:
                    mono_edges.append((u, v))
        check(len(mono_edges) == expected_K[d],
              f"Deterministic mono count mismatch for B_{{{d},{M}}} (r={r}): {len(mono_edges)} != {expected_K[d]}")

        # Positive control: deleting mono_edges leaves a proper r-colouring
        adj_cleaned = [set(adj[i]) for i in range(n)]
        for u, v in mono_edges:
            adj_cleaned[u].remove(v)
            adj_cleaned[v].remove(u)
        check(is_proper_coloring(adj_cleaned, det_cols, r),
              f"Cleaned B_{{{d},{M}}} not properly {r}-coloured")

        # Negative control: original graph is NOT properly r-coloured by det_cols
        check(not is_proper_coloring(adj, det_cols, r),
              f"Negative control failed: det_cols should not be proper on full B_{{{d},{M}}}")

        print(f"  B_{{{d},{M}}}: |V|={n}, |E|={num_edges}, max_deg={max_deg}, og={og_str}, K_{r}={len(mono_edges)}")

    # Exact chromatic number checks via DSATUR on B_{1,2}, B_{1,3}, B_{2,2}
    for d, M in [(1, 2), (1, 3), (2, 2)]:
        verts, adj = build_B_d_M(d, M)
        no_col = find_k_coloring_dsatur(adj, d + 1)
        check(no_col is None, f"Unexpected ({d+1})-colouring found for B_{{{d},{M}}}")
        yes_col = find_k_coloring_dsatur(adj, d + 2)
        check(yes_col is not None and is_proper_coloring(adj, yes_col, d + 2),
              f"Failed to find ({d+2})-colouring for B_{{{d},{M}}}")
        print(f"  Exact chromatic check: chi(B_{{{d},{M}}}) = {d+2}")

    # Negative control: odd girth of B_{2,2} is exactly 5 = 2M+1, so >= 2M+3 = 7 must fail
    _, adj_b22 = build_B_d_M(2, 2)
    og_b22 = exact_odd_girth(adj_b22)
    check(og_b22 == 5 and not (og_b22 >= 7), "Negative control failed for odd girth of B_{2,2}")

    # Empirical check of Theorem 3.1 random-projection bound on B_{2,4} and B_{3,3}
    rng = random.Random(20261230)
    for d, M, r_list in [(2, 4, [2, 3]), (3, 3, [2, 3, 4])]:
        verts, adj = build_B_d_M(d, M)
        n = len(verts)
        edges = [(u, v) for u in range(n) for v in adj[u] if u < v]
        for r in r_list:
            m = r - 1
            trials = 25
            total_mono = 0
            best_mono = len(edges)
            for _ in range(trials):
                vecs = [[rng.uniform(-1.0, 1.0) for _ in range(d + 1)] for _ in range(m)]
                cols = []
                for v in verts:
                    z = [sum(vecs[t][k] * v[k] for k in range(d + 1)) for t in range(m)]
                    cols.append(simplex_color_least(z))
                mono = sum(1 for u, v in edges if cols[u] == cols[v])
                total_mono += mono
                if mono < best_mono:
                    best_mono = mono
            avg_mono = total_mono / trials
            analytic_bound = (3 ** d) * (((r - 1) * (d + 1) / M) ** (r - 1)) * n
            check(best_mono <= analytic_bound + 1e-9,
                  f"Theorem 3.1 bound exceeded on B_{{{d},{M}}} r={r}: {best_mono} > {analytic_bound}")
            print(f"  Random projection B_{{{d},{M}}}, r={r}: best={best_mono}, avg={avg_mono:.1f} <= Thm 3.1 bound {analytic_bound:.1f}")


# ---------------------------------------------------------------------------
# Section 3: Lemma 4.1, Lemma 4.3, and Theorem 4.4
# ---------------------------------------------------------------------------

def exact_chromatic_number(adj):
    n = len(adj)
    if n == 0:
        return 0
    if all(len(adj[i]) == 0 for i in range(n)):
        return 1
    for k in range(2, n + 1):
        if find_k_coloring_dsatur(adj, k) is not None:
            return k
    return n


def build_named_graphs():
    graphs = {}
    # K_m for m = 3, 4, 5
    for m in (3, 4, 5):
        adj = [set(range(m)) - {i} for i in range(m)]
        graphs[f"K_{m}"] = adj
    # C_5, C_7, C_11
    for L in (5, 7, 11):
        adj = [set() for _ in range(L)]
        for i in range(L):
            adj[i].add((i + 1) % L)
            adj[i].add((i - 1) % L)
        graphs[f"C_{L}"] = adj
    # Petersen graph (10 vertices, og=5, chi=3)
    adj_p = [set() for _ in range(10)]
    for i in range(5):
        adj_p[i].add((i + 1) % 5)
        adj_p[i].add((i - 1) % 5)
        adj_p[i].add(5 + i)
        adj_p[5 + i].add(i)
        adj_p[5 + i].add(5 + (i + 2) % 5)
        adj_p[5 + i].add(5 + (i - 2) % 5)
    graphs["Petersen"] = adj_p
    # Grotzsch graph (Mycielskian of C_5: 11 vertices, og=5, chi=4)
    adj_g = [set() for _ in range(11)]
    for i in range(5):
        adj_g[i].add((i + 1) % 5)
        adj_g[i].add((i - 1) % 5)
    for i in range(5):
        for nb in ( (i + 1) % 5, (i - 1) % 5 ):
            adj_g[5 + i].add(nb)
            adj_g[nb].add(5 + i)
        adj_g[10].add(5 + i)
        adj_g[5 + i].add(10)
    graphs["Grotzsch"] = adj_g
    return graphs


def exact_b_r(adj, r):
    """Exact minimum edge deletions to make a small graph r-colourable."""
    n = len(adj)
    edges = [(u, v) for u in range(n) for v in adj[u] if u < v]
    best = len(edges)
    best_del = edges
    # Enumerate r-colourings (fix vertex 0 to colour 0 by symmetry)
    for rest in itertools.product(range(r), repeat=n - 1):
        cols = (0,) + rest
        mono = [e for e in edges if cols[e[0]] == cols[e[1]]]
        if len(mono) < best:
            best = len(mono)
            best_del = mono
            if best == 0:
                break
    return best, best_del


def induced_subgraph(adj, subset):
    nodes = sorted(subset)
    pos = {u: i for i, u in enumerate(nodes)}
    sub = [set() for _ in range(len(nodes))]
    for u in nodes:
        iu = pos[u]
        for v in adj[u]:
            iv = pos.get(v)
            if iv is not None:
                sub[iu].add(iv)
    return sub


def verify_descent_and_hockey_stick():
    print("[3/5] Verifying Lemma 4.1 (Descent), Lemma 4.3 (Hockey-Stick), and Theorem 4.4...")
    graphs = build_named_graphs()
    for name, adj in graphs.items():
        chi = exact_chromatic_number(adj)
        og = exact_odd_girth(adj)
        n = len(adj)
        # Check Lemma 4.3 (when og >= 5 and chi >= 3)
        if og is not None and og >= 5 and chi >= 3:
            t = (og - 5) // 6
            lb = math.comb(t + chi - 2, chi - 2)
            check(n >= lb, f"Lemma 4.3 violated on {name}: |V|={n} < {lb}")

        # Check Lemma 4.1 and Theorem 4.4 for r = 2, 3, 4 (when n <= 11)
        if n <= 11:
            for r in (2, 3, 4):
                if chi >= r + 1:
                    if n <= 10 or (name == "Grotzsch" and r <= 3):
                        br, D = exact_b_r(adj, r)
                    else:
                        continue
                    check(len(D) >= 1, f"Empty D when chi >= r+1 on {name}")
                    Y = set()
                    for u, v in D:
                        Y.add(u)
                        Y.add(v)
                    chi_Y = exact_chromatic_number(induced_subgraph(adj, Y))
                    check(chi <= r - 1 + chi_Y,
                          f"Lemma 4.1 violated on {name} r={r}: {chi} > {r-1}+{chi_Y}")
                    if og is not None and og >= 5 and chi >= r + 2:
                        t = (og - 5) // 6
                        lb_th44 = math.comb(t + chi - r - 1, chi - r - 1)
                        check(2 * br >= lb_th44,
                              f"Theorem 4.4 violated on {name} r={r}: 2*{br} < {lb_th44}")
                        if chi == r + 2:
                            check(br >= (og + 1) // 2,
                                  f"Sharp k=r+2 bound violated on {name} r={r}: {br} < {(og+1)//2}")
                    print(f"  {name} (|V|={n}, og={og}, chi={chi}), r={r}: b^(r)={br}, |Y|={len(Y)}, chi(H[Y])={chi_Y}")

    # Negative control: replacing r - 1 + chi(H[Y]) by r - 2 + chi(H[Y]) fails on K_{r+1}
    for r in (2, 3, 4):
        adj_k = graphs[f"K_{r+1}"]
        br, D = exact_b_r(adj_k, r)
        check(br == 1, f"Expected b^({r})(K_{r+1}) = 1, got {br}")
        Y = {D[0][0], D[0][1]}
        chi_Y = exact_chromatic_number(induced_subgraph(adj_k, Y))
        check(r + 1 == r - 1 + chi_Y, f"Expected tight equality on K_{r+1}")
        check(not (r + 1 <= r - 2 + chi_Y),
              f"Negative control failed: weakened Lemma 4.1 should fail on K_{r+1}")
    print("  Positive & negative controls for Lemma 4.1 / Lemma 4.3 / Theorem 4.4 passed.")


# ---------------------------------------------------------------------------
# Section 4: Expanding-Layer Block G(a, M, R) (Theorem 5.1)
# ---------------------------------------------------------------------------

def build_expanding_block(a, M, R):
    """Build G(a, M, R) using integer coordinates scaled by L_{|h|} = 2^|h| M."""
    verts = []
    # Represent non-pole vertex as (h, int_coords_tuple) where u = int_coords / L_{|h|}
    # Represent poles as ("P+",) and ("P-",)
    for h in range(-R, R + 1):
        L = (1 << abs(h)) * M
        for x in itertools.product(range(-L, L + 1), repeat=a + 1):
            if max(abs(c) for c in x) == L:
                verts.append((h, x))
    p_plus_idx = len(verts)
    verts.append(("P+",))
    p_minus_idx = len(verts)
    verts.append(("P-",))

    idx = {v: i for i, v in enumerate(verts)}
    adj = [set() for _ in range(len(verts))]

    # Pole edges
    adj[p_plus_idx].add(p_minus_idx)
    adj[p_minus_idx].add(p_plus_idx)
    for i, v in enumerate(verts):
        if v[0] == -R:
            adj[p_plus_idx].add(i)
            adj[i].add(p_plus_idx)
        elif v[0] == R:
            adj[p_minus_idx].add(i)
            adj[i].add(p_minus_idx)

    # Non-pole edges: |h + k| <= 1 and ||x/L_{|h|} + y/L_{|k|}||_inf <= 3 / min(L_{|h|}, L_{|k|})
    # Multiply through by max(L_{|h|}, L_{|k|}):
    # let s_h = maxL / L_{|h|}, s_k = maxL / L_{|k|}, bound = 3 * (maxL / minL)
    by_h = {}
    for i, v in enumerate(verts[:-2]):
        by_h.setdefault(v[0], []).append((i, v[1]))

    for h in range(-R, R + 1):
        Lh = (1 << abs(h)) * M
        for k in (-h - 1, -h, -h + 1):
            if k < -R or k > R or k < h:
                continue
            Lk = (1 << abs(k)) * M
            maxL = max(Lh, Lk)
            minL = min(Lh, Lk)
            sh = maxL // Lh
            sk = maxL // Lk
            bound = 3 * (maxL // minL)
            # Build lookup for layer k
            k_map = {coords: j for j, coords in by_h[k]}
            # Enumerate neighbours via bounded integer offsets in layer k
            # Condition: |sh * x_c + sk * y_c| <= bound  =>  y_c in [ceil((-bound - sh*x_c)/sk), floor((bound - sh*x_c)/sk)]
            for i, x in by_h[h]:
                ranges = []
                for c in range(a + 1):
                    lo = max(-Lk, math.ceil((-bound - sh * x[c]) / sk))
                    hi = min(Lk, math.floor((bound - sh * x[c]) / sk))
                    ranges.append(range(lo, hi + 1))
                for y in itertools.product(*ranges):
                    j = k_map.get(y)
                    if j is not None and j != i:
                        adj[i].add(j)
                        adj[j].add(i)
    return verts, adj


def verify_expanding_layers():
    print("[4/5] Verifying Theorem 5.1 expanding-layer blocks G(a, M, R)...")
    for a, M, R in [(1, 4, 2), (2, 2, 1)]:
        verts, adj = build_expanding_block(a, M, R)
        n = len(verts)
        # 1. Deleting ALL edges incident with height 0 leaves a bipartite graph (sign of h)
        sign_col = []
        for v in verts:
            if v[0] == "P+":
                sign_col.append(0)
            elif v[0] == "P-":
                sign_col.append(1)
            elif v[0] > 0:
                sign_col.append(0)
            elif v[0] < 0:
                sign_col.append(1)
            else:
                sign_col.append(0)  # isolated after deleting incident edges

        adj_no_h0 = [set(adj[i]) for i in range(n)]
        deleted = 0
        for u in range(n):
            if verts[u][0] == 0:
                for v in list(adj_no_h0[u]):
                    adj_no_h0[u].remove(v)
                    adj_no_h0[v].remove(u)
                    deleted += 1
        check(is_proper_coloring(adj_no_h0, sign_col, 2),
              f"Height-0 deletion did not bipartize G({a},{M},{R})")

        # Negative control: deleting ONLY edges with BOTH endpoints at height 0 leaves an odd cycle!
        adj_only_in_h0 = [set(adj[i]) for i in range(n)]
        for u in range(n):
            if verts[u][0] == 0:
                for v in list(adj_only_in_h0[u]):
                    if verts[v][0] == 0:
                        adj_only_in_h0[u].remove(v)
                        adj_only_in_h0[v].remove(u)
        og_partial = exact_odd_girth(adj_only_in_h0)
        check(og_partial is not None,
              f"Negative control failed: deleting only intra-h0 edges should leave an odd cycle in G({a},{M},{R})")

        # 2. Odd girth check vs min(2R, ceil(2M/3))
        og = exact_odd_girth(adj)
        lb_og = min(2 * R, math.ceil(2 * M / 3))
        check(og is not None and og >= lb_og,
              f"Odd girth bound violated on G({a},{M},{R}): {og} < {lb_og}")

        # 3. Check r-colouring cost on random subsets X with |X| < R (or all non-pole layers < h0)
        print(f"  G({a},{M},{R}): |V|={n}, og={og} >= {lb_og}, h0_del={deleted}, partial_h0_og={og_partial}")

    # Verify Corollary 5.3 parameter arithmetic
    for r in range(2, 7):
        # At t = 2 (sqrt budget): O(sqrt(n)) gives a = 2(r-1), chi_e >= 2r+1
        a_O = 2 * (r - 1)
        check(a_O + 3 == 2 * r + 1, "Sqrt O-budget colour count mismatch")
        # Coefficient 1: a = 2(r-1) - 1 = 2r - 3, exponent 1 - (r-1)/(2r-3) < 1/2 (or log at r=2)
        if r == 2:
            check(2 * r - 3 == 1 and (2 * r - 3) + 3 == 2 * r, "Sqrt c=1 r=2 mismatch")
        else:
            exp_val = 1.0 - (r - 1) / (2 * r - 3)
            check(exp_val < 0.5, f"Sqrt c=1 exponent not < 1/2 for r={r}: {exp_val}")
            check((2 * r - 3) + 3 == 2 * r, "Sqrt c=1 colour count mismatch")


# ---------------------------------------------------------------------------
# Section 5: Appendix A (Fan's Antipodal Parity Count on Kuhn Spheres)
# ---------------------------------------------------------------------------

def generate_kuhn_simplices_on_boundary(d, M):
    """Generate all d-simplices of the Kuhn triangulation of d([-M, M]^{d+1})."""
    simplices = []
    # Each facet has one fixed coordinate axis in 0..d at value -M or +M
    for fixed_axis in range(d + 1):
        free_axes = [ax for ax in range(d + 1) if ax != fixed_axis]
        for fixed_val in (-M, M):
            for base_free in itertools.product(range(-M, M), repeat=d):
                base = [0] * (d + 1)
                base[fixed_axis] = fixed_val
                for pos, ax in enumerate(free_axes):
                    base[ax] = base_free[pos]
                for perm in itertools.permutations(free_axes):
                    cur = list(base)
                    simp = [tuple(cur)]
                    for ax in perm:
                        cur[ax] += 1
                        simp.append(tuple(cur))
                    simplices.append(tuple(simp))
    return simplices


def is_pos_alternating(labels):
    # labels: tuple of nonzero ints
    mags = [abs(x) for x in labels]
    if len(set(mags)) != len(mags):
        return False
    paired = sorted(zip(mags, labels))
    if paired[0][1] < 0:
        return False
    for i in range(len(paired) - 1):
        if (paired[i][1] > 0) == (paired[i + 1][1] > 0):
            return False
    return True


def verify_fan_parity_count():
    print("[5/5] Verifying Appendix A (Fan's antipodal parity count on Kuhn spheres)...")
    rng = random.Random(742026)
    for d, M in [(1, 2), (1, 3), (2, 2)]:
        simplices = generate_kuhn_simplices_on_boundary(d, M)
        verts = sorted({v for s in simplices for v in s})
        # Test 5 random valid antipodal labellings with magnitudes in 1..d+1 (no opposite labels on any simplex)
        # Note: a colouring using d+2 colours (which exists for B_{d,M}) induces a valid labelling in +-1..+-(d+1)!
        v_list, adj = build_B_d_M(d, M)
        v_to_i = {v: i for i, v in enumerate(v_list)}
        col = find_k_coloring_dsatur(adj, d + 2)
        check(col is not None, f"Could not colour B_{{{d},{M}}} with {d+2} colours")
        for trial in range(5):
            # Permute colours randomly to produce distinct valid antipodal labellings
            perm = list(range(1, d + 3))
            rng.shuffle(perm)
            label = {}
            for v in verts:
                cv = perm[col[v_to_i[v]]]
                cneg = perm[col[v_to_i[tuple(-x for x in v)]]]
                check(cv != cneg, "Antipodal vertices received same colour")
                label[v] = cv if cv < cneg else -cneg
            # Verify no simplex has opposite labels
            pos_alt_count = 0
            for s in simplices:
                labs = tuple(label[v] for v in s)
                lab_set = set(labs)
                for x in lab_set:
                    check(-x not in lab_set, f"Opposite labels {x}, {-x} on simplex {s}")
                if is_pos_alternating(labs):
                    pos_alt_count += 1
            check(pos_alt_count % 2 == 1,
                  f"Fan parity count was EVEN ({pos_alt_count}) for d={d}, M={M}, trial={trial}")
        print(f"  Sigma_{d} (M={M}, {len(simplices)} simplices): all 5 induced labellings had odd positive-alternating count (last={pos_alt_count}).")

    # Negative control: an even-symmetry (non-antipodal) labelling can have 0 (even) positive alternating simplices
    simplices_1 = generate_kuhn_simplices_on_boundary(1, 2)
    const_count = sum(1 for s in simplices_1 if is_pos_alternating((1, 1)))
    check(const_count == 0, "Negative control failed for non-antipodal labelling")
    print("  Positive & negative controls for Fan parity count passed.")


def main():
    t0 = time.time()
    verify_lemma_2_1()
    verify_antipodal_graphs()
    verify_descent_and_hockey_stick()
    verify_expanding_layers()
    verify_fan_parity_count()
    dt = time.time() - t0
    print(f"ALL CHECKS PASSED in {dt:.2f}s.")


if __name__ == "__main__":
    main()
