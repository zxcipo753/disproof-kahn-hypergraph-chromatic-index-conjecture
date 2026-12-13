"""Exact, finite checks for the replacement, replication, product addresses and lists."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, factorial


def require(ok, name):
    if not ok:
        raise ValueError(name)


def array(D, u, m):
    r = (D + u - 1) // u
    groups = [min(u, max(0, m - i * u)) for i in range(r)]
    shift = [u] * (r - 1) + [D - (r - 1) * u]
    a = [[shift[(j - i) % r] for j in range(r)] for i in range(r)]
    for i, size in enumerate(groups):
        a[i][i] -= size
    a.append(groups[:])
    require(sum(groups) == m and all(0 <= v <= u for row in a for v in row), "cap")
    require([sum(row) for row in a] == [D - v for v in groups] + [m], "rows")
    require(all(sum(col) == D for col in zip(*a)), "columns")
    return groups, a


def factor(D, g, a):
    """Edge objects are triples (row, column, label within the entry)."""
    r = len(g)
    w = [row + [d] for row, d in zip(a, g + [D - sum(g)])]
    out = []
    for _ in range(D):
        owner = {}

        def augment(i, seen):
            for j, x in enumerate(w[i]):
                if not x or j in seen:
                    continue
                seen.add(j)
                if j not in owner or augment(owner[j], seen):
                    owner[j] = i
                    return True
            return False

        for i in range(r + 1):
            require(augment(i, set()), "augmenting path")
        step = []
        for j, i in sorted(owner.items()):
            w[i][j] -= 1
            step.append((i, j, w[i][j]))
        require(len({i for i, _, _ in step}) == r + 1, "factor")
        out.append(step)
    require(all(v == 0 for row in w for v in row), "factorization")
    return out


def lift(D, u, m):
    g, a = array(D, u, m)
    r = len(g)
    # Model one old triple with any three old part assignments.
    f = factor(D, g, a)
    seen = Counter()
    for round_edges in f + f[::-1]:
        active, dummy, label = round_edges[-1]
        require(dummy == r, "last column")
        used = set()
        if active < r:
            seen["central", active, label] += 1
            used.update(("row", j, active) for j in range(3))
        for j in range(3):
            for i, c, k in round_edges[:-1]:
                seen["entry", j, i, c, k] += 1
                for v in (("row", j, i), ("column", j, c), ("private", j, i, c)):
                    require(v not in used, "lift collision")
                    used.add(v)
            require((("row", j, r) in used) == (active < r), "old use")
            require(all(("row", j, i) in used and ("column", j, i) in used
                        for i in range(r)), "tight rows and columns")
    require(all(v == 2 for v in seen.values()) and len(seen) == m + 3 * D * r,
            "double cover")
    if m == D:
        require(g[0] == u, "attained cap")
    for p in product(range(3), repeat=3):
        for j, old_part in enumerate(p):
            require(set(range(3)) - {j, old_part}, "column part")


def palette_sets(g, a, blocks, k):
    """Enumerate proper entry colorings, modulo permuting labels within each entry."""
    r = len(g)
    rows = list(blocks) + [0]
    cols = [0] * r
    cells = sorted(((i, j, d) for i, row in enumerate(a)
                    for j, d in enumerate(row) if d), key=lambda t: -t[2])

    def search(z):
        if z == len(cells):
            for c in range(k):
                central = sum(bool(x & (1 << c)) for x in blocks)
                unused = sum(not (x & (1 << c)) for x in cols)
                require(unused >= central - bool(rows[-1] & (1 << c)), "local projection")
            yield rows[-1]
            return
        i, j, d = cells[z]
        free = [1 << c for c in range(k) if not ((rows[i] | cols[j]) >> c) & 1]
        for choice in combinations(free, d):
            mask = sum(choice)
            rows[i] |= mask
            cols[j] |= mask
            yield from search(z + 1)
            rows[i] ^= mask
            cols[j] ^= mask

    return set(search(0))


def projection():
    tested = repeated = zero_slack = 0
    for D in range(1, 4):
        for u, m, t in product(range(1, D + 1), range(1, D + 1), range(2)):
            g, a = array(D, u, m)
            k = D + t
            choices = [[sum(1 << c for c in s) for s in combinations(range(k), size)]
                       for size in g]
            for blocks in product(*choices):
                feasible = palette_sets(g, a, blocks, k)
                for p, q, w in product(feasible, repeat=3):
                    tested += 1
                    repeated += int(any(x & y for x, y in combinations(blocks, 2)))
                    if not t:
                        zero_slack += 1
                        require(p == q == w == sum(blocks), "exact transmission")
                    require(m - bin(p & q & w).count("1") <= 3 * len(g) * t, "lost labels")
    require(repeated and zero_slack, "test coverage")
    return tested, repeated, zero_slack


def transversals():
    n = 0
    for N in range(5, 20, 2):
        used = set()
        for h in range(N - 1):
            edges = [[(j, (y + j * h) % N) for j in range(3)] for y in range(N)]
            require(len({v for e in edges for v in e}) == 3 * N, "parallel class")
            for e in edges:
                for pair in combinations(e, 2):
                    require(pair not in used, "duplicate pair")
                    used.add(pair)
                n += 1
    return n


def sampling():
    checked = 0
    for b in range(1, 81):
        for m in range((b + 1) // 2, (3 * b) // 2 + 1):
            wt = [comb(m, x) * comb(2 * b - m, b - x) for x in range(b + 1)]
            N = comb(2 * b, b)
            require(sum(wt) == N, "sample mass")
            first = sum(v * abs(2 * x - m) for x, v in enumerate(wt))
            second = sum(v * (2 * x - m) ** 2 for x, v in enumerate(wt))
            require(25 * first ** 2 > b * N ** 2 and second <= b * N, "normalized moments")
            checked += 1
    require(Q(1, 50) - Q(1, 200) == Q(3, 200), "Laplace bound")
    require(300 * (Q(3, 200) - Q(1, 100)) == Q(3, 2), "union exponent")
    require(sum(Q(3, 2) ** k / factorial(k) for k in range(4)) > 4, "exponential margin")
    return checked



def parity():
    """Use the disjoint-pair model of P. Count exact covers by perfect matchings."""
    vs = list(combinations(range(5), 2))
    es = [(x, y) for x, y in combinations(vs, 2) if not (set(x) & set(y))]
    matchings = [p for p in combinations(es, 5) if len({v for e in p for v in e}) == 10]
    require(len(matchings) == 6 and len(es) == 15, "Petersen graph")
    # Each edge belongs to one distinct pair of the six perfect matchings.
    memberships = [tuple(i for i, p in enumerate(matchings) if e in p) for e in es]
    require(sorted(memberships) == list(combinations(range(6), 2)), "incidence pairs")
    checked = 0
    for b in range(1, 8):
        exact = 0
        for z in product(range(b + 1), repeat=6):
            if sum(z) != 3 * b:
                continue
            checked += 1
            exact += int(all(z[i] + z[j] == b for i, j in memberships))
        require(exact == int(b % 2 == 0), "parity")
    return checked


def addresses():
    """Read copies backwards from each active endpoint, including incomplete grids."""
    edges = [(j, j + 5) for j in range(5)]
    for j in range(5):
        edges.extend(((j, (j + 1) % 5), (5 + j, 5 + (j + 2) % 5)))
    rot = [0, 1, 0, 1, 2, 1, 0, 2, 2, 1]
    checks = unused = 0
    for D, d in ((3, 2), (4, 2), (5, 2), (8, 2), (11, 3), (14, 3)):
        p, z = divmod(D, 3)
        m = 1 if p + z == 1 else 2
        keys = list(product(range(m), repeat=d))
        used = keys[:p + z]
        weights = [3] * p + [1] * z
        require(len(used) == len(weights), "mode count")
        L = 4 ** (m * d)
        before = checks
        hits = Counter()
        free = {}
        # A free address is tested against all keys, not only the used ones.
        for w in product(range(4), repeat=d * m):
            free[w] = {a for a in keys if all(w[i * m + a[i]] == 0 for i in range(d))}
            unused += len(free[w] - set(used))
        for w, active in free.items():
            for mode, a in enumerate(used):
                if a not in active:
                    continue
                fixed = {i * m + a[i] for i in range(d)}
                # Vertex u_0 has shift zero, hence its word specifies the whole copy.
                ws = [tuple(0 if i in fixed else (v + j) % 4 for i, v in enumerate(w))
                      for j in rot]
                for x, y in edges[:5 * weights[mode]]:
                    require(free[ws[x]] & free[ws[y]] == {a}, "unique full address")
                    hits[x, ws[x]] += 1
                    hits[y, ws[y]] += 1
                checks += 1
        for w, active in free.items():
            blocked = sum(t for a, t in zip(used, weights) if a not in active)
            require(all(hits[x, w] + blocked == D for x in range(10)), "endpoint degree")
        require(L * (p + z) == (checks-before) * 4**d and len(free) == L, "grid")
        require(50 * (15*d + 10*(d-1) + 10) + 5*d + 3*(d-1) + 10 <= 1265*d, "sites")
        require(1 + 205 * 1265 * d * 4**d <= 1037301 * d * 4**(d-1), "size bound")
    require(unused > 0, "unused address")
    return checks, unused


def representatives():
    """Sorted eligible lengths. Nested eligible sets give the worst possible unions."""
    from itertools import combinations_with_replacement
    tested = 0
    for b in range(1, 11):
        for k in range(2 * b, 3 * b + 1):
            for sizes in combinations_with_replacement(range((k+2)//3, 2*k//3+1), b):
                if sum(sizes) < b * b:
                    continue
                tested += 1
                require(all(v >= i for i, v in enumerate(sizes, 1)), "Hall")
    return tested


if __name__ == "__main__":
    count = 0
    for D in range(1, 13):
        for u, m in product(range(1, D + 1), repeat=2):
            lift(D, u, m)
            count += 1
    print("Three-array double covers:", count)
    print("Palette triples (all, repeated central color, zero slack):", projection())
    print("Transversals:", transversals())
    print("Half-subset moment cases:", sampling())
    print("Perfect matching multiplicity vectors:", parity())
    print("Product copies and unused address incidences:", addresses())
    print("Eligible length profiles:", representatives())
    print("PASS")
