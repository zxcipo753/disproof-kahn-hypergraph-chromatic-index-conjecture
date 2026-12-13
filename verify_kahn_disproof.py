"""Finite certificates for the manuscript. No file, network or process access."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb


class Rejected(RuntimeError):
    pass


def need(ok, reason):
    if not ok:
        raise Rejected(reason)


rejected = []


def negative(name, reason, test, *args, **kwargs):
    need(name not in rejected, "duplicate control")
    try:
        test(*args, **kwargs)
    except Rejected as exc:
        need(exc.args == (reason,), "wrong rejection for " + name)
        rejected.append(name)
        return
    raise RuntimeError("control accepted: " + name)


def pc(x):
    return bin(x).count("1")


def parts(q, a, b):
    full = (1 << q) - 1
    return (a & b, full ^ (a | b), b & (full ^ a), a & (full ^ b))


def word(q, masks):
    return tuple(next(j for j in range(4) if masks[j] & (1 << i))
                 for i in range(q))


def zero_mask(w):
    return sum(1 << i for i, c in enumerate(w) if c == 0)


def partition(cells, full):
    seen = 0
    for cell in cells:
        need((cell & seen) == 0, "overlapping truth sets")
        seen |= cell
    need(seen == full, "truth set gap")


def triples(edges):
    for e in edges:
        need(len(e) == 3 and len(set(e)) == 3, "triple rank")
    need(len(set(frozenset(e) for e in edges)) == len(edges), "duplicate support")


def check_partition(edges, mult, D, top, T):
    need(T >= 1 and T <= D, "cutoff range")
    need(len(edges) == len(mult) == len(top), "support count")
    deg = Counter()
    hs = Counter()
    hd = Counter()
    for idx, (e, m) in enumerate(zip(edges, mult)):
        need(0 < m <= D, "multiplicity range")
        need(top[idx] == (m >= T), "cutoff classification")
        for x in e:
            deg[x] += m
            if top[idx]:
                hs[x] += 1
                hd[x] += m
    need(max(deg.values()) == D, "degree certificate")
    need(all(hs[x] * T <= hd[x] <= deg[x] for x in hs), "heavy incidence")
    for j, e in enumerate(edges):
        if top[j]:
            need(sum(hs[x] - 1 for x in e) <= 3 * (D // T - 1),
                 "conflict degree")
    return deg


def matching(edges, chosen):
    seen = set()
    for j in chosen:
        need(not seen.intersection(edges[j]), "intersecting matching")
        seen.update(edges[j])


def fractional(edges, mult, D, states):
    triples(edges)
    check_partition(edges, mult, D, [True] * len(edges), 1)
    mass = Q(0)
    cov = [Q(0)] * len(edges)
    for cost, row in states:
        need(cost > 0, "state mass")
        matching(edges, row)
        mass += cost
        for j in row:
            cov[j] += cost
    need(cov == list(mult), "fractional marginals")
    # All examples here have either a point clique or all supports intersect.
    need(mass == D or (mass == sum(mult) and
                        all(set(e).intersection(f) for e, f in combinations(edges, 2))),
         "fractional dual")
    need(mass.denominator == 1, "integral example value")
    return mass.numerator


def job_coloring(edges, mult, lists, colors):
    jobs = {(j, a) for j, m in enumerate(mult) for a in range(m)}
    need(set(colors) == jobs == set(lists), "job set")
    slots = set()
    for job in sorted(jobs):
        c = colors[job]
        need(c in lists[job], "list membership")
        for v in edges[job[0]]:
            need((v, c) not in slots, "color collision")
            slots.add((v, c))


def petersen():
    return ([(j, (j + 1) % 5) for j in range(5)] +
            [(5 + j, 5 + (j + 2) % 5) for j in range(5)] +
            [(j, j + 5) for j in range(5)])


def perfects(P):
    need(len(set(P)) == len(P) == 15 and
         Counter(x for e in P for x in e) == Counter({i: 3 for i in range(10)}),
         "Petersen degrees")
    return [s for s in combinations(range(15), 5)
            if len({x for j in s for x in P[j]}) == 10]


def check_perfects(P, perf):
    need(len(perf) == 6, "perfect count")
    for row in perf:
        matching(P, row)
        need(len(row) == 5, "perfect size")
    need(Counter(j for s in perf for j in s) == Counter({i: 2 for i in range(15)}),
         "perfect marginals")
    need(all(any(set(a) & set(b) for a, b in combinations(rows, 2))
             for rows in combinations(perf, 3)), "three-edge obstruction")
    need(all(set(a) & set(b) for a, b in combinations(perf, 2)), "disjoint perfects")
    for row in perf:
        adj = [set() for i in range(10)]
        for i, (x, y) in enumerate(P):
            if i not in row:
                adj[x].add(y)
                adj[y].add(x)
        for x in range(10):
            seen = {x}
            for step in range(10):
                seen.update(y for z in tuple(seen) for y in adj[z])
            need(len(seen) == 5, "complement cycles")


def role_colors(P):
    out = []
    for x in range(10):
        forbidden = {out[y] for e in P if x in e for y in e if y < x}
        out.append(min(set(range(4)) - forbidden))
    return out


def light_geometry(P, lam, q):
    need(len(lam) == 10 and all(0 <= a < 4 for a in lam), "shift range")
    need(all(lam[x] != lam[y] for x, y in P), "shift coloring")
    seen = set()
    for i in range(q):
        for z in product(range(4), repeat=q - 1):
            ws = [tuple(0 if j == i else (z[j - (j > i)] + a) % 4
                        for j in range(q)) for a in lam]
            for r, w in enumerate(ws):
                need((i, r, w) not in seen, "copy overlap")
                seen.add((i, r, w))
            for x, y in P:
                mode_check(zero_mask(ws[x]), zero_mask(ws[y]), i)
            yield i, ws
    need(len(seen) == q * 10 * 4 ** (q - 1), "endpoint coverage")


def mode_check(a, b, i):
    need((a & b) == (1 << i), "mode intersection")


# A shift tuple is a compact representation of simultaneous permutations.
# Lower bound escape by counting length-L walks with each endpoint.
def escape_certificate(n, shifts, ell):
    need(len(shifts) == 16, "permutation count")
    need(all(0 <= a < n for a in shifts), "permutation range")
    need(ell > 0, "walk length")
    paths = [1] + [0] * (n - 1)
    for _ in range(ell):
        paths = [sum(paths[(i - s) % n] for s in shifts) for i in range(n)]
    need(sum(paths) == 16 ** ell, "walk mass")
    need(n * min(paths) >= 2 * ell * 16 ** (ell - 1), "outgoing expansion")


def shifts_for(n):
    for a in (3, 10, 7, 19, 31, 23, 11):
        shifts = [(j ** 3 + a * j * j + j) % n for j in range(16)]
        for ell in range(1, 9):
            try:
                escape_certificate(n, shifts, ell)
            except Rejected as exc:
                if exc.args != ("outgoing expansion",):
                    raise
            else:
                return shifts
    raise RuntimeError("no small shift certificate")


def rules(q, endpoints):
    full = (1 << q) - 1
    ports = defaultdict(list)
    point = 0
    for a, b in product(range(1 << q), repeat=2):
        cells = parts(q, a, b)
        w = word(q, cells)
        need(zero_mask(w) == a & b, "word dictionary")
        Y = [(1, w, j) for j in range(4)]
        rows = [Y, [Y[3], Y[0], (0, a)], [Y[2], Y[0], (0, b)],
                [Y[2], Y[3], (0, a ^ b)], [Y[0], (0, a & b)]]
        for row in rows:
            polar = []
            for z in row:
                ports[z].append((point, z[0]))
                polar.append(cells[z[2]] if z[0] else full ^ z[1])
            partition(polar, full)
            point += 1
    start = point
    tabs = {}
    if endpoints:
        for w in product(range(4), repeat=q):
            for role in range(10):
                ports[(0, zero_mask(w))].append((point, 0))
                tabs[role, w] = point
                point += 1
    need(start == 5 * 4 ** q and sum(map(len, ports.values())) ==
         (25 if endpoints else 15) * 4 ** q, "port count")
    return ports, tabs, point


def wire(q, endpoints):
    ports, tabs, p = rules(q, endpoints)
    total = sum(map(len, ports.values()))
    full = (1 << q) - 1
    private = p + 50 * total
    edges, masks = [], []
    shifts = {n: shifts_for(n) for n in sorted(set(map(len, ports.values())))}
    for z, occ in ports.items():
        n = len(occ)
        m = z[1] if z[0] == 0 else sum(1 << i for i, a in enumerate(z[1]) if a == z[2])
        for j, (port, positive) in enumerate(occ):
            for u in range(34):
                s, side = divmod(u, 2)
                cyc = p + 34 * j
                if s:
                    src = (j - side * shifts[n][s - 1]) % n
                    extra = p + 34 * n + 16 * src + s - 1
                elif positive == 1 - side:
                    extra = port
                else:
                    extra = private
                    private += 1
                edges.append((cyc + (u - 1) % 34, cyc + u, extra))
                masks.append(m if side == 0 else full ^ m)
        p += 50 * n
    need(p == (1265 if endpoints else 755) * 4 ** q, "designated count")
    return edges, masks, tabs, p, private


def half_law(q, P, perf, lam):
    D = 3 * q
    all_edges, masks, tabs, designated, private = wire(q, True)
    edges = [e for e, x in zip(all_edges, masks) if x]
    masks = [x for x in masks if x]
    nw = len(edges)
    m = [3 * pc(a) for a in masks]
    mode = [[] for _ in range(q)]
    for i, ws in light_geometry(P, lam, q):
        mode[i].append(len(edges))
        for x, y in P:
            edges.append((tabs[x, ws[x]], tabs[y, ws[y]], private))
            private += 1
            m.append(1)
    triples(edges)
    degree = check_partition(edges, m, D, [j < nw for j in range(len(m))], 2)
    need(all(degree[v] == D for v in range(designated)), "saturated degrees")
    need(max(m) == D and max(Counter(v for e in edges[nw:] for v in e).values()) == D,
         "part cliques")
    cover = [[0] * a for a in m]
    for i in range(q):
        on = [j for j, x in enumerate(masks) if x & (1 << i)]
        for t, pm in enumerate(perf):
            jobs = on + [base + j for base in mode[i] for j in pm]
            matching(edges, jobs)
            hit = {v for j in jobs for v in edges[j] if v < designated}
            need(len(hit) == designated, "state saturation")
            for j in jobs:
                label = 3 * pc(masks[j] & ((1 << i) - 1)) + t // 2 if j < nw else 0
                cover[j][label] += 1
    need(all(c == 2 for row in cover for c in row), "labeled cover")
    need(Q(q * len(perf), 2) == D, "cover mass")
    return (q, len(edges), sum(m), designated, len(perf) * q)


def check_decoder(P, pm, lam):
    q = 2
    ports, _, _ = rules(q, True)
    edges, masks, tabs, count, priv = wire(q, True)
    active = [j for j, x in enumerate(masks) if x]
    light = {}
    for i, ws in light_geometry(P, lam, q):
        for k, (x, y) in enumerate(P):
            light[len(edges)] = i, k
            edges.append((tabs[x, ws[x]], tabs[y, ws[y]], priv))
            priv += 1

    def decode(chosen):
        matching(edges, chosen)
        hit = {v for j in chosen for v in edges[j] if v < count}
        h = count - len(hit)
        bad_ports = cycle_misses = 0
        decoded = {}
        first = 0
        for z, occ in ports.items():
            sound = []
            for j in range(len(occ)):
                start = first + 34 * j
                misses = 34 - 2 * sum(start + k in chosen for k in range(34))
                need(misses >= 0 and misses % 2 == 0, "cycle miss count")
                cycle_misses += misses
                if misses == 0:
                    sound.append(start in chosen)
            bit = int(2 * sum(sound) > len(sound))
            decoded[z] = bit
            for j, (_, sign) in enumerate(occ):
                node = first + 34 * j + 1 - sign
                bad_ports += int((node in chosen) != (bit == sign))
            first += 34 * len(occ)
        need(bad_ports <= 9 * cycle_misses <= 9 * h, "decoded port bound")
        failed = 0
        for a, b in product(range(4), repeat=2):
            w = word(q, parts(q, a, b))
            u, v, x, y = (decoded[1, w, j] for j in range(4))
            sums = (u + v + x + y, u + y + 1 - decoded[0, a],
                    u + x + 1 - decoded[0, b], x + y + 1 - decoded[0, a ^ b],
                    u + 1 - decoded[0, a & b])
            failed += int(sums != (1,) * 5)
        need(failed <= 9 * h, "decoded equation bound")
        index = 0
        if 24 * failed < 4 ** q:
            f = tuple(decoded[0, a] for a in range(4))
            choices = [tuple((a >> i) & 1 for a in range(4)) for i in range(q)]
            if any(f):
                need(f in choices, "decoded exact mode")
                index = choices.index(f)
        wrong = sum(j in chosen and i != index for j, (i, k) in light.items())
        need(wrong <= 410 * h, "decoded light bound")
        return h, wrong

    trials = 0
    for i, row in product(range(q), pm):
        base = {j for j in active if masks[j] & (1 << i)}
        base.update(j for j, (r, k) in light.items() if i == r and k in row)
        need(decode(base) == (0, 0), "perfect decoding")
        need(decode(base - {min(base)})[0] >= 2, "lost link holes")
        need(decode(base - {max(base)}) == (2, 0), "lost light holes")
        trials += 3
    # Construct arbitrary matchings using several modes without the planted law.
    for reverse in (False, True):
        picked, hit = set(), set()
        for j in sorted(light, reverse=reverse) + sorted(active, reverse=reverse):
            if not hit.intersection(edges[j]):
                picked.add(j)
                hit.update(edges[j])
        holes, errors = decode(picked)
        need(holes > 0 and errors > 0, "noncanonical matching")
        trials += 1
    return trials


def linearity_tests():
    cases = 0
    for a, b, c, d in product(range(2), repeat=4):
        valid = []
        for y0, y1, y2, y3 in product(range(2), repeat=4):
            sums = (y0 + y1 + y2 + y3, y3 + y0 + 1 - a, y2 + y0 + 1 - b,
                    y2 + y3 + 1 - c, y0 + 1 - d)
            if sums == (1,) * 5:
                valid.append((y0, y1, y2, y3))
        need(len(valid) == int(c == (a ^ b) and d == (a & b)), "selector test")
    for q in range(1, 4):
        n = 1 << q
        pairs = list(product(range(n), repeat=2))
        for f in product(range(2), repeat=n):
            cases += 1
            parity_error = sum(f[a ^ b] != (f[a] ^ f[b]) for a, b in pairs)
            failed = sum(f[a ^ b] != (f[a] ^ f[b]) or f[a & b] != f[a] * f[b]
                         for a, b in pairs)
            walsh = [sum((-1) ** (f[a] + pc(a & s)) for a in range(n))
                     for s in range(n)]
            need(sum(x * x for x in walsh) == n * n, "orthogonality")
            need(sum(x ** 3 for x in walsh) == n * (n * n - 2 * parity_error),
                 "linearity identity")
            s = walsh.index(max(walsh))
            g = [pc(a & s) % 2 for a in range(n)]
            need(n * sum(a != b for a, b in zip(f, g)) <= failed, "parity distance")
            need(sum(f[a & b] != g[a] * g[b] for a, b in pairs) <= 3 * failed,
                 "product estimate")
            if 24 * failed < n * n:
                need(pc(s) <= 1, "projection test")
                need(sum(f[a & b] != g[a & b] for a, b in pairs) <= 3 * failed,
                     "biased input")
            if failed == 0 and f[0] == 0 and f[-1] == 1:
                need(pc(s) == 1, "exact projection")
    counts = Counter(a ^ b for a in range(3) for b in range(3))
    need(sorted(counts.values()) == [2, 2, 2, 3], "conditional counts")
    for translation in range(4):
        ones = counts[translation ^ 3]
        need(min(ones, 9 - ones) >= 2, "conditional minority")
    return cases


def cycle_dp():
    # States summarize all independent sets on a path with fixed first bit.
    dp = Counter({(0, 0, 0, True): 1, (1, 1, 0, True): 1})
    for j in range(1, 34):
        nxt = Counter()
        for (first, prev, h, alt), count in dp.items():
            for bit in range(2 - prev):
                nxt[first, bit, h + 1 - prev - bit, alt and bit == (first ^ (j % 2))] += count
        dp = nxt
    total = 0
    good = 0
    for (first, end, h, alt), count in dp.items():
        if first + end <= 1:
            total += count
            holes = h + 1 - first - end
            need((holes == 0) == alt, "cycle decoding")
            good += count * int(holes == 0)
    need(good == 2, "alternating states")
    return total


def fano():
    return [tuple((i + j) % 7 for j in (0, 1, 3)) for i in range(7)]


def dual_graph_edges(n, graph):
    triples_out = [[] for _ in range(n)]
    for j, (u, v) in enumerate(graph):
        triples_out[u].append(j)
        triples_out[v].append(j)
    return list(map(tuple, triples_out))


def expansion_test(n, graph, denominator):
    for left, right in graph:
        need(0 <= left < n <= right < 2 * n, "bipartition")
    need(len(graph) == len(set(graph)) == 3 * n, "simple cubic size")
    need(Counter(x for e in graph for x in e) == Counter({i: 3 for i in range(2 * n)}),
         "cubic degrees")
    cases = 0
    for side in (0, 1):
        for size in range(1, n // 2 + 1):
            for U in combinations(range(side * n, (side + 1) * n), size):
                nbr = {e[1 - side] for e in graph if e[side] in U}
                need(denominator * len(nbr) >= (denominator + 1) * size, "shore expansion")
                cases += 1
    return cases


def palette_connectivity(groups, graph):
    need({(groups[x], groups[y]) for x, y in graph} ==
         set(product(range(3), repeat=2)), "directed contacts")
    for a in range(3):
        group = {v for v, g in enumerate(groups) if g == a}
        seen = {min(group)}
        for _ in range(len(group)):
            seen |= {u for e in graph if seen.intersection(e) for u in e if u in group}
        need(seen == group, "disconnected palette")


def forced_splits(b, groups, graph):
    palette_connectivity(groups, graph)
    # Three b-sets. A cell with an exact 2b-list has complementary sides.
    pools = [set(range(i * b, (i + 1) * b)) for i in range(3)]
    lists = [pools[i] | pools[(i + 1) % 3] for i in range(3)]
    choices = [[set(s) for s in combinations(sorted(L), b)] for L in lists]
    count = 0
    for pick in product(*choices):
        if all(not pick[x].intersection(lists[y] - pick[y])
               for x, y in product(range(3), repeat=2)):
            count += 1
    need(count == (0 if b % 2 else comb(b, b // 2) ** 3), "split count")
    return lists


def heawood():
    G = [(x, 7 + j) for j, support in enumerate(fano()) for x in support]
    tests = expansion_test(7, G, 100)
    E = dual_graph_edges(14, G)
    groups = (0, 0, 0, 0, 1, 1, 2, 0, 0, 0, 1, 1, 2, 0)
    for b in (1, 2, 3):
        m = [b] * 14
        F = fractional(E, m, 2 * b, [(b, range(7)), (b, range(7, 14))])
        need(F == 2 * b, "shore value")
        base = forced_splits(b, groups, G)
        left = set(i * b + a for i in range(3) for a in range(b // 2)) | {3 * b}
        lists, color = {}, {}
        for j, g in enumerate(groups):
            L = base[g] | {3 * b}
            options = sorted(L & left if j < 7 else L - left)
            for a in range(b):
                lists[j, a] = L.copy()
                color[j, a] = options[a]
        job_coloring(E, m, lists, color)
        # Replace a different unused entry of each actual job's list.
        for job in lists:
            L = lists[job]
            L.remove(min(L - {color[job]}))
            L.add(100 + b * job[0] + job[1])
            need(len(L) == 2 * b + 1, "varied cubic list")
        job_coloring(E, m, lists, color)
    return tests, G, groups


def check_fano():
    E = fano()
    for b in (1, 2, 5, 9):
        m = [b] * 7
        F = fractional(E, m, 3 * b, [(b, [j]) for j in range(7)])
        need(F == 7 * b and 3 * F == 7 * (3 * b), "Fano value")
        lists, color = {}, {}
        for x in range(F):
            job = divmod(x, b)
            L = set(range(F + 1)) - {(x + 1) % (F + 1)}
            lists[job] = L
            color[job] = min(L - set(color.values()))
        job_coloring(E, m, lists, color)
        need(len(set.intersection(*lists.values())) == 1, "Fano intersection")
        need(len(set.union(*[set(range(F - 1)) for _ in lists])) < sum(m),
             "Fano short list")
    return E, m, lists, color


def expander_network(b):
    n = comb(2 * b, b)
    shifts = shifts_for(n)
    G = []
    side = 35 * n
    # Local indices 0..16, 17..33 are the two networks. Index 34 tests.
    for j in range(n):
        for a in (0, 17):
            for s in range(17):
                u = j * 35 + a + s
                for t in (s, (s - 1) % 17):
                    G.append((u, side + j * 35 + a + t))
                if s:
                    image = (j + shifts[s - 1]) % n
                    sigma = 1 + ((s - 1 + 8) % 16)
                    G.append((u, side + image * 35 + a + sigma))
            G.extend([(j * 35 + a, side + j * 35 + 34),
                      (j * 35 + 34, side + j * 35 + a)])
        G.append((j * 35 + 34, side + j * 35 + 34))
    E = dual_graph_edges(2 * side, G)
    need(len(set(G)) == 3 * side, "network simple")
    need(fractional(E, [b] * len(E), 2 * b,
                    [(b, range(side)), (b, range(side, 2 * side))]) == 2 * b,
         "network fractional")
    # At r=0 each network forces a common split by connectivity.
    for a in (0, 17):
        verts = {k * side + j * 35 + a + s for k in range(2)
                 for s in range(17) for j in range(n)}
        adj = defaultdict(set)
        for u, v in G:
            if u in verts and v in verts:
                adj[u].add(v)
                adj[v].add(u)
        todo, used = [a], {a}
        while todo:
            for v in adj[todo.pop()]:
                if v not in used:
                    used.add(v)
                    todo.append(v)
        need(used == verts, "network connected")
    subsets = [set(S) for S in combinations(range(2 * b), b)]
    for positive in subsets:
        need(all(any(len(positive & S) + y != b for S in subsets)
                 for y in range(b + 1)), "test contradiction")
    return len(E)


def alignment():
    b = 8
    E = [(0, 2, 3), (1, 4, 5)] + [(0, 1, 6 + j) for j in range(b)]
    m = [b, b] + [1] * b
    F = fractional(E, m, 2 * b, [(b, [0, 1])] + [(1, [2 + i]) for i in range(b)])
    check_partition(E, m, 2 * b, [True, True] + [False] * b, 4)
    base = set(range(F))
    left, right = set(range(b)), set(range(b, F))
    need(len(left) == len(right) and not (base - left - right), "disjoint peeling")
    need(len(base - left - left) == b, "aligned peeling")
    lists = {(j, a): base for j, t in enumerate(m) for a in range(t)}
    color = {(j, a): a if j < 2 else j + b - 2 for j, a in lists}
    job_coloring(E, m, lists, color)
    # A valid heavy choice can use a color outside every light list.
    biased = set(range(1, F + 1))
    need(len(biased - left) == b + 1 and len(biased - right) == b, "list alignment")
    return E, m, F


def constants(d=16, per_word=25, sites=1265, discrepancy=9,
              failure=9, cutoff=Q(1, 24), off=410, dropped=15300,
              denom=3111903, trim_penalty=13, pure_def=3060,
              pure_error=216, pure_root=14, pure_denom=2283120,
              pure_offset=5, boundary=1260, shore=3780, average=1801,
              list_denom=36020, step=36, scale=511):
    need(2 * 9 * d < 2 ** (d - 2), "permutation union")
    need(d == 16 and 2 * (d + 1) == 34, "cycle width")
    need(2 * discrepancy >= d + 1, "bad cycle charge")
    need(failure >= max(discrepancy, 1), "equation charge")
    need(0 < cutoff and 3 * cutoff <= Q(9, 16) * Q(2, 9), "linearity cutoff")
    links = 2 * (d + 1) + d
    test_ports = 4 + 3 + 3 + 3 + 2
    need(per_word == test_ports + 10, "endpoint port count")
    need(sites == links * per_word + 5 + 10, "site count")
    good = 10 * 3 * failure + discrepancy
    bad = (Q(10, 4) * failure / cutoff + 30 * failure + discrepancy) / 2
    need(good == 279 and bad == Q(819, 2), "mode constants")
    need(off >= max(good, bad), "off-mode charge")
    coef = 1 + 2 * off * sites
    need(coef == 1037301, "mode total")
    need(denom >= 3 * coef, "linear gap denominator")
    need(denom < 4000000, "integer list margin")
    need(dropped >= 3 * 34 * per_word * 6, "discarded incidence")
    need(trim_penalty * coef >= 2 * off * dropped, "trim offset")
    need(5 * 73 * coef <= 400000000, "prescribed codegrees")
    pure_sites = test_ports * links + 5
    need(pure_sites == 755, "pure site count")
    need(pure_def >= 3 * 34 * test_ports * 2, "pure deficit")
    need(pure_error >= max(discrepancy + failure, failure / cutoff), "biased port charge")
    need(pure_root >= 0 and pure_root ** 2 >= 4 * 3 * 16, "moment constant")
    need(pure_denom >= pure_root * pure_error * pure_sites, "pure slope")
    need(pure_offset * pure_error * pure_sites >= pure_error * pure_def + 2,
         "pure intercept")
    need(boundary >= 70 * (2 + d), "partial cell boundary")
    need(shore >= 3 * boundary, "shore factor")
    one = 2 * discrepancy * links
    need(average >= 2 * one + 1, "palette charge")
    need(2 * (one + 1) == 1802, "half palette range")
    need(3 ** 2 * 10 ** 2 > 16 ** 2 * 3, "pairing constant")
    need(list_denom >= max(1802, 20 * average), "expander list slope")
    need(list_denom < 40000, "per-copy padding")
    need(step >= 2 * 17 + 2, "ball traversal")
    need(scale == (3 // 2 + 6) * (3 ** 2 + 6 * 3 + 46), "H1 exponent")
    need(Q(scale - 1, scale) == Q(510, 511), "light exponent")
    need(Q(1, 4) == 16 * Q(1, 8) ** 2 == 64 * Q(1, 16) ** 2,
         "Chebyshev parameters")
    need(1 + Q(3, 16) * Q(64, 16) <= 2 and 1 - Q(2, 16) >= 0, "floor loss")
    need(3 * (4 - 1) == 9, "support adjacency")


def sampling(gamma, beta, coeff):
    need(0 < gamma < 1 and 0 <= beta < 1 - gamma, "sampling range")
    a = (1 - gamma - beta) * Q(1, 2)
    need(a > 0 and 1 - gamma - 2 * a == beta and
         1 - a == (1 + gamma + beta) * Q(1, 2), "sampling powers")
    need(coeff > 0 and coeff ** 2 > 4, "sampling coefficient")


def moment_and_size_checks():
    # Exact sums over all weights of a binomial variable for each polarity.
    cases = 0
    for D in (16, 17, 23, 32, 33):
        for q in (16 * D, D):
            for p in (1, 2, 3):
                mass = 4 ** q
                lost = 0
                low = 0
                for a in range(q + 1):
                    wt = comb(q, a) * p ** a * (4 - p) ** (q - a)
                    if q == 16 * D:
                        m = D * a // q
                        if 8 * m < D:
                            m = 0
                        need(8 * m >= D or m == 0, "pure threshold")
                        lost += wt * (D * a - q * m)
                    else:
                        m = 3 * a
                        if 8 * a < q:
                            low += wt
                            lost += wt * m
                if q == 16 * D:
                    need(lost <= 2 * mass * q, "pure loss")
                else:
                    need(q * low <= 16 * mass and lost <= 6 * mass, "mixed loss")
                cases += 1
    for n in range(1, 7):
        for coeff in combinations(range(-4, 6), n):
            V = sum(a * a for a in coeff)
            signs = [sum(a * s for a, s in zip(coeff, v))
                     for v in product((-1, 1), repeat=n)]
            size = 2 ** n
            fourth = 3 * V * V - 2 * sum(a ** 4 for a in coeff)
            need(sum(x ** 4 for x in signs) == size * fourth, "fourth moment")
            need(3 * sum(map(abs, signs)) ** 2 >= size * size * V, "first moment")
            cases += 1
    for b in range(1, 35):
        total = comb(2 * b, b)
        for m in range((b + 1) // 2, 3 * b // 2 + 1):
            num = sum(abs(2 * x - m) * comb(m, x) * comb(2 * b - m, b - x)
                      for x in range(b + 1))
            need(25 * num * num > b * total * total, "hypergeometric bound")
            need(8 * m * (2 * b - m) >= 3 * b * (2 * b - 1), "mixed pairs")
            cases += 1
        need(total >= 2 ** b, "padding count")
    for a in range(2, 13):
        gamma = Q(1, a)
        sampling(gamma, Q(0), 3)
        sampling(gamma, (1 - gamma) * Q(1, 2), 3)
        D = 8 ** a
        T = 8 ** (a - 1)
        need(T ** a == D ** (a - 1) and 8 * T == D, "power cutoff")
        for eta in (Q(1, a), Q(a - 1, a), Q(1)):
            need(4 * eta * eta >= 2 * (1 + eta) * eta * eta, "Chernoff slack")
    for s in (2048, 4096, 8192):
        j = s * s // 36
        # (17/16)^16 > 2, so the following suffices.
        need(17 ** 16 > 2 * 16 ** 16 and j // 16 > 12 * (s.bit_length() - 1)
             and 36 * j <= 2 * s * s + 6, "ball scale")
    return cases


def check_residual(L, consumed, need_size):
    remain = L.difference(*consumed)
    need(len(remain) >= need_size, "residual list")


def check_order(pairs, numerator, denominator):
    need(pairs * numerator < denominator, "union budget")


def controls(P, pm, lam, G, groups, fano_cert, aligned):
    E, m, lists, colors = fano_cert
    small, weights, D = aligned
    negative("repeated ground point", "triple rank", triples, [(1, 1, 2)])
    negative("permuted duplicate triple", "duplicate support", triples,
             [(0, 1, 2), (2, 1, 0)])
    negative("zero cutoff", "cutoff range", check_partition, small, weights, D, [], 0)
    negative("heavy equality misclassified", "cutoff classification",
             check_partition, small, weights, D, [False] * len(weights), 8)
    negative("light promoted past threshold", "cutoff classification",
             check_partition, small, weights, D, [True] * len(weights), 2)
    negative("understated maximum degree", "degree certificate", check_partition,
             small, weights, D - 1, [True] * len(weights), 1)
    negative("zero multiplicity retained", "multiplicity range", check_partition,
             [(0, 1, 2)], [0], 1, [False], 1)
    negative("Fano conflicting supports", "intersecting matching", matching, E, [0, 1])
    negative("missing fractional mass", "fractional marginals", fractional, E, m, 27,
             [(9, [j]) for j in range(6)])
    negative("negative state", "state mass", fractional, E, m, 27, [(-1, [0])])
    negative("inflated primal", "fractional dual", fractional, E, m, 27,
             [(9, [j]) for j in range(7)] + [(1, [])])
    negative("uncolored parallel copy", "job set", job_coloring, E, m, lists,
             {j: c for j, c in colors.items() if j != (0, 0)})
    wrong = colors.copy()
    wrong[0, 0] = max(colors.values()) + 99
    negative("choice outside list", "list membership", job_coloring, E, m, lists, wrong)
    wrong[0, 1] = wrong[0, 0] = 0
    negative("parallel reuse", "color collision", job_coloring, E, m, lists, wrong)
    negative("omitted Petersen spoke", "Petersen degrees", perfects, P[:-1])
    negative("missing perfect matching", "perfect count", check_perfects, P, pm[:-1])
    negative("duplicated perfect matching", "perfect marginals", check_perfects, P,
             pm[:-1] + [pm[0]])
    negative("shift collision", "shift coloring", list, light_geometry(P, [0] * 10, 2))
    negative("shift out of range", "shift range", list,
             light_geometry(P, [lam[0] + 4] + lam[1:], 2))
    negative("two common modes", "mode intersection", mode_check, 3, 3, 0)
    negative("wrong common mode", "mode intersection", mode_check, 3, 1, 1)
    negative("overlapping cells", "overlapping truth sets", partition, [3, 2], 3)
    negative("incomplete cells", "truth set gap", partition, [1, 2], 7)
    negative("insufficient permutation degree", "permutation count",
             escape_certificate, 2, [1] * 15, 1)
    negative("trapped singleton", "outgoing expansion", escape_certificate, 2, [0] * 16, 3)
    negative("crossed bipartition", "bipartition", expansion_test, 7, [(0, 1)] + G[1:], 100)
    negative("cubic edge duplication", "simple cubic size", expansion_test, 7,
             [G[-1]] + G[1:], 100)
    disconnected = [(j + s, 6 + k + s) for s in (0, 3) for j, k in product(range(3), repeat=2)]
    negative("two separated cubic components", "shore expansion", expansion_test,
             6, disconnected, 100)
    negative("missing bidirectional contacts", "directed contacts",
             palette_connectivity, [0] * len(groups), G)
    negative("balanced loads with empty intersection", "residual list", check_residual,
             set(range(16)), [set(range(8)), set(range(8, 16))], 8)
    negative("adversarial single list loss", "residual list", check_residual,
             set(range(1, 17)), [set(range(8, 16))], 9)
    negative("order-free union bound", "union budget", check_order, 2 ** 81, 1, 2 ** 80)
    negative("sampling exponent endpoint", "sampling range", sampling,
             Q(1, 5), Q(4, 5), 3)
    negative("zero Chernoff margin", "sampling coefficient", sampling, Q(1, 5), Q(1, 3), 2)
    mutations = [
        ("too few random images", "permutation union", {"d": 4}),
        ("endpoint omitted", "endpoint port count", {"per_word": 24}),
        ("hole budget undercount", "site count", {"sites": 1264}),
        ("discarding bad cycles for free", "bad cycle charge", {"discrepancy": 8}),
        ("missed exact-one equation", "equation charge", {"failure": 8}),
        ("parity threshold weakened", "linearity cutoff", {"cutoff": Q(1, 23)}),
        ("bad colors undercharged", "off-mode charge", {"off": 409}),
        ("overstated linear gap", "linear gap denominator", {"denom": 3111902}),
        ("trimming loss omitted", "discarded incidence", {"dropped": 15299}),
        ("unpaid trim offset", "trim offset", {"trim_penalty": 12}),
        ("floor deficit omitted", "pure deficit", {"pure_def": 3059}),
        ("ignored exceptional port", "biased port charge", {"pure_error": 215}),
        ("invalid moment factor", "moment constant", {"pure_root": 13}),
        ("overstated pure growth", "pure slope", {"pure_denom": 2283119}),
        ("pure offset rounded down", "pure intercept", {"pure_offset": 4}),
        ("partial cells free", "partial cell boundary", {"boundary": 1259}),
        ("shore conversion missing", "shore factor", {"shore": 3779}),
        ("palette padding ignored", "palette charge", {"average": 1800}),
        ("inflated list slope", "expander list slope", {"list_denom": 36019}),
        ("shortened cycle path estimate", "ball traversal", {"step": 35}),
        ("wrong staged exponent", "H1 exponent", {"scale": 510}),
    ]
    for name, reason, changes in mutations:
        negative(name, reason, constants, **changes)
    need(len(rejected) == 55, "negative control count")


def main():
    constants()
    P = petersen()
    pm = perfects(P)
    check_perfects(P, pm)
    lam = role_colors(P)
    need(lam == [0, 1, 0, 1, 2, 1, 0, 2, 2, 1], "three parts")
    q, supports, jobs, sites, rows = half_law(2, P, pm, lam)
    print("joint instance q=%d supports=%d jobs=%d designated=%d half-rows=%d F=6" %
          (q, supports, jobs, sites, rows))
    print("Petersen perfects=%d copies q=1..5=%d" %
          (len(pm), sum(1 for d in range(1, 6) for _ in light_geometry(P, lam, d))))
    print("matching decodings=%d" % check_decoder(P, pm, lam))
    print("Boolean tables=%d independent cycle sets=%d" % (linearity_tests(), cycle_dp()))
    tests, G, groups = heawood()
    fano_cert = check_fano()
    aligned = alignment()
    print("Heawood shore subsets=%d Fano b=1,2,5,9 alignment F=%d" % (tests, aligned[2]))
    print("cubic list examples, support orders", tuple(expander_network(b) for b in (1, 2, 3)))
    print("additional arithmetic cases=%d" % moment_and_size_checks())
    controls(P, pm, lam, G, groups, fano_cert, aligned)
    print("named semantic negative controls=%d" % len(rejected))
    print("PASS")


if __name__ == "__main__":
    main()
