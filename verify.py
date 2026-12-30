"""Finite regression checks for separation on infinite binary trees.

Python 3.8 or later, standard library only. These checks exercise bounded
instances of the constructions. They do not implement the general decision
procedures for tree automata or establish the infinite-tree theorems.
"""
from functools import lru_cache
from itertools import product, combinations
from collections import deque
from math import comb

if not __debug__:
    raise RuntimeError("assertions must be enabled")

cache = lru_cache(maxsize=None)


# Structures are tuples of (address, colour). No direction is tested.
def diagram(t, xs):
    return (tuple(t[x][1] for x in xs),
            tuple(0 if x == y else 1 if t[y][0].startswith(t[x][0]) else 2
                  for x in xs for y in xs))


def seqs(t, b):
    for n in range(b + 1):
        yield from product(range(len(t)), repeat=n)


@cache
def record(t, xs, i, b):
    a = diagram(t, xs)
    if not i:
        return a, ()
    return a, tuple(frozenset(record(t, xs + us, i-1, b)
                              for us in product(range(len(t)), repeat=j))
                    for j in range(b+1))


@cache
def le(p, q):
    return p[0] == q[0] and all(all(any(le(y, x) for y in ys) for x in xs)
                                for xs, ys in zip(p[1], q[1]))


def direct(a, btree, i, b):
    # Independently keep the two original parameter lists and a side bit.
    @cache
    def win(xs, ys, left, n):
        for j, (x, y) in enumerate(zip(xs, ys)):
            if a[x][1] != btree[y][1]:
                return False
            for u, v in zip(xs[:j], ys[:j]):
                if ((x == u) != (y == v) or
                    a[x][0].startswith(a[u][0]) != btree[y][0].startswith(btree[v][0]) or
                    a[u][0].startswith(a[x][0]) != btree[v][0].startswith(btree[y][0])):
                    return False
        if n == 0:
            return True
        source, target = (a, btree) if left else (btree, a)
        for us in seqs(source, b):
            if not any(win(xs+(us if left else vs), ys+(vs if left else us),
                           not left, n-1)
                       for vs in product(range(len(target)), repeat=len(us))):
                return False
        return True
    return win((), (), True, i)


def tree(addrs, colours):
    return tuple(zip(addrs, colours))


def wrap(t, tag=7):
    return (("", tag),) + tuple((d+p, c) for d in "01" for p, c in t)


def check_records():
    ts = [tree(shape, cs) for shape in [("",), ("", "0", "1")]
          for cs in product((0, 1), repeat=len(shape))]
    cases = 0
    for i, b in ((1, 2), (2, 1), (2, 2), (3, 1)):
        vals = [record(t, (), i, b) for t in ts]
        for j, u in enumerate(ts):
            for h, v in enumerate(ts):
                p = le(vals[j], vals[h])
                assert p == direct(u, v, i, b)
                if p:
                    for a, c in ((u, v), (v, u)):
                        assert le(record(a, (), i-1, b), record(c, (), i-1, b))
                    if i*b <= 3:
                        assert le(record(wrap(u), (), i, b), record(wrap(v), (), i, b))
                    for z in vals:
                        assert not le(vals[h], z) or le(vals[j], z)
                cases += 1
        for u in ts:
            flip = tuple((p.translate(str.maketrans("01", "10")), c) for p, c in u)
            assert record(u, (), i, b) == record(flip, (), i, b)
    x = (("", 1),)
    y = (("", 0), ("0", 1), ("1", 0))
    assert direct(x, y, 1, 3)
    assert not direct((("", (1, True)),),
                      tuple((p, (c, not p)) for p, c in y), 1, 1)
    assert direct(wrap(x), wrap(y), 1, 3)
    # A fixed singleton stop appended to ordered cells.
    for r in range(1, 4):
        def chain(n):
            return tuple(("0"*i, int(i == n)) for i in range(n+1))
        a, b = chain(pow(2, r)), chain(pow(2, r)+1)
        assert direct(a, b, r, 1) and direct(b, a, r, 1)
    for f in (record, le):
        f.cache_clear()
    return cases


@cache
def line_type(n, r):
    # Complete position-splitting type for an uncoloured interval.
    if not r:
        return 0
    return frozenset((line_type(j, r-1), line_type(n-1-j, r-1)) for j in range(n))


def gaps(n, xs):
    return [b-a-1 for a, b in zip((-1,)+xs, xs+(n,))]


def shift_indices(h, b, r, xs):
    if h not in xs:
        return xs
    L = (1 << r)-1+b
    before, after = [], []
    for a, c in zip((-1,)+xs, xs+(2*h+1,)):
        if c-a-1 >= L:
            (before if c <= h else after).append((a, c))
    left, right = before[-1][1], after[0][0]
    for d in range(1, b+1):
        ys = tuple(x+d if left <= x <= right else x for x in xs)
        if h not in ys:
            return ys
    raise AssertionError("no shift")


def check_hiding():
    for r in range(7):
        # Directly canonicalize the recursive types as small integers.
        last = [0]*133
        for _ in range(r):
            ids = {}
            nxt = []
            for n in range(len(last)):
                typ = frozenset(zip(last[:n], reversed(last[:n])))
                nxt.append(ids.setdefault(typ, len(ids)))
            last = nxt
        for n, m in product(range(len(last)), repeat=2):
            assert (last[n] == last[m]) == (n == m or min(n, m) >= pow(2, r)-1)
    represented = shifts = identities = 0
    for b, i in ((1, 1), (2, 1), (3, 1), (4, 1), (1, 3), (2, 2), (2, 3), (3, 2)):
        r = (i-1)*b
        T = pow(2, r)-1
        h = (b+1)*(T+b+1)
        n = 2*h+1
        for j in range(1, b+1):
            # Sets suffice, repeats copy the same answer. Without centre use identity.
            represented += comb(n, j)
            identities += comb(n-1, j)
            for other in combinations([x for x in range(n) if x != h], j-1):
                xs = tuple(sorted(other+(h,)))
                ys = shift_indices(h, b, r, xs)
                shifts += 1
                assert len(xs) == len(ys)
                assert h not in ys and tuple(sorted(set(ys))) == ys
                assert 0 <= ys[0] and ys[-1] < n
                for u, v in zip(gaps(n, xs), gaps(n, ys)):
                    assert u == v or min(u, v) >= T
                    if r <= 3:
                        assert line_type(u, r) == line_type(v, r)
    assert represented == identities + shifts
    assert (represented, shifts, identities) == (402555, 25489, 377066)
    return represented, shifts, identities


def check_substitution():
    # One-dimensional comparison is checked on full finite comb structures,
    # including the continuation-ancestor bit and incomparable side components.
    def lst(items):
        out = []
        for i, t in enumerate(items):
            out.append(("1"*i, (True, 9)))
            out += [("1"*i + "0" + p, (False, c)) for p, c in t]
        return tuple(out)
    l = (("", 0),)
    h = (("", 1), ("0", 0), ("1", 0))
    assert direct(l, h, 1, 1) and not direct(h, l, 1, 1)
    low, high = lst([h]*13), lst([h]*6+[l]+[h]*6)
    assert direct(low, high, 2, 1)
    # Finite checks on local directed comparisons used across blocks.
    blank = (("", 0),)
    one = (("", 1),)
    assert direct(lst([blank]*7), lst([blank]*3+[one]+[blank]*3), 1, 1)
    for n in range(1, 7):
        aa = lst([h]*n)
        dd = lst([l]*n)
        assert direct(dd, aa, 1, 1)
    # Zero/one truth for an existential block under one of the two children.
    shape = ("", "0", "1", "00", "01", "10", "11")
    for j in range(4):
        for xs in product(shape, repeat=j):
            by_child = any(all(x.startswith(c) for x in xs) for c in ("0", "1"))
            by_any = any(all(x.startswith(w) for x in xs) for w in shape[1:])
            assert by_child == by_any
    return sum(pow(len(shape), j) for j in range(4))


# Finite graph presentations of infinite full trees.
# A vertex is (tag, projected bit, child 0, child 1). Tags 0..m are headers.
D, Z = -2, -1


def reach(graph):
    out = []
    for start in range(len(graph)):
        seen, pending_nodes = set(), [start]
        while pending_nodes:
            v = pending_nodes.pop()
            if v not in seen:
                seen.add(v)
                pending_nodes.extend(graph[v][2:])
        out.append(seen)
    return out


def wrapped(graph, m, accepted):
    cone = reach(graph)
    heads = {i for i, row in enumerate(graph) if row[0] >= 0}
    slots = {i for i, (tag, _, x, y) in enumerate(graph)
             if tag == D and (x in accepted or y in accepted)}
    bad = set()
    for i in heads:
        sub = cone[graph[i][2]] | cone[graph[i][3]]
        tags = {graph[j][0] for j in sub & heads}
        split = any(cone[graph[w][2]] & heads and cone[graph[w][3]] & heads
                    for w in cone[i])
        if not (split and sub & slots and tags >= set(range(m+1))):
            bad.add(i)
    return {i for i, r in enumerate(cone) if any(not cone[j] & bad for j in r & heads)}


def wrapped_fixedpoint(graph, m, accepted):
    # Independent evaluation by backward closure on vertex sets.
    universe = set(range(len(graph)))
    def pre(s):
        return {j for j, (_, _, l, r) in enumerate(graph) if l in s or r in s}
    def past(s):
        for _ in range(len(graph)):
            s = s | pre(s)
        assert pre(s) <= s
        return s
    header = {j for j in universe if graph[j][0] >= 0}
    below = past(header)
    good = past({j for j, (_, _, l, r) in enumerate(graph) if l in below and r in below})
    for col in range(m+1):
        good &= pre(past({j for j in universe if graph[j][0] == col}))
    hit = {j for j in pre(accepted) if graph[j][0] == D}
    good &= pre(past(hit))
    return past(header - past(header - good))


def wrapper_graph(m, bit=1):
    # Exact fixed context C_m from the proof, with one cell per block.
    g = []
    z, d, x = 3*(m+1), 3*(m+1)+1, 3*(m+1)+2
    for i in range(m+1):
        j = (i+1) % (m+1)
        g.extend([(i, 0, z, 3*i+1), (Z, 0, d, 3*i+2), (Z, 0, 3*j, 3*j)])
    return g + [(Z, 0, z, z), (D, 0, x, x), (Z, bit, z, z)]


def unique_even(graph):
    # Count marked occurrences in the unfolding, truncated at 2. The least
    # fixed point counts finite visits even when the graph has cycles.
    n = len(graph)
    counts = [(0, 0)]*n
    for _ in range(4*n+1):
        nxt = [(min(2, bit+counts[l][1]+counts[r][1]),
                min(2, counts[l][0]+counts[r][0])) for _, bit, l, r in graph]
        if nxt == counts:
            return {j for j in range(n) if counts[j] == (1, 0)}
        counts = nxt
    raise AssertionError("nonconvergence")


def block_graph(m, half, prefix):
    # K tests the projected root bit. U (prefix=None) is entirely high.
    # V_n has n high blocks along each path, then periodic low blocks.
    # Depth j has phase j mod (m+1), including the first low block.
    period = m+1
    start = 0 if prefix is None else prefix
    width = 2*half+1
    stride = width+2
    z = (start+period)*stride
    low, high = z+1, z+2
    graph = []
    for j in range(start+period):
        head = len(graph)
        next_head = (j+1 if j+1 < start+period else start)*stride
        graph.append((j % period, 0, z, head+1))
        for i in range(width):
            good = i == half and (prefix is None or j < prefix)
            graph.append((Z, 0, high if good else low, head+i+2))
        graph.append((Z, 0, next_head, next_head))
    graph.extend([(Z, 0, z, z), (D, 0, z, z),
                  (D, 0, z+3, z+3), (Z, 1, z, z)])
    return graph


def check_blocks():
    # Inspect paths through a complete repeat of the low tail and beyond.
    cases = 0
    for m, half, prefix in product(range(1, 6), (1, 3), (None, *range(9))):
        g = block_graph(m, half, prefix)
        acc = {i for i, row in enumerate(g) if row[1]}
        good = wrapped(g, m, acc)
        assert good == wrapped_fixedpoint(g, m, acc)
        assert (0 in good) == (prefix is None)
        head = 0
        for depth in range((prefix or 0)+2*(m+1)):
            tag, _, side, cell = g[head]
            assert tag == depth % (m+1) and g[side] == (Z, 0, side, side)
            for i in range(2*half+1):
                neutral, _, slot, cell = g[cell]
                slot_tag, _, x, y = g[slot]
                assert neutral == Z and slot_tag == D and x == y and g[x][0] == Z
                assert (x in acc) == (i == half and (prefix is None or depth < prefix))
            fork, _, head, other = g[cell]
            assert fork == Z and head == other
        cases += 1
    return cases


def check_graphs():
    cases = 0
    for m in range(1, 6):
        for bit in range(2):
            g = wrapper_graph(m, bit)
            acc = unique_even(g)
            assert (len(g)-1 in acc) == bool(bit)
            for a in [acc, set(range(len(g))), set()]:
                out = wrapped(g, m, a)
                assert out == wrapped_fixedpoint(g, m, a)
                assert (0 in out) == (len(g)-1 in a)
                assert all((j in out) == (l in out or r in out)
                           for j, (_, _, l, r) in enumerate(g))
            assert 0 not in wrapped(g, m+1, set(range(len(g))))
    for n in (1, 2):
        rows = list(product((Z, D, 0, 1), (0,), range(n), range(n)))
        for g in product(rows, repeat=n):
            for accbits in product(range(2), repeat=n):
                acc = {i for i in range(n) if accbits[i]}
                out = wrapped(g, 1, acc)
                assert out == wrapped_fixedpoint(g, 1, acc) == set()
                cases += 1
    # Every graph on two internal nodes and two independent exits.
    # Use an all-neutral and an actual positive regular filling.
    p = wrapper_graph(2)
    base = [(tag, bit, l+2, r+2) for tag, bit, l, r in p]
    z = len(base)+2
    base.append((Z, 0, z, z))
    choices = (0, 1, 2, z)
    for t0, t1 in product((0, 1, 2, D, Z), repeat=2):
        for a, b, c, d in product(choices, repeat=4):
            g = [(t0, 0, a, b), (t1, 0, c, d)]+base
            out = wrapped(g, 2, unique_even(g))
            assert (0 in out) == (2 in reach(g)[0])
            cases += 1
    for n in range(18):
        graph = [(Z, 0, i+1, n+1) for i in range(n)]
        graph += [(Z, 1, n+1, n+1), (Z, 0, n+1, n+1)]
        assert (0 in unique_even(graph)) == (n % 2 == 0)
    return cases, check_blocks()


# The register example uses one register. State tuples are (pc, r, clock1, clock2).
# An instruction is (operation, zero/increment target, positive target).
def step(program, state, caps):
    q, z, a, b = state
    op, t, u = program[q]
    if op == 'H' or a == caps[1] or b == caps[2]:
        return None
    if op == 'I':
        if z == caps[0]:
            return None
        return t, z+1, a+1, b+1
    assert op == 'D'
    return (u if z else t), max(0, z-1), a+1, b+1


def prefix(n, c, length, mark=None):
    return tuple(2 if mark is not None and j < mark else int(j < n)
                 for j in range(min(c, length)))


def observe(v, caps, h):
    q, z, a, b, u, w = v
    return (q, u is not None, prefix(z, caps[0], 2*h+2),
            prefix(a, caps[1], 2*h+2, u), prefix(b, caps[2], 2*h+2, w))


def classify(program, obs, h):
    # Independently reconstruct only a truncated machine from visible prefixes.
    q, checking, f, g, t = obs
    z, a, b = [sum(int(x > 0) for x in col) for col in (f, g, t)]
    if a != b or a > h or z > 2*h or (checking and g.count(2) != t.count(2)):
        return False
    cap = (len(f), len(g), len(t))
    def orbit(st):
        for _ in range(h+1):
            if st is None or st[1] > 2*h or st[2] > h or st[3] > h:
                return
            yield st
            st = step(program, st, cap)
    return bool(set(orbit((0, 0, 0, 0))) & set(orbit((q, z, a, b))))


def graph_component(program, caps):
    adj = {}
    base = list(product(range(len(program)), *(range(c+1) for c in caps)))
    def edge(x, y):
        adj.setdefault(x, set()).add(y)
        adj.setdefault(y, set()).add(x)
    for st in base:
        x = st+(None, None)
        edge(x, st+(0, 0))
        nxt = step(program, st, caps)
        if nxt is not None:
            edge(x, nxt+(None, None))
        for i in range(st[2]+1):
            for j in range(st[3]+1):
                v = st+(i, j)
                adj.setdefault(v, set())
                if i and j:
                    edge(v, st+(i-1, j-1))
    seen, pending_nodes = set(), deque([(0, 0, 0, 0, None, None)])
    while pending_nodes:
        x = pending_nodes.popleft()
        if x not in seen:
            seen.add(x)
            pending_nodes.extend(adj[x]-seen)
    return adj, seen


def check_observation():
    halt = ('H', 0, 0)
    programs = [
        ([halt, ('I', 0, 0)], 0),
        ([('D', 1, 2), halt, ('I', 1, 1)], 1),
        ([('I', 1, 1), ('D', 1, 2), halt], 2),
        ([('I', 1, 1), ('I', 2, 2), ('D', 3, 2), halt], 5),
    ]
    tested = 0
    for program, h in programs:
        s = (0, 0, 0, 0)
        for _ in range(h):
            s = step(program, s, (30, 30, 30))
            assert s is not None
        assert program[s[0]][0] == 'H'
        seen_obs = {}
        caps_list = list(product(range(1, 4), repeat=3))+[
            (2*h+2, h+1, h+2), (2*h+3, h+2, h+1), (h+1, 2*h+3, 2)]
        for caps in caps_list:
            g, k = graph_component(program, caps)
            for v, neigh in g.items():
                obs = observe(v, caps, h)
                assert seen_obs.setdefault(obs, v in k) == (v in k)
                assert classify(program, obs, h) == (v in k)
                assert all((v in k) == (w in k) for w in neigh)
                if v[4] is not None and ((v[4] == v[2]) != (v[5] == v[3])):
                    assert v not in k
                tested += 1
    return tested


def check_pumping():
    count = 0
    # All one-letter transitions and entry states through size five.
    for n in range(1, 6):
        for delta in product(range(n), repeat=n):
            for q in range(n):
                states = [q]
                for _ in range(n):
                    states.append(delta[states[-1]])
                j, i = next((j, i) for j in range(1, n+1)
                            for i in range(j) if states[i] == states[j])
                s = q
                for _ in range(n+j-i):
                    s = delta[s]
                assert s == states[-1]
                a, b = n+j-i, n
                u = v = 0
                while u < a and v < b:
                    u, v = u+1, v+1
                assert (u == a) != (v == b)
                count += 1
    # Push/pop checks for nonzero stack digits.
    for B in range(3, 7):
        for x in range(120):
            for digit in range(1, B):
                q, r = 0, 0
                for _ in range(x*B+digit):
                    r += 1
                    if r == B:
                        q, r = q+1, 0
                assert (q, r) == (x, digit)
    return count


def check_partition():
    # A mask includes the three loop decisions. Forcing all loops identifies
    # eight masks for each reflexive relation on three names.
    names = range(3)
    choices = list(product(names, repeat=2))
    words = ("aaa", "aab", "aba")
    upper = lambda x, y: tuple(frozenset(((0, a), (1, b))) for a, b in zip(x, y))
    lower = lambda i, x: tuple(frozenset(((i, a),)) for a in x)
    for x, y in product(words, repeat=2):
        tops = upper(x, y)
        found = {(i, w) for i in (0, 1) for w in words
                 if all(j <= v for j, v in zip(lower(i, w), tops))}
        assert found == {(0, x), (1, y)}
    count = 0
    relations = set()
    for mask in range(1 << len(choices)):
        edges = {p for i, p in enumerate(choices) if mask >> i & 1}
        edges.update((i, i) for i in names)
        relations.add(frozenset(edges))
        directed = {(i, ('a', i, j)) for i, j in edges}
        directed |= {(3+j, ('a', i, j)) for i, j in edges}
        reached = {0}
        while True:
            more = reached | {d for a, d in directed if a in reached}
            more |= {a for a, d in directed if d in reached}
            if more == reached:
                break
            reached = more
        by_component = 2 not in reached
        by_invariant = any(all(bits[i] == bits[j] for i, j in edges)
                           for bits in ((1, 0, 0), (1, 1, 0)))
        # Enumerate all tagged lower assignments. Each upper forces agreement.
        by_partition = any(bits[0] == bits[3] == 1 and bits[2] == bits[5] == 0
                           and all(bits[i] == bits[3+j] for i, j in edges)
                           for bits in product((0, 1), repeat=6))
        assert by_invariant == by_component == by_partition
        count += 1
    for n in range(1, 5):
        # Full upward sets on a hidden-bit cube and every positive certificate.
        points = range(1 << n)
        for table in range(1 << len(points)):
            yes = [u for u in points if table >> u & 1]
            if any(not (table >> (x | (1 << j)) & 1) for x in yes for j in range(n)):
                continue
            minimal = [x for x in yes if not any(y != x and y & x == y for y in yes)]
            assert all(any(y & x == y for y in minimal) for x in yes)
            for x in minimal:
                assert not any((x & (1 << j)) and table >> (x ^ (1 << j)) & 1
                               for j in range(n))
            if yes == [pow(2, n)-1]:
                assert len([i for i in range(n) if minimal[0] >> i & 1]) == n
    assert count == 512 and len(relations) == 64
    return count, len(relations)


# FO path carrier. A word value stores the previous value and the set
# of positions with ordered prefix/suffix values, independently of the graph.
@cache
def word(w, r):
    if r == 0:
        return ()
    return (word(w, r-1),
            frozenset((word(w[:j], r-1), a, word(w[j+1:], r-1))
                      for j, a in enumerate(w)))


@cache
def times(p, q):
    if p == ():
        assert q == ()
        return ()
    x, a = p
    y, b = q
    return (times(x, y), frozenset((u, c, times(v, y)) for u, c, v in a)
            | frozenset((times(x, u), c, v) for u, c, v in b))


def pair(l, r):
    return (frozenset((l, r)), l == r)


def carrier(g, levels):
    n = len(g)
    h = [0]*n
    for r in range(levels):
        e = word((), r)
        root = [{(e, a, pair(h[l], h[t]))} for _, a, l, t in g]
        obs = [s.copy() for s in root]
        while True:
            enlarged = [s.copy() for s in root]
            for i, (_, a, l, t) in enumerate(g):
                for j, sibling in ((t, l), (l, t)):
                    m = word(((a, h[sibling]),), r)
                    enlarged[i].update((times(m, u), c, p) for u, c, p in obs[j])
            if obs == enlarged:
                break
            assert all(x <= y for x, y in zip(obs, enlarged))
            obs = enlarged
        # Direct search in the product of graph states with prefix values.
        for i in range(n):
            stack, done, want = [(i, e)], set(), set()
            while stack:
                j, w = stack.pop()
                if (j, w) in done:
                    continue
                done.add((j, w))
                _, a, l, t = g[j]
                want.add((w, a, pair(h[l], h[t])))
                for v, sib in ((t, l), (l, t)):
                    stack.append((v, times(w, word(((a, h[sib]),), r))))
            assert want == obs[i]
        h = [(v, frozenset(s)) for v, s in zip(h, obs)]
    return h


def check_carrier():
    testwords = [w for n in range(5) for w in product(range(2), repeat=n)]
    for r in range(4):
        for x, y in product(testwords, repeat=2):
            assert times(word(x, r), word(y, r)) == word(x+y, r)
        for x in testwords[:7]:
            m = 1 << r
            assert word(x*m, r) == word(x*(m+1), r)
    # Compare the word quotient to the ordinary back-and-forth game.
    @cache
    def symmetric(u, v, left, right, r):
        if any(u[i] != v[j] for i, j in zip(left, right)):
            return False
        if any((i < j) != (k < l) for i, k in zip(left, right)
               for j, l in zip(left, right)):
            return False
        if not r:
            return True
        return (all(any(symmetric(u, v, left+(i,), right+(j,), r-1)
                        for j in range(len(v))) for i in range(len(u)))
                and all(any(symmetric(u, v, left+(i,), right+(j,), r-1)
                            for i in range(len(u))) for j in range(len(v))))
    for i in range(4):
        for u, v in product(testwords[:15], repeat=2):
            assert (word(u, i) == word(v, i)) == symmetric(u, v, (), (), i)
    symmetric.cache_clear()
    rows = list(product([Z], range(2), range(2), range(2)))
    for g in product(rows, repeat=2):
        # Keep the full depth-three run for the small product alphabets.
        depth = 3 if g[0][1] == g[1][1] or all(l == v for _, _, l, v in g) else 2
        h = carrier(g, depth)
        assert carrier([(t, a, r, l) for t, a, l, r in g], depth) == h
        word.cache_clear()
        times.cache_clear()
    # The local equation alone has a spurious solution on a constant tree.
    assert [u for u in range(4) if u == (1 | u)] == [1, 3]
    word.cache_clear()
    times.cache_clear()
    return pow(len(rows), 2)


def cycle_from(nodes, edges):
    # Eliminate sinks until only vertices from which a cycle is reachable remain.
    alive = set(nodes)
    while alive:
        new = {v for v in alive if any(u in alive for u in edges[v])}
        if new == alive:
            return True
        alive = new
    return False


def check_pointers():
    cases = 0
    for arrows in product(range(2), repeat=4):
        # Both nodes may be initial. Two claims per node with one deterministic
        # pointer per claim, or termination (-1).
        for ptr in product(range(-1, 4), repeat=4):
            edges = {}
            for v in range(4):
                p = ptr[v]
                edges[v] = () if p < 0 else (2*arrows[2*(v//2)+p//2] + p % 2,)
            bad = cycle_from(range(4), edges)
            pending_nodes = [(0, 0), (1, 0)]
            graph = {}
            while pending_nodes:
                v, mask = pending_nodes.pop()
                if (v, mask) in graph:
                    continue
                sides = [0, 0]
                for i in range(2):
                    p = ptr[2*v+i]
                    if (mask or 3) & (1 << i) and p >= 0:
                        sides[p//2] |= 1 << (p % 2)
                dest = tuple((arrows[2*v+d], sides[d]) for d in range(2))
                graph[(v, mask)] = dest
                pending_nodes.extend(dest)
            assert bad == cycle_from([x for x in graph if x[1]], graph)
            cases += 1
    # All short lassos with an arbitrary prefix discarded. Check the
    # priority convention including reset boundaries at different phases.
    for n in range(1, 5):
        for ps in product(range(4), repeat=n):
            for resets in product((0, 1), repeat=n):
                max_seen, output = 0, []
                for x, done in zip(ps*3, resets*3):
                    max_seen = max(max_seen, x+2)
                    output.append(max_seen if done else 1)
                    if done:
                        max_seen = 0
                assert (max(output[-n:]) % 2 == 0) == (any(resets) and max(ps) % 2 == 0)
    return cases


def check_refinement():
    # Exhaust all 2-socket specifications closed under refinements.
    # Bit masks 1,2 are fixed signs and 3 is the unknown sign.
    signs = list(product((1, 2, 3), repeat=2))
    def subset(x, y):
        return all(a & b == a for a, b in zip(x, y))
    def descendants(x):
        return {z for z in signs if subset(z, x)}
    fam = []
    for mask in range(1 << len(signs)):
        s = {w for j, w in enumerate(signs) if mask >> j & 1}
        if all(descendants(w) <= s for w in s):
            fam.append(s)
    # Replace each unknown independently by any nonempty set of allowed
    # signs, including overlap. Test all positive certificates of width 0..2.
    def certs(w, width):
        return {tuple(w[i] if i in js else 0 for i in range(2))
                for n in range(width+1) for js in combinations(range(2), n)}
    def supports(u, cert):
        return all(a == 0 or bool(a & b) for a, b in zip(cert, u))
    count = 0
    for width in range(3):
        for pos, neg in product(fam, repeat=2):
            canonical_neg = [w for w in neg if 3 not in w]
            canonical_pos = [w for w in pos if 3 not in w]
            safe = {c for w in canonical_pos for c in certs(w, width)
                    if not any(supports(z, c) for z in canonical_neg)}
            ok = all(any(supports(w, c) for c in safe) for w in canonical_pos)
            for w in neg:
                for allow in descendants(w):
                    assert not any(supports(allow, c) for c in safe)
            if ok:
                for w in pos:
                    for allow in descendants(w):
                        assert any(supports(allow, c) for c in safe)
            count += 1
    return count


def check_depth():
    # Unary segments of a marked binary trie. Distinguished vertices
    # are marks and forks. Reconstruct the embedded shortened addresses.
    tested = 0
    paths = ["".join(bits) for j in range(5) for bits in product("01", repeat=j)]
    paths += [p*23 for p in ("0", "01", "100", "1110")]
    for size in (1, 2, 3):
        for marks in combinations(paths, size):
            nodes = {w[:j] for w in marks for j in range(len(w)+1)}
            forks = {w for w in nodes if w+"0" in nodes and w+"1" in nodes}
            special = set(marks) | forks
            assert len(special) <= 2*size-1
            for period, r in ((2, 2), (3, 1), (4, 3)):
                def shorten(w):
                    keep = ""
                    start = 0
                    for end in [j for j in range(len(w)+1) if w[:j] in special]:
                        q, rem = divmod(end-start, period)
                        qnew = min(q, pow(2, r)-1)
                        assert line_type(q, r) == line_type(qnew, r)
                        keep += w[start:start+qnew*period+rem]+w[end:end+1]
                        start = end+1
                    return keep
                reduced = tuple(shorten(w) for w in marks)
                assert all(len(y) < size*period*(1 << r) and
                           (len(x)-len(y)) % period == 0 for x, y in zip(marks, reduced))
                for j, h in product(range(size), repeat=2):
                    u, v = marks[j], marks[h]
                    x, y = reduced[j], reduced[h]
                    assert u.startswith(v) == x.startswith(y)
                    if not u.startswith(v) and not v.startswith(u):
                        a = next(i for i in range(min(len(u), len(v))) if u[i] != v[i])
                        b = next(i for i in range(min(len(x), len(y))) if x[i] != y[i])
                        assert (a-b) % period == 0
                tested += 1
    # Unique-header graph successor obstruction. J is terminal (1),
    # C is 0, and -1 stands for absence of a unique header successor.
    for n in range(1, 5):
        for tags in product((0, 1), repeat=n):
            for nxt in product(range(-1, n), repeat=n):
                for start in range(n):
                    v = start
                    for _ in range(n):
                        if v == -1 or tags[v]:
                            break
                        v = nxt[v]
                    else:
                        assert v == -1 or tags[v] == 0
        tags = (0,)*n + (1,)
        nxt = tuple(range(1, n+1)) + (-1,)
        v = 0
        for _ in range(n):
            assert tags[v] == 0
            v = nxt[v]
        assert tags[v] == 1
    # Rank accounting for the two-level construction.
    f = 0
    for r in range(100):
        assert f == r*(r-1)//2 + 4*r
        assert f+r+4 >= 1+max(r+max(2, f+1), 2+max(1, f))
        f += r+4
    return tested



# A run graph vertex is (state, letter, child0, child1).
def menu_bound(d):
    return d if d < 2 else 3*(1 << (d-2))-1


def stem_bound(d, r):
    return (2*r-1)*d if r else 1


def accepts_graph(g, pr, root=0):
    # An odd maximum on a returning walk, tested by transitive closure.
    live = reach(g)[root]
    for i in live:
        p = pr[g[i][0]]
        if p % 2:
            done, pending_nodes = set(), list(g[i][2:])
            while pending_nodes:
                j = pending_nodes.pop()
                if j == i:
                    return False
                if j not in done and pr[g[j][0]] <= p:
                    done.add(j)
                    pending_nodes.extend(g[j][2:])
    return True


def parity_via_lassos(g, pr, root=0):
    def visit(v, stack):
        if v in stack:
            return max(pr[g[u][0]] for u in stack[stack.index(v):]) % 2 == 0
        return all(visit(w, stack+(v,)) for w in g[v][2:])
    # Start separately at every reachable vertex to cover cycles which
    # could revisit a point on the entry path before the final turn.
    return all(visit(v, ()) for v in reach(g)[root])


def check_rabin():
    from itertools import permutations
    count = 0
    for n in range(1, 5):
        for perm in permutations(range(n)):
            for k in range(1, 5):
                for block in product(range(n), repeat=k):
                    # The initial ordering represents an arbitrary finite past.
                    rec = list(perm)
                    top = set(block)
                    for repeat in (0, 1):
                        events = []
                        for v in block:
                            i = rec.index(v)+1
                            rec.remove(v)
                            rec.insert(0, v)
                            events.append((i, set(rec[:i])))
                        if repeat == 0:
                            after = rec[:]
                    assert rec == after and max(i for i, _ in events) == len(top)
                    assert all(s == top for i, s in events if i == len(top))
                    for reject, require in product(range(n), repeat=2):
                        val = max(2*i-int(reject in s or require not in s)
                                  for i, s in events)
                        assert (val % 2 == 0) == (reject not in top and require in top)
                    count += 1
    return count


@cache
def forest_size(forest):
    return sum(1+forest_size(children) for _, children in forest)


def induced_forest(data):
    # Canonical unordered forest on the SELECTED vertices, independent of
    # the automaton. data maps ambient addresses to letters.
    children = {x: [] for x in data}
    children[None] = []
    for x in data:
        y = next((x[:i] for i in range(len(x)-1, -1, -1) if x[:i] in data), None)
        children[y].append(x)

    def forest(v):
        return tuple(sorted((data[w], forest(w)) for w in children[v]))
    return forest(None)


def ages(g, h, audit=False, levels=None):
    # Least solution for ALL patterns in an infinite graph unfolding.
    # In the two cases either omit the graph root or include it.
    now = [{()} for _ in g]
    rounds = 0
    while True:
        rounds += 1
        nxt = []
        for _, a, l, r in g:
            row = set()
            right = [[] for _ in range(h+1)]
            for y in now[r]:
                right[forest_size(y)].append(y)
            for x in now[l]:
                left = forest_size(x)
                for k in range(h-left+1):
                    for y in right[k]:
                        joined = tuple(sorted(x+y))
                        row.add(joined)
                        if left+k < h:
                            row.add(((a, joined),))
            nxt.append(row)
        if audit:
            for old, new in zip(now, nxt):
                assert old <= new
                assert all(rounds <= len(g)*forest_size(f) for f in new-old)
        if levels == rounds or nxt == now:
            return nxt
        now = nxt


def explicit_prefix(g, height, root=0):
    t = {}
    stack = [('', root)]
    while stack:
        x, v = stack.pop()
        if len(x) < height:
            t[x] = g[v][1]
            for i in (0, 1):
                stack.append((x+str(i), g[v][2+i]))
    return t


def reduce_run(g, pr, root, h, E, cone, stats):
    # Lemma 6 for a finite presentation and a fixed pattern bound h.
    # Try positional choices, retaining only reachable state vertices.
    q = g[root][0]
    u = min((v for v in cone[root] if g[v][0] == q), key=lambda v: len(E[v]))
    pool = sorted(cone[u])
    d = len({g[v][0] for v in cone[root]})
    smaller = {g[v][0]: v for v in pool if E[v] < E[u]}
    core = {g[v][0] for v in pool} - smaller.keys()
    assert q in core and all(E[v] == E[u] for v in pool if g[v][0] in core)
    states = [q] + sorted(core-{q})
    opts = [[v for v in pool if g[v][0] == s] for s in states]
    if any(len(o) > 1 for o in opts):
        stats[0] += 1
    exits = {}
    for v in pool:
        if g[v][0] not in core:
            continue
        for w in g[v][2:]:
            if g[w][0] in core or w in exits:
                continue
            z = w if E[w] < E[u] else smaller[g[w][0]]
            assert E[z] < E[u] and E[z] <= E[w] and g[z][0] == g[w][0]
            assert not core.intersection(g[t][0] for t in cone[z])
            exits[w] = reduce_run(g, pr, z, h, E, cone, stats)
            assert len(exits[w]) <= menu_bound(d-len(core))
            stats[1] += 1
    for reps in product(*opts):
        chosen = dict(zip(states, reps))
        live = [q]
        for s in live:
            for w in g[chosen[s]][2:]:
                if g[w][0] in core and g[w][0] not in live:
                    live.append(g[w][0])
        candidate = [None]*len(live)
        for i, s in enumerate(live):
            v = chosen[s]
            sons = []
            for w in g[v][2:]:
                if g[w][0] in core:
                    sons.append(live.index(g[w][0]))
                elif d == 2 and len(core) == 1 and sons and sons[0] != 0:
                    # Both exits can use the first constant unfolding.
                    assert len(exits[w]) == 1 and candidate[sons[0]][0] == g[w][0]
                    sons.append(sons[0])
                else:
                    offset = len(candidate)
                    sons.append(offset)
                    candidate.extend((t, a, l+offset, r+offset) for t, a, l, r in exits[w])
            candidate[i] = g[v][:2]+tuple(sons)
        assert len(candidate) <= menu_bound(d)
        if parity_via_lassos(candidate, pr):
            return tuple(candidate)
        stats[2] += 1
    raise AssertionError('no positional strategy for an accepting presentation')


def check_sharp_bounds():
    for d in range(1, 33):
        for k in range(1, d+1):
            if (d, k) != (2, 1):
                assert (k+1)*(menu_bound(d-k)+1) <= menu_bound(d)+1
    # In the two-state exception the actual children have disjoint alphabets.
    split = ((0, 0, 1, 2), (1, 1, 1, 1), (1, 2, 2, 2))
    E = ages(split, 4, True)
    tiny = reduce_run(split, (1, 0), 0, 4, E, reach(split), [0]*3)
    assert len(tiny) == 2 and tiny[0][2:] == (1, 1)
    assert ages(tiny, 4, True)[0] <= E[0]
    # An exit can have the whole root pattern set even when its state
    # also occurs in a smaller cone elsewhere. Only the latter is used.
    reroute = ((0, 0, 1, 2), (1, 0, 1, 2), (1, 1, 2, 2))
    E = ages(reroute, 4, True)
    assert E[0] == E[1] and E[2] < E[0]
    tiny = reduce_run(reroute, (1, 0), 0, 4, E, reach(reroute), [0]*3)
    assert tiny == ((0, 0, 1, 1), (1, 1, 1, 1))
    assert ages(tiny, 4, True)[0] <= E[0]
    # Level alphabets in the lower bound. In the last level the letter
    # records the parent. Earlier letters are unique in the entire tree.
    for d in range(2, 6):
        count = 2**(d-1)-1
        g = []
        for i in range(count):
            layer = (i+1).bit_length()-1
            if layer == d-2:
                j = count+i-(2**(d-2)-1)
                g.append((layer, i, j, j))
            else:
                g.append((layer, i, 2*i+1, 2*i+2))
        for i in range(count, count+2**(d-2)):
            g.append((d-1, i, i, i))
        E = ages(g, 2, True)
        assert len(g) == menu_bound(d)
        assert len(reduce_run(g, (0,)*d, 0, 2, E, reach(g), [0]*3)) == len(g)
        for i in range(count):
            assert ((i, ()), (i, ())) not in E[0]
            assert ((i, ((i, ()),)),) not in E[0]
            if g[i][0] == d-2:
                options = [j for j in range(count, len(g)) if ((i, ((j, ()),)),) in E[0]]
                assert options == [g[i][2]]
    # The b-th red point along a chain occurs at level bG.
    for size, b in product(range(1, 5), range(1, 5)):
        g = [(0, int(i+1 == size), (i+1) % size, (i+1) % size) for i in range(size)]
        chain = ()
        for _ in range(b):
            chain = ((1, chain),)
        assert chain in ages(g, b, True, levels=b*size)[0]
        if b*size > 1:
            assert chain not in ages(g, b, True, levels=b*size-1)[0]


@lru_cache(maxsize=4096)
def untyped_age_root(shape, h):
    return ages(tuple((0,)+row for row in shape), h)[0]


def check_menu():
    check_sharp_bounds()
    count = 0
    stats = [0, 0, 0]
    for n in (1, 2, 3):
        for edges in product(range(n), repeat=2*n):
            for letters in product(range(2), repeat=n):
                raw = tuple((0, a, *edges[2*i:2*i+2]) for i, a in enumerate(letters))
                cone = reach(raw)
                if len(cone[0]) != n:
                    continue
                h = 3
                E = ages(raw, h, True)
                if n <= 2:
                    # Direct enumeration on four full levels.
                    data = explicit_prefix(raw, 4)
                    direct_set = {induced_forest({x: data[x] for x in z})
                                  for j in range(h+1) for z in combinations(data, j)}
                    assert direct_set <= E[0]
                    assert direct_set == ages(raw, h, levels=4)[0]
                for qs in product(range(2), repeat=n-1):
                    g = tuple((q,)+row[1:] for q, row in zip((0,)+qs, raw))
                    moves = {(q, a, g[l][0], g[r][0]) for q, a, l, r in g}
                    for pr in ((0, 0), (0, 1), (1, 2), (2, 1), (1, 1)):
                        win = accepts_graph(g, pr)
                        assert win == parity_via_lassos(g, pr)
                        if not win:
                            continue
                        reduced = reduce_run(g, pr, 0, h, E, cone, stats)
                        assert len(reduced) <= menu_bound(len(set((0,)+qs)))
                        assert reduced[0][0] == 0 and accepts_graph(reduced, pr)
                        assert all((q, a, reduced[l][0], reduced[r][0]) in moves
                                   for q, a, l, r in reduced)
                        assert untyped_age_root(tuple(row[1:] for row in reduced), h) <= E[0]
                        count += 1
    assert all(stats)
    untyped_age_root.cache_clear()
    forest_size.cache_clear()
    return count, tuple(stats)



def check_stems():
    def at(g, x):
        v = 0
        for i in x:
            v = g[v][int(i)+2]
        return g[v]
    cases = 0
    paths = [''.join(w) for n in range(4) for w in product('01', repeat=n)]
    paths += [w*12 for w in ('0', '10', '001', '1101')]
    compressed = 0
    for d in (1, 2, 3, 4):
        g = tuple((v % d, v, (v+1) % (d+2), (v*2+1) % (d+2)) for v in range(d+2))
        for k in range(4):
            for marks in combinations(paths, k):
                nodes = {''} | {w[:i] for w in marks for i in range(len(w)+1)}
                special = set(marks or ('',)) | {w for w in nodes
                                               if w+'0' in nodes and w+'1' in nodes}
                assert len(special) <= max(1, 2*k-1)
                embed = {}

                def build(old, new):
                    if old not in special:
                        by_state = {}
                        pos = old
                        while pos not in special:
                            by_state[at(g, pos)[0]] = pos
                            pos = next(pos+i for i in '01' if pos+i in nodes)
                        # A special endpoint can also replace a repeated state.
                        by_state[at(g, pos)[0]] = pos
                        old = by_state[at(g, old)[0]]
                    embed[new] = old
                    for bit in '01':
                        if old+bit in nodes:
                            build(old+bit, new+bit)
                build('', '')
                compressed += int(len(embed) < len(nodes))
                assert set(marks) <= set(embed.values())
                assert at(g, embed[''])[0] == at(g, '')[0]
                assert len(embed) <= stem_bound(d, k)
                tails = {}
                for x, y in embed.items():
                    for i in '01':
                        if x+i in embed:
                            assert embed[x+i].startswith(y+i)
                            assert at(g, embed[x+i])[0] == at(g, y+i)[0]
                        else:
                            tails[x+i] = y+i
                assert len(tails) == len(embed)+1
                # Move a whole displayed diagram back, including off-stem nodes.
                mapping = dict(embed)
                for x, y in tails.items():
                    for z in ('', '0', '1'):
                        mapping[x+z] = y+z
                # Prefix reflection follows by checking the two immediate
                # mapped branches at every internal node, with distinct images.
                assert len(set(mapping.values())) == len(mapping)
                for x in mapping:
                    if x:
                        assert mapping[x].startswith(mapping[x[:-1]]+x[-1])
                cases += 1
    assert compressed > 0
    for d in range(1, 9):
        for c in range(16):
            j = stem_bound(d, c)
            b = j+(j+1)*(pow(2, c+1)-1)
            assert b >= c and b == j+sum((j+1)*pow(2, i) for i in range(c+1))
            assert all(stem_bound(d, r) <= j for r in range(c+1))
            assert (c+1)*menu_bound(d) >= c+1
    return cases, compressed


def subsets_upto_two(xs):
    for i in range(3):
        yield from (frozenset(x) for x in combinations(sorted(xs), i))


def full_shapes(domain):
    # Every full nonempty finite D has odd size. Recover its induced edges.
    for k in range(1, len(domain)+1, 2):
        for ds in combinations(domain, k):
            children = {x: [] for x in ds}
            roots = []
            for x in ds:
                ancestor = next((x[:i] for i in range(len(x)-1, -1, -1)
                                 if x[:i] in children), None)
                if ancestor is None:
                    roots.append(x)
                else:
                    children[ancestor].append(x)
            if len(roots) == 1 and all(len(row) in (0, 2) for row in children.values()):
                yield roots[0], children


def check_certificates():
    # Complete deterministic presentations of the negative run, plus
    # arbitrary embeddings of finite prefixes in small positive boards.
    # Both methods treat a mark as a stem position, never a tail position.
    cases = skipped = swapped = successes = 0
    domain = tuple(''.join(x) for i in range(4) for x in product('01', repeat=i))
    all_shapes = list(full_shapes(domain))
    for steps in [((0, 1), (0, 0)), ((1, 0), (1, 1)), ((0, 0), (1, 1)),
                  ((1, 1), (1, 0)), ((1, 0), (0, 1))]:
        g = tuple((q, q, *pair0) for q, pair0 in enumerate(steps))
        n = explicit_prefix(g, 4)
        expected = []
        unmarked = set()
        for c in range(3):
            # Independently generate the shortest displayed negative tree
            # for each placement Y of marks. Use EXACTLY c+1 tail levels.
            hist = set()
            possible_y = {v for v in n if len(v)+c+1 < 4}
            for Y in subsets_upto_two(possible_y):
                stem = {''} | {x[:i] for x in Y for i in range(len(x)+1)}
                tails = {x+i for x in stem for i in '01'}-stem
                part = stem | {z for z in n if any(
                    z.startswith(x) and len(z)-len(x) <= c for x in tails)}
                assert len(part) == len(stem)+(len(stem)+1)*(pow(2, c+1)-1)
                hist.add(induced_forest({v: (n[v], v in Y) for v in part}))
                unmarked.add(induced_forest({v: n[v] for v in part}))
            expected.append(hist)
        boards = [n, {v: n[v.translate(str.maketrans("01", "10"))] for v in n},
                  {v: len(v) % 2 for v in n}, {v: int(v.endswith('1')) for v in n},
                  {v: 0 for v in n}, {v: int('0' in v) for v in n}]
        for p in boards:
            found = [set() for _ in expected]
            by_templates = [set() for _ in expected]
            for root, children in all_shapes:
                # Compare canonical diagram lookup with a local check that
                # knows nothing about the abstract placements or tail cuts.
                if p[root] != 0 or not children[root]:
                    continue
                # Ignore impossible underlying shapes before trying the
                # independent placements of the marks.
                if induced_forest({v: p[v] for v in children}) in unmarked:
                    for X in subsets_upto_two(children):
                        f = induced_forest({v: (p[v], v in X) for v in children})
                        for c in range(3):
                            if f in expected[c]:
                                by_templates[c].add(X)
                inner = [v for v, sons in children.items() if sons]
                if any(sorted(p[w] for w in children[v]) != sorted(steps[p[v]])
                       for v in inner):
                    continue
                leaves = set(children)-set(inner)
                swapped += int(any(tuple(p[w] for w in children[v]) != steps[p[v]]
                                   for v in inner))
                skipped += int(any(len(w) > len(v)+1 for v in inner for w in children[v]))
                for mask in range(1, 1 << len(inner)):
                    S = {v for i, v in enumerate(inner) if mask >> i & 1}
                    if root not in S or any(x.startswith(y) and y not in S
                                            for x in S for y in children):
                        continue
                    shortest = min(sum(x.startswith(y) and y not in S
                                       for y in children) for x in leaves)
                    for c in range(min(3, shortest)):
                        found[c].update(subsets_upto_two(S))
            assert found == by_templates
            assert found[2] <= found[1] <= found[0]
            for X in subsets_upto_two(p):
                for c in range(3):
                    assert (X in found[c]) == (X in by_templates[c])
                    successes += int(X in found[c])
                    cases += 1
    assert min(skipped, swapped, successes) > 0 and successes < cases
    return cases, successes, skipped, swapped


def binary_diagrams(n):
    # Equality classes in order of first occurrence, with one parent
    # per class or -1 for a root. Realize siblings at incomparable addresses.
    def partitions(xs=(), k=0):
        if len(xs) == n:
            yield xs, k
        else:
            for x in range(k+1):
                yield from partitions(xs+(x,), max(k, x+1))

    seen = set()
    for xs, k in partitions():
        for parents in product(range(-1, k), repeat=k):
            addresses = {}
            for _ in range(k):
                for x, p in enumerate(parents):
                    if p == -1 or p in addresses:
                        addresses[x] = addresses.get(p, '') + '1'*x + '0'
            if len(addresses) < k:
                continue  # Some parent chain never reaches a root.
            for colours in product((0, 1), repeat=k):
                t = tree((addresses[x] for x in range(k)), colours)
                a = diagram(t, xs)
                assert a not in seen
                seen.add(a)
    return seen


def check_quantifiers():
    # Check the diagram count and compare single-test synthesis to matrices.
    for i, expected in enumerate((1, 2, 14, 166, 2854)):
        assert len(binary_diagrams(i)) == expected
    ts = [tree(('', '0', '1'), bits) for bits in product((0, 1), repeat=3)]
    atoms = sorted({diagram(t, (x, y)) for t in ts for x in range(3) for y in range(3)})
    assert set(atoms) == binary_diagrams(2)
    idx = {a: i for i, a in enumerate(atoms)}
    # Complete sets of possible second answers per choice of first witness.
    rows = [{sum(1 << i for i in {idx[diagram(t, (x, y))] for y in range(3)})
             for x in range(3)} for t in ts]
    truth = {sum((1 << i) for i, rs in enumerate(rows)
                 if any(r & ~matrix == 0 for r in rs)) for matrix in range(1 << len(atoms))}
    assert 0 in truth
    unions = {0}
    for t in truth:
        unions |= {s | t for s in unions}
    # A finite union admits one safe disjunct for each positive example.
    count = 0
    for neg in range(256):
        safe = {m for m in truth if not m & neg}
        covered = {i for i, rs in enumerate(rows)
                   if any(not any(s & ~r == 0 for j, other in enumerate(rows)
                                  if neg >> j & 1 for s in other) for r in rs)}
        assert covered == {i for i in range(8) if any(m >> i & 1 for m in safe)}
        for pos in range(256):
            test = all(i in covered for i in range(8) if pos >> i & 1)
            assert test == any(not m & neg and not pos & ~m for m in unions)
            count += 1
    # Reuse the first existential witness as the pivot. Every code must
    # still be realizable for each fixed value of that witness.
    for length in range(4):
        bits = (max(1, length)-1).bit_length()
        codes = [{sum((a == x) << i for i, a in enumerate(word))
                  for word in product((0, 1), repeat=bits)} for x in (0, 1)]
        assert all(row == set(range(1 << bits)) for row in codes)
        for matrices in product(range(16), repeat=length):
            union = any(m & 3 == 3 or m & 12 == 12 for m in matrices)
            selected = any(all(j < length and matrices[j] >> (2*x+y) & 1
                               for y in (0, 1)) for x in (0, 1) for j in codes[x])
            assert selected == union
    # Taking one tuple for all negatives differs at a fixed width from
    # refuting each negative by some tuple. Use two monochrome singletons.
    p = (('', 0), ('1', 1))
    ns = [(('', a),) for a in (0, 1)]
    assert all(not direct(p, t, 2, 1) for t in ns)
    assert all(any(diagram(p, (x, x)) == diagram(t, (0, 0)) for t in ns)
               for x in range(2))
    return count



def check_mixing():
    # All partial three-input binary tables. Non-total domains model
    # incompatible combinations of individually allowed child profiles.
    inputs = tuple(product((0, 1), repeat=3))
    tested = partial = 0
    for table in product((-1, 0, 1), repeat=8):
        rows = [tuple(x for x, y in zip(inputs, table) if y == s) for s in (0, 1)]
        if not all({x[j] for x in row} == {0, 1} for row in rows for j in range(3)):
            continue
        partial += int(-1 in table)
        # Two terminal address classes, with four possible observed pairs.
        # Three different classifiers, including a singleton address class.
        for delta in (((0, 0, 1), (1, 1, 0)), ((0, 1, 1), (1, 1, 1)),
                      ((1, 1, 0), (0, 1, 0))):
            effects = [[{1 << (2*w+s)} for s in (0, 1)] for w in (0, 1)]
            # D=5 for one sort, two word classes and two elements.
            for _ in range(5):
                prior = effects
                effects = [[set() for _ in range(2)] for _ in range(2)]
                for w, row in enumerate(delta):
                    for s, opts in enumerate(rows):
                        for assignment in opts:
                            for x, y, z in product(*(prior[a][t]
                                                    for a, t in zip(row, assignment))):
                                effects[w][s].add(x | y | z)
            for left, right in effects:
                union = left | right
                maximal = {x for x in union if not any(x != y and x | y == y
                                                       for y in union)}
                assert maximal and maximal <= left & right
        tested += 1
    assert partial and tested > partial
    # For each possible reservation trie, find a whole non-branching layer.
    for depth in range(1, 5):
        words = list(product(range(2), repeat=depth))
        for size in range(depth+1):
            for reserved in combinations(words, size):
                branching = {w[:i] for w in reserved for i in range(depth)
                             if any(t[:i] == w[:i] and t[i] != w[i] for t in reserved)}
                assert len(branching) <= max(0, size-1)
                assert set(range(depth))-{len(x) for x in branching}
    return tested, partial


def check_profile_examples():
    # The search automaton has a successful choice exactly when a
    # reachable one occurs on a cycle. Compare a fixed point with explicit cycles.
    count = 0
    for arrows in product((0, 1), repeat=4):
        for letters in product((0, 1), repeat=2):
            g = tuple((0, a, arrows[2*i], arrows[2*i+1]) for i, a in enumerate(letters))
            cone = reach(g)
            for t in range(2):
                by_cycle = any(letters[w] and any(w in cone[u] for u in g[w][2:])
                               for w in cone[t])
                live = {0, 1}
                while True:
                    useful = {v for v in range(2)
                              if any(letters[w] and (set(g[w][2:]) & live) for w in cone[v])}
                    if useful == live:
                        break
                    live = useful
                assert (t in live) == by_cycle
                count += 1
    # In the recurrent-branch example a branch either misses the holes
    # or enters exactly one. Test the mixing and cycle obstructions.
    for m in range(1, 6):
        for const in (0, 1):
            for active in product((0, 1), repeat=m):
                out = {x: int(const or any(a*b for a, b in zip(active, x)))
                       for x in product((0, 1), repeat=m)}
                if len(set(out.values())) == 2:
                    j = active.index(1)
                    assert not any(x[j] and y == 0 for x, y in out.items())
                if m == 1:
                    assert all(out[(out[x],)] == out[x] for x in out)
    # Truth table for a counting run and the all-unmarked absorbing state.
    for i, j, a in product(range(6), range(6), (0, 1)):
        state = lambda n: {n % 2} | ({2} if n == 0 else set())
        offered = {x ^ y ^ a for x in state(i) for y in state(j) if max(x, y) < 2}
        if 2 in state(i) & state(j) and not a:
            offered |= {0, 2}
        assert offered == state(i+j+a)
    # Existential alternating path via actual fork choices.
    for n in range(13):
        ans = any(w and w[0] == w[-1] == 0 and all(a != b for a, b in zip(w, w[1:]))
                  for w in product((0, 1), repeat=n))
        assert ans == (n % 2 == 1)
    # Finite unary prefix coding, including zero-length fields.
    for k in range(5):
        ws = tuple(product(range(3), repeat=k))
        for y in ws:
            bitword = ''.join('0'*v+'1' for v in y)
            ends = [j for j, v in enumerate(bitword) if v == '1']
            for i, j in enumerate(ends):
                assert tuple(map(len, bitword[:j+1].split('1')[:-1])) == y[:i+1]
            for z in ws:
                val = ''.join('0'*v+'1' for v in z)
                assert bitword.startswith(val) == (y == z)
    return count


def check_joint_signs():
    for c in range(1, 10):
        for n in range(c+1):
            for k in range(n+1):
                row = 'M'*k+'U'*(n-k)+'0'*(c-n)
                exhausted = row[0] == '0' or 'M0' in row or row[-1] == 'M'
                assert exhausted == (n == k) and exhausted == ('U' not in row)
    # The canonical control columns realize the three reply sets. For
    # each target sign both diagonal upper variants are available.
    source = ({0}, {1}, {0, 2})
    target = (({0},), ({1},), ({0, 2}, {1, 3}))
    R = ({0, 2}, {1, 2}, {2})
    assert all((j in R[i]) == any(source[i] <= z for z in target[j])
               for i, j in product(range(3), repeat=2))
    pairs = tuple(product(range(3), repeat=2))
    # No closure on either family. Compare forbidden canonical comparisons
    # to actual safe intersections of the three tests and their finite unions.
    replies = [sum(1 << j for j, y in enumerate(pairs)
                   if all(any(source[a] <= t for t in target[b]) for a, b in zip(x, y)))
               for x in pairs]
    basic = {sum(1 << j for j, y in enumerate(pairs)
                 if y[0] in R[x[0]] and y[1] in R[x[1]]) for x in pairs}
    ncase = 0
    for neg in range(512):
        allowed = 0
        for mask in basic:
            if not neg & mask:
                allowed |= mask
        bad = sum(1 << i for i, ans in enumerate(replies) if neg & ans)
        for pos in range(512):
            assert (pos & bad == 0) == (pos & ~allowed == 0)
            ncase += 1
    return ncase


def check_tracks():
    # A complete height-two tree of block indices. All first projections
    # of size at most two. Compare pattern lookup to the direct two-move
    # residual game on bare indices with positive constraints at first touches.
    A = ('', '0', '1', '00', '01', '10', '11')
    t = tree(A, (0,)*7)
    pat = [[] for _ in range(128)]
    opt = [[] for _ in range(128)]
    for i in (1, 2):
        for xs in combinations(range(7), i):
            # Include root and actual meets. Exact gaps are encoded by depths.
            closed = {''} | {A[x] for x in xs}
            for x in xs:
                for y in xs:
                    closed.add(next(A[x][:j] for j in range(len(A[x]), -1, -1)
                                    if A[y].startswith(A[x][:j])))
            assert len(closed) <= 2*i+1
            reps = []
            for ys in product(range(7), repeat=i):
                if diagram(t, xs) != diagram(t, ys):
                    continue
                if record(t, xs, 2, 1) == record(t, ys, 2, 1):
                    reps.append(ys)
            for value in range(128):
                sig = induced_forest({w: (len(w), w in {A[x] for x in xs},
                                          int(w in {A[x] for x in xs} and
                                              (value >> A.index(w)) & 1))
                                      for w in closed})
                pat[value].append(sig)
                opt[value].append({sum(1 << y for x, y in zip(xs, ys) if value >> x & 1)
                                   for ys in reps})
    # Compute the downset of patterns at the target. Untouched closure
    # positions are tagged separately and never demand a positive bit.
    smaller = []
    for target in range(128):
        smaller.append(set().union(*(set(pat[m]) for m in range(128) if not m & ~target)))
    count = 0
    for x, y in product(range(128), repeat=2):
        direct_reply = all(any(m & ~y == 0 for m in possible) for possible in opt[x])
        assert direct_reply == (set(pat[x]) <= smaller[y])
        count += 1
    for r in range(6):
        for a in range(67):
            assert line_type(a, r) == line_type(min(a, pow(2, r)), r)
    record.cache_clear()
    return count



def check_unfolded_certificates():
    # True infinite inputs. Both sides are deterministic two-vertex
    # presentations. We compare two different ways of finding diagrams
    # containing a fixed ambient name X. The first uses only finite
    # unmarked state relations, the other expands the name into the graph.
    def walk(g, path):
        row = [0]
        for i in path:
            row.append(g[row[-1]][2+i])
        return tuple(row)

    def one_types(g, cone, word):
        row = walk(g, word)
        lab = lambda vs: frozenset(g[u][1] for u in vs)
        others = [g[z][2+(1-i)] for z, i in zip(row, word)]
        end = row[-1]
        desc = set().union(*(cone[z] for z in g[end][2:]))
        side = set().union(*(cone[z] for z in others))
        return (g[end][1], lab(row[:-1]), lab(desc), lab(side))

    def add_name(g, path):
        # Keep the two unmarked vertices, then add a fresh chain to x.
        a = list(g)
        for i, v in enumerate(walk(g, path)):
            sons = list(g[v][2:])
            if i < len(path):
                sons[path[i]] = len(a)+1
            a.append((int(i == len(path)), g[v][1], *sons))
        return tuple(a)

    def marked_prefixes(p, n, path, heights):
        # DP for complete prefixes of the negative unfolding at all
        # heights. Store 1 for feasible and 2 for feasible with a hit.
        a = add_name(p, path)
        cone = reach(a)
        prev = [[1]*2 for _ in a]  # empty prefixes
        for _ in range(heights):
            splits = []
            for _, _, i, j in a:
                line = []
                for _, _, k, l in n:
                    line.append(max(max(prev[i][k], prev[j][l]) if
                                    prev[i][k] and prev[j][l] else 0,
                                    max(prev[j][k], prev[i][l]) if
                                    prev[j][k] and prev[i][l] else 0))
                splits.append(line)
            at = []
            for u, (hit, letter, _, _) in enumerate(a):
                row = []
                for v in range(2):
                    best = max(splits[z][v] for z in cone[u]) if n[v][1] == letter else 0
                    row.append(2 if best and hit else best)
                at.append(row)
            prev = [[max(at[z][v] for z in cone[u]) for v in range(2)] for u in range(len(a))]
            yield prev[2][0] == 2

    def rooted(p, cone, n, last):
        # Direct relation for embeddings matching both roots. The
        # separating fork may be strictly below the chosen root.
        result = set()
        for i, j in product(range(2), repeat=2):
            if p[i][1] != n[j][1]:
                continue
            l, r = n[j][2:]
            if any((x, l) in last and (y, r) in last
                   for v in cone[i] for w, z in (p[v][2:], p[v][2:][::-1])
                   for x in cone[w] for y in cone[z]):
                result.add((i, j))
        return result

    def by_spine(p, n, cone, x, y, table, c):
        # Minimal stem ending at y, with first c+1 levels of all tails.
        xp, yn = walk(p, x), walk(n, y)
        if (xp[-1], yn[-1]) not in table[c+2]:
            return False
        for idx in combinations(range(len(x)), len(y)):
            selected = idx+(len(x),)
            for j, i in enumerate(idx):
                sibling = n[yn[j]][3-y[j]]
                if p[xp[i]][1] != n[yn[j]][1] or not any(
                        (s, sibling) in table[c+1]
                        for h in range(i, selected[j+1])
                        for s in cone[p[xp[h]][3-x[h]]]):
                    break
            else:
                return True
        return False

    all_graphs = [((0, 0, l, r), (0, 1, s, t))
                  for l, r, s, t in product(range(2), repeat=4)]
    words = [x for k in range(3) for x in product(range(2), repeat=k)]
    count = yes = checked = 0
    for p, n in product(all_graphs, repeat=2):
        cone, negative = reach(p), reach(n)
        table = [set(product(range(2), repeat=2))]
        for _ in range(9):
            table.append(rooted(p, cone, n, table[-1]))
            assert table[-1] <= table[-2]
        assert table[4] == table[-1]
        for x in words:
            tx = one_types(p, cone, x)
            complete = list(marked_prefixes(p, n, x, 12))
            answers = []
            for c in range(1, 8):
                ok = False
                for y in words:
                    if len(y) > len(x) or not by_spine(p, n, cone, x, y, table, c):
                        continue
                    ok = True
                    if c >= 4:
                        # Direct one-extra-node record includes arbitrarily
                        # remote descendants and all incomparable cones.
                        ty = one_types(n, negative, y)
                        assert tx[0] == ty[0] and all(z <= w for z, w in zip(ty[1:], tx[1:]))
                        checked += 1
                assert not complete[c+len(x)+1] or ok
                assert not ok or complete[c+1]
                answers.append(ok)
            assert answers == sorted(answers, reverse=True)
            assert all(v == answers[-1] for v in complete[6:])
            assert all(v == answers[-1] for v in answers[3:])
            yes += int(answers[-1])
            count += 1
    assert checked and 0 < yes < count
    return count, yes, checked



def check_boundaries():
    # A single witness may depend on the negative tree. A monochrome
    # target has a root with one possible strict relation to other points.
    # Alternating source depths supply that colour again.
    for depth in range(16):
        colour = depth % 2
        assert (depth+2) % 2 == colour
        assert {0, 1} - {colour}
    # A zero subtree gives every displayed height, with no reply for the
    # ambient red root in the further game. Use a finite induced board too.
    z = (('', 0), ('0', 0), ('1', 0))
    red = (('', 1),) + tuple(('0'+w, a) for w, a in z)
    assert direct(z, red, 1, 1) and not direct(z, red, 2, 1)
    tests = 0
    # On a comb all ancestors of the unique mark form a finite chain.
    # Enumerate exact positions of the threshold witnesses by subsequences.
    for m in range(10):
        for d in range(11):
            choices = [z for j in range(d+1) for z in combinations(range(d), j)]
            longer = any(len(z) == m+1 for z in choices)
            shorter = any(len(z) < m and all(x in z for x in range(d)) for z in choices)
            exact = any(len(z) == m and all(x in z for x in range(d)) for z in choices)
            assert (longer, shorter, exact) == (d > m, d < m, d == m)
            assert longer or shorter or exact
            tests += 1
    # Independent graph test. Count the number of red addresses up to
    # saturation at two and compute first depth by breadth-first search.
    unique = failures = 0
    for n in range(1, 4):
        for edges in product(range(n), repeat=2*n):
            for redmask in range(1, 1 << n):
                present = [redmask >> i & 1 for i in range(n)]
                count = [0]*n
                while True:
                    new = [min(2, present[i]+count[edges[2*i]]+count[edges[2*i+1]])
                           for i in range(n)]
                    if new == count:
                        break
                    count = new
                queue = deque([(0, ())])
                seen = set()
                first = None
                while queue:
                    u, path = queue.popleft()
                    if u in seen:
                        continue
                    seen.add(u)
                    if present[u]:
                        first = path
                        break
                    for bit in (0, 1):
                        queue.append((edges[2*u+bit], path+(bit,)))
                assert (first is None) == (count[0] == 0)
                if count[0] == 1:
                    assert len(first)+1 <= n
                    unique += 1
                # A pending search may omit the first mark if cut early.
                if first is not None and len(first) > 0:
                    assert len(first) < n
                    failures += 1
    assert unique and failures
    # Verify the orientation of the dominated function on finite tables.
    # None represents infinity. Evaluate the subset condition by enumeration.
    for p_mask in range(8):
        for f in product((None, 0, 2), repeat=3):
            g = tuple(0 if p_mask >> i & 1 else None for i in range(3))
            def bounded(row, u):
                return all(row[i] is not None for i in range(3) if u >> i & 1)
            assert all(not bounded(g, u) or bounded(f, u)
                       for u in range(8)) == bounded(f, p_mask)
    return tests, unique, failures


def main():
    for title, routine in (
        ("record/game pairs", check_records),
        ("comb (represented nonempty sets, shift_indices calls, identity cases)", check_hiding),
        ("marked skeleton compressions", check_depth),
        ("substitution and child-cone tuples", check_substitution),
        ("graphs (context cases, U and V_n block presentations)", check_graphs),
        ("FO path carrier graph comparisons", check_carrier),
        ("pointer systems", check_pointers),
        ("refinement tests", check_refinement),
        ("register graph vertices", check_observation),
        ("unary pumping cases", check_pumping),
        ("incidence (input masks, distinct reflexive relations)", check_partition),
        ("boundaries (depth pairs, unique-red graphs, delayed first marks)", check_boundaries),
        ("named infinite presentations (cases, persistent, one-point replies)",
         check_unfolded_certificates),
        ("mixed profiles (all, partial)", check_mixing),
        ("profile and path examples", check_profile_examples),
        ("arbitrarily coupled sign specifications", check_joint_signs),
        ("synchronized track pairs", check_tracks),
        ("marked stems (all, shortened)", check_stems),
        ("tall certificates (cases, hits, shapes skipping edges, shapes reversing children)", check_certificates),
        ("first-witness synthesis pairs", check_quantifiers),
        ("latest-appearance records", check_rabin),
        ("parity menu (accepted inputs, (branching choices, exit subproblems, rejected strategies))", check_menu),
    ):
        print("PASS", title, routine(), flush=True)
    print("Finite checks passed. General boundedness is proved in the paper.")


if __name__ == '__main__':
    main()
