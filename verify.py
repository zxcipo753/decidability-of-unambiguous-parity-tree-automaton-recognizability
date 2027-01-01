#!/usr/bin/env python3
"""Finite checks for unambiguous parity tree recognizability.

Requires Python 3.9 or later with assertions enabled. Uses the standard library.

The table search checks necessary algebraic conditions. The proofs for
arbitrary finite sizes and the recognizability algorithm are in main.tex.
"""
from itertools import permutations, product
from math import factorial


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask -= bit


def compose(g, h):
    return tuple(g[x] for x in h)


def closure(points, generators):
    """Plain, independent transformation closure. None means a derangement."""
    pending = [points]
    seen = {points}
    for h in pending:
        for g in generators:
            r = compose(g, h)
            if r not in seen:
                if not any(x == r[x] for x in points):
                    return None
                pending.append(r)
                seen.add(r)
    return seen


def check_comparisons(points, monoid):
    """Compute paths and reversible pairs independently, on the full set.

    For each idempotent image I and a in I, find z in I with no return.
    Separately test if for every p one has t(a)=p and a left inverse of
    t on the pair (a,z). The closed-walk argument requires this for all z in I.
    """
    n = len(points)
    full = (1 << n) - 1
    images = {tuple(x for x in points if e[x] == x)
              for e in monoid if compose(e, e) == e and len(set(e)) >= 2}
    pairs = [(x, y) for x in points for y in points if x != y]
    orbit = {(x, y): {(h[x], h[y]) for h in monoid if h[x] != h[y]}
             for x, y in pairs}
    strict = [set() for _ in points]
    cover = [set() for _ in points]
    for a, z in pairs:
        rows = [1 << i for i in points]
        reversible = 0
        for x, y in orbit[a, z]:
            rows[x] |= 1 << y
            if (a, z) in orbit[x, y]:
                reversible |= 1 << x
        for k in points:
            for x in points:
                if rows[x] & (1 << k):
                    rows[x] |= rows[k]
        if reversible == full:
            cover[a].add(z)
        if not rows[z] & (1 << a):
            strict[a].add(z)
            assert reversible != full
            for x, y in orbit[a, z]:
                if (a, z) in orbit[x, y]:
                    assert rows[y] != rows[x] and rows[y] & ~rows[x] == 0
    tested = 0
    for image in images:
        for a in image:
            others = set(image) - {a}
            assert strict[a] & others, (monoid, image, a)
            assert not others <= cover[a], (monoid, image, a)
            tested += 1
    return tested


def check_monoids():
    # All monoids of fixed-point maps on three points. Each subset of
    # the 18 eligible nonidentity maps is tested for closure.
    points = (0, 1, 2)
    maps = [points] + [t for t in product(points, repeat=3)
                       if t != points and any(t[i] == i for i in points)]
    assert len(maps) == 19
    index = {t: 1 << i for i, t in enumerate(maps)}
    table = [[index.get(compose(f, g), 0) for g in maps] for f in maps]
    count = checks = 0
    for mask in range(1, 1 << len(maps), 2):
        subset = list(bits(mask))
        if all(table[i][j] & mask for i in subset for j in subset):
            count += 1
            checks += check_comparisons(points, [maps[i] for i in subset])
    assert count == 449
    assert checks == 2679

    # Nontrivial permutation example with NO common fixed point. Each
    # nonidentity element fixes a different pair of the six points.
    points = tuple(range(6))
    klein = [tuple(i ^ (parities[i // 2]) for i in points)
             for parities in [(0, 0, 0), (1, 1, 0), (1, 0, 1), (0, 1, 1)]]
    assert closure(points, klein) == set(klein)
    assert not any(all(g[x] == x for g in klein) for x in points)
    check_comparisons(points, klein)
    check_comparisons(points, klein + [(a,) * 6 for a in points])
    # A transitive two-point action has a derangement.
    assert closure((0, 1), [(1, 0)]) is None
    print("Three-point fixed-point monoids", count, "pointed images", checks)
    print("Six-point group with no common fixed point passed")


def operations(n):
    """All onto tables with fixed-point context monoid, modulo symmetry.

    A row or column is the index of its tuple in lexicographic order.
    Only a failing submonoid or a symmetry can discard a partial table.
    Each completed representative is weighted by its actual orbit size.
    """
    points = tuple(range(n))
    maps = [t for t in product(points, repeat=n)
            if any(t[i] == i for i in points)]
    index = {t: i for i, t in enumerate(maps)}
    ids = range(len(maps))
    ident = index[points]
    mul = [[index.get(compose(g, h), -1) for h in maps] for g in maps]

    def generate(gens):
        # Prepending one generator at a time enumerates all products.
        rows = [mul[g] for g in set(gens)]
        seen = {ident}
        queue = [ident]
        for h in queue:
            for row in rows:
                g = row[h]
                if g < 0:
                    return None
                if g not in seen:
                    seen.add(g)
                    queue.append(g)
        return queue

    match = [[sum(1 << i for i in ids if maps[i][j] == z)
              for z in points] for j in points]
    compatible = [sum(1 << j for j in ids if generate((i, j)) is not None)
                  for i in ids]

    def rename(t, perm):
        new = [None] * n
        for x in points:
            new[perm[x]] = perm[t[x]]
        return index[tuple(new)]

    perms = list(permutations(points))
    renamed = [[rename(t, perm) for t in maps] for perm in perms]
    to_zero = [[(perm, r) for perm, r in zip(perms, renamed) if perm[j] == 0]
               for j in points]
    # Least possible first row if row j (or column j after transposing)
    # is moved to position zero. A smaller row rules out canonicality.
    least = [[min(r[g] for _, r in to_zero[j]) for g in ids] for j in points]

    def weight(rows, cols):
        stabilizer = 0
        for side in (rows, cols):
            for j, h in enumerate(side):
                if least[j][h] != rows[0]:
                    continue
                for perm, r in to_zero[j]:
                    if r[h] != rows[0]:
                        continue
                    renamed_rows = [None] * n
                    for i in points:
                        renamed_rows[perm[i]] = r[side[i]]
                    other = tuple(renamed_rows)
                    if other < rows:
                        return 0
                    if other == rows:
                        stabilizer += 1
        assert stabilizer and 2 * factorial(n) % stabilizer == 0
        return 2 * factorial(n) // stabilizer

    def first_pairs():
        for r in ids:
            if least[0][r] != r:
                continue
            masks = [compatible[r] & sum(1 << g for g in ids if least[i][g] >= r)
                     for i in points]
            for c in bits(masks[0] & match[0][maps[r][0]]):
                yield (r,), (c,), [v & compatible[c] for v in masks[1:]]

    def extensions(rows, cols, allowed):
        i = len(rows)
        left = right = allowed[0]
        for j in range(i):
            left &= match[j][maps[cols[j]][i]]
            right &= match[j][maps[rows[j]][i]]
        if not left or not right:
            return
        for r in bits(left):
            for c in bits(right & compatible[r] & match[i][maps[r][i]]):
                joint = compatible[r] & compatible[c]
                yield rows + (r,), cols + (c,), [mask & joint for mask in allowed[1:]]

    # One iterator per depth preserves the ordering without storing siblings.
    stack = [first_pairs()]
    while stack:
        candidate = next(stack[-1], None)
        if candidate is None:
            stack.pop()
            continue
        rows, cols, allowed = candidate
        if len(rows) < n:
            stack.append(extensions(rows, cols, allowed))
            continue
        if len({z for g in rows for z in maps[g]}) < n:
            continue
        size = weight(rows, cols)
        if size:
            members = generate(rows + cols)
            if members is not None:
                yield maps, mul, ident, rows, cols, members, size


def local_stage(points, maps, mul, ident, rows, cols, members):
    """Cumulative tests passed: fixed points, powers, extensions, exits."""
    units = (cols, rows)
    nonconstant = {g for g in members if len(set(maps[g])) >= 2}
    recurrent = set()
    for g in nonconstant:
        power = ident
        for _ in points:
            power = mul[g][power]
        if power in nonconstant:
            recurrent.add(g)
    if not all(any(mul[h][j] in recurrent for h in members for j in side)
               for side in units):
        return 1

    active = [nonconstant.copy() for _ in points]
    while True:
        old = sum(map(len, active))
        for x, y in product(points, repeat=2):
            p = maps[rows[x]][y]
            active[p] = {g for g in active[p]
                         if mul[g][cols[y]] in active[x] or
                         mul[g][rows[x]] in active[y]}
            if ident not in active[p]:
                return 2
        if sum(map(len, active)) == old:
            break
    for d, y in product((0, 1), points):
        if not any(maps[units[d][y]][p] == p and units[1-d][p] in active[y]
                   for p in points):
            return 3
    return 4


def check_pair_algebras():
    """Check the digit-pair algebras and their alternating spine values."""
    for k in (2, 3, 4, 5):
        points = tuple(range(k*k))

        def f(x, y):
            return k*(x % k) + y//k

        def alternating(side, d):
            # Repeat (d, side), (1-d, side). The directly read digits
            # alternate between the two digits of side.
            digits = divmod(side, k)
            pair = [None, None]
            pair[d] = (min(digits) + 1) % k
            pair[1-d] = digits[d]
            return k*pair[0] + pair[1]

        for x in points:
            u, v = alternating(x, 0), alternating(x, 1)
            assert f(v, x) == u and f(x, u) == v
            # From each singleton use binary closure and these spines.
            active = {x}
            while True:
                new = active | {f(a, b) for a, b in product(active, repeat=2)}
                new.update(alternating(a, d) for a in active for d in (0, 1))
                if new == active:
                    break
                active = new
            assert active == set(points)

        mat = [tuple(f(x, y) for y in points) for x in points]
        transposed = list(zip(*mat))
        maps = sorted(closure(points, set(mat + transposed)))
        idx = {h: i for i, h in enumerate(maps)}
        mul = [[idx[compose(g, h)] for h in maps] for g in maps]
        rows = [idx[r] for r in mat]
        cols = [idx[r] for r in transposed]
        assert local_stage(points, maps, mul, idx[points], rows, cols,
                          list(range(len(maps)))) == 4
        check_comparisons(points, maps)
    print("Minimal closed examples of sizes 4, 9, 16, 25 pass local tests and fail coverage")


def check_tables():
    expected = {
        1: (1, 0, 0, 0),
        2: (4, 2, 0, 0),
        3: (659, 579, 72, 0),
        4: (2180302, 2155744, 186724, 20784),
    }
    for n, goal in expected.items():
        points = tuple(range(n))
        totals = [0] * 4
        reps = exit_reps = images = 0
        example = False
        for maps, mul, ident, rows, cols, members, weight in operations(n):
            reps += 1
            stage = local_stage(points, maps, mul, ident, rows, cols, members)
            for i in range(stage):
                totals[i] += weight
            if stage == 4:
                exit_reps += 1
                if tuple(maps[r] for r in rows) == (
                        (0, 0, 1, 1), (2, 2, 3, 3),
                        (0, 0, 1, 1), (2, 2, 3, 3)):
                    example = True
            images += check_comparisons(points, [maps[i] for i in members])
        if n <= 3:
            # Independent brute force, no orbit reduction or pair pruning.
            direct = 0
            for values in product(points, repeat=n*n):
                if len(set(values)) < n:
                    continue
                rows = tuple(values[i*n:(i+1)*n] for i in points)
                if closure(points, set(rows) | set(zip(*rows))) is not None:
                    direct += 1
            assert direct == totals[0]
        if n == 4:
            assert example and reps == 46340 and exit_reps == 449
        assert tuple(totals) == goal, (n, totals)
        print("Size", n, "orbits", reps, "local test totals", totals,
              "pointed images checked", images, "coverage survivors 0")


def parity_game(edges, owner, priority):
    """Zielonka's algorithm with an explicit stack, maximum priority, Even = 0."""
    edges = [set(children) for children in edges]
    assert all(edges)

    def attract(space, target, player):
        won = set(target)
        while True:
            delta = set()
            for x in space - won:
                nexts = edges[x] & space
                assert nexts
                if (nexts & won if owner[x] == player else nexts <= won):
                    delta.add(x)
            if not delta:
                return won
            won.update(delta)

    # A frame records the parent game, player and attractor. A None parent
    # marks the second descent, after which the player keeps the attractor.
    stack = []
    space = set(range(len(edges)))
    while True:
        regions = [set(), set()]
        while space:
            p = max(priority[i] for i in space)
            a = p % 2
            # Every residual game is total. If all priorities have the
            # same parity, every infinite play has that winner.
            if all(priority[i] % 2 == a for i in space):
                regions[a] = space
                break
            high = {i for i in space if priority[i] == p}
            first = attract(space, high, a)
            stack.append((space, a, first))
            space = space - first

        # Propagate the solved subgame until a second descent is needed.
        while stack:
            parent, a, won = stack.pop()
            b = 1 - a
            if parent is None or not regions[b]:
                regions[a].update(won)
                continue
            second = attract(parent, regions[b], b)
            stack.append((None, b, second))
            space = parent - second
            break
        else:
            return regions[0]


def profile_on_graph(graph, start, table, priority):
    """Actual acceptance on a finite tree generator, independently of spines."""
    n = len(priority)
    sink = n * len(graph)
    edges = [[] for _ in range(sink)] + [[sink]]
    owners = [0] * (sink+1)
    colors = list(priority) * len(graph) + [1]
    for v, (a, left, right) in enumerate(graph):
        for q in range(n):
            i = v*n + q
            for l, r in table.get((q, a), ()):
                edges[i].append(len(edges))
                edges.append([left*n + l, right*n + r])
                owners.append(1)
                colors.append(priority[q])
            if not edges[i]:
                edges[i].append(sink)
    won = parity_game(edges, owners, colors)
    return frozenset(q for q in range(n) if start*n + q in won)


def branch_rank(graph, start):
    """Exact finite derivative rank of a regular zero-branch set, or infinity."""
    if graph[start][0]:
        return 0
    # Iterative Kosaraju passes on the zero vertices reachable through zeros.
    parents = [[] for _ in graph]
    finished = []
    seen = set()
    stack = [(start, False)]
    while stack:
        v, leaving = stack.pop()
        if leaving:
            finished.append(v)
        elif v not in seen:
            seen.add(v)
            stack.append((v, True))
            for w in graph[v][1:]:
                if graph[w][0] == 0:
                    parents[w].append(v)
                    stack.append((w, False))

    # The remaining vertices in seen are those not yet assigned a component.
    components = []
    for v in reversed(finished):
        if v not in seen:
            continue
        seen.remove(v)
        component = {v}
        pending = [v]
        while pending:
            for w in parents[pending.pop()]:
                if w in seen:
                    seen.remove(w)
                    component.add(w)
                    pending.append(w)
        components.append(component)

    # Sinks first, so all exits have known ranks. Marked exits stay at zero.
    ranks = [0] * len(graph)
    for component in reversed(components):
        # Count directions separately even when both lead to the same vertex.
        internal = max(sum(w in component for w in graph[v][1:]) for v in component)
        if internal == 2:
            return float("inf")
        exits = (ranks[w] for v in component for w in graph[v][1:]
                 if w not in component)
        rank = internal + max(exits, default=0)
        for v in component:
            ranks[v] = rank
    return ranks[start]


def multiply(first, second):
    return frozenset((q, max(i, j), r) for q, i, s in first
                     for t, j, r in second if s == t)


def periodic_profile(relation):
    """States reaching an even-max closed walk of positive length."""
    def back(target, limit):
        reached = set(target)
        while True:
            new = reached | {q for q, i, r in relation if r in reached and i <= limit}
            if new == reached:
                return reached
            reached = new

    good = {q for q, i, r in relation if i % 2 == 0 and r in back({q}, i)}
    return frozenset(back(good, float("inf")))


def erasure_witness(table, priority, audit=False):
    """Compute a regular erasure witness for a statewise unambiguous table.

    States are numbered from zero. table[q, a] lists pairs (left, right)
    on bit a, with a missing key denoting no choices. priority[q] is the
    state priority for the maximum-even convention. Each generator entry
    is (bit, left_vertex, right_vertex).

    Return (finite generator, root, profile, round), or None if saturation
    finds no included profile. Unambiguity is a precondition for the
    existence guarantee and is not tested here.
    """
    states = tuple(range(len(priority)))
    blank = profile_on_graph([(0, 0, 0)], 0, table, priority)
    graph = [(1, 0, 0)]
    roots = {profile_on_graph(graph, 0, table, priority): 0}
    level = 0

    def spine(word):
        base = len(graph)
        for j, (d, y) in enumerate(word):
            children = [roots[y], roots[y]]
            children[d] = base + (j+1) % len(word)
            graph.append((0, *children))
        return base

    while True:
        for p in roots:
            if p <= blank:
                return graph, roots[p], p, level
        old = list(roots)
        level += 1
        for x, y in product(old, repeat=2):
            p = frozenset(q for q in states if any(
                l in x and r in y for l, r in table.get((q, 0), ())))
            if p not in roots:
                roots[p] = len(graph)
                graph.append((0, roots[x], roots[y]))
        letters = {}
        for d, y in product((0, 1), old):
            rel = frozenset((q, priority[q], row[d]) for q in states
                            for row in table.get((q, 0), ()) if row[1-d] in y)
            letters[rel] = (d, y)
        words = {rel: (letter,) for rel, letter in letters.items()}
        queue = list(words)
        for rel in queue:
            p = periodic_profile(rel)
            if p not in roots or audit:
                root = spine(words[rel])
                if audit:
                    assert p == profile_on_graph(graph, root, table, priority)
                    assert branch_rank(graph, root) <= level
                if p not in roots:
                    roots[p] = root
                else:
                    del graph[root:]
            for h, letter in letters.items():
                larger = multiply(rel, h)
                if larger not in words:
                    words[larger] = words[rel] + (letter,)
                    queue.append(larger)
        if len(roots) == len(old):
            return None


def bounded_rights(k):
    """UPTA for a mark reachable using at most k right steps."""
    # States 0..k search. State k+1 is universal. The remaining states
    # check absence with budgets 0..k-1. Check the right before the left.
    any_tree = k + 1

    def absent(j):
        return k + 2 + j if j >= 0 else any_tree

    free = [(any_tree, any_tree)]
    table = {(any_tree, a): free for a in (0, 1)}
    for j in range(k+1):
        table[j, 1] = free
        table[j, 0] = [(j, absent(j-1))]
        if j:
            table[j, 0].append((any_tree, j-1))
    for j in range(k):
        table[absent(j), 0] = [(absent(j), absent(j-1))]
    return table, (1,) * (k+1) + (0,) * (k+1)


def check_deep_inputs():
    # Z fixes each state. On O the cycle visits all 1100 priorities forever.
    n = 1100
    table = {(q, a): [((q + a) % n,) * 2]
             for q in range(n) for a in (0, 1)}
    priority = tuple(range(n))
    blank = profile_on_graph([(0, 0, 0)], 0, table, priority)
    assert blank == frozenset(range(0, n, 2))
    graph, root, profile, level = erasure_witness(table, priority)
    assert (graph, root, profile, level) == ([(1, 0, 0)], 0, frozenset(), 0)

    depth = 349
    graph = [(0, i + 1, i + 1) for i in range(depth)] + [(1, depth, depth)]
    assert branch_rank(graph, 0) == 0
    print("Cyclic table with", n, "states and chain of depth", depth, "passed")


def check_erasure():
    assert branch_rank([(0, 0, 0)], 0) == float("inf")
    for k in range(4):
        table, priority = bounded_rights(k)
        blank = profile_on_graph([(0, 0, 0)], 0, table, priority)
        assert k not in blank
        graph, root, p, level = erasure_witness(table, priority, audit=k < 2)
        assert p == profile_on_graph(graph, root, table, priority)
        assert p <= blank and k not in p
        rank = branch_rank(graph, root)
        assert (level, rank) == (k + 1, k + 1)
        assert level <= (1 << len(priority)) - 1
        print("Right budget", k, "states", len(priority),
              "witness round", level, "actual branch rank", rank)
    # Negative control. A nondeterministic search for any mark is ambiguous.
    ambiguous = {(0, 0): [(0, 1), (1, 0)], (0, 1): [(1, 1)],
                 (1, 0): [(1, 1)], (1, 1): [(1, 1)]}
    assert erasure_witness(ambiguous, (1, 0), audit=True) is None


def check_periods():
    # State 0 can choose either loop, state 4 only the odd loop. Their
    # higher initial priorities are transient. Only state 3 accepts O.
    priority = (5, 2, 3, 0, 4)
    table = {(0, 0): [(1, 3), (2, 3)], (1, 0): [(1, 3)], (2, 0): [(2, 3)],
             (3, 1): [(3, 3)], (4, 0): [(2, 3)]}
    graph = [(1, 0, 0), (0, 2, 0), (0, 1, 0)]
    side = profile_on_graph(graph, 0, table, priority)
    assert side == {3}
    letter = frozenset((q, priority[q], l) for q in range(len(priority))
                       for l, r in table.get((q, 0), ()) if r in side)
    block = multiply(letter, letter)
    assert block == {(0, 5, 1), (0, 5, 2), (1, 2, 1), (2, 3, 2), (4, 4, 2)}
    full = profile_on_graph(graph, 1, table, priority)
    assert periodic_profile(block) == full == {0, 1}

    # Seeded comparisons include empty relations and single-parity tables.
    from random import Random
    rng = Random(711)
    checked = 0
    for n in (2, 3, 4):
        pairs = list(product(range(n), repeat=2))
        for _ in range(25):
            table = {(q, a): rng.sample(pairs, rng.randrange(4))
                     for q in range(n) for a in (0, 1)}
            pri = tuple(rng.randrange(5) for _ in range(n))
            graph = [(0, 0, 0), (1, 1, 1)]
            sides = [profile_on_graph(graph, j, table, pri) for j in (0, 1)]
            length = rng.randrange(1, 7)
            rel = None
            for i in range(length):
                d, side = rng.randrange(2), rng.randrange(2)
                children = [side, side]
                children[d] = 2 + (i+1) % length
                graph.append((0, *children))
                letter = frozenset((q, pri[q], row[d]) for q in range(n)
                                   for row in table[q, 0] if row[1-d] in sides[side])
                rel = letter if rel is None else multiply(rel, letter)
            assert periodic_profile(rel) == profile_on_graph(graph, 2, table, pri)
            checked += 1
    assert checked == 75
    print("Spine versus full parity game", checked,
          "seeded comparisons and fixed case passed")


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check_deep_inputs()
    check_erasure()
    check_periods()
    check_monoids()
    check_pair_algebras()
    check_tables()
    print("PASS. All finite checks completed.")


if __name__ == "__main__":
    main()
