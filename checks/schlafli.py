"""Exact graph certificate for the 27-vertex separation. Standard library only."""
from collections import Counter, deque
from fractions import Fraction as Q
from itertools import combinations, product


if not __debug__:
    raise RuntimeError("Assertions must be enabled.")


def complement_edges():
    h = [set() for _ in range(27)]
    pairs = list(map(set, combinations(range(6), 2)))

    def join(i, j):
        assert i != j and j not in h[i]
        h[i].add(j)
        h[j].add(i)

    for i in range(6):
        for j in range(6):
            if i != j:
                join(i, 6+j)
    for s, pair in enumerate(pairs, 12):
        for i in pair:
            join(i, s)
            join(6+i, s)
        for t, previous in enumerate(pairs[:s-12], 12):
            if pair.isdisjoint(previous):
                join(t, s)
    return h


def cliques(adj, candidates):
    """Generate each clique once, including the empty one."""
    yield ()
    for i in sorted(candidates):
        for rest in cliques(adj, {j for j in adj[i] & candidates if j > i}):
            yield (i,) + rest


def bfs(adj, start):
    dist = {start: 0}
    queue = deque([start])
    shortest = len(adj) + 1
    parent = {start: None}
    while queue:
        i = queue.popleft()
        for j in adj[i]:
            if j not in dist:
                dist[j] = dist[i] + 1
                parent[j] = i
                queue.append(j)
            elif j != parent[i]:
                shortest = min(shortest, dist[i] + dist[j] + 1)
    return dist, shortest


def binary_model(g):
    """Identify this graph with the quadratic-form model over F_2."""
    def form(x):
        return sum(bool((x >> i) & 3) for i in (0, 2, 4)) % 2

    vertices = {x for x in range(1, 64) if not form(x)}
    adj = {x: {y for y in vertices if form(x ^ y)} for x in vertices}
    a = next(c for c in cliques(adj, vertices) if len(c) == 6)
    # Classify all remaining vertices by the a_i to which they are nonadjacent.
    patterns = {tuple(i for i, v in enumerate(a) if v not in adj[x]): x
                for x in vertices.difference(a)}
    b = [patterns[tuple(j for j in range(6) if j != i)] for i in range(6)]
    c = [patterns[pair] for pair in combinations(range(6), 2)]
    perm = list(a) + b + c
    assert len(perm) == 27 and set(perm) == vertices
    assert all({perm[j] for j in g[i]} == adj[perm[i]] for i in range(27))
    print("Isomorphism to the binary model, images in order:", perm)


def quadrangle(h, lines, s, t):
    """Check all incidence axioms, spectral projector and counting identities."""
    n, k, m = len(h), s*s*t, s*t+1
    assert n == (s+1)*m and len(lines) == (t+1)*m
    assert all(len(line) == s+1 for line in lines)
    g = [set(range(n)).difference(h[i], {i}) for i in range(n)]
    for i in range(n):
        assert sum(i in line for line in lines) == t+1 and len(g[i]) == k
        assert all(len(h[i].intersection(line)) == 1 for line in lines if i not in line)
        for j in range(n):
            if i != j:
                assert sum(i in line and j in line for line in lines) == (j in h[i])
            count = len(g[i].intersection(g[j]))
            assert count == (t-s)*(i in g[j])+t*s*(i == j)+(k+s)*(k-t)//n
    # The numerator of the constant-diagonal SDP Gram matrix.
    def entry(i, j):
        return n*(t*(i == j)-(i in g[j]))+k-t
    assert all(sum(entry(z, j) for z in g[i]) == -s*entry(i, j)
               for i in range(n) for j in range(n))
    print(f"Order ({s},{t}): {n} points, {len(lines)} lines. All axioms and SDP identities hold.")


def ternary_examples():
    """Classical Q(4,3) with an ovoid and Q(5,3) without one."""
    for dim, t in [(5, 3), (6, 9)]:
        def form(v):
            return (sum(a*a for a in v[:-4])+v[-4]*v[-3]+v[-2]*v[-1]) % 3
        points = [p for p in product(range(3), repeat=dim)
                  if next((x for x in p if x), 0) == 1 and form(p) == 0]
        h = [{j for j, y in enumerate(points)
              if x != y and not form([a+b for a, b in zip(x, y)])} for x in points]
        lines = {frozenset({i, j} | (h[i] & h[j])) for i in range(len(h)) for j in h[i]}
        quadrangle(h, lines, 3, t)
        if t == 3:
            ovoid = {i for i, v in enumerate(points) if v[1] == v[2]}
            assert len(ovoid) == 10 and all(len(ovoid & line) == 1 for line in lines)
        else:
            # A 28-point ovoid would make the entrywise square of the polar
            # pairing J-I on it over F_3, rank 27. Symmetric squares have dim 21.
            assert (28-1) % 3 == 0 and dim*(dim+1)//2 < 27


def main():
    h = complement_edges()
    sites = set(range(27))
    g = [sites - {i} - h[i] for i in sites]
    assert all(len(h[i]) == 10 and len(g[i]) == 16 for i in sites)
    for i in sites:
        for j in sites:
            # B² = 5I − 4B + 5J and the equivalent quadratic for the complement.
            assert len(h[i] & h[j]) == 5*(i == j) - 4*(i in h[j]) + 5
            assert len(g[i] & g[j]) == 8*(i == j) + 2*(i in g[j]) + 8
    sizes = Counter(map(len, cliques(g, sites)))
    assert max(sizes) == 6 and sizes[6] == 72
    print("27 vertices, 216 edges. Both adjacency identities hold in all 729 entries.")
    print("Clique counts by size, including size 0:", [sizes[i] for i in range(7)])
    triangles = [t for t in cliques(h, sites) if len(t) == 3]
    assert len(triangles) == 45
    binary_model(g)
    quadrangle(h, triangles, 2, 4)
    ternary_examples()
    link = [set() for _ in range(27+len(triangles))]
    for j, triple in enumerate(triangles, 27):
        for i in triple:
            link[i].add(j)
            link[j].add(i)
    girth = len(link)+1
    for i in range(len(link)):
        dist, local = bfs(link, i)
        girth = min(girth, local)
        assert len(dist) == len(link)
        if i < 27:
            assert all(dist[j] == 2 for j in h[i])
            assert all(dist[j] == 4 for j in g[i])
    assert girth == 8
    print("Incidence link: 72 vertices, girth 8. Every original pair has the required distance.")

    # Affine energy envelope. Work in Q + Q*sqrt(2) by collecting coefficients.
    p = Q(5, 6)
    t = (p - Q(4, 9)) / 4
    assert Q(16-4, 27) == Q(4, 9) and t == Q(7, 72)
    assert 8**2 > 5**2 * 2  # left slope 8-5 sqrt(2) > 0
    assert (2*p, 1-t-p) == (Q(120, 72), Q(5, 72))
    gap = Q(1, 6)-Q(1, 9)
    assert (2*(1-Q(1,9))-2*gap, (1+Q(1,4))*gap) == (2*p, 1-t-p)
    sdp = (1+Q(2, 16))/2
    assert sdp == Q(9, 16)
    assert 1/sdp - 2*p > 0 and (1/sdp - 2*p)**2 > 2*(1-t-p)**2
    print("Exact separation: 72/(120 + 5 sqrt(2)) > 9/16.")


if __name__ == "__main__":
    main()
