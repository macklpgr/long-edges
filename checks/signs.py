"""Exact tests of the tree martingale and the truncated boundary moments."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import prod


if not __debug__:
    raise RuntimeError("Assertions must be enabled.")


def eliminate(parent, means, weights):
    """Eliminate from the end and retain each martingale difference."""
    work = dict(weights)
    n = len(parent)
    increments = {}
    average = Q(0)
    for j in reversed(range(n)):
        p = parent[j]
        for i in range(j):
            b = work.pop((i, j), Q(0))
            increments[i, j] = b
            if p is None:
                continue
            if p == i:
                average += means[j] * b
            else:
                pair = min(p, i), max(p, i)
                work[pair] = work.get(pair, Q(0)) + means[j] * b
    assert not work
    return average, increments


def tree_test(parent, means, marks):
    """Compare the martingale with enumeration under every joint sign assignment."""
    n = len(parent)
    k = len(marks)
    assert n <= 2 * k
    q = max(map(abs, means))
    assert q < 1
    weights = {(i, j): Q((3 * i + 7 * j) % 17 - 8, i + j + 1)
               for i, j in combinations(marks, 2)}
    baseline, b = eliminate(parent, means, weights)
    size = sum(map(abs, weights.values()))
    assert 0 < size <= 2 * sum(map(abs, b.values()))
    law = mean = variance = Q(0)
    differences = [Q(0) for j in parent]
    cross = [Q(0) for _ in range(n)]
    for signs in product((-1, 1), repeat=n):
        conditional = [Q(0) if p is None else means[j] * signs[p]
                       for j, p in enumerate(parent)]
        mass = prod((1 + s * t) / 2 for s, t in zip(signs, conditional))
        assert mass >= ((1 - q) / 2)**(2*k)
        f = sum(a * signs[i] * signs[j] for (i, j), a in weights.items())
        law += mass
        mean += mass * f
        variance += mass * (f - baseline)**2
        partial = Q(0)
        for j in range(n):
            inc = (signs[j] - conditional[j]) * sum(signs[i]*b[i, j] for i in range(j))
            cross[j] += mass * inc * partial
            differences[j] += mass * inc**2
            partial += inc
        assert f == baseline + partial
    assert law == 1 and mean == baseline
    assert variance == sum(differences) and not any(cross)
    assert variance >= (1 - q*q)**2 * size**2 / (32 * k**3)


def cycle_moments(lengths, parameters):
    """A degree-two unmarked vertex forces both incident edges in or both out.
    Enumerate the resulting choices of whole segments on a subdivided cycle.
    """
    n = len(lengths)
    h = (sum(lengths) - 1) // 2
    moments = [Q(0)] * (1 << n)
    used = set()
    for choice in product((0, 1), repeat=n):
        if sum(l * c for l, c in zip(lengths, choice)) > h:
            continue
        mask = sum((choice[i - 1] ^ choice[i]) << i for i in range(n))
        assert mask not in used
        used.add(mask)
        moments[mask] = prod((u**l for u, l, flag in zip(parameters, lengths, choice) if flag),
                             start=Q(1))
    assert moments[0] == 1
    for i, j in combinations(range(n), 2):
        direct = range(i, j)
        reverse = [k for k in range(n) if k < i or k >= j]
        indices = min([direct, reverse], key=lambda seq: sum(lengths[k] for k in seq))
        value = (prod(parameters[k]**lengths[k] for k in indices)
                 if sum(lengths[k] for k in indices) <= h else Q(0))
        assert moments[(1 << i) | (1 << j)] == value
    return moments


def walsh(values):
    """Unnormalized Walsh transform using butterfly steps."""
    out = list(values)
    step = 1
    while step < len(out):
        for base in range(0, len(out), 2*step):
            for i in range(base, base + step):
                a, b = out[i], out[i + step]
                out[i], out[i + step] = a + b, a - b
        step *= 2
    return out


def competing_paths():
    """The good forest may use the longer of two alternating choices."""
    lengths = [2, 2, 2, 3]
    n, h = sum(lengths), 4
    r = Q(1, 3)
    t, q = (1+r)/2, 2*r/(1+r)
    parameters = [r, -r, r, r]
    means = [u/t for u, size in zip(parameters, lengths) for _ in range(size)]
    target = cycle_moments(lengths, parameters)
    marks = [0, 2, 4, 6]
    paths = [sum(1 << ((i+j) % n) for j in range(h)) for i in range(n)]
    short = 0b000110011
    long = short ^ ((1 << n)-1)
    assert short.bit_count() == h and long.bit_count() == h+1
    # Exhaust every retained graph. Sum its conditional moments by
    # enumerating all subforests and computing their odd-degree boundary.
    small = [Q(0)] * 16
    other = [Q(0)] * 16
    observed = set()
    bad = total = Q(0)
    for forest in range(1 << n):
        p = t**forest.bit_count() * (1-t)**(n-forest.bit_count())
        total += p
        if any(forest & path == path for path in paths):
            bad += p
            continue
        keys = set()
        sub = forest
        while sub:
            boundary = {i for i in range(n) if ((sub >> i) ^ (sub >> ((i-1) % n))) & 1}
            if boundary.issubset(marks):
                key = sum(1 << marks.index(i) for i in boundary)
                assert key and key not in keys
                keys.add(key)
                term = prod(means[i] for i in range(n) if sub >> i & 1)
                if key == 15:
                    observed.add(sub)
                if sub.bit_count() <= h:
                    small[key] += p * term
                else:
                    assert abs(term) <= q**(h+1)
                    other[key] += p * term
            sub = (sub-1) & forest
    assert observed == {short, long} and other[15] != 0
    assert total == 1 and bad <= Q(n*(n-1), 2)*t**h
    for key in range(1, 16):
        assert abs(small[key]-target[key]) <= bad
        assert abs(other[key]) <= q**(h+1) <= t**h
        assert abs(small[key]+other[key]-target[key]) <= bad+t**h
    print(f"C9, all 512 retention outcomes: competing boundary sets of sizes 4 and 5. "
          f"Extra moment {other[15]}. Both error terms passed.")


def cycle_test():
    lengths = [1, 2, 3, 7, 11, 21, 44, 74, 139]
    parameters = [Q(-1,3), Q(1,4), Q(-1,5), Q(-1,3), Q(-1,4),
                  Q(1,3), Q(-1,4), Q(1,4), Q(-1,3)]
    k = len(lengths)
    r = max(map(abs, parameters))
    t = (1+r)/2
    q = r/t
    g = sum(lengths)
    h = (g-1)//2
    error = (2*g*k*k)**2 * t**h
    assert error < min((1-q*q)**2 / (64*k**3), ((1-q)/2)**(2*k))
    moments = cycle_moments(lengths, parameters)
    atoms = [a / len(moments) for a in walsh(moments)]
    assert min(atoms) > 0 and sum(atoms) == 1 and walsh(atoms) == moments
    # Check every marginal by direct summation and by independent inversion.
    # A mask on the marked sites is itself an integer between 0 and 2^k - 1.
    for subset in range(1 << k):
        bits = [i for i in range(k) if subset >> i & 1]
        labels = [sum(((j >> i) & 1) << b for i, b in enumerate(bits))
                  for j in range(1 << len(bits))]
        expected = walsh([moments[j] for j in labels])
        direct = dict.fromkeys(labels, Q(0))
        for idx, mass in enumerate(atoms):
            direct[idx & subset] += mass
        assert all(direct[j] == value / len(labels) for j, value in zip(labels, expected))
    print(f"C{g}, {k} marked sites: both error margins, {2**k} atoms, all {2**k} marginals passed.")
    # Removing the girth condition would be wrong, even for three marks.
    bad = cycle_moments([1, 2, 2], [Q(-9, 10)] * 3)
    signed = [a / 8 for a in walsh(bad)]
    assert signed[4] == Q(-19, 100)
    print("C5, u = -9/10: the three-site inversion has atom -19/100, as expected.")


if __name__ == "__main__":
    parents = [None, 0, 0, 1, 1, 2, None, 6]
    coeffs = [Q(0), Q(6,7), Q(-4,5), Q(-1,3), Q(3,4), Q(0), Q(0), Q(-9,10)]
    tree_test(parents, coeffs, [2,3,4,5,6,7])
    tree_test([None]+[0]*6, [Q(0)]+[Q(-99,100)]*6, list(range(1,7)))
    tree_test([None]+list(range(6)), [Q(0)]+[Q(99,100)]*6, [0,1,3,5,6])
    print("Exact quadratic decompositions, mixed contributions and variance bounds passed on three forests.")
    competing_paths()
    cycle_test()
