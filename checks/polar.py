"""Exact feasibility and link calculations for the seven-site star."""
from fractions import Fraction as F
from itertools import product
from functools import lru_cache

if not __debug__:
    raise RuntimeError("Assertions must be enabled.")

# 0 is the root, 1-4 its children, 5-6 independent unit directions.
N = 7
K = [[F(1) if i == j else F(0) if max(i, j) >= 5 else
      F(1, 2) if min(i, j) == 0 else F(1, 4) for j in range(N)] for i in range(N)]
for i, j, k in product(range(N), repeat=3):
    assert abs(K[i][k] + K[j][k]) <= 1 + K[i][j]


@lru_cache(None)
def inverse(sites):
    """Invert the Euclidean principal block once per underlying subset."""
    r = len(sites)
    a = [[K[i][j] for j in sites] + [F(i == j) for j in sites] for i in sites]
    for i in range(r):
        assert a[i][i] > 0
        a[i] = [x / a[i][i] for x in a[i]]
        for j in range(r):
            if i != j:
                a[j] = [x - a[j][i] * y for x, y in zip(a[j], a[i])]
    return [row[r:] for row in a]


def witness(t):
    """Compute |x_T|²/c² and the normalized values of the seven linear forms."""
    sites = tuple(i for i in range(N) if t[i])
    coeff = [sum(x * t[i] for x, i in zip(row, sites)) for row in inverse(sites)]
    cost = sum(x * t[i] for x, i in zip(coeff, sites))
    values = [sum(x * K[j][i] for x, i in zip(coeff, sites)) for j in range(N)]
    assert all(values[i] == t[i] for i in sites)
    return cost, values


def eliminate(f):
    """Minimize directly over the normalized root coordinate of the star."""
    leaves = [s for s in f[1:5] if s]
    root = F(f[0]) if f[0] else max(-1, min(1, F(2 * sum(leaves), 3 + len(leaves))))
    root = F(root)
    assert abs(root / 2) < 1  # unmarked leaves can have zero innovation
    return root**2 + sum((s - root / 2)**2 * F(4, 3) for s in leaves) + sum(map(abs, f[5:]))


def link_test(c2, costs):
    """Project off the four leaves, using the shifted Gram matrix."""
    M = [[v-c2 for v in row] for row in K]
    for k in range(1, 5):
        assert M[k][k] > 0
        M = [[M[i][j] - M[i][k]*M[k][j]/M[k][k] for j in range(N)]
             for i in range(N)]
    keep = (0, 5, 6)
    assert [[411*M[i][j] for j in keep] for i in keep] == [
        [172, 29, 29], [29, 208, -203], [29, -203, 208]]
    base = c2 * costs[(1, 1, 1, 1, 1, 1, 0)]
    assert base == c2 * costs[(1, 1, 1, 1, 1, 0, 1)] == F(58, 75)
    a = M[5][6] / M[5][5]
    assert M[5][5] == M[6][6] and a == F(-203, 208)
    assert M[0][5] == M[0][6] > 0
    turn = 2*M[0][5]**2/(M[0][0]*M[5][5])-1
    assert turn-a == F(411, 17888) > 0

    # With score cz at site 6, the least norm squared is base + c² z².
    # For b=1-base, subtracting (c²-b)/b from c²(1-z)²/(b-c²z²)
    # leaves (b-c²z)²/[b(b-c²z²)], minimized at z=b/c².
    b = 1-base
    z = b/c2
    assert z == F(85, 87) and 0 < z < 1 and b-c2*z*z > 0
    f2 = c2*(1-z)**2 / ((b-c2*z*z)*M[6][6]*(1-a*a))
    assert f2 == F(416, 425)
    print("Link cosine -203/208. The route via the root gains 411/17888 in cosine, f² = 416/425.")


def main():
    all_sets = list(product((-1, 0, 1), repeat=N))
    compressed = {}
    forms = {}
    for t in all_sets:
        cost, values = witness(t)
        forms[t] = (cost, values)
        if any(abs(x) > 1 for x in values):
            continue
        # Every subface can use this witness. Minimize over the witnesses.
        for f in product(*[(0, s) if s else (0,) for s in t]):
            compressed[f] = min(compressed.get(f, cost), cost)
    assert len(compressed) == len(all_sets) == 3**7
    for f in all_sets:
        assert compressed[f] == eliminate(f)
    print("Minimum costs agree on all 2,187 signed supports, including the empty set.")
    F0 = (0, 1, 1, 1, 1, 1, 1)
    c2 = F(29, 125)
    assert c2 * forms[F0][0] == F(174, 175)
    assert forms[F0][1][0] == F(8, 7)
    assert c2 * compressed[F0] == F(377, 375)
    print("Four leaves and two isolates: 174/175 < 1 < 377/375 after imposing the root slab.")
    link_test(c2, compressed)
    for cutoff in [c2, F(3, 13) - F(1, 10**6), F(3, 13) - F(1, 10**30)]:
        assert 2 * cutoff < F(1, 2)
        assert all(cutoff * v[0] != 1 for v in forms.values())
        faces = {f for f in all_sets if cutoff * compressed[f] < 1}
        missed = [f for f in all_sets if cutoff * forms[f][0] < 1 and f not in faces]
        assert all(f in faces for f in all_sets if sum(map(abs, f)) <= 2)
        if cutoff < F(3, 13):
            assert (1,) * N in faces
            assert 1 - cutoff * forms[(1,) * N][0] == (F(3, 13) - cutoff) * F(13, 3)
        else:
            assert len(missed) == 8 and F0 in missed
        print(f"c² = {cutoff}: {len(faces)} feasible (empty included), "
              f"{len(missed)} false positives from testing the shifted block alone.")


if __name__ == "__main__":
    main()
