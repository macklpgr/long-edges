"""Check the two integral chain identities used in Sections 11 and 16."""
from collections import Counter
from itertools import combinations, product
from math import comb
import sys

if not __debug__:
    sys.exit("Run without -O to enable assertions.")


def boundary(chain):
    """Simplices carry the order of their vertices, with integral coefficients."""
    result = Counter()
    for simplex, coefficient in chain.items():
        for i in range(len(simplex)):
            result[simplex[:i] + simplex[i+1:]] += (-1)**i * coefficient
    return {face: value for face, value in result.items() if value}


def cross_polytope(D):
    # Pair i has second-side vertex 2i and first-side vertex 2i+1.
    facets = {tuple(2*i + j for i, j in enumerate(bits)): (-1)**sum(bits)
              for bits in product(range(2), repeat=D+1)}
    assert not boundary(facets)
    for p in range(D+1):
        partial = {face: c for face, c in facets.items()
                   if sum(v % 2 for v in face) <= p}
        cycle = boundary(partial)
        assert not boundary(cycle)
        assert len(cycle) == (D+1) * comb(D, p)
        for face, c in cycle.items():
            assert abs(c) == 1 and sum(v % 2 for v in face) == p


def shared_face(d):
    anchors = tuple(range(d))
    v, w = d, d+1
    # The filling uses only facets containing both completion vertices.
    chain = {a+(v,w): (-1)**(sum(anchors)-sum(a))
             for a in combinations(anchors, d-1)}
    difference = {anchors+(v,): 1, anchors+(w,): -1}
    assert boundary(chain) == {a: (-1)**d*c for a,c in boundary(difference).items()}


for d in range(2, 10):
    cross_polytope(d+1)
    shared_face(d)
print("Cross-polytope slices and shared-face boundaries agree over the integers for d = 2 through 9.")
