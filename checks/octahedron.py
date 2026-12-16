"""Exact polytope inclusion and length comparison in Section 19."""
from fractions import Fraction as F
from itertools import combinations, product
from math import isqrt

if not __debug__:
    raise RuntimeError("Assertions must be enabled.")

# The generators of 6Z, with each direction taken up to sign.
axes = range(3)
signs = (-1, 1)
U = [tuple(int(k == i) + s * int(k == j) for k in axes)
     for i, j in combinations(axes, 2) for s in signs]
U += [(1, s, t) for s, t in product(signs, repeat=2)]
assert len(set(U)) == 10
assert [sum(x*x for x in u) for u in U] == [2]*6 + [3]*4

# 6A is the cube of radius 2. Clamping gives a nearest point in l1.
# The convex hull of all endpoint sums is 6Z, even with repetitions.
excesses = []
for eps in product(signs, repeat=len(U)):
    point = [sum(s*u[k] for s, u in zip(eps, U)) for k in axes]
    excesses.append(sum(max(abs(x)-2, 0) for x in point))
assert len(excesses) == 1024 and max(excesses) == 6
print("6Z lies in 6P + 6A. All 1,024 signed sums checked, maximum l1 excess over 6A = 6.")

# Ratio of (total generator length minus the cube contribution) to
# 2 sqrt(2). The correction (4/sqrt(3) - 2) is strictly positive.
def bracket(n):
    scale = 10**9
    x = isqrt(n*scale**2)
    assert x*x < n*scale**2 < (x+1)**2
    return F(x, scale), F(x+1, scale)


a, b = bracket(2)
c, d = bracket(3)
assert 4/d > 2
lower = 1 + (4/d-2)/(2*b)
upper = 1 + (4/c-2)/(2*a)
assert F(110938979, 10**8) < lower < upper < F(110938981, 10**8)
print("Octahedron comparison factor lies strictly between 1.10938979 and 1.10938981.")
