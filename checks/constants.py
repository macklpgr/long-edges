"""Exact algebra for the fixed-dimension and endpoint arguments. Requires SymPy."""
import sys
import sympy as S

if not __debug__:
    sys.exit("Run without -O to enable assertions.")

Q = S.Rational
x, u, h, t, w, z, m, a, g, total, squares, center = S.symbols(
    "x u h t w z m a g total squares center"
)

# Unit rays with nonedge distance h. Optimize the two-term forest estimate.
forest = h*(1-m**2) + 2*(2-h)*m*(1-m)
assert S.cancel(4/(4-h) - forest - (4-h)*(m-(2-h)/(4-h))**2) == 0

# Charge the leaf children of a deepest nonleaf to their parent.
before = (squares + center**2 - 2*a*center*(total+g)
          + a**2*(total**2-squares) + 2*a**2*total*g)
after = (center-a*total)**2 - 2*a*g*(center-a*total) + (1-a**2)*squares
assert S.expand(before-after) == 0
print("Forest square identities passed.")

# The small root corresponds to omega in (pi/4, pi/3), since
# sin(omega) = 2(1-x), cos(omega) = 1/(8x(1-x)).
lo, hi = Q(56990324, 10**8), Q(56990325, 10**8)
equation = 64*x**2*(1-x)**2*(1-4*(1-x)**2)-1
assert equation.subs(x,lo) < 0 < equation.subs(x,hi)
assert Q(1,2) < (2*(1-hi))**2 < (2*(1-lo))**2 < Q(3,4)
assert S.cancel(4*(1-x)**2+1/(64*x**2*(1-x)**2)-1
                +equation/(64*x**2*(1-x)**2)) == 0
print("Dimension two lower bound in (0.56990324, 0.56990325).")

# Scalar comparison, D = 3, t >= 1. Verify the lower polynomial by coefficients.
A = 2/S.sqrt(3)
residual = ((1+w)**2-(1-w)**2/4)*(A+w/2+A*w**2/2)**2-(1+w)**4
symbol = S.Symbol('r')
expanded = S.expand(residual).subs(S.sqrt(3),symbol)
assert all(v >= 0 for v in S.Poly(S.diff(expanded, symbol),w).all_coeffs())
assert Q(173,100)**2 < 3
quadratic = Q(19,100) - Q(93,100)*w + Q(5,4)*w**2
remainder = expanded.subs(symbol,Q(173,100))-w*quadratic
assert all(v >= 0 for v in S.Poly(remainder,w).all_coeffs())
assert S.discriminant(quadratic,w) < 0
assert S.simplify(S.diff(t**2/S.sqrt(t**2-h**2/4),t,2)
                  - (h**2/4)*(t**2+h**2/2)/(t**2-h**2/4)**Q(5,2)) == 0
print("D = 3 polynomial comparison and convexity passed.")

# Scalar comparison, t <= 1. D = z + 3 with z >= 0.
D = z+3
Asq = 2*(D-1)/D
leftsq = 2*(D-1)/(D+1)-(1-x**2)/2
rightsq = Asq*(1-(1/(D-1)+(1-x)/4)/2)**2
for point, factor, polynomial in (
    (0,32,z**3+32*z**2+52*z+16),
    (Q(1,2),128,17*z**3+200*z**2+276*z+16),
):
    assert S.cancel((rightsq-leftsq).subs(x,point)*factor*D*(D-1)*(D+1)
                    - polynomial) == 0
    assert all(v > 0 for v in S.Poly(polynomial,z).all_coeffs())
assert 1+(1-1/S.sqrt(2))/2 < A
assert 2-S.sqrt(2) < Q(3,5)
print("Both symbolic D-polynomials and the x = 1 endpoint passed.")


# R = 1/3 + c. Collect the two main terms and both retained errors.
v, s2, X, Y, m, c = S.symbols("v s2 X Y m c")
a = Q(1, 3)
base = m**2*(1-m)
U = base-m*v+((1-m)*(v+8*s2)-v*v/2)/9+c*v
V = base+(1-2*m)*s2+(2*m*a+a*a)*(v-s2)-2*m*X-Y+2*c*v
J = (4*v+32*s2)/9
expected = v**2/9+(1-2*m)*(Q(1,2)-J)+4*m*X+2*Y+m*(1-2*m)**2
assert S.expand(Q(1,2)-2*(U+V)+6*c*v-expected) == 0
R = a+c
Bsq = s2+R**2*(v-s2)
HB = X+s2-R*(v-s2)
assert S.expand(Bsq+2*R*HB+R**2*v-(1+R)**2*s2-2*R*X) == 0

# Exact margins in the proof by contradiction, in order of use.
c = Q(1, 10**8)
R = a+c
assert R+a < 1 and 1+R+a < 2
assert Q(40,81) < Q(1,2) and Q(20,9)*63*c < Q(1,4)
assert 1-28*c*Q(1,4) > 2*Q(49,100)
assert 4*Q(49,100)*4 > 7 and 2*4 > 7
assert Q(1,2)+6*c/4 < Q(708,1000)**2
assert (1+R)**2*7+2*R*4 < 20 and 2*(20+4)/R**2 < 432
assert 4*(1-43200*c) > 3 and 3*(Q(49,100)-Q(2,100)) > 1
assert Q(1,2)*S.sqrt(c)+4*(3+8) < 45
assert Q(708,1000)*Q(69,100) < Q(49,100)
assert 13500*S.sqrt(c) < 2 and Q(69,100)-Q(1,100)-(1+R)/2 > Q(1,100)
assert 20*c < Q(1,10**4)
print("Endpoint slack identity, squared error and rational margins passed at c = 10^-8.")



# Section 16. One deficient pair, with the first two weights grouped.
loss = (D-1)/(2*D) - (1-1/(D-2+2/(1+h)))/2
assert S.cancel(loss - h/(D*(D+(D-2)*h))) == 0
assert S.expand(x*x+u*u+2*h*x*u-(1+h)*(x+u)**2/2-(1-h)*(x-u)**2/2) == 0
print("Uniform squared-radius loss for a deficient pair passed symbolically.")
