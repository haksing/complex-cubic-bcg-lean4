#!/usr/bin/env python3
"""Standalone EXACT_CERT companion verifier for paper_max3.

All calculations use exclusively exact integers and rational numbers.
There are no floating-point or complex-analytic elliptic gamma evaluations.

Part 1 checks finite reciprocity, smoothing, boundary, sheet, incidence,
cyclotomic, primary-support and affine-lifting calculations.
Part 2 checks principal turns, all retained middle incidence equations,
ordered reconstruction, residue characters, polynomial reductions,
degree-18 comparisons and finite obstruction witnesses.
Part 3 checks moving dyadic classes, the fixed-point group and chart index.
Part 4 checks the physical R-level lattices, the norm-eleven axes,
the norm-23 witness, signed sections and both degree-18 lift domains.
Part 5 checks cubic trace boxes, ideal identities, reciprocal discriminants,
cyclic substitutions, Frobenius comparisons, characteristic-zero generator
changes, the R-level trace algebra, local valuations and degree-18 models.

The checks are explicit ArithmeticError checks and remain active under -O.
The verifier does not establish analytic identities or independently
compute the maximal orders of the relative extensions.
"""

from fractions import Fraction
from itertools import product
from math import gcd, isqrt


Q = Fraction
O = (0, 0, 0)
ONE = (1, 0, 0)
X = (0, 1, 0)
XX = (0, 0, 1)
I = (ONE, X, XX)
BAS = I
TWO = (2, 0, 0)
F283 = (1, -4, 0)
F1371 = (1, -8, -4)
F3267 = (11, 0, 0)
F108 = TWO
F588 = (1, -5, -1)
FT = (6, -3, -1)
F = (F283, F1371, F3267)
U = (X, X, (1, 4, -2))
D = ((1, -1, 0), (3, 1, 0), (5, 0, -1))
L4 = ((4, -2, 0), (0, 1, 0), (0, 0, 1))
L19 = ((19, -5, -6), (0, 1, 0), (0, 0, 1))

# Reciprocal half-arrays, including the leading coefficient.
TB = (ONE, (-3, 0, -1), (4, 1, 1))
F0 = (ONE, (-2, -1, -1), (3, -1, 0))
F4 = (ONE, (-3, -1, 0), (2, 8, 2),
      (-1, 14, 3), (-5, 16, 3))
FR = (ONE, (2, -17, 1), (-20, 157, 122),
      (-228, 1881, 403), (-114, 1026, -563))
F11 = (ONE, (-89, -27, 30), (1926, -459, -183))
P19 = (ONE, (-4348, 2834, -395),
       (10587815, -8724248, 1782164))

# The two norm-eleven generator changes and the unsquared H polynomial.
oct4 = (ONE, (-423, 3577, -162), (-11923, 93203, 68000),
        (62891, -512858, -176701), (-42279, 339013, 167644))
octr = (ONE, (64, -499, -65), (157, -690, -4767),
        (-40892, 328976, 153772), (-430394, 3264323, 3290833))
K_H = (ONE, (-2, 1, 1), (2, -2, -1),
       (-6, 29, 7), (8, -39, -14))

T0_ROWS = (
    (-3, -1, -1, 2),
    (7, -1, 1, 2),
    (-7, -1, -3, 2),
    (5, 1, 1, 2),
)
T4_ROWS = (
    (1321, 677, 181, 128),
    (-1671, -715, -187, 128),
    (-737, -253, -269, 384),
    (1677, 761, 73, 128),
    (-533, -353, -177, 128),
    (-1461, -641, -209, 128),
    (1335, 699, 171, 128),
    (-499, -263, -55, 384),
)
T11_ROWS = (
    (19101731, -18667967, 4261755, 4998096),
    (86235743, 38571813, -34963561, 1666032),
    (4331987, -5520879, 1671371, 1666032),
    (1656527, 736501, 282279, 4998096),
)

M588 = (
    ((3, -1, 1), (0, 1, 1), XX),
    ((15, -5, 7), (0, 5, 4), XX),
    ((75, -25, 67), (0, 25, 4), XX),
)
C588 = ((-1, 0, 1), (1, -2, -1), (-1, -1, -1))
E588 = ((1, -2, -2), (-1, -1, -1), (7, 0, 6),
        (-1, 5, -1), (-4, -1, 2), (5, -7, -7))
V588_NUM = (
    (-1843, -329, -145),
    (926, -110, 131),
    (1431, -297, 135),
    (-4421, -4423, -1340),
    (-46217, -4423, -1340),
    (-39899, -4423, -1340),
)


def check(ok, msg):
    if not ok:
        raise ArithmeticError(msg)


def prime(p):
    return p > 1 and all(p % i for i in range(2, isqrt(p) + 1))


def primes(n):
    return [p for p in range(2, n + 1) if prime(p)]


def dot(x, y):
    if len(x) == 3 and len(y) == 3:
        return x[0]*y[0] + x[1]*y[1] + x[2]*y[2]
    check(len(x) == len(y), "dot product dimensions")
    return sum(a*b for a, b in zip(x, y))


def add(*xs):
    return tuple(map(sum, zip(*xs)))


def sc(n, x):
    return tuple(n*a for a in x)


def sub(x, y):
    return tuple(a-b for a, b in zip(x, y))


def mod(x, p):
    return tuple(a % p for a in x)


def at(x, t):
    return x[0] + t*(x[1] + t*x[2])


def cross(v, w):
    a, b, c = v
    d, e, f = w
    return b*f-c*e, c*d-a*f, a*e-b*d


def det(m):
    a, b, c = m
    return dot(a, cross(b, c))


def tr(m):
    return tuple(zip(*m))


def adj(m):
    a, b, c = m
    return tr((cross(b, c), cross(c, a), cross(a, b)))


def mv(m, v):
    return tuple(dot(r, v) for r in m)


def mm(a, b):
    bt = tr(b)
    return tuple(mv(bt, r) for r in a)


def row(v, m):
    return mv(tr(m), v)


def mat(v, f):
    # Columns of multiplication by v in the power basis.
    x, y, z = v
    l, m, n = f
    w = (l*z, x+m*z, y+n*z)
    a, b, c = w
    return tr((v, w, (l*c, a+m*c, b+n*c)))


def mul(x, y, f=TWO):
    # The cube of the power-basis generator is f[0]+f[1]*X+f[2]*X^2.
    a, b, c = x
    d, e, h = y
    l, m, n = f
    v = c*h
    u = b*h+c*e+n*v
    return (a*d+l*u, a*e+b*d+l*v+m*u,
            a*h+b*e+c*d+m*v+n*u)


def power(x, n, f=TWO, p=0):
    check(n >= 0, "negative cubic power")
    y = ONE
    while n:
        if n % 2:
            y = mul(y, x, f)
        x = mul(x, x, f)
        if p:
            y, x = mod(y, p), mod(x, p)
        n //= 2
    return y


def norm(v, f):
    return det(mat(v, f))


def trace_cubic(v, f):
    m = mat(v, f)
    return m[0][0]+m[1][1]+m[2][2]


def quotient(x, y, f):
    m = mat(y, f)
    d = det(m)
    check(d != 0, "division by zero in cubic field")
    return sc(Q(1, d), mv(adj(m), x))


def transport(v, f, source, destination, denominator=1):
    # destination^{-1} [v] source, with an optional scalar denominator.
    check(denominator > 0, "transport denominator")
    m = mm(adj(destination), mm(mat(v, f), source))
    d = det(destination)*denominator
    check(d != 0 and all(t % d == 0 for r in m for t in r),
          "nonintegral lattice transport")
    return tuple(tuple(t // d for t in r) for r in m)


def lattice(v, f, l):
    return transport(v, f, l, l)


def integral_coordinates(m, x, denominator=1):
    d = det(m)*denominator
    check(d != 0, "singular coordinate matrix")
    w = mv(adj(m), x)
    check(all(t % d == 0 for t in w), "nonintegral ideal coordinates")
    return tuple(t // d for t in w)


def in_lattice(m, x, denominator=1):
    d = det(m)*denominator
    check(d != 0, "singular membership matrix")
    return all(t % d == 0 for t in mv(adj(m), x))


def ideal_basis(columns):
    """Canonical upper triangular column basis by integral elimination."""
    cols = list(columns)
    check(cols and all(len(v) == 3 for v in cols), "ideal generators")
    pivots = []
    for j in (2, 1, 0):
        while True:
            candidates = [v for v in cols if v[j]]
            check(candidates, "ideal rank")
            u = min(candidates, key=lambda v: abs(v[j]))
            if u[j] < 0:
                u = sc(-1, u)
            cols = [sub(v, sc(v[j] // u[j], u)) for v in cols]
            if not any(v[j] for v in cols):
                break
            cols.append(u)
        pivots = [sub(v, sc(v[j] // u[j], u)) for v in pivots]
        pivots.append(u)
    check(all(v == O for v in cols), "ideal elimination remainder")
    m = tr(pivots[::-1])
    check(det(m) > 0, "positive ideal index")
    return m


def prime_ideal(f, p, r):
    check(prime(p) and (r**3-at(f, r)) % p == 0, "degree-one prime")
    m = ideal_basis(((p, 0, 0), (-r, 1, 0), (-r*r, 0, 1)))
    check(det(m) == p, "degree-one prime norm")
    lattice(X, f, m)
    return m


def ideal_product(a, b, f):
    m = ideal_basis(mul(x, y, f) for x in tr(a) for y in tr(b))
    check(det(m) == abs(det(a)*det(b)), "ideal norm multiplicativity")
    lattice(X, f, m)
    return m


def ideal_power(a, n, f):
    check(n >= 0, "ideal exponent")
    m = I
    for _ in range(n):
        m = ideal_product(m, a, f)
    return m


def principal_ideal(v, f):
    m = ideal_basis(tr(mat(v, f)))
    check(det(m) == abs(norm(v, f)), "principal norm")
    lattice(X, f, m)
    return m


def complementary_ideal(f, p, r):
    # The complementary factor of the cubic modulo p generates p P^{-1}.
    q = (r*r-f[2]*r-f[1], r-f[2], 1)
    m = ideal_basis([sc(p, v) for v in I] + [q])
    a = prime_ideal(f, p, r)
    check(det(m) == p*p, "complementary ideal norm")
    lattice(X, f, m)
    check(ideal_product(a, m, f) == tuple(sc(p, v) for v in I),
          "complementary ideal identity")
    return m


def ideal_valuation(x, a, f):
    check(x != O and det(a) > 1, "valuation input")
    m = I
    k = 0
    bound = abs(norm(x, f))
    while True:
        m = ideal_product(m, a, f)
        if not in_lattice(m, x):
            return k
        k += 1
        check(det(m) <= bound, "valuation norm bound")


def bit(v, p):
    r = pow(v, (p-1)//2, p)
    check(r in (1, p-1), "nonunit symbol")
    return int(r != 1)


def checksum(b):
    h = 0
    for x in b:
        h = (257*h+x) % 1000000007
    return sum(b), h


def polar(c, f, l):
    i, j, k = row(c, adj(l))
    b, a = f[1:]
    v = (k-a*j-b*i, j-a*i, i)
    return norm(v, f)*det(l)


def triangle(m, f, l, den, shifts):
    delta = det(m)
    d = abs(delta)
    if not d:
        return O
    if d > 1:
        candidates = [tuple((t+d//2) % d-d//2 for t in r) for r in adj(m)]
        nonzero = [r for r in candidates if any(r)]
        check(nonzero, "nontrivial subdivision vector")
        v = min(nonzero, key=lambda r: sum(map(abs, r)))
        w = row(v, m)
        g = gcd(*w)
        check(g > 0, "subdivision content")
        w = tuple(t // g for t in w)
        if polar(w, f, l) > 0:
            w = sc(-1, w)
        result = O
        for i in range(3):
            if v[i]:
                b = m[:i] + (w,) + m[i+1:]
                check(0 < abs(det(b)) < d, "subdivision")
                result = add(result, triangle(b, f, l, den, shifts))
        return result
    axes = tr(mm(l, adj(m)))
    squares = sc(den**2, add(*(mul(x, x, f) for x in axes)))
    total = O
    for s in shifts:
        y = tuple(2*((dot(r, s)-1) % den+1)-den for r in m)
        z = row(y, axes)
        total = add(total, mul(z, sub(mul(z, z, f), squares), f))
    a, b, c = axes
    return quotient(sc(delta, total),
                    sc(48*den**3, mul(a, mul(b, c, f), f)), f)


def patch(c, d, e, v, f, l, den, shifts):
    check(all(polar(x, f, l) < 0 for x in (c, d, e, v)), "row orientation")
    return add(*(triangle(m, f, l, den, shifts)
                 for m in ((c, e, v), (c, v, d))))


def quad(f, l, c, uinv, x):
    d = row(c, lattice(uinv, f, l))
    b = lattice(x, f, l)
    return c, d, row(c, b), row(d, b)


def pal(a):
    a = tuple(a)
    return a+a[-2::-1]


def trace_polynomial(h):
    # Ascending coefficients of R in F(V)=V^m R(V+V^{-1}).
    check(h[0] == ONE, "monic reciprocal half-array")
    if len(h) == 3:
        _, b, c = h
        return (sub(c, sc(2, ONE)), b, ONE)
    check(len(h) == 5, "reciprocal degree")
    _, b, c, d, e = h
    return (add(e, sc(-2, c), sc(2, ONE)),
            sub(d, sc(3, b)), sub(c, sc(4, ONE)), b, ONE)


def rational_rows(rows):
    result = []
    for a, b, c, d in rows:
        check(d > 0, "coefficient denominator")
        result.append((Q(a, d), Q(b, d), Q(c, d)))
    return tuple(result)


def rational_mod(x, p):
    x = Q(x)
    check(gcd(x.denominator, p) == 1, "bad reduction denominator")
    return x.numerator*pow(x.denominator, -1, p) % p


def reduce_cubic(x, p, r):
    return rational_mod(at(x, r), p)


def trim(a):
    while a and not a[-1]:
        a.pop()
    return a


def remainder(a, b, p):
    a = trim([t % p for t in a])
    check(b and b[-1] % p, "polynomial divisor")
    inv = pow(b[-1], -1, p)
    while len(a) >= len(b):
        k = a[-1]*inv % p
        j = len(a)-len(b)
        for i, t in enumerate(b):
            a[i+j] = (a[i+j]-k*t) % p
        trim(a)
    return a


def irreducible(p, polynomial):
    f = list(polynomial)
    check(prime(p) and len(f) > 1 and f[-1] % p == 1,
          "irreducibility input")

    def times(a, b):
        w = [0]*(len(a)+len(b))
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                w[i+j] += x*y
        return remainder(w, f, p)

    h = [0, 1]
    n = len(f)-1
    for i in range(1, n+1):
        z = [1]
        for _ in range(p):
            z = times(z, h)
        h = z
        if 2*i <= n:
            a, b = f, h+[0, 0]
            b[1] -= 1
            b = trim([t % p for t in b])
            while b:
                a, b = b, remainder(a, b, p)
            check(len(a) == 1, "proper polynomial factor")
    check(h == [0, 1], "Frobenius degree")


class CubicAlgebra:
    """Exact quotient k[V]/(modulus), with k a cubic rational field.

    Elements are fixed-length tuples of ascending cubic coefficients.
    The modulus is monic. Coefficients may be integers or Fractions.
    """

    def __init__(self, f, modulus):
        self.f = f
        self.modulus = tuple(modulus)
        self.n = len(self.modulus)-1
        check(self.n >= 2 and self.modulus[-1] == ONE,
              "monic quotient modulus")
        self.zero = (O,)*self.n
        self.one = (ONE,)+(O,)*(self.n-1)
        self.v = (O, ONE)+(O,)*(self.n-2)

    def embed(self, x):
        return (x,)+(O,)*(self.n-1)

    def add(self, *xs):
        check(all(len(x) == self.n for x in xs), "algebra addition dimensions")
        return tuple(add(*a) for a in zip(*xs))

    def scale(self, n, x):
        return tuple(sc(n, a) for a in x)

    def scalar(self, c, x):
        return tuple(mul(c, a, self.f) for a in x)

    def sub(self, x, y):
        return tuple(sub(a, b) for a, b in zip(x, y))

    def times(self, x, y):
        n = self.n
        check(len(x) == len(y) == n, "algebra multiplication dimensions")
        w = [O]*(2*n-1)
        for i, a in enumerate(x):
            if a != O:
                for j, b in enumerate(y):
                    if b != O:
                        w[i+j] = add(w[i+j], mul(a, b, self.f))
        for i in range(2*n-2, n-1, -1):
            a = w[i]
            if a != O:
                for j, b in enumerate(self.modulus[:-1]):
                    if b != O:
                        w[i-n+j] = sub(w[i-n+j], mul(a, b, self.f))
        return tuple(w[:n])

    def product(self, values):
        result = self.one
        for x in values:
            result = self.times(result, x)
        return result

    def power(self, x, n):
        check(n >= 0, "negative quotient power")
        y = self.one
        while n:
            if n % 2:
                y = self.times(y, x)
            n //= 2
            if n:
                x = self.times(x, x)
        return y

    def value(self, polynomial, x):
        y = self.zero
        for c in reversed(polynomial):
            y = self.add(self.times(y, x), self.embed(c))
        return y

    def cleared_value(self, polynomial, numerator, denominator):
        # Evaluate denominator^degree times P(numerator/denominator).
        check(polynomial, "empty homogeneous evaluation")
        y = self.embed(polynomial[-1])
        d = self.one
        for c in reversed(polynomial[:-1]):
            d = self.times(d, denominator)
            y = self.add(self.times(y, numerator), self.scalar(c, d))
        return y

    def inverse_orbit(self, values):
        # For a full orbit of conjugates the product belongs to k.
        # Inverting this single cubic norm gives every exact inverse.
        values = tuple(values)
        check(len(values) == self.n, "denominator orbit length")
        total = self.product(values)
        check(all(c == O for c in total[1:]) and total[0] != O,
              "nonzero denominator orbit norm")
        inverse_norm = quotient(ONE, total[0], self.f)
        inverses = []
        for i, x in enumerate(values):
            other = self.product(values[:i]+values[i+1:])
            y = self.scalar(inverse_norm, other)
            check(self.times(x, y) == self.one, "quotient inverse")
            inverses.append(y)
        return tuple(inverses)

    def reduction(self, x, p, r):
        return tuple(reduce_cubic(a, p, r) for a in x)


def cubic_determinant(m, f):
    n = len(m)
    check(n > 0 and all(len(r) == n for r in m), "cubic determinant dimensions")
    if n == 1:
        return m[0][0]
    terms = []
    for i, x in enumerate(m[0]):
        minor = tuple(r[:i]+r[i+1:] for r in m[1:])
        terms.append(sc((-1)**i, mul(x, cubic_determinant(minor, f), f)))
    return add(*terms)


def reciprocal_discriminant(h, f):
    r = trace_polynomial(h)
    a = CubicAlgebra(f, r)
    derivative = tuple(sc(i, r[i]) for i in range(1, len(r)))
    dr = a.value(derivative, a.v)
    columns = tuple(a.times(dr, a.power(a.v, i)) for i in range(a.n))
    disc_r = sc((-1)**(a.n*(a.n-1)//2), cubic_determinant(columns, f))

    def endpoint(t):
        v = O
        for c in reversed(r):
            v = add(sc(t, v), c)
        return v

    endpoints = mul(endpoint(2), endpoint(-2), f)
    return mul(endpoints, mul(disc_r, disc_r, f), f)


def run_part1_unified_reciprocity():
    F = Fraction
    I, X2 = ONE, XX

    def grid(A):
        d = abs(det(A))
        if A[0] == I and A[1] == X:
            i, j, z = A[2]
            return [(r, s, (i*r+j*s) % d)
                    for r, s in product(range(d), repeat=2)]
        todo = [O]
        seen = {O}
        cols = list(zip(*A))
        for t in todo:
            for c in cols:
                w = mod(add(t, c), d)
                if w not in seen:
                    seen.add(w)
                    todo.append(w)
        check(len(todo) == d*d, "grid index")
        return todo

    def planes():
        for p in primes(37):
            s = p*(p-1)//2
            bad = 0
            residues = set()
            for u, v in product(range(1, p), repeat=2):
                weights = [0]*p
                for i, j in product(range(p), repeat=2):
                    weights[(u*i+v*j) % p] += i*j
                m = dot(range(p), weights)
                for c in range(p):
                    b = (s**3-p*m) % (p**3)
                    residues.add(b)
                    bad += int(b != 0)
                    m += s*s-p*weights[p-1-c]
                check(m == dot(range(p), weights), "plane cycle")
            if p == 2:
                check(residues == {1, 7}, "two")
            elif p == 3:
                check(bad == 8 and residues == {0, 9, 18}, "three")
            else:
                check(bad == 0, "prime smoothing")
                H, A = (p-1)//2, (p*p-1)//8
                check(A % 3 == 0, "half sum")
                for k in range(-6, 7):
                    for d in range(-2*p, 2*p+1):
                        if k and gcd(p*k, d) == 1:
                            t = k*A+k*d*(A//3)+sum(d*i//p for i in range(1, H+1))
                            check(pow(d, H, p) == (1-2*(t % 2)) % p, "zero sign")

    def turns(A, rel, q, v, start, step, orbit, expected):
        # Lower cell, numerator start - t*step*v and denominator step*q.
        D = det(A)
        d = abs(D)
        U = [sc(D//d, cross(A[i-2], A[i-1])) for i in range(3)]
        cells = grid(A)
        P = mul(mul(U[0], U[1], rel), U[2], rel)
        h = d*q*step
        sq = O
        good = 0
        for u in U:
            sq = add(sq, mul(u, u, rel))
            prim = tuple(a//gcd(*u) for a in u)
            good += int(mod(cross(prim, v), q) == O)
        check(good == (1 if q == 29 and d == 1 else 3), "generating axes")
        vals = []
        for t in range(q):
            shift = sub(start, sc(step*t, v))
            b = [dot(r, shift) for r in A]
            total = O
            for w in cells:
                z = O
                for i in range(3):
                    z = add(z, sc(2*((b[i]+q*step*w[i]) % h)-h, U[i]))
                total = add(total, mul(z, sub(mul(z, z, rel), sc(h*h, sq)), rel))
            vals.append(sc(D//d, total))
        tests = [[1], orbit, range(1, q)] if q == 29 else [range(1, q)]
        check(len(tests) == len(expected), "turn count")
        for inds, answer in zip(tests, expected):
            num, den = answer
            y = O
            for i in inds:
                y = add(y, sub(vals[i], vals[0]))
            check(sc(den, y) == sc(6*(2*h)**3, mul(P, num, rel)),
                  "Bernoulli turn")

    def moving():
        u, R = (1, 3, -3), (19, 15, 12)
        v, w = (9, 26, 1), (4, 3, 1)
        check(mul(u, R) == I and power(sub(X, I), 3) == u, "unit")
        for p, a, b in [(29, 26, v), (5, 3, w)]:
            check(mod(sub(mul(X, b), sc(a, b)), p) == O, "eigenline")
        check(mod(mul(u, v), 29) == mod(sc(23, v), 29), "line scalar")
        G = [[i*pow(23, j, 29) % 29 for j in range(7)] for i in (1, 2, 4, 8)]
        check(G[0] == [1, 23, 7, 16, 20, 25, 24], "orbit")
        exps = [0]*29
        for orbit in G:
            for i in orbit:
                exps[i] += 1
                exps[0] -= 1
        check(exps == [-28]+[1]*28, "moving Euler exponents")
        check(1+len(G)*len(G[0]) == 29, "zero cell")
        tail = [(1, 0, -9), (0, 1, -26)]
        turns([(0, 0, -1)]+tail, TWO, 29, v, sc(29, I), 3, G[0], [
            ((-1878750, -2768142, -382199), 1756008),
            ((221010, 329778, 41251), 15138),
            ((21042, 31962, 3353), 1044)])
        turns([(1, 1, -64)]+tail, TWO, 29, v, sc(29, I), 3, G[0], [
            (sc(-70, I), 29), (sc(10, I), 1), (sc(-35, I), 1)])
        for r, n in [((-1, -2, 0), -1), ((-1, -1, 1), 0)]:
            turns([r, (-1, 0, 2), (0, 1, -2)], F283, 3, (2, 2, 1),
                  (15, 3, 3), 4, [], [(sc(n, I), 3)])
        C, D = tail[0], (0, -1, -32)
        M = [mul(R, b) for b in BAS]
        end = C
        for i in range(7):
            check(C == end, "path join")
            end = tuple(dot(C, b) for b in M)
            for y, base in [(cross(C, D), (-9, 32, -1)),
                            (cross(D, end), (-3411, 2848, -89))]:
                check(y == mul(power(u, i), base) and gcd(*y) == 1, "axis")
                for p, b, q, a in [(5, w, 29, v), (29, v, 5, w)]:
                    x = sub(y, sc(y[2], b))
                    check(mod(x, p) == O and y[2] % p, "generation")
                    small = (x[0]//p, x[1]//p, y[2])
                    other = (a[0]-b[0], a[1]-b[1], p)
                    check(gcd(*small) == 1 and mod(small, q) != O,
                          "divided axis")
                    check(mod(cross(small, other), q) == O, "other line")
            C, D = end, tuple(dot(D, b) for b in M)
        r = sub(power(u, 7), I)
        check(mod(r, 3) == O and mod(mul(r, v), 29) == O, "fixed shifts")

    def boundary():
        g, s, t = (2, 4, 3), (-3, 1, 0), (2, -1, -1)
        a = sub(X, I)
        check(mod(sub(mul(g, X), sc(3, g)), 5) == O and gcd(*g) == 1,
              "axis five")
        for p, b, d, e in [(5, s, 2, -4), (10, add(s, sc(5, I)), -3, -1)]:
            check(add(b, sc(d, I)) == a and
                  mul(a, t) == add(sc(3, b), sc(p*(1 if p == 5 else -1), I)),
                  "matrix")
            rows = [g]
            for v in [b, t]:
                y = mul(g, v)
                check(mod(y, p) == O, "period membership")
                rows.append(tuple(z//p for z in y))
            check(det(rows) == e, "period index")
            for i in range(3):
                check(gcd(*cross(rows[i-1], rows[i])) == (2 if p == 5 else 1),
                      "content")
        check(pow(-3, 2, 5) == 4, "primitive sign")
        char = {(1, 0, 0, 1): 0}
        queue = list(char)
        for m in queue:
            a, b, c, d = m
            for r, delta in [((a, a+b, c, c+d), 1), ((b, -a, d, -c), -3)]:
                y = mod(r, 12)
                t = (char[m]+delta) % 12
                if y not in char:
                    char[y] = t
                    queue.append(y)
                check(char[y] == t, "eta character")
        check(len(queue) == 1152 and char[(3, 1, 5, 2)] == 10 and
              char[(3, 11, 10, 9)] == 9, "eta")
        for a, b, c, d in queue:
            for p in (1, 5, 7, 11):
                check(char[mod((a, b*p, c*p, d), 12)] ==
                      p*char[(a, b, c, d)] % 12, "eta conjugation")

    def sheets():
        count = 0
        for K in range(1, 16):
            for l in range(1, K+1):
                if gcd(l, K) == 1:
                    for a, b in product(range(K), repeat=2):
                        ex = [sum(((-j) % K+(-s) % K)//K for s in (a, b)) % 2
                              for j in range(K)]
                        c = sum(ex) % 2
                        xi = [-1]*K
                        xi[0] = 0
                        j = 0
                        for i in range(K):
                            k = (j-l) % K
                            y = (xi[j]+c-K*ex[j]) % (2*K)
                            check(xi[k] in (-1, y), "sheet recurrence")
                            xi[k] = y
                            j = k
                        check(min(xi) >= 0, "sheet orbit")
                        count += 1
                        if (a, b, l) == (0, 1, 1):
                            if K == 4:
                                check(xi == [0, 3, 6, 1], "four sheets")
                            if K == 2:
                                for j in range(2):
                                    check((xi[j-1]+xi[(-j-1) % 2]-2*c) % 4 == 2*j,
                                          "dyadic sign")
        check(count == 8453, "wrap count")
        for K, l, c, g, E, left, right in [
                (2, 1, 5, 1, -4, -6, 2),
                (4, 1, 2, 1, -2, -4, 0),
                (5, 3, 3, 2, -2, -5, -1)]:
            v = pow(l, -1, K)
            for t, expected in [(-1, (left, -c, c)), (1, (right, c, c))]:
                j = 1-t*l
                x = (0, 1-j, t)
                y = (0, E+g*(t+v*j), -1)
                arg = add(x, sc(t, y))
                check(arg[1] % K == 0 and arg[2] == 0, "log period")
                inc = (-arg[1]-j+t*v*g*j, t*c, c)
                check(inc == expected, "log increment")
            check(left+right == -2*(1+g), "increment sum")
        for x, xp, y, yp in product(range(2), repeat=4):
            r, s = x*yp-xp*y, x*y-xp*yp
            check(s-r == (x+xp)*(y-yp) and r+s == (x-xp)*(y+yp), "gauge")
        for target, table in [
                (1, [(-1, -1), (4, 1), (9, 0)]),
                (-2, [(2, -1), (7, 1), (12, 0)]),
                (0, [(3*i, 0) for i in range(5)])]:
            seen = set()
            for i, r in table:
                for j in (0, 1):
                    x = (2*i, 5*r-15*j, 5*r)
                    y = (2*i-10*r, 10*i-15*r+15*j, -5*r)
                    diff = add(x, y) if target else sub(x, y)
                    check(mod(diff, 30) == mod(sc(6*target, I), 30),
                          "elliptic projection")
                    seen.add((x[0] % 30, x[2] % 15, (x[1]-x[2]) % 30))
            check(len(seen) == (6 if target else 10), "lift classes")

    def jumps():
        # Laurent coefficients after removal of beta**t times g0 squared.
        for t, r, goal, vert in [
                (1, 1, {2: 1}, 2),
                (1, -1, {-1: 2, -2: -1}, -2),
                (-1, -1, {0: 1}, 0)]:
            coeff = {}
            prev = 0
            for n in range(-4, 5):
                idx = int(n > max(0, t))
                if n == 0:
                    idx = int(r < 0)
                if n == t:
                    idx = int(r > 0)
                b = r*(int(n > 0)+int(n <= t))
                if idx != prev:
                    coeff[b] = coeff.get(b, 0)+idx-prev
                if n == (1 if t == 1 else 0):
                    check(b == vert, "vertical residue")
                prev = idx
            check(coeff == goal, "reflected collision")
        for r, s in product((-2, -1, 1, 2), repeat=2):
            if r*s < 0:
                for i, j, cut in product(range(-2, 3), range(-2, 3), range(-4, 5)):
                    coeff = [0]*9
                    prev = 0
                    for n in range(-6, 7):
                        idx = int(r < 0) if n in (i, j) else int(n >= cut)
                        b = r*int(n > i)+s*int(n <= j)
                        coeff[4+b] += idx-prev
                        prev = idx
                    target = 4+max(r, s)
                    check(coeff == [int(k == target) for k in range(9)],
                          "mixed jumps")

    def conv(v, p):
        n = len(v)
        r = [0]*n
        nz = [(i, x) for i, x in enumerate(v) if x]
        for i, x in nz:
            for j, y in nz:
                r[(i+j) % n] += x*y
        return [x % p for x in r]

    def primary():
        for q, A, B, e, x, d, k, D, w in [
                (53, 1, 0, 9, 86380, 26, 7, 47, 6625),
                (37, 0, 1, 5, 29168, 9, 7, 6, 44548),
                (31, 0, 2, 2, 8471, 5, 3, 2, 8122),
                (29, 3, 3, 3, 7971, 7, 4, 24, 23142),
                (41, 2, 6, 1, 20121, 10, 3, 2, 62197),
                (5, 3, 7, 1, 41, 1, 4, 3, 40)]:
            f = (1, -B, -A)
            disc = A*A*B*B-4*B**3+4*A**3-27-18*A*B
            check((6*k*disc) % q and (x**3+A*x*x+B*x-1) % (q**3) == 0,
                  "Hensel")
            check([t for t in range(q) if (t**3+A*t*t+B*t-1) % q == 0] ==
                  [x % q], "type")
            check(min(i for i in range(1, q) if pow(x, e*i, q) == 1) == d,
                  "order")
            check(min(i for i in range(1, 9) if power(X, e*i, f, 2) == I) == k,
                  "dyadic order")
            check(det([I, power(X, 2*k*e, f, q),
                       power(X, 4*k*e, f, q)]) % q == D, "index")
            for t in (1, k):
                b, c, h = sub(power(X, e*d*t, f, q), I)
                check((b-h*(B+x*(A+x))) % q or (c-h*(A+x)) % q, "complement")
            check(pow(x, e*d, q**3)-1 == w and w % q == 0, "depth")
            if q == 41:
                check(w == 37*q*q, "depth two")
        for q, h, size in [(5, 1, 4), (5, 2, 3), (5, 3, 3),
                           (7, 2, 4), (11, 2, 6), (17, 2, 9), (41, 2, 21)]:
            Q0 = q**h
            n = (Q0+1)//2
            v = [0]*Q0
            b = 1
            for i in range(n+1):
                v[i] = (-1)**(n-i)*b % q
                b = b*(n-i)//(i+1)
            check(conv(v, q) == [0]*Q0, "full square")
            step = Q0//q
            rows = [v[i::step] for i in range(step) if any(v[i::step])]
            check(rows and all(sum(int(x != 0) for x in r) == size for r in rows),
                  "support")
            for r in rows:
                for j in range((q-1)//2):
                    check(sum(x*pow(i, j, q) for i, x in enumerate(r)) % q == 0,
                          "moment")
            if Q0 in (289, 1681):
                check(len(rows) == (q+3)//2 and conv(v[::step], q) == [1]*q,
                      "early restriction")
        for a, b, c in product(range(5), repeat=3):
            v = [(a+b*i+c*i*i) % 5 for i in range(5)]
            if all(v):
                invs = [pow(x, -1, 5) for x in v]
                if sum(invs) % 5 == 0 and dot(invs, range(5)) % 5 == 0:
                    check(b == c == 0, "reciprocal rigidity")

    def pair(A, L, N):
        D = det(A)
        d = abs(D)
        e = D//d
        b = [dot(L, cross(A[i-2], A[i-1])) for i in range(3)]
        B = b[0]*b[1]*b[2]
        v = pow(e*b[2], -1, N)
        tab = []
        for t in range(N):
            y = 0
            for i, j in product(range(1, N), repeat=2):
                h = (-t-e*(b[0]*i+b[1]*j))*v
                y += e*i*j*((h+v) % N-h % N)
            tab.append(y)
        z = 0
        K = [0]*3
        for w in grid(A):
            r = [x or d for x in w]
            s = e*dot(b, r)
            check(s % d == 0, "character lift")
            z += tab[(s//d) % N]
            for i in range(3):
                K[i] += (2*r[i-2]-d)*(2*r[i-1]-d)
        q0 = (3*sum(b)**2-dot(b, b))//2
        main = F((N-1)*((N-2)*D*D+3*D*sum(b)-q0), 12*N*B)
        corr = sum(F((1-N)*(K[i]-d*d), 4*N*d*d*b[i]) for i in range(3))
        val = F(z, N**3)
        check(gcd((main+corr-val).denominator, N) == 1, "local pair formula")
        return val, main, corr

    def pairs():
        A = [(0, 1, 0), (1, 0, 0), (5, 7, 10)]
        check(pair(A, X2, 6) == (F(-11, 36), F(37, 252), F(-1, 6)),
              "nonsaturated")
        check(pair(BAS, (1, 1, 1), 6) == (F(5, 72), F(5, 72), 0), "saturated")
        count = [0]*4
        L = (1, -1, 1)
        for d in range(1, 17):
            for i, j in product(range(d), repeat=2):
                if gcd(i, j, d) == 1:
                    for n in (2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 17, 18, 25):
                        if gcd((d-i)*(-d-j), n) == 1:
                            r, m, c = pair([I, X, (i, j, d)], L, n)
                            count[0] += 1
                            count[1] += int(gcd(i, d)*gcd(j, d) != 1)
                            count[2] += int(gcd((r-m).denominator, n) != 1)
                            count[3] += int(r != m+c)
        check(count == [6217, 2717, 2444, 5588], "localized coverage")

    def scaled(i, t, rev, a, V, p, sign):
        z = V[7]
        i = min(i % 8, (-i) % 8)
        if i > 2:
            i, rev = 4-i, not rev
        if t in (0, 8):
            return -a*z if i == 0 else z
        if i == 2:
            return sign**(t % 2)*z
        if t < 0:
            t, rev = -t, not rev
        if t > 8:
            t, rev = t-8, not rev
        t = min(t, 8-t)
        k = 4*i+t-1
        x = (V[0], V[1], V[2], V[3], V[4], V[5], 1, V[6])[k]
        if k in (1, 4):
            rev = not rev
        return z*z*pow(x, -1, p) % p if rev else x

    def affine(a, V, p, sign=1):
        def y(i, t):
            return scaled(i, t, False, a, V, p, sign)

        out = []
        for i in (0, 1):
            for t in range(1, 5):
                b = y(i, t)**2+scaled(i, t, True, a, V, p, sign)**2
                b += (1+a)*sum(y(i, t+m)*y(i, t-m) for m in range(1, 8))
                b += (1-a)*sum(y(i+l, t)*y(i-l, t) for l in range(1, 4))
                out.append(b % p)
        return out

    def solve(A, b, p):
        n = len(A)
        M = [list(r)+[x] for r, x in zip(A, b)]
        d = 1
        for j in range(n):
            choices = [i for i in range(j, n) if M[i][j] % p]
            check(choices, "singular Jacobian")
            k = min(choices)
            if k != j:
                M[k], M[j] = M[j], M[k]
                d = -d
            d = d*M[j][j] % p
            M[j] = mod(sc(pow(M[j][j], -1, p), M[j]), p)
            for i in range(n):
                if i != j:
                    M[i] = mod(sub(M[i], sc(M[i][j], M[j])), p)
        return d, [r[-1] for r in M]

    def witness():
        p, a = 311, 121
        V = [24, 57, 93, 81, 189, 122, 205, 0]
        check((3*a*a+10*a+11) % p == 49 and (a**3+5*a*a+11*a-1) % p == 0,
              "simple prime")
        base = affine(a, V, p*p)
        check(mod(base, p) == (0,)*8, "affine reduction")
        cols = []
        for j in range(8):
            W = list(V)
            W[j] += p
            diff = sub(affine(a, W, p*p), base)
            check(mod(diff, p) == (0,)*8, "Jacobian difference")
            cols.append([t//p % p for t in diff])
        J = list(zip(*cols))
        check(J == [
            (48, 241, 0, 112, 46, 0, 0, 132),
            (150, 114, 129, 0, 0, 265, 0, 73),
            (150, 0, 4, 0, 0, 0, 0, 132),
            (258, 224, 300, 162, 0, 0, 249, 0),
            (0, 0, 0, 0, 189, 0, 0, 186),
            (0, 0, 0, 0, 122, 244, 0, 132),
            (0, 0, 0, 0, 0, 130, 267, 303),
            (0, 0, 0, 0, 88, 223, 99, 232)], "Jacobian")
        m = p
        for level in range(2, 8):
            a = (a-(a**3+5*a*a+11*a-1)*pow(3*a*a+10*a+11, -1, m*p)) % (m*p)
            b = affine(a, V, m*p)
            check(all(x % m == 0 for x in b), "lift divisibility")
            d, step = solve(J, [-x//m for x in b], p)
            check(d == 178, "Jacobian determinant")
            V = add(V, sc(m, step))
            m *= p
            W = [(-x if i in (1, 3, 5, 6, 7) else x) for i, x in enumerate(V)]
            check((a**3+5*a*a+11*a-1) % m == 0, "cubic lift")
            check(affine(a, V, m) == affine(a, W, m, -1) == [0]*8, "both signs")
            if level == 2:
                check(a == 31532 and
                      V == (73109, 15918, 22485, 54817, 11385, 88446, 33793, 74951),
                      "digit")
            check(V[7] % (p*p) == 241*p and all(x % p for x in V[:7]),
                  "nonunit branch")
        vals = []
        for t in range(1, 5):
            x = scaled(0, t, False, a, V, m, 1)
            check(x % (p**3) != 0, "valuation precision")
            vals.append(int(x % p == 0)+int(x % (p*p) == 0)-1)
        check(vals == [-1, 1, -1, -1], "affine valuations")
        for x, y in product(range(2), repeat=2):
            if x*y % 2 == 0 and (x*x+y*y) % 2 == 0:
                check(x == y == 0, "dyadic infinity")
        return vals[-1]

    def charts(value):
        f = (-2, -6, -4)
        v, e = (1, 0, -2), (1, 1, 0)
        D = [I, sc(2, X), sc(4, X2)]
        check(power(e, 4, f) == (1, 2, 0) and
              det([mul(v, b, f) for b in BAS]) == 41, "unit and norm")
        check(1-2*12**2 == -7*41 and (12**3+4*12**2+6*12+2) % 41 == 0,
              "chart prime")
        G = [[mul(r, s, f)[2] for s in D] for r in D]
        check(det(G) == -64 and all(all(y % 4 == 0 for y in r) for r in G),
              "trace dual")
        units = set(product([1, 3], range(4), range(4)))
        resid = 0
        for l in (0, 1):
            ts = []
            for i in range(4):
                w = mul(power(v, l, f), power(e, i, f), f)
                for r, s in product((1, 3), (0, 2)):
                    representative = mod(mul(w, (r, s, 0), f), 4)
                    check(representative in units, "distinct dyadic representatives")
                    units.remove(representative)
                t = 4*w[0] % 16
                ts.append(t)
                if l:
                    check((w[0]+12*w[1]+144*w[2]) % 41 == 0 and
                          (1+24*29) % 41 == 0, "second chart")
                resid -= value if t == 4 else -value
            check(ts == [4, 4, 4, 12], "indices")
        check(len(units) == 0 and resid == 4, "averaged residual")
        f = (1, -11, -5)
        for c, d, g, h, k, T0, B0 in [
                (1, 0, 0, 0, 0, 30, -3),
                (41, 25, 23, 29, 11, -10026, -1307)]:
            S = sc(F(1, c), sub(X, sc(d, I)))
            V = sc(F(1, 16*c), (16*h-17, -6, -1))
            W = sc(F(1, 8*c), (8*k+7, 4, 1))
            m, n = (1+(d-1)*h)//c, (1+(d+1)*k)//c
            check((d*g-1) % c == 0 and
                  mul(X, V, f) == add(V, add(sc(m, I), sc(h, S))), "fixed")
            check(mul(X, W, f) == sub(add(sc(n, I), sc(k, S)), W), "anti")

            def quadratic(U, l, m, b):
                z = sc(-c, mul(X, mul(U, U, f), f))
                return sc(F(1, 2), add(add(z, sc(2*b*l, U)),
                                      add(sc(l*l, S), sc((m-l)**2, I))))

            P, Q0 = quadratic(V, h, m, 1), quadratic(W, k, n, -1)
            C = add(sc(-c, mul(X, mul(V, W, f), f)),
                    add(sub(sc(k, V), sc(h, W)), sc(h*k, S)))
            check(sub(sub(sc(64, P), sc(8, V)), sc(16, Q0)) == sc(T0, I),
                  "Theta")
            check(sc(8, sub(C, Q0)) == sc(B0, I) and (T0-2*B0) % 8 == 4,
                  "middle sign")

    def quadpow(x, n, p, A, B):
        a, b = x
        u, v = 1, 0
        while n:
            if n % 2:
                u, v = (a*u+A*b*v) % p, (a*v+b*u+B*b*v) % p
            a, b = (a*a+A*b*b) % p, (2*a*b+B*b*b) % p
            n //= 2
        return u, v

    def group(x, y):
        return 4*((x//4+(-1)**((x//2) % 2)*(y//4)) % 3)+((x % 4) ^ (y % 4))

    def arithmetic():
        for q, t in [(11, 0), (29, 24), (47, 29)]:
            a = sub(X, I)
            check(det([I, power(a, 24), power(a, 48)]) % q == t, "exclusions")
        vals = []
        for x in [(22, 0), (0, 22), (-22, -22)]:
            check(quadpow(x, 3, 29, -1, -1) == (5, 0), "cube root")
            a, b = sub(x, (-1, -1))
            c, d = quadpow(sub(x, (0, 1)), 29*29-2, 29, -1, -1)
            vals.append(quadpow((a*c-b*d, a*d+b*c-b*d), 30, 29, -1, -1))
        check(vals == [(1, 0), (12, 0), (17, 0)], "prolongations")
        for p in (29, 47):
            b = pow(2, -1, p)
            good = quadpow((3*b, b), p+1, p, 5, 0) == (1, 0)
            check(good == (p == 47) == (pow(5, (p-1)//2, p) == p-1),
                  "density witness")
            check(quadpow((0, 1), p+1, p, -1, -1) == (1, 0), "cyclotomic")
        H = range(12)
        inv = [min(y for y in H if group(x, y) == 0) for x in H]
        counts = {0: 0, 3: 0, 6: 0}
        for mask in range(1, 4096, 2):
            V = [i for i in H if (mask >> i) % 2]
            if all(group(i, j) in V for i, j in product(V, repeat=2)):
                C = [i for i in V if all(group(group(y, i), inv[y]) in V for y in H)]
                k = sum((i//2) % 2 for i in C)
                check((F(k, 6) > F(1, 2)) == (len(V) == 12), "strict threshold")
                counts[k] += 1
        check(counts == {0: 13, 3: 2, 6: 1}, "normal cores")
        for r, p, x in [(3, 241, 235), (5, 131, 39), (7, 127, 37),
                        (11, 9923, 6556), (13, 859, 844), (17, 4523, 4187),
                        (23, 19597, 18730), (29, 7193, 4897), (31, 8867, 805)]:
            check(prime(p) and (x**3+4*x-1) % p == 0, "auxiliary prime")
            t = (p-1)//r
            check(r*t == p-1 and pow(x, t, p) == 1 and pow(1-x, t, p) != 1,
                  "Kummer")
            roots = [y for y in range(p) if (y*y-x) % p == 0]
            check(len(roots) == 2, "quadratic split")
            for y in roots:
                z = (1-x)*(pow(x, -1, p)+y)*pow(2, -1, p)
                check(pow(z*z-4, (p-1)//2, p) == p-1, "quadratic residue")
        check(mul(sub(I, X), (5, 1, 1), F283) == sc(4, I), "annihilator")
        check([4//gcd(4, n) for n in (1, 2)] == [4, 2], "division grid")
        w = (1, 2, 0)
        check(det([I, w, mul(w, w, (-1, -3, -2))]) == 8, "nonmaximal order")

    def norm71():
        f = F3267
        g, a, R = (27, -25, 10), (1, 4, -2), (89, 40, 18)
        check(mul(a, R, f) == I and mod(sub(mul(g, X, f), sc(33, g)), 71) == O,
              "stress axis")
        check(min(i for i in range(1, 19)
                  if pow(dot(R, (1, 5, 25)), i, 19) == 1) == 9, "nine translates")
        L = [(19, 0, 0), (-5, 1, 0), (-25, 0, 1)]
        sets = []
        for n, d, b, idx in [(71, 14, 66, 304), (142, -57, 137, 76)]:
            B = [g]
            for top in [sub(a, sc(d, I)), sub(sc(b, I), R)]:
                w = mul(g, top, f)
                check(mod(w, n) == O, "chart membership")
                B.append(tuple(t//n for t in w))
            m = -det(B)
            check(m == 19*idx and all(dot(t, (1, 5, 25)) % 19 == 0 for t in B),
                  "chart index")
            U = [cross(B[i-1], B[i-2]) for i in range(3)]
            queue = [O]
            seen = {O}
            for x in queue:
                for y in L:
                    w = mod(add(x, [dot(t, y) for t in U]), m)
                    if w not in seen:
                        seen.add(w)
                        queue.append(w)
            check(len(queue) == idx, "full cosets")
            cells = set()
            for j in range(9):
                off = [dot(t, sc(-1, power(R, j, f))) for t in U]
                for x in queue:
                    r, s, t = mod(add(x, off), m)
                    if idx == 304:
                        r, s, t = mod((r-s-t, 2*s, 2*t), m)
                        check(r % 4 == s % 4 == t % 4 == 0, "refinement")
                        r, s, t = r//4, s//4, t//4
                    cells.add((j, r, s, t or 1444))
            sets.append(cells)
        check(sets[0] == sets[1] and len(sets[0]) == 684, "stress refinement")

    def bridge_turn(A, f):
        # Coordinates in the basis (4,2+t,t squared).
        D = det(A)
        d = abs(D)
        h = 4*d
        U = []
        ss = O
        P = I
        for i in range(3):
            x, y, z = sc(D//d, cross(A[i-2], A[i-1]))
            b = (4*x+2*y, y, z)
            U.append(b)
            P = mul(P, b, f)
            ss = add(ss, mul(b, b, f))
        cols = [tuple(v[j]-v[0] for v in A) for j in (1, 2)]
        check(A[0] == (-1, -1, -1), "first row")
        queue = [O]
        seen = {O}
        for w in queue:
            for col in cols:
                r = mod(add(w, col), d)
                if r not in seen:
                    queue.append(r)
                    seen.add(r)
        check(len(queue) == d, "bridge grid")
        total = O
        for i in range(d):
            base = [(4*i+1)*v[0] for v in A]
            for w in queue:
                z = O
                for j in range(3):
                    z = add(z, sc(2*((base[j]+4*w[j]) % h)-h, U[j]))
                total = add(total, mul(z, sub(mul(z, z, f), sc(h*h, ss)), f))
        rows = [mul(P, x, f) for x in BAS]
        a, b, c = zip(*rows)
        return sc(F(D//d, 6*(2*h)**3*det(rows)), mul(total, cross(b, c), f))

    def probe():
        f = FT
        R = (5, 2, 1)

        def bridge_row(x):
            out = []
            for t in [(4, 0, 0), (2, 1, 0), X2]:
                a, b, c = mul(t, x, f)
                check((a-2*b) % 4 == 0, "matrix integrality")
                out.append(-(a-2*b)//4-b-c)
            return tuple(out)

        values = []
        for x in [(-1, 2, 1), (5, -2, -2), (-1, 8, -1)]:
            u = bridge_row(mul(x, R, f))
            t = add(bridge_turn([bridge_row(I), bridge_row(x), u], f),
                    bridge_turn([bridge_row(I), u, bridge_row(R)], f))
            values.append(sc(det([mul(x, z, f) for z in BAS]), t))
        P = sub(sc(17, values[1]), sc(9, values[0]))
        check(sc(576, P) == (13701, 63, 17), "probe anchor")
        check(sc(F(305184, 3179), values[2]) == (-222915, 16695, 4505),
              "bridge turn")
        return sub(sc(2, values[2]), sc(3180, P))

    def bridge():
        f = FT
        rows = []
        roots = {}
        for p in primes(3000):
            if p >= 5:
                for t in range(p):
                    if (t**3+t*t+3*t-6) % p == 0:
                        roots.setdefault(p, []).append((len(rows), t))
                        rows.append((p, t))
        n = len(rows)
        check(n == 413, "labels")
        factors = {}
        for p in roots:
            factors[p] = (p, 1)
            for q in roots:
                if p < q:
                    factors[p*q] = (p, q)
        parent = list(range(n+1))

        def root(i):
            while i != parent[i]:
                parent[i] = parent[parent[i]]
                i = parent[i]
            return i

        edges = set()
        for y in product(range(-50, 51), range(-24, 25), range(-14, 15)):
            n0 = det([mul(y, x, f) for x in BAS])
            if n0 in factors:
                ids = []
                for p in factors[n0]:
                    if p == 1:
                        ids.append(n)
                    else:
                        ids.append(min(i for i, t in roots[p]
                                       if dot(y, (1, t, t*t)) % p == 0))
                i, j = ids
                edges.add((i, j))
                parent[root(i)] = root(j)
        check(len(edges) == 2701 and len(set(root(i) for i in range(n+1))) == 3,
              "forest")
        l, u = rows.index((11, 6)), rows.index((17, 11))
        y = (-1, 8, -1)
        check(det([mul(y, x, f) for x in BAS]) == 11*17**2, "bridge norm")
        check(dot(y, (1, 6, 36)) == 11 and
              dot(y, (1, 215, 215**2)) == -154*289, "bridge factors")
        check((215**3+215**2+3*215-6) % 289 == 0 and 215 % 17 == 11,
              "double root label")
        diff = probe()
        check(diff == sc(-80285, I), "bridge residual")
        bits = [int(pow(t+2, (p-1)//2, p) == p-1) for p, t in rows]
        check(bits[l] == 1 and bits[u] == 0 and root(u) != root(l), "reference")
        check([sum(int(root(i) == root(j)) for i in range(n+1))
               for j in (n, l, u)] == [103, 100, 211], "components")
        for ref, wrong, z, h in [(0, 0, 213, 804611817),
                                 (1, 0, 212, 995019),
                                 (1, 1, 206, 500358384)]:
            vec = [b ^ (ref*int(root(i) == root(u))) ^
                   (wrong*int(root(i) == root(l))) for i, b in enumerate(bits)]
            val = 0
            for b in vec:
                val = (257*val+b) % 1000000007
            check(val == h and sum(vec) == z and
                  (vec[l]+2*vec[u]) % 2 == 1-wrong, "reanchoring")

    def newton():
        b = [1, 6, 15, 20, 15, 6, 1]

        def moments(e, n):
            t = [0]
            for k in range(1, n+1):
                z = (-1)**(k+1)*k*e[k]
                t.append((z+sum((-1)**(i+1)*e[i]*t[k-i]
                                for i in range(1, k))) % 31)
            return t[1:]

        for r, nextval in enumerate([12, 7, 4, 8, 5, 0]):
            e = [x if i <= r else 2*x for i, x in enumerate(b)]
            v = [16*e[6-i] % 31 for i in range(7)]
            check(moments(e, r+1) == [6]*r+[nextval] and
                  moments(v, 5-r) == [6]*(5-r), "short window")
        for r in range(7):
            check([x for x in range(1, 31) if (x*b[6-r]-b[r]) % 31 == 0] == [1],
                  "full window")

    def cyclo():
        B = [(4, -5, 1), (8, -2, -3), (2, 3, -4),
             (2, -1, -1), (5, 1, -2), (0, 4, -3)]
        D = [(-342, -2334, 2067), (2922, -2664, 273), (3025, -379, -1604),
             (126, -852, 597), (1956, -1584, 24), (2807, -161, -1639)]
        e, z = (1, 0, 0, 0, 0, 0), (0, 1, 0, 0, 0, 0)
        for p, c in [(29, 26), (53, 18), (109, 57)]:
            def cyclic_mul(u, v):
                t = [0]*11
                for i, j in product(range(6), repeat=2):
                    t[i+j] += u[i]*v[j]
                for i in range(10, 5, -1):
                    t[i-3] -= t[i]
                    t[i-6] -= t[i]
                return mod(t[:6], p)

            def pw(x, n):
                y = e
                while n:
                    if n % 2:
                        y = cyclic_mul(x, y)
                    x, n = cyclic_mul(x, x), n//2
                return y

            def ev(A, l):
                y = sc(0, e)
                for i, x in enumerate(A):
                    y = add(y, sc(dot(x, (1, c, c*c)), pw(z, l*i)))
                return mod(sc(pow(3, -1, p), y), p)

            check((c**3-2) % p == 0 and pw(z, 9) == e, "cyclotomic input")
            labels = (1, 7, 4, 8, 2, 5)
            for l in labels:
                u, v = ev(B, l), ev(D, l)
                w = mod(sc(-1, pw(z, 5*l)), p)
                check(cyclic_mul(u, ev(B, 8*l)) ==
                      cyclic_mul(v, ev(D, 8*l)) == e, "inertia")
                check(pw(u, p) == ev(B, p*l) and pw(v, p) == ev(D, p*l),
                      "all factors F")
                check(pw(v, 5) == cyclic_mul(ev(D, 5*l), pw(u, 18)), "anchor")
                if p == 29:
                    check(cyclic_mul(pw(w, 7), pw(v, 3)) ==
                          cyclic_mul(pw(u, 5), ev(B, 5*l)), "model U29")
                if p == 53:
                    check(cyclic_mul(pw(w, 5), pw(v, 3)) == e, "model U53")
            if p == 109:
                a = [16**i for i in range(6)]
                check([dot(ev(B, l), a) % p for l in labels] ==
                      [107, 22, 43, 54, 5, 71], "model F")
                check([dot(ev(D, l), a) % p for l in labels] ==
                      [79, 44, 59, 69, 57, 85], "model Y")
        lifts, images, ker = set(), set(), set()
        for a, b in product(range(54), range(18)):
            x = mod((4*a, 4*a+12*b, -8*a-12*b), 216)
            y = (pow(4, b, 109), pow(4, -a, 109))
            lifts.add(x)
            images.add(y)
            if y == (1, 1):
                ker.add(x)
        check((len(lifts), len(images)) == (972, 324), "lift counts")
        check(ker == {O, (72, 72, 72), (144, 144, 144)},
              "historical kernel")

    planes()
    moving()
    boundary()
    sheets()
    jumps()
    primary()
    pairs()
    charts(witness())
    arithmetic()
    newton()
    norm71()
    bridge()
    cyclo()
    print("EXACT_CERT Part 1 finite reciprocity checks passed.")


def run_part2_explicit_models_and_obstructions():
    def grid(m):
        d = abs(det(m))
        cols = tr(m)
        a = [O]
        seen = {O}
        for x in a:
            for v in cols:
                y = tuple((t+h) % d for t, h in zip(x, v))
                if y not in seen:
                    a.append(y)
                    seen.add(y)
        check(len(a) == d*d, "cell count")
        s = tuple(r[0] // 4 for r in m)
        return sum(((x+s[0]) % d)*((y+s[1]) % d)*((z+s[2]) % d)
                   for x, y, z in a)

    def probe(k, x):
        check(k == FT, "t coordinates")
        c, d, y, v = quad(FT, L4, (-1, 0, 2), (5, 2, 1), x)
        n = norm(x, FT)
        r = patch(c, d, y, v, FT, L4, 4, ((-1, 0, 0),))
        e = 2-at(x, 2) % 4
        z = add(sc(Q(e-n, 576), (13701, 63, 17)), sc(-2*n, r))
        check(abs(e) == 1 and z[0].denominator == 1 and
              z == sc(int(z[0]), ONE), "nonintegral bridge turn")
        if x == (-1, 8, -1):
            check(n == 3179 and at(x, 6) == 11 and at(x, 215) == -154*289,
                  "bridge factors")
            check((215**3-at(FT, 215)) % 289 == 0, "Hensel root")
            check(mul(x, (122, 117, 133), FT) == sc(n, (2, -1, 0)), "bridge axis")
            check(r == sc(Q(1, 305184), (222915, -16695, -4505)), "bridge value")
            check((det((c, y, v)), det((c, v, d))) == (531, -9),
                  "bridge determinants")
            check((grid((c, y, v)), grid((c, v, d))) == (5246961026085, 4968),
                  "third moments")
            check(z[0] == -80285, "bridge sign")
        return int(z[0])

    def incidence(j):
        f = (F[0], FT, F[2])[j]
        labels = [(p, t) for p in range(5, 3001)
                  if prime(p) and (j != 2 or p != 19)
                  for t in range(p) if (t**3-at(f, t)) % p == 0]
        n = len(labels)
        ref = [bit(at(D[j], t-int(j == 1)), p) for p, t in labels]
        check((n, *checksum(ref)) == ((412, 209, 17386085),
                                      (413, 213, 804611817),
                                      (413, 214, 428653700))[j],
              "reference vector")
        roots = {}
        for i, (p, t) in enumerate(labels):
            roots.setdefault(p, []).append((i, t))
        norms = {p: (p, 1) for p in roots}
        norms.update({p*q: (p, q) for p in roots for q in roots if p > q})
        g = [[] for _ in range(n+1)]
        edges = {}
        box = ((50, 24, 12), (50, 24, 14), (95, 45, 20))[j]
        for x in product(*(range(-b, b+1) for b in box)):
            m = norm(x, f)
            if m in norms:
                p, q = norms[m]
                a = next(i for i, t in roots[p] if at(x, t) % p == 0)
                b = n if q == 1 else next(i for i, t in roots[q] if at(x, t) % q == 0)
                if (a, b) not in edges:
                    edges[a, b] = x
                    g[a].append((b, x))
                    g[b].append((a, x))
        check(len(edges) == (3358, 2701, 10568)[j], "edge count")
        comp = {}
        sizes = []
        c = labels.index((17, 11)) if j == 1 else 0
        for u in (n, c, *range(n)):
            if u not in comp:
                queue = [u]
                comp[u] = u
                for a in queue:
                    for b, x in g[a]:
                        if b not in comp:
                            comp[b] = u
                            queue.append(b)
                sizes.append(len(queue))
        check(sizes == ([208, 205], [103, 211, 100], [197, 217])[j],
              "component ranks")
        check(n+1-len(sizes) == (411, 411, 412)[j], "incidence rank")
        if j != 1:
            return

        k = FT
        i = labels.index((11, 6))
        bridge_x = (-1, 8, -1)
        check(comp[i] == i and comp[c] == c, "independent constraints")
        check(sum(b == n for a, b in edges) == 102, "singleton equations")
        flip = [bit(t-1, p) for p, t in labels]
        check(flip == [int(comp[h] == c) for h in range(n)], "section change")
        check(sum(a*b for a, b in zip(flip, ref)) == 106, "flipped negatives")

        # Every retained column receives its own principal-turn calculation.
        # No sign is inferred from the reference vector or a forest path.
        reference = ref+[0]
        signs = {}
        for (a, b), y in edges.items():
            rhs = probe(k, y) % 2
            check(rhs == (reference[a] ^ reference[b]),
                  "principal incidence sign at %r" % (y,))
            signs[a, b] = rhs
        check(len(signs) == 2701 and sum(signs.values()) == 1331,
              "all retained principal signs")

        # Kruskal order from the paper, with the constant vertex numbered n.
        # The initial box enumeration is lexicographic in the retained column.
        parent = list(range(n+1))

        def root(a):
            while parent[a] != a:
                parent[a] = parent[parent[a]]
                a = parent[a]
            return a

        forest = [[] for _ in range(n+1)]
        selected = []
        ordered = sorted(edges.items(),
                         key=lambda item: (-abs(item[0][0]-item[0][1]), item[1]))
        for (a, b), y in ordered:
            u, v = root(a), root(b)
            if u != v:
                parent[u] = v
                rhs = signs[a, b]
                selected.append((a, b, y, rhs))
                forest[a].append((b, rhs))
                forest[b].append((a, rhs))
        check(len(selected) == 411 and
              len({root(a) for a in range(n+1)}) == 3, "ordered forest rank")
        check(all(root(a) == root(b) for a, b in edges), "forest spans every edge")
        odd_forest = sum(rhs for a, b, y, rhs in selected)
        check(odd_forest == 205, "ordered forest odd signs")

        bridge_rhs = probe(k, bridge_x) % 2
        physical_pin = ref[c] ^ flip[c]
        check(ref[c] == 0 and physical_pin == bridge_rhs == 1, "physical pins")
        check(odd_forest+physical_pin+bridge_rhs == 207,
              "ordered reconstruction odd signs")
        check(root(n) != root(i) and root(n) != root(c) and root(i) != root(c),
              "three independent component roots")

        def solve(seed, bug):
            bits = {}

            def fill(start, value):
                check(start not in bits, "dependent pin")
                bits[start] = value
                todo = [start]
                for a in todo:
                    for b, rhs in forest[a]:
                        if b not in bits:
                            bits[b] = bits[a] ^ rhs
                            todo.append(b)
                        else:
                            check((bits[a] ^ bits[b]) == rhs, "forest consistency")

            fill(n, 0)
            check(len(bits) == 103, "rank 411")
            fill(c, seed)
            check(len(bits) == 314 and i not in bits, "rank 412")
            fill(i, (bits[c] ^ bridge_rhs) if bug else bridge_rhs)
            check(len(bits) == n+1, "rank 413")
            check(all((bits[a] ^ bits[b]) == rhs
                      for (a, b), rhs in signs.items()), "reconstructed equations")
            return [bits[h] for h in range(n)]

        b0 = solve(0, False)
        b1 = solve(physical_pin, False)
        bad = solve(physical_pin, True)
        check(b0 == ref, "signed-section reconstruction")
        check(b1 == [a ^ b for a, b in zip(ref, flip)], "physical bits")
        check([a ^ b for a, b in zip(b1, bad)] ==
              [int(comp[h] == i) for h in range(n)], "weight 100")
        check(checksum(b1) == (212, 995019) and
              checksum(bad) == (206, 500358384), "reference-one regression")

    def residue_test():
        rows = (((5, 2), (17, 15), (19, 3), (31, 24)),
                ((17, 10), (13, 2), (11, 5), (29, 10)),
                ((5, 1), (11, 0), (17, 12), (23, 10)))
        for j, f in enumerate(F):
            masks = []
            for p, t in rows[j]:
                check((t**3-at(f, t)) % p == 0, "probe ideal")
                values = (-1, 2, at(U[j], t), at(D[j], t))
                masks.append(sum(bit(v, p) << k for k, v in enumerate(values)))

            def kernel(r):
                return [z for z in range(16)
                        if all((z & m).bit_count() % 2 == 0 for m in r)]

            check(masks == ([6, 8, 7, 5], [4, 14, 11, 6], [6, 3, 8, 9])[j],
                  "Legendre matrix")
            check(kernel(masks[:3]) == [0, (6, 10, 7)[j]] and
                  kernel(masks) == [0], "rank")
            r = (149, 45, 211)[j]
            h = (2, 4, 2)[j]
            check((r**3-at(f, r)) % 256 == 0 and
                  at(D[j], r) % (4 << h) == 3 << h, "dyadic")

            def reduce4(v):
                x, y, z = v
                return ((x-z*(r*r-f[2]*r-f[1])) % 4,
                        (y-z*(r-f[2])) % 4)

            squares = {reduce4((a*a, 2*a*b, b*b))
                       for a, b in product(range(4), repeat=2)}
            check(reduce4(D[j]) not in squares, "complementary nonsquare")

    def size(gens, f, extra=False):
        def rep(x):
            z = mod(x, 8)
            check(norm(x, f) % 2 == 1, "residue unit")
            return z+(tuple(bit(at(x, r), 19) for r in (5, 16, 17)) if extra else ())

        gs = [rep(x) for x in gens]
        q = [rep(ONE)]
        group = set(q)
        for x in q:
            for y in gs:
                z = mod(mul(x[:3], y[:3], f), 8)
                z += tuple(i ^ j for i, j in zip(x[3:], y[3:]))
                if z not in group:
                    group.add(z)
                    q.append(z)
        return len(group)

    def principal_tests():
        for j, (f, l, c, ai, s, t, xs, targets) in enumerate((
            (F[0], I, (0, -1, 0), (4, 0, 1), (-5, -1, -1), (-9661, 11, -1),
             [(2, 1, 0), (2, 0, -1), (2, -2, 1), (1, 2, 0)],
             [897, 3588, 1827, 1294]),
            (F[1], ((3, 0, 1), (0, 3, 2), (0, 0, 1)),
             (0, -3, 2), (8, 4, 1), (-4, -1, -1), (13781, 97, 17),
             [(1, -6, 0), (2, 2, 1), (2, -5, -2), (498, 241, 60),
              (0, 3, 2), (9, 8, 0)],
             [-2329, -1233, -5801, -1904164, -1435, -87364]))):
            gs = [X, mul(xs[0], xs[0], f)]
            check(size(gs, f) == 12, "initial subgroup")
            for h, (x, target) in enumerate(zip(xs, targets)):
                n = norm(x, f)
                e = 2-at(x, 1) % 4
                r = patch(*quad(f, l, c, ai, x), f, l, 4, (s,))
                res = add(sc(Q(e-n, (192, 576)[j]), t), sc(-2*n, r))
                check(res == sc(target, ONE), "principal residual")
                if h < 4:
                    gs.append(x)
                    check(size(gs, f) == 24 << h, "principal subgroup")
                if h != 3:
                    root = next(i for i in range(n)
                                if (i**3-at(f, i)) % n == at(x, i) % n == 0)
                    check(prime(n) and bit(at(D[j], root), n) == target % 2,
                          "principal symbol")
                else:
                    check(n == (25, 83521)[j] and target % 2 == 0, "reference power")
        v = sub((9, 8, 0), mul((0, 3, 2), XX, F[1]))
        check(all(a % 2 == 0 for a in v) and sum(v) % 8 == 0, "thin collision")
        f = F[2]
        xs = [(14, 6, 3), (10, -2, -1), (5, -2, 0),
              (-13, 6, 0), (9, 4, 2), (-6, 2, 1), X]
        shifts = tuple((-pow(9, i, 19), 0, 0) for i in range(9))
        turns = []
        for x in xs:
            q = quad(f, L19, (-47, 16, 19), (89, 40, 18), x)
            turns.append(patch(*q, f, L19, 19, shifts))
        rho = add(sc(175, turns[4]), sc(-198, turns[6]), sc(-18172, ONE))

        # M6 uses the actual chart turns just computed above.
        r71, r11 = turns[0], turns[6]
        check(sc(114, rho) == (-2006832, 4, 5), "norm-19 calibration")
        check(sc(8094, r71) == (-44817, 140, 175), "M6 norm-71 chart")
        check(sc(1254, r11) == (-3300, 20, 25), "M6 norm-11 chart")
        check(sub(sc(10, rho), sc(22, r11)) == sc(-175980, ONE),
              "M6 norm-11 residual")
        check(sub(sc(70, rho), sc(142, r71)) == sc(-1231479, ONE),
              "M6 norm-71 residual")
        check(add(sc(-71, r71), sc(77, r11)) == sc(Q(381, 2), ONE),
              "M6 relative turn")

        targets = (-1231479, -2326127, -669143, -3133329,
                   -457712, -6867347, -175980)
        for i, x in enumerate(xs):
            n = norm(x, f)
            e = 1-2*bit(at(x, 5), 19)
            check(n == (71, 131, 37, 179, 25, 389, 11)[i], "probe norm")
            check(add(sc(n-e, rho), sc(-2*n, turns[i])) == sc(targets[i], ONE),
                  "norm-19 turn")
            if i != 4:
                r = (33, 49, 21, 32, 0, 119, 0)[i]
                check((r**3-11) % n == at(x, r) % n == 0, "local root")
                check(bit(5-r*r, n) == targets[i] % 2, "norm-19 symbol")
            check(size([U[2]]+xs[:i+1], f, True) == 24 << i, "three local signs")
        check(mul((27, -25, 10), xs[0], f) == sc(71, (3, 2, 1)), "norm-71 axis")
        return rho, r71, r11

    def fields():
        for d, m, r, y in (
            (108, 6, 3**13, 2529990231179046912),
            (588, 6, 27, 1115906277282951168),
            (283, 4, 16, 102627966736),
            (1371, 8, 256, 3195505752003102093371433216),
            (1371, 8, 81, 1011077991844731521730805041),
            (3267, 4, 64, 7290822276961344),
            (3267, 4, 361, 41124794405985081)):
            check(d**m*r == y, "tower discriminant")
        for m, d, n in ((3**9, 1, 2187), (81, 12, 30233088),
                        (49, 12, 1626379776)):
            check(m**(3 if m == 3**9 else 6)*d**9 ==
                  n*n*(27 if m == 49 else 3**13), "tensor index")
        f = F[2]
        t, c = (89, 27, -30), (1924, -459, -183)
        v = sub(mul(t, t, f), sc(4, c))
        w = (-12, -81, 39)
        check(v == mul(mul(w, w, f), (5, 2, 1), f), "trace discriminant")
        check(norm(w, f) == 16*81*61, "pure norm")
        check(trace_polynomial(F11) == (c, sc(-1, t), ONE),
              "F11 trace equation")

        def laurent(a, b, n):
            return ((a[0]+n*b[0]) % 2, a[1]+n*b[1], a[2]+n*b[2])

        minus = (1, 0, 0)
        a0, a1, c0, c1 = (0, -5, 1), (1, -1, -5), (1, -10, 0), (1, 0, -10)
        check(laurent(laurent(minus, c1, 1), a1, -2) == (0, 2, 0),
              "first square")
        check(laurent(laurent(minus, a0, 2), c0, -1) == (0, 0, 2),
              "second square")

        # Reductions of the printed reciprocal presentations.
        for h, base, p, r, expected in (
            (TB, F283, 5, 2, (1, 3, 0, 3, 1)),
            (F0, F283, 5, 2, (1, 2, 1, 2, 1)),
            (F11, F3267, 5, 1, (1, 4, 4, 4, 1)),
            (P19, F3267, 17, 12, (1, 14, 6, 14, 1)),
            (F4, F1371, 11, 6, (1, 2, 1, 4, 1, 4, 1, 2, 1)),
            (oct4, F1371, 11, 6, (1, 5, 6, 5, 8, 5, 6, 5, 1))):
            check((r**3-at(base, r)) % p == 0, "presentation reduction place")
            v = tuple(at(a, r) % p for a in pal(h))
            check(v == expected, "printed reciprocal reduction")
            irreducible(p, v)

        # Additional reciprocal irreducibility witnesses from the original
        # comparison data. The quartic is evaluated at a=3 modulo 19.
        # The two octics use the supplied coefficient arrays at residue 7
        # modulo 11. They are separate from the F4 and A reductions at a=6.
        auxiliary = (
            (19, 3, F283, (ONE, (2, -1, -1), (1, 2, -1)),
             (1, 9, 17, 9, 1)),
            (11, 7, FT, (ONE, (-6, 9, -3), (-16, -17, 23), (-23, -43, 48)),
             (1, 9, 2, 4, 2, 9, 1)),
            (11, 7, FT, (ONE, (3, 3, 0), (2, 1, -1), (1, 3, 7)),
             (1, 2, 4, 2, 4, 2, 1)),
        )
        for p, r, base, h, expected in auxiliary:
            check((r**3-at(base, r)) % p == 0, "auxiliary reduction place")
            v = tuple(at(a, r) % p for a in pal(h))
            check(v == expected, "auxiliary reciprocal coefficients")
            irreducible(p, v)

        for p, r, expected in ((11, 7, (6, 1, 5, 10, 1)),
                               (53, 30, (2, 22, 50, 40, 1))):
            a = r-1
            check((r**3-at(FT, r)) % p == (a**3-at(F[1], a)) % p == 0,
                  "field change")

            def trace_reduction(h):
                return tuple(at(q, a) % p for q in trace_polynomial(h))

            y = trace_reduction(octr)
            check(y == expected and trace_reduction(FR) != y, "relative generator")
            if p == 11:
                irreducible(p, y)
            else:
                check((r**3-at(F[1], r)) % p == 46, "wrong coordinate")
                check(trace_reduction(FR) == (43, 47, 18, 32, 1), "raw trace")
                check(sum(b*34**i for i, b in enumerate(y)) % p == 0, "lift root")
                check(sum(i*y[i]*34**(i-1) for i in range(1, 5)) % p == 14,
                      "derivative")
                check((34**2-4) % p == 39 and bit(39, p) == 1, "nonsquare")

        # K(X)K(-X)=F_R(X^2), independently of the trace-algebra construction.
        h = pal(K_H)
        w = [O]*17
        for i, a in enumerate(h):
            for j, b in enumerate(h):
                w[i+j] = add(w[i+j], sc((-1)**j, mul(a, b, F[1])))
        check(tuple(w[::2]) == pal(FR) and all(r == O for r in w[1::2]),
              "cube signs")

    def comparators():
        f = F108
        a = (-1, 1, 0)
        units = ((1, 0, 1), (1, 2, 0), (1, 1, 2))
        c = (-1, 1, -1)
        ai = (1, 1, 1)
        check(mul(a, ai, f) == ONE, "108 closing unit")
        check(tuple(norm(x, f) for x in units) == (5, 17, 23), "108 probe norms")
        check(row(c, mat(ai, f)) == (-1, -2, -1), "108 closing row")
        check(tuple(row(c, mat(x, f)) for x in units) ==
              ((-2, -1, 1), (1, -1, -5), (-2, -4, 1)), "108 comparison rows")

        def turn(x, i):
            s = (-1, 0, 0)
            for _ in range(i):
                s = mul(s, units[0], f)
            shifts = (s, mul(s, a, f), mul(s, mul(a, a, f), f))
            return sc(-norm(x, f), patch(*quad(f, I, c, ai, x), f, I, 3, shifts))

        x, y, z = [turn(v, 0) for v in units]
        x1, x2 = turn(units[0], 1), turn(units[0], 2)
        check((sc(108, x), sc(108, x1), sc(108, x2), sc(36, y), sc(27, z)) ==
              ((-137, 2, -21), (-73, -14, -15), (7, -22, -9),
               (-83, -2, -29), (-248, -1, -27)), "108 printed turns")
        phase1 = add(z, sc(-1, x), sc(-1, y))
        phase2 = add(sc(25, x), sc(5, x1), x2, sc(-7, y))
        check(phase1 == sc(Q(-101, 18), ONE), "phase 7")
        check(phase2 == sc(Q(-170, 9), ONE), "phase 2")
        check(phase1[0] % 1 == Q(7, 18) and phase2[0] % 1 == Q(2, 18),
              "108 original embedding")
        conjugates = (-phase1[0], -phase2[0])
        check(conjugates == (Q(101, 18), Q(170, 9)),
              "108 conjugate turns")
        check(tuple(t % 1 for t in conjugates) == (Q(11, 18), Q(8, 9)) ==
              tuple(Q(e, 18) % 1 for e in (-7, -2)),
              "108 conjugate phase exponents")

        f = F588
        v = []
        check(mul(X, (5, 1, 1), f) == ONE, "588 closing unit")
        for j, e in enumerate(E588):
            i = j if j < 3 else 0
            l, c = M588[i], C588[i]
            b = lattice((5, 1, 1), f, l)
            r = patch(c, row(c, b), e, row(e, b), f, l, 3, ((-1, 0, 0),))
            v.append(sc(5 if j < 3 else 61, r))
        check(tuple(sc(2916, w) for w in v) == V588_NUM,
              "588 all six oriented turn numerators")
        t = add(sc(25, v[0]), sc(5, v[1]), v[2])
        check(add(sc(11, t), sc(-21, add(v[0], v[3]))) ==
              sc(Q(-635, 6), ONE), "carry")
        check([sc(6, sub(v[i], v[3])) for i in (4, 5)] ==
              [sc(-86, ONE), sc(-73, ONE)], "61 shifts")
        check((2-21*5) % 6 == 5, "published carry")
        for w, rule in ((6, lambda a, b: (a-b) % 2 == 0),
                        (18, lambda a, b: (b-3*a) % 18 == 0)):
            p = set(product(range(w), repeat=2))
            actual = {(a, b) for a, b in p if
                      (75*a-(21 if w == 6 else 7)*b) % w == 0}
            check(len(actual) == 18 and actual ==
                  {(a, b) for a, b in p if rule(a, b)}, "twists")
        return tuple(v)

    def obstructions():
        for p in (3, 5, 7, 11, 13, 17, 19):
            failures = 0
            for b, c, d in product(range(p), range(1, p), range(1, p)):
                m = sum(i*j*((b+c*i+d*j) % p)
                        for i in range(p) for j in range(p))
                v = (p*(p-1)//2)**3-p*m
                failures += int(v % (p**3) != 0)
                if (b, c, d) == (1, 1, 1) and p in (3, 7):
                    check(v == (-9 if p == 3 else -686), "plane numerator")
            check(failures == (8 if p == 3 else 0), "prime smoothing")
        check(Q(37, 252)-Q(1, 6)-Q(-11, 36) == Q(2, 7), "local remainder")

        def b3(x):
            return x**3-Q(3, 2)*x**2+Q(1, 2)*x

        f = F[1]
        a = (4, 1, 0)
        diff = sc((b3(Q(1, 5))-b3(Q(2, 7)))*Q(1, 6), mul(X, mul(a, a, f), f))
        check(diff == sc(Q(1, 85750), (61, 488, 244)), "predecessor")
        r = (10, 12, 10)
        cycle = []
        while r not in cycle:
            cycle.append(r)
            r = mod(mul(X, r, f), 35)
        word = [Q((j-4*k) % 35, 35) for i, j, k in cycle]
        check(r == cycle[0] and len(word) == 589, "matched cycle")
        check(sum(b3(t)-b3(word[i-1]) for i, t in enumerate(word)) == 0,
              "cyclic sum")
        f = F108

        def defect(m, indexes):
            grid29 = tuple((27*i-29, -9*i, 3*i) for i in indexes)
            base = triangle(m, f, I, 87, ((-29, 0, 0),))
            return add(triangle(m, f, I, 87, grid29), sc(-len(indexes), base))

        bad = tuple(sc(-1, r) for r in I)
        good = ((-1, -3, 0), (0, -1, -3), (-3, 0, -2))
        check(defect(bad, range(1, 29)) == sc(Q(1, 60552), (-65926, 38080, 47443)),
              "bad path")
        check(defect(good, range(1, 29)) == sc(2, ONE), "good path")
        check(defect(good, (1,)) == sc(Q(-11, 29), ONE), "raw translation")
        orbit = [pow(23, j, 29) for j in range(7)]
        check(len(set(orbit)) == 7 and pow(23, 7, 29) == 1 and
              defect(good, orbit) == O, "orbit")
        check(det(((2, 4, 3), (0, -2, -1), (-2, 0, 0))) == -4, "coarse periods")
        check(det(((2, 4, 3), (1, 1, 1), (-1, 0, 0))) == -1, "primitive periods")
        for k in range(1, 16):
            for b in range(1, k+1):
                if gcd(b, k) == 1:
                    sheet = [[(r, t) for r in range(k) for t in range(k)
                              if (r-b*t) % k == j] for j in range(k)]
                    for j in range(k):
                        grid0 = set(sheet[j])
                        check({(r, (t+1) % k) for r, t in sheet[(j+b) % k]} ==
                              grid0, "tau")
                        check({((r+1) % k, t) for r, t in sheet[(j-1) % k]} ==
                              grid0, "sigma")
                        check({(k-1-r, k-1-t) for r, t in grid0} ==
                              set(sheet[(b-1-j) % k]), "reflection")
        check([(2+((j+1) % 2)+((1-j) % 2)) % 4 for j in range(2)] == [0, 2],
              "relative signs")
        z = Q(1, 2)
        check(z-z*z+z != 1 and 2*z-z*z-1 == -(z-1)**2, "denominator jumps")
        f = F[0]
        t = [ONE]
        for _ in range(6):
            t.append(mul(t[-1], X, f))
        residual = add(quotient(add(t[4], sc(3, t[6])), (1, -1, 0), f),
                       quotient(add(t[4], sc(5, t[6])), (1, 1, 0), f),
                       sc(2, t[5]))
        check(residual == (-14, 50, 28), "singular Laurent")
        words0 = ((1, 0), (1, 0), (-2, 0))
        pairs = [(sum(w),) for w in words0]
        for i in range(3):
            for j in range(i):
                for k in (0, 1):
                    pairs.append(tuple(words0[i][r]+words0[j][r ^ k]
                                       for r in (0, 1)))
        check(sum(t > 0 for w in pairs for t in w) == 7, "pair multiplicities")
        check(2*sum(t > 0 for w in words0 for t in w) == 4, "origin contact")
        for j, words in enumerate((((-47, 5), (2, 10), (13, 17)),
                                   ((-24, 8), (0, 8), (0, 8)))):
            a, b = ((0, 4), (4, 8))[j]
            args = [(a*x+(1+b)*y, x+a*y, y)
                    for pair in words for x, y in (pair, pair[::-1])]
            check(add(*args) == O, "balance")
            for i, t in enumerate(args):
                check(not any(u % 24 for u in sub(mul(t, X, F[j]), args[i ^ 1])),
                      "match")
                check(all(any(u % 24 for u in add(t, s)) for s in args),
                      "ordered exclusions")
                for sign in (-1, 1):
                    check(any(u % 24 for u in mul(t, (sign, 1, 0), F[j])),
                          "fixed grid")
        for p in (17, 41):
            a = [1]
            for _ in range((p*p+1)//2):
                a = [(x-y) % p for x, y in zip([0]+a, a+[0])]

            def square(c, n):
                h = [0]*n
                for i, x in enumerate(c):
                    for j, y in enumerate(c):
                        h[(i+j) % n] += x*y
                return [x % p for x in h]

            check(not any(square(a, p*p)) and square(a[::p], p) == [1]*p,
                  "restriction")
            groups = [a[b::p] for b in range(p) if any(a[b::p])]
            check(len(groups) == (p+3)//2, "occupied cosets")
            for g in groups:
                check(sum(bool(x) for x in g) == (p+1)//2, "support")
                for d in range((p-1)//2):
                    check(sum(x*i**d for i, x in enumerate(g)) % p == 0, "moments")
        check([(6+(-1)**i*(i+1)*v) % 31
               for i, v in enumerate((6, 15, 20, 15, 6, 1))] ==
              [12, 7, 4, 8, 5, 0], "short windows")
        f = (-1, -3, -2)
        a = (1, 2, 0)
        small_order = tr((ONE, a, mul(a, a, f)))
        check(det(small_order) == 8 and a[1] % 2 == 0, "unit order")
        check(not in_lattice(small_order, X) and
              in_lattice(small_order, sc(2, X)), "small-order displacement")
        for s, k in ((1, 4), (2, 2)):
            v = quotient(sc(s, ONE), D[0], F[0])
            u = {tuple(z % 1 for z in mul(x, v, F[0]))
                 for x in product(range(4), repeat=3)}
            check(len(u) == k and
                  all(t % 1 == 0 for t in mul(v, (3, 0, 1), F[0])), "annihilator")
        a = 31532
        y = (73109, 15918, 22485, 54817, 11385, 88446, 33793, 74951)
        check((a**3+5*a*a+11*a-1) % 311**2 == 0 and
              (3*a*a+10*a+11) % 311 != 0, "311 base")
        check([t % 311 for t in y] == [24, 57, 93, 81, 189, 122, 205, 0] and
              y[-1] == 241*311, "supplied second digit")
        check(gcd(178, 311) == 1, "reported Jacobian determinant")

        def quartic(t):
            return 311**4*t**4-2*t*t+1

        check(quartic(33) % 311 == 0 and (-4*33) % 311 != 0,
              "independent simple root")
        t = 33
        for i in range(1, 7):
            n = 311**i
            check(quartic(t) % n == 0, "independent Hensel input")
            t += n*((-(quartic(t)//n)*pow(-4*t, -1, 311)) % 311)
            check(quartic(t) % (311*n) == 0 and t % 311 == 33,
                  "independent branch")
        check(t == 144168751860227896 and 0 <= t < 311**7,
              "printed quartic Hensel root modulo 311^7")
        check(all(x*u or (x*x+u*u) % 2 or x+u == 0
                  for x, u in product(range(2), repeat=2)), "dyadic boundary")
        vals = set()
        for i in (12, 17):
            check((i*i+1) % 29 == 0, "fourth root")
            vals.add(pow((1+i*58)*pow(1-i*58, -1, 29), 30, 29))
            vals.add((3+3*i)*pow(3-3*i, -1, 29) % 29)
        check(vals == {1, 12, 17} and {pow(x, 4, 29) for x in vals} == {1},
              "prolongations")
        check({pow(x, 29, 29) for x in vals} == vals, "rigidity")
        check([p for p in (5, 11) if p % 4 == 3] == [11], "half-density classes")
        d = (0, 1, 1, 2)
        check(4 % 6 != 0 and (4-sum((-1)**i*x for i, x in enumerate(d))) % 6 == 0,
              "alternation")
        check(gcd(222, 17**4-1) == 6, "sixth-root ambiguity")
        check({a for a in product(range(6), repeat=4)
               if all((a[j]+a[(j+1) % 4]) % 6 == 0 for j in range(4))} ==
              {(t, -t % 6, t, -t % 6) for t in range(6)}, "kernel")

    def additional_tests():
        s = (-5, -1, -1)
        shifts = tuple(add(sc(3, s), sc(4*i, (2, 2, 1))) for i in range(3))
        for r, q in (((-1, -2, 0), Q(1, 3)), ((-1, -1, 1), 0)):
            m = (r, (-1, 0, 2), (0, 1, -2))
            check(add(triangle(m, F[0], I, 12, shifts),
                      sc(-3, triangle(m, F[0], I, 4, (s,)))) == sc(q, ONE),
                  "norm-three triangle")
        for m, q in ((((1, 0, 0), (1, 2, 0), XX), 2),
                     ((ONE, X, (1, 1, 2)), 1)):
            g = {mod(mv(m, x), 2) for x in product(range(2), repeat=3)}
            check(sum(x == y == 0 for x, y, z in g) == q, "paired projection")
        f = (-2, -6, -4)
        reps = [(1, b, c) for b, c in product(range(2), range(4))]
        units = [(a, b, 0) for a, b in product((1, 3), (0, 2))]
        image = {mod(mul(r, u, f), 4) for r in reps for u in units}
        check(len(image) == 32 and all(norm(x, f) % 2 for x in image),
              "dyadic cosets")
        a = (1, 4, -2)
        f = F[2]
        u = mul(a, a, f)
        w = mul(u, u, f)
        d = det((ONE, w, mul(w, w, f)))
        check(d == -4550706841600 and d % 41 == 36 and d % 23 == 0,
              "q exclusions")
        t = 32519
        check((t**3-11) % 41**3 == 0 and pow(at(u, t), 20, 41**3) == 43871,
              "depth")
        check(len({pow(at(u, t), i, 41) for i in range(20)}) == 20, "moving order")
        l = ((5, 0, 1), (0, 5, 1), XX)
        g = (-103, 161, 284)
        c = (2305, 8243, -3837)
        y = row(c, lattice((23761, 10684, 4804), f, l))
        check(y == (-15, -29, 11) and cross(c, y) == sc(200, g), "200 sheets")
        m = lattice(X, f, l)
        for p, r in ((5, 1), (11, 0), (41, 6)):
            h = g
            for _ in range(20):
                check(any(t % p for t in h) and
                      all(t % p == 0 for t in sub(mv(m, h), sc(r, h))),
                      "moving axis")
                h = mod(mv(lattice(u, f, l), h), p)
        a = ([12, -15, 3], [24, -6, -9], [6, 9, -12],
             [6, -3, -3], [15, 3, -6], [0, 12, -9])
        b = [(-1026, -7002, 6201), (8766, -7992, 819), (9075, -1137, -4812),
             (378, -2556, 1791), (5868, -4752, 72), (8421, -483, -4917)]

        def sample(v):
            return [sum(at(z, 57)*pow(16, h*i, 109) for i, z in enumerate(v)) *
                    pow(9, -1, 109) % 109 for h in (1, 7, 4, 8, 2, 5)]

        x, y = sample(a), sample(b)
        check(x == [107, 22, 43, 54, 5, 71] and
              y == [79, 44, 59, 69, 57, 85], "109 vectors")
        for i, j in enumerate((5, 3, 4, 2, 0, 1)):
            check((y[i]**5-x[i]**18*y[j]) % 109 == 0, "109 power relation")
        check((17*2-2) % 29 == 3 and (17*17-17*2+4) % 29 == 27,
              "radical trace and norm")
        check((265*13 % 18, 17*17 % 18, 5*11 % 18) == (7, 1, 1),
              "inverse twist")

    for j in range(3):
        incidence(j)
    residue_test()
    principal_tests()
    fields()
    comparators()
    obstructions()
    additional_tests()
    print("EXACT_CERT Part 2 passed. All 2701 middle edges checked.")
    print("Ordered forest 411 edges, 205 odd. Two pins give 207 odd.")
    print("Bridge 212 / 995019. Defect 206 / 500358384.")


def run_part3_moving_dyadic_immunity():
    """Moving dyadic classes for theta^3=11 and a=1+4*theta-2*theta^2."""
    f = F3267
    a = (1, 4, -2)
    a2 = mul(a, a, f)
    check(norm(a, f) == 1, "unit norm")
    check(a2 == (-175, 52, 12), "moving-dyadic square")

    # The represented class is t=1/4 in the power basis.
    four_t = ONE
    a_minus_1 = sub(a, ONE)
    a2_minus_1 = sub(a2, ONE)
    four_diff = mul(a_minus_1, four_t, f)
    four_diff2 = mul(a2_minus_1, four_t, f)
    check(mod(four_diff, 4) != O, "t is genuinely moving")
    check(mod(four_diff2, 4) == O, "t is fixed by a squared")

    four_neg_t = sc(-1, four_t)
    four_neg_at = sc(-1, mul(a, four_t, f))
    check(mod(mul(a_minus_1, four_neg_t, f), 4) != O, "negative t outside H")
    check(mod(mul(a_minus_1, four_neg_at, f), 4) != O, "negative at outside H")
    four_u0 = add(four_neg_t, four_neg_at)
    check(mod(mul(a_minus_1, four_u0, f), 4) == O, "fixed horizontal target")
    check(mul(a_minus_1, four_u0, f) == sc(-1, four_diff2),
          "horizontal target identity")

    # The fixed-point group has order |G_a(O)|=|N(a-1)|=264.
    det_am1 = norm(a_minus_1, f)
    check(det_am1 == -264, "N(a-1)")
    fixed_group_order = abs(det_am1)
    check(fixed_group_order == 264, "fixed-point group order")

    # Remark 3.3 uses a separate chart invariant, the content of C x D.
    C = (0, -9, 20)
    D = (0, -1, -2)
    axis = cross(C, D)
    check(axis == (38, 0, 0), "Remark 3.3 chart cross product")
    K = gcd(*axis)
    check(K == 38, "Remark 3.3 sheet index")
    primitive = tuple(t // K for t in axis)
    check(primitive == ONE and gcd(*primitive) == 1,
          "Remark 3.3 primitive axis")
    check(dot(C, primitive) == dot(D, primitive) == 0,
          "Remark 3.3 axis annihilation")
    print("EXACT_CERT Part 3 passed. Fixed-point order 264, sheet index 38.")


def run_part4_referee_regressions():
    """Physical axes, the moving witness, signed sections and lift kernels."""

    # Moving dyadic witness in the pure cubic field at the norm-23 prime.
    f = F3267
    eps = (1, 4, -2)
    a11 = power(eps, 11, f)
    eps2 = power(eps, 2, f)
    check(eps2 == (-175, 52, 12), "eps squared exact")
    check(mod(sub(a11, eps), 4) == O, "eps eleventh power modulo 4O")
    check((10**3-11) % 23 == 0, "theta residue at 23")
    v = at(eps, 10) % 23
    check(v == 2 and min(i for i in range(1, 23) if pow(v, i, 23) == 1) == 11,
          "order at the norm-23 prime")

    def quadratic_component(x):
        # theta^2+10*theta+100 is the complementary factor modulo 23.
        a, b, c = x
        return (a-100*c) % 23, (b-10*c) % 23

    check(not any((t*t+10*t+100) % 23 == 0 for t in range(23)),
          "irreducible quadratic component at 23")
    check(quadratic_component(eps) == (17, 1), "quadratic component of eps")
    check(quadratic_component(eps2) == (5, 1), "quadratic component of eps squared")

    # M4. Compute M_i=R*(2P^{-1})^i by integral ideal multiplication.
    f = F1371
    P = prime_ideal(f, 2, 1)
    R = prime_ideal(f, 3, 1)
    fp = prime_ideal(f, 11, 5)
    complement = complementary_ideal(f, 2, 1)
    check(ideal_product(P, complement, f) == tuple(sc(2, v) for v in I),
          "M4 inverse prime identity")
    check([t for t in range(11) if (t**3-at(f, t)) % 11 == 0] == [5, 6, 7],
          "M4 completely split prime")
    axes = (
        ((6, -49, -14), 3*121, 121, (5, 0, 0)),
        ((12, -98, -28), 12*242, 242, (10, 0, 0)),
        ((7, -37, -9), 48*363, 363, (4, 0, 0)),
        ((53, 9, 1), 192*363, 363, (2, 0, 0)),
    )
    expected_bases = (
        ((3, 2, 2), (0, 1, 0), XX),
        ((6, 4, 1), (0, 2, 1), XX),
        ((12, 8, 1), (0, 4, 1), XX),
        ((24, 16, 13), (0, 8, 1), XX),
    )
    M = R
    for i, (gamma, expected_norm, cells, residues) in enumerate(axes):
        check(M == expected_bases[i], "M4 integral ideal basis")
        check(det(M) == 3*4**i, "M4 lattice determinant")
        action = lattice(X, f, M)
        check(mm(M, action) == mm(mat(X, f), M), "M4 ideal stability")
        check(ideal_product(M, ideal_power(P, i, f), f) ==
              ideal_basis(sc(2**i, v) for v in tr(R)), "M4 defining ideal identity")
        coordinates = integral_coordinates(M, gamma)
        check(mv(M, coordinates) == gamma, "M4 exact membership")
        check(gcd(*coordinates) == 1, "M4 primitivity in M_i")
        ng = norm(gamma, f)
        check(ng == expected_norm and ng == cells*det(M), "M4 norm and cell count")
        check(det(lattice(gamma, f, M)) == ng, "M4 multiplication determinant")
        actual = tuple(at(gamma, r) % 11 for r in (5, 6, 7))
        check(actual == residues, "M4 mod-11 residues")
        check(actual[0] != 0 and actual[1:] == (0, 0), "M4 selected prime")
        check(not in_lattice(M, gamma, 11), "M4 divided axis outside M_i")
        check(all(in_lattice(M, mul(gamma, x, f), 11) for x in tr(fp)),
              "M4 divided axis in inverse-prime lattice")
        check(len({tuple((t*k) % 11 for t in coordinates)
                   for k in range(11)}) == 11, "M4 quotient generator")
        check(all(cells % (p**3) for p in primes(isqrt(cells))),
              "M4 cube-free cell index")
        if i < 3:
            M = ideal_product(M, complement, f)

    # M7. Signed section and physical section at (17,t-11).
    t = 11
    check((t**3-at(FT, t)) % 17 == 0, "M7 local prime")
    signed = t+2
    unit = t-1
    check(bit(signed, 17) == 0 and bit(unit, 17) == 1 and
          bit(signed*unit, 17) == 1, "M7 Legendre distinction")

    # M11. Evaluate the same lift map over both complete domains.
    # The sixth-power domain detects a change in the coefficient of a
    # in the third coordinate that is invisible on multiples of six.
    images = []
    for domain, total, multiplicity in (
            ((0, 6, 12), 972, 3),
            ((0, 3, 6, 9, 12, 15), 1944, 6)):
        fibres = {}
        count = 0
        for a, b, c in product(domain, range(18), range(18)):
            key = ((5*a+b) % 18, (5*b+c) % 18, (5*c+a) % 18)
            fibres.setdefault(key, []).append((12*a, 12*b, 12*c))
            count += 1
        check(count == total and sum(map(len, fibres.values())) == total,
              "M11 complete lift domain")
        check(len(fibres) == 324, "M11 lift image")
        check(O in fibres and len(fibres[O]) == multiplicity, "M11 kernel size")
        check(all(len(fibre) == multiplicity for fibre in fibres.values()),
              "M11 uniform fibre cardinalities")
        check(set(fibres[O]) == {(12*a, 12*a, 12*a) for a in domain},
              "M11 explicit kernel")
        check((0, 12, 204) in fibres[(1, 4, 13)], "M11 pinned lift")
        if multiplicity == 3:
            check(fibres[O] == [O, (72, 72, 72), (144, 144, 144)],
                  "M11 historical third-power kernel")
            check({x for x, y, z in fibres[O]} == {0, 72, 144},
                  "M11 absolute control")
        images.append(set(fibres))
    check(images[0] == images[1], "M11 common image")
    print("EXACT_CERT Part 4 passed. M4 ideals and both M11 domains checked.")


def check_search_box(f, g, eps, H, J, expected_gram, expected_box,
                     expected_count, excluded, discriminant, expected_bound=None):
    # The search coordinates are in the basis 1,g,g^2. Arithmetic remains
    # in the original power basis of the defining cubic.
    basis = (ONE, g, mul(g, g, f))
    change = tr(basis)
    check(abs(det(change)) == 1, "unimodular search basis")
    gram = tuple(tuple(trace_cubic(mul(x, y, f), f) for y in basis)
                 for x in basis)
    check(gram == expected_gram, "trace Gram matrix")
    check(det(gram) == discriminant, "trace discriminant")

    # For a cubic of negative discriminant the norm of a nonzero element
    # has the sign of its real embedding.
    check(discriminant < 0 and norm(eps, f) == 1, "positive norm-one unit")
    check(norm(sub(ONE, eps), f) > 0 and
          norm(sub(sc(H*H, eps), ONE), f) >= 0, "unit rescaling bounds")
    check(all(m*H <= J*J for m in (1, *excluded)), "complex embedding bound")
    ng = norm(g, f)
    check(norm(sub(sc(3, ONE), g), f) > 0 and
          norm(add(sc(3, ONE), g), f) > 0, "real search generator bound")
    check(ng*norm(sub(sc(9, g), sc(ng, ONE)), f) > 0,
          "nonreal search generator bound")

    inverse_numerators = adj(gram)
    denominator = abs(det(gram))
    bounds = tuple(Q((H+2*J)*dot(tuple(abs(x) for x in r), (1, 3, 9)),
                     denominator) for r in inverse_numerators)
    if expected_bound is not None:
        check(bounds == expected_bound, "unrounded inverse-Gram bound")
    box = tuple(t.numerator // t.denominator for t in bounds)
    check(box == expected_box, "inverse-Gram search box")

    count = 0
    hits = []
    exclusions = {m: 0 for m in excluded}
    for coords in product(*(range(-b, b+1) for b in box)):
        count += 1
        x = mv(change, coords)
        n = norm(x, f)
        if n in exclusions:
            exclusions[n] += 1
        if n == 1 and norm(sub(ONE, x), f) >= 0:
            if norm(sub(mul(x, x, f), eps), f) >= 0:
                hits.append((coords, x))
    check(count == expected_count, "exhaustive search count")
    check(hits == [(ONE, ONE)], "unique norm-one survivor")
    check(all(v == 0 for v in exclusions.values()), "excluded cubic norms")
    return count


def check_principal_ideals():
    def identity(f, factors, generator):
        m = I
        for a in factors:
            m = ideal_product(m, a, f)
        h = principal_ideal(generator, f)
        check(m == h, "principal ideal equality for %r" % (generator,))
        check(all(in_lattice(m, mul(generator, x, f)) for x in I),
              "principal ideal containment")
        check(det(m) == abs(norm(generator, f)), "principal ideal index")

    f = F283
    P = prime_ideal(f, 2, 1)
    Q3 = prime_ideal(f, 3, -1)
    identity(f, (P, P), (1, -1, 0))
    identity(f, (P, Q3), (1, 1, 0))
    identity(f, (Q3, Q3), (2, 0, 1))
    p2 = ideal_power(P, 2, f)
    check(in_lattice(p2, sub(X, ONE)), "283 unit modulo P squared")
    check(in_lattice(p2, add((2, 0, 1), ONE)), "283 class-square ray sign")

    f = F1371
    P = prime_ideal(f, 2, 1)
    Q3 = prime_ideal(f, 3, -1)
    R = prime_ideal(f, 3, 1)
    identity(f, (P, P, P, P), (3, 1, 0))
    identity(f, (P, Q3), (1, 1, 0))
    identity(f, (P, P, R), (1, -1, 0))
    identity(f, (Q3, Q3, R), (3, 0, 0))
    identity(f, (Q3, Q3, Q3, Q3), (1, -4, -2))
    p2 = ideal_power(P, 2, f)
    check(in_lattice(p2, sub(X, ONE)), "1371 unit modulo P squared")
    check(in_lattice(p2, add((1, -4, -2), ONE)), "1371 fourth-power ray sign")
    check(in_lattice(R, sub(X, ONE)) and
          in_lattice(R, sub((3, 1, 0), ONE)), "1371 residues at R")
    a17 = prime_ideal(f, 17, 10)
    identity(f, (a17, Q3, Q3, Q3), (2, 7, 2))
    check(in_lattice(p2, add((2, 7, 2), ONE)), "1371 arithmetic generator ray sign")
    for p in (5, 7):
        check(all((t**3-at(f, t)) % p for t in range(p)),
              "1371 small inert prime")

    f = F3267
    P = prime_ideal(f, 2, 1)
    B = prime_ideal(f, 5, 1)
    identity(f, (P, P), (5, 0, -1))
    identity(f, (P, B), (-1, 1, 0))
    identity(f, (B, B), (9, 4, 2))
    identity(f, (prime_ideal(f, 3, 2),), (-2, 1, 0))
    identity(f, (prime_ideal(f, 11, 0),), X)
    for p in (7, 13):
        check(all((t**3-11) % p for t in range(p)), "pure cubic small inert prime")
    eps = (1, 4, -2)
    b2 = (9, 4, 2)
    check((19**3-11) % 64 == 0 and at(eps, 19) % 8 == 3 and
          at(b2, 19) % 8 == 7, "pure cubic dyadic lift")
    check((at(eps, 5) % 19, at(b2, 5) % 19) == (9, 3),
          "pure cubic norm-19 residues")
    check(tuple(min(i for i in range(1, 19) if pow(at(x, 5), i, 19) == 1)
                for x in (eps, b2)) == (9, 18), "pure cubic norm-19 orders")
    check(sub(b2, eps) == (8, 0, 4) and mod(sub(b2, eps), 4) == O,
          "pure cubic class-square splitting")

    # Section 10 also gives explicit small-prime factorizations.
    f = F108
    identity(f, (prime_ideal(f, 2, 0),), X)
    identity(f, (prime_ideal(f, 3, -1),), (1, 1, 0))
    f = F588
    P = prime_ideal(f, 2, 1)
    R = prime_ideal(f, 3, 1)
    Q3 = prime_ideal(f, 3, -1)
    B = prime_ideal(f, 5, 3)
    identity(f, (P, P, P), (2, 0, 0))
    identity(f, (R, Q3, Q3), (3, 0, 0))
    identity(f, (P, R), (1, -1, 0))
    identity(f, (P, Q3), (1, 1, 0))
    identity(f, (R, B), (2, 1, 0))
    check(in_lattice(R, sub(X, ONE)), "588 unit ray residue")


def check_dyadic_orders():
    for j, (f, eps) in enumerate(zip(F, U)):
        orders = []
        for modulus in (2, 4):
            units = {x for x in product(range(modulus), repeat=3)
                     if gcd(norm(x, f), modulus) == 1}
            check(len(units) == (3 if modulus == 2 else 24),
                  "full dyadic unit group size")
            check(mod(eps, modulus) in units, "dyadic fundamental unit")
            powers = []
            y = ONE
            for k in range(1, len(units)+1):
                y = mod(mul(y, eps, f), modulus)
                powers.append(y)
                if y == ONE:
                    break
            check(powers[-1] == ONE and len(set(powers)) == len(powers),
                  "exact unit order cycle")
            orders.append(len(powers))
            if modulus == 4:
                check(all(power(x, 6, f, 4) == ONE for x in units),
                      "dyadic unit exponent")
                check(sum(power(x, 2, f, 4) == ONE for x in units) == 8,
                      "dyadic two-torsion")
                check(sum(power(x, 3, f, 4) == ONE for x in units) == 3,
                      "dyadic three-torsion")
        check(tuple(orders) == ((3, 3), (3, 3), (1, 2))[j],
              "positive fundamental unit dyadic orders")

    units3 = {x for x in product(range(3), repeat=3) if norm(x, F108) % 3}
    eps = (-1, 1, 0)
    check(len(units3) == 18 and
          min(i for i in range(1, 19) if power(eps, i, F108, 3) == ONE) == 3,
          "108 strict ray quotient")
    check(all(trace_cubic(x, F108) % 3 == 0 and
              norm(add(ONE, sc(3, x)), F108) % 9 == 1
              for x in product(range(3), repeat=3)), "108 norm congruence")


def check_power_indices():
    models = (
        ("T_B", F283, TB, 16, 16),
        ("F_0", F283, F0, 16, 64),
        ("F_4", F1371, F4, 256, 5566277615616),
        ("F_R", F1371, FR, 81, 2641817765132866776009003098433599232),
        ("F_11", F3267, F11, 64, 41479112017022976),
        ("P_19", F3267, P19, 361, 505694341253324771575073578125),
    )
    results = {}
    for name, f, h, maximal_norm, expected_index in models:
        r = trace_polynomial(h)
        a = CubicAlgebra(f, pal(h))
        v = a.v
        # F is monic reciprocal with constant coefficient one.
        inverse = tuple(sc(-1, c) for c in pal(h)[1:])
        check(a.times(v, inverse) == a.one, name+" formal reciprocal inverse")
        s = a.add(v, inverse)
        check(a.value(r, s) == a.zero, name+" trace polynomial")
        disc = reciprocal_discriminant(h, f)
        check(disc != O and all(Q(x).denominator == 1 for x in disc),
              name+" integral nonzero discriminant")
        n = abs(norm(disc, f))
        check(isinstance(n, int) and n % maximal_norm == 0,
              name+" discriminant norm divisibility")
        index_squared = n // maximal_norm
        index = isqrt(index_squared)
        check(index*index == index_squared and index == expected_index,
              name+" relative power-order index")
        results[name] = disc
    check(results["T_B"] == (-35, 146, -15) ==
          mul(X, power((1, -1, 0), 6, F283), F283),
          "T_B discriminant factorization")
    check(norm(results["T_B"], F283) == 4096, "T_B discriminant norm")
    return results


def cyclic_translation(name, f, h, rows, places, disc):
    a = CubicAlgebra(f, pal(h))
    t = rational_rows(rows)
    n = a.n
    check(len(t) == n, name+" substitution dimensions")
    check(a.value(pal(h), t) == a.zero, name+" F(Tv)")
    orbit = [a.v]
    for _ in range(n):
        orbit.append(a.value(t, orbit[-1]))
    check(orbit[-1] == a.v, name+" cyclic order")
    orbit = tuple(orbit[:-1])
    check(len(set(orbit)) == n, name+" distinct iterates")
    check(all(a.value(pal(h), w) == a.zero for w in orbit),
          name+" conjugate roots")
    for i, w in enumerate(orbit):
        check(a.times(w, orbit[(i+n//2) % n]) == a.one,
              name+" inverse midpoint")
        check(a.value(orbit[i], orbit[1]) == orbit[(i+1) % n],
              name+" composition of translations")
    for p, r, expected in places:
        check(prime(p) and (r**3-at(f, r)) % p == 0,
              name+" Frobenius place")
        check(reduce_cubic(disc, p, r) != 0, name+" good power discriminant")
        reduced_orbit = tuple(a.reduction(w, p, r) for w in orbit)
        check(len(set(reduced_orbit)) == n, name+" distinct residue iterates")
        vp = a.reduction(a.power(a.v, p), p, r)
        matches = [i for i, w in enumerate(reduced_orbit) if w == vp]
        check(matches == [expected], name+" arithmetic Frobenius exponent")
    return a, orbit


def check_quartic_generator(a, V):
    check(a.n == 4 and a.f == F283, "quartic generator base")
    S = tuple(a.add(V[i], V[(i+2) % 4]) for i in range(4))
    G = tuple(a.value(((1, 1, 0), X), s) for s in S)
    two = a.scale(2, a.one)
    for s, g in zip(S, G):
        check(a.times(g, g) == a.scalar((1, -1, 0), a.add(two, s)),
              "F0 square-root polynomial")
    numerators = tuple(a.times(a.add(a.one, V[i]), G[(i+1) % 4])
                       for i in range(4))
    denominators = tuple(a.times(a.add(a.one, V[(i+1) % 4]), G[i])
                         for i in range(4))
    inverses = a.inverse_orbit(denominators)
    Z = []
    for i, (u, d, inv) in enumerate(zip(numerators, denominators, inverses)):
        z = a.times(u, inv)
        Z.append(z)
        check(a.times(z, d) == u, "quartic generator quotient")
        check(a.times(a.power(z, 2), V[(i+1) % 4]) == V[i],
              "quartic generator square")
        check(a.cleared_value(pal(TB), u, d) == a.zero, "cleared T_B equation")
        check(a.value(pal(TB), z) == a.zero, "T_B generator root")
        check(a.value(pal(TB), a.scale(-1, z)) != a.zero, "T_B excluded sign")
    check(len(set(Z)) == 4, "distinct quartic generators")
    check(all(a.value(Z[0], V[i]) == Z[i] for i in range(4)),
          "quartic generator translations")


def check_dyadic_octic(a, V):
    check(a.n == 8 and a.f == F1371, "F4 generator base")
    r = trace_polynomial(F4)
    check(r == ((-7, 0, -1), (8, 17, 3), (-2, 8, 2), (-3, -1, 0), ONE),
          "printed R4 polynomial")
    R = CubicAlgebra(F1371, r)
    g = rational_rows((
        (31, 13, 3, 2),
        (-37, -21, -5, 4),
        (-41, -21, -5, 8),
        (41, 21, 5, 16),
    ))
    gs = R.value(g, R.v)
    check(R.times(gs, gs) ==
          R.scalar((3, 1, 0), R.add(R.scale(2, R.one), R.v)),
          "characteristic-zero G squared modulo R4")

    S = tuple(a.add(V[i], V[(i+4) % 8]) for i in range(8))
    check(S[:4] == S[4:] and len(set(S)) == 4, "F4 trace period")
    G = tuple(a.value(g, s) for s in S)
    for s, w in zip(S, G):
        check(a.value(r, s) == a.zero, "F4 trace root")
        check(a.times(w, w) ==
              a.scalar((3, 1, 0), a.add(a.scale(2, a.one), s)),
              "F4 translated square-root identity")

    numerators = []
    denominators = []
    for i in range(8):
        j = (i+2) % 8
        numerators.append(a.scale(-1, a.times(a.add(a.one, V[j]), G[i])))
        denominators.append(a.product((a.add(a.one, V[i]), G[j],
                                       a.power(V[i], 5))))
    inverses = a.inverse_orbit(denominators)

    # This is the degree-eight homogeneous substitution in characteristic
    # zero. A change of a coefficient by a multiple of eleven is visible.
    check(a.cleared_value(pal(oct4), numerators[0], denominators[0]) == a.zero,
          "characteristic-zero cleared dyadic octic")
    A = []
    for u, d, inv in zip(numerators, denominators, inverses):
        y = a.times(u, inv)
        check(a.times(y, d) == u, "dyadic A quotient")
        check(a.value(pal(oct4), y) == a.zero,
              "characteristic-zero dyadic A polynomial")
        A.append(y)
    check(len(set(A)) == 8, "eight distinct dyadic A translates")
    check(all(a.value(A[0], V[i]) == A[i] for i in range(8)),
          "dyadic A translation orbit")
    check(all(a.times(A[i], A[(i+4) % 8]) == a.one for i in range(8)),
          "dyadic A reciprocal pairs")

    # Express S_i inside k[S]/R4. If V_i=sum_j c_j V_0^j then
    # S_i=sum_j c_j (V_0^j+V_0^{-j}). The latter power sums obey the
    # two-term recurrence with initial values 2 and S.
    power_sums = [R.scale(2, R.one), R.v]
    for j in range(2, 8):
        power_sums.append(R.sub(R.times(R.v, power_sums[-1]), power_sums[-2]))
    traces = []
    for i in range(4):
        s = R.add(*(R.scalar(c, w) for c, w in zip(V[i], power_sums)))
        check(R.value(r, s) == R.zero, "trace field root")
        check(a.value(s, S[0]) == S[i], "trace field inclusion")
        traces.append(s)
    check(traces[0] == R.v and len(set(traces)) == 4, "trace field orbit")
    return R, tuple(traces)


def check_R_level_octic(R, traces):
    # Elements are pairs A+B*delta with delta^2=-3.
    hx = rational_rows((
        (501, 265, 65, 8),
        (-359, -151, -35, 6),
        (-1951, -899, -211, 96),
        (853, 401, 97, 48),
    ))
    hy = rational_rows((
        (-823, -459, -107, 48),
        (1391, 595, 131, 96),
        (1099, 511, 111, 192),
        (-1651, -775, -183, 384),
    ))
    lx = rational_rows((
        (-205, -57, -9, 32),
        (167, 107, 27, 64),
        (305, 141, 29, 128),
        (-211, -103, -23, 256),
    ))
    ly = rational_rows((
        (-479, -323, -51, 96),
        (973, 185, 73, 192),
        (715, 255, 47, 384),
        (-1169, -493, -125, 768),
    ))
    one = (R.one, R.zero)
    zero = (R.zero, R.zero)
    delta = (R.zero, R.one)
    eta = (R.scale(Q(1, 2), R.one), R.scale(Q(1, 2), R.one))

    def bar(z):
        return z[0], R.scale(-1, z[1])

    def dm(x, y):
        a, b = x
        c, d = y
        return (R.sub(R.times(a, c), R.scale(3, R.times(b, d))),
                R.add(R.times(a, d), R.times(b, c)))

    def dp(x, n):
        check(n >= 0, "delta extension exponent")
        y = one
        while n:
            if n % 2:
                y = dm(y, x)
            n //= 2
            if n:
                x = dm(x, x)
        return y

    def deval(poly, x):
        y = zero
        for c in reversed(poly):
            u, v = dm(y, x)
            y = R.add(u, R.embed(c)), v
        return y

    def coords(px, py):
        values = []
        for i in range(4):
            s = traces[(2-i) % 4]
            values.append((R.scale(Q(1, 2), R.value(px, s)),
                           R.scale(Q((-1)**i, 2), R.value(py, s))))
        return tuple(values)

    def product_polynomial(values, h, label):
        # Each reciprocal pair contributes X^2-(u+bar(u))*X+1.
        roots = tuple(values)+tuple(bar(x) for x in values)
        check(len(roots) == len(set(roots)) == 8, label+" distinct roots")
        poly = [R.one]
        for x in values:
            check(dm(x, bar(x)) == one, label+" norm-one pair")
            new = [R.zero]*(len(poly)+2)
            trace = R.scale(2, x[0])
            for j, c in enumerate(poly):
                new[j] = R.add(new[j], c)
                new[j+1] = R.sub(new[j+1], R.times(c, trace))
                new[j+2] = R.add(new[j+2], c)
            poly = new
        check(tuple(poly) == tuple(R.embed(c) for c in pal(h)),
              label+" characteristic-zero product polynomial")
        check(all(deval(pal(h), x) == zero for x in roots),
              label+" all characteristic-zero roots")

    check(dm(delta, delta) == (R.scale(-3, R.one), R.zero),
          "delta square")
    check(dp(eta, 3) == (R.scale(-1, R.one), R.zero) and
          dp(eta, 6) == one and dp(eta, 2) != one, "eta order six")

    H = coords(hx, hy)
    L = coords(lx, ly)
    for i in range(4):
        check(dm(H[i], bar(H[i])) == one, "R-level H unit relation")
        check(dm(L[i], bar(L[i])) == one, "R-level L unit relation")
        check(dp(L[i], 3) == dm(H[i], H[(i+1) % 4]), "R-level adjacent cubes")
    check(dm(L[0], L[2]) == dm(dp(eta, 4), dm(L[1], L[3])),
          "R-level alternating eta correction")

    Z = tuple(dp(x, 2) for x in H)
    product_polynomial(H, K_H, "K")
    product_polynomial(Z, FR, "F_R")
    check(all(deval(pal(K_H), (R.scale(-1, x[0]), R.scale(-1, x[1]))) != zero
              for x in H), "K excluded opposite roots")

    d = (0, 1, 1, 2)
    e = (3, 2, 3, 4)
    corrected = tuple(dm(dp(eta, (-d[i]) % 6), L[i]) for i in range(4))
    check(dm(corrected[0], corrected[2]) == dm(corrected[1], corrected[3]),
          "calibrated alternating product")
    cubes = [H[0]]
    for i in range(3):
        cubes.append(dm(dp(corrected[i], 3), bar(cubes[i])))
    check(dm(cubes[3], cubes[0]) == dp(corrected[3], 3), "calibrated cube closure")
    for i, x in enumerate(cubes):
        sign = -1 if i == 2 else 1
        expected = (R.scale(sign, H[i][0]), R.scale(sign, H[i][1]))
        check(x == expected, "calibrated cube signs")

    A = []
    for i in range(4):
        j = (i+1) % 4
        exponent = (e[i]+d[j]-d[i]) % 6
        y = dm(dp(eta, exponent), dm(L[i], bar(L[j])))
        y = dm(y, dp(bar(Z[i]), 2))
        check(dm(dm(y, L[j]), dp(Z[i], 2)) == dm(dp(eta, exponent), L[i]),
              "R-level norm-eleven generator quotient")
        A.append(y)
    product_polynomial(A, octr, "R-level A")

    # The two characteristic-zero generators have distinct trace arrays.
    check(trace_polynomial(octr) != trace_polynomial(FR),
          "R-level relative generator distinction")


def check_p19_local_data(disc):
    f = F3267
    _, b, c = P19
    C = (5, 2, 1)
    b2 = mul(b, b, f)
    d = sub(b2, sc(4, sub(c, sc(2, ONE))))
    cplus = add(c, sc(2, ONE))
    Bstar = sub(mul(cplus, cplus, f), sc(4, b2))

    check(d == (-48073608, 11968803, 4337820), "P19 trace discriminant")
    check(Bstar == (-229955003963871, -149804197108620, 113850909891576),
          "P19 endpoint product")
    u = (2013, 948, -831)
    v = (1366985, -5774753, 2320208)
    check(mul(d, C, f) == mul(u, u, f), "P19 dC square")
    check(mul(Bstar, C, f) == mul(v, v, f), "P19 Bstar C square")
    nC, nb, nd, nB = (norm(x, f) for x in (C, b, d, Bstar))
    check((nC, nb, nd, nB) ==
          (4, 98825557, 44959148676275625, 45671705706072824219980850625),
          "P19 exact cubic norms")
    check(gcd(nb, nB) == 1, "P19 coprime b and endpoint norms")
    check(gcd(nd, nB) == 18275625 == 3**4*5**4*19**2,
          "P19 common discriminant support")
    check(disc == mul(mul(d, d, f), Bstar, f) and norm(disc, f) % 2 == 1,
          "P19 odd relative power discriminant")

    # Work in the quadratic trace algebra to verify the symmetric formulas
    # for Z=S^2-4 and its conjugate Z'.
    T = CubicAlgebra(f, trace_polynomial(P19))
    S = T.v
    Sp = T.sub(T.embed(sc(-1, b)), S)
    Z = T.sub(T.power(S, 2), T.scale(4, T.one))
    Zp = T.sub(T.power(Sp, 2), T.scale(4, T.one))
    check(T.value(trace_polynomial(P19), Sp) == T.zero,
          "P19 conjugate trace root")
    check(T.times(Z, Zp) == T.embed(Bstar), "P19 product of Z conjugates")
    check(T.sub(Z, Zp) == T.scalar(sc(-1, b), T.sub(S, Sp)),
          "P19 difference of Z conjugates")
    check(T.power(T.sub(S, Sp), 2) == T.embed(d), "P19 trace-root difference")
    zsum = sub(sub(b2, sc(2, c)), sc(4, ONE))
    check(T.add(Z, Zp) == T.embed(zsum), "P19 sum of Z conjugates")

    # Membership in successive powers works at the ramified prime over 3
    # as well as at the simple roots over 5 and 19.
    for p, r, expected in (
            (3, 2, (10, 4, 2)),
            (5, 1, (4, 4, 2)),
            (19, 5, (2, 2, 1))):
        a = prime_ideal(f, p, r)
        vd = ideal_valuation(d, a, f)
        vB = ideal_valuation(Bstar, a, f)
        vb = ideal_valuation(b, a, f)
        vs = ideal_valuation(zsum, a, f)
        check(vb == 0 and vd % 2 == 0 and vB % 2 == 0,
              "P19 local parity and b-unit")
        # If the two valuations of Z were unequal, the valuation of
        # their sum and difference would equal their smaller valuation.
        # Both lower bounds therefore force equality.
        check(vd >= vB and 2*vs >= vB, "P19 equal local Z valuations")
        vz = vB//2
        check((vd, vB, vz) == expected, "P19 Table 9 valuations")
        check(in_lattice(ideal_power(a, vd, f), d) and
              not in_lattice(ideal_power(a, vd+1, f), d),
              "P19 exact d valuation")
        check(in_lattice(ideal_power(a, vB, f), Bstar) and
              not in_lattice(ideal_power(a, vB+1, f), Bstar),
              "P19 exact endpoint valuation")

    check(mod(d, 5) == (2, 3, 0), "P19 d reduction at five")
    roots5 = [r for r in range(5) if (r**3-11) % 5 == 0]
    check(roots5 == [1], "P19 linear root at five")
    check(not any((r*r+r+1) % 5 == 0 for r in range(5)),
          "P19 complementary quadratic at five")
    for x in (d, Bstar):
        # Modulo theta^2+theta+1 the two coefficients are x0-x2,x1-x2.
        check(((x[0]-x[2]) % 5, (x[1]-x[2]) % 5) != (0, 0),
              "P19 unit at complementary prime over five")
    roots19 = [r for r in range(19) if (r**3-11) % 19 == 0]
    check(roots19 == [5, 16, 17], "P19 roots at nineteen")
    for r in roots19[1:]:
        check(at(d, r) % 19 != 0 and at(Bstar, r) % 19 != 0,
              "P19 units at other roots over nineteen")


def check_588_transports():
    f = F588
    M = M588
    R = prime_ideal(f, 3, 1)
    P5 = prime_ideal(f, 5, 3)
    complement = complementary_ideal(f, 5, 3)
    check(ideal_product(P5, complement, f) == tuple(sc(5, v) for v in I),
          "588 complementary prime")
    generated = R
    for i, m in enumerate(M):
        check(det(m) == 3*25**i, "588 lattice determinant")
        check(ideal_basis(tr(m)) == generated, "588 defining lattice")
        lattice(X, f, m)
        if i < 2:
            generated = ideal_product(generated, complement, f)

    multipliers = (
        ((5, 0, 0), 1),
        ((5, 0, 0), 1),
        ((1, 2, 2), 25),
        ((8, 1, 4), 1),
        ((21, 7, 3), 1),
        ((6, -3, -2), 1),
    )
    source = (0, 1, 2, 0, 0, 0)
    destination = (1, 2, 0, 1, 1, 1)
    signs = (1, 1, -1, -1, -1, -1)
    expected_matrices = (
        ((1, 0, -3), (0, 1, -3), (0, 0, 5)),
        ((1, 0, -4), (0, 1, 0), (0, 0, 5)),
        ((-1, -2, -1), (0, -9, -1), (6, -2, 5)),
        ((-7, 4, 7), (-9, 3, 8), (12, -7, -8)),
        ((-1, -2, -5), (-3, -1, -8), (9, 1, 9)),
        ((5, 0, -9), (3, 3, -8), (-6, 1, 14)),
    )
    s = (-1, 0, 0)
    for ell, (g, denominator) in enumerate(multipliers):
        i, j = source[ell], destination[ell]
        p = 5 if ell < 3 else 61
        r = 3 if ell < 3 else -(33, 38, 52)[ell-3]
        q = prime_ideal(f, p, r)
        A = transport(g, f, M[i], M[j], denominator)
        check(A == expected_matrices[ell], "588 explicit transport matrix")
        check(det(A) == p, "588 transport determinant")
        check(mm(mat(g, f), M[i]) ==
              tuple(sc(denominator, v) for v in mm(M[j], A)),
              "588 defining transport equation")
        check(row(C588[j], A) == E588[ell], "588 transported comparison row")

        # The ideal equation is g M_i = q M_j after clearing the scalar
        # denominator in the third multiplier.
        lhs = ideal_basis(tr(mm(mat(g, f), M[i])))
        rhs = ideal_product(q, M[j], f)
        check(lhs == tuple(sc(denominator, v) for v in rhs),
              "588 transport prime ideal identity")

        moved = mv(A, s)
        sigma = signs[ell]
        check(mod(sub(moved, sc(sigma, s)), 3) == O,
              "588 shift orientation")
        check(mod(add(moved, sc(sigma, s)), 3) != O,
              "588 opposite shift excluded")


def run_part5_section8_and_deg18_models():
    """Exact algebraic certificates from Sections 8 and 10."""
    boxes = (
        (F283, X, X, 3, 3,
         ((3, 0, -8), (0, -8, 3), (-8, 3, 32)),
         (29, 6, 9), 14573, (2,), -283, None),
        (F1371, (-1, -1, 0), X, 3, 4,
         ((3, 1, -5), (1, -5, -26), (-5, -26, -17)),
         (11, 8, 3), 2737, (2, 4), -1371, None),
        (F3267, X, (1, 4, -2), 17, 6,
         ((3, 0, 0), (0, 0, 33), (0, 33, 0)),
         (9, 7, 2), 1425, (2,), -3267, None),
        (F108, X, (-1, 1, 0), 3, 3,
         ((3, 0, 0), (0, 0, 6), (0, 6, 0)),
         (3, 13, 4), 1701, (), -108, (Q(3), Q(27, 2), Q(9, 2))),
        (F588, X, X, 3, 4,
         ((3, -1, -9), (-1, -9, 17), (-9, 17, 27)),
         (33, 9, 8), 21641, (2, 5), -588,
         (Q(704, 21), Q(66, 7), Q(187, 21))),
    )
    counts = tuple(check_search_box(*data) for data in boxes)
    check(counts == (14573, 2737, 1425, 1701, 21641) and sum(counts) == 42077,
          "all exhaustive cubic searches")

    check_principal_ideals()
    check_dyadic_orders()
    discs = check_power_indices()

    a0, V0 = cyclic_translation(
        "F_0", F283, F0, T0_ROWS,
        ((5, 2, 3), (3, 2, 1), (19, 3, 1)), discs["F_0"])
    a4, V4 = cyclic_translation(
        "F_4", F1371, F4, T4_ROWS,
        ((17, 10, 1), (13, 2, 7), (11, 5, 2)), discs["F_4"])
    cyclic_translation(
        "F_11", F3267, F11, T11_ROWS,
        ((5, 1, 1), (11, 0, 0), (41, 6, 3)), discs["F_11"])

    check_quartic_generator(a0, V0)
    R, traces = check_dyadic_octic(a4, V4)
    check_R_level_octic(R, traces)
    check_p19_local_data(discs["P_19"])
    check_588_transports()

    print("EXACT_CERT Part 5 passed. All 42077 cubic search points checked.")
    print("Six power-order indices and nine Frobenius exponents checked.")
    print("Both characteristic-zero octics and all six transports checked.")


def main():
    run_part1_unified_reciprocity()
    run_part2_explicit_models_and_obstructions()
    run_part3_moving_dyadic_immunity()
    run_part4_referee_regressions()
    run_part5_section8_and_deg18_models()
    print("ALL paper_max3 EXACT_CERT checks PASSED.")


if __name__ == "__main__":
    main()
