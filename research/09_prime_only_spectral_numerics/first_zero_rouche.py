"""Independent first-zero certificate from the Jacobi theta kernel. Python 3 standard library."""
import sys
from decimal import Decimal as D, ROUND_CEILING, ROUND_FLOOR, localcontext
from fractions import Fraction as Q
from functools import reduce
from math import comb, gcd

DEGREE = 48
H = 128
L = 3
N = 10
SCALE = 10**42
PRECISION = 75


def pi_bounds():
    """Machin's identity and adjacent alternating partial sums, all exact."""
    def atan(q):
        terms = [Q((-1)**k, (2*k+1)*q**(2*k+1)) for k in range(61)]
        last, previous = sum(terms), sum(terms[:-1])
        return min(last, previous), max(last, previous)
    a, b = atan(5)
    c, d = atan(239)
    return 16*a-4*d, 16*b-4*c


def exp_bound(value, upper):
    # Decimal.exp is correctly rounded to nearest. Take one adjacent decimal.
    nearest = value.exp()
    return nearest.next_plus() if upper else nearest.next_minus()


def finite_sums():
    totals = [[D(0) for _ in range(DEGREE+2)] for side in range(2)]
    pi = pi_bounds()
    with localcontext() as ctx:
        ctx.prec = PRECISION
        for j in range(L*H+1):
            u = D(j)/H  # exact dyadic
            growth = [exp_bound(2*u,side) for side in range(2)]
            half = [exp_bound(u/2,side) for side in range(2)]
            phis = [D(0),D(0)]
            for n in range(1,N+1):
                arg = []
                for side,rounding in enumerate((ROUND_FLOOR,ROUND_CEILING)):
                    ctx.rounding = rounding
                    p = D(pi[side].numerator)/D(pi[side].denominator)
                    arg.append(p*n**2*growth[side])
                for side,rounding in enumerate((ROUND_FLOOR,ROUND_CEILING)):
                    ctx.rounding = rounding
                    a = arg[side]
                    # Both a and 2a-3 are positive. The exponential decreases.
                    phis[side] += a*(2*a-3)*exp_bound(-arg[1-side],side)
            for side,rounding in enumerate((ROUND_FLOOR,ROUND_CEILING)):
                ctx.rounding = rounding
                term = 2*phis[side]*half[side]*(1 if j==0 else 2)/H
                for k in range(DEGREE+2):
                    totals[side][k] += term
                    term = term*(16*u)**2 / ((2*k+1)*(2*k+2))
    return totals


def coefficients():
    lower, upper = finite_sums()
    p = []
    error = Q(0)
    for lo,hi in zip(lower[:-1],upper[:-1]):
        lo,hi = Q(lo),Q(hi)
        assert 0 <= lo <= hi
        nearest = round(SCALE*(lo+hi)/2)
        p.append(nearest)
        error += max(abs(lo - Q(nearest,SCALE)),abs(hi - Q(nearest,SCALE)))
    # For j/H <= 3 the cosh tail ratio after k=49 is < 1/4.
    error += Q(4,3) * Q(upper[-1]) + Q(1,10**60)
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p, error


def boundary_modulus(p):
    """Power coefficients of SCALE^2 |P(exp(it))|^2 in y=1+cos(t)."""
    squares = [sum(a*a for a in p)] + [0]*(len(p)-1)
    prev, cur = [1], [-1,1]
    for j in range(1,len(p)):
        d = 2*sum(a*b for a,b in zip(p,p[j:]))
        for k,t in enumerate(cur):
            squares[k] += d*t
        nxt = [0]*(len(cur)+1)
        for k,t in enumerate(cur):
            nxt[k] -= 2*t
            nxt[k+1] += 2*t
        for k,t in enumerate(prev):
            nxt[k] -= t
        prev,cur = cur,nxt
    # Bernstein coefficients certify a lower bound on [0,2].
    degree = len(squares)-1
    bounds = [sum(Q(c * 2**j * comb(k,j), comb(degree,j))
                  for j,c in enumerate(squares[:k+1])) for k in range(degree+1)]
    assert min(bounds) == squares[0]
    return abs(sum(a*(-1)**j for j,a in enumerate(p)))


def schur_count(p):
    """Number of roots in the unit disk with multiplicity."""
    if len(p) == 1:
        return 0
    degree = len(p)-1
    assert p[-1] != 0
    a,b = p[0],p[-1]
    assert abs(a) != abs(b)
    reverse = abs(a) < abs(b)
    if reverse:
        p = p[::-1]
        a,b = b,a
    reduced = [a*x-b*y for x,y in zip(p[:-1],p[:0:-1])]
    divisor = reduce(gcd,reduced)
    count = schur_count([x//divisor for x in reduced])
    return degree - count if reverse else count


def evaluate(p, z):
    result = 0
    for c in reversed(p):
        result = result*z+c
    return result / Q(SCALE)


def bracket(p, err):
    low,high = Q(0),Q(16)
    def sign(t):
        v = evaluate(p,-(t/16)**2)
        if abs(v) <= err:
            return 0
        return 1 if v > 0 else -1
    assert sign(low)==1 and sign(high)==-1
    for _ in range(95):
        mid = (low+high)/2
        s = sign(mid)
        if s == 0:
            break
        if s>0:
            low=mid
        else:
            high=mid
    for digits in range(26,0,-1):
        denom = 10**digits
        a,b = low*denom,high*denom
        a,b = Q(a.__floor__(),denom), Q(b.__ceil__(),denom)
        if sign(a)==1 and sign(b)==-1:
            return a,b
    raise AssertionError("no bracket")


if __name__ == '__main__':
    if not __debug__:
        sys.exit("Run without -O so all certificate assertions are checked.")
    p,err = coefficients()
    modulus = Q(boundary_modulus(p),SCALE)
    assert modulus>err
    count = schur_count(p)
    assert count==1
    lo,hi = bracket(p,err)
    print("error < 1e-%d" % max(e for e in range(100) if err < Q(1,10**e)))
    print("boundary modulus >=", Q((modulus*10**9).__floor__(),10**9))
    print("disk roots",count)
    with localcontext() as ctx:
        ctx.prec = 36
        endpoints = [D(x.numerator)/D(x.denominator) for x in (lo,hi)]
        print("first positive ordinate in ({}, {})".format(*endpoints))
