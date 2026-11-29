"""Certify a twelve-moment quadrature or an all-degree cone for the Riemann xi function.

Usage: python3 -I certify_euler_moments.py > euler_moment_certificate.json
       python3 -I certify_euler_moments.py --untwisted-cone
Only integer arithmetic, rational arithmetic and the Python standard library are used.

Let xi(s)=s(s-1) pi^(-s/2) Gamma(s/2) zeta(s)/2, a=s0-1/2,
w0=a^2, F(w)=xi(1/2+sqrt(w)), and u=(w-w0)/w0. Define
    b_n = (-1)^n (n+1) [u^(n+1)] log F(w0(1+u)) / w0
        = w0^n p_(n+1)(w0).
The moment indexes start at zero. Positive localizers are unconditional finite
statements. An infinite positive measure or agreement of Ritz nodes with
transformed zeta zeros is not assumed in the computation.

For the six-point quadrature statement let L(y^n)=b_n. The coefficient
matrix T=H^(-1)X shifts the first five monomials to the next, so e0 is
cyclic and q(y)=y^6 - sum_i T[i,5] y^i is its characteristic polynomial.
The last column of HT=X gives L(y^j q)=0 for 0<=j<=5. Polynomial division
therefore reduces L on all polynomials of degree <=11 to its values on the
remainders of degree <=5. Interpolation at q's six enclosed, distinct roots
gives the quadrature weights L(ell_i) for the corresponding Lagrange basis.

Formulae: https://dlmf.nist.gov/27.4, https://dlmf.nist.gov/25.11,
https://dlmf.nist.gov/5.15, https://dlmf.nist.gov/24.8.
"""
from dataclasses import dataclass
from fractions import Fraction as Q
from functools import lru_cache
import json
from math import comb, factorial, isqrt, prod


S0 = 16
N = 4096
M = 256
J = 18
ORDER = 12
A = Q(2 * S0 - 1, 2)
W0 = A * A
DIGITS = 80
D = 10**DIGITS


@dataclass(frozen=True)
class Box:
    """Closed interval [lo/D, hi/D]. Both endpoints are integers."""
    lo: int
    hi: int

    def __post_init__(self):
        if self.lo > self.hi:
            raise ArithmeticError("empty interval")

    def __add__(self, other):
        other = box(other)
        return Box(self.lo + other.lo, self.hi + other.hi)

    __radd__ = __add__

    def __neg__(self):
        return Box(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-box(other))

    def __mul__(self, other):
        other = box(other)
        corners = [a * b for a in (self.lo, self.hi) for b in (other.lo, other.hi)]
        return Box(min(corners) // D, -(-max(corners) // D))

    __rmul__ = __mul__

    def __truediv__(self, other):
        other = box(other)
        if other.lo <= 0 <= other.hi:
            raise ArithmeticError("divisor interval contains zero")
        return self * bounds(Q(D, other.hi), Q(D, other.lo))

    def strings(self):
        def endpoint(n):
            whole, frac = divmod(abs(n), D)
            sign = "-" if n < 0 else ""
            return f"{sign}{whole}.{frac:0{DIGITS}d}".rstrip("0").rstrip(".")
        return [endpoint(self.lo), endpoint(self.hi)]


def bounds(lo, hi):
    return Box((lo * D).__floor__(), (hi * D).__ceil__())


def box(value):
    if isinstance(value, Box):
        return value
    return bounds(value, value)


def log_reduced(x):
    """For rational 1 <= x <= 2 use the atanh series with z=(x-1)/(x+1)."""
    if not 1 <= x <= 2:
        raise ValueError("log reduction failed")
    z = box((x - 1) / (x + 1))
    z2 = z * z
    term = z
    result = box(0)
    count = 90
    for j in range(count):
        result += term * Q(2, 2*j + 1)
        term = term * z2
    # 2 sum_{j>=count} z^(2j+1)/(2j+1) <= 3 (1/3)^(2count+1)/(2count+1).
    return result + bounds(0, Q(3, (2*count + 1) * 3**(2*count + 1)))


LOG2 = log_reduced(Q(2))


@lru_cache(None)
def log_rational(x):
    x = Q(x)
    e = x.numerator.bit_length() - x.denominator.bit_length()
    scale = Q(2)**e
    if x < scale:
        e -= 1
        scale /= 2
    return LOG2 * e + log_reduced(x / scale)


def log_pi():
    def atan_inverse(q):
        terms = 64
        partial = sum(Q((-1)**j, (2*j+1) * q**(2*j+1)) for j in range(terms))
        # The first omitted term is positive for this even truncation.
        return bounds(partial, partial + Q(1, (2*terms+1) * q**(2*terms+1)))
    pi = atan_inverse(5) * 16 - atan_inverse(239) * 4
    return Box(log_rational(Q(pi.lo, D)).lo, log_rational(Q(pi.hi, D)).hi)


def bernoulli_numbers(degree):
    result = [Q(1)]
    for n in range(1, degree+1):
        result.append(-sum(comb(n+1, k) * b for k, b in enumerate(result)) / (n+1))
    return result


def hurwitz_or_finite_part(r, bernoulli):
    """Return zeta(r,S0/2), or its finite part -psi(S0/2) at r=1."""
    partial = sum(Q(1, n**r) for n in range(S0//2, M))
    integral = -log_rational(M) if r == 1 else box(Q(1, (r-1) * M**(r-1)))
    partial += Q(1, 2 * M**r)
    for j in range(1, J+1):
        rising = prod(range(r, r+2*j-1))
        last = bernoulli[2*j] * Q(rising, factorial(2*j) * M**(r+2*j-1))
        partial += last
    # Euler–Maclaurin through B_(2J): bound the periodic Bernoulli function
    # by |B_(2J)| using its absolutely convergent Fourier series. Integrating
    # |(x^-r)^(2J)| gives (r)_(2J-1) M^(1-r-2J), also valid at r=1
    # after subtracting the pole. Thus the last correction bounds the remainder.
    return integral + partial + bounds(-abs(last), abs(last))


def prime_log_coefficients(order):
    sieve = bytearray([1]) * (N+1)
    sieve[:2] = bytes(2)
    for p in range(2, isqrt(N)+1):
        if sieve[p]:
            sieve[p*p::p] = bytes((N-p*p)//p + 1)
    coeff = [box(0)] * (order+1)
    power_count = 0
    for p in range(2, N+1):
        if not sieve[p]:
            continue
        lp = log_rational(p)
        n, j = p, 1
        while n <= N:
            power_count += 1
            log_n = lp * j
            log_power = box(1)
            for r in range(1, order+1):
                log_power = log_power * log_n
                coeff[r] += log_power * Q(1, j * n**S0 * factorial(r))
            n, j = n*p, j+1
    # Every omitted n=p^j occurs once. Since (log n)^r/r! <= n, its
    # unsigned tail is <= sum_{n>N} n^(1-S0) <= integral_N^infinity x^(1-S0) dx.
    tail = Q(1, (S0-2) * N**(S0-2))
    for r in range(1, order+1):
        coeff[r] = (coeff[r] + bounds(0, tail)) * (-1)**r
    return coeff, tail, sum(sieve), power_count


def shifted_moments(order=ORDER):
    coeff, tail, prime_count, power_count = prime_log_coefficients(order)
    bernoulli = bernoulli_numbers(2*J)
    for r in range(1, order+1):
        # [t^r] log(s0+t) + log(s0-1+t).
        coeff[r] += (-1)**(r-1) * (Q(1, r*S0**r) + Q(1, r*(S0-1)**r))
        h = hurwitz_or_finite_part(r, bernoulli)
        if r == 1:
            coeff[r] -= (h + log_pi()) * Q(1, 2)
        else:
            coeff[r] += h * Q((-1)**r, r*2**r)
    # Formally substitute t=a*(sqrt(1+u)-1). Its zero constant term makes
    # composition through order exact using only coefficients through order.
    t = [Q(0)]
    choose = Q(1)
    for k in range(1, order+1):
        choose *= (Q(1, 2) - (k-1)) / k
        t.append(A * choose)
    power = [Q(1)] + [Q(0)] * order
    total = [box(0)] * (order+1)
    for r in range(1, order+1):
        power = [sum(power[i]*t[k-i] for i in range(k)) for k in range(order+1)]
        for k in range(r, order+1):
            total[k] += coeff[r] * power[k]
    moments = [total[k] * (((-1)**(k-1)*k) / W0) for k in range(1, order+1)]
    return moments, tail, prime_count, power_count


def pivots(matrix):
    """Symmetric elimination. Inertia equals signs of the enclosed LDL pivots."""
    a = [row[:] for row in matrix]
    result = []
    for k in range(len(a)):
        pivot = a[k][k]
        if pivot.lo <= 0 <= pivot.hi:
            raise ArithmeticError("interval LDL pivot contains zero")
        result.append(pivot)
        for i in range(k+1, len(a)):
            factor = a[i][k] / pivot
            for j in range(i, len(a)):
                a[i][j] -= factor * a[k][j]
                a[j][i] = a[i][j]
    return result


def first_ordinate(moments, nodes):
    """Use two polynomial inequalities and critical-line verification through 1000."""
    # The largest Ritz node suggests a lower bound. The other five nodes
    # specify the roots of a rational test polynomial P.
    lower = Q(nodes[-1].lo, D)
    roots = [Q(node.lo + node.hi, 2 * D) for node in nodes[:-1]]
    coefficients = [Q(1)]
    for root in roots:
        coefficients = [a - root*b for a, b in
                        zip([0] + coefficients, coefficients + [0])]
    integral = sum(a*b*moments[i+j+1] for i, a in enumerate(coefficients)
                   for j, b in enumerate(coefficients))
    norm = sum(a*b*moments[i+j] for i, a in enumerate(coefficients)
               for j, b in enumerate(coefficients))
    separation = integral - lower*norm
    if min(roots) <= Q(1, 200) or lower <= Q(1, 2) or separation.lo <= 0:
        raise ArithmeticError("finite-height separation failed")
    budget = W0 * Q(integral.hi, D)

    def atom_cost(y):
        return y**2 * prod(y-root for root in roots)**2

    # At an atom y of order m, m*y^2*P(y)^2 <= w0*L(y*P^2).
    # The left side increases strictly to the right of all five roots.
    if lower <= max(roots) or 2 * atom_cost(lower) <= budget or atom_cost(1) <= budget:
        raise ArithmeticError("first-ordinate isolation failed")
    lo, hi = lower, Q(1)
    for _ in range(48):
        mid = (lo + hi) / 2
        if atom_cost(mid) > budget:
            hi = mid
        else:
            lo = mid

    # Round the square roots of exact rational bounds outward to six decimals.
    scale = 10**6
    def floor_scaled_sqrt(rational):
        return isqrt((rational.numerator * scale**2) // rational.denominator)
    left = Q(floor_scaled_sqrt(W0/hi-W0), scale)
    right = Q(floor_scaled_sqrt(W0/lower-W0) + 1, scale)
    return {
        "finite_height_input": "All zeta zeros through height 1000 lie on the critical line (Platt and Trudgian).",
        "first_positive_ordinate": [box(left).strings()[0], box(right).strings()[1]],
        "analytic_order": 1,
        "lower_bound_on_L_y_minus_c_times_P_squared": separation.strings()[0],
        "test_polynomial_roots": [str(r) for r in roots],
        "upper_bound_on_w0_L_yP_squared": str(budget),
    }


def certify():
    moments, tail, prime_count, power_count = shifted_moments()
    dim = ORDER//2
    H = [[moments[i+j] for j in range(dim)] for i in range(dim)]
    X = [[moments[i+j+1] for j in range(dim)] for i in range(dim)]

    def affine(left, right, multiplier):
        return [[a+b*multiplier for a,b in zip(la,ra)] for la,ra in zip(left,right)]

    localizers = {}
    for name, matrix in (("H", H), ("X", X), ("H-X", affine(H, X, -1))):
        positive_pivots = pivots(matrix)
        if min(p.lo for p in positive_pivots) <= 0:
            raise ArithmeticError("localizer strict positivity failed")
        localizers[name] = [p.strings() for p in positive_pivots]

    @lru_cache(None)
    def below(x):
        # H>0 implies the negative inertia of X-xH counts eigenvalues below x.
        return sum(p.hi < 0 for p in pivots(affine(X, H, -x)))

    nodes = []
    node_intervals = []
    for k in range(dim):
        lo, hi = Q(0), Q(1)
        for _ in range(44):
            mid = (lo+hi)/2
            if below(mid) <= k:
                lo = mid
            else:
                hi = mid
        if (below(lo), below(hi)) != (k, k+1):
            raise ArithmeticError("unresolved node")
        node = bounds(lo, hi)
        node_intervals.append(node)
        nodes.append({"interval": node.strings(), "negative_inertias": [k, k+1]})

    # Weights are evaluations of the moment functional on Lagrange basis polynomials.
    for i, node in enumerate(node_intervals):
        polynomial = [box(1)]
        denominator = box(1)
        for j, other in enumerate(node_intervals):
            if i == j:
                continue
            polynomial = [a - other*b for a, b in
                          zip([box(0)] + polynomial, polynomial + [box(0)])]
            denominator = denominator * (node - other)
        weight = sum(c*m for c, m in zip(polynomial, moments)) / denominator
        if weight.lo <= 0:
            raise ArithmeticError("Gaussian weight positivity failed")
        nodes[i]["quadrature_weight"] = weight.strings()

    differences = {}
    row = moments
    for r in range(ORDER):
        if min(m.lo for m in row) <= 0:
            raise ArithmeticError("Hausdorff difference positivity failed")
        differences[str(r)] = {"count": len(row), "minimum_lower_bound": Box(min(m.lo for m in row), min(m.lo for m in row)).strings()[0]}
        row = [a-b for a,b in zip(row,row[1:])]
    return {
        "function": "F(w)=xi(1/2+sqrt(w)) for the Riemann xi function",
        "moment": "b_n=w0^n p_(n+1)(w0), n=0,...,11",
        "s0": S0, "a": str(A), "w0": str(W0),
        "prime_power_cutoff": N, "primes_included": prime_count, "prime_powers_included": power_count,
        "absolute_tail_per_log_zeta_coefficient_in_s": str(tail),
        "euler_maclaurin_start": M, "bernoulli_max_index": 2*J,
        "interval_grid": f"10^-{DIGITS}", "moment_intervals": [m.strings() for m in moments],
        "matrices": "H_ij=b_(i+j), X_ij=b_(i+j+1), i,j=0,...,5",
        "certified_LDL_pivots": localizers,
        "hausdorff_differences": "entry r covers (-1)^r Delta^r b_n for 0<=n<=11-r",
        "hausdorff_difference_summary": differences,
        "generalized_eigenvalues_X_H_increasing": nodes,
        "scope": "Unconditional six-atom positive quadrature representing the exact moments through degree 11. The pencil intervals enclose quadrature nodes.",
        "finite_height_spectral_consequence": first_ordinate(moments, node_intervals),
    }


def certify_untwisted_cone():
    """Certify the scalar bounds in the untwisted proof for j <= 2(n+1)."""
    moments, _, prime_count, power_count = shifted_moments(order=32)
    # The sum over positive ordinates of y^k is w0*b_(k-1).
    sums = [None] + [(Q(moment.lo, D)*W0, Q(moment.hi, D)*W0)
                     for moment in moments]
    atoms = []
    for lower, upper, k, m, q in (
        (Q("0.5459722"), Q("0.5459726"), 32, 32, 3),
        (Q("0.3477"), Q("0.353"), 15, 16, 4),
    ):
        # All arguments have modulus < 1/30. The consecutive-sum ratio
        # bounds the maximum radius below. A conjugate pair, or a multiple
        # real atom, would exceed the upper bound for the q-th power sum.
        if not (sums[k-1][0] > 0 and sums[k][0] > lower*sums[k-1][1]
                and sums[q][1] < 2*(1-Q(q*q, 1800))*lower**q
                and sums[m][1] < upper**m):
            raise ArithmeticError("real atom isolation failed")
        atoms.append([str(lower), str(upper)])
        for i in range(1, len(sums)):
            lo, hi = sums[i]
            sums[i] = (lo-upper**i, hi-lower**i)

    radius, factor = Q("0.302"), Q("0.699")
    cos_bound = 1-Q(1, 1800)
    lower, upper = map(Q, atoms[-1])
    checks = (
        sums[6][1] < (1-Q(36, 1800))*radius**6,
        1-2*cos_bound*radius+radius**2 < factor**2,
        45*(1-3*radius) >= 6*(1-radius),
        radius < Q(1, 3) < lower,
        radius*factor**2 < upper*(1-upper)**2,
    )
    if not all(checks):
        raise ArithmeticError("cone domination failed")
    ordinate_intervals = [["14.134723", "14.134735"], ["20.984", "21.231"]]
    for atom, ordinate in zip(atoms, ordinate_intervals):
        lo, hi = map(Q, atom)
        left, right = map(Q, ordinate)
        if not (left**2 < W0*(1/hi-1) and W0*(1/lo-1) < right**2):
            raise ArithmeticError("ordinate enclosure failed")
    if W0*(1/radius-1)-Q(1, 4) <= 23**2:
        raise ArithmeticError("ordinate ordering failed")
    return {
        "w0": str(W0), "moments": 32, "prime_power_cutoff": N,
        "primes_included": prime_count, "prime_powers_included": power_count,
        "simple_real_atom_intervals": atoms,
        "first_two_positive_ordinate_intervals": ordinate_intervals,
        "tail_sixth_absolute_power_sum_less_than": str(radius**6),
        "conclusion": "d_(p-1,j)>0 for all integers p>=1 and 0<=j<=2p",
    }


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description="Verify interval bounds from the untwisted Euler product.")
    parser.add_argument("--untwisted-cone", action="store_true",
                        help="verify positivity on the cone j <= 2(n+1)")
    args = parser.parse_args()
    result = certify_untwisted_cone() if args.untwisted_cone else certify()
    print(json.dumps(result, indent=2))
