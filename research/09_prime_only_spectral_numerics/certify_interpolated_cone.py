"""Enclose critical-line signs by interpolation from real untwisted Euler products."""
import json
from decimal import Context, Decimal, ROUND_CEILING, ROUND_FLOOR
from fractions import Fraction as Q
from math import ceil, factorial, floor, isqrt, prod

from certify_euler_moments import D, W0, shifted_moments


DOWN = Context(prec=580, rounding=ROUND_FLOOR)
UP = Context(prec=580, rounding=ROUND_CEILING)
GRID = 10**550
SIGN_GRID = 10**65
CUTOFF = 32768
HEIGHT = 100
# s_i = 96 + i/5, v_i = (s_i - 1/2)^2 = V_i/100
SCALED_NODES = [(955+2*i)**2 for i in range(521)]


def rounded(q, context):
    return context.divide(Decimal(q.numerator), Decimal(q.denominator))


def exp_bounds(lo, hi):
    # Decimal exp and ln are correctly rounded to nearest. Widen each endpoint.
    return DOWN.next_minus(DOWN.exp(lo)), UP.next_plus(UP.exp(hi))


def log_bounds(lo, hi):
    return DOWN.next_minus(DOWN.ln(lo)), UP.next_plus(UP.ln(hi))


def pi_interval():
    def arctangent(q):
        lower = sum(Q((-1)**j, (2*j+1)*q**(2*j+1)) for j in range(420))
        return lower, lower + Q(1, 841*q**841)
    a, b = arctangent(5)
    c, d = arctangent(239)
    return rounded(16*a-4*d, DOWN), rounded(16*b-4*c, UP)


def small_gamma(x):
    """Gamma(x) for 1 <= x < 2, from the lower incomplete gamma series."""
    cutoff = 2048
    log_lo, log_hi = log_bounds(Decimal(cutoff), Decimal(cutoff))
    pref_lo, pref_hi = exp_bounds(DOWN.subtract(DOWN.multiply(x, log_lo), cutoff),
                                  UP.subtract(UP.multiply(x, log_hi), cutoff))
    tail = UP.multiply(cutoff+1, exp_bounds(Decimal(-cutoff), Decimal(-cutoff))[1])
    sums = []
    for ctx in (DOWN, UP):
        term = ctx.divide(1, x)
        total = term
        for j in range(1, 6501):
            term = ctx.divide(ctx.multiply(term, cutoff), ctx.add(x, j))
            total = ctx.add(total, term)
        # Every subsequent term has ratio below one half.
        sums.append(total if ctx is DOWN else ctx.add(total, term))
    return DOWN.multiply(pref_lo, sums[0]), UP.add(UP.multiply(pref_hi, sums[1]), tail)


def root_floor(n, degree):
    """Integer Newton iteration for the floor of the positive real root."""
    x = 1 << ((n.bit_length()+degree-1)//degree)
    while True:
        y = ((degree-1)*x+n//x**(degree-1))//degree
        if y >= x:
            return x
        x = y


def prime_log_grid():
    sieve = bytearray([1]) * (CUTOFF+1)
    sieve[:2] = bytes(2)
    for p in range(2, isqrt(CUTOFF)+1):
        if sieve[p]:
            sieve[p*p::p] = bytes((CUTOFF-p*p)//p+1)
    sums = [0] * len(SCALED_NODES)
    count = 0
    root_numerator = GRID**5
    for p in range(2, CUTOFF+1):
        if not sieve[p]:
            continue
        n, multiplicity = p, 1
        while n <= CUTOFF:
            count += 1
            ratio = root_floor(root_numerator//n, 5)
            term = GRID//(multiplicity*n**96)
            for i in range(len(sums)):
                if term == 0:
                    break
                sums[i] += term
                term = term*ratio//GRID
            n, multiplicity = n*p, multiplicity+1
    return sums, count


def interpolation_weights():
    """Enclose the signed, scaled Lagrange weights at the reference height."""
    logs, count = prime_log_grid()
    log_pi_lo, log_pi_hi = log_bounds(*pi_interval())
    gammas = [small_gamma(Decimal(10+r)/10) for r in range(10)]
    values = []
    for i, v in enumerate(SCALED_NODES):
        s = Q(480+i, 5)
        units, residue = divmod(480+i, 10)
        gamma_lo, gamma_hi = gammas[residue]
        rising = Q(prod(10*j+residue for j in range(1, units)), 10**(units-1))
        # The floor recurrence loses <16 grid units per prime power.
        # Integrating t^(-s) bounds all omitted prime powers.
        zlo = Q(logs[i], GRID)
        exponent = int(s)-1
        zhi = Q(logs[i]+16*count, GRID) + Q(1, exponent*CUTOFF**exponent)
        gamma_argument = Decimal(480+i)/10
        lo, hi = exp_bounds(DOWN.subtract(rounded(zlo, DOWN), UP.multiply(gamma_argument, log_pi_hi)),
                            UP.subtract(rounded(zhi, UP), DOWN.multiply(gamma_argument, log_pi_lo)))
        numerator = prod(other+100*HEIGHT**2 for other in SCALED_NODES if other != v)
        denominator = prod(abs(other-v) for other in SCALED_NODES if other != v)
        prefactor = s*(s-1)/2*rising*Q(numerator, denominator)*SIGN_GRID
        low = DOWN.multiply(DOWN.multiply(lo, gamma_lo), rounded(prefactor, DOWN))
        high = UP.multiply(UP.multiply(hi, gamma_hi), rounded(prefactor, UP))
        low = int(low.to_integral_value(rounding=ROUND_FLOOR))
        high = int(high.to_integral_value(rounding=ROUND_CEILING))
        values.append((low, high) if i%2 == 0 else (-high, -low))
    return values, count


def interpolation_error():
    radius = 516**2
    # F is bounded on this circle by xi(520), using the elementary product
    # at w0 and its nonnegative Taylor coefficients in the positive direction.
    xi_bound = Q(520**2*factorial(259), 3**260)
    ratio = Q(prod(v+100*HEIGHT**2 for v in SCALED_NODES),
              prod(100*radius-v for v in SCALED_NODES))
    bound = SIGN_GRID*xi_bound*radius*ratio/(radius-HEIGHT**2)
    if bound >= 1:
        raise ArithmeticError("interpolation error exceeds the stated bound")
    return ceil(bound)


def brackets(weights, error):
    def sign(t):
        # The multiplier of the interpolant is positive. Work in integer grid units.
        t2 = 100*t.numerator**2
        scale = t.denominator**2
        low, high = -error, error
        for v, (a, b) in zip(SCALED_NODES, weights):
            num = (v+100*HEIGHT**2)*scale
            den = v*scale+t2
            low += a*num//den
            high -= (-b*num)//den
        if low > 0:
            return 1
        if high < 0:
            return -1
        return 0

    roots = []
    left_sign = sign(Q(0))
    for endpoint in range(1, HEIGHT+1):
        right_sign = sign(Q(endpoint))
        if not left_sign or not right_sign:
            raise ArithmeticError("unit mesh sign unresolved")
        if left_sign != right_sign:
            lo, hi = Q(endpoint-1), Q(endpoint)
            for _ in range(80):
                mid = (lo+hi)/2
                middle_sign = sign(mid)
                if middle_sign == 0:
                    break
                if middle_sign == left_sign:
                    lo = mid
                else:
                    hi = mid
            roots.append((lo, hi))
        left_sign = right_sign
    return roots


def certify_cone(roots):
    k = 14
    moments, _, _, _ = shifted_moments(k)
    atoms = [(W0/(W0+b*b), W0/(W0+a*a)) for a, b in roots]
    budget = W0*Q(moments[-1].hi, D)-sum(lo**k for lo, _ in atoms)
    initial_radius = Q(1, 40)
    radius, factor = Q("0.0232"), Q("0.976802")
    if not (0 < budget < (1-Q(k*k, 1800))*initial_radius**k
            and W0*(1/initial_radius-1)-Q(1, 4) > 95**2
            and budget < 2*(1-Q(k*k, 2*95**2))*radius**k
            and W0*(1/radius-1)-Q(1, 4) > (HEIGHT+Q(1, 2))**2):
        raise ArithmeticError("residual moment budget failed")

    # The mesh signs force an even number of remaining real zeros per interval.
    # Two such modes below HEIGHT would alone exceed the residual budget.
    if W0/(W0+HEIGHT**2) <= radius or any(lo < 1 for lo, _ in roots):
        raise ArithmeticError("critical-line count on the frequency band failed")

    # Each witness exceeds radius*factor^c at both endpoints c=0,40.
    witnesses = [(lo, hi) for lo, hi in atoms
                 if lo > radius and lo*(1-hi)**40 > radius*factor**40]
    if len(witnesses) < 2:
        raise ArithmeticError("two dominating real modes are required")
    if not (1-2*(1-Q(1, 20000))*radius+radius**2 < factor**2
            and 40*radius < 1-radius and W0-(W0+Q(1,4))*radius > 15**2
            and 150*(1-39*radius) >= k*(1-radius)
            and 300*(1-41*radius) >= k*(1-radius)):
        raise ArithmeticError("angular or radial cone comparison failed")
    scale = 10**6
    return [[floor(lo*scale), ceil(hi*scale)] for lo, hi in witnesses]


def main():
    weights, count = interpolation_weights()
    error = interpolation_error()
    roots = brackets(weights, error)
    witnesses = certify_cone(roots)
    print(json.dumps({
        "w": str(W0), "euler_samples": len(SCALED_NODES), "prime_power_cutoff": CUTOFF,
        "prime_powers_per_sample": count, "mesh_height": HEIGHT,
        "disjoint_critical_line_sign_changes": len(roots),
        "simple_positive_zeros_through_mesh_height": len(roots),
        "residual_power_sum_order": 14, "nonreal_radius_upper_bound": "0.0232",
        "dominating_real_mode_intervals_in_millionths": witnesses,
        "conclusion": "d_(p-1,j)>0 for every integer p>=1 and 0<=j<=40p",
    }, indent=2))


if __name__ == "__main__":
    main()
