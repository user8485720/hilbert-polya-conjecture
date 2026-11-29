"""Certify the constants in the all-degree slope budget using rational arithmetic."""

from fractions import Fraction as Q
from math import factorial


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def atan_bounds(x):
    """Alternating series for 0 < x < 1, through two successive partial sums."""
    lower = sum((-1)**k * x**(2*k + 1) / (2*k + 1) for k in range(16))
    return lower, lower + x**33 / 33


def trig_bounds(lo, hi, parity):
    """Taylor at zero through degree 24, with a Lipschitz bound on the argument."""
    mid = (lo + hi) / 2
    val = sum((-1)**((k - parity)//2) * mid**k / factorial(k)
              for k in range(parity, 25, 2))
    err = abs(mid)**25 / factorial(25) + (hi - lo) / 2
    return val - err, val + err


def exp_partial(x, degree):
    return sum((x**k / factorial(k) for k in range(degree + 1)), Q(0))


def kernel_budget(pi_lo, pi_hi, tau, m, energy):
    # a=1/sqrt(2), C_MT=1/2+a cot(a). Narrow rational bounds keep
    # the Taylor evaluations inexpensive after Machin's formula is checked.
    a_lo = Q("0.7071067811865475")
    a_hi = a_lo + Q("0.0000000000000001")
    require(2*a_lo**2 < 1 < 2*a_hi**2, "inverse square-root enclosure")
    sin_lo, sin_hi = trig_bounds(a_lo, a_hi, 1)
    cos_lo, cos_hi = trig_bounds(a_lo, a_hi, 0)
    require(min(sin_lo, cos_lo) > 0, "cotangent signs")
    acot_lo = a_lo*cos_lo/sin_hi
    require(Q(1, 2) + a_hi*cos_hi/sin_lo < energy, "MT energy")

    lower = []
    for v in (2*tau, 4*tau):
        x_lo, x_hi = v*pi_lo, v*pi_hi
        sin_lo, _ = trig_bounds(x_lo, x_hi, 1)
        _, cos_hi = trig_bounds(x_lo, x_hi, 0)
        numerator = 2*acot_lo*x_lo*sin_lo - cos_hi
        require(sin_lo > 0 and numerator > 0 and 2*x_lo*x_lo > 1, "kernel signs")
        lower.append(numerator / (2*x_hi*x_hi - 1))
    k0, k1 = lower
    require(k0 > Q(".7188") and k1 > Q(".1599"), "kernel minima")
    require(2*(2-k0) < m and Q(4, 3)*(3-(4*k0+2*k1)/3) < m, "cluster costs")


def shifted_moment(pi_lo, pi_hi, shift, theta, cost):
    # Young's main term for P(u)=u. Its coefficient 1-t+t^2/3
    # decreases throughout the enclosed range of t=theta*a.
    a_lo, a_hi = 2*pi_lo*shift, 2*pi_hi*shift
    t_lo, t_hi = theta*a_lo, theta*a_hi
    require(0 < t_lo < t_hi < Q(3, 2), "shift range")
    # The odd Taylor polynomial at a negative argument is a lower bound.
    exp_lower = exp_partial(-2*a_hi, 25)
    require(0 < exp_lower < 1, "exponential signs")
    main_upper = 1 + (1-exp_lower)*(1-t_lo+t_lo**2/3)/(2*t_lo)
    require(main_upper < exp_partial(4*pi_lo*cost, 14), "shifted moment")


def envelope_area(pi_lo):
    # For b>0 the four bounds below follow from atan(x)<=x, the
    # alternating integral remainder, and atan(x)>=x/(1+x^2).
    scale = 10**8
    total = 0
    for i in range(1200):
        r = Q(i, 100)
        value = Q(1)
        if r > 1:
            b = (r - 1/r)/2
            d = 1 + b*b
            angle = max(pi_lo-b, pi_lo/2+b/d, pi_lo/2+1/b-1/(3*b**3),
                        pi_lo-b+b**3/3-b**5/5)
            # Two Newton iterates from an upper bound for sqrt(d).
            upper_root = 1+b
            for _ in range(2):
                upper_root = (upper_root + d/upper_root)/2
            value = min(value, 2*upper_root/(d*exp_partial(b*angle, 8)))
        total += -((-value.numerator*scale)//value.denominator)
    mesh = Q(total, 100*scale)
    # F is nonincreasing, so the left-endpoint mesh is an upper sum.
    # On r>=12, b>0.49r and F(r)<=2 exp(-0.49 pi r/2).
    rate = Q(".49")*pi_lo/2
    tail = 2/(rate*exp_partial(12*rate, 32))
    require(mesh < Q("1.838468") and tail < Q(".00026"), "envelope integral")
    return mesh, tail


def main():
    lo5, hi5 = atan_bounds(Q(1, 5))
    lo239, hi239 = atan_bounds(Q(1, 239))
    pi_lo, pi_hi = Q("3.141592653589793"), Q("3.141592653589794")
    require(pi_lo < 16*lo5-4*hi239 < 16*hi5-4*lo239 < pi_hi, "Machin bounds")
    tau, shift, theta = Q(".225"), Q(".21"), Q(".49")
    m, energy, displacement = Q("2.581"), Q("1.328"), Q(".0242")
    kernel_budget(pi_lo, pi_hi, tau, m, energy)
    shifted_moment(pi_lo, pi_hi, shift, theta, displacement)
    mesh, tail = envelope_area(Q("3.14159"))
    area = Q("1.84")
    require(mesh + tail < area, "area budget")

    dilation, buffer, slack = Q(".001"), Q(".0004"), Q(".001")
    a = (4-m-energy)/(3-m)
    b = (3*m-7)/(3-m)
    cost_per_unit = (1+dilation)*area/tau
    # Markov on the sum of capped pair losses at threshold 1-slack.
    # f is the number of upper-right zeros counted with multiplicity / N.
    margin = a - cost_per_unit*displacement/(1-slack)
    f_coefficient = 1+b - (1+buffer+cost_per_unit*shift)/(1-slack)
    require(b >= 0 and margin > Q(".0188") and f_coefficient > Q(".0510"),
            "pre-cutoff survivor budget")
    print("K(.45) > .7188, K(.90) > .1599, cluster costs < 2.581, C_MT < 1.328")
    print("Sum of positive excess displacements / N <= .0242 + o(1)")
    print(f"Envelope mesh <= {mesh}, tail < .00026, total area < 1.84")
    print(f"Pre-cutoff survivor fraction >= {margin} + ({f_coefficient}) f - o(1)")
    print("This exceeds .0188 + .0510 f - o(1).")


if __name__ == "__main__":
    main()
