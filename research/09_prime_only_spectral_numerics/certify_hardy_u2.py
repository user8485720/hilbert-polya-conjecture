"""Enclose ||R_15^2||_1 from the two-node singular determinant and Euler products.

Run with Python 3 and python-flint 0.8.0. All numerical operations entering the
certificate use Arb or Acb balls. The lattice tails and alias bound are included.
"""
from math import isqrt

from flint import acb, arb, ctx


B = 15
PRIME_CUTOFF = 4096
SUBDIVISIONS = 4
LEFT = -96
RIGHT = 240


def prime_logs():
    sieve = bytearray([1]) * (PRIME_CUTOFF + 1)
    for p in range(2, isqrt(PRIME_CUTOFF) + 1):
        if sieve[p]:
            sieve[p*p::p] = bytes((PRIME_CUTOFF - p*p) // p + 1)
    return [arb(p).log() for p in range(2, PRIME_CUTOFF + 1) if sieve[p]]


def log_zeta_euler(s, logs):
    """Enclose the Euler product and all integers missing from its expansion."""
    sigma = s.real
    if sigma > 256:
        # The entire tail starting at n=2 is at most 2^-sigma*(1+2/(sigma-1)).
        partial = acb(1)
        tail = arb(2)**-255
    else:
        partial = acb(1)
        for logp in logs:
            partial /= 1 - (-s*logp).exp()
        tail = arb(PRIME_CUTOFF)**(1-sigma) / (sigma-1)
    return (partial + acb(arb(0, tail), arb(0, tail))).log()


def log_xi(s, log_zeta, log_pi):
    return (s*(s-1)/2).log() - (s/2)*log_pi + (s/2).lgamma() + log_zeta


def log_determinant(t, anchor, logs, log_pi):
    y = t.exp()
    c = acb(B*B, (t/2).exp()).sqrt()
    next_c = 1+c
    zeta_next = log_zeta_euler(next_c, logs)
    outer_log = 4*(log_xi(next_c, zeta_next, log_pi).real - anchor)
    theta = (c-1)/(c+1) * (log_pi/2 + (c/2).lgamma() - (next_c/2).lgamma()
                            + log_zeta_euler(c, logs) - zeta_next).exp()

    # W and G each have equal real diagonal entries and conjugate off-diagonals.
    derivative = c.conjugate()-c
    d = (B-c)**2
    w_diag = (abs(d)**2+y) / (2*c.real*abs(derivative)**2)
    w_off = (d**2+y) / (2*c*derivative**2)
    g_diag = (1-abs(theta)**2) / (2*c.real)
    g_off = (1-theta.conjugate()**2) / (2*c.conjugate())
    trace_wg = 2*(w_diag*g_diag + (w_off*g_off.conjugate()).real)
    det_wg = (w_diag**2-abs(w_off)**2)*(g_diag**2-abs(g_off)**2)
    correction = 1-trace_wg+det_wg
    if not correction > 0:
        raise ArithmeticError('unresolved sign of the determinant correction')
    return outer_log + correction.log()


def main():
    ctx.prec = 320
    logs = prime_logs()
    pi = arb.pi()
    log_pi = pi.log()
    s0 = acb(1+B)
    anchor = log_xi(s0, log_zeta_euler(s0, logs), log_pi).real
    h = arb(1)/SUBDIVISIONS
    partial = arb(0)
    for j in range(LEFT*SUBDIVISIONS, RIGHT*SUBDIVISIONS + 1):
        t = j*h
        value = log_determinant(t, anchor, logs, log_pi)
        if not value > 0:
            raise ArithmeticError(f'unresolved positive log determinant at index {j}')
        partial += (-t/2).exp()*value
    partial *= h/(2*pi)

    left_tail = h/(2*pi) * (arb(LEFT)/2).exp() / (B*B*((h/2).exp()-1))
    q = (-h/4).exp()
    right_tail = 16*h/(2*pi) * (-arb(RIGHT)/4).exp() * (
        (arb(2).log()+arb(RIGHT)/4)*q/(1-q) + h/4*q/(1-q)**2)
    alias = 4/((2*pi**2/h).exp()-1)
    lower = partial/(1+alias)
    upper = (partial+left_tail+right_tail)/(1-alias)
    print('Euler primes:', len(logs), ' lattice nodes:', (RIGHT-LEFT)*SUBDIVISIONS + 1)
    print('Normalized finite sum:', partial)
    print('Left and right tail bounds:', left_tail, right_tail)
    print('Relative lattice error bound:', alias)
    print('U2 lower:', lower.lower())
    print('U2 upper:', upper.upper())


if __name__ == '__main__':
    main()
