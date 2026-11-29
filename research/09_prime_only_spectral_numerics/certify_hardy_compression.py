"""Enclose a three-dimensional compression of the Hardy quotient at b=15.

In the basis of reproducing kernels at X, the compressed adjoint resolvent
has coefficient matrix C solving G C = A. Each interval has inclusive endpoints.
"""
import json
from fractions import Fraction as Q
from math import comb, isqrt
from pathlib import Path

from certify_euler_moments import bounds, box
from certify_interpolated_cone import pi_interval


B = 15
X = (8, 16, 32)
PRIME_CUTOFF = 4096


def primes_through(n):
    sieve = bytearray([1]) * (n + 1)
    for p in range(2, isqrt(n) + 1):
        if sieve[p]:
            sieve[p*p::p] = bytes((n - p*p) // p + 1)
    return [p for p in range(2, n + 1) if sieve[p]]


def theta(s, primes, pi):
    # Each local factor of zeta(s)/zeta(s+1) is 1+(p-1)/(p*(p^s-1)).
    ratio = box(1)
    for p in primes:
        ratio *= 1 + Q(p - 1, p * (p**s - 1))
    # The omitted product is between 1 and the sum of n^(-s) over integers
    # with every prime factor > cutoff, including 1. Bound its tail by an integral.
    ratio *= bounds(1, 1 + Q(1, (s-1) * PRIME_CUTOFF**(s-1)))
    k = s // 2
    if s % 2:
        gamma = pi * Q(comb(2*k, k), 4**k)
    else:
        gamma = Q(4**k, k * comb(2*k, k))
    return ratio * gamma * Q(s-1, s+1)


def solve_gram(gram, entries):
    """Solve the interval system and certify Gram positivity from its pivots."""
    size = len(gram)
    rows = [g + a for g, a in zip(gram, entries)]
    for k in range(size):
        pivot = rows[k][k]
        if pivot.lo <= 0:
            raise ArithmeticError("Gram pivot is not strictly positive")
        for j in range(k+1, 2*size):
            rows[k][j] = rows[k][j] / pivot
        for i in range(size):
            if i != k:
                factor = rows[i][k]
                for j in range(k+1, 2*size):
                    rows[i][j] -= factor * rows[k][j]
    return [row[size:] for row in rows]


def main():
    primes = primes_through(PRIME_CUTOFF)
    pi = bounds(*(Q(x) for x in pi_interval()))
    values = {s: theta(s, primes, pi) for s in (B, *X)}

    def kernel(x, y):
        return (box(1) - values[x]*values[y]) / (x+y)

    gram = [[kernel(x, y) for y in X] for x in X]
    entries = [[(kernel(B, y) - g) / (x-B) for y, g in zip(X, row)]
               for x, row in zip(X, gram)]
    matrix = solve_gram(gram, entries)
    trace = sum(row[i] for i, row in enumerate(matrix))
    record = json.loads(Path(__file__).with_name("euler_moment_certificate.json").read_text())
    if record["s0"] != B+1 or Q(record["a"]) != B+Q(1, 2):
        raise ValueError("Euler moment certificate has a different anchor")
    total = (2*B+1) * bounds(*(Q(x) for x in record["moment_intervals"][0]))
    fraction = trace / total
    if trace.lo <= 0 or (total - trace).lo <= 0:
        raise ArithmeticError("captured trace is not certified strictly between zero and total")

    # G defines the inner product. The Gram adjoint of C has matrix G^-1 A^T.
    adjoint = solve_gram(gram, [list(column) for column in zip(*entries)])
    finite_hs2 = sum(matrix[i][j] * adjoint[j][i]
                     for i in range(len(X)) for j in range(len(X)))
    # The rank-one model-space defect gives ||R_b||_HS^2 = (L - K(b,b)/2)/b.
    total_hs2 = (total - kernel(B, B)/2) / B
    # Two-sided orthogonal compression R -> P R P is an orthogonal HS projection.
    residual_hs2 = total_hs2 - finite_hs2
    coarse_bound = 2*(total-trace)/B
    if min(finite_hs2.lo, residual_hs2.lo) <= 0 or residual_hs2.hi > coarse_bound.hi:
        raise ArithmeticError("Hilbert-Schmidt norm decomposition failed")
    print(json.dumps({
        "anchor": B,
        "kernel_nodes": X,
        "prime_cutoff": PRIME_CUTOFF,
        "prime_count": len(primes),
        "coefficient_matrix_intervals": [[x.strings() for x in row] for row in matrix],
        "compressed_real_trace_interval": trace.strings(),
        "total_euler_trace_interval": total.strings(),
        "captured_trace_fraction_interval": fraction.strings(),
        "total_squared_hilbert_schmidt_norm_interval": total_hs2.strings(),
        "compressed_squared_hilbert_schmidt_norm_interval": finite_hs2.strings(),
        "retained_squared_hilbert_schmidt_fraction_interval": (finite_hs2/total_hs2).strings(),
        "squared_hilbert_schmidt_remainder_interval": residual_hs2.strings(),
        "coarse_squared_hilbert_schmidt_remainder_upper_bound": coarse_bound.strings()[1],
    }, indent=2))


if __name__ == "__main__":
    main()
