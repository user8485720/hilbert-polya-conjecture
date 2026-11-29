"""Directed serialization of finite mpmath binary interval endpoints."""
import math
import sys
from decimal import Context, Decimal, ROUND_CEILING, ROUND_FLOOR
from fractions import Fraction


if sys.flags.optimize:
    raise RuntimeError("These diagnostics use assertions and require a non-optimized Python interpreter.")


def endpoint_fraction(x, index):
    if isinstance(x, (int, float)):
        return Fraction(x)
    if hasattr(x, "_mpi_"):
        point = x._mpi_[index]
    else:
        point = x._mpf_
    sign, mantissa, exponent, bits = point
    if bits < 0:
        raise ValueError("Nonfinite interval endpoint")
    value = -mantissa if sign else mantissa
    return Fraction(value << exponent, 1) if exponent >= 0 else Fraction(value, 1 << -exponent)


def _decimal_endpoint(x, index, digits):
    endpoint = endpoint_fraction(x, index)
    direction = ROUND_FLOOR if index == 0 else ROUND_CEILING
    ctx = Context(prec=digits, rounding=direction)
    return str(ctx.divide(Decimal(endpoint.numerator), Decimal(endpoint.denominator)))


def iv_lo_str(x, digits=60):
    return _decimal_endpoint(x, 0, digits)


def iv_hi_str(x, digits=60):
    return _decimal_endpoint(x, 1, digits)


def _float_endpoint(x, index):
    endpoint = endpoint_fraction(x, index)
    result = float(endpoint)
    value = Fraction.from_float(result)
    if index == 0 and value > endpoint:
        result = math.nextafter(result, -math.inf)
    if index == 1 and value < endpoint:
        result = math.nextafter(result, math.inf)
    if not math.isfinite(result):
        raise ValueError("Interval endpoint is outside the finite binary64 range")
    return result


def iv_lo_float(x):
    return _float_endpoint(x, 0)


def iv_hi_float(x):
    return _float_endpoint(x, 1)
