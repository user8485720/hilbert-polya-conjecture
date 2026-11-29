"""
Module 04: Arithmetic Fejer-Weil Spectral Multiplicity Functional & Graded Fock-Weil Lift.

STRICT ANTI-CIRCULARITY GUARANTEE:
- All prime-only functions in Section A and Section B compute m_chi(lambda; T) = T_chi(k_{T, lambda})
  and its C^4_c Hann-Fejer companion strictly from prime powers p^r <= exp(T) (or prime ideals
  N(p)^r <= exp(T) for Dedekind zeta functions), character values chi(p^r), and archimedean
  Gamma'/Gamma integrals.
- ZERO calls to `find_l_zeros`, `zetazero`, `dirichlet_L_mp`, or `xi_chi_mp` occur anywhere in
  this module.
- `00_shared_spec/reference_zeros_for_validation_only.json` is opened and read ONLY inside the
  clearly separated final validation routine `post_hoc_validation_against_reference_zeros`
  after all prime-only scans, peak detections, and multiplicity evaluations are complete.
"""

from __future__ import annotations

import json
import math
import sys
import time
from pathlib import Path
from typing import Callable, Dict, List, Optional, Sequence, Tuple

import mpmath as mp
import numpy as np

# Import purely arithmetic definitions from 00_shared_spec/conventions.py.
# Explicitly do NOT import find_l_zeros, xi_chi_mp, dirichlet_L_mp, or completed_Lambda_mp.
SHARED_SPEC_DIR = Path(__file__).resolve().parent.parent / "00_shared_spec"
if str(SHARED_SPEC_DIR) not in sys.path:
    sys.path.insert(0, str(SHARED_SPEC_DIR))

from conventions import (  # noqa: E402
    CHARACTERS,
    CharacterSpec,
    A_inf_freq,
    mp_chi_val,
    von_mangoldt_table,
)


# =============================================================================
# SECTION A: Prime-Only Arithmetic Fejer-Weil & Hann-Fejer Kernels and Integrals
# =============================================================================

def fejer_kernel_mp(x: mp.mpf, T: mp.mpf, lam: mp.mpf) -> mp.mpc:
    """
    Fejer wavepacket kernel:
        k_{T, lam}(x) = (1/T) * (1 - |x|/T)_+ * exp(-i * lam * x),
    supported on [-T, T], with k_{T, lam} = psi_{T, lam} * psi_{T, lam}^*
    for psi_{T, lam}(x) = (1/T) * 1_{[-T/2, T/2]}(x) * exp(-i * lam * x).
    """
    ax = abs(x)
    if ax >= T:
        return mp.mpc(0)
    return ((1 - ax / T) / T) * mp.exp(-1j * lam * x)


def fejer_kernel_hat_mp(z: mp.mpc, T: mp.mpf, lam: mp.mpf) -> mp.mpc:
    """
    Exact Fourier-Laplace transform under hat{h}(z) = int h(x) exp(+i*z*x) dx:
        hat{k}_{T, lam}(z) = (sin(T*(z - lam)/2) / (T*(z - lam)/2))^2.
    """
    u = T * (z - lam) / 2
    if abs(u) < mp.mpf("1e-20"):
        return mp.mpc(1) - (u ** 2) / 3
    return (mp.sin(u) / u) ** 2


def hann_fejer_kernel_mp(x: mp.mpf, T: mp.mpf, lam: mp.mpf) -> mp.mpc:
    """
    C^4_c smoothed raised-cosine Fejer-de la Vallee Poussin wavepacket:
        k^{Hann}_{T, lam} = phi^{Hann}_{T, lam} * (phi^{Hann}_{T, lam})^*,
    where phi^{Hann}_{T, lam}(x) = (1/T) * (1 + cos(2*pi*x/T)) * 1_{[-T/2, T/2]}(x) * exp(-i*lam*x).
    Has O((T * |w - lam|)^{-6}) spectral tail decay.
    """
    ax = abs(x)
    if ax >= T:
        return mp.mpc(0)
    s = ax / T
    env = (
        (1 - s) * (1 + mp.mpf("0.5") * mp.cos(2 * mp.pi * s))
        + (3 / (4 * mp.pi)) * mp.sin(2 * mp.pi * s)
    ) / T
    return env * mp.exp(-1j * lam * x)


def hann_fejer_kernel_hat_mp(z: mp.mpc, T: mp.mpf, lam: mp.mpf) -> mp.mpc:
    """
    Exact Fourier-Laplace transform of k^{Hann}_{T, lam}:
        hat{k}^{Hann}_{T, lam}(z) = ( (sin u / u) * pi^2 / (pi^2 - u^2) )^2,  u = T*(z - lam)/2.
    """
    u = T * (z - lam) / 2
    if abs(u) < mp.mpf("1e-18"):
        return mp.mpc(1)
    # Remove removable singularities at u = +-pi: limit of sin(u)*pi^2 / (u*(pi^2 - u^2)) is 1/2
    if abs(u - mp.pi) < mp.mpf("1e-10"):
        d = u - mp.pi
        ratio = mp.mpf("0.5") - (3 * d) / (4 * mp.pi)
        return ratio ** 2
    if abs(u + mp.pi) < mp.mpf("1e-10"):
        d = u + mp.pi
        ratio = mp.mpf("0.5") + (3 * d) / (4 * mp.pi)
        return ratio ** 2
    return ((mp.sin(u) / u) * ((mp.pi ** 2) / (mp.pi ** 2 - u ** 2))) ** 2


def archimedean_xspace_mp(a: int, T: mp.mpf, lam: mp.mpf, kernel: str = "fejer") -> mp.mpf:
    """
    High-precision x-space evaluation of A_inf(k; a) for k in {'fejer', 'hann'}.
    Uses exact y -> 0^+ cancellation-free limit:
      - For Fejer: k(y) + k(-y) = (2/T)*(1 - y/T)*cos(lam*y) has O(y) corner at y=0,
        yielding limit h(0)*(a - 5/2 + 1/T) as y -> 0^+.
      - For Hann: k(y) + k(-y) has vanishing first derivative at y=0,
        yielding limit h(0)*(a - 5/2) as y -> 0^+.
    Includes the exact archimedean tail h(0)*Gamma(0, 2*T).
    """
    h0 = (mp.mpf("1.5") / T) if kernel == "hann" else (mp.mpf(1) / T)
    a_m = mp.mpf(a)

    def integrand(y: mp.mpf) -> mp.mpf:
        y = mp.mpf(y)
        if y < mp.mpf("1e-14"):
            base = a_m - mp.mpf("2.5")
            if kernel == "fejer":
                base += mp.mpf(1) / T
            return h0 * base
        # Cancellation-free split:
        # h0*e^{-2y}/y - 2*env(y)*cos(lam*y)*e^{-(1/2+a)y}/(1-e^{-2y})
        # = h0*(e^{-2y}/y - 2*e^{-(1/2+a)y}/(1-e^{-2y}))
        #   + 2*(h0 - env(y)*cos(lam*y))*e^{-(1/2+a)y}/(1-e^{-2y})
        e2y = mp.exp(-2 * y)
        denom = -mp.expm1(-2 * y)
        if y < mp.mpf("1e-6"):
            # Cancellation-free Taylor expansion at dps=30 (y < 1e-6 => y^4 < 1e-24)
            c = mp.mpf("0.5") + a_m
            c1 = 1 - c
            c2 = mp.mpf(1) / 3 - c + c * c / 2
            c3 = -c / 3 + c * c / 2 - (c ** 3) / 6
            c4 = -mp.mpf(1) / 45 + (c * c) / 6 - (c ** 3) / 6 + (c ** 4) / 24
            term_base = h0 * (
                (-2 - c1) + (2 - c2) * y + (-mp.mpf(4) / 3 - c3) * y * y + (mp.mpf(2) / 3 - c4) * (y ** 3)
            )
        else:
            term_base = h0 * (e2y / y - 2 * mp.exp(-(mp.mpf("0.5") + a_m) * y) / denom)

        s = y / T
        if kernel == "hann":
            env = (
                (1 - s) * (1 + mp.mpf("0.5") * mp.cos(2 * mp.pi * s))
                + (3 / (4 * mp.pi)) * mp.sin(2 * mp.pi * s)
            ) / T
        else:
            env = (1 - s) / T
        diff_h = 2 * (h0 - env * mp.cos(lam * y))
        term_diff = diff_h * mp.exp(-(mp.mpf("0.5") + a_m) * y) / denom
        return term_base + term_diff

    # Refined breakpoints near 0 and spaced <= 1.0 for oscillating cos(lam*y)
    pts = [mp.mpf(0), mp.mpf("0.01"), mp.mpf("0.15"), mp.mpf("0.8")]
    pts = [p for p in pts if p < T]
    cur = mp.mpf("1.5")
    while cur < T:
        pts.append(cur)
        cur += mp.mpf("1.0")
    pts.append(T)
    return mp.quad(integrand, pts) + h0 * mp.gammainc(0, 2 * T)


def _archimedean_base_taylor(a: int, y: np.ndarray) -> np.ndarray:
    """
    Cancellation-free evaluation of e^{-2y}/y - 2*e^{-(1/2+a)y}/(1-e^{-2y})
    for small y (0 < y < 1e-3) via exact power series:
      e^{-2y}/y = 1/y - 2 + 2y - (4/3)y^2 + (2/3)y^3 - ...
      2*e^{-(1/2+a)y}/(1-e^{-2y}) = (1/y) * [e^{-(1/2+a)y} * (2y/(1-e^{-2y}))]
    """
    c = 0.5 + float(a)
    # 2y / (1 - e^{-2y}) = 1 + y + y^2/3 - y^4/45 + ...
    # e^{-c y} = 1 - c y + c^2 y^2 / 2 - c^3 y^3 / 6 + c^4 y^4 / 24
    c1 = 1.0 - c
    c2 = (1.0 / 3.0) - c + 0.5 * c * c
    c3 = (-c / 3.0) + 0.5 * c * c - (c ** 3) / 6.0
    c4 = (-1.0 / 45.0) + (c * c) / 6.0 - (c ** 3) / 6.0 + (c ** 4) / 24.0
    # Subtract (1/y + c1 + c2*y + c3*y^2 + c4*y^3) from (1/y - 2 + 2y - (4/3)y^2 + (2/3)y^3)
    return (-2.0 - c1) + (2.0 - c2) * y + (-4.0 / 3.0 - c3) * (y ** 2) + (2.0 / 3.0 - c4) * (y ** 3)


def pole_term_q1_mp(T: mp.mpf, lam: mp.mpf, kernel: str = "fejer") -> mp.mpf:
    """
    Closed-form pole integral int_{-T}^T k(x) * 2*cosh(x/2) dx = hat{k}(+i/2) + hat{k}(-i/2)
    for q = 1 (Riemann zeta).
    """
    if kernel == "hann":
        return mp.re(
            hann_fejer_kernel_hat_mp(1j * mp.mpf("0.5"), T, lam)
            + hann_fejer_kernel_hat_mp(-1j * mp.mpf("0.5"), T, lam)
        )
    return mp.re(
        fejer_kernel_hat_mp(1j * mp.mpf("0.5"), T, lam)
        + fejer_kernel_hat_mp(-1j * mp.mpf("0.5"), T, lam)
    )


def arithmetic_fejer_multiplicity_mp(
    spec: CharacterSpec,
    lam: float | mp.mpf,
    T: float | mp.mpf,
    kernel: str = "fejer",
    dps: int = 30,
    vm_cache: Optional[List[Tuple[int, int]]] = None,
) -> Dict[str, object]:
    """
    Compute the Arithmetic Fejer-Weil Spectral Multiplicity Functional:
        m_chi(lam; T) := T_chi(k_{T, lam})
    or its C^4_c Hann-Fejer companion T_chi(k^{Hann}_{T, lam}),
    strictly from prime powers p^r <= exp(T), chi(p^r), and Gamma'/Gamma.
    """
    mp.mp.dps = dps
    T_m = mp.mpf(T)
    lam_m = mp.mpf(lam)
    h0 = (mp.mpf("1.5") / T_m) if kernel == "hann" else (mp.mpf(1) / T_m)

    const_term = h0 * mp.log(mp.mpf(spec.q) / mp.pi)
    arch_term = archimedean_xspace_mp(spec.a, T_m, lam_m, kernel=kernel)
    pole_term = pole_term_q1_mp(T_m, lam_m, kernel=kernel) if spec.q == 1 else mp.mpf(0)

    N_max = int(math.floor(math.exp(float(T))))
    vm = vm_cache if vm_cache is not None else von_mangoldt_table(N_max)
    prime_logs: Dict[int, mp.mpf] = {}
    prime_sum = mp.mpf(0)
    used_n = 0

    for n, p in vm:
        if n > N_max:
            break
        ln = mp.log(n)
        if ln >= T_m:
            continue
        c = mp_chi_val(spec, n)
        if c == 0:
            continue
        if p not in prime_logs:
            prime_logs[p] = mp.log(p)
        s = ln / T_m
        if kernel == "hann":
            env = (
                (1 - s) * (1 + mp.mpf("0.5") * mp.cos(2 * mp.pi * s))
                + (3 / (4 * mp.pi)) * mp.sin(2 * mp.pi * s)
            ) / T_m
        else:
            env = (1 - s) / T_m
        w = (prime_logs[p] / mp.sqrt(n)) * env
        # Since k(-x) = conj(k(x)), chi(n)*k(log n) + conj(chi(n))*k(-log n) = 2*Re(chi(n)*k(log n)).
        prime_sum += 2 * w * mp.re(c * mp.exp(-1j * lam_m * ln))
        used_n += 1

    total = const_term + arch_term + pole_term - prime_sum
    return {
        "value": float(total),
        "value_mp_str": mp.nstr(total, 22),
        "const_term": float(const_term),
        "arch_term": float(arch_term),
        "pole_term": float(pole_term),
        "prime_sum": float(prime_sum),
        "N_max": N_max,
        "num_prime_powers": used_n,
    }


# =============================================================================
# Vectorized High-Accuracy Evaluator (for Fine Scans lambda in [-10, 26])
# =============================================================================

def _build_gl_quadrature(T: float) -> Tuple[np.ndarray, np.ndarray]:
    """Composite 32-point Gauss-Legendre grid on [0, T] with refinement near 0."""
    bps = [0.0, 1e-4, 0.01, 0.1, 0.5, 1.0]
    bps = [b for b in bps if b < T]
    cur = 1.5
    while cur < T:
        bps.append(cur)
        cur += 0.5
    bps.append(T)
    xg, wg = np.polynomial.legendre.leggauss(32)
    ys, ws = [], []
    for a, b in zip(bps[:-1], bps[1:]):
        mid = 0.5 * (a + b)
        half = 0.5 * (b - a)
        ys.append(mid + half * xg)
        ws.append(half * wg)
    return np.concatenate(ys), np.concatenate(ws)


def _envelope_np(s: np.ndarray, T: float, kernel: str) -> np.ndarray:
    if kernel == "hann":
        return ((1.0 - s) * (1.0 + 0.5 * np.cos(2.0 * np.pi * s)) + (3.0 / (4.0 * np.pi)) * np.sin(2.0 * np.pi * s)) / T
    return (1.0 - s) / T


def _archimedean_xspace_vec(a: int, T: float, lam_arr: np.ndarray, kernel: str = "fejer") -> np.ndarray:
    """Vectorized cancellation-free archimedean integral matching mpmath to < 1e-13."""
    y, w = _build_gl_quadrature(T)
    h0 = (1.5 / T) if kernel == "hann" else (1.0 / T)
    s = y / T
    env = _envelope_np(s, T, kernel)

    base = np.empty_like(y)
    small = y < 1e-3
    if np.any(small):
        base[small] = _archimedean_base_taylor(a, y[small])
    if np.any(~small):
        yl = y[~small]
        base[~small] = np.exp(-2.0 * yl) / yl - 2.0 * np.exp(-(0.5 + a) * yl) / (-np.expm1(-2.0 * yl))

    # Avoid 0/0 in y / (1 - e^{-2y}) for small y
    y_over_denom = np.where(small, 0.5 + 0.5 * y + (y ** 2) / 6.0, y / (-np.expm1(-2.0 * y)))
    factor = np.exp(-(0.5 + a) * y) * y_over_denom

    # 2*(h0 - env*cos(lam*y))/(1-e^{-2y}) = 2*((h0 - env) + 2*env*sin^2(lam*y/2)) / (1-e^{-2y})
    # Write (h0 - env)/y explicitly so it stays O(1) near y=0!
    if kernel == "hann":
        # h0 - env(y) = pi^2 * y^2 / T^3 + O(y^4) => (h0 - env)/y = pi^2 * y / T^3 + O(y^3)
        h0_minus_env_over_y = np.where(
            small,
            (np.pi ** 2 / (T ** 3)) * y,
            (h0 - env) / y,
        )
    else:
        # For Fejer: h0 - (1 - y/T)/T = y / T^2 => exact!
        h0_minus_env_over_y = np.full_like(y, 1.0 / (T ** 2))

    lam_y_half = 0.5 * lam_arr[:, None] * y[None, :]
    # np.sinc(x) = sin(pi*x)/(pi*x) avoids divide-by-zero warnings when lam=0
    sinc_term = np.sinc(lam_y_half / np.pi)
    osc_over_y = 0.5 * (lam_arr[:, None] ** 2) * y[None, :] * (sinc_term ** 2)

    integrand = h0 * base[None, :] + 2.0 * (
        h0_minus_env_over_y[None, :] + env[None, :] * osc_over_y
    ) * factor[None, :]

    mp.mp.dps = 30
    tail = h0 * float(mp.gammainc(0, 2.0 * T))
    return (integrand @ w) + tail


def _pole_term_q1_vec(T: float, lam_arr: np.ndarray, kernel: str = "fejer") -> np.ndarray:
    u = 0.5 * T * (0.5j - lam_arr)
    if kernel == "hann":
        # Avoid exact 0/0 if any
        s_ratio = np.where(np.abs(u) < 1e-12, 1.0, np.sin(u) / u)
        fac = s_ratio * (np.pi ** 2) / (np.pi ** 2 - u ** 2)
        return 2.0 * np.real(fac ** 2)
    s_ratio = np.where(np.abs(u) < 1e-12, 1.0, np.sin(u) / u)
    return 2.0 * np.real(s_ratio ** 2)


class PrimePowerCache:
    """Precomputed prime powers p^r <= N_max for fast vectorized arithmetic scans."""

    def __init__(self, N_max: int):
        self.N_max = N_max
        vm = von_mangoldt_table(N_max)
        self.ns = np.array([n for n, _ in vm], dtype=np.int64)
        self.ps = np.array([p for _, p in vm], dtype=np.int64)
        self.log_ns = np.log(self.ns.astype(np.float64))
        self.base_weights = np.log(self.ps.astype(np.float64)) / np.sqrt(self.ns.astype(np.float64))

    def chi_array(self, spec: CharacterSpec) -> np.ndarray:
        vals = np.array(spec.values, dtype=np.complex128)
        return vals[self.ns % spec.q]


def fast_fejer_scan(
    spec: CharacterSpec,
    lam_grid: np.ndarray,
    T: float,
    kernel: str = "fejer",
    cache: Optional[PrimePowerCache] = None,
) -> np.ndarray:
    """
    Fast vectorized prime-only evaluation of m_chi(lam; T) on a 1D lambda grid.
    """
    N_max = int(math.floor(math.exp(T)))
    if cache is None or cache.N_max < N_max:
        cache = PrimePowerCache(N_max)

    h0 = (1.5 / T) if kernel == "hann" else (1.0 / T)
    const = h0 * math.log(spec.q / math.pi)
    arch = _archimedean_xspace_vec(spec.a, T, lam_grid, kernel=kernel)
    pole = _pole_term_q1_vec(T, lam_grid, kernel=kernel) if spec.q == 1 else 0.0

    mask = (cache.ns <= N_max) & (cache.log_ns < T)
    lns = cache.log_ns[mask]
    bw = cache.base_weights[mask]
    chis = cache.chi_array(spec)[mask]
    env = _envelope_np(lns / T, T, kernel)
    w = 2.0 * bw * env

    # 2 * Re(chi(n) * exp(-i*lam*log n)) = 2*(Re(chi)*cos(lam*log n) + Im(chi)*sin(lam*log n))
    arg = lam_grid[:, None] * lns[None, :]
    w_re = w * np.real(chis)
    w_im = w * np.imag(chis)
    psum = np.cos(arg) @ w_re + np.sin(arg) @ w_im
    return const + arch + pole - psum


# =============================================================================
# SECTION B: Synthetic & Natural Higher-Multiplicity Arithmetic Test Functionals
# =============================================================================

def _legendre_5(p: int) -> int:
    """Kronecker/Legendre symbol (5/p) computed purely arithmetically."""
    if p == 5:
        return 0
    r = p % 5
    return 1 if (r == 1 or r == 4) else -1


def arithmetic_dedekind_Qsqrt5_mp(
    lam: float | mp.mpf,
    T: float | mp.mpf,
    kernel: str = "fejer",
    dps: int = 30,
) -> Dict[str, object]:
    """
    Purely arithmetic Guinand-Weil functional for the Dedekind zeta function
    zeta_{Q(sqrt(5))}(s) computed directly from prime ideal norms N(p)^r <= exp(T)
    in O_{Q(sqrt(5))} = Z[(1+sqrt(5))/2]:
      - Discriminant D = 5, r_1 = 2, r_2 = 0 => Completed Lambda_K(s) = s(s-1) * (sqrt(5)/pi)^s * Gamma(s/2)^2 * zeta_K(s).
      - Split prime (5/p)=+1: 2 prime ideals of norm p.
      - Inert prime (5/p)=-1: 1 prime ideal of norm p^2.
      - Ramified p=5: 1 prime ideal of norm 5.
    """
    mp.mp.dps = dps
    T_m = mp.mpf(T)
    lam_m = mp.mpf(lam)
    h0 = (mp.mpf("1.5") / T_m) if kernel == "hann" else (mp.mpf(1) / T_m)

    # Discriminant 5: log(sqrt(5)/pi^2) = log(1/pi) + log(5/pi)
    const_term = h0 * mp.log(mp.mpf(5) / (mp.pi ** 2))
    arch_term = 2 * archimedean_xspace_mp(0, T_m, lam_m, kernel=kernel)
    pole_term = pole_term_q1_mp(T_m, lam_m, kernel=kernel)

    N_max = int(math.floor(math.exp(float(T))))
    is_p = [True] * (N_max + 1)
    is_p[0] = is_p[1] = False
    for i in range(2, int(math.isqrt(N_max)) + 1):
        if is_p[i]:
            for j in range(i * i, N_max + 1, i):
                is_p[j] = False

    prime_sum = mp.mpf(0)
    used_ideals = 0
    for p in range(2, N_max + 1):
        if not is_p[p]:
            continue
        lp = mp.log(p)
        leg = _legendre_5(p)
        if leg == 1:
            g, f = 2, 1  # two prime ideals of norm p
        elif leg == -1:
            g, f = 1, 2  # one prime ideal of norm p^2
        else:
            g, f = 1, 1  # one ramified prime ideal of norm 5
        norm_p = p ** f
        pk = norm_p
        while pk <= N_max:
            ln = mp.log(pk)
            if ln < T_m:
                s = ln / T_m
                if kernel == "hann":
                    env = (
                        (1 - s) * (1 + mp.mpf("0.5") * mp.cos(2 * mp.pi * s))
                        + (3 / (4 * mp.pi)) * mp.sin(2 * mp.pi * s)
                    ) / T_m
                else:
                    env = (1 - s) / T_m
                # Each prime ideal power N(p)^r = pk contributes log(N(p)) / sqrt(N(p)^r) = (f * log p) / sqrt(pk)
                w = (g * f * lp / mp.sqrt(pk)) * env
                prime_sum += 2 * w * mp.cos(lam_m * ln)
                used_ideals += 1
            pk *= norm_p

    total = const_term + arch_term + pole_term - prime_sum
    return {
        "value": float(total),
        "value_mp_str": mp.nstr(total, 22),
        "N_max": N_max,
        "num_prime_ideal_powers": used_ideals,
    }


def _poly_mul_mod_cubic(a: Tuple[int, int, int], b: Tuple[int, int, int], p: int) -> Tuple[int, int, int]:
    """Multiply two polynomials mod (x^3 - x - 1, p). Represented as (c0, c1, c2)."""
    a0, a1, a2 = a
    b0, b1, b2 = b
    c0 = (a0 * b0) % p
    c1 = (a0 * b1 + a1 * b0) % p
    c2 = (a0 * b2 + a1 * b1 + a2 * b0) % p
    c3 = (a1 * b2 + a2 * b1) % p
    c4 = (a2 * b2) % p
    # Reduce x^4 = x^2 + x, x^3 = x + 1
    r0 = (c0 + c3) % p
    r1 = (c1 + c3 + c4) % p
    r2 = (c2 + c4) % p
    return (r0, r1, r2)


def _poly_pow_x_mod_cubic(exp: int, p: int) -> Tuple[int, int, int]:
    """Compute x^exp mod (x^3 - x - 1, p) in O(log exp) operations."""
    res = (1 % p, 0, 0)
    base = (0, 1 % p, 0)
    e = exp
    while e > 0:
        if e & 1:
            res = _poly_mul_mod_cubic(res, base, p)
        base = _poly_mul_mod_cubic(base, base, p)
        e >>= 1
    return res


def _frob_order_s3_x3mxm1(p: int) -> Tuple[int, int]:
    """
    Return (residue_degree f, number_of_primes g) in the S_3 Galois closure K = Spl(x^3 - x - 1).
    Uses purely algebraic arithmetic mod p:
      - p = 23: ramified e=2, f=1, g=3 (local factor (1 - 23^{-s})^{-3}).
      - Legendre (-23/p) = -1: odd permutation in S_3 (transposition), so f=2, g=3.
      - Legendre (-23/p) = +1: even permutation in S_3, f=1 iff x^p == x mod (x^3-x-1, p), else f=3.
    """
    if p == 23:
        return (1, 3)
    if p == 2:
        # x^3 - x - 1 is irreducible mod 2
        return (3, 2)
    leg = pow((-23) % p, (p - 1) // 2, p)
    if leg != 1:
        return (2, 3)
    xp = _poly_pow_x_mod_cubic(p, p)
    if xp == (0, 1, 0):
        return (1, 6)
    return (3, 2)


def _precompute_s3_ideal_powers(N_max: int) -> Tuple[np.ndarray, np.ndarray]:
    """Precompute (log(N(P)^r), g*f*log(p)/sqrt(N(P)^r)) for K = Spl(x^3 - x - 1) up to N_max."""
    is_p = np.ones(N_max + 1, dtype=bool)
    is_p[:2] = False
    for i in range(2, int(math.isqrt(N_max)) + 1):
        if is_p[i]:
            is_p[i * i :: i] = False
    primes = np.nonzero(is_p)[0]

    logs_n: List[float] = []
    base_w: List[float] = []
    for p_np in primes:
        p = int(p_np)
        lp = math.log(p)
        f, g = _frob_order_s3_x3mxm1(p)
        pf = p ** f
        pk = pf
        while pk <= N_max:
            logs_n.append(math.log(pk))
            base_w.append((g * f * lp) / math.sqrt(pk))
            pk *= pf
    return np.array(logs_n, dtype=np.float64), np.array(base_w, dtype=np.float64)


def fast_s3_dedekind_scan(
    lam_grid: np.ndarray,
    T: float,
    kernel: str = "fejer",
    s3_data: Optional[Tuple[np.ndarray, np.ndarray]] = None,
) -> np.ndarray:
    """
    Vectorized arithmetic multiplicity functional m_K(lam; T) for the S_3 Galois
    number field K = Spl(x^3 - x - 1), where zeta_K(s) = zeta(s) * L(s, chi_{-23}) * L(s, rho_2)^2
    exhibits BOTH simple zeros (m=1) and natural double zeros (m=2) purely from prime ideals.
    """
    N_max = int(math.floor(math.exp(T)))
    if s3_data is None:
        logs_n, base_w = _precompute_s3_ideal_powers(N_max)
    else:
        logs_n, base_w = s3_data

    h0 = (1.5 / T) if kernel == "hann" else (1.0 / T)
    # |D_K| = 23^3, r_1 = 0, r_2 = 3 => Gamma(s)^3 ~ Gamma(s/2)^3 * Gamma((s+1)/2)^3
    const = h0 * (3.0 * math.log(23.0) - 6.0 * math.log(math.pi))
    arch = 3.0 * _archimedean_xspace_vec(0, T, lam_grid, kernel=kernel) + 3.0 * _archimedean_xspace_vec(1, T, lam_grid, kernel=kernel)
    pole = _pole_term_q1_vec(T, lam_grid, kernel=kernel)

    mask = logs_n < T
    lns = logs_n[mask]
    w = 2.0 * base_w[mask] * _envelope_np(lns / T, T, kernel)
    psum = np.cos(lam_grid[:, None] * lns[None, :]) @ w
    return const + arch + pole - psum


def arithmetic_s3_dedekind_mp(
    lam: float | mp.mpf,
    T: float | mp.mpf,
    kernel: str = "fejer",
    dps: int = 30,
) -> Dict[str, object]:
    """High-precision mpmath evaluation of m_K(lam; T) for K = Spl(x^3 - x - 1)."""
    mp.mp.dps = dps
    T_m = mp.mpf(T)
    lam_m = mp.mpf(lam)
    h0 = (mp.mpf("1.5") / T_m) if kernel == "hann" else (mp.mpf(1) / T_m)
    const_term = h0 * (3 * mp.log(23) - 6 * mp.log(mp.pi))
    arch_term = 3 * archimedean_xspace_mp(0, T_m, lam_m, kernel=kernel) + 3 * archimedean_xspace_mp(1, T_m, lam_m, kernel=kernel)
    pole_term = pole_term_q1_mp(T_m, lam_m, kernel=kernel)

    N_max = int(math.floor(math.exp(float(T))))
    is_p = [True] * (N_max + 1)
    is_p[0] = is_p[1] = False
    for i in range(2, int(math.isqrt(N_max)) + 1):
        if is_p[i]:
            for j in range(i * i, N_max + 1, i):
                is_p[j] = False

    prime_sum = mp.mpf(0)
    used_ideals = 0
    for p in range(2, N_max + 1):
        if not is_p[p]:
            continue
        lp = mp.log(p)
        f, g = _frob_order_s3_x3mxm1(p)
        pf = p ** f
        pk = pf
        while pk <= N_max:
            ln = mp.log(pk)
            if ln < T_m:
                s = ln / T_m
                if kernel == "hann":
                    env = (
                        (1 - s) * (1 + mp.mpf("0.5") * mp.cos(2 * mp.pi * s))
                        + (3 / (4 * mp.pi)) * mp.sin(2 * mp.pi * s)
                    ) / T_m
                else:
                    env = (1 - s) / T_m
                w = (g * f * lp / mp.sqrt(pk)) * env
                prime_sum += 2 * w * mp.cos(lam_m * ln)
                used_ideals += 1
            pk *= pf

    total = const_term + arch_term + pole_term - prime_sum
    return {
        "value": float(total),
        "value_mp_str": mp.nstr(total, 22),
        "N_max": N_max,
        "num_prime_ideal_powers": used_ideals,
    }


# =============================================================================
# SECTION C: Prime-Only Peak Extraction & Graded Arithmetic Fock-Weil Space
# =============================================================================

def _golden_section_max(fn: Callable[[float], float], a: float, b: float, tol: float = 1e-6) -> Tuple[float, float]:
    """1D golden-section maximization on [a, b] without derivatives."""
    gr = (math.sqrt(5.0) - 1.0) / 2.0
    c = b - gr * (b - a)
    d = a + gr * (b - a)
    fc, fd = fn(c), fn(d)
    while abs(b - a) > tol:
        if fc < fd:
            a = c
            c = d
            fc = fd
            d = a + gr * (b - a)
            fd = fn(d)
        else:
            b = d
            d = c
            fd = fc
            c = b - gr * (b - a)
            fc = fn(c)
    x_best = 0.5 * (a + b)
    return x_best, fn(x_best)


def extract_prime_only_spectrum_and_layers(
    lam_grid: np.ndarray,
    m_fejer_T10: np.ndarray,
    m_hann_T10: np.ndarray,
    eval_scalar_fn: Callable[[float, str], float],
    threshold: float = 0.55,
) -> Dict[str, object]:
    """
    Purely from the prime-side Fejer-Weil / Hann-Fejer curves at T=10.0:
      1. Identify local peaks above `threshold`.
      2. Refine each peak ordinate by 1D maximization of the prime-only functional.
      3. Round the Hann-Fejer (and Fejer) multiplicity to Z_{>=1} to extract
         the level sets Lambda^{(r)} = { gamma_hat : m_hat >= r }.
    """
    # Use Fejer for sharp resolution of close peaks; refine with both Fejer and Hann
    idx = np.where(
        (m_fejer_T10[1:-1] > m_fejer_T10[:-2])
        & (m_fejer_T10[1:-1] > m_fejer_T10[2:])
        & (m_fejer_T10[1:-1] > threshold)
    )[0] + 1

    step = float(lam_grid[1] - lam_grid[0])
    peaks = []
    for i in idx:
        lam0 = float(lam_grid[i])
        lo, hi = lam0 - step, lam0 + step
        lam_fejer, val_fejer = _golden_section_max(lambda x: eval_scalar_fn(x, "fejer"), lo, hi, tol=1e-6)
        lam_hann, val_hann = _golden_section_max(lambda x: eval_scalar_fn(x, "hann"), lo, hi, tol=1e-6)
        mult_est = int(round(val_hann))
        if mult_est >= 1:
            peaks.append({
                "lam_peak_fejer": lam_fejer,
                "m_fejer_T10": val_fejer,
                "lam_peak_hann": lam_hann,
                "m_hann_T10": val_hann,
                "inferred_multiplicity": mult_est,
            })

    max_mult = max((p["inferred_multiplicity"] for p in peaks), default=0)
    layers: Dict[str, List[float]] = {}
    for r in range(1, max_mult + 1):
        layers[f"r={r}"] = [p["lam_peak_hann"] for p in peaks if p["inferred_multiplicity"] >= r]

    return {
        "num_distinct_peaks": len(peaks),
        "max_inferred_multiplicity": max_mult,
        "peaks": peaks,
        "graded_fock_layers": layers,
    }


def verify_graded_fock_trace_on_gaussian(
    spec: Optional[CharacterSpec],
    peaks: List[Dict[str, object]],
    T_arith: float = 6.0,
    s3_mode: bool = False,
    qsqrt5_x_chi5_mode: bool = False,
) -> Dict[str, float]:
    """
    Purely prime-side consistency check of the truncated Graded Arithmetic Fock-Weil operator:
      H_{chi} = bigoplus_{r>=1} diag({gamma_hat_j : m_hat_j >= r})
    Test on an independent compactly-supported smooth Gaussian-windowed function
      h(x) = exp(-x^2 / (2*sigma^2)) * exp(-i*lam0*x)  (sigma = 0.70, lam0 = 2.5)
    which decays rapidly in frequency so truncation to [-10, 26] only misses high zeros.
    Wait: instead, localize in frequency around [-8, 22] using a wide Gaussian in x!
    Take sigma = 1.6 (so hat{h}(w) = sqrt(2*pi)*1.6*exp(-1.28*(w-lam0)^2) decays as exp(-1.28*100) ~ 1e-55
    beyond |w - lam0| >= 10, so ALL zeros contributing > 1e-12 sit inside [-10, 26]!).
    With sigma = 1.6, exp(-T^2/(2*sigma^2)) at T=8 is exp(-32/2.56) = 3.7e-6 (so use sigma=1.1, T=8 -> exp(-64/2.42)=3e-12,
    and center lam0 = 8.0 so |gamma - 8| > 16 gives exp(-0.5*1.21*256) < 1e-60!).
    """
    mp.mp.dps = 30
    sigma = mp.mpf("1.1")
    lam0 = mp.mpf("8.0")
    T_supp = 8.0

    def h_fn(x: mp.mpf) -> mp.mpc:
        return mp.exp(-(x ** 2) / (2 * sigma ** 2)) * mp.exp(-1j * lam0 * x)

    def h_hat_fn(w: mp.mpf) -> mp.mpc:
        return mp.sqrt(2 * mp.pi) * sigma * mp.exp(-0.5 * (sigma ** 2) * ((w - lam0) ** 2))

    # Compute T_chi(h) strictly from primes up to exp(8.0)
    N_max = int(math.floor(math.exp(T_supp)))
    vm = von_mangoldt_table(N_max)
    if spec is not None:
        # Standard Dirichlet character or squared
        from conventions import T_chi_arithmetic
        t_prime = float(mp.re(T_chi_arithmetic(spec, h_fn, T_supp=T_supp, use_xspace_arch=True)))
    else:
        t_prime = float("nan")

    # Trace over Graded Arithmetic Fock-Weil eigenstates extracted purely from primes
    fock_trace = 0.0
    for p in peaks:
        gam = p["lam_peak_hann"]
        mult = p["inferred_multiplicity"]
        fock_trace += mult * float(mp.re(h_hat_fn(mp.mpf(gam))))

    return {
        "T_arith_gaussian": t_prime,
        "graded_fock_trace": fock_trace,
        "abs_diff": abs(t_prime - fock_trace) if not math.isnan(t_prime) else float("nan"),
    }


# =============================================================================
# SECTION D: Main Prime-Only Execution + Separated Post-Hoc Validation
# =============================================================================

def run_prime_only_computations() -> Tuple[Dict[str, object], Dict[str, PrimePowerCache]]:
    """
    Execute all purely prime-side computations (no reference zeros opened or used).
    """
    T_values = [4.0, 6.0, 8.0, 10.0]
    lam_grid = np.round(np.linspace(-10.0, 26.0, 721), 6)  # step 0.05

    N_max_10 = int(math.floor(math.exp(10.0)))
    cache = PrimePowerCache(N_max_10)
    vm_10 = von_mangoldt_table(N_max_10)

    # 1. Cross-check vectorized float64 evaluator vs 30-digit mpmath on test points
    sanity_checks: List[Dict[str, object]] = []
    for cname in ["zeta", "chi_m4", "chi_5_1"]:
        spec = CHARACTERS[cname]
        for kern in ["fejer", "hann"]:
            test_lams = np.array([-4.1, 0.0, 6.05, 14.13])
            vec_vals = fast_fejer_scan(spec, test_lams, 8.0, kernel=kern, cache=cache)
            for idx_pt, lv in enumerate(test_lams):
                mp_res = arithmetic_fejer_multiplicity_mp(spec, float(lv), 8.0, kernel=kern, dps=30, vm_cache=vm_10)
                diff = abs(vec_vals[idx_pt] - mp_res["value"])
                assert diff < 1e-11, f"Vectorized vs mpmath mismatch for {cname} {kern} lam={lv}: {diff}"
                sanity_checks.append({
                    "character": cname,
                    "kernel": kern,
                    "T": 8.0,
                    "lam": float(lv),
                    "abs_diff_vec_vs_mpmath": diff,
                })

    # Also cross-check x-space archimedean vs frequency-space A_inf_freq for C^4_c Hann-Fejer (O(w^-6) converges fast!)
    mp.mp.dps = 28
    a_x_hann = float(archimedean_xspace_mp(1, mp.mpf("6.0"), mp.mpf("6.18"), kernel="hann"))
    a_f_hann = float(mp.re(A_inf_freq(CHARACTERS["chi_5_1"], lambda w: hann_fejer_kernel_hat_mp(w, mp.mpf("6.0"), mp.mpf("6.18")), W_max=200.0)))
    arch_freq_diff_hann = abs(a_x_hann - a_f_hann)
    assert arch_freq_diff_hann < 1e-10, f"A_inf xspace vs freq mismatch for Hann: {arch_freq_diff_hann}"

    # 2. Fine scans across T in {4.0, 6.0, 8.0, 10.0} for benchmark characters
    scan_results: Dict[str, object] = {
        "lambda_grid": [float(x) for x in lam_grid],
        "T_values": T_values,
        "characters": {},
    }
    prime_extracted_spectra: Dict[str, object] = {}
    fock_trace_checks: Dict[str, object] = {}

    for cname in ["zeta", "chi_m4", "chi_5_1"]:
        spec = CHARACTERS[cname]
        fejer_curves: Dict[str, List[float]] = {}
        hann_curves: Dict[str, List[float]] = {}
        for T in T_values:
            key = f"T={T:.1f}"
            fejer_curves[key] = [round(float(v), 8) for v in fast_fejer_scan(spec, lam_grid, T, kernel="fejer", cache=cache)]
            hann_curves[key] = [round(float(v), 8) for v in fast_fejer_scan(spec, lam_grid, T, kernel="hann", cache=cache)]

        scan_results["characters"][cname] = {
            "fejer": fejer_curves,
            "hann": hann_curves,
        }

        # Prime-only peak extraction & graded Fock-Weil layers at T=10.0
        def eval_scalar(x: float, kern: str, spec=spec) -> float:
            return float(fast_fejer_scan(spec, np.array([x]), 10.0, kernel=kern, cache=cache)[0])

        extracted = extract_prime_only_spectrum_and_layers(
            lam_grid,
            np.array(fejer_curves["T=10.0"]),
            np.array(hann_curves["T=10.0"]),
            eval_scalar,
            threshold=0.55,
        )
        prime_extracted_spectra[cname] = extracted
        fock_trace_checks[cname] = verify_graded_fock_trace_on_gaussian(spec, extracted["peaks"])

    # 3. Prime-only off-zero fixed evaluation points (0.0, 4.0, 10.0, 17.5) in 30-digit mpmath
    off_zero_points = [0.0, 4.0, 10.0, 17.5]
    off_zero_tables: Dict[str, object] = {}
    for cname in ["zeta", "chi_m4", "chi_5_1"]:
        spec = CHARACTERS[cname]
        off_zero_tables[cname] = {}
        for pt in off_zero_points:
            off_zero_tables[cname][f"{pt:.1f}"] = {
                f"T={T:.1f}": {
                    "fejer": arithmetic_fejer_multiplicity_mp(spec, pt, T, kernel="fejer", dps=30, vm_cache=vm_10)["value"],
                    "hann": arithmetic_fejer_multiplicity_mp(spec, pt, T, kernel="hann", dps=30, vm_cache=vm_10)["value"],
                }
                for T in T_values
            }

    # 4. Synthetic & Natural Rank-2 / Mixed-Multiplicity Prime-Only Tests
    # (a) L(s, chi_{-4})^2 : double multiplicity 2 at every zero of chi_{-4}
    chi_m4_sq_scans = {
        "fejer": {
            f"T={T:.1f}": [round(2.0 * v, 8) for v in scan_results["characters"]["chi_m4"]["fejer"][f"T={T:.1f}"]]
            for T in T_values
        },
        "hann": {
            f"T={T:.1f}": [round(2.0 * v, 8) for v in scan_results["characters"]["chi_m4"]["hann"][f"T={T:.1f}"]]
            for T in T_values
        },
    }
    chi_m4_sq_extracted = extract_prime_only_spectrum_and_layers(
        lam_grid,
        np.array(chi_m4_sq_scans["fejer"]["T=10.0"]),
        np.array(chi_m4_sq_scans["hann"]["T=10.0"]),
        lambda x, kern: 2.0 * float(fast_fejer_scan(CHARACTERS["chi_m4"], np.array([x]), 10.0, kernel=kern, cache=cache)[0]),
        threshold=1.1,
    )

    # (b) Dedekind zeta of Q(sqrt(5)) = zeta(s) * L(s, chi_5_real), computed from prime ideals
    # Verify exact prime-level identity: T_{Q(sqrt(5))} == T_zeta + T_{chi_5_real}
    qsqrt5_additivity_check = []
    for lv in [0.0, 6.65, 14.13]:
        d_val = arithmetic_dedekind_Qsqrt5_mp(lv, 8.0, kernel="fejer", dps=30)["value"]
        s_val = (
            arithmetic_fejer_multiplicity_mp(CHARACTERS["zeta"], lv, 8.0, kernel="fejer", dps=30, vm_cache=vm_10)["value"]
            + arithmetic_fejer_multiplicity_mp(CHARACTERS["chi_5_real"], lv, 8.0, kernel="fejer", dps=30, vm_cache=vm_10)["value"]
        )
        diff = abs(d_val - s_val)
        assert diff < 1e-15, f"Dedekind Q(sqrt(5)) additivity error: {diff}"
        qsqrt5_additivity_check.append({"lam": lv, "T": 8.0, "abs_diff": diff})

    # Mixed multiplicity: L_mix(s) = zeta_{Q(sqrt(5))}(s) * L(s, chi_5_real) = zeta(s) * L(s, chi_5_real)^2
    qsqrt5_x_chi5_scans = {"fejer": {}, "hann": {}}
    for T in T_values:
        key = f"T={T:.1f}"
        for kern in ["fejer", "hann"]:
            v_z = fast_fejer_scan(CHARACTERS["zeta"], lam_grid, T, kernel=kern, cache=cache)
            v_c5 = fast_fejer_scan(CHARACTERS["chi_5_real"], lam_grid, T, kernel=kern, cache=cache)
            qsqrt5_x_chi5_scans[kern][key] = [round(float(x), 8) for x in (v_z + 2.0 * v_c5)]

    qsqrt5_x_chi5_extracted = extract_prime_only_spectrum_and_layers(
        lam_grid,
        np.array(qsqrt5_x_chi5_scans["fejer"]["T=10.0"]),
        np.array(qsqrt5_x_chi5_scans["hann"]["T=10.0"]),
        lambda x, kern: float(
            fast_fejer_scan(CHARACTERS["zeta"], np.array([x]), 10.0, kernel=kern, cache=cache)[0]
            + 2.0 * fast_fejer_scan(CHARACTERS["chi_5_real"], np.array([x]), 10.0, kernel=kern, cache=cache)[0]
        ),
        threshold=0.55,
    )

    # (c) Natural S_3 Galois Dedekind zeta of K = Spl(x^3 - x - 1): zeta_K(s) = zeta(s) * L(s, chi_{-23}) * L(s, rho_2)^2
    s3_data = _precompute_s3_ideal_powers(N_max_10)
    # Verify vectorized S3 vs mpmath at lam = 5.11, T = 8.0
    s3_mp = arithmetic_s3_dedekind_mp(5.11, 8.0, kernel="fejer", dps=30)["value"]
    s3_vec = float(fast_s3_dedekind_scan(np.array([5.11]), 8.0, kernel="fejer", s3_data=s3_data)[0])
    assert abs(s3_mp - s3_vec) < 1e-11, f"S3 vec vs mp mismatch: {abs(s3_mp - s3_vec)}"

    s3_lam_grid = np.round(np.linspace(0.0, 16.0, 801), 6)  # step 0.02 for denser degree-6 spectrum
    s3_scans = {"lambda_grid": [float(x) for x in s3_lam_grid], "fejer": {}, "hann": {}}
    for T in T_values:
        key = f"T={T:.1f}"
        s3_scans["fejer"][key] = [round(float(v), 8) for v in fast_s3_dedekind_scan(s3_lam_grid, T, kernel="fejer", s3_data=s3_data)]
        s3_scans["hann"][key] = [round(float(v), 8) for v in fast_s3_dedekind_scan(s3_lam_grid, T, kernel="hann", s3_data=s3_data)]

    s3_extracted = extract_prime_only_spectrum_and_layers(
        s3_lam_grid,
        np.array(s3_scans["fejer"]["T=10.0"]),
        np.array(s3_scans["hann"]["T=10.0"]),
        lambda x, kern: float(fast_s3_dedekind_scan(np.array([x]), 10.0, kernel=kern, s3_data=s3_data)[0]),
        threshold=0.55,
    )

    # (d) Spectral-measure rank-1 atomic doubling at the first prime-only peak of chi_m4
    first_pos_peak_chi_m4 = min(p["lam_peak_hann"] for p in prime_extracted_spectra["chi_m4"]["peaks"] if p["lam_peak_hann"] > 0)
    doubled_measure_scan = {}
    for T in T_values:
        key = f"T={T:.1f}"
        base_vals = np.array(scan_results["characters"]["chi_m4"]["fejer"][key])
        u = 0.5 * T * (lam_grid - first_pos_peak_chi_m4)
        sinc2 = np.where(np.abs(u) < 1e-12, 1.0, (np.sin(u) / u) ** 2)
        doubled_measure_scan[key] = [round(float(v), 8) for v in (base_vals + sinc2)]

    doubled_measure_extracted = extract_prime_only_spectrum_and_layers(
        lam_grid,
        np.array(doubled_measure_scan["T=10.0"]),
        np.array(scan_results["characters"]["chi_m4"]["hann"]["T=10.0"])
        + np.array([
            float(mp.re(hann_fejer_kernel_hat_mp(mp.mpf(x), mp.mpf("10.0"), mp.mpf(first_pos_peak_chi_m4))))
            for x in lam_grid
        ]),
        lambda x, kern: float(fast_fejer_scan(CHARACTERS["chi_m4"], np.array([x]), 10.0, kernel=kern, cache=cache)[0])
        + float(
            mp.re(
                hann_fejer_kernel_hat_mp(mp.mpf(x), mp.mpf("10.0"), mp.mpf(first_pos_peak_chi_m4))
                if kern == "hann"
                else fejer_kernel_hat_mp(mp.mpf(x), mp.mpf("10.0"), mp.mpf(first_pos_peak_chi_m4))
            )
        ),
        threshold=0.55,
    )

    results = {
        "anti_circularity_statement": (
            "All values in prime_only_phase were computed strictly from primes p^r <= exp(T) "
            "(or prime ideals N(P)^r <= exp(T)) and Gamma'/Gamma without opening reference_zeros_for_validation_only.json "
            "or invoking any L-zero finder."
        ),
        "numerical_self_checks": {
            "vectorized_vs_mpmath_max_abs_diff": max(c["abs_diff_vec_vs_mpmath"] for c in sanity_checks),
            "arch_xspace_vs_freq_hann_diff": arch_freq_diff_hann,
            "dedekind_Qsqrt5_prime_additivity_max_diff": max(c["abs_diff"] for c in qsqrt5_additivity_check),
            "graded_fock_gaussian_trace_checks": fock_trace_checks,
        },
        "fine_scans_m10_to_26": scan_results,
        "prime_only_extracted_spectra": prime_extracted_spectra,
        "off_zero_fixed_points": off_zero_tables,
        "synthetic_and_natural_multiplicity_tests": {
            "chi_m4_squared_scans": chi_m4_sq_scans,
            "chi_m4_squared_extracted": chi_m4_sq_extracted,
            "dedekind_Qsqrt5_x_chi5_scans": qsqrt5_x_chi5_scans,
            "dedekind_Qsqrt5_x_chi5_extracted": qsqrt5_x_chi5_extracted,
            "dedekind_S3_x3mxm1_scans": s3_scans,
            "dedekind_S3_x3mxm1_extracted": s3_extracted,
            "spectral_measure_doubled_at_peak": first_pos_peak_chi_m4,
            "spectral_measure_doubled_scans_fejer": doubled_measure_scan,
            "spectral_measure_doubled_extracted": doubled_measure_extracted,
        },
    }
    return results, {"cache": cache}


# =============================================================================
# SECTION E: SEPARATED POST-HOC VALIDATION ONLY (Reads Reference Zeros File)
# =============================================================================

def post_hoc_validation_against_reference_zeros(
    prime_results: Dict[str, object],
) -> Dict[str, object]:
    """
    CLEARLY SEPARATED POST-HOC VALIDATION SECTION:
    Reads `00_shared_spec/reference_zeros_for_validation_only.json` ONLY AFTER
    all prime-only computations are complete, to:
      (a) evaluate m_chi(lambda; T) at exact benchmark ordinates gamma_1, gamma_2
          (and gamma_{-1} = -4.132904 for complex chi_5_1),
      (b) verify accuracy of the prime-only extracted peaks against reference zeros,
      (c) compare finite-window synthetic rank-2 estimates with mass 2 at reference heights,
      (d) cross-check T_chi(k^{Hann}_{T, lam}) against sum_{|gamma|<=60} hat{k}^{Hann}(gamma).
    """
    ref_path = SHARED_SPEC_DIR / "reference_zeros_for_validation_only.json"
    refs = json.loads(ref_path.read_text())["characters"]

    T_values = [4.0, 6.0, 8.0, 10.0]
    N_max_10 = int(math.floor(math.exp(10.0)))
    vm_10 = von_mangoldt_table(N_max_10)

    # (a) Convergence table at reference heights + off-zero points for zeta, chi_m4, chi_5_1
    convergence_tables: Dict[str, object] = {}
    for cname in ["zeta", "chi_m4", "chi_5_1"]:
        spec = CHARACTERS[cname]
        pos = [float(z) for z in refs[cname]["first_5_pos_zeros"]]
        neg = [float(z) for z in refs[cname]["first_5_neg_zeros_desc"]]

        test_points: List[Tuple[str, float, int]] = [
            ("gamma_1", pos[0], 1),
            ("gamma_2", pos[1], 1),
        ]
        if cname == "chi_5_1":
            test_points.extend([
                ("gamma_-1", neg[0], 1),
                ("+|gamma_-1| (off-spectrum asymmetric test)", -neg[0], 0),
                ("-gamma_1 (off-spectrum asymmetric test)", -pos[0], 0),
            ])
        test_points.extend([
            ("off_0.0", 0.0, 0),
            ("off_4.0", 4.0, 0),
            ("off_10.0", 10.0, 0),
            ("off_17.5", 17.5, 0),
        ])

        rows = []
        for label, lam_val, expected_mult in test_points:
            row = {
                "label": label,
                "lambda": lam_val,
                "expected_multiplicity": expected_mult,
                "fejer": {},
                "hann": {},
            }
            for T in T_values:
                tkey = f"T={T:.1f}"
                row["fejer"][tkey] = arithmetic_fejer_multiplicity_mp(spec, lam_val, T, kernel="fejer", dps=30, vm_cache=vm_10)["value"]
                row["hann"][tkey] = arithmetic_fejer_multiplicity_mp(spec, lam_val, T, kernel="hann", dps=30, vm_cache=vm_10)["value"]
            rows.append(row)
        convergence_tables[cname] = rows

    # (b) Compare prime-only extracted peaks (from Phase 1!) against reference zeros inside [-10, 26]
    peak_comparison: Dict[str, object] = {}
    for cname in ["zeta", "chi_m4", "chi_5_1"]:
        pos_all = [float(z) for z in refs[cname]["first_5_pos_zeros"]]
        neg_all = [float(z) for z in refs[cname]["first_5_neg_zeros_desc"]]
        # Note: reference JSON stores first 5 positive and first 5 negative zeros;
        # match every extracted peak against the nearest reference zero in that list when within range.
        ref_subset = sorted(neg_all + pos_all)
        extracted_peaks = prime_results["prime_only_extracted_spectra"][cname]["peaks"]
        matched = []
        for pk in extracted_peaks:
            # Find nearest among stored ref_subset
            nearest = min(ref_subset, key=lambda r: abs(r - pk["lam_peak_hann"]))
            dist = abs(nearest - pk["lam_peak_hann"])
            if dist < 0.5:
                matched.append({
                    "prime_peak_hann": pk["lam_peak_hann"],
                    "prime_peak_fejer": pk["lam_peak_fejer"],
                    "nearest_ref_zero": nearest,
                    "abs_err_hann": dist,
                    "abs_err_fejer": abs(nearest - pk["lam_peak_fejer"]),
                    "m_fejer_T10": pk["m_fejer_T10"],
                    "m_hann_T10": pk["m_hann_T10"],
                    "inferred_multiplicity": pk["inferred_multiplicity"],
                })
        peak_comparison[cname] = matched

    # (c) Synthetic rank-2 & mixed-multiplicity exact convergence tables at reference zeros
    g1_m4 = float(refs["chi_m4"]["first_5_pos_zeros"][0])
    g2_m4 = float(refs["chi_m4"]["first_5_pos_zeros"][1])
    g1_c5 = float(refs["chi_5_real"]["first_5_pos_zeros"][0])
    g2_c5 = float(refs["chi_5_real"]["first_5_pos_zeros"][1])
    g1_z = float(refs["zeta"]["first_5_pos_zeros"][0])
    g2_z = float(refs["zeta"]["first_5_pos_zeros"][1])

    synthetic_tables: Dict[str, object] = {
        "chi_m4_squared": [],
        "dedekind_Qsqrt5": [],
        "dedekind_Qsqrt5_x_chi5": [],
        "spectral_measure_doubled_chi_m4": [],
    }

    for label, lam_val, exp_m in [
        ("gamma_1(chi_m4)", g1_m4, 2),
        ("gamma_2(chi_m4)", g2_m4, 2),
        ("off_0.0", 0.0, 0),
        ("off_4.0", 4.0, 0),
    ]:
        row = {"label": label, "lambda": lam_val, "expected_multiplicity": exp_m, "fejer": {}, "hann": {}}
        for T in T_values:
            tkey = f"T={T:.1f}"
            row["fejer"][tkey] = 2.0 * arithmetic_fejer_multiplicity_mp(CHARACTERS["chi_m4"], lam_val, T, kernel="fejer", dps=30, vm_cache=vm_10)["value"]
            row["hann"][tkey] = 2.0 * arithmetic_fejer_multiplicity_mp(CHARACTERS["chi_m4"], lam_val, T, kernel="hann", dps=30, vm_cache=vm_10)["value"]
        synthetic_tables["chi_m4_squared"].append(row)

    for label, lam_val, exp_m in [
        ("gamma_1(chi_5_real)", g1_c5, 1),
        ("gamma_1(zeta)", g1_z, 1),
        ("off_0.0", 0.0, 0),
    ]:
        row = {"label": label, "lambda": lam_val, "expected_multiplicity": exp_m, "fejer": {}, "hann": {}}
        for T in T_values:
            tkey = f"T={T:.1f}"
            row["fejer"][tkey] = arithmetic_dedekind_Qsqrt5_mp(lam_val, T, kernel="fejer", dps=30)["value"]
            row["hann"][tkey] = arithmetic_dedekind_Qsqrt5_mp(lam_val, T, kernel="hann", dps=30)["value"]
        synthetic_tables["dedekind_Qsqrt5"].append(row)

    for label, lam_val, exp_m in [
        ("gamma_1(chi_5_real)", g1_c5, 2),
        ("gamma_2(chi_5_real)", g2_c5, 2),
        ("gamma_1(zeta)", g1_z, 1),
        ("gamma_2(zeta)", g2_z, 1),
        ("off_0.0", 0.0, 0),
        ("off_4.0", 4.0, 0),
    ]:
        row = {"label": label, "lambda": lam_val, "expected_multiplicity": exp_m, "fejer": {}, "hann": {}}
        for T in T_values:
            tkey = f"T={T:.1f}"
            f_d = arithmetic_dedekind_Qsqrt5_mp(lam_val, T, kernel="fejer", dps=30)["value"]
            f_c = arithmetic_fejer_multiplicity_mp(CHARACTERS["chi_5_real"], lam_val, T, kernel="fejer", dps=30, vm_cache=vm_10)["value"]
            h_d = arithmetic_dedekind_Qsqrt5_mp(lam_val, T, kernel="hann", dps=30)["value"]
            h_c = arithmetic_fejer_multiplicity_mp(CHARACTERS["chi_5_real"], lam_val, T, kernel="hann", dps=30, vm_cache=vm_10)["value"]
            row["fejer"][tkey] = f_d + f_c
            row["hann"][tkey] = h_d + h_c
        synthetic_tables["dedekind_Qsqrt5_x_chi5"].append(row)

    doubled_peak = prime_results["synthetic_and_natural_multiplicity_tests"]["spectral_measure_doubled_at_peak"]
    for label, lam_val, exp_m in [
        ("gamma_1(chi_m4) [doubled]", g1_m4, 2),
        ("gamma_2(chi_m4) [simple]", g2_m4, 1),
        ("off_0.0", 0.0, 0),
    ]:
        row = {"label": label, "lambda": lam_val, "expected_multiplicity": exp_m, "fejer": {}, "hann": {}}
        for T in T_values:
            tkey = f"T={T:.1f}"
            base_f = arithmetic_fejer_multiplicity_mp(CHARACTERS["chi_m4"], lam_val, T, kernel="fejer", dps=30, vm_cache=vm_10)["value"]
            base_h = arithmetic_fejer_multiplicity_mp(CHARACTERS["chi_m4"], lam_val, T, kernel="hann", dps=30, vm_cache=vm_10)["value"]
            add_f = float(mp.re(fejer_kernel_hat_mp(mp.mpf(lam_val), mp.mpf(T), mp.mpf(doubled_peak))))
            add_h = float(mp.re(hann_fejer_kernel_hat_mp(mp.mpf(lam_val), mp.mpf(T), mp.mpf(doubled_peak))))
            row["fejer"][tkey] = base_f + add_f
            row["hann"][tkey] = base_h + add_h
        synthetic_tables["spectral_measure_doubled_chi_m4"].append(row)

    # (d) Verify Hann-Fejer explicit formula sum over first 5 pos/neg zeros (fast check that tail is small)
    # Note: reference JSON only stores 5 pos + 5 neg zeros per character, so for zeta (g6=37.58)
    # we check chi_m4 at gamma_1=6.02 where |gamma_6| > 20 gives (T*14/2)^-6 ~ 1e-11!
    mp.mp.dps = 30
    chi_m4_zeros_10 = [mp.mpf(z) for z in refs["chi_m4"]["first_5_pos_zeros"] + refs["chi_m4"]["first_5_neg_zeros_desc"]]
    g1_m4_mp = mp.mpf(refs["chi_m4"]["first_5_pos_zeros"][0])
    hann_arith_T10 = arithmetic_fejer_multiplicity_mp(CHARACTERS["chi_m4"], g1_m4_mp, 10.0, kernel="hann", dps=30, vm_cache=vm_10)["value"]
    hann_sum_10_zeros = float(sum(mp.re(hann_fejer_kernel_hat_mp(z, mp.mpf("10.0"), g1_m4_mp)) for z in chi_m4_zeros_10))

    return {
        "convergence_tables_at_reference_zeros": convergence_tables,
        "prime_only_peaks_vs_reference_zeros": peak_comparison,
        "synthetic_rank2_convergence_tables": synthetic_tables,
        "hann_explicit_formula_10zero_check_chi_m4_g1_T10": {
            "T_arith_hann": hann_arith_T10,
            "sum_over_stored_10_zeros": hann_sum_10_zeros,
            "residual_tail_gt_20": hann_arith_T10 - hann_sum_10_zeros,
        },
    }


def main() -> None:
    t0 = time.time()
    out_dir = Path(__file__).resolve().parent

    # Phase 1: 100% prime-only computation
    prime_results, _ = run_prime_only_computations()

    # Phase 2: Clearly separated post-hoc validation against reference zeros
    validation_results = post_hoc_validation_against_reference_zeros(prime_results)

    elapsed = time.time() - t0
    full_output = {
        "module": "04_multiplicity_obstruction_and_fock_lift",
        "elapsed_seconds": round(elapsed, 3),
        "prime_only_phase": prime_results,
        "post_hoc_validation_phase": validation_results,
    }

    out_path = out_dir / "multiplicity_results.json"
    full_output["numerical_scope"] = "Finite-window Fejer and Hann peak and mass estimates. Integer atomic masses in the graded construction are infinite-window limits."
    out_path.write_text(json.dumps(full_output, indent=2))

    # Print clean summary table to stdout
    print(f"Completed Module 04 prime-only + post-hoc validation in {elapsed:.2f}s.")
    print(f"Saved results to: {out_path}")
    print("\n--- Convergence Table Summary (Standard Fejer m_chi(lam; T) & Hann-Fejer) ---")
    for cname, rows in validation_results["convergence_tables_at_reference_zeros"].items():
        print(f"\n[{cname}]")
        for r in rows:
            fvals = "  ".join(f"{r['fejer'][f'T={T:.1f}']:8.5f}" for T in [4.0, 6.0, 8.0, 10.0])
            hvals = "  ".join(f"{r['hann'][f'T={T:.1f}']:8.5f}" for T in [4.0, 6.0, 8.0, 10.0])
            print(f"  {r['label']:40s} (exp={r['expected_multiplicity']}) | Fejer: {fvals} | Hann: {hvals}")

    print("\n--- Synthetic & Natural Rank-2 Multiplicity Convergence ---")
    for mname, rows in validation_results["synthetic_rank2_convergence_tables"].items():
        print(f"\n[{mname}]")
        for r in rows:
            fvals = "  ".join(f"{r['fejer'][f'T={T:.1f}']:8.5f}" for T in [4.0, 6.0, 8.0, 10.0])
            hvals = "  ".join(f"{r['hann'][f'T={T:.1f}']:8.5f}" for T in [4.0, 6.0, 8.0, 10.0])
            print(f"  {r['label']:32s} (exp={r['expected_multiplicity']}) | Fejer: {fvals} | Hann: {hvals}")

    print("\n--- Natural S_3 Dedekind zeta K = Spl(x^3 - x - 1) Prime-Only Peaks (T=10.0) ---")
    for pk in prime_results["synthetic_and_natural_multiplicity_tests"]["dedekind_S3_x3mxm1_extracted"]["peaks"][:10]:
        print(
            f"  lam_Fejer={pk['lam_peak_fejer']:7.4f} (m={pk['m_fejer_T10']:.4f}), "
            f"lam_Hann={pk['lam_peak_hann']:7.4f} (m={pk['m_hann_T10']:.4f}), "
            f"inferred_mult={pk['inferred_multiplicity']}"
        )


if __name__ == "__main__":
    main()
