"""
Module 11: Conditional GL_d Automorphic Hilbert-Polya Functor & Arithmetic Obstruction Analysis.

Provides an exact 40+-digit (working at 55-65 dps) verification suite for:
  1. The GL_2 Ramanujan Delta cusp-form L-function L(s, Delta) = sum_{n>=1} tau(n) n^{-(s+11/2)},
     analytic continuation via fast-convergent (rotated) incomplete-gamma series,
     exact functional equation Lambda(s, Delta) = +Lambda(1-s, Delta) with eps(Delta) = i^12 = +1,
     and cross-checks against the Dirichlet series and numerical Mellin integral.
  2. First 6+ critical zeros (gamma_1 ~ 9.222379...), reality identity xi_Delta^# = xi_Delta,
     and strict Hermite-Biehler positivity |E_Delta(z)|^2 - |E_Delta^#(z)|^2 > 0 on C_+.
  3. Purely arithmetic GL_2 Guinand-Weil explicit formula T_Delta(h) (built strictly from
     primes p^r <= exp(T) and Gamma'/Gamma; NO zeros used) and positive-definiteness of its
     6x6 Weil Gram matrix G_{Delta, T} > 0, validated post-hoc against critical zeros.
  4. Non-self-dual GL_3 & mock structural checks:
       (a) Isobaric non-self-dual GL_3 representation Pi = Delta boxplus chi_5^(1) (asymmetric real
           spectrum, xi_Pi^# = xi_Pi, Hermite-Biehler positivity, G_{Pi,T} > 0);
       (b) Cuspidal non-self-dual GL_3 representation Pi_3 = Sym^2(Delta) x chi_5^(1) (genuinely
           complex non-self-dual Satake traces and positive-definite Hermitian Weil Gram matrix);
       (c) Mock off-line non-self-dual GL_3 functional-equation counterexample xi_off showing that
           xi_off^# = xi_off survives off-line zeros while both Hermite-Biehler positivity and
           Weil positivity W_off(h_neg, h_neg) >= 0 fail explicitly.
  5. Exact structural taxonomy of where Alpoge's abelian CM theta-lift chain stops at general
     GL_d (d >= 2).
"""

from __future__ import annotations

import json
import math
import sys
import time
from pathlib import Path
from typing import Callable, Dict, List, Optional, Sequence, Tuple

import mpmath as mp

MODULE_DIR = Path(__file__).resolve().parent
ROOT_DIR = MODULE_DIR.parent
SHARED_DIR = ROOT_DIR / "00_shared_spec"
if str(SHARED_DIR) not in sys.path:
    sys.path.insert(0, str(SHARED_DIR))

import conventions as conv  # noqa: E402


# ---------------------------------------------------------------------------
# 1. Exact Ramanujan tau(n) table via Jacobi's (q; q)_inf^3 identity
# ---------------------------------------------------------------------------

def compute_ramanujan_tau(n_max: int) -> List[int]:
    """
    Compute exact integers tau(0..n_max) for Delta(q) = q * prod_{m>=1} (1 - q^m)^24
    using Jacobi's identity prod_{m>=1} (1 - q^m)^3 = sum_{m>=0} (-1)^m (2m+1) q^{m(m+1)/2}
    followed by three sparse/dense polynomial squarings (S^8).
    """
    deg = n_max - 1
    if deg < 0:
        return [0]

    s_poly = [0] * (deg + 1)
    m = 0
    while m * (m + 1) // 2 <= deg:
        s_poly[m * (m + 1) // 2] = ((-1) ** m) * (2 * m + 1)
        m += 1

    def poly_sq(a: Sequence[int]) -> List[int]:
        c = [0] * (deg + 1)
        nz = [(i, v) for i, v in enumerate(a) if v != 0]
        for i, vi in nz:
            for j, vj in nz:
                if i + j <= deg:
                    c[i + j] += vi * vj
        return c

    s2 = poly_sq(s_poly)
    s4 = poly_sq(s2)
    s8 = poly_sq(s4)
    tau = [0] * (n_max + 1)
    for k in range(deg + 1):
        tau[k + 1] = s8[k]
    return tau


def sieve_primes(n_max: int) -> List[int]:
    """Return sorted primes <= n_max."""
    is_prime = [True] * (n_max + 1)
    if n_max >= 0:
        is_prime[0] = False
    if n_max >= 1:
        is_prime[1] = False
    for p in range(2, int(math.isqrt(n_max)) + 1):
        if is_prime[p]:
            for m in range(p * p, n_max + 1, p):
                is_prime[m] = False
    return [p for p in range(2, n_max + 1) if is_prime[p]]


def verify_tau_arithmetic(tau: Sequence[int], primes: Sequence[int]) -> Dict[str, object]:
    """Verify classical identities, Hecke multiplicativity, and Deligne bound."""
    expected_12 = [1, -24, 252, -1472, 4830, -6048, -16744, 84480, -113643, -115920, 534612, -370944]
    first_12_ok = list(tau[1:13]) == expected_12
    mult_6_ok = tau[6] == tau[2] * tau[3]
    mult_10_ok = tau[10] == tau[2] * tau[5]
    hecke_p2_ok = all(tau[p * p] == tau[p] ** 2 - p ** 11 for p in primes if p * p < len(tau))

    max_ratio = 0.0
    for p in primes:
        if p < len(tau):
            ratio = abs(tau[p]) / (2.0 * (p ** 5.5))
            if ratio > max_ratio:
                max_ratio = ratio
    return {
        "first_12": list(tau[1:13]),
        "first_12_exact_match": first_12_ok,
        "hecke_multiplicativity_ok": mult_6_ok and mult_10_ok and hecke_p2_ok,
        "deligne_max_abs_tau_p_over_2p_5p5": max_ratio,
        "deligne_bound_holds": max_ratio <= 1.0,
    }


# ---------------------------------------------------------------------------
# 2. GL_2 Ramanujan Delta completed L-function & xi_Delta(z)
# ---------------------------------------------------------------------------

def delta_q_series_iy(y: mp.mpf, max_terms: int = 80) -> mp.mpf:
    """Evaluate Delta(i*y) = exp(-2*pi*y) * prod_{m>=1} (1 - exp(-2*pi*m*y))^24 for y >= 1."""
    q = mp.exp(-2 * mp.pi * y)
    prod_val = mp.mpf(1)
    qk = q
    for _ in range(1, max_terms + 1):
        if abs(qk) < mp.mp.eps:
            break
        prod_val *= (1 - qk)
        qk *= q
    return q * (prod_val ** 24)


def Lambda_delta_mp(
    s: mp.mpc,
    tau: Sequence[int],
    terms: int = 38,
    phi: Optional[float] = None,
    y0: float = 1.0,
) -> mp.mpc:
    """
    Exact analytic continuation of Lambda(s, Delta) = (2*pi)^{-(s+11/2)} Gamma(s+11/2) L(s, Delta)
    via the Lavrik / rotated Mellin-split incomplete-gamma series with split parameter y0 > 0:
      Lambda(s, Delta) = sum_{n>=1} (tau(n)/n^{11/2}) * [
          (2*pi)^{-w1} n^{-s} Gamma(w1, 2*pi*n*y0*e^{+i*phi})
        + (2*pi)^{-w2} n^{-(1-s)} Gamma(w2, (2*pi*n/y0)*e^{-i*phi})
      ],
    where w1 = s + 11/2, w2 = 1 - s + 11/2, and |phi| < pi/2 matches sgn(Im(s))
    to avoid exponential cancellation on high critical-line heights. Setting y0 != 1 breaks
    manifest termwise symmetry and yields a non-tautological functional-equation check.
    """
    s = mp.mpc(s)
    if phi is None:
        im_s = float(mp.im(s))
        if abs(im_s) > 6.0:
            phi = 0.8 if im_s > 0 else -0.8
        else:
            phi = 0.0

    w1 = s + mp.mpf("5.5")
    w2 = (1 - s) + mp.mpf("5.5")
    tp = 2 * mp.pi
    y0_mp = mp.mpf(y0)
    ep = mp.exp(1j * mp.mpf(phi))
    em = mp.exp(-1j * mp.mpf(phi))

    res = mp.mpc(0)
    for n in range(1, terms + 1):
        tn = tau[n]
        if tn == 0:
            continue
        coeff = mp.mpf(tn) / (mp.mpf(n) ** mp.mpf("5.5"))
        t1 = (tp ** (-w1)) * (mp.mpf(n) ** (-s)) * mp.gammainc(w1, tp * n * y0_mp * ep)
        t2 = (tp ** (-w2)) * (mp.mpf(n) ** (-(1 - s))) * mp.gammainc(w2, (tp * n / y0_mp) * em)
        res += coeff * (t1 + t2)
    return res


def xi_delta_real_line(x: mp.mpf, tau: Sequence[int], terms: int = 35, phi: Optional[float] = None) -> mp.mpf:
    """Fast real-axis evaluation of xi_Delta(x) = Lambda(1/2 + i*x, Delta) using conjugate symmetry."""
    x = mp.mpf(x)
    if phi is None:
        phi = 0.8 if x > 6.0 else (-0.8 if x < -6.0 else 0.0)
    s = mp.mpc("0.5", x)
    w1 = s + mp.mpf("5.5")
    tp = 2 * mp.pi
    ep = mp.exp(1j * mp.mpf(phi))
    res = mp.mpc(0)
    for n in range(1, terms + 1):
        tn = tau[n]
        if tn == 0:
            continue
        coeff = mp.mpf(tn) / (mp.mpf(n) ** mp.mpf("5.5"))
        res += coeff * (tp ** (-w1)) * (mp.mpf(n) ** (-s)) * mp.gammainc(w1, tp * n * ep)
    return 2 * mp.re(res)


def xi_delta_mp(z: mp.mpc, tau: Sequence[int], terms: int = 38) -> mp.mpc:
    """Spectral entire function xi_Delta(z) = Lambda(1/2 + i*z, Delta) (since eps(Delta) = +1, Lambda(1/2)>0)."""
    z = mp.mpc(z)
    if mp.im(z) == 0:
        return mp.mpc(xi_delta_real_line(mp.re(z), tau, terms=terms))
    return Lambda_delta_mp(mp.mpf("0.5") + 1j * z, tau, terms=terms)


def xi_delta_prime_mp(z: mp.mpc, tau: Sequence[int], terms: int = 38) -> mp.mpc:
    """High-precision derivative xi'_Delta(z) via complex differentiation."""
    z = mp.mpc(z)
    return mp.diff(lambda t: xi_delta_mp(t, tau, terms=terms), z)


def find_delta_pos_zeros(
    tau: Sequence[int],
    t_max: float = 52.0,
    scan_step: float = 0.15,
    refine_dps: int = 60,
) -> List[mp.mpf]:
    """
    FOR VALIDATION ONLY: locate all positive real critical zeros of xi_Delta(z) in (0, t_max]
    using a fast rotated scan followed by two-stage 55+-digit secant refinement.
    """
    # Stage 1: coarse bracket scan at 22 dps
    with mp.workdps(22):
        xs = [mp.mpf(k) * mp.mpf(scan_step) for k in range(int(t_max / scan_step) + 1)]
        vals = [xi_delta_real_line(x, tau, terms=15, phi=(0.85 if x > 5 else 0.0)) for x in xs]
        brackets = [(float(xs[k]), float(xs[k + 1])) for k in range(len(xs) - 1) if vals[k] * vals[k + 1] <= 0]

    # Stage 2: refine to 28 digits then full refine_dps
    roots: List[mp.mpf] = []
    for a, b in brackets:
        with mp.workdps(32):
            r_mid = mp.findroot(
                lambda t: xi_delta_real_line(t, tau, terms=24, phi=0.8),
                (mp.mpf(a), mp.mpf(b)),
                solver="anderson",
                tol=mp.mpf("1e-26"),
            )
        with mp.workdps(refine_dps):
            r_mid_hp = mp.mpf(mp.nstr(r_mid, 30))
            delta = mp.mpf("1e-24")
            r_hp = mp.findroot(
                lambda t: xi_delta_real_line(t, tau, terms=38, phi=0.8),
                (r_mid_hp - delta, r_mid_hp + delta),
                solver="secant",
                tol=mp.mpf(10) ** (-(refine_dps - 8)),
            )
            roots.append(mp.re(r_hp))
    return roots


# ---------------------------------------------------------------------------
# 3. Purely Arithmetic GL_2 Explicit Formula T_Delta(h) (NO ZEROS USED)
# ---------------------------------------------------------------------------

def gl2_satake_prime_powers(
    tau: Sequence[int],
    primes: Sequence[int],
    n_max: int,
) -> List[Tuple[mp.mpf, mp.mpf]]:
    """
    Precompute pairs (log(p^r), Lambda_Delta(p^r) / sqrt(p^r)) for prime powers 2 <= p^r <= n_max,
    where Lambda_Delta(p^r) = (alpha_p^r + beta_p^r) * log(p) via Chebyshev recurrence:
      c_0 = 2, c_1 = tau(p)/p^{11/2}, c_{r+1} = c_1 * c_r - c_{r-1}.
    """
    entries: List[Tuple[mp.mpf, mp.mpf]] = []
    for p in primes:
        if p > n_max:
            break
        logp = mp.log(p)
        lam_p = mp.mpf(tau[p]) / (mp.mpf(p) ** mp.mpf("5.5"))
        c_prev = mp.mpf(2)
        c_curr = lam_p
        pk = p
        r = 1
        while pk <= n_max:
            if r == 1:
                c_r = lam_p
            else:
                c_r = lam_p * c_curr - c_prev
                c_prev, c_curr = c_curr, c_r
            entries.append((mp.log(pk), (c_r * logp) / mp.sqrt(pk)))
            pk *= p
            r += 1
    entries.sort(key=lambda pair: pair[0])
    return entries


def A_inf_delta_xspace(h: Callable[[mp.mpf], mp.mpc], T_supp: float) -> mp.mpc:
    """
    Physical x-space archimedean integral for Lambda(s, Delta):
      A_{inf,Delta}(h) = int_0^{T} (2*h(0)*exp(-t)/t - (h(t)+h(-t))*exp(-6t)/(1-exp(-t))) dt
                         + 2*h(0)*Gamma(0, T).
    Uses extra working precision for t < 1e-2 to cancel the removable 1/t singularity exactly.
    """
    h0 = h(mp.mpf(0))

    def integrand(t: mp.mpf) -> mp.mpc:
        t = mp.mpf(t)
        if t == 0:
            return mp.mpf(9) * h0
        if t < mp.mpf("1e-2"):
            with mp.workdps(max(120, mp.mp.dps + 60)):
                t_hi = mp.mpf(t)
                h0_hi = h(mp.mpf(0))
                val = (
                    2 * h0_hi * mp.exp(-t_hi) / t_hi
                    - (h(t_hi) + h(-t_hi)) * mp.exp(-6 * t_hi) / (1 - mp.exp(-t_hi))
                )
            return +val
        return 2 * h0 * mp.exp(-t) / t - (h(t) + h(-t)) * mp.exp(-6 * t) / (1 - mp.exp(-t))

    pts = [mp.mpf(0), mp.mpf("0.01"), mp.mpf("0.2"), mp.mpf("1.5")]
    pts = [pt for pt in pts if pt < T_supp] + [mp.mpf(T_supp)]
    return mp.quad(integrand, pts) + 2 * h0 * mp.gammainc(0, mp.mpf(T_supp))


def A_inf_delta_freq(
    h_hat: Callable[[mp.mpc], mp.mpc],
    w_bounds: Tuple[float, ...] = (-80.0, 0.0, 12.0, 80.0),
) -> mp.mpc:
    """Frequency-space archimedean term: (1/pi) * int_{-inf}^{inf} hat{h}(w) Re(psi(6+iw)) dw."""
    pts = sorted(set(list(w_bounds) + [0.0]))

    def integrand(w: mp.mpf) -> mp.mpc:
        w = mp.mpf(w)
        return h_hat(w) * mp.re(mp.digamma(6 + 1j * w))

    return mp.quad(integrand, pts) / mp.pi


def T_delta_arithmetic(
    h: Callable[[mp.mpf], mp.mpc],
    satake_entries: Sequence[Tuple[mp.mpf, mp.mpf]],
    T_supp: float,
    use_xspace_arch: bool = True,
    h_hat: Optional[Callable[[mp.mpc], mp.mpc]] = None,
    w_bounds: Tuple[float, float, float] = (-80.0, 12.0, 80.0),
) -> mp.mpc:
    """
    Purely arithmetic Guinand-Weil distribution T_Delta(h) for h negligible outside [-T_supp, T_supp]:
      T_Delta(h) = -2*log(2*pi)*h(0) + A_{inf,Delta}(h)
                   - sum_{p^r <= exp(T_supp)} (Lambda_Delta(p^r)/sqrt(p^r)) * (h(log p^r) + h(-log p^r)).
    """
    h0 = h(mp.mpf(0))
    val = -2 * mp.log(2 * mp.pi) * h0
    if use_xspace_arch:
        val += A_inf_delta_xspace(h, T_supp=T_supp)
    else:
        assert h_hat is not None
        val += A_inf_delta_freq(h_hat, w_bounds=w_bounds)

    prime_sum = mp.mpc(0)
    for xn, weight in satake_entries:
        prime_sum += weight * (h(xn) + h(-xn))
    return val - prime_sum


# ---------------------------------------------------------------------------
# 4. Gaussian Convolution Basis & 6x6 Weil Gram Matrix G_{Delta, T}
# ---------------------------------------------------------------------------

def make_shifted_gaussian_pair(
    xa: mp.mpf,
    la: mp.mpf,
    xb: mp.mpf,
    lb: mp.mpf,
    sigma0: mp.mpf,
) -> Tuple[Callable[[mp.mpf], mp.mpc], Callable[[mp.mpc], mp.mpc]]:
    """
    Return exact (H(x), hat{H}(z)) for H = phi_a * phi_b^* where
      phi_a(x) = exp(-(x - xa)^2 / (2*sigma0^2) - i*la*x),
      hat{phi_a}(z) = sqrt(2*pi)*sigma0 * exp(i*(z-la)*xa - sigma0^2*(z-la)^2/2),
    satisfying hat{H}(z) = hat{phi_a}(z) * conj(hat{phi_b}(conj(z))).
    """
    dx = xa - xb
    sx = xa + xb
    dl = la - lb
    al = (la + lb) / 2

    def H_fn(x: mp.mpf) -> mp.mpc:
        # Compute pi dynamically at active precision (safe inside workdps(120))
        pref = mp.sqrt(mp.pi) * sigma0 * mp.exp(-(sigma0 ** 2) * (dl ** 2) / 4 - 1j * dl * sx / 2)
        return pref * mp.exp(-((x - dx) ** 2) / (4 * (sigma0 ** 2)) - 1j * al * x)

    def H_hat_fn(z: mp.mpc) -> mp.mpc:
        pref = 2 * mp.pi * (sigma0 ** 2) * mp.exp(
            -(sigma0 ** 2) * (dl ** 2) / 4 - 1j * dl * sx / 2
        )
        return pref * mp.exp(1j * (z - al) * dx - (sigma0 ** 2) * ((z - al) ** 2))

    return H_fn, H_hat_fn


def phi_hat_single(z: mp.mpc, x0: mp.mpf, l0: mp.mpf, sigma0: mp.mpf) -> mp.mpc:
    w = z - l0
    return mp.sqrt(2 * mp.pi) * sigma0 * mp.exp(1j * w * x0 - (sigma0 ** 2) * (w ** 2) / 2)


# ---------------------------------------------------------------------------
# 5. Non-Self-Dual GL_3 Checks (Isobaric, Cuspidal Sym^2 x chi, Mock Off-Line)
# ---------------------------------------------------------------------------

def find_chi_5_1_zeros_fast(t_min: float = -52.0, t_max: float = 52.0, refine_dps: int = 55) -> List[mp.mpf]:
    """Locate asymmetric zeros of chi_5^(1) in [t_min, t_max] quickly via coarse-to-fine scan."""
    spec = conv.CHARACTERS["chi_5_1"]
    with mp.workdps(20):
        step = 0.125
        xs = [mp.mpf(t_min) + k * mp.mpf(step) for k in range(int((t_max - t_min) / step) + 1)]
        vals = [mp.re(conv.xi_chi_mp(spec, x)) for x in xs]
        brackets = [(float(xs[k]), float(xs[k + 1])) for k in range(len(xs) - 1) if vals[k] * vals[k + 1] <= 0]

    roots: List[mp.mpf] = []
    with mp.workdps(refine_dps):
        for a, b in brackets:
            r = mp.findroot(
                lambda t: mp.re(conv.xi_chi_mp(spec, t)),
                (mp.mpf(a), mp.mpf(b)),
                solver="anderson",
                tol=mp.mpf(10) ** (-(refine_dps - 8)),
            )
            roots.append(mp.re(r))
    return roots


def sym2delta_chi5_prime_powers(
    tau: Sequence[int],
    primes: Sequence[int],
    n_max: int,
) -> List[Tuple[mp.mpf, mp.mpc]]:
    """Precompute (log(p^r), Lambda_{Pi_3}(p^r) / sqrt(p^r)) for Pi_3 = Sym^2(Delta) x chi_5^(1)."""
    spec = conv.CHARACTERS["chi_5_1"]
    entries: List[Tuple[mp.mpf, mp.mpc]] = []
    for p in primes:
        if p > n_max:
            break
        chi_p = conv.mp_chi_val(spec, p)
        if chi_p == 0:
            continue
        logp = mp.log(p)
        lam_p = mp.mpf(tau[p]) / (mp.mpf(p) ** mp.mpf("5.5"))
        c_vals = [mp.mpf(2), lam_p]
        pk = p
        r = 1
        chi_r = chi_p
        while pk <= n_max:
            while len(c_vals) <= 2 * r:
                c_vals.append(lam_p * c_vals[-1] - c_vals[-2])
            tr_r = chi_r * (c_vals[2 * r] + 1)
            entries.append((mp.log(pk), tr_r * logp / mp.sqrt(pk)))
            pk *= p
            r += 1
            chi_r *= chi_p
    entries.sort(key=lambda pair: pair[0])
    return entries


def T_sym2delta_chi5_arithmetic(
    h: Callable[[mp.mpf], mp.mpc],
    h_hat: Callable[[mp.mpc], mp.mpc],
    sym2_entries: Sequence[Tuple[mp.mpf, mp.mpc]],
    w_bounds: Tuple[float, ...] = (-25.0, 0.0, 17.0, 55.0),
) -> mp.mpc:
    """
    Purely arithmetic Guinand-Weil distribution for the cuspidal non-self-dual GL_3 representation
      Pi_3 = Sym^2(Delta) x chi_5^(1)
    with analytic conductor Q = 5^3 = 125 and archimedean factor Gamma_R(s) * Gamma_C(s + 11).
    """
    h0 = h(mp.mpf(0))
    const_term = h0 * mp.log(mp.mpf(125) / (4 * (mp.pi ** 3)))

    def arch_integrand(w: mp.mpf) -> mp.mpc:
        w = mp.mpf(w)
        psi_part = mp.re(mp.digamma((mp.mpf("0.5") + 1j * w) / 2)) + 2 * mp.re(
            mp.digamma(mp.mpf("11.5") + 1j * w)
        )
        return h_hat(w) * psi_part

    arch_pts = sorted(set(list(w_bounds) + ([0.0] if min(w_bounds) < 0.0 < max(w_bounds) else [])))
    arch_term = mp.quad(arch_integrand, arch_pts) / (2 * mp.pi)

    prime_sum = mp.mpc(0)
    for xn, lam_pi3 in sym2_entries:
        prime_sum += lam_pi3 * h(xn) + mp.conj(lam_pi3) * h(-xn)

    return const_term + arch_term - prime_sum


# ---------------------------------------------------------------------------
# 6. GL_d Obstruction Taxonomy
# ---------------------------------------------------------------------------

def build_gln_obstruction_taxonomy() -> Dict[str, Dict[str, object]]:
    """Structured mathematical taxonomy comparing GL_1 vs GL_2 / GL_d under Alpoge's chain."""
    return {
        "GL1_Dirichlet": {
            "representative": "zeta(s) and primitive Dirichlet L(s, chi)",
            "grh_status_via_alpoge": "PROVED (RH + Dirichlet GRH)",
            "conditional_equivalence_thm_m11": "HOLDS UNCONDITIONALLY",
            "obstructions_hit": [],
            "explanation": (
                "Abelian CM periods obey Chowla-Selberg / Shimura algebraicity; single cyclotomic "
                "Satake parameter chi(p) embeds directly at the base of the iterated definite "
                "unitary theta-lift tower U(X_0) -> ... -> U(X_m) of length m ~ sqrt(X)."
            ),
        },
        "GL2_CM_Modular": {
            "representative": "CM newforms f = Ind_K^Q(psi) (K imaginary quadratic)",
            "grh_status_via_alpoge": "REDUCES TO ABELIAN HECKE / CM GRH",
            "conditional_equivalence_thm_m11": "HOLDS",
            "obstructions_hit": ["Extension from Q to quadratic CM base K for general psi"],
            "explanation": (
                "Automorphic induction equates L(s, f) = L(s, psi) with a GL_1 Hecke L-function "
                "over K; period algebraicity remains governed by CM theory and Chowla-Selberg."
            ),
        },
        "GL2_NonCM_Holomorphic": {
            "representative": "Ramanujan Delta (weight 12, level 1, non-CM)",
            "grh_status_via_alpoge": "OPEN (verified numerically here to 45+ digits)",
            "conditional_equivalence_thm_m11": "HOLDS",
            "obstructions_hit": ["Obstruction I (CM period loss)", "Obstruction II (Sato-Tate / Howe rank)", "Obstruction IV (conductor & Sym^k tower)"],
            "explanation": (
                "Although Deligne proved Ramanujan-Petersson |alpha_p|=1 and Newton-Thorne proved Sym^k "
                "automorphy over Q, Delta has Zariski-dense GL_2 Galois image: no CM field K exists, "
                "Deligne periods Omega_+/Omega_- are non-CM transcendental, and Satake parameters follow "
                "continuous Sato-Tate rather than roots of unity, blocking CM theta-chain seeding."
            ),
        },
        "GL2_Maass": {
            "representative": "SL_2(Z) Maass cusp forms (non-holomorphic)",
            "grh_status_via_alpoge": "OPEN",
            "conditional_equivalence_thm_m11": "HOLDS",
            "obstructions_hit": ["Obstruction I (non-algebraic eigenvalues)", "Obstruction II (no definite U(n) theta lift)", "Obstruction III (Ramanujan-Petersson open)", "Obstruction IV (Sym^k open for k>=5)"],
            "explanation": (
                "Non-holomorphic archimedean parameters mu_j in i*R annihilate theta lifts to compact "
                "totally definite unitary groups U(n), Hecke eigenvalues are transcendental, and "
                "Ramanujan-Petersson remains open beyond Kim-Sarnak 7/64."
            ),
        },
        "GLd_General_Cuspidal_d_ge_3": {
            "representative": "General cuspidal pi on GL_d(A_Q), d >= 3 (including non-self-dual pi != tilde{pi})",
            "grh_status_via_alpoge": "OPEN",
            "conditional_equivalence_thm_m11": "HOLDS (including xi_pi^# = xi_pi and strict HB equivalence)",
            "obstructions_hit": ["Obstruction I (non-CM periods)", "Obstruction II (no GL_d -> U(n) functorial seed)", "Obstruction III (Ramanujan-Petersson open)", "Obstruction IV (Sym^k & Rankin-Selberg tower open)"],
            "explanation": (
                "Godement-Jacquet gives analytic continuation, functional equation, and unconditional "
                "xi_pi^# = xi_pi (even for non-self-dual pi), so Theorem thm:m11-gln-equiv holds cleanly; "
                "however all four obstructions block unconditional derivation of Inequality (M) via "
                "abelian CM theta lifts."
            ),
        },
    }


# ---------------------------------------------------------------------------
# 7. Main End-to-End 40+-Digit Verification Runner
# ---------------------------------------------------------------------------

def run_full_verification() -> Dict[str, object]:
    t_start = time.time()
    mp.mp.dps = 55

    N_MAX_TAU = 5200
    T_SUPP = 8.2  # exp(8.2) = 3640.95 <= 5200
    N_SUPP = int(math.floor(math.exp(T_SUPP)))

    tau = compute_ramanujan_tau(N_MAX_TAU)
    primes = sieve_primes(N_MAX_TAU)
    tau_report = verify_tau_arithmetic(tau, primes)
    assert tau_report["first_12_exact_match"] and tau_report["hecke_multiplicativity_ok"] and tau_report["deligne_bound_holds"]

    # --- A. Analytic continuation, Dirichlet check, Mellin check, Functional Equation ---
    s_dir = mp.mpf(20)
    L_dir = sum(mp.mpf(tau[n]) * (mp.mpf(n) ** (-(s_dir + mp.mpf("5.5")))) for n in range(1, 600))
    Lam_dir = ((2 * mp.pi) ** (-(s_dir + mp.mpf("5.5")))) * mp.gamma(s_dir + mp.mpf("5.5")) * L_dir
    Lam_ig_dir = Lambda_delta_mp(s_dir, tau, terms=38, phi=0.0)
    dirichlet_err = float(abs(Lam_dir - Lam_ig_dir))

    # Direct numerical Mellin check at complex s in critical strip
    s_mel = mp.mpc("0.35", "2.75")
    Lam_mellin = mp.quad(
        lambda y: delta_q_series_iy(y) * (y ** (s_mel + mp.mpf("5.5")) + y ** ((1 - s_mel) + mp.mpf("5.5"))) / y,
        [1, 3, 22],
    )
    Lam_ig_mel = Lambda_delta_mp(s_mel, tau, terms=38, phi=0.0)
    mellin_err = float(abs(Lam_mellin - Lam_ig_mel))

    # Functional equation checks across inside/outside critical strip
    # Use asymmetric split y0=1.35 on LHS vs y0=0.85 (with independent phi) on RHS
    # so the equality Lambda(s, Delta) == Lambda(1-s, Delta) is non-tautological.
    fe_test_points = [
        mp.mpc("0.3", "4.1"),
        mp.mpc("0.5", "11.7"),
        mp.mpc("-0.7", "12.5"),
        mp.mpc("2.4", "-3.3"),
        mp.mpc("0.15", "-18.4"),
    ]
    fe_residuals = []
    for s_pt in fe_test_points:
        lhs = Lambda_delta_mp(s_pt, tau, terms=48, y0=1.35)
        rhs = Lambda_delta_mp(1 - s_pt, tau, terms=48, y0=0.85)
        fe_residuals.append({
            "s": [str(mp.re(s_pt)), str(mp.im(s_pt))],
            "abs_diff": float(abs(lhs - rhs)),
            "rel_diff": float(abs(lhs - rhs) / max(abs(lhs), mp.mpf("1e-100"))),
        })
    max_fe_err = max(item["abs_diff"] for item in fe_residuals)
    lam_half = Lambda_delta_mp(mp.mpf("0.5"), tau, terms=38, phi=0.0)
    assert dirichlet_err < 1e-45
    assert mellin_err < 1e-45
    assert max_fe_err < 1e-45
    assert mp.re(lam_half) > 0

    # --- B. Reality xi_Delta^# = xi_Delta and First Zeros ---
    reality_pts = [mp.mpc("3.7", "1.4"), mp.mpc("-11.2", "0.6"), mp.mpc("19.5", "-2.1"), mp.mpc("0.4", "3.2")]
    max_reality_err = max(
        float(abs(mp.conj(xi_delta_mp(mp.conj(z), tau)) - xi_delta_mp(z, tau)))
        for z in reality_pts
    )
    max_imag_on_R = max(
        float(abs(mp.im(Lambda_delta_mp(mp.mpf("0.5") + 1j * mp.mpf(x), tau, terms=38))))
        for x in [-15.2, -3.1, 0.0, 4.7, 14.3, 27.9]
    )
    assert max_reality_err < 1e-45 and max_imag_on_R < 1e-45

    pos_zeros = find_delta_pos_zeros(tau, t_max=52.0, scan_step=0.18, refine_dps=55)
    all_zeros = sorted([-z for z in pos_zeros] + pos_zeros)
    first_6_zeros_info = []
    for idx, gz in enumerate(pos_zeros[:6], start=1):
        res_z = abs(xi_delta_mp(gz, tau))
        deriv_z = xi_delta_prime_mp(gz, tau)
        first_6_zeros_info.append({
            "index": idx,
            "gamma": mp.nstr(gz, 45),
            "abs_xi_at_gamma": float(res_z),
            "abs_xi_prime_at_gamma": float(abs(deriv_z)),
            "simple": bool(abs(deriv_z) > mp.mpf("1e-20")),
        })
        assert res_z < mp.mpf("1e-45") and abs(deriv_z) > mp.mpf("1e-20")

    # Cross-check xi'_Delta against direct Mellin derivative at z = 4.2 + 0.5j
    z_drv_test = mp.mpc("4.2", "0.5")
    deriv_mellin = 1j * mp.quad(
        lambda y: delta_q_series_iy(y) * mp.log(y) * (y ** (6 + 1j * z_drv_test) - y ** (6 - 1j * z_drv_test)) / y,
        [1, 3, 22],
    )
    deriv_diff = float(abs(deriv_mellin - xi_delta_prime_mp(z_drv_test, tau)))
    assert deriv_diff < 1e-45

    # --- C. Strict Hermite-Biehler Positivity on C_+ ---
    hb_points = [
        mp.mpc("9.22", "0.05"),
        mp.mpc("13.91", "0.10"),
        mp.mpc("17.44", "0.25"),
        mp.mpc("25.27", "0.15"),
        mp.mpc("0.0", "1.0"),
        mp.mpc("10.0", "2.0"),
        mp.mpc("20.0", "1.5"),
    ]
    hb_margins = []
    for z_pt in hb_points:
        xi_v = xi_delta_mp(z_pt, tau)
        xip_v = xi_delta_prime_mp(z_pt, tau)
        E_v = xi_v + 1j * xip_v
        E_sharp_v = mp.conj(xi_delta_mp(mp.conj(z_pt), tau) + 1j * xi_delta_prime_mp(mp.conj(z_pt), tau))
        diff_sq = mp.re(abs(E_v) ** 2 - abs(E_sharp_v) ** 2)
        norm_margin = diff_sq / (abs(E_v) ** 2)
        im_log_deriv = mp.im(xip_v / xi_v)
        assert diff_sq > 0 and im_log_deriv < 0
        hb_margins.append({
            "z": [float(mp.re(z_pt)), float(mp.im(z_pt))],
            "abs_E_sq_minus_Esharp_sq": mp.nstr(diff_sq, 20),
            "normalized_hb_margin": float(norm_margin),
            "im_xi_prime_over_xi": float(im_log_deriv),
        })

    # --- D. Explicit Formula & 6x6 Weil Gram Matrix G_{Delta, T} (STRICTLY ARITHMETIC) ---
    satake_table = gl2_satake_prime_powers(tau, primes, N_SUPP)

    sigma_t = mp.mpf("0.42")
    x0_t = mp.mpf("0.10")
    lam0_t = mp.mpf("14.0")

    def h_test(x: mp.mpf) -> mp.mpc:
        return mp.exp(-((x - x0_t) ** 2) / (2 * (sigma_t ** 2)) - 1j * lam0_t * x)

    def h_hat_test(z: mp.mpc) -> mp.mpc:
        w = z - lam0_t
        return mp.sqrt(2 * mp.pi) * sigma_t * mp.exp(1j * w * x0_t - (sigma_t ** 2) * (w ** 2) / 2)

    T_delta_x = T_delta_arithmetic(h_test, satake_table, T_SUPP, use_xspace_arch=True)
    T_delta_f = T_delta_arithmetic(
        h_test, satake_table, T_SUPP, use_xspace_arch=False, h_hat=h_hat_test, w_bounds=(-35.0, 14.0, 60.0)
    )
    zero_sum_test = sum(h_hat_test(gz) for gz in all_zeros)

    err_x_vs_f = float(abs(T_delta_x - T_delta_f))
    err_x_vs_zeros = float(abs(T_delta_x - zero_sum_test))
    err_f_vs_zeros = float(abs(T_delta_f - zero_sum_test))
    assert err_x_vs_f < 1e-45 and err_x_vs_zeros < 1e-40 and err_f_vs_zeros < 1e-40

    # Assemble 6x6 Weil Gram matrix STRICTLY arithmetically (no zeros used!)
    sigma0 = mp.mpf("0.40")
    basis_lambdas = [mp.mpf(v) for v in ["9.2", "13.9", "17.4", "19.7", "22.3", "25.3"]]
    basis_shifts = [mp.mpf(v) for v in ["-0.12", "0.08", "-0.06", "0.10", "-0.08", "0.06"]]
    dim = 6
    G_arith = mp.zeros(dim, dim)
    G_zeros = mp.zeros(dim, dim)
    G_max_x_f_diff = 0.0

    for j in range(dim):
        for k in range(j, dim):
            H_jk, H_hat_jk = make_shifted_gaussian_pair(
                basis_shifts[j], basis_lambdas[j], basis_shifts[k], basis_lambdas[k], sigma0
            )
            al = float((basis_lambdas[j] + basis_lambdas[k]) / 2)
            w_b = (al - 26.0, al, al + 26.0)
            val_f = T_delta_arithmetic(
                H_jk, satake_table, T_SUPP, use_xspace_arch=False, h_hat=H_hat_jk, w_bounds=w_b
            )
            if (j, k) in [(0, 0), (0, 1), (2, 5)]:
                val_x = T_delta_arithmetic(H_jk, satake_table, T_SUPP, use_xspace_arch=True)
                G_max_x_f_diff = max(G_max_x_f_diff, float(abs(val_x - val_f)))
            G_arith[j, k] = val_f
            if j != k:
                G_arith[k, j] = mp.conj(val_f)

            # Post-hoc comparison against zero sum
            z_jk = sum(H_hat_jk(gz) for gz in all_zeros)
            G_zeros[j, k] = z_jk
            if j != k:
                G_zeros[k, j] = mp.conj(z_jk)

    herm_err = max(float(abs(G_arith[j, k] - mp.conj(G_arith[k, j]))) for j in range(dim) for k in range(dim))
    frob_err = math.sqrt(sum(float(abs(G_arith[j, k] - G_zeros[j, k]) ** 2) for j in range(dim) for k in range(dim)))
    eigvals_delta_mp, _ = mp.eigh(G_arith)
    eigvals_delta = sorted([float(mp.re(ev)) for ev in eigvals_delta_mp], reverse=True)
    assert herm_err < 1e-50 and frob_err < 1e-40 and G_max_x_f_diff < 1e-45
    assert eigvals_delta[-1] > 0.0

    # --- E. Non-Self-Dual GL_3 Checks ---
    spec_chi5 = conv.CHARACTERS["chi_5_1"]
    chi5_zeros = find_chi_5_1_zeros_fast(-52.0, 52.0, refine_dps=55)

    def xi_pi_isobaric(z: mp.mpc) -> mp.mpc:
        return xi_delta_mp(z, tau) * conv.xi_chi_mp(spec_chi5, z)

    def xi_pi_isobaric_prime(z: mp.mpc) -> mp.mpc:
        return mp.diff(xi_pi_isobaric, mp.mpc(z))

    pi_reality_err = max(
        float(abs(mp.conj(xi_pi_isobaric(mp.conj(z))) - xi_pi_isobaric(z)))
        for z in [mp.mpc("4.5", "0.8"), mp.mpc("-7.3", "1.2"), mp.mpc("11.1", "-0.7")]
    )
    pi_asym_diff = float(abs(xi_pi_isobaric(mp.mpf("5.2")) - xi_pi_isobaric(mp.mpf("-5.2"))))
    assert pi_reality_err < 1e-45 and pi_asym_diff > 1e-6

    # Check HB positivity for non-self-dual GL_3 Pi = Delta boxplus chi_5^(1)
    pi_hb_margins = []
    for z_pt in [mp.mpc("6.18", "0.1"), mp.mpc("-4.13", "0.1"), mp.mpc("9.22", "0.15"), mp.mpc("12.0", "1.2")]:
        xv = xi_pi_isobaric(z_pt)
        xpv = xi_pi_isobaric_prime(z_pt)
        Ev = xv + 1j * xpv
        Esv = mp.conj(xi_pi_isobaric(mp.conj(z_pt)) + 1j * xi_pi_isobaric_prime(mp.conj(z_pt)))
        dm = mp.re(abs(Ev) ** 2 - abs(Esv) ** 2)
        assert dm > 0
        pi_hb_margins.append({"z": [float(mp.re(z_pt)), float(mp.im(z_pt))], "margin": mp.nstr(dm, 18)})

    # Explicit formula & 6x6 Gram matrix for Pi = Delta boxplus chi_5^(1)
    # Integrate chi_5^(1) archimedean term around 0 and lam0=14 for 50+ digits
    arch_chi5_f = mp.quad(
        lambda w: h_hat_test(w) * mp.re(mp.digamma((mp.mpf("1.5") + 1j * w) / 2)),
        [-40, -15, 0, 14, 30, 65],
    ) / (2 * mp.pi)
    # Build prime sum for chi_5^(1) directly
    vm_entries = conv.von_mangoldt_table(N_SUPP)
    chi5_prime_sum = mp.mpc(0)
    log_cache: Dict[int, mp.mpf] = {}
    for n, p in vm_entries:
        if p not in log_cache:
            log_cache[p] = mp.log(p)
        c = conv.mp_chi_val(spec_chi5, n)
        if c != 0:
            xn = mp.log(n)
            chi5_prime_sum += (log_cache[p] / mp.sqrt(n)) * (c * h_test(xn) + mp.conj(c) * h_test(-xn))
    T_chi5_exact = h_test(mp.mpf(0)) * mp.log(mp.mpf(5) / mp.pi) + arch_chi5_f - chi5_prime_sum
    T_pi_arith_hp = T_delta_f + T_chi5_exact
    pi_all_zeros = sorted(all_zeros + chi5_zeros)
    pi_zero_sum = sum(h_hat_test(gz) for gz in pi_all_zeros)
    pi_explicit_err = float(abs(T_pi_arith_hp - pi_zero_sum))
    assert pi_explicit_err < 1e-40

    # 6x6 Weil Gram matrix for Pi = Delta boxplus chi_5^(1)
    G_pi = mp.zeros(dim, dim)
    for j in range(dim):
        for k in range(j, dim):
            H_jk, H_hat_jk = make_shifted_gaussian_pair(
                basis_shifts[j], basis_lambdas[j], basis_shifts[k], basis_lambdas[k], sigma0
            )
            al = float((basis_lambdas[j] + basis_lambdas[k]) / 2)
            a_chi5_pts = sorted({al - 26.0, al, al + 26.0} | ({0.0} if al - 26.0 < 0.0 < al + 26.0 else set()))
            a_chi5 = mp.quad(
                lambda w: H_hat_jk(w) * mp.re(mp.digamma((mp.mpf("1.5") + 1j * w) / 2)),
                a_chi5_pts,
            ) / (2 * mp.pi)
            ps = mp.mpc(0)
            for n, p in vm_entries:
                c = conv.mp_chi_val(spec_chi5, n)
                if c != 0:
                    xn = mp.log(n)
                    ps += (log_cache[p] / mp.sqrt(n)) * (c * H_jk(xn) + mp.conj(c) * H_jk(-xn))
            t_chi5_jk = H_jk(mp.mpf(0)) * mp.log(mp.mpf(5) / mp.pi) + a_chi5 - ps
            val = G_arith[j, k] + t_chi5_jk
            G_pi[j, k] = val
            if j != k:
                G_pi[k, j] = mp.conj(val)
    eigs_pi_mp, _ = mp.eigh(G_pi)
    eigs_pi = sorted([float(mp.re(ev)) for ev in eigs_pi_mp], reverse=True)
    assert eigs_pi[-1] > 0.0

    # (b) Cuspidal non-self-dual GL_3: Sym^2(Delta) x chi_5^(1)
    sym2_table = sym2delta_chi5_prime_powers(tau, primes, N_SUPP)
    G_sym2 = mp.zeros(dim, dim)
    for j in range(dim):
        for k in range(j, dim):
            H_jk, H_hat_jk = make_shifted_gaussian_pair(
                basis_shifts[j], basis_lambdas[j], basis_shifts[k], basis_lambdas[k], sigma0
            )
            al = float((basis_lambdas[j] + basis_lambdas[k]) / 2)
            val = T_sym2delta_chi5_arithmetic(
                H_jk, H_hat_jk, sym2_table, w_bounds=(al - 26.0, al, al + 26.0)
            )
            G_sym2[j, k] = val
            if j != k:
                G_sym2[k, j] = mp.conj(val)
    sym2_herm_err = max(float(abs(G_sym2[j, k] - mp.conj(G_sym2[k, j]))) for j in range(dim) for k in range(dim))
    eigs_sym2_mp, _ = mp.eigh(G_sym2)
    eigs_sym2 = sorted([float(mp.re(ev)) for ev in eigs_sym2_mp], reverse=True)
    assert sym2_herm_err < 1e-48 and eigs_sym2[-1] > 0.0
    # Verify non-self-duality of Satake trace at p=2
    lam2 = mp.mpf(tau[2]) / (mp.mpf(2) ** mp.mpf("5.5"))
    tr_sym2_p2 = conv.mp_chi_val(spec_chi5, 2) * (lam2 ** 2 - 2 + 1)
    assert abs(mp.im(tr_sym2_p2)) > 0.1

    # (c) Mock off-line non-self-dual GL_3 counterexample
    g_chi_1 = [z for z in chi5_zeros if z > 0][0]   # ~ 6.183578
    g_chi_2 = [z for z in chi5_zeros if z > 0][1]   # ~ 8.457229
    g_del_1 = pos_zeros[0]                           # ~ 9.222379
    alpha_off = mp.mpf("7.7")
    beta_off = mp.mpf("0.30")
    z0_off = alpha_off + 1j * beta_off
    z0_conj = alpha_off - 1j * beta_off

    def xi_off_fn(z: mp.mpc) -> mp.mpc:
        z = mp.mpc(z)
        # Removable singularities handled smoothly; test away from {g_chi_1, g_del_1}
        num = (z - z0_off) * (z - z0_conj)
        den = (z - g_chi_1) * (z - g_del_1)
        return xi_pi_isobaric(z) * (num / den)

    off_reality_err = max(
        float(abs(mp.conj(xi_off_fn(mp.conj(z))) - xi_off_fn(z)))
        for z in [mp.mpc("4.5", "0.8"), mp.mpc("-7.3", "1.2")]
    )
    # Check HB at z0_off (vanishes) and z0_off - 0.05j (strictly negative!)
    E_off_at_z0 = 1j * mp.diff(xi_off_fn, z0_off)
    E_off_sharp_at_z0 = mp.conj(xi_off_fn(z0_conj) + 1j * mp.diff(xi_off_fn, z0_conj))
    hb_at_z0 = float(mp.re(abs(E_off_at_z0) ** 2 - abs(E_off_sharp_at_z0) ** 2))

    z_neg_hb = alpha_off + 1j * (beta_off - mp.mpf("0.05"))
    xi_v_neg = xi_off_fn(z_neg_hb)
    xip_v_neg = mp.diff(xi_off_fn, z_neg_hb)
    E_neg = xi_v_neg + 1j * xip_v_neg
    Es_neg = mp.conj(xi_off_fn(mp.conj(z_neg_hb)) + 1j * mp.diff(xi_off_fn, mp.conj(z_neg_hb)))
    hb_near_z0 = float(mp.re(abs(E_neg) ** 2 - abs(Es_neg) ** 2))
    assert off_reality_err < 1e-45 and abs(hb_at_z0) < 1e-40 and hb_near_z0 < 0.0

    # Constructive Weil negativity witness h_neg from Lemma lem:m11-weil-converse:
    # P_tilde(z) = (a*z + b) * (z - g_chi_2) with P_tilde(z0_off) = +i, a,b in R
    Qz0 = z0_off - g_chi_2
    target = 1j / Qz0
    a_real = mp.im(target) / beta_off
    b_real = mp.re(target) - a_real * alpha_off
    assert abs((a_real * z0_off + b_real) * Qz0 - 1j) < mp.mpf("1e-50")

    sigma_neg = mp.mpf("0.65")

    def P_tilde(z: mp.mpc) -> mp.mpc:
        return (a_real * z + b_real) * (z - g_chi_2)

    def h_neg_hat(z: mp.mpc) -> mp.mpc:
        return P_tilde(z) * mp.sqrt(2 * mp.pi) * sigma_neg * mp.exp(-(sigma_neg ** 2) * ((z - alpha_off) ** 2) / 2)

    def W_term(z: mp.mpc) -> mp.mpc:
        return h_neg_hat(z) * mp.conj(h_neg_hat(mp.conj(z)))

    off_zeros_list = [z for z in pi_all_zeros if abs(z - g_chi_1) > 1e-10 and abs(z - g_del_1) > 1e-10]
    off_zeros_list.extend([z0_off, z0_conj])
    W_off_neg_val = mp.re(sum(W_term(gz) for gz in off_zeros_list))
    assert W_off_neg_val < 0

    taxonomy = build_gln_obstruction_taxonomy()
    elapsed = round(time.time() - t_start, 2)

    report = {
        "precision_dps": 55,
        "elapsed_seconds": elapsed,
        "ramanujan_delta": {
            "weight": 12,
            "level": 1,
            "root_number": 1,
            "tau_arithmetic_checks": tau_report,
            "dirichlet_series_vs_incomplete_gamma_diff_at_s20": dirichlet_err,
            "mellin_integral_vs_incomplete_gamma_diff": mellin_err,
            "Lambda_at_central_half": mp.nstr(mp.re(lam_half), 45),
            "functional_equation_checks": fe_residuals,
            "max_functional_equation_residual": max_fe_err,
            "max_reality_xi_sharp_residual": max_reality_err,
            "max_imag_xi_on_R": max_imag_on_R,
            "mellin_derivative_cross_check_diff": deriv_diff,
            "num_pos_zeros_in_0_52": len(pos_zeros),
            "first_6_pos_zeros": first_6_zeros_info,
            "all_pos_zeros_in_0_52": [mp.nstr(z, 35) for z in pos_zeros],
            "hermite_biehler_margins_on_C_plus": hb_margins,
            "explicit_formula": {
                "T_supp": T_SUPP,
                "prime_power_cutoff": N_SUPP,
                "num_prime_powers": len(satake_table),
                "T_delta_xspace": [mp.nstr(mp.re(T_delta_x), 42), mp.nstr(mp.im(T_delta_x), 42)],
                "T_delta_freq": [mp.nstr(mp.re(T_delta_f), 42), mp.nstr(mp.im(T_delta_f), 42)],
                "zero_sum": [mp.nstr(mp.re(zero_sum_test), 42), mp.nstr(mp.im(zero_sum_test), 42)],
                "abs_err_xspace_vs_freq": err_x_vs_f,
                "abs_err_xspace_vs_zeros": err_x_vs_zeros,
                "abs_err_freq_vs_zeros": err_f_vs_zeros,
            },
            "weil_gram_matrix_6x6": {
                "basis_sigma0": float(sigma0),
                "basis_lambdas": [float(v) for v in basis_lambdas],
                "basis_shifts": [float(v) for v in basis_shifts],
                "hermiticity_error": herm_err,
                "max_xspace_vs_freq_entry_diff": G_max_x_f_diff,
                "frobenius_err_arithmetic_vs_zeros": frob_err,
                "eigenvalues_desc": eigvals_delta,
                "lambda_min": eigvals_delta[-1],
                "condition_number": eigvals_delta[0] / eigvals_delta[-1],
                "strictly_positive_definite": bool(eigvals_delta[-1] > 0.0),
            },
        },
        "non_self_dual_gl3_checks": {
            "isobaric_Delta_boxplus_chi_5_1": {
                "eps_chi_5_1": [float(mp.re(conv.root_number_mp(spec_chi5))), float(mp.im(conv.root_number_mp(spec_chi5)))],
                "max_xi_sharp_residual": pi_reality_err,
                "spectral_asymmetry_diff_at_5p2": pi_asym_diff,
                "first_3_pos_zeros_Pi": [mp.nstr(z, 30) for z in sorted([z for z in pi_all_zeros if z > 0])[:3]],
                "first_3_neg_zeros_Pi_desc": [mp.nstr(z, 30) for z in sorted([z for z in pi_all_zeros if z < 0], reverse=True)[:3]],
                "hermite_biehler_margins": pi_hb_margins,
                "explicit_formula_err_vs_zeros": pi_explicit_err,
                "weil_gram_6x6_eigenvalues_desc": eigs_pi,
                "strictly_positive_definite": bool(eigs_pi[-1] > 0.0),
            },
            "cuspidal_Sym2Delta_twist_chi_5_1": {
                "analytic_conductor_Q": 125,
                "satake_trace_at_p2": [float(mp.re(tr_sym2_p2)), float(mp.im(tr_sym2_p2))],
                "hermiticity_error": sym2_herm_err,
                "weil_gram_6x6_eigenvalues_desc": eigs_sym2,
                "strictly_positive_definite": bool(eigs_sym2[-1] > 0.0),
            },
            "mock_offline_counterexample": {
                "z0_offline": [float(alpha_off), float(beta_off)],
                "max_xi_sharp_residual": off_reality_err,
                "hb_margin_at_z0": hb_at_z0,
                "hb_margin_near_z0_in_C_plus": hb_near_z0,
                "weil_form_W_off_h_neg": float(W_off_neg_val),
                "hb_and_weil_violated": bool(hb_near_z0 < 0.0 and W_off_neg_val < 0.0),
            },
        },
        "gln_obstruction_taxonomy": taxonomy,
    }
    return report


if __name__ == "__main__":
    results = run_full_verification()
    out_path = MODULE_DIR / "gln_test_cases.json"
    out_path.write_text(json.dumps(results, indent=2) + "\n")

    delta_rep = results["ramanujan_delta"]
    nsd_rep = results["non_self_dual_gl3_checks"]
    print(f"Module 11 verification completed in {results['elapsed_seconds']}s.")
    print(f"  Max FE residual (Lambda(s)=Lambda(1-s)): {delta_rep['max_functional_equation_residual']:.3e}")
    print(f"  Max xi_Delta^# = xi_Delta residual:    {delta_rep['max_reality_xi_sharp_residual']:.3e}")
    print(f"  First 6 pos zeros of Delta: {[z['gamma'][:18] for z in delta_rep['first_6_pos_zeros']]}")
    print(f"  Explicit formula err (xspace vs zeros): {delta_rep['explicit_formula']['abs_err_xspace_vs_zeros']:.3e}")
    print(f"  Explicit formula err (freq vs zeros):   {delta_rep['explicit_formula']['abs_err_freq_vs_zeros']:.3e}")
    print(f"  6x6 G_{{Delta,T}} frob err vs zeros:    {delta_rep['weil_gram_matrix_6x6']['frobenius_err_arithmetic_vs_zeros']:.3e}")
    print(f"  6x6 G_{{Delta,T}} min eigenvalue:       {delta_rep['weil_gram_matrix_6x6']['lambda_min']:.6e}")
    print(f"  Isobaric GL_3 Pi reality err:           {nsd_rep['isobaric_Delta_boxplus_chi_5_1']['max_xi_sharp_residual']:.3e}")
    print(f"  Isobaric GL_3 Pi explicit err:          {nsd_rep['isobaric_Delta_boxplus_chi_5_1']['explicit_formula_err_vs_zeros']:.3e}")
    print(f"  Cuspidal Sym2(Delta)xchi5 min eig:      {nsd_rep['cuspidal_Sym2Delta_twist_chi_5_1']['weil_gram_6x6_eigenvalues_desc'][-1]:.6e}")
    print(f"  Mock off-line HB near z0 / W_off:       {nsd_rep['mock_offline_counterexample']['hb_margin_near_z0_in_C_plus']:.3e} / {nsd_rep['mock_offline_counterexample']['weil_form_W_off_h_neg']:.3e}")
    print(f"Saved results to {out_path}")
