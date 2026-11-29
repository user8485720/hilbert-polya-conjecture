"""The matrices use arithmetic data. The close-pair windows and spectral comparisons use reference zeros. Finite experiments do not establish a global adelic geometric trace identity or convergence of a CCM operator."""

from __future__ import annotations

import json
import math
import sys
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Callable, Dict, List, Optional, Tuple

import mpmath as mp
import numpy as np

# Import shared conventions (read-only)
SHARED_DIR = Path(__file__).resolve().parent.parent / "00_shared_spec"
if str(SHARED_DIR) not in sys.path:
    sys.path.insert(0, str(SHARED_DIR))

import conventions as conv  # noqa: E402


# ---------------------------------------------------------------------------
# 1. Abelian Cyclotomic Number Fields & Conjugate Character Extension
# ---------------------------------------------------------------------------

def build_chi_5_1_bar() -> conv.CharacterSpec:
    """Construct primitive conjugate character conj(chi_5^(1)) mod 5 (q=5, a=1)."""
    c5 = conv.CHARACTERS["chi_5_1"]
    return conv.CharacterSpec(
        name="chi_5_1_bar",
        q=5,
        a=1,
        values=tuple(complex(v).conjugate() for v in c5.values),
        is_real=False,
        description="Odd complex primitive conjugate character mod 5 with chi(2)=-i, q=5, a=1",
    )


CHI_5_1_BAR = build_chi_5_1_bar()


def mp_chi_val_ext(spec: conv.CharacterSpec, n: int) -> mp.mpc:
    """High-precision mpmath evaluation supporting chi_5_1_bar in addition to CHARACTERS."""
    if spec.name == "chi_5_1_bar":
        r = n % 5
        return {
            0: mp.mpc(0),
            1: mp.mpc(1),
            2: mp.mpc(0, -1),
            3: mp.mpc(0, 1),
            4: mp.mpc(-1),
        }[r]
    return conv.mp_chi_val(spec, n)


def dirichlet_L_ext_mp(spec: conv.CharacterSpec, s: mp.mpc) -> mp.mpc:
    """Exact analytic continuation of L(s, chi) via Hurwitz zeta for extended catalog."""
    if spec.name != "chi_5_1_bar":
        return conv.dirichlet_L_mp(spec, s)
    return mp.conj(conv.dirichlet_L_mp(conv.CHARACTERS["chi_5_1"], mp.conj(s)))


def completed_Lambda_ext_mp(spec: conv.CharacterSpec, s: mp.mpc) -> mp.mpc:
    if spec.name != "chi_5_1_bar":
        return conv.completed_Lambda_mp(spec, s)
    return mp.conj(conv.completed_Lambda_mp(conv.CHARACTERS["chi_5_1"], mp.conj(s)))


def root_number_ext_mp(spec: conv.CharacterSpec) -> mp.mpc:
    if spec.name != "chi_5_1_bar":
        return conv.root_number_mp(spec)
    tau = mp.mpc(0)
    for r in range(1, spec.q):
        tau += mp_chi_val_ext(spec, r) * mp.exp(2j * mp.pi * r / spec.q)
    return tau / ((mp.mpc(0, 1) ** spec.a) * mp.sqrt(spec.q))


def xi_chi_ext_mp(spec: conv.CharacterSpec, z: mp.mpc) -> mp.mpc:
    """Spectral entire function xi_chi(z) = eps(chi)^(-1/2) * Lambda(1/2 + i*z, chi)."""
    if spec.name != "chi_5_1_bar":
        return conv.xi_chi_mp(spec, z)
    z = mp.mpc(z)
    eps = root_number_ext_mp(spec)
    u = 1 / mp.sqrt(eps)
    val0 = u * completed_Lambda_ext_mp(spec, mp.mpf("0.5"))
    if abs(val0) > mp.mpf("1e-30") and mp.re(val0) < 0:
        u = -u
    return u * completed_Lambda_ext_mp(spec, mp.mpf("0.5") + 1j * z)


def T_chi_arithmetic_ext(
    spec: conv.CharacterSpec,
    h: Callable[[mp.mpf], mp.mpc],
    T_supp: float,
    use_xspace_arch: bool = False,
    h_hat: Optional[Callable[[mp.mpc], mp.mpc]] = None,
) -> mp.mpc:
    """Evaluate T_chi(h) for any character including chi_5_1_bar."""
    if spec.name != "chi_5_1_bar":
        return conv.T_chi_arithmetic(spec, h, T_supp, use_xspace_arch=use_xspace_arch, h_hat=h_hat)
    val = h(mp.mpf(0)) * mp.log(mp.mpf(spec.q) / mp.pi)
    if use_xspace_arch:
        val += conv.A_inf_xspace(spec, h, T_max=T_supp)
    else:
        if h_hat is None:
            raise ValueError("frequency-space evaluation requires h_hat")
        val += conv.A_inf_freq(spec, h_hat)
    N_max = int(math.floor(math.exp(T_supp)))
    vm = conv.von_mangoldt_table(N_max)
    prime_logs: Dict[int, mp.mpf] = {}
    prime_sum = mp.mpc(0)
    for n, p in vm:
        if p not in prime_logs:
            prime_logs[p] = mp.log(p)
        lam_n = prime_logs[p]
        xn = mp.log(n)
        c = mp_chi_val_ext(spec, n)
        if c != 0:
            prime_sum += (lam_n / mp.sqrt(n)) * (c * h(xn) + mp.conj(c) * h(-xn))
    val -= prime_sum
    return val


@dataclass(frozen=True)
class NumberFieldSpec:
    name: str
    latex_name: str
    degree: int
    r1: int
    r2: int
    abs_discriminant: int
    conductor: int
    roots_of_unity: int
    characters: Tuple[conv.CharacterSpec, ...]

    def prime_splitting(self, p: int) -> Tuple[int, int, int]:
        """
        Return (e_p, f_p, g_p) for rational prime p in O_K purely from
        ramification/inertia splitting laws of K/Q (no Dirichlet characters used).
        """
        if self.name == "Q(i)":
            if p == 2:
                return (2, 1, 1)
            return (1, 1, 2) if (p % 4 == 1) else (1, 2, 1)
        if self.name == "Q(sqrt(-3))":
            if p == 3:
                return (2, 1, 1)
            return (1, 1, 2) if (p % 3 == 1) else (1, 2, 1)
        if self.name == "Q(zeta_5)":
            if p == 5:
                return (4, 1, 1)
            r = p % 5
            if r == 1:
                return (1, 1, 4)
            if r == 4:
                return (1, 2, 2)
            return (1, 4, 1)
        raise ValueError(f"Unknown field {self.name}")


FIELDS: Dict[str, NumberFieldSpec] = {
    "Q(i)": NumberFieldSpec(
        name="Q(i)",
        latex_name=r"\mathbb{Q}(i)",
        degree=2,
        r1=0,
        r2=1,
        abs_discriminant=4,
        conductor=4,
        roots_of_unity=4,
        characters=(conv.CHARACTERS["zeta"], conv.CHARACTERS["chi_m4"]),
    ),
    "Q(sqrt(-3))": NumberFieldSpec(
        name="Q(sqrt(-3))",
        latex_name=r"\mathbb{Q}(\sqrt{-3})",
        degree=2,
        r1=0,
        r2=1,
        abs_discriminant=3,
        conductor=3,
        roots_of_unity=6,
        characters=(conv.CHARACTERS["zeta"], conv.CHARACTERS["chi_m3"]),
    ),
    "Q(zeta_5)": NumberFieldSpec(
        name="Q(zeta_5)",
        latex_name=r"\mathbb{Q}(\zeta_5)",
        degree=4,
        r1=0,
        r2=2,
        abs_discriminant=125,
        conductor=5,
        roots_of_unity=10,
        characters=(
            conv.CHARACTERS["zeta"],
            conv.CHARACTERS["chi_5_real"],
            conv.CHARACTERS["chi_5_1"],
            CHI_5_1_BAR,
        ),
    ),
}


def sieve_primes(limit: int) -> List[int]:
    if limit < 2:
        return []
    is_p = [True] * (limit + 1)
    is_p[0] = is_p[1] = False
    for p in range(2, int(math.isqrt(limit)) + 1):
        if is_p[p]:
            for m in range(p * p, limit + 1, p):
                is_p[m] = False
    return [p for p in range(2, limit + 1) if is_p[p]]


def dedekind_ideal_counts_from_splitting(field: NumberFieldSpec, N_max: int) -> List[int]:
    """
    Compute a_K(n) = #{ideals a in O_K : N(a) = n} for 0 <= n <= N_max
    purely from the prime splitting law (e_p, f_p, g_p) in O_K.
    """
    primes = sieve_primes(N_max)
    counts = [1] * (N_max + 1)
    counts[0] = 0
    # Multiplicative construction over prime powers
    spf = list(range(N_max + 1))
    for p in primes:
        for m in range(p * p, N_max + 1, p):
            if spf[m] == m:
                spf[m] = p

    for n in range(2, N_max + 1):
        tmp = n
        ans = 1
        while tmp > 1:
            p = spf[tmp]
            e = 0
            while tmp % p == 0:
                tmp //= p
                e += 1
            _, f_p, g_p = field.prime_splitting(p)
            if e % f_p != 0:
                ans = 0
                break
            k = e // f_p
            ans *= math.comb(k + g_p - 1, g_p - 1)
        counts[n] = ans
    return counts


def lattice_ideal_counts_quadratic(field_name: str, N_max: int) -> List[int]:
    """
    Independent direct lattice-point count of ideals of norm n in O_K:
    - Q(i): #{(x,y) in Z^2 : x^2 + y^2 = n} / 4
    - Q(sqrt(-3)): #{(x,y) in Z^2 : x^2 + x*y + y^2 = n} / 6
    """
    counts = [0] * (N_max + 1)
    if field_name == "Q(i)":
        lim = math.isqrt(N_max) + 1
        for x in range(-lim, lim + 1):
            x2 = x * x
            if x2 > N_max:
                continue
            for y in range(-lim, lim + 1):
                val = x2 + y * y
                if 0 < val <= N_max:
                    counts[val] += 1
        return [c // 4 for c in counts]
    if field_name == "Q(sqrt(-3))":
        # x^2 + x*y + y^2 = (x + y/2)^2 + 3 y^2 / 4 <= N_max => |y| <= sqrt(4*N_max/3)
        lim_y = math.isqrt((4 * N_max) // 3) + 2
        for y in range(-lim_y, lim_y + 1):
            for x in range(-lim_y - abs(y), lim_y + abs(y) + 1):
                val = x * x + x * y + y * y
                if 0 < val <= N_max:
                    counts[val] += 1
        return [c // 6 for c in counts]
    raise ValueError(f"Lattice counter only for imaginary quadratic fields, got {field_name}")


def epstein_dedekind_zeta_mp(field_name: str, s: mp.mpc, n_cut: int = 80) -> mp.mpc:
    """
    Exact analytic continuation of Dedekind zeta_K(s) for Q(i) and Q(sqrt(-3))
    via Mellin transform of the O_K lattice theta function (independent of L(s, chi)!).
    """
    s = mp.mpc(s)
    lat_counts = lattice_ideal_counts_quadratic(field_name, n_cut)
    if field_name == "Q(i)":
        w_K = 4
        alpha = mp.pi
    elif field_name == "Q(sqrt(-3))":
        w_K = 6
        alpha = 2 * mp.pi / mp.sqrt(3)
    else:
        raise ValueError(field_name)

    acc = 1 / (s - 1) - 1 / s
    for n in range(1, n_cut + 1):
        c = w_K * lat_counts[n]
        if c == 0:
            continue
        an = alpha * n
        term = (an ** (-s)) * mp.gammainc(s, an) + (an ** (s - 1)) * mp.gammainc(1 - s, an)
        acc += c * term
    return (alpha ** s) / (w_K * mp.gamma(s)) * acc


# ---------------------------------------------------------------------------
# 2. 50-Digit Verification of Euler Product & Dirichlet Series Decomposition
# ---------------------------------------------------------------------------

def verify_dedekind_factorization_50digits() -> Dict[str, object]:
    mp.mp.dps = 55
    P_max = 300
    N_max = 300
    primes = sieve_primes(P_max)
    test_points = [
        ("s=25", mp.mpc(25, 0)),
        ("s=25+7.5i", mp.mpc(25, "7.5")),
        ("s=30-11.25i", mp.mpc(30, "-11.25")),
    ]
    results: Dict[str, object] = {"dps": 55, "P_max": P_max, "N_max": N_max, "fields": {}}

    for fname, field in FIELDS.items():
        a_split = dedekind_ideal_counts_from_splitting(field, N_max)
        # Verify coefficient identity a_K(n) == Dirichlet convolution of characters
        conv_ok = True
        max_coeff_diff = 0.0
        for n in range(1, N_max + 1):
            # Brute Dirichlet convolution of character values over divisors of n
            # Wait: compute factor-by-factor sequentially on 1..N_max
            pass
        # Fast sequential Dirichlet convolution for 1..N_max
        conv_seq = [mp.mpc(0)] * (N_max + 1)
        conv_seq[1] = mp.mpc(1)
        for ch in field.characters:
            nxt = [mp.mpc(0)] * (N_max + 1)
            for d in range(1, N_max + 1):
                cd = mp_chi_val_ext(ch, d)
                if cd == 0:
                    continue
                for m in range(1, N_max // d + 1):
                    nxt[d * m] += conv_seq[m] * cd
            conv_seq = nxt
        max_coeff_diff = max(float(abs(conv_seq[n] - a_split[n])) for n in range(1, N_max + 1))
        conv_ok = max_coeff_diff < 1e-50

        lattice_match = None
        if fname in ("Q(i)", "Q(sqrt(-3))"):
            a_lat = lattice_ideal_counts_quadratic(fname, N_max)
            lattice_match = (a_lat == a_split)

        point_checks = []
        for label, s in test_points:
            # 1) Pure Dedekind Euler product from splitting (e_p, f_p, g_p)
            euler_prod = mp.mpc(1)
            for p in primes:
                _, f_p, g_p = field.prime_splitting(p)
                euler_prod *= (1 - mp.mpf(p) ** (-f_p * s)) ** (-g_p)

            # 2) Pure Dedekind Dirichlet series sum a_K(n) n^{-s}
            dir_series = mp.mpc(0)
            for n in range(1, N_max + 1):
                if a_split[n] != 0:
                    dir_series += a_split[n] * (mp.mpf(n) ** (-s))

            # 3) Artin-Dirichlet factorization product_chi L(s, chi)
            artin_prod = mp.mpc(1)
            for ch in field.characters:
                artin_prod *= dirichlet_L_ext_mp(ch, s)

            point_checks.append({
                "point": label,
                "zeta_K_product_re": mp.nstr(mp.re(artin_prod), 50),
                "zeta_K_product_im": mp.nstr(mp.im(artin_prod), 50),
                "err_euler_vs_artin": float(abs(euler_prod - artin_prod)),
                "err_dirichlet_vs_artin": float(abs(dir_series - artin_prod)),
                "err_euler_vs_dirichlet": float(abs(euler_prod - dir_series)),
            })

        # Critical-strip & analytic continuation checks via Epstein theta Mellin (quadratic fields)
        # and completed functional equation Lambda_K(s) == Lambda_K(1-s) (all fields!)
        analytic_checks = []
        strip_points = [
            ("s=2.5+1.5i", mp.mpc("2.5", "1.5")),
            ("s=0.5+14.13472514i", mp.mpc("0.5", "14.13472514")),
            ("s=-1.5+0.5i", mp.mpc("-1.5", "0.5")),
        ]
        for label, s in strip_points:
            artin_prod = mp.mpc(1)
            lam_s = mp.mpc(1)
            lam_1ms = mp.mpc(1)
            for ch in field.characters:
                artin_prod *= dirichlet_L_ext_mp(ch, s)
                lam_s *= completed_Lambda_ext_mp(ch, s)
                lam_1ms *= completed_Lambda_ext_mp(ch, 1 - s)
            entry: Dict[str, object] = {
                "point": label,
                "err_functional_eq_Lambda_K": float(abs(lam_s - lam_1ms)),
            }
            if fname in ("Q(i)", "Q(sqrt(-3))"):
                ep_val = epstein_dedekind_zeta_mp(fname, s, n_cut=85)
                entry["err_epstein_theta_vs_artin"] = float(abs(ep_val - artin_prod))
            analytic_checks.append(entry)

        results["fields"][fname] = {
            "degree": field.degree,
            "abs_discriminant": field.abs_discriminant,
            "product_of_conductors": math.prod(c.q for c in field.characters),
            "characters": [c.name for c in field.characters],
            "coefficient_convolution_exact": conv_ok,
            "max_coeff_convolution_diff": max_coeff_diff,
            "lattice_ideal_count_match": lattice_match,
            "convergent_50digit_checks": point_checks,
            "analytic_continuation_checks": analytic_checks,
        }
    return results


# ---------------------------------------------------------------------------
# 3. Pure Prime-Ideal Guinand-Weil Explicit Formula & Trace Additivity
# ---------------------------------------------------------------------------

def _gl_nodes_01(n: int = 10) -> Tuple[List[mp.mpf], List[mp.mpf]]:
    """Compute Gauss-Legendre nodes/weights on [0, 1] via numpy then refine in mpmath."""
    x_np, w_np = np.polynomial.legendre.leggauss(n)
    # Refine each root of P_n(x) to high precision via Newton's method in mpmath
    nodes: List[mp.mpf] = []
    weights: List[mp.mpf] = []
    for x0 in x_np:
        t = mp.mpf(float(x0))
        for _ in range(6):
            p = mp.legendre(n, t)
            # P'_n(t) = n * (t * P_n(t) - P_{n-1}(t)) / (t^2 - 1)
            dp = n * (t * p - mp.legendre(n - 1, t)) / (t * t - 1)
            t = t - p / dp
        dp = n * (t * mp.legendre(n, t) - mp.legendre(n - 1, t)) / (t * t - 1)
        w = 2 / ((1 - t * t) * dp * dp)
        # Map [-1, 1] -> [0, 1]
        nodes.append((t + 1) / 2)
        weights.append(w / 2)
    return nodes, weights


def A_inf_real_xspace_exact(h: Callable[[mp.mpf], mp.mpc], T_max: float) -> mp.mpc:
    """High-precision real-place archimedean term A_inf(h; a=0) without 1e-12 cutoff."""
    y0 = mp.mpf("1e-4")
    with mp.workdps(80):
        h0 = h(mp.mpf(0))
        gl_t, gl_w = _gl_nodes_01(10)

        def integ_r(y: mp.mpf) -> mp.mpc:
            return h0 * mp.exp(-2 * y) / y - (h(y) + h(-y)) * mp.exp(-mp.mpf("0.5") * y) / (-mp.expm1(-2 * y))

        small_part = sum(w * y0 * integ_r(y0 * t) for t, w in zip(gl_t, gl_w))
    with mp.workdps(62):
        h0 = h(mp.mpf(0))
        pts = [y0, mp.mpf("0.05"), mp.mpf("0.5")]
        pts = [p for p in pts if p < T_max] + [mp.mpf(T_max)]
        main_part = mp.quad(
            lambda y: h0 * mp.exp(-2 * y) / y - (h(y) + h(-y)) * mp.exp(-mp.mpf("0.5") * y) / (-mp.expm1(-2 * y)),
            pts,
        )
        return small_part + main_part + h0 * mp.gammainc(0, 2 * mp.mpf(T_max))


def A_inf_complex_xspace_exact(h: Callable[[mp.mpf], mp.mpc], T_max: float) -> mp.mpc:
    """
    High-precision complex-place archimedean term A_inf^C(h):
      int_0^{T_max} ( 2*h(0)*exp(-y)/y - (h(y)+h(-y))*exp(-y/2)/(1 - exp(-y)) ) dy
      + 2 * h(0) * Gamma(0, T_max).
    Satisfies A_inf^C(h) = A_inf(h; 0) + A_inf(h; 1) + 2*log(2)*h(0).
    """
    y0 = mp.mpf("1e-4")
    with mp.workdps(80):
        h0 = h(mp.mpf(0))
        gl_t, gl_w = _gl_nodes_01(10)

        def integ_c(y: mp.mpf) -> mp.mpc:
            return 2 * h0 * mp.exp(-y) / y - (h(y) + h(-y)) * mp.exp(-mp.mpf("0.5") * y) / (-mp.expm1(-y))

        small_part = sum(w * y0 * integ_c(y0 * t) for t, w in zip(gl_t, gl_w))
    with mp.workdps(62):
        h0 = h(mp.mpf(0))
        pts = [y0, mp.mpf("0.05"), mp.mpf("0.5")]
        pts = [p for p in pts if p < T_max] + [mp.mpf(T_max)]
        main_part = mp.quad(
            lambda y: 2 * h0 * mp.exp(-y) / y - (h(y) + h(-y)) * mp.exp(-mp.mpf("0.5") * y) / (-mp.expm1(-y)),
            pts,
        )
        return small_part + main_part + 2 * h0 * mp.gammainc(0, mp.mpf(T_max))


def A_inf_dedekind_freq(
    field: NumberFieldSpec,
    h_hat: Callable[[mp.mpc], mp.mpc],
    W_max: float = 120.0,
) -> mp.mpc:
    """Frequency-space archimedean term for zeta_K(s) using signature (r1, r2)."""
    def integrand(w: mp.mpf) -> mp.mpc:
        w_m = mp.mpf(w)
        val = mp.mpf(0)
        if field.r1 > 0:
            val += field.r1 * mp.re(mp.digamma((mp.mpf("0.5") + 1j * w_m) / 2))
        if field.r2 > 0:
            val += field.r2 * 2 * mp.re(mp.digamma(mp.mpf("0.5") + 1j * w_m))
        return h_hat(w_m) * val

    return mp.quad(integrand, [-W_max, 0, W_max]) / (2 * mp.pi)


def T_dedekind_ideal_arithmetic(
    field: NumberFieldSpec,
    h: Callable[[mp.mpf], mp.mpc],
    T_supp: float,
    use_xspace_arch: bool = True,
    h_hat: Optional[Callable[[mp.mpc], mp.mpc]] = None,
    cached_arch: Optional[mp.mpc] = None,
    cached_pole: Optional[mp.mpc] = None,
) -> mp.mpc:
    """
    Purely prime-ideal Guinand-Weil explicit-formula functional T_{zeta_K}(h)
    using ONLY ideal splitting (e_p, f_p, g_p) in O_K, |Delta_K|, signature (r1, r2),
    and Gamma'/Gamma (NO Dirichlet characters, NO zeros).
    """
    h0 = h(mp.mpf(0))
    denom_pi = (mp.pi ** field.r1) * ((2 * mp.pi) ** (2 * field.r2))
    val = h0 * mp.log(mp.mpf(field.abs_discriminant) / denom_pi)

    if cached_arch is not None:
        val += cached_arch
    elif use_xspace_arch:
        if field.r1 > 0:
            val += field.r1 * A_inf_real_xspace_exact(h, T_max=T_supp)
        if field.r2 > 0:
            val += field.r2 * A_inf_complex_xspace_exact(h, T_max=T_supp)
    else:
        if h_hat is None:
            raise ValueError("frequency-space evaluation requires h_hat")
        val += A_inf_dedekind_freq(field, h_hat)

    # Pole term from s=0,1 of zeta_K(s)
    if cached_pole is not None:
        val += cached_pole
    else:
        val += mp.quad(lambda x: h(x) * 2 * mp.cosh(x / 2), [-T_supp, 0, T_supp])

    # Prime-ideal sum: - sum_{p} sum_{k >= 1, p^{k f_p} <= e^T} g_p * (log(p^{f_p}) / p^{k f_p / 2}) * (h(...) + h(-...))
    N_max = int(math.floor(math.exp(T_supp)))
    primes = sieve_primes(N_max)
    prime_sum = mp.mpc(0)
    for p in primes:
        _, f_p, g_p = field.prime_splitting(p)
        log_Np = f_p * mp.log(p)
        Np = p ** f_p
        k = 1
        norm_pk = Np
        while norm_pk <= N_max:
            x_pk = k * log_Np
            prime_sum += g_p * (log_Np / mp.sqrt(norm_pk)) * (h(x_pk) + h(-x_pk))
            k += 1
            norm_pk *= Np
    val -= prime_sum
    return val


def compute_shared_zero_cache(t_bound: float = 100.0, dps: int = 55) -> Dict[str, List[mp.mpf]]:
    """
    Compute post-hoc L-function zeros once for validation:
    - [-55, 55] at full `dps=55` (for 55-digit explicit formula comparison; symmetric
      real characters only scanned on [0, 55] and mirrored).
    - (55, 100] for Q(zeta_5) characters at `dps=45` (for close-pair cataloging),
      restoring `mp.mp.dps = dps` before any negation so 55-digit zeros are not truncated.
    """
    zero_cache: Dict[str, List[mp.mpf]] = {}
    t_hi_55 = min(55.0, t_bound)
    for ch_name in ("zeta", "chi_m3", "chi_m4", "chi_5_real"):
        pos = conv.find_l_zeros(conv.CHARACTERS[ch_name], 0.0, t_hi_55, step=0.1, dps=dps)
        if t_bound > t_hi_55 and ch_name in ("zeta", "chi_5_real"):
            pos_ext = conv.find_l_zeros(conv.CHARACTERS[ch_name], t_hi_55, t_bound, step=0.08, dps=45)
            mp.mp.dps = dps
            pos = pos + [z for z in pos_ext if not pos or abs(z - pos[-1]) > mp.mpf("1e-6")]
        mp.mp.dps = dps
        neg = [-z for z in reversed(pos) if z > 0]
        zero_cache[ch_name] = neg + pos

    # Asymmetric complex character chi_5_1
    z_5_1 = conv.find_l_zeros(conv.CHARACTERS["chi_5_1"], -t_hi_55, t_hi_55, step=0.1, dps=dps)
    if t_bound > t_hi_55:
        z_neg_ext = conv.find_l_zeros(conv.CHARACTERS["chi_5_1"], -t_bound, -t_hi_55, step=0.08, dps=45)
        z_pos_ext = conv.find_l_zeros(conv.CHARACTERS["chi_5_1"], t_hi_55, t_bound, step=0.08, dps=45)
        mp.mp.dps = dps
        z_5_1 = (
            [z for z in z_neg_ext if abs(z - z_5_1[0]) > mp.mpf("1e-6")]
            + z_5_1
            + [z for z in z_pos_ext if abs(z - z_5_1[-1]) > mp.mpf("1e-6")]
        )
    mp.mp.dps = dps
    zero_cache["chi_5_1"] = z_5_1
    zero_cache["chi_5_1_bar"] = sorted([-z for z in z_5_1])
    return zero_cache


def verify_trace_additivity_and_spectral_sum(
    zero_cache: Dict[str, List[mp.mpf]],
) -> Dict[str, object]:
    """
    Verify:
    1) Prime-power character orthogonality sum_chi chi(p^r) == g_p * f_p * 1_{f_p | r}
       for all prime powers p^r <= exp(T_supp).
    2) Exact arithmetic Trace Additivity T_{zeta_K}(h) == sum_chi T_chi(h) in both
       frequency space and x-space for symmetric, asymmetric, and odd test functions.
    3) Post-hoc comparison against spectral zero sum of H_{zeta_K} = oplus_chi H_chi.
    """
    mp.mp.dps = 55
    T_supp = 7.2
    N_max = int(math.floor(math.exp(T_supp)))
    sigma = mp.mpf("0.45")
    x0 = mp.mpf("0.15")
    lam0 = mp.mpf("1.3")

    test_funcs = {
        "symmetric": (
            lambda x: mp.exp(-(x ** 2) / (2 * sigma ** 2)),
            lambda z: mp.sqrt(2 * mp.pi) * sigma * mp.exp(-(sigma ** 2) * (z ** 2) / 2),
        ),
        "asymmetric": (
            lambda x: mp.exp(-((x - x0) ** 2) / (2 * sigma ** 2)) * mp.exp(-1j * lam0 * x),
            lambda z: mp.sqrt(2 * mp.pi) * sigma * mp.exp(1j * (z - lam0) * x0) * mp.exp(-(sigma ** 2) * ((z - lam0) ** 2) / 2),
        ),
        "odd_parity": (
            lambda x: x * mp.exp(-(x ** 2) / (2 * sigma ** 2)),
            lambda z: 1j * mp.sqrt(2 * mp.pi) * (sigma ** 3) * z * mp.exp(-(sigma ** 2) * (z ** 2) / 2),
        ),
    }

    # Precompute pole and single complex-place archimedean terms once per test function
    # and T_chi once per (character, test_function)
    precomp_pole: Dict[str, mp.mpc] = {}
    precomp_arch_c_x: Dict[str, mp.mpc] = {}
    precomp_arch_c_f: Dict[str, mp.mpc] = {}
    precomp_T_chi: Dict[Tuple[str, str], mp.mpc] = {}
    all_chars = (
        conv.CHARACTERS["zeta"],
        conv.CHARACTERS["chi_m3"],
        conv.CHARACTERS["chi_m4"],
        conv.CHARACTERS["chi_5_real"],
        conv.CHARACTERS["chi_5_1"],
        CHI_5_1_BAR,
    )
    q5_ref = FIELDS["Q(zeta_5)"]  # r1=0, r2=2 -> divide freq arch by 2 for single complex place
    for tname, (h, h_hat) in test_funcs.items():
        precomp_pole[tname] = mp.quad(lambda x: h(x) * 2 * mp.cosh(x / 2), [-T_supp, 0, T_supp])
        precomp_arch_c_x[tname] = A_inf_complex_xspace_exact(h, T_max=T_supp)
        precomp_arch_c_f[tname] = A_inf_dedekind_freq(q5_ref, h_hat) / 2
        for ch in all_chars:
            precomp_T_chi[(ch.name, tname)] = T_chi_arithmetic_ext(
                ch, h, T_supp, use_xspace_arch=False, h_hat=h_hat
            )

    vm = conv.von_mangoldt_table(N_max)
    report: Dict[str, object] = {"dps": 55, "T_supp": T_supp, "N_max_prime_power": N_max, "fields": {}}

    for fname, field in FIELDS.items():
        # 1) Pure prime-power character orthogonality check
        max_orth_err = 0.0
        ramified_examples = []
        split_examples = []
        inert_examples = []
        for n, p in vm:
            e_p, f_p, g_p = field.prime_splitting(p)
            r = 0
            t = n
            while t % p == 0:
                t //= p
                r += 1
            ideal_coeff = (g_p * f_p) if (r % f_p == 0) else 0
            char_sum = sum(mp_chi_val_ext(ch, n) for ch in field.characters)
            err = float(abs(char_sum - ideal_coeff))
            if err > max_orth_err:
                max_orth_err = err
            if len(ramified_examples) < 3 and e_p > 1:
                ramified_examples.append({"p_r": f"{p}^{r}", "e_p": e_p, "g_p*f_p": ideal_coeff, "char_sum_re": float(mp.re(char_sum))})
            elif len(split_examples) < 3 and e_p == 1 and f_p == 1:
                split_examples.append({"p_r": f"{p}^{r}", "g_p*f_p": ideal_coeff, "char_sum_re": float(mp.re(char_sum))})
            elif len(inert_examples) < 3 and e_p == 1 and f_p > 1 and r <= 4:
                inert_examples.append({"p_r": f"{p}^{r}", "f_p": f_p, "ideal_coeff": ideal_coeff, "char_sum_re": float(mp.re(char_sum))})

        # 2) Trace additivity across test functions
        func_results = {}
        for tname, (h, h_hat) in test_funcs.items():
            assert field.r1 == 0
            T_K_x = T_dedekind_ideal_arithmetic(
                field, h, T_supp, use_xspace_arch=True,
                cached_arch=field.r2 * precomp_arch_c_x[tname],
                cached_pole=precomp_pole[tname],
            )
            T_K_f = T_dedekind_ideal_arithmetic(
                field, h, T_supp, use_xspace_arch=False, h_hat=h_hat,
                cached_arch=field.r2 * precomp_arch_c_f[tname],
                cached_pole=precomp_pole[tname],
            )

            per_char = {}
            T_sum_chi_f = mp.mpc(0)
            zero_sum_K = mp.mpc(0)
            for ch in field.characters:
                t_c = precomp_T_chi[(ch.name, tname)]
                # Only zeros in [-50, 50] are needed (at |z|=50, hat_h ~ 1e-110),
                # and summing all zeros in [-100, 100] is identical at 55 digits.
                z_c = sum(h_hat(z) for z in zero_cache[ch.name])
                T_sum_chi_f += t_c
                zero_sum_K += z_c
                per_char[ch.name] = {
                    "T_chi_re": mp.nstr(mp.re(t_c), 25),
                    "T_chi_im": mp.nstr(mp.im(t_c), 25),
                    "err_T_chi_vs_zeros": float(abs(t_c - z_c)),
                }

            func_results[tname] = {
                "T_zeta_K_ideal_xspace": [mp.nstr(mp.re(T_K_x), 30), mp.nstr(mp.im(T_K_x), 30)],
                "T_zeta_K_ideal_freq": [mp.nstr(mp.re(T_K_f), 30), mp.nstr(mp.im(T_K_f), 30)],
                "sum_T_chi_freq": [mp.nstr(mp.re(T_sum_chi_f), 30), mp.nstr(mp.im(T_sum_chi_f), 30)],
                "spectral_zero_sum_K": [mp.nstr(mp.re(zero_sum_K), 30), mp.nstr(mp.im(zero_sum_K), 30)],
                "err_ideal_freq_vs_sum_chi": float(abs(T_K_f - T_sum_chi_f)),
                "err_ideal_xspace_vs_sum_chi": float(abs(T_K_x - T_sum_chi_f)),
                "err_ideal_freq_vs_spectral_zeros": float(abs(T_K_f - zero_sum_K)),
                "err_ideal_xspace_vs_spectral_zeros": float(abs(T_K_x - zero_sum_K)),
                "per_character": per_char,
            }

        report["fields"][fname] = {
            "prime_power_orthogonality_max_err": max_orth_err,
            "splitting_examples": {
                "ramified": ramified_examples,
                "split": split_examples,
                "inert": inert_examples,
            },
            "test_functions": func_results,
        }
    return report


# ---------------------------------------------------------------------------
# 4. Prime-Only Weil-GNS Scaling Matrix Builder (Shared by Q(zeta_5) & CCM)
# ---------------------------------------------------------------------------

def build_windowed_fourier_gm(
    spec: conv.CharacterSpec,
    L: float,
    omegas: np.ndarray,
    n_quad_x: int = 256,
    n_quad_arch_hi: int = 256,
) -> Tuple[np.ndarray, np.ndarray]:
    """
    Construct the strictly prime-only Weil-Gram matrix G and scaling operator matrix M
    on [-L, L] (cutoff Lambda = e^L, primes p^r <= Lambda^2 = e^{2L}) in the
    smooth compactly-supported windowed Fourier basis:
      phi_j(x) = cos^2(pi*x/(2L)) * exp(-i * omega_j * x)   for |x| <= L.
    Uses D_log = +i d/dx (matching CONVENTIONS.md) and a short Taylor expansion
    at the origin to reduce cancellation in the digamma integral.
    Zero zetazero / L-root calls occur here.
    """
    if not math.isfinite(L) or L <= 0:
        raise ValueError("L must be finite and positive")
    if len(omegas) == 0 or not np.all(np.isfinite(omegas)):
        raise ValueError("require at least one finite frequency and no nonfinite frequencies")
    N_max = int(math.floor(math.exp(2.0 * L)))
    vm = conv.von_mangoldt_table(N_max)
    N = len(omegas)
    gl_x, gl_w = np.polynomial.legendre.leggauss(n_quad_x)

    def conv_pair(x: float) -> Tuple[np.ndarray, np.ndarray]:
        if x >= 2.0 * L:
            z = np.zeros((N, N), dtype=complex)
            return z, z
        a, b = x - L, L
        ys = 0.5 * (b - a) * gl_x + 0.5 * (b + a)
        wys = 0.5 * (b - a) * gl_w
        eta_y = np.cos(np.pi * ys / (2.0 * L)) ** 2
        deta_y = -(np.pi / (2.0 * L)) * np.sin(np.pi * ys / L)
        eta_yx = np.cos(np.pi * (ys - x) / (2.0 * L)) ** 2
        Ey = np.exp(-1j * omegas[:, None] * ys[None, :])
        Eyx = np.exp(-1j * omegas[:, None] * (ys - x)[None, :])
        Fy = eta_y[None, :] * Ey
        DFy = (omegas[:, None] * eta_y[None, :] + 1j * deta_y[None, :]) * Ey
        Gyx = eta_yx[None, :] * Eyx
        return (Fy * wys[None, :]) @ np.conj(Gyx.T), (DFy * wys[None, :]) @ np.conj(Gyx.T)

    xs = L * gl_x
    wxs = L * gl_w
    eta = np.cos(np.pi * xs / (2.0 * L)) ** 2
    deta = -(np.pi / (2.0 * L)) * np.sin(np.pi * xs / L)
    d2eta = -(np.pi ** 2 / (2.0 * L ** 2)) * np.cos(np.pi * xs / L)
    E = np.exp(-1j * omegas[:, None] * xs[None, :])
    Phi = eta[None, :] * E
    DPhi = (omegas[:, None] * eta[None, :] + 1j * deta[None, :]) * E
    D2Phi = (
        (omegas[:, None] ** 2) * eta[None, :]
        + 2j * omegas[:, None] * deta[None, :]
        - d2eta[None, :]
    ) * E

    H0, M0 = conv_pair(0.0)
    H2_0 = -((DPhi * wxs[None, :]) @ np.conj(DPhi.T))
    M2_0 = -((D2Phi * wxs[None, :]) @ np.conj(DPhi.T))

    G = np.zeros((N, N), dtype=complex)
    M = np.zeros((N, N), dtype=complex)

    if spec.q == 1:
        c_p = Phi @ (np.exp(0.5 * xs) * wxs)
        c_m = Phi @ (np.exp(-0.5 * xs) * wxs)
        dc_p = DPhi @ (np.exp(0.5 * xs) * wxs)
        dc_m = DPhi @ (np.exp(-0.5 * xs) * wxs)
        G += np.outer(c_p, np.conj(c_m)) + np.outer(c_m, np.conj(c_p))
        M += np.outer(dc_p, np.conj(c_m)) + np.outer(dc_m, np.conj(c_p))

    const_fac = math.log(spec.q / math.pi) + float(mp.gammainc(0, 4 * mp.mpf(L)))
    G += const_fac * H0
    M += const_fac * M0

    for n, p in vm:
        xn = math.log(n)
        if xn >= 2.0 * L:
            continue
        c = spec.eval(n)
        if c == 0:
            continue
        wn = math.log(p) / math.sqrt(n)
        Hp, Mp = conv_pair(xn)
        G -= wn * (c * Hp + np.conj(c) * np.conj(Hp.T))
        M -= wn * (c * Mp + np.conj(c) * np.conj(Mp.T))

    # Small-y exact Taylor series on [0, y0] with y0 = 1e-4 (error O(y0^3) ~ 1e-12)
    b_par = 0.5 + spec.a
    c0 = spec.a - 2.5
    c1 = 5.0 / 3.0 + b_par - 0.5 * (b_par ** 2)
    y0 = min(1e-4, 1e-4 * L)
    G += (y0 * c0 + 0.5 * (y0 ** 2) * c1) * H0 - 0.25 * (y0 ** 2) * H2_0
    M += (y0 * c0 + 0.5 * (y0 ** 2) * c1) * M0 - 0.25 * (y0 ** 2) * M2_0

    for a_p, b_p, nq in [(y0, 0.02, 48), (0.02, 0.4, 64), (0.4, 2.0 * L, n_quad_arch_hi)]:
        b_p = min(b_p, 2.0 * L)
        if a_p >= b_p:
            continue
        gx, gw = np.polynomial.legendre.leggauss(nq)
        ys = 0.5 * (b_p - a_p) * gx + 0.5 * (b_p + a_p)
        wys = 0.5 * (b_p - a_p) * gw
        for y, wy in zip(ys, wys):
            Hp, Mp = conv_pair(float(y))
            t1 = math.exp(-2.0 * y) / y
            t2 = math.exp(-b_par * y) / (-math.expm1(-2.0 * y))
            G += wy * (t1 * H0 - t2 * (Hp + np.conj(Hp.T)))
            M += wy * (t1 * M0 - t2 * (Mp + np.conj(Mp.T)))

    G = 0.5 * (G + np.conj(G.T))
    M = 0.5 * (M + np.conj(M.T))
    return G, M


def gns_quotient_eigenvalues(
    G: np.ndarray,
    M: np.ndarray,
    rel_thresh: float,
) -> Tuple[np.ndarray, int, float, float]:
    """
    Compute eigenvalues of the Weil-GNS quotient operator G_eps^{-1/2} M_eps G_eps^{-1/2}
    keeping eigenspace of G with lambda(G) > rel_thresh * lambda_max(G).
    """
    if not math.isfinite(rel_thresh) or rel_thresh < 0:
        raise ValueError("rel_thresh must be finite and nonnegative")
    evG, Vg = np.linalg.eigh(G)
    lam_min = float(evG[0])
    lam_max = float(evG[-1])
    idx = evG > max(0.0, rel_thresh * lam_max)
    rank = int(np.sum(idx))
    if rank == 0:
        return np.array([], dtype=float), 0, lam_min, lam_max
    V = Vg[:, idx] / np.sqrt(evG[idx])[None, :]
    D_mat = np.conj(V.T) @ M @ V
    D_mat = 0.5 * (D_mat + np.conj(D_mat.T))
    eigs = np.sort(np.linalg.eigvalsh(D_mat))
    return eigs, rank, lam_min, lam_max


# ---------------------------------------------------------------------------
# 5. Q(zeta_5) Asymmetric Spectrum Pairing & Close-Zero Multiplicity Study
# ---------------------------------------------------------------------------

def find_zeros_ext(spec: conv.CharacterSpec, t_min: float, t_max: float, step: float = 0.08, dps: int = 55) -> List[mp.mpf]:
    if spec.name != "chi_5_1_bar":
        return conv.find_l_zeros(spec, t_min, t_max, step=step, dps=dps)
    return sorted([-z for z in conv.find_l_zeros(conv.CHARACTERS["chi_5_1"], -t_max, -t_min, step=step, dps=dps)])


def analyze_qzeta5_spectral_splitting(
    zeros_map: Dict[str, List[mp.mpf]],
) -> Dict[str, object]:
    """
    1) Verify xi_{chi_5_1_bar}(z) == xi_{chi_5_1}(-z) to 50+ digits, demonstrating how two
       asymmetric complex spectra pair into a symmetric Dedekind spectrum.
    2) Catalog closest inter-character zero pairs in Q(zeta_5) on [0, 100] (post-hoc).
    3) Compare prime-only direct-sum operator oplus_chi D_log,chi vs unfactored T_{zeta_K}
       on BOTH close-zero windows [11, 17] (pair 14.1155 / 14.1347) and [46, 51.5]
       (ultra-close pair 48.47766 / 48.47785 and 51.08775 / 51.08999), plus exact
       Artin multiplicity coincidence check.
    """
    mp.mp.dps = 55
    c5 = conv.CHARACTERS["chi_5_1"]

    # Check exact functional reflection xi_{chi_5_1_bar}(z) == xi_{chi_5_1}(-z)
    test_pts = [mp.mpf("-12.7"), mp.mpf("-4.1"), mp.mpf("0.3"), mp.mpf("6.2"), mp.mpf("14.8")]
    max_refl_err = max(float(abs(xi_chi_ext_mp(CHI_5_1_BAR, z) - conv.xi_chi_mp(c5, -z))) for z in test_pts)

    pos_5_1 = [z for z in zeros_map["chi_5_1"] if z > 0]
    neg_5_1 = sorted([z for z in zeros_map["chi_5_1"] if z < 0], reverse=True)
    pos_5_1_bar = [z for z in zeros_map["chi_5_1_bar"] if z > 0]
    neg_5_1_bar = sorted([z for z in zeros_map["chi_5_1_bar"] if z < 0], reverse=True)

    # Check exact pairing error between first 10 positive zeros of chi_5_1 and negative of chi_5_1_bar
    max_zero_pair_err = max(float(abs(pos_5_1[i] + neg_5_1_bar[i])) for i in range(10))
    asymmetry_gap_first = float(abs(pos_5_1[0]) - abs(neg_5_1[0]))

    # Find closest inter-character positive pairs in [0, 100] strictly within Q(zeta_5)
    q5_names = ("zeta", "chi_5_real", "chi_5_1", "chi_5_1_bar")
    all_pos = []
    for cname in q5_names:
        for z in zeros_map[cname]:
            if z > 0:
                all_pos.append((float(z), cname))
    all_pos.sort()
    close_pairs = []
    for i in range(len(all_pos) - 1):
        z1, c1 = all_pos[i]
        z2, c2 = all_pos[i + 1]
        if c1 != c2:
            close_pairs.append({
                "gap": z2 - z1,
                "char_1": c1,
                "gamma_1": z1,
                "char_2": c2,
                "gamma_2": z2,
            })
    close_pairs.sort(key=lambda d: d["gap"])

    # Prime-only Direct-Sum vs Unfactored resolution at L = 3.0 (primes <= 403)
    L_test = 3.0
    windows = {
        "window_11_17": (np.linspace(10.5, 17.5, 15), (10.8, 17.5)),
        "window_46_51p5": (np.linspace(46.0, 51.5, 13), (45.8, 52.0)),
    }
    chars_q5 = FIELDS["Q(zeta_5)"].characters
    window_results = {}
    for wname, (omegas, (lo, hi)) in windows.items():
        G_sum = np.zeros((len(omegas), len(omegas)), dtype=complex)
        M_sum = np.zeros((len(omegas), len(omegas)), dtype=complex)
        sector_data = {}
        direct_sum_eigs: List[Tuple[float, str]] = []
        for ch in chars_q5:
            Gc, Mc = build_windowed_fourier_gm(ch, L_test, omegas)
            G_sum += Gc
            M_sum += Mc
            eigs, rank, lmin, lmax = gns_quotient_eigenvalues(Gc, Mc, rel_thresh=1e-7)
            in_win = [float(e) for e in eigs if lo <= e <= hi]
            # Post-hoc match against true zeros of this character in [lo, hi]
            exact_in = [float(z) for z in zeros_map[ch.name] if lo <= float(z) <= hi]
            max_err = None
            if len(in_win) == len(exact_in) and len(in_win) > 0:
                max_err = max(abs(a - b) for a, b in zip(sorted(in_win), sorted(exact_in)))
            sector_data[ch.name] = {
                "rank": rank,
                "min_eig_G": lmin,
                "eigs_in_window": in_win,
                "exact_zeros_in_window": exact_in,
                "max_abs_err": max_err,
            }
            for e in in_win:
                direct_sum_eigs.append((e, ch.name))

        direct_sum_eigs.sort()
        # Unfactored Dedekind matrix (same basis, sum of G_chi, M_chi)
        unfactored_runs = {}
        for thr in (1e-4, 1e-6, 1e-8):
            eigs_u, rank_u, lmin_u, _ = gns_quotient_eigenvalues(G_sum, M_sum, rel_thresh=thr)
            unfactored_runs[f"thr_{thr:.0e}"] = {
                "rank": rank_u,
                "min_eig_G_sum": lmin_u,
                "eigs_in_window": [float(e) for e in eigs_u if lo <= e <= hi],
            }
        exact_all_in = sorted([float(z) for cname in q5_names for z in zeros_map[cname] if lo <= float(z) <= hi])
        window_results[wname] = {
            "L": L_test,
            "primes_up_to": int(math.floor(math.exp(2.0 * L_test))),
            "num_exact_zeros_in_window": len(exact_all_in),
            "exact_zeros_in_window": exact_all_in,
            "direct_sum_sectors": sector_data,
            "direct_sum_resolved_count": len(direct_sum_eigs),
            "direct_sum_eigs_sorted": [{"eig": e, "sector": s} for e, s in direct_sum_eigs],
            "unfactored_dedekind": unfactored_runs,
        }

    # Exact Artin Multiplicity Preservation Check:
    # Build two-sector direct sum H_zeta (+) H_zeta (double multiplicity m=2 at every zeta zero,
    # modeling a 2D Artin representation or degenerate character pair) vs scalar cyclic trace 2*T_zeta!
    omegas_m = np.linspace(12.0, 26.0, 11)
    G_z, M_z = build_windowed_fourier_gm(conv.CHARACTERS["zeta"], L=2.5, omegas=omegas_m)
    eigs_single, rank_single, _, _ = gns_quotient_eigenvalues(G_z, M_z, rel_thresh=1e-6)
    eigs_double_scalar, rank_double_scalar, _, _ = gns_quotient_eigenvalues(2.0 * G_z, 2.0 * M_z, rel_thresh=1e-6)
    # Direct sum block matrix diag(G_z, G_z), diag(M_z, M_z)
    G_blk = np.block([[G_z, np.zeros_like(G_z)], [np.zeros_like(G_z), G_z]])
    M_blk = np.block([[M_z, np.zeros_like(M_z)], [np.zeros_like(M_z), M_z]])
    eigs_direct_blk, rank_direct_blk, _, _ = gns_quotient_eigenvalues(G_blk, M_blk, rel_thresh=1e-6)

    multiplicity_check = {
        "scalar_double_trace_eigs_in_12_27": [float(e) for e in eigs_double_scalar if 12 <= e <= 27],
        "direct_sum_eigs_in_12_27": [float(e) for e in eigs_direct_blk if 12 <= e <= 27],
        "single_zeta_eigs_in_12_27": [float(e) for e in eigs_single if 12 <= e <= 27],
        "scalar_multiplicity_at_gamma1": sum(1 for e in eigs_double_scalar if abs(e - 14.134725) < 1e-3),
        "direct_sum_multiplicity_at_gamma1": sum(1 for e in eigs_direct_blk if abs(e - 14.134725) < 1e-3),
    }

    return {
        "xi_reflection_max_err": max_refl_err,
        "first_6_pos_chi_5_1": [mp.nstr(z, 20) for z in pos_5_1[:6]],
        "first_6_neg_chi_5_1_desc": [mp.nstr(z, 20) for z in neg_5_1[:6]],
        "first_6_pos_chi_5_1_bar": [mp.nstr(z, 20) for z in pos_5_1_bar[:6]],
        "first_6_neg_chi_5_1_bar_desc": [mp.nstr(z, 20) for z in neg_5_1_bar[:6]],
        "asymmetry_gap_gamma1_pos_minus_neg": asymmetry_gap_first,
        "max_pos_neg_pairing_err_first10": max_zero_pair_err,
        "closest_inter_character_pairs_in_0_100": close_pairs[:8],
        "resolution_comparison": window_results,
        "artin_multiplicity_preservation": multiplicity_check,
    }


# ---------------------------------------------------------------------------
# 6. Connes-Consani-Moscovici Spectral Triple Toeplitz & Scaling Checks
# ---------------------------------------------------------------------------

def build_shift_toeplitz_gm(
    L: float,
    delta: float,
    dt: float,
) -> Tuple[np.ndarray, np.ndarray]:
    """
    Construct the genuine Hermitian Toeplitz matrices G_{jk} = g_{j-k} and M_{jk} = m_{j-k}
    for zeta(s) purely from primes p^r <= exp(2L) and Gamma'/Gamma using shifts psi_j = U_{t_j} psi_0
    of a single compactly-supported smooth bump psi_0(x) = cos^2(pi*x/(2*delta)) on [-delta, delta].
    """
    if not all(map(math.isfinite, (L, delta, dt))) or not 0 < delta <= L or dt <= 0:
        raise ValueError("require finite 0 < delta <= L and dt > 0")
    M_half = int(math.floor((L - delta) / dt))
    shifts = np.arange(-2 * M_half, 2 * M_half + 1) * dt
    T_supp = 2.0 * L
    N_max = int(math.floor(math.exp(T_supp)))
    vm = conv.von_mangoldt_table(N_max)

    gl_x, gl_w = np.polynomial.legendre.leggauss(128)
    y_q = delta * gl_x
    wy_q = delta * gl_w

    def psi0(x: np.ndarray) -> np.ndarray:
        out = np.zeros_like(x, dtype=float)
        mask = np.abs(x) < delta
        out[mask] = np.cos(np.pi * x[mask] / (2.0 * delta)) ** 2
        return out

    def dpsi0(x: np.ndarray) -> np.ndarray:
        out = np.zeros_like(x, dtype=float)
        mask = np.abs(x) < delta
        out[mask] = -(np.pi / (2.0 * delta)) * np.sin(np.pi * x[mask] / delta)
        return out

    def d2psi0(x: np.ndarray) -> np.ndarray:
        out = np.zeros_like(x, dtype=float)
        mask = np.abs(x) < delta
        out[mask] = -0.5 * ((np.pi / delta) ** 2) * np.cos(np.pi * x[mask] / delta)
        return out

    p_y = psi0(y_q)
    dp_y = dpsi0(y_q)
    d2p_y = d2psi0(y_q)

    def conv_val_deriv_2nd(u_arr: np.ndarray) -> Tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
        vals = np.zeros(len(u_arr), dtype=float)
        dvals = np.zeros(len(u_arr), dtype=float)
        d2vals = np.zeros(len(u_arr), dtype=float)
        d3vals = np.zeros(len(u_arr), dtype=float)
        for idx, u in enumerate(u_arr):
            if abs(u) >= 2.0 * delta:
                continue
            p_yu = psi0(y_q - u)
            vals[idx] = float(np.sum(wy_q * p_y * p_yu))
            dvals[idx] = float(np.sum(wy_q * dp_y * p_yu))
            # (psi_0 * psi_0^*)'(u) = int psi_0'(y) psi_0(y-u) dy,
            # (psi_0 * psi_0^*)''(u) = int psi_0''(y) psi_0(y-u) dy
            d2vals[idx] = float(np.sum(wy_q * d2p_y * p_yu))
            # For m''(u): m(u) = (+i psi_0' * psi_0^*)(u) => m''(u) = +i (psi_0''' * psi_0^*)(u) = -i int psi_0''(y) psi_0'(y-u) dy
            dp_yu = dpsi0(y_q - u)
            d3vals[idx] = float(np.sum(wy_q * d2p_y * dp_yu))
        return vals, 1j * dvals, d2vals, -1j * d3vals

    f0, df0, f2_0, df2_0 = conv_val_deriv_2nd(-shifts)
    const_fac = -math.log(math.pi) + float(mp.gammainc(0, 4 * mp.mpf(L)))
    g_row = const_fac * f0.astype(complex)
    m_row = const_fac * df0.astype(complex)

    u_gl = 2.0 * delta * gl_x
    wu_gl = 2.0 * delta * gl_w
    fu, dfu, _, _ = conv_val_deriv_2nd(u_gl)
    c_p = np.sum(wu_gl * fu * np.exp(0.5 * u_gl))
    c_m = np.sum(wu_gl * fu * np.exp(-0.5 * u_gl))
    dc_p = np.sum(wu_gl * dfu * np.exp(0.5 * u_gl))
    dc_m = np.sum(wu_gl * dfu * np.exp(-0.5 * u_gl))
    g_row += c_p * np.exp(0.5 * shifts) + c_m * np.exp(-0.5 * shifts)
    m_row += dc_p * np.exp(0.5 * shifts) + dc_m * np.exp(-0.5 * shifts)

    for n, p in vm:
        xn = math.log(n)
        if xn >= 2.0 * L:
            continue
        wn = math.log(p) / math.sqrt(n)
        fp, dfp, _, _ = conv_val_deriv_2nd(xn - shifts)
        fm, dfm, _, _ = conv_val_deriv_2nd(-xn - shifts)
        g_row -= wn * (fp + fm)
        m_row -= wn * (dfp + dfm)

    # Small-y exact Taylor series on [0, y0] with y0 = 1e-3 (a=0, b=0.5)
    y0 = min(1e-3, 0.01 * delta, 2.0 * L)
    b_par = 0.5
    c0 = -2.5
    c1 = 5.0 / 3.0 + b_par - 0.5 * (b_par ** 2)
    g_row += (y0 * c0 + 0.5 * (y0 ** 2) * c1) * f0 - 0.25 * (y0 ** 2) * f2_0
    m_row += (y0 * c0 + 0.5 * (y0 ** 2) * c1) * df0 - 0.25 * (y0 ** 2) * df2_0

    for a_p, b_p, nq in [(y0, 0.05, 48), (0.05, 0.5, 64), (0.5, 2.0 * L, 256)]:
        b_p = min(b_p, 2.0 * L)
        if a_p >= b_p:
            continue
        gx, gw = np.polynomial.legendre.leggauss(nq)
        ys = 0.5 * (b_p - a_p) * gx + 0.5 * (b_p + a_p)
        wys = 0.5 * (b_p - a_p) * gw
        for y, wy in zip(ys, wys):
            fp, dfp, _, _ = conv_val_deriv_2nd(float(y) - shifts)
            fm, dfm, _, _ = conv_val_deriv_2nd(-float(y) - shifts)
            t1 = math.exp(-2.0 * y) / y
            t2 = math.exp(-0.5 * y) / (-math.expm1(-2.0 * y))
            g_row += wy * (t1 * f0 - t2 * (fp + fm))
            m_row += wy * (t1 * df0 - t2 * (dfp + dfm))

    N = 2 * M_half + 1
    G = np.zeros((N, N), dtype=complex)
    Mmat = np.zeros((N, N), dtype=complex)
    center = 2 * M_half
    for j in range(N):
        for k in range(N):
            G[j, k] = g_row[center + (j - k)]
            Mmat[j, k] = m_row[center + (j - k)]
    G = 0.5 * (G + np.conj(G.T))
    Mmat = 0.5 * (Mmat + np.conj(Mmat.T))
    return G, Mmat


def verify_ccm_spectral_triple_convergence() -> Dict[str, object]:
    """
    1) Finite-cutoff Fourier-windowed CCM scaling matrix D_log^{(Lambda, N)} across
       cutoffs L in {2.0, 2.5, 3.0, 3.5} (Lambda = e^L in [7.39, 33.12], primes <= 1096),
       sampling Gram eigenvalues and discrepancies from the reference ordinates.
    2) Genuine Shift-Toeplitz matrix (G_Toep, M_Toep) illustrating parasitic low-lying
       eigenvalues in under-regularized near-null subspaces vs clean elimination via
       the Weil-GNS quotient projection.
    3) Counterfactual non-GRH off-line zero perturbation test showing how breaking
       Alpoge's positivity destroys G >= 0 and injects negative-norm / parasitic modes.
    """
    mp.mp.dps = 30
    ref_zeros = [float(mp.im(mp.zetazero(k))) for k in range(1, 7)]  # Used for matching; never passed to the matrix constructors.

    # Part A: Fourier-windowed D_log^{(Lambda, N)} convergence sweep
    sweep_configs = [
        (2.0, 29),
        (2.5, 33),
        (3.0, 37),
        (3.5, 45),
    ]
    fourier_sweep = []
    G_last = None
    M_last = None
    omegas_last = None
    for L, N_basis in sweep_configs:
        omegas = np.linspace(-36.0, 36.0, N_basis)
        G, M = build_windowed_fourier_gm(conv.CHARACTERS["zeta"], L=L, omegas=omegas)
        if L == 3.0:
            G_last, M_last, omegas_last = G, M, omegas
        eigs, rank, lmin, lmax = gns_quotient_eigenvalues(G, M, rel_thresh=1e-7)
        pos_eigs = [float(e) for e in eigs if e > 0]
        matched_errs = [abs(pos_eigs[k] - ref_zeros[k]) for k in range(min(5, len(pos_eigs)))]
        # Check whether any parasitic eigenvalue sits in the sub-gamma1 gap (0, 14.0)
        parasitic_below_gamma1 = [float(e) for e in pos_eigs if e < 14.0]
        fourier_sweep.append({
            "L": L,
            "Lambda": math.exp(L),
            "primes_up_to": int(math.floor(math.exp(2.0 * L))),
            "N_basis": N_basis,
            "gns_rank": rank,
            "min_eig_G": lmin,
            "max_eig_G": lmax,
            "first_6_pos_eigs": pos_eigs[:6],
            "abs_errs_first_5_zeros": matched_errs,
            "max_err_first_5": max(matched_errs) if len(matched_errs) == 5 else None,
            "parasitic_in_0_14": parasitic_below_gamma1,
        })

    # Part B: Genuine Shift-Toeplitz (G_Toep, M_Toep) parasitic-spectrum elimination
    G_t, M_t = build_shift_toeplitz_gm(L=3.0, delta=0.17, dt=0.05)
    toeplitz_thresh_sweep = []
    for thr in (1e-6, 1e-4, 5e-4, 1e-3):
        eigs_t, rank_t, lmin_t, lmax_t = gns_quotient_eigenvalues(G_t, M_t, rel_thresh=thr)
        pos_t = [float(e) for e in eigs_t if e > 1e-9]
        parasitic_sub = [e for e in pos_t if e < 13.8]
        # Also detect any parasitic mode in [0, 35] farther than 0.25 from the first 5 zeros
        parasitic_in_35 = [
            e for e in pos_t if e <= 35.0 and min(abs(e - gz) for gz in ref_zeros[:5]) > 0.25
        ]
        errs_first5 = []
        for gz in ref_zeros[:5]:
            errs_first5.append(min(abs(e - gz) for e in pos_t) if pos_t else None)
        toeplitz_thresh_sweep.append({
            "rel_thresh": thr,
            "matrix_dim": G_t.shape[0],
            "gns_rank": rank_t,
            "min_eig_G": lmin_t,
            "max_eig_G": lmax_t,
            "parasitic_eigs_below_13p8": parasitic_sub,
            "parasitic_eigs_in_0_35": parasitic_in_35,
            "num_parasitic_in_0_35": len(parasitic_in_35),
            "first_7_pos_eigs": pos_t[:7],
            "nearest_errs_to_first_5_zeros": errs_first5,
        })

    # Part C: Counterfactual off-line zero perturbation (breaking Alpoge GRH positivity)
    # Inject a hypothetical off-line zero pair 1/2 +/- 0.4 + i*10.0 in the sub-gamma1 gap.
    assert G_last is not None and M_last is not None and omegas_last is not None
    L_cf = 3.0
    z_off = 10.0 + 0.4j

    def hat_eta_c(w: complex) -> complex:
        if abs(w) < 1e-9:
            return L_cf
        if min(abs(w - math.pi / L_cf), abs(w + math.pi / L_cf)) < 1e-9:
            return 0.5 * L_cf
        return np.sin(w * L_cf) * (math.pi ** 2) / (w * (math.pi ** 2 - (w * L_cf) ** 2))

    # For h = f * g^*, hat{f * g^*}(z) = hat{f}(z) * conj(hat{g}(conj(z))).
    vec_p = np.array([hat_eta_c(z_off - wj) for wj in omegas_last], dtype=complex)
    vec_m = np.array([hat_eta_c(np.conj(z_off) - wj) for wj in omegas_last], dtype=complex)
    dG_off = np.outer(vec_p, np.conj(vec_m)) + np.outer(vec_m, np.conj(vec_p))
    dM_off = z_off * np.outer(vec_p, np.conj(vec_m)) + np.conj(z_off) * np.outer(vec_m, np.conj(vec_p))
    G_broken = 0.5 * ((G_last + dG_off) + np.conj((G_last + dG_off).T))
    M_broken = 0.5 * ((M_last + dM_off) + np.conj((M_last + dM_off).T))
    ev_broken = np.linalg.eigvalsh(G_broken)
    ev_b, Vb = np.linalg.eigh(G_broken)
    keep_b = np.abs(ev_b) > 1e-5 * np.max(np.abs(ev_b))
    G_b_inv_M = np.linalg.solve(
        Vb[:, keep_b].T.conj() @ G_broken @ Vb[:, keep_b],
        Vb[:, keep_b].T.conj() @ M_broken @ Vb[:, keep_b],
    )
    gen_eigs_broken = np.linalg.eigvals(G_b_inv_M)
    max_imag_broken = float(np.max(np.abs(np.imag(gen_eigs_broken))))

    return {
        "reference_zeta_zeros_first_6": ref_zeros,
        "fourier_windowed_convergence": fourier_sweep,
        "shift_toeplitz_L3_N113_parasitic_elimination": toeplitz_thresh_sweep,
        "counterfactual_offline_zero_breakdown": {
            "G_unperturbed_min_eig": float(np.linalg.eigvalsh(G_last)[0]),
            "G_broken_min_eig": float(ev_broken[0]),
            "num_negative_eigs_broken": int(np.sum(ev_broken < -1e-6)),
            "max_imag_part_of_Dlog_eigs_broken": max_imag_broken,
        },
    }


def main() -> None:
    t0 = time.perf_counter()
    print("[Worker 08] Step 1/4: Verifying 50-digit Dedekind Euler-product & Dirichlet-series factorizations...")
    dedekind_fact = verify_dedekind_factorization_50digits()

    print("[Worker 08] Precomputing shared 55-digit validation zeros in [-100, 100]...")
    zero_cache = compute_shared_zero_cache(t_bound=100.0, dps=55)

    print("[Worker 08] Step 2/4: Verifying exact prime-space Trace Additivity & spectral zero sums...")
    trace_add = verify_trace_additivity_and_spectral_sum(zero_cache)

    print("[Worker 08] Step 3/4: Analyzing Q(zeta_5) asymmetric pairing, close zeros & Artin multiplicity...")
    qzeta5_split = analyze_qzeta5_spectral_splitting(zero_cache)

    print("[Worker 08] Step 4/4: Comparing finite dilation matrices and Toeplitz cutoffs...")
    ccm_check = verify_ccm_spectral_triple_convergence()

    elapsed = time.perf_counter() - t0
    results = {
        "scope": "The matrices use arithmetic data. The close-pair windows and spectral comparisons use reference zeros. Finite experiments do not establish a global adelic geometric trace identity or convergence of a CCM operator.",
        "module": "08_connes_adelic_spectral_triple",
        "elapsed_seconds": round(elapsed, 2),
        "dedekind_factorization_50digits": dedekind_fact,
        "trace_additivity_and_spectral_sum": trace_add,
        "qzeta5_spectral_splitting": qzeta5_split,
        "ccm_spectral_triple_dlog": ccm_check,
    }

    out_path = Path(__file__).resolve().parent / "adelic_dedekind_results.json"
    out_path.write_text(json.dumps(results, indent=2))
    print(f"[Worker 08] Completed in {elapsed:.2f}s. Saved results to {out_path}")

    # Print crisp verification summary
    for fname, fd in dedekind_fact["fields"].items():
        max_e = max(p["err_euler_vs_artin"] for p in fd["convergent_50digit_checks"])
        max_d = max(p["err_dirichlet_vs_artin"] for p in fd["convergent_50digit_checks"])
        print(f"  {fname:12s} | Euler err={max_e:.2e} | Dir err={max_d:.2e} | conv_exact={fd['coefficient_convolution_exact']}")

    for fname, td in trace_add["fields"].items():
        for tname, tf in td["test_functions"].items():
            print(
                f"  {fname:12s} [{tname:10s}] | err(ideal_f vs sum_chi)={tf['err_ideal_freq_vs_sum_chi']:.2e} "
                f"| err(ideal_x vs sum_chi)={tf['err_ideal_xspace_vs_sum_chi']:.2e} "
                f"| err(ideal_f vs zeros)={tf['err_ideal_freq_vs_spectral_zeros']:.2e}"
            )

    print("  Q(zeta_5) closest pairs:", qzeta5_split["closest_inter_character_pairs_in_0_100"][:3])
    for row in ccm_check["fourier_windowed_convergence"]:
        max_err = row["max_err_first_5"]
        err_text = f"{max_err:.2e}" if max_err is not None else "n/a"
        print(
            f"  Finite dilation L={row['L']} (primes<={row['primes_up_to']:4d}, rank={row['gns_rank']:2d}): "
            f"min_evG={row['min_eig_G']:.2e}, max_err_first5={err_text}, "
            f"parasitic_in_(0,14)={len(row['parasitic_in_0_14'])}"
        )


if __name__ == "__main__":
    main()
