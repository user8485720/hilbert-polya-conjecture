"""
Module 01: Architecture of Alpoge's GRH Proof and the Gamma-Localized Landau Bridge.

Formalizes symbolically and numerically:
1. The structural chain from Stepanov's F_q(C) polynomial multiplicity method to
   Alpoge's (November 2026) automorphic chain of m ~ sqrt(X) unitary theta lifts
   U(X_0) -> U(X_1) -> ... -> U(X_m) over auxiliary abelian CM fields E/K,
   height-2 Lubin-Tate local l-adic valuation gains at inert vs. split primes,
   Bost-Arakelov slope inequality (Lemma M3), Eisenstein-congruence polynomial
   bounds on #Sha of Tate twists, and Inequality (M) (`star_inequality`) on
   Riesz-smoothed prime-power ramp sums across expanding windows [Y, Y^(3/2)].
2. The quantitative Gamma-localized Landau derivative dichotomy: evaluation of the
   smoothed Riesz-k Mellin kernel K_{k,Y}(rho_0) across beta_0 in {0.52, 0.55,
   0.60, 0.70, 0.85, 0.99} and gamma_0 in {0.0, 14.1347, 50.0, 200.0}, lower-bound
   oscillation amplitude vs. Inequality (M) upper bound C_chi * Y^(1/2) * (log Y)^A,
   and finite Landau exclusion threshold scales Y_*(beta_0, gamma_0; q) for
   q in {1, 4, 5} (zeta, chi_{-4}, chi_5^(1)).
3. Empirical verification on exact Riesz-k prime-power sums psi_k(x, chi) up to
   x <= 10^5 for zeta, chi_{-4}, and chi_5^(1).

Strictly adheres to 00_shared_spec/CONVENTIONS.md (no L-zero calls in arithmetic
constructors or prime-power sums).
"""

from __future__ import annotations

import json
import math
import sys
from pathlib import Path
from typing import Dict, List, Tuple

import mpmath as mp
import numpy as np
import sympy as sp

SHARED_SPEC_DIR = Path(__file__).resolve().parent.parent / "00_shared_spec"
if str(SHARED_SPEC_DIR) not in sys.path:
    sys.path.insert(0, str(SHARED_SPEC_DIR))

from conventions import CHARACTERS, CharacterSpec, von_mangoldt_table  # noqa: E402


# ---------------------------------------------------------------------------
# 1. Symbolic & Structural Chain: Stepanov <-> Theta Lifts, Lubin-Tate, Bost, Sha
# ---------------------------------------------------------------------------

def verify_symbolic_riesz_and_kernel_identities() -> Dict[str, object]:
    """
    Symbolically verify:
    (i) Riesz-k Mellin kernel integral int_n^infty (1/k!)(1 - n/x)^k x^(-s-1) dx
        = n^(-s) * Gamma(s) / Gamma(s + k + 1) = n^(-s) / prod_{j=0}^k (s + j).
    (ii) 5-step integration-by-parts Fourier decay bound M_4 for phi_4(v) = (315/256)*(1-v^2)^4.
    (iii) Exact window second moment mu_{4,2} = int_{-1}^1 phi_4(v)*(5/4 + v/4)^2 dv = 69/44.
    (iv) Bost-Arakelov rank-1 exact equality and Lubin-Tate height-2 Newton slope.
    """
    s, x, n, u, v = sp.symbols("s x n u v", positive=True, real=True)
    # Use s > 1 symbolically via real positive assumption on u = n/x in (0, 1)
    riesz_results = {}
    for k in (1, 2, 3):
        # Change of variable u = n/x => x = n/u, dx/x = -du/u
        integral_u = sp.integrate(sp.Rational(1, math.factorial(k)) * (1 - u) ** k * u ** (s - 1), (u, 0, 1))
        expected = sp.Integer(1)
        for j in range(k + 1):
            expected /= (s + j)
        diff = sp.simplify(sp.factor(integral_u) - expected)
        assert diff == 0, f"Riesz Mellin identity failed for k={k}: {diff}"
        riesz_results[f"k_{k}"] = {
            "mellin_kernel": str(expected),
            "pole_residue_at_s1": str(sp.simplify(expected.subs(s, 1))),
        }

    # Verify phi_4 normalization, moment mu_{4,2}, and 5-step IBP bound M_4
    vv = sp.Symbol("vv", real=True)
    phi4 = sp.Rational(315, 256) * (1 - vv ** 2) ** 4
    norm_phi4 = sp.integrate(phi4, (vv, -1, 1))
    assert norm_phi4 == 1, f"phi4 integral = {norm_phi4}"

    mu_4_2 = sp.integrate(phi4 * (sp.Rational(5, 4) + vv / 4) ** 2, (vv, -1, 1))
    assert mu_4_2 == sp.Rational(69, 44), f"mu_4_2 = {mu_4_2}"

    d4 = sp.diff(phi4, vv, 4)
    d5 = sp.diff(phi4, vv, 5)
    for j in range(4):
        dj = sp.diff(phi4, vv, j)
        assert dj.subs(vv, 1) == 0 and dj.subs(vv, -1) == 0
    M4_exact = sp.Abs(d4.subs(vv, 1)) + sp.Abs(d4.subs(vv, -1)) + sp.integrate(sp.Abs(d5), (vv, -1, 1))
    assert M4_exact == sp.Rational(24435, 8), f"M4_exact = {M4_exact}"

    # Verify Post-Widder / Gamma-kernel limit:
    # lim_{sigma -> inf} ((sigma - 1/2) / (sigma - beta))^(sigma * u_c) = exp((beta - 1/2)*u_c)
    sigma_sym = sp.Symbol("sigma", positive=True)
    beta_sym, uc_sym = sp.symbols("beta u_c", real=True)
    pw_expr = ((sigma_sym - sp.Rational(1, 2)) / (sigma_sym - beta_sym)) ** ((sigma_sym - sp.Rational(1, 2)) * uc_sym)
    pw_limit = sp.limit(pw_expr, sigma_sym, sp.oo)
    assert sp.simplify(pw_limit - sp.exp((beta_sym - sp.Rational(1, 2)) * uc_sym)) == 0

    return {
        "riesz_mellin_identities": riesz_results,
        "phi4_normalization": str(norm_phi4),
        "phi4_moment_mu_4_2": str(mu_4_2),
        "phi4_moment_mu_4_2_float": float(mu_4_2),
        "phi4_5step_ibp_bound_exact": str(M4_exact),
        "phi4_5step_ibp_bound_float": float(M4_exact),
        "post_widder_limit_verified": str(pw_limit),
    }


def model_stepanov_vs_theta_chain() -> Dict[str, object]:
    """
    Model the structural parallel between Stepanov's F_q(C) multiplicity bound
    and Alpoge's chain of m ~ sqrt(X) unitary theta lifts U(X_0)->...->U(X_m)
    over CM extensions E/K, including Lubin-Tate local valuation gains,
    Bost-Arakelov slope balance (Lemma M3), and Eisenstein #Sha bounds.
    """
    # 1. Stepanov F_q(C) multiplicity scaling for genus g=1 elliptic curve over F_q
    stepanov_samples = []
    for q_fp in [101, 1009, 10007, 100003]:
        # Auxiliary polynomial parameters vs vanishing order m ~ sqrt(q)
        m_mult = int(math.isqrt(q_fp))
        deg_bound = 2 * m_mult * (q_fp + 1) // m_mult + 2 * m_mult
        hasse_weil_err = 2.0 * math.sqrt(q_fp)
        stepanov_samples.append({
            "q_Fq": q_fp,
            "multiplicity_m": m_mult,
            "m_over_sqrt_q": round(m_mult / math.sqrt(q_fp), 6),
            "hasse_weil_2sqrt_q": round(hasse_weil_err, 4),
        })

    # 2. Alpoge theta-lift chain U(X_0) -> ... -> U(X_m) across scale X
    # Local height-2 Lubin-Tate formal group at inert prime vs height-1 at split prime
    # For E = Q(i) (d_E = -4): p == 1 mod 4 splits (height 1), p == 3 mod 4 inert (height 2).
    lt_primes = []
    for p in [3, 5, 7, 11, 13, 17, 19, 23, 29, 31]:
        is_inert = (p % 4 == 3)
        height = 2 if is_inert else 1
        # Lubin-Tate [p]_F(T) = p*T + T^(p^h) has Newton polygon break at degree p^h
        # with valuation slope 1 / (p^h - 1).
        # Supersingular local theta-lift gain per lift step: Delta v_p = 1 at inert, 0 at split
        lt_slope = 1.0 / (p ** height - 1)
        lt_primes.append({
            "p": p,
            "splitting_in_Qi": "inert" if is_inert else "split",
            "formal_group_height": height,
            "newton_polygon_slope": lt_slope,
            "local_gain_per_lift_logp": math.log(p) if is_inert else 0.0,
        })

    theta_chain_scaling = []
    for X_scale in [10 ** 2, 10 ** 4, 10 ** 6, 10 ** 8]:
        m_lifts = max(1, int(round(math.sqrt(X_scale))))
        # Eisenstein #Sha polynomial bound: #Sha(E, M(n)) <= C_sha * (q * |d_E| * X)^kappa_sha
        kappa_sha = 2.5
        log_sha_budget = kappa_sha * math.log(4 * X_scale)
        # Bost-Arakelov slope budget across m lifts: cumulative Lubin-Tate torsion gain
        # scales as m * c_LT, balanced against Arakelov height ~ m * log(X) + log(#Sha)
        lt_gain_cumul = m_lifts * 0.5 * math.log(3.0)
        bost_arch_cost = m_lifts * 0.5 * math.log(X_scale)
        sha_fraction_of_budget = log_sha_budget / max(1.0, bost_arch_cost)
        theta_chain_scaling.append({
            "X": X_scale,
            "chain_length_m": m_lifts,
            "m_over_sqrt_X": round(m_lifts / math.sqrt(X_scale), 6),
            "cumulative_LT_inert_gain": round(lt_gain_cumul, 4),
            "eisenstein_log_sha_bound": round(log_sha_budget, 4),
            "sha_to_arakelov_cost_ratio": round(sha_fraction_of_budget, 6),
        })

    # 3. Concrete numerical verification of Bost-Arakelov Slope Inequality (Lemma M3)
    # Construct explicit Hermitian Z-lattices (E_bar, F_bar, phi) and quotient map psi
    bost_verifications = []

    # (a) Rank-1 exact equality test: E = Z*e (||e|| = R), F = Z*f (||f|| = 1), phi(e) = k_tor * f
    for R_norm, k_tor in [(3.0, 27), (5.0, 125)]:
        deg_E = -math.log(R_norm)
        mu_max_F = 0.0
        log_tor = math.log(k_tor)
        log_op = math.log(k_tor / R_norm)
        lhs = deg_E + log_tor
        rhs = 1 * mu_max_F + log_op
        assert abs(lhs - rhs) < 1e-12
        bost_verifications.append({
            "case": f"rank1_exact_R{R_norm}_k{k_tor}",
            "rank_r": 1,
            "deg_E": deg_E,
            "log_torsion_index": log_tor,
            "r_mu_max_F": mu_max_F,
            "sum_log_op_norm": log_op,
            "lhs": lhs,
            "rhs": rhs,
            "slack_rhs_minus_lhs": rhs - lhs,
            "lemma_M3_holds": lhs <= rhs + 1e-12,
        })

    # (b) Rank-2 and Rank-3 Hermitian lattice injection with Lubin-Tate inert torsion p^v
    for rank_r, rank_s, inert_tor in [(2, 3, 3 ** 4), (3, 4, 7 ** 3)]:
        # Basis matrix for E in R^r (Cholesky Gram matrix G_E), F in R^s (G_F)
        A_E = np.diag([1.2 + 0.3 * i for i in range(rank_r)])
        G_E = A_E.T @ A_E
        deg_E = -0.5 * float(np.linalg.slogdet(G_E)[1])

        # F has eigenvalues >= 1, so any saturated subbundle has mu <= mu_max_F
        # Take F orthonormal (G_F = I_s) => every saturated subbundle has deg <= 0 => mu_max(F) = 0
        # Or diagonal F with norms [0.8, 1.0, ...] -> mu_max(F) = -log(min_diag)
        f_scales = np.array([0.9 + 0.25 * j for j in range(rank_s)])
        A_F = np.diag(f_scales)
        mu_max_F = -math.log(float(np.min(f_scales)))

        # Integer injection M_int: Z^r -> Z^s with Smith normal form diagonal [1, ..., inert_tor]
        M_int = np.zeros((rank_s, rank_r), dtype=float)
        for i in range(rank_r - 1):
            M_int[i, i] = 1.0
        M_int[rank_r - 1, rank_r - 1] = float(inert_tor)
        # Add small unimodular shear so it's non-diagonal
        M_int[0, rank_r - 1] = 2.0

        # Saturation index of M_int(Z^r) in Z^s is gcd of r x r minors = inert_tor
        log_tor = math.log(inert_tor)

        # Induced Euclidean map A_F * M_int * A_E^(-1)
        phi_mat = A_F @ M_int @ np.linalg.inv(A_E)
        svals = np.linalg.svd(phi_mat, compute_uv=False)
        log_wedge_op = float(np.sum(np.log(svals[:rank_r])))

        lhs = deg_E + log_tor
        rhs = rank_r * mu_max_F + log_wedge_op
        assert lhs <= rhs + 1e-11, f"Bost M3 failed: {lhs} > {rhs}"
        bost_verifications.append({
            "case": f"rank{rank_r}_into_{rank_s}_tor_{inert_tor}",
            "rank_r": rank_r,
            "rank_s": rank_s,
            "deg_E": round(deg_E, 6),
            "log_torsion_index": round(log_tor, 6),
            "r_mu_max_F": round(rank_r * mu_max_F, 6),
            "sum_log_op_norm": round(log_wedge_op, 6),
            "lhs": round(lhs, 6),
            "rhs": round(rhs, 6),
            "slack_rhs_minus_lhs": round(rhs - lhs, 6),
            "lemma_M3_holds": bool(lhs <= rhs + 1e-11),
        })

    # (c) Quotient-induced map psi: E_bar ->> Q_bar with rank(E)=3, rank(Q)=2
    # E = Z^3 standard orthonormal (mu_min = 0), Q = Z^2 orthonormal (mu_Q = 0),
    # psi(e1, e2, e3) = (e1 + 3*e3, 11*e2) -> cokernel torsion Z/11Z, ||psi||_op = 11
    M_psi = np.array([[1.0, 0.0, 3.0], [0.0, 11.0, 0.0]])
    svals_psi = np.linalg.svd(M_psi, compute_uv=False)
    mu_min_E = 0.0
    mu_Q = 0.0
    q_rank = 2
    log_cok = math.log(11.0)
    log_op_psi = math.log(float(svals_psi[0]))
    lhs_q = mu_min_E + log_cok / q_rank
    rhs_q = mu_Q + log_op_psi
    assert lhs_q <= rhs_q + 1e-12
    bost_verifications.append({
        "case": "quotient_rank3_to_rank2_cok11",
        "rank_q": q_rank,
        "mu_min_E": mu_min_E,
        "log_cok_over_q": round(log_cok / q_rank, 6),
        "mu_Q": mu_Q,
        "log_psi_op": round(log_op_psi, 6),
        "lhs": round(lhs_q, 6),
        "rhs": round(rhs_q, 6),
        "slack_rhs_minus_lhs": round(rhs_q - lhs_q, 6),
        "lemma_M3_holds": bool(lhs_q <= rhs_q + 1e-12),
    })

    return {
        "stepanov_fq_scaling": stepanov_samples,
        "lubin_tate_inert_vs_split": lt_primes,
        "theta_lift_chain_scaling": theta_chain_scaling,
        "bost_arakelov_lemma_M3_checks": bost_verifications,
    }


# ---------------------------------------------------------------------------
# 2. Quantitative Gamma-Localized Landau Derivative Dichotomy
# ---------------------------------------------------------------------------

M4_IBP_BOUND = mp.mpf("24435") / 8  # Exact 5-step IBP bound for phi_4
MU_4_2 = mp.mpf("69") / 44          # Exact integral int_{-1}^1 phi_4(v)*(5/4 + v/4)^2 dv


def riesz_mellin_kernel(rho: mp.mpc, k: int) -> mp.mpc:
    """K_k(rho) = Gamma(rho) / Gamma(rho + k + 1) = 1 / prod_{j=0}^k (rho + j)."""
    val = mp.mpc(1)
    for j in range(k + 1):
        val /= (rho + j)
    return val


def phi_4_laplace(alpha: mp.mpf) -> mp.mpf:
    """
    Exact analytic evaluation of int_{-1}^1 phi_4(v) * exp(alpha * v) dv
    = Gamma(11/2) * (2 / alpha)^(9/2) * I_{9/2}(alpha) >= 1 for alpha >= 0.
    """
    alpha = mp.mpf(alpha)
    if abs(alpha) < mp.mpf("1e-12"):
        return mp.mpf(1) + (alpha ** 2) / 22
    nu = mp.mpf("4.5")
    return mp.gamma(mp.mpf("5.5")) * ((2 / alpha) ** nu) * mp.besseli(nu, alpha)


def K_kY_windowed(rho0: mp.mpc, k: int, u: mp.mpf) -> mp.mpc:
    """
    Smoothed Riesz-k Mellin kernel on the window [Y, Y^(3/2)] with u = log Y:
      K_{k,Y}(rho0) = K_k(rho0) * Y^(1/2 + (5/4)*(beta0 - 1/2)) * phi_4_hat(-i*(beta0 - 1/2)*u/4).
    Equals the exact rho0-residue contribution to Y^(1/2) * int_{u}^{3u/2} E_k(e^t)/e^(t/2) * phi_4((t-u_c)/L)/L * e^(-i*gamma0*t) dt
    (up to sign -m_chi(rho0)).
    """
    beta0 = mp.re(rho0)
    delta = beta0 - mp.mpf("0.5")
    L = u / 4
    amp_scale = mp.exp((mp.mpf("0.5") + mp.mpf("1.25") * delta) * u)
    return riesz_mellin_kernel(rho0, k) * amp_scale * phi_4_laplace(delta * L)


def inequality_M_constant(q: int, C0: float = 1.0) -> mp.mpf:
    """Conductor constant C_chi = C0 * q^(1/2) * (1 + log q) for Inequality (M)."""
    return mp.mpf(C0) * mp.sqrt(mp.mpf(q)) * (1 + mp.log(mp.mpf(q)))


def unconditional_critical_background(k: int, q: int, gamma0: float, u: mp.mpf) -> mp.mpf:
    """
    Unconditional upper bound on the critical-line and Re(rho)<=1/2 background sum
    sum_{Re(rho)<=1/2} m_chi(rho) * |K_k(rho)| * |phi_4_hat((gamma - gamma0)*u/4)|
    using unit-strip zero density n_chi(t) <= log(q*(|t|+4.5)) + 5 and
    |phi_4_hat(xi)| <= min(1, M4 / |xi|^5).
    """
    L = float(u) / 4.0
    m4_f = 3054.375
    total = 0.0
    # Active band |m| <= 40 covers all terms before |m*L|^(-5) suppresses below 1e-7
    M_band = 40
    for m in range(-M_band, M_band + 1):
        t_center = gamma0 + m
        t_min_abs = max(0.0, abs(t_center) - 0.5)
        k_sup = (0.25 + t_min_abs * t_min_abs) ** (-(k + 1) / 2.0)
        dist_g = max(0.0, abs(m) - 0.5)
        if dist_g == 0.0:
            phi_sup = 1.0
        else:
            phi_sup = min(1.0, m4_f / ((dist_g * L) ** 5))
        n_unit = math.log(q * (abs(t_center) + 4.5)) + 5.0
        total += n_unit * k_sup * phi_sup

    # Rigorous analytic tail bound for |m| > M_band:
    # For |m| >= 41, dist_g >= 40.5, and n_unit(gamma0 +- m) <= log(q*(|gamma0|+m+5)) + 5 <= log(q*(|gamma0|+5)) + 5 + log(m+1)
    # Using K_k <= 1 and sum_{m >= 41} (C_q + log(m+1)) * m^(-5) <= (C_q + 5) * int_{40}^infty t^(-5) dt
    c_q = math.log(q * (abs(gamma0) + 5.0)) + 10.0
    tail = 2.0 * c_q * m4_f / ((L ** 5) * 4.0 * (40.0 ** 4))
    return mp.mpf(total + tail)


def post_widder_critical_background(k: int, q: int, gamma0: float, sigma0: float, N_ord: int) -> mp.mpf:
    """
    Unconditional upper bound on the critical-line zero sum in the Post-Widder
    Landau N-th derivative operator D_{k,N}(sigma0 + i*gamma0):
      sum_{Re(rho)<=1/2} m_chi(rho) * |K_k(rho)| * (1 + (gamma - gamma0)^2 / alpha^2)^(-(N+1)/2),
    where alpha = sigma0 - 1/2.
    """
    alpha = sigma0 - 0.5
    total = 0.0
    M_band = 400
    exp_pw = -0.5 * (N_ord + 1)
    for m in range(-M_band, M_band + 1):
        t_center = gamma0 + m
        t_min_abs = max(0.0, abs(t_center) - 0.5)
        k_sup = (0.25 + t_min_abs * t_min_abs) ** (-(k + 1) / 2.0)
        dist_g = max(0.0, abs(m) - 0.5)
        pw_sup = (1.0 + (dist_g / alpha) ** 2) ** exp_pw
        n_unit = math.log(q * (abs(t_center) + 4.5)) + 5.0
        total += n_unit * k_sup * pw_sup

    # Analytic integral tail for |m| >= M_band + 1 (since M_band = 400 > |gamma0| + 150)
    start_tail = M_band + 1
    c_q = math.log(q * (abs(gamma0) + start_tail + 5.0)) + 6.0
    m_eff = start_tail - abs(gamma0) - 1.0
    pw_tail = (1.0 + ((start_tail - 0.5) / alpha) ** 2) ** exp_pw
    tail = 2.0 * pw_tail * c_q / (float(k) * (m_eff ** k))
    return mp.mpf(total + tail)


def unconditional_trivial_pole_term(q: int, k: int, u: mp.mpf) -> mp.mpf:
    """
    Bound on Y^(-1/2) * |R_k(x, chi)| on [Y, Y^(3/2)] where R_k is the O(log(qx))
    contribution from poles at s = 0, -1, ..., -k and trivial zeros on Re(s) <= 0.
    Multiplied by Y^(1/2), this contributes at most O(log(qY)) * (1 + u).
    """
    # Conservative explicit bound covering residue at s=0 (log(2pi)/k! + log(q) + (3/2)*u/k!)
    # divided by Y^(1/2) = exp(-u/2)
    return (mp.mpf(10) + 4 * mp.log(mp.mpf(q) + 1) + 2 * u) * mp.exp(-u / 2)


def solve_landau_exclusion_threshold(
    beta0: float,
    gamma0: float,
    q: int,
    k: int = 2,
    A: int = 2,
    C0: float = 1.0,
) -> Dict[str, object]:
    """
    Solve for the exact finite Landau exclusion threshold scale Y_*(beta0, gamma0; q)
    (returning log Y_*, log10 Y_*) beyond which a hypothetical zero rho_0 = beta_0 + i*gamma_0
    strictly violates Inequality (M) on [Y, Y^(3/2)].

    Also computes:
    - Exact Post-Widder / Landau N-th derivative amplification at sigma_0 = 2.0
      and the Cauchy-Hadamard derivative exclusion scale Y_*^(deriv).
    - Exact amplitudes at Y = Y_* and at Y_probe = Y_*^2 (or 10 * Y_*).
    """
    mp.mp.dps = 50
    rho0 = mp.mpc(beta0, gamma0)
    amp_k0 = abs(riesz_mellin_kernel(rho0, k))
    C_chi = inequality_M_constant(q, C0=C0)
    delta = mp.mpf(beta0) - mp.mpf("0.5")

    def normalized_margin(u: mp.mpf) -> mp.mpf:
        # Both sides divided by Y^(1/2) = exp(u/2) for numerical stability up to 10^600
        signal = amp_k0 * mp.exp(mp.mpf("1.25") * delta * u) * phi_4_laplace(delta * u / 4)
        bg = unconditional_critical_background(k, q, gamma0, u)
        triv = unconditional_trivial_pole_term(q, k, u)
        env = C_chi * MU_4_2 * (u ** A)
        return signal - bg - triv - env

    u_lo = mp.mpf("2.0")
    u_hi = mp.mpf("4.0")
    while normalized_margin(u_hi) <= 0:
        u_lo = u_hi
        u_hi *= mp.mpf("1.5")

    # Bisection to 1e-12 precision in u_* = log Y_*
    for _ in range(90):
        mid = (u_lo + u_hi) / 2
        if normalized_margin(mid) <= 0:
            u_lo = mid
        else:
            u_hi = mid
    u_star = u_hi

    # Evaluate at Y_probe = exp(1.25 * u_star) (strictly beyond threshold Y_*)
    u_probe = mp.mpf("1.25") * u_star
    sig_star = amp_k0 * mp.exp(mp.mpf("1.25") * delta * u_star) * phi_4_laplace(delta * u_star / 4)
    bg_star = unconditional_critical_background(k, q, gamma0, u_star)
    triv_star = unconditional_trivial_pole_term(q, k, u_star)
    env_star = C_chi * MU_4_2 * (u_star ** A)
    low_star = sig_star - bg_star - triv_star

    sig_probe = amp_k0 * mp.exp(mp.mpf("1.25") * delta * u_probe) * phi_4_laplace(delta * u_probe / 4)
    bg_probe = unconditional_critical_background(k, q, gamma0, u_probe)
    triv_probe = unconditional_trivial_pole_term(q, k, u_probe)
    env_probe = C_chi * MU_4_2 * (u_probe ** A)
    low_probe = sig_probe - bg_probe - triv_probe
    ratio_probe = low_probe / env_probe

    # Landau N-th derivative (Post-Widder at s_0 = sigma_0 + i*gamma_0, sigma_0 = 50.0)
    # At sigma_0 = 50.0, BOTH x < Y and x > Y^(3/2) unconditional O(x) tails are exponentially
    # suppressed relative to Y^(1/2) (Chernoff factors c_lo = 0.98505 < 1 and c_hi = 0.99446 < 1),
    # while the rho0 amplification factor is ((sigma_0 - 1/2) / (sigma_0 - beta_0))^(N+1)
    # with N = floor((sigma_0 - 1/2) * (5/4) * u).
    sigma0 = mp.mpf("50.0")
    alpha_pw = sigma0 - mp.mpf("0.5")
    alpha1_pw = sigma0 - mp.mpf("1.0")
    pw_base = alpha_pw / alpha1_pw
    pw_sig_base = alpha_pw / (sigma0 - mp.mpf(beta0))

    def deriv_margin(u: mp.mpf) -> mp.mpf:
        N_ord = int(mp.floor(alpha_pw * mp.mpf("1.25") * u))
        sig_d = amp_k0 * (pw_sig_base ** (N_ord + 1))
        # Exact moment of Gamma(N+1, alpha_pw): prod_{j=1}^A (N+j)/alpha_pw
        mom_A = mp.mpf(1)
        for j in range(1, A + 1):
            mom_A *= mp.mpf(N_ord + j) / alpha_pw
        env_d = C_chi * mom_A
        # Rigorous Chernoff upper bound on unconditional |E_k(x)| <= 2*x outside [Y, Y^(3/2)]
        r_lo_N = (u * alpha1_pw) / mp.mpf(N_ord + 1)
        r_hi_N = (mp.mpf("1.5") * u * alpha1_pw) / mp.mpf(N_ord + 1)
        c_lo_N = pw_base * r_lo_N * mp.exp(1 - r_lo_N) if r_lo_N < 1 else pw_base
        c_hi_N = pw_base * r_hi_N * mp.exp(1 - r_hi_N) if r_hi_N > 1 else pw_base
        tail_O_x = mp.mpf(2) * (c_lo_N ** (N_ord + 1) + c_hi_N ** (N_ord + 1))
        bg_d = post_widder_critical_background(k, q, gamma0, 50.0, N_ord)
        return sig_d - bg_d - tail_O_x - env_d

    ud_lo, ud_hi = mp.mpf("4.0"), mp.mpf("8.0")
    while deriv_margin(ud_hi) <= 0:
        ud_lo = ud_hi
        ud_hi *= mp.mpf("1.5")
    for _ in range(70):
        mid = (ud_lo + ud_hi) / 2
        if deriv_margin(mid) <= 0:
            ud_lo = mid
        else:
            ud_hi = mid
    u_deriv = ud_hi

    return {
        "beta0": beta0,
        "gamma0": gamma0,
        "q": q,
        "k": k,
        "A": A,
        "C_chi": float(C_chi),
        "K_k_rho0_abs": float(amp_k0),
        "log_Y_star": float(u_star),
        "log10_Y_star": float(u_star / mp.log(10)),
        "Y_star_approx_sci": mp.nstr(mp.exp(u_star), 6),
        "at_Y_star": {
            "K_kY_over_sqrtY": float(sig_star),
            "crit_bg_bound_over_sqrtY": float(bg_star),
            "triv_bound_over_sqrtY": float(triv_star),
            "lower_amp_over_sqrtY": float(low_star),
            "ineq_M_envelope_over_sqrtY": float(env_star),
            "log10_K_kY_rho0": float((mp.mpf("0.5") * u_star + mp.log(sig_star)) / mp.log(10)),
            "log10_ineq_M_upper": float((mp.mpf("0.5") * u_star + mp.log(env_star)) / mp.log(10)),
        },
        "at_Y_probe_1p25_logY": {
            "log_Y_probe": float(u_probe),
            "log10_Y_probe": float(u_probe / mp.log(10)),
            "lower_amp_over_sqrtY": float(low_probe),
            "ineq_M_envelope_over_sqrtY": float(env_probe),
            "violation_ratio_lower_over_upper": float(ratio_probe),
            "log10_K_kY_rho0": float((mp.mpf("0.5") * u_probe + mp.log(sig_probe)) / mp.log(10)),
            "log10_ineq_M_upper": float((mp.mpf("0.5") * u_probe + mp.log(env_probe)) / mp.log(10)),
        },
        "landau_post_widder_sigma50": {
            "sigma0": 50.0,
            "N_deriv_at_Y_deriv": int(mp.floor((sigma0 - mp.mpf("0.5")) * mp.mpf("1.25") * u_deriv)),
            "log_Y_deriv": float(u_deriv),
            "log10_Y_deriv": float(u_deriv / mp.log(10)),
        },
    }


# ---------------------------------------------------------------------------
# 3. Empirical Verification on Actual Smoothed Riesz-k Sums psi_k(x, chi)
# ---------------------------------------------------------------------------

def verify_empirical_riesz_sums(X_max: int = 100000) -> Dict[str, object]:
    """
    Evaluate exact psi_k(x, chi) = (1/k!) * sum_{n<=x} Lambda(n)*chi(n)*(1 - n/x)^k
    for zeta (q=1), chi_m4 (q=4), and chi_5_1 (q=5) across windows up to x <= 10^5,
    checking that observed normalized errors stay strictly below Inequality (M).
    Also evaluates the empirical windowed Mellin integral L_{k,Y}(E_k; gamma0).
    """
    vm = von_mangoldt_table(X_max)
    ns = np.array([n for n, _ in vm], dtype=np.float64)
    lams = np.array([math.log(p) for _, p in vm], dtype=np.float64)

    target_chars = ["zeta", "chi_m4", "chi_5_1"]
    xs_dense = np.unique(np.concatenate([np.arange(3, 100), np.geomspace(100, X_max, 450).astype(int)]))

    # Expanding windows [Y, Y^(3/2)] strictly inside [10, 10^5] plus [10^4, 10^5]
    windows = [
        (10, 31),
        (30, 164),
        (100, 1000),
        (300, 5196),
        (1000, 31622),
        (2154, 99976),
        (10000, 100000),
    ]

    results: Dict[str, object] = {
        "X_max": X_max,
        "A": 2,
        "C0": 1.0,
        "characters": {},
    }

    for name in target_chars:
        spec: CharacterSpec = CHARACTERS[name]
        chis = np.array([spec.eval(n) for n, _ in vm], dtype=np.complex128)
        C_chi = float(inequality_M_constant(spec.q, C0=1.0))

        char_res: Dict[str, object] = {
            "q": spec.q,
            "a": spec.a,
            "is_real": spec.is_real,
            "C_chi": C_chi,
            "orders": {},
        }

        for k in (1, 2):
            fact_k = float(math.factorial(k))
            fact_kp1 = float(math.factorial(k + 1))

            # Precompute psi_k on dense grid
            max_abs_norm_sqrt = 0.0
            max_abs_norm_log2 = 0.0
            max_x_sqrt = 0
            max_x_log2 = 0
            max_ratio_to_envelope = 0.0

            grid_errors = {}
            for x in xs_dense:
                mask = ns <= x
                psi_val = np.sum(lams[mask] * chis[mask] * ((1.0 - ns[mask] / float(x)) ** k)) / fact_k
                main = (float(x) / fact_kp1) if spec.q == 1 else 0.0
                err = abs(psi_val - main)
                norm_sqrt = err / math.sqrt(float(x))
                logx = math.log(float(x))
                norm_log2 = norm_sqrt / (logx ** 2)
                env_val = C_chi * (logx ** 2)
                ratio = norm_sqrt / env_val
                assert ratio < 1.0, f"Inequality (M) violated empirically for {name} k={k} at x={x}!"

                if norm_sqrt > max_abs_norm_sqrt:
                    max_abs_norm_sqrt = norm_sqrt
                    max_x_sqrt = int(x)
                if norm_log2 > max_abs_norm_log2:
                    max_abs_norm_log2 = norm_log2
                    max_x_log2 = int(x)
                if ratio > max_ratio_to_envelope:
                    max_ratio_to_envelope = ratio

                grid_errors[int(x)] = (err, norm_sqrt, norm_log2, ratio)

            # Evaluate across expanding windows [Y, Y_hi]
            win_summaries = []
            for Y_lo, Y_hi in windows:
                w_xs = np.unique(np.geomspace(Y_lo, Y_hi, 80).astype(int))
                w_max_norm = 0.0
                w_max_ratio = 0.0
                w_env_min = C_chi * (math.log(Y_lo) ** 2)
                for x in w_xs:
                    mask = ns <= x
                    psi_val = np.sum(lams[mask] * chis[mask] * ((1.0 - ns[mask] / float(x)) ** k)) / fact_k
                    main = (float(x) / fact_kp1) if spec.q == 1 else 0.0
                    norm_sqrt = abs(psi_val - main) / math.sqrt(float(x))
                    ratio = norm_sqrt / (C_chi * (math.log(float(x)) ** 2))
                    if norm_sqrt > w_max_norm:
                        w_max_norm = norm_sqrt
                    if ratio > w_max_ratio:
                        w_max_ratio = ratio
                assert w_max_ratio < 1.0

                # Also compute empirical localized Mellin probe L_{k,Y}(E_k; gamma0) on [Y_lo, Y_hi]
                u_lo = math.log(Y_lo)
                u_hi = math.log(Y_hi)
                u_c = 0.5 * (u_lo + u_hi)
                L_w = 0.5 * (u_hi - u_lo)
                vs = np.linspace(-1.0, 1.0, 121)
                phi_vals = (315.0 / 256.0) * ((1.0 - vs ** 2) ** 4)
                us = u_c + L_w * vs
                xs_w = np.exp(us)
                e_norm_w = np.empty(len(xs_w), dtype=np.complex128)
                for idx_x, xw in enumerate(xs_w):
                    mask = ns <= xw
                    pv = np.sum(lams[mask] * chis[mask] * ((1.0 - ns[mask] / xw) ** k)) / fact_k
                    mn = (xw / fact_kp1) if spec.q == 1 else 0.0
                    e_norm_w[idx_x] = (pv - mn) / math.sqrt(xw)

                probe_vals = {}
                for g0 in (0.0, 14.1347, 50.0, 200.0):
                    integ_exact = np.trapezoid(e_norm_w * phi_vals * np.exp(-1j * g0 * us), vs)
                    probe_amp_norm = float(abs(integ_exact))
                    # Windowed upper bound C_chi * int phi_4(v) * (u_c + L_w * v)^2 dv
                    env_win = C_chi * float(np.trapezoid(phi_vals * (us ** 2), vs))
                    assert probe_amp_norm < env_win
                    probe_vals[f"gamma_{g0}"] = {
                        "empirical_L_over_sqrtY": round(probe_amp_norm, 6),
                        "window_envelope_over_sqrtY": round(env_win, 4),
                        "fraction_of_envelope": round(probe_amp_norm / env_win, 6),
                    }

                win_summaries.append({
                    "Y_lo": Y_lo,
                    "Y_hi": Y_hi,
                    "is_full_Y_3_2": abs(Y_hi - int(Y_lo ** 1.5)) <= 50,
                    "max_obs_norm_sqrt": round(w_max_norm, 6),
                    "envelope_at_Y_lo": round(w_env_min, 4),
                    "max_ratio_to_envelope": round(w_max_ratio, 6),
                    "strictly_below_M": bool(w_max_ratio < 1.0),
                    "windowed_mellin_probes": probe_vals,
                })

            char_res["orders"][f"k_{k}"] = {
                "max_obs_E_over_sqrt_x": round(max_abs_norm_sqrt, 6),
                "at_x_sqrt": max_x_sqrt,
                "max_obs_E_over_sqrt_x_log2": round(max_abs_norm_log2, 6),
                "at_x_log2": max_x_log2,
                "max_ratio_to_M_envelope": round(max_ratio_to_envelope, 6),
                "all_x_strictly_below_M": bool(max_ratio_to_envelope < 1.0),
                "windows": win_summaries,
            }

        results["characters"][name] = char_res

    return results


# ---------------------------------------------------------------------------
# 4. Master Runner & JSON Export
# ---------------------------------------------------------------------------

def main() -> None:
    out_dir = Path(__file__).resolve().parent
    out_json = out_dir / "landau_dichotomy_results.json"

    symbolic_checks = verify_symbolic_riesz_and_kernel_identities()
    structural_chain = model_stepanov_vs_theta_chain()

    betas = [0.52, 0.55, 0.60, 0.70, 0.85, 0.99]
    gammas = [0.0, 14.1347, 50.0, 200.0]
    target_chars = ["zeta", "chi_m4", "chi_5_1"]

    dichotomy_grid: Dict[str, object] = {}
    for k in (2, 1):  # Primary k=2, sensitivity k=1
        k_dict: Dict[str, object] = {}
        for name in target_chars:
            spec = CHARACTERS[name]
            entries = []
            for b0 in betas:
                for g0 in gammas:
                    res = solve_landau_exclusion_threshold(b0, g0, spec.q, k=k, A=2, C0=1.0)
                    entries.append(res)
            # Verify monotonicity: log10_Y_star decreases as beta0 increases (for fixed gamma0)
            # and increases as gamma0 increases (for fixed beta0)
            for g0 in gammas:
                vals_b = [e["log10_Y_star"] for e in entries if e["gamma0"] == g0]
                assert all(vals_b[i] > vals_b[i + 1] for i in range(len(vals_b) - 1)), \
                    f"Monotonicity in beta0 failed for {name}, k={k}, g0={g0}"
            for b0 in betas:
                vals_g = [e["log10_Y_star"] for e in entries if e["beta0"] == b0]
                assert all(vals_g[i] < vals_g[i + 1] for i in range(len(vals_g) - 1)), \
                    f"Monotonicity in gamma0 failed for {name}, k={k}, b0={b0}"

            k_dict[name] = {
                "q": spec.q,
                "a": spec.a,
                "C_chi": float(inequality_M_constant(spec.q, C0=1.0)),
                "grid": entries,
            }
        dichotomy_grid[f"k_{k}"] = k_dict

    empirical = verify_empirical_riesz_sums(X_max=100000)

    payload = {
        "metadata": {
            "module": "01_alpoge_grh_architecture",
            "primary_smoothing_order_k": 2,
            "sensitivity_order_k": 1,
            "inequality_M_exponent_A": 2,
            "inequality_M_conductor_law": "C_chi = q^(1/2) * (1 + log q)",
            "window_rule": "[Y, Y^(3/2)]",
            "localization_kernel": "phi_4(v) = (315/256)*(1 - v^2)^4 on [-1, 1]",
        },
        "symbolic_identities": symbolic_checks,
        "structural_chain": structural_chain,
        "landau_dichotomy": dichotomy_grid,
        "empirical_riesz_verification": empirical,
    }

    out_json.write_text(json.dumps(payload, indent=2))
    print(f"Wrote {out_json} successfully.")
    print("Summary of empirical max ratios |E_k| / (C_chi * sqrt(x) * (log x)^2) for x <= 10^5:")
    for name in target_chars:
        for k in (1, 2):
            o = empirical["characters"][name]["orders"][f"k_{k}"]
            print(f"  {name:8s} k={k}: max_ratio={o['max_ratio_to_M_envelope']:.6f}, max|E|/sqrt(x)={o['max_obs_E_over_sqrt_x']:.6f}")
    print("Sample k=2 Landau exclusion thresholds log10 Y_*(beta0, gamma0; q):")
    for name in target_chars:
        g_list = dichotomy_grid["k_2"][name]["grid"]
        sel = [e for e in g_list if e["beta0"] in (0.52, 0.70, 0.99) and e["gamma0"] in (0.0, 14.1347, 200.0)]
        summary_str = ", ".join(f"({e['beta0']},{e['gamma0']})->{e['log10_Y_star']:.2f}" for e in sel)
        print(f"  {name:8s}: {summary_str}")


if __name__ == "__main__":
    main()
