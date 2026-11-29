"""
Module 05: Hermite-Biehler Structure Functions, Reproducing Kernels, and
de Branges Phase Monotonicity for All Primitive Dirichlet L-Functions.

Computes at mp.dps = 50 for the five benchmark primitive characters:
  - zeta     (q=1, a=0, real even)
  - chi_m3   (q=3, a=1, real odd)
  - chi_m4   (q=4, a=1, real odd)
  - chi_5_1  (q=5, a=1, complex odd)
  - chi_7_1  (q=7, a=0, complex even)

For each character chi:
  1. Evaluates analytic formulas for jets xi_chi(z), xi'_chi(z), xi''_chi(z) via
     Hurwitz zeta derivatives and polygamma functions (and cross-checks against
     high-order central / complex-step / mp.diff differentiation).
  2. Verifies the universal reality identity xi_chi^#(z) = xi_chi(z), extracts
     the Hadamard linear exponential parameter B_chi = xi'_chi(0)/xi_chi(0)
     (0 for real chi, real for complex chi, provided xi_chi(0) is nonzero), and constructs the
     Hermite-Biehler structure function E_chi(z) = xi_chi(z) + i * xi'_chi(z)
     along with E_chi^#(z) = conj(E_chi(conj(z))) = xi_chi(z) - i * xi'_chi(z).
  3. Verifies strict Hermite-Biehler positivity
       |E_chi(z)|^2 - |E_chi^#(z)|^2 = -4 |xi_chi(z)|^2 Im(xi'_chi(z)/xi_chi(z)) > 0
     across the C_+ grid x in [-15, 25], y in {0.05, 0.25, 1.0, 3.0}, and
     evaluates the diagonal reproducing kernel
       K_chi(z, z) = (|E_chi(z)|^2 - |E_chi^#(z)|^2) / (4 * pi * Im(z)) > 0.
  4. Computes the continuously unwrapped de Branges phase phi_chi(x) = -arg E_chi(x)
     and exact phase derivative phi'_chi(x) = (xi'_chi(x)^2 - xi_chi(x)*xi''_chi(x)) / |E_chi(x)|^2 > 0
     on x in [-15, 25], sampling the phase derivative and locating detected phase-crossing
     zeros (cos(phi_chi(x)) = 0, i.e. exp(i * phi_chi(x)) in {+i, -i}), validated
     against a second numerical sign scan after finding the phase crossings.
  5. Spot-checks the r = 2 jet-tower structure function E_chi^(2)(z) = xi'_chi(z) + i * xi''_chi(z)
     in C_+ to sample higher-layer Hermite-Biehler positivity.
"""

from __future__ import annotations

import json
import math
import sys
from pathlib import Path
from typing import Any, Dict, List, Tuple

import mpmath as mp

MODULE_DIR = Path(__file__).resolve().parent
SPEC_DIR = MODULE_DIR.parent / "00_shared_spec"
if str(SPEC_DIR) not in sys.path:
    sys.path.insert(0, str(SPEC_DIR))

import conventions as conv  # noqa: E402

TARGET_CHARACTERS: Tuple[str, ...] = ("zeta", "chi_m3", "chi_m4", "chi_5_1", "chi_7_1")
DPS = 50
Y_GRID: Tuple[str, ...] = ("0.05", "0.25", "1.0", "3.0")
X_MIN = -15
X_MAX = 25
DX_CPLUS = "0.5"
DX_REAL = "0.2"


def xi_jets_analytic(
    spec: conv.CharacterSpec,
    z: mp.mpc,
    u: mp.mpc,
    need_second: bool = True,
) -> Tuple[mp.mpc, mp.mpc, mp.mpc | None]:
    """
    Evaluate (xi_chi(z), xi'_chi(z), xi''_chi(z)) analytically from Lambda(s, chi)
    with s = 1/2 + i*z, using exact Hurwitz zeta derivatives and polygamma functions.
    """
    z = mp.mpc(z)
    s = mp.mpf("0.5") + 1j * z

    if spec.q == 1:
        # Lambda(s, chi_0) = (s - 1) * pi^(-s/2) * Gamma(s/2 + 1) * zeta(s),
        # avoiding any removable 0/0 at s = 0.
        w = s / 2 + 1
        F = (s - 1) * (mp.pi ** (-s / 2)) * mp.gamma(w)
        g1 = 1 / (s - 1) - mp.mpf("0.5") * mp.log(mp.pi) + mp.mpf("0.5") * mp.digamma(w)
        L0 = mp.zeta(s)
        L1 = mp.zeta(s, derivative=1)
        Fp = F * g1
        Lam0 = F * L0
        Lam1 = Fp * L0 + F * L1
        if not need_second:
            return u * Lam0, 1j * u * Lam1, None
        g2 = -1 / ((s - 1) ** 2) + mp.mpf("0.25") * mp.psi(1, w)
        L2 = mp.zeta(s, derivative=2)
        Fpp = F * (g1 ** 2 + g2)
        Lam2 = Fpp * L0 + 2 * Fp * L1 + F * L2
        return u * Lam0, 1j * u * Lam1, -u * Lam2

    q = spec.q
    a = spec.a
    w = (s + a) / 2
    q_mp = mp.mpf(q)
    F = ((q_mp / mp.pi) ** w) * mp.gamma(w)
    g1 = mp.mpf("0.5") * mp.log(q_mp / mp.pi) + mp.mpf("0.5") * mp.digamma(w)

    S0 = mp.mpc(0)
    S1 = mp.mpc(0)
    S2 = mp.mpc(0)
    for r in range(1, q):
        c = conv.mp_chi_val(spec, r)
        if c != 0:
            alpha = mp.mpf(r) / q_mp
            S0 += c * mp.zeta(s, alpha)
            S1 += c * mp.zeta(s, alpha, derivative=1)
            if need_second:
                S2 += c * mp.zeta(s, alpha, derivative=2)

    beta = mp.log(q_mp)
    qf = q_mp ** (-s)
    L0 = qf * S0
    L1 = qf * (S1 - beta * S0)
    Fp = F * g1
    Lam0 = F * L0
    Lam1 = Fp * L0 + F * L1

    if not need_second:
        return u * Lam0, 1j * u * Lam1, None

    g2 = mp.mpf("0.25") * mp.psi(1, w)
    L2 = qf * (S2 - 2 * beta * S1 + (beta ** 2) * S0)
    Fpp = F * (g1 ** 2 + g2)
    Lam2 = Fpp * L0 + 2 * Fp * L1 + F * L2
    return u * Lam0, 1j * u * Lam1, -u * Lam2


def verify_derivatives_and_schwarz(
    spec: conv.CharacterSpec,
    u: mp.mpc,
) -> Dict[str, Any]:
    """
    Cross-check analytical xi'_chi and xi''_chi against complex-step / central
    high-order finite differences and verify E_chi^#(z) = xi_chi(z) - i*xi'_chi(z).
    """
    test_real = [mp.mpf("-8.3"), mp.mpf("0.0"), mp.mpf("5.7")]
    test_cplus = [mp.mpc("-6.5", "0.25"), mp.mpc("3.2", "1.0"), mp.mpc("14.1", "0.05")]

    # Complex-step check for xi'_chi(x) on R using h = 10^-22 (at dps=50, error ~ O(h^2) ~ 1e-44,
    # well above roundoff ~ 1e-28 if h=1e-22 -> wait: with h=1e-20, h^2 = 1e-40 and roundoff ~ 1e-30;
    # better: use h = 10^-18 at dps=50 so h^2 ~ 1e-36 and roundoff ~ 1e-32, OR 4th-order central diff).
    # Even cleaner: complex-step with h = 10^-18 gives xi'(x) = Im(xi(x + i*h))/h to ~1e-36,
    # and 4-point central difference with h = 10^-8 gives O(h^4) ~ 1e-32, while mp.diff at dps=50 gives ~1e-48.
    max_cs_err = mp.mpf(0)
    max_fd_err1 = mp.mpf(0)
    max_fd_err2 = mp.mpf(0)
    h_cs = mp.mpf("1e-18")
    h_fd = mp.mpf("1e-8")

    for x in test_real:
        xi0, xi1, xi2 = xi_jets_analytic(spec, x, u, need_second=True)
        # Complex-step derivative on R (xi_chi is real on R):
        cs1 = mp.im(xi_jets_analytic(spec, x + 1j * h_cs, u, need_second=False)[0]) / h_cs
        max_cs_err = max(max_cs_err, abs(xi1 - cs1))

        # 4-point central finite difference for 1st and 2nd derivatives:
        f_m2 = xi_jets_analytic(spec, x - 2 * h_fd, u, need_second=False)[0]
        f_m1 = xi_jets_analytic(spec, x - h_fd, u, need_second=False)[0]
        f_p1 = xi_jets_analytic(spec, x + h_fd, u, need_second=False)[0]
        f_p2 = xi_jets_analytic(spec, x + 2 * h_fd, u, need_second=False)[0]
        fd1 = (-f_p2 + 8 * f_p1 - 8 * f_m1 + f_m2) / (12 * h_fd)
        fd2 = (-f_p2 + 16 * f_p1 - 30 * xi0 + 16 * f_m1 - f_m2) / (12 * (h_fd ** 2))
        max_fd_err1 = max(max_fd_err1, abs(xi1 - fd1))
        max_fd_err2 = max(max_fd_err2, abs(xi2 - fd2))

    max_mpdiff_err1 = mp.mpf(0)
    max_mpdiff_err2 = mp.mpf(0)
    max_schwarz_xi_err = mp.mpf(0)
    max_schwarz_E_err = mp.mpf(0)

    for z in test_cplus:
        xi0, xi1, xi2 = xi_jets_analytic(spec, z, u, need_second=True)
        d1 = mp.diff(lambda t: xi_jets_analytic(spec, t, u, need_second=False)[0], z)
        d2 = mp.diff(lambda t: xi_jets_analytic(spec, t, u, need_second=False)[0], z, n=2)
        max_mpdiff_err1 = max(max_mpdiff_err1, abs(xi1 - d1))
        max_mpdiff_err2 = max(max_mpdiff_err2, abs(xi2 - d2))

        xi0_c, xi1_c, _ = xi_jets_analytic(spec, mp.conj(z), u, need_second=False)
        # Verify xi^#(z) = conj(xi(conj(z))) == xi(z)
        max_schwarz_xi_err = max(max_schwarz_xi_err, abs(mp.conj(xi0_c) - xi0))
        # Verify E^#(z) = conj(E(conj(z))) == xi(z) - i*xi'(z)
        E_conj = xi0_c + 1j * xi1_c
        E_sharp_def = mp.conj(E_conj)
        E_sharp_alg = xi0 - 1j * xi1
        max_schwarz_E_err = max(max_schwarz_E_err, abs(E_sharp_def - E_sharp_alg))

    return {
        "max_complex_step_err_xi1": float(max_cs_err),
        "max_central_fd4_err_xi1": float(max_fd_err1),
        "max_central_fd4_err_xi2": float(max_fd_err2),
        "max_mpdiff_err_xi1": float(max_mpdiff_err1),
        "max_mpdiff_err_xi2": float(max_mpdiff_err2),
        "max_xi_schwarz_err": float(max_schwarz_xi_err),
        "max_E_schwarz_err": float(max_schwarz_E_err),
    }


def _wrapped_delta(target: mp.mpf, prev: mp.mpf) -> mp.mpf:
    """Wrap (target - prev) into (-pi, pi]."""
    two_pi = 2 * mp.pi
    d = mp.fmod(target - prev, two_pi)
    if d <= -mp.pi:
        d += two_pi
    elif d > mp.pi:
        d -= two_pi
    return d


def _unwrap_step_recursive(
    spec: conv.CharacterSpec,
    u: mp.mpc,
    x_left: mp.mpf,
    phi_left: mp.mpf,
    x_right: mp.mpf,
    depth: int = 0,
) -> mp.mpf:
    """
    Continuously unwrap phi_chi(x) = -arg(E_chi(x)) from x_left to x_right,
    subdividing adaptively whenever the step change exceeds 0.6 radians so
    branch slips are impossible.
    """
    v0, v1, _ = xi_jets_analytic(spec, x_right, u, need_second=False)
    raw = -mp.atan2(mp.re(v1), mp.re(v0))
    d = _wrapped_delta(raw, phi_left)
    if abs(d) <= mp.mpf("0.6") or depth >= 12:
        return phi_left + d
    x_mid = (x_left + x_right) / 2
    phi_mid = _unwrap_step_recursive(spec, u, x_left, phi_left, x_mid, depth + 1)
    return _unwrap_step_recursive(spec, u, x_mid, phi_mid, x_right, depth + 1)


def analyze_character(
    name: str,
    ref_zeros_map: Dict[str, List[mp.mpf]] | None = None,
) -> Dict[str, Any]:
    """Run full Module 05 HB / kernel / phase computation at mp.dps = 50 for one character."""
    mp.mp.dps = DPS
    spec = conv.CHARACTERS[name]
    u = conv._eps_inv_sqrt_mp(spec)

    # 1. Derivative & Schwarz reflection verification
    deriv_checks = verify_derivatives_and_schwarz(spec, u)

    # 2. Value at z = 0 and Hadamard linear coefficient B_chi = xi'_chi(0)/xi_chi(0)
    xi0_0, xi1_0, xi2_0 = xi_jets_analytic(spec, mp.mpf(0), u, need_second=True)
    B_chi = xi1_0 / xi0_0

    # 3. C_+ grid scan: x in [-15, 25] step 0.5, y in {0.05, 0.25, 1.0, 3.0}
    dx_cp = mp.mpf(DX_CPLUS)
    n_x_cp = int((X_MAX - X_MIN) / float(DX_CPLUS)) + 1
    xs_cp = [mp.mpf(X_MIN) + k * dx_cp for k in range(n_x_cp)]

    global_min_hb_margin = None
    global_min_norm_margin = None
    global_min_kernel = None
    global_min_neg_im_logder = None
    max_hb_identity_abs_err = mp.mpf(0)
    max_hb_identity_rel_err = mp.mpf(0)
    max_schwarz_grid_err = mp.mpf(0)
    all_strict_hb_positive = True

    per_y_summary: Dict[str, Any] = {}
    kernel_grid: Dict[str, List[Dict[str, str]]] = {}

    for y_str in Y_GRID:
        y = mp.mpf(y_str)
        y_min_hb = None
        y_min_norm = None
        y_min_K = None
        y_min_im = None
        y_max_K = None
        y_rows: List[Dict[str, str]] = []

        for x in xs_cp:
            z = x + 1j * y
            xi_val, xip_val, _ = xi_jets_analytic(spec, z, u, need_second=False)
            E_val = xi_val + 1j * xip_val
            E_sharp = xi_val - 1j * xip_val

            # Direct HB margin |E(z)|^2 - |E^#(z)|^2
            abs_E2 = abs(E_val) ** 2
            abs_Es2 = abs(E_sharp) ** 2
            hb_margin = abs_E2 - abs_Es2

            # Algebraic identity -4 |xi(z)|^2 Im(xi'(z)/xi(z))
            neg_im_logder = -mp.im(xip_val / xi_val)
            hb_identity = 4 * (abs(xi_val) ** 2) * neg_im_logder

            id_abs_err = abs(hb_margin - hb_identity)
            id_rel_err = id_abs_err / abs(hb_margin) if hb_margin != 0 else mp.mpf(0)
            max_hb_identity_abs_err = max(max_hb_identity_abs_err, id_abs_err)
            max_hb_identity_rel_err = max(max_hb_identity_rel_err, id_rel_err)

            norm_margin = 1 - abs_Es2 / abs_E2
            K_zz = hb_margin / (4 * mp.pi * y)

            if hb_margin <= 0 or K_zz <= 0 or neg_im_logder <= 0:
                all_strict_hb_positive = False

            # Spot-check E^#(z) = conj(E(conj(z))) on boundary & midpoint of each y-slice
            if x in (xs_cp[0], mp.mpf(0), xs_cp[-1]):
                xi_c, xip_c, _ = xi_jets_analytic(spec, mp.conj(z), u, need_second=False)
                E_sharp_direct = mp.conj(xi_c + 1j * xip_c)
                max_schwarz_grid_err = max(max_schwarz_grid_err, abs(E_sharp_direct - E_sharp))

            if y_min_hb is None or hb_margin < y_min_hb[0]:
                y_min_hb = (hb_margin, x)
            if y_min_norm is None or norm_margin < y_min_norm[0]:
                y_min_norm = (norm_margin, x)
            if y_min_K is None or K_zz < y_min_K[0]:
                y_min_K = (K_zz, x)
            if y_max_K is None or K_zz > y_max_K[0]:
                y_max_K = (K_zz, x)
            if y_min_im is None or neg_im_logder < y_min_im[0]:
                y_min_im = (neg_im_logder, x)

            y_rows.append(
                {
                    "x": mp.nstr(x, 6),
                    "K_zz": mp.nstr(K_zz, 50),
                    "hb_margin": mp.nstr(hb_margin, 30),
                    "norm_hb_margin": mp.nstr(norm_margin, 30),
                }
            )

        kernel_grid[y_str] = y_rows
        per_y_summary[y_str] = {
            "min_hb_margin": mp.nstr(y_min_hb[0], 30),
            "min_hb_margin_float": float(y_min_hb[0]),
            "min_hb_margin_at_x": float(y_min_hb[1]),
            "min_norm_hb_margin": mp.nstr(y_min_norm[0], 30),
            "min_norm_hb_margin_float": float(y_min_norm[0]),
            "min_norm_hb_margin_at_x": float(y_min_norm[1]),
            "min_K_zz": mp.nstr(y_min_K[0], 30),
            "min_K_zz_float": float(y_min_K[0]),
            "min_K_zz_at_x": float(y_min_K[1]),
            "max_K_zz": mp.nstr(y_max_K[0], 30),
            "max_K_zz_float": float(y_max_K[0]),
            "max_K_zz_at_x": float(y_max_K[1]),
            "min_neg_im_logder": mp.nstr(y_min_im[0], 30),
            "min_neg_im_logder_float": float(y_min_im[0]),
            "min_neg_im_logder_at_x": float(y_min_im[1]),
        }

        if global_min_hb_margin is None or y_min_hb[0] < global_min_hb_margin[0]:
            global_min_hb_margin = (y_min_hb[0], y_min_hb[1], y)
        if global_min_norm_margin is None or y_min_norm[0] < global_min_norm_margin[0]:
            global_min_norm_margin = (y_min_norm[0], y_min_norm[1], y)
        if global_min_kernel is None or y_min_K[0] < global_min_kernel[0]:
            global_min_kernel = (y_min_K[0], y_min_K[1], y)
        if global_min_neg_im_logder is None or y_min_im[0] < global_min_neg_im_logder[0]:
            global_min_neg_im_logder = (y_min_im[0], y_min_im[1], y)

    # 4. Real-axis phase phi_chi(x) = -arg E_chi(x) and phi'_chi(x) on [-15, 25]
    dx_r = mp.mpf(DX_REAL)
    n_x_r = int((X_MAX - X_MIN) / float(DX_REAL)) + 1
    xs_r = [mp.mpf(X_MIN) + k * dx_r for k in range(n_x_r)]
    idx_zero = xs_r.index(mp.mpf(0))

    # Anchor phase continuously at x = 0: phi_chi(0) = -atan2(xi'(0), xi(0)) in (-pi/2, pi/2)
    phi_at_0 = -mp.atan2(mp.re(xi1_0), mp.re(xi0_0))
    phis_r: List[mp.mpf] = [mp.mpf(0)] * n_x_r
    phis_r[idx_zero] = phi_at_0

    for k in range(idx_zero + 1, n_x_r):
        phis_r[k] = _unwrap_step_recursive(spec, u, xs_r[k - 1], phis_r[k - 1], xs_r[k])
    for k in range(idx_zero - 1, -1, -1):
        phis_r[k] = _unwrap_step_recursive(spec, u, xs_r[k + 1], phis_r[k + 1], xs_r[k])

    max_imag_xi_R = mp.mpf(0)
    max_polar_recon_err = mp.mpf(0)
    min_phi_prime = mp.mpf("inf")
    max_phi_prime = mp.mpf(0)
    min_phi_prime_x = mp.mpf(0)
    max_phi_prime_x = mp.mpf(0)
    strictly_increasing_grid = True
    phase_curve: List[Dict[str, Any]] = []

    for k, x in enumerate(xs_r):
        v0, v1, v2 = xi_jets_analytic(spec, x, u, need_second=True)
        max_imag_xi_R = max(max_imag_xi_R, abs(mp.im(v0)), abs(mp.im(v1)), abs(mp.im(v2)))
        r0, r1, r2 = mp.re(v0), mp.re(v1), mp.re(v2)
        E_abs2 = r0 ** 2 + r1 ** 2
        E_abs = mp.sqrt(E_abs2)
        phi = phis_r[k]
        phi_p = (r1 ** 2 - r0 * r2) / E_abs2

        # Verify exact polar reconstruction: xi = |E| cos(phi), xi' = -|E| sin(phi)
        recon_err = max(abs(r0 - E_abs * mp.cos(phi)), abs(r1 + E_abs * mp.sin(phi)))
        max_polar_recon_err = max(max_polar_recon_err, recon_err)

        if phi_p < min_phi_prime:
            min_phi_prime = phi_p
            min_phi_prime_x = x
        if phi_p > max_phi_prime:
            max_phi_prime = phi_p
            max_phi_prime_x = x
        if k > 0 and phis_r[k] <= phis_r[k - 1]:
            strictly_increasing_grid = False

        phase_curve.append(
            {
                "x": mp.nstr(x, 6),
                "phi": mp.nstr(phi, 30),
                "phi_float": float(phi),
                "phi_prime": mp.nstr(phi_p, 30),
                "phi_prime_float": float(phi_p),
                "K_xx": mp.nstr(E_abs2 * phi_p / mp.pi, 30),
            }
        )

    # Check phi'(x) against 4-point central finite difference of unwrapped phi(x) at sample points
    max_phi_prime_fd4_err = mp.mpf(0)
    h_phi = mp.mpf("1e-10")
    for x_chk in [mp.mpf("-10.0"), mp.mpf("0.0"), mp.mpf("7.5"), mp.mpf("18.0")]:
        idx_c = min(range(n_x_r), key=lambda idx: abs(xs_r[idx] - x_chk))
        xc = xs_r[idx_c]
        phi_c = phis_r[idx_c]
        p_m2 = _unwrap_step_recursive(spec, u, xc, phi_c, xc - 2 * h_phi)
        p_m1 = _unwrap_step_recursive(spec, u, xc, phi_c, xc - h_phi)
        p_p1 = _unwrap_step_recursive(spec, u, xc, phi_c, xc + h_phi)
        p_p2 = _unwrap_step_recursive(spec, u, xc, phi_c, xc + 2 * h_phi)
        fd_phi_p = (-p_p2 + 8 * p_p1 - 8 * p_m1 + p_m2) / (12 * h_phi)
        v0, v1, v2 = xi_jets_analytic(spec, xc, u, need_second=True)
        r0, r1, r2 = mp.re(v0), mp.re(v1), mp.re(v2)
        an_phi_p = (r1 ** 2 - r0 * r2) / (r0 ** 2 + r1 ** 2)
        max_phi_prime_fd4_err = max(max_phi_prime_fd4_err, abs(fd_phi_p - an_phi_p))

    # 5. Locate all phase-crossing zeros where phi_chi(x) = (k + 1/2) * pi, i.e. cos(phi_chi(x)) = 0
    phase_zeros: List[Dict[str, Any]] = []
    for i in range(n_x_r - 1):
        k_left = int(mp.floor(phis_r[i] / mp.pi - mp.mpf("0.5")))
        k_right = int(mp.floor(phis_r[i + 1] / mp.pi - mp.mpf("0.5")))
        if k_right > k_left:
            for k_branch in range(k_left + 1, k_right + 1):
                target_phi = (mp.mpf(k_branch) + mp.mpf("0.5")) * mp.pi
                # Since phi(x) is strictly monotone across [xs_r[i], xs_r[i+1]],
                # solve cos(phi_chi(x)) = 0 via the unwrapped signed phase residual.
                x_left = xs_r[i]
                phi_left = phis_r[i]

                def phase_residual(t: mp.mpf) -> mp.mpf:
                    # Measure signed distance of E_chi(t) from imaginary axis (xi_chi(t) = 0)
                    # or exact local unwrapped phase minus target_phi.
                    phi_t = _unwrap_step_recursive(spec, u, x_left, phi_left, t)
                    return phi_t - target_phi

                gamma = mp.findroot(
                    phase_residual,
                    (xs_r[i], xs_r[i + 1]),
                    solver="anderson",
                    tol=mp.mpf(10) ** (-(DPS - 4)),
                )
                gamma = mp.re(gamma)
                v0, v1, v2 = xi_jets_analytic(spec, gamma, u, need_second=True)
                r0, r1, r2 = mp.re(v0), mp.re(v1), mp.re(v2)
                phi_g = _unwrap_step_recursive(spec, u, x_left, phi_left, gamma)
                phi_p_g = (r1 ** 2 - r0 * r2) / (r0 ** 2 + r1 ** 2)
                exp_iphi = mp.exp(1j * phi_g)
                # At simple zeros of xi_chi, E_chi(gamma) = i*xi'(gamma), exp(i*phi) = +i or -i
                expected_imag_sign = -1 if r1 > 0 else 1
                phase_unit_err = abs(exp_iphi - 1j * expected_imag_sign)

                phase_zeros.append(
                    {
                        "gamma": mp.nstr(gamma, 50),
                        "gamma_float": float(gamma),
                        "branch_k": k_branch,
                        "phi_over_pi": mp.nstr(phi_g / mp.pi, 30),
                        "exp_i_phi_imag": expected_imag_sign,
                        "phase_unit_err_from_pm_i": float(phase_unit_err),
                        "abs_xi_at_gamma": float(abs(v0)),
                        "abs_xi_prime_at_gamma": float(abs(r1)),
                        "phi_prime_at_gamma": mp.nstr(phi_p_g, 30),
                        "phi_prime_minus_1_err": float(abs(phi_p_g - 1)),
                    }
                )

    # This second sign scan shares the completed L-function evaluator with the phase calculation.
    if ref_zeros_map is None:
        with mp.workdps(60):
            reference = conv.find_l_zeros(spec, float(X_MIN), float(X_MAX), step=0.05, dps=60)
    else:
        reference = ref_zeros_map.get(name, [])
    ref_in_window = sorted(z for z in reference if X_MIN <= z <= X_MAX)
    found_gammas = [mp.mpf(item["gamma"]) for item in phase_zeros]
    max_ref_zero_diff = None
    if len(found_gammas) == len(ref_in_window) and len(found_gammas) > 0:
        max_ref_zero_diff = float(max(abs(a - b) for a, b in zip(found_gammas, ref_in_window)))

    # 6. Spot-check r = 2 jet-tower structure function E_chi^(2)(z) = xi'_chi(z) + i*xi''_chi(z)
    r2_samples = [mp.mpc("-5.0", "0.25"), mp.mpc("0.0", "0.25"), mp.mpc("9.0", "1.0")]
    r2_min_norm_margin = mp.mpf("inf")
    r2_all_positive = True
    for z in r2_samples:
        _, xi1, xi2 = xi_jets_analytic(spec, z, u, need_second=True)
        assert xi2 is not None
        E2 = xi1 + 1j * xi2
        E2_sharp = xi1 - 1j * xi2
        nm2 = 1 - (abs(E2_sharp) ** 2) / (abs(E2) ** 2)
        if nm2 <= 0:
            r2_all_positive = False
        r2_min_norm_margin = min(r2_min_norm_margin, nm2)

    return {
        "q": spec.q,
        "a": spec.a,
        "is_real": spec.is_real,
        "description": spec.description,
        "dps": DPS,
        "xi_0": mp.nstr(mp.re(xi0_0), 50),
        "B_chi": mp.nstr(mp.re(B_chi), 50),
        "B_chi_float": float(mp.re(B_chi)),
        "B_chi_imag_abs": float(abs(mp.im(B_chi))),
        "derivative_and_schwarz_checks": deriv_checks,
        "max_imag_xi_jets_on_R": float(max_imag_xi_R),
        "max_schwarz_grid_err": float(max_schwarz_grid_err),
        "strict_hb_positive_everywhere": all_strict_hb_positive,
        "max_hb_identity_abs_err": float(max_hb_identity_abs_err),
        "max_hb_identity_rel_err": float(max_hb_identity_rel_err),
        "global_minima_C_plus": {
            "min_hb_margin": mp.nstr(global_min_hb_margin[0], 30),
            "min_hb_margin_float": float(global_min_hb_margin[0]),
            "min_hb_margin_at_z": [float(global_min_hb_margin[1]), float(global_min_hb_margin[2])],
            "min_norm_hb_margin": mp.nstr(global_min_norm_margin[0], 30),
            "min_norm_hb_margin_float": float(global_min_norm_margin[0]),
            "min_norm_hb_margin_at_z": [float(global_min_norm_margin[1]), float(global_min_norm_margin[2])],
            "min_K_zz": mp.nstr(global_min_kernel[0], 30),
            "min_K_zz_float": float(global_min_kernel[0]),
            "min_K_zz_at_z": [float(global_min_kernel[1]), float(global_min_kernel[2])],
            "min_neg_im_logder": mp.nstr(global_min_neg_im_logder[0], 30),
            "min_neg_im_logder_float": float(global_min_neg_im_logder[0]),
            "min_neg_im_logder_at_z": [float(global_min_neg_im_logder[1]), float(global_min_neg_im_logder[2])],
        },
        "per_y_summary": per_y_summary,
        "K_zz_grid": kernel_grid,
        "phase_summary": {
            "x_min": X_MIN,
            "x_max": X_MAX,
            "dx": float(DX_REAL),
            "phi_at_0": mp.nstr(phi_at_0, 30),
            "phi_at_x_min": mp.nstr(phis_r[0], 30),
            "phi_at_x_max": mp.nstr(phis_r[-1], 30),
            "strictly_increasing_on_grid": strictly_increasing_grid,
            "min_phi_prime": mp.nstr(min_phi_prime, 30),
            "min_phi_prime_float": float(min_phi_prime),
            "min_phi_prime_at_x": float(min_phi_prime_x),
            "max_phi_prime": mp.nstr(max_phi_prime, 30),
            "max_phi_prime_float": float(max_phi_prime),
            "max_phi_prime_at_x": float(max_phi_prime_x),
            "max_polar_reconstruction_err": float(max_polar_recon_err),
            "max_phi_prime_fd4_err": float(max_phi_prime_fd4_err),
        },
        "phase_curve": phase_curve,
        "phase_crossing_zeros": phase_zeros,
        "validation_against_reference": {
            "num_phase_zeros_in_m15_25": len(phase_zeros),
            "num_ref_zeros_in_m15_25": len(ref_in_window),
            "count_matches": len(phase_zeros) == len(ref_in_window),
            "max_zero_abs_diff": max_ref_zero_diff,
        },
        "jet_tower_layer_r2_check": {
            "sample_points": [[-5.0, 0.25], [0.0, 0.25], [9.0, 1.0]],
            "all_strict_hb_positive": r2_all_positive,
            "min_norm_hb_margin": float(r2_min_norm_margin),
        },
    }


def load_reference_zeros() -> Dict[str, List[mp.mpf]]:
    """Load reference zeros strictly for post-hoc validation."""
    ref_path = SPEC_DIR / "reference_zeros_for_validation_only.json"
    if not ref_path.exists():
        return {}
    data = json.loads(ref_path.read_text())
    out: Dict[str, List[mp.mpf]] = {}
    for cname, cdata in data.get("characters", {}).items():
        zs = [mp.mpf(s) for s in cdata.get("first_5_pos_zeros", [])] + [
            mp.mpf(s) for s in cdata.get("first_5_neg_zeros_desc", [])
        ]
        # reference json only stores first 5 positive and first 5 negative zeros;
        # use find_l_zeros only if needed for full [-15, 25] post-hoc validation.
        out[cname] = sorted(zs)
    return out


def main() -> None:
    mp.mp.dps = DPS

    results: Dict[str, Any] = {
        "module": "05_hermite_biehler_de_branges",
        "dps": DPS,
        "grid_spec": {
            "C_plus_x_range": [X_MIN, X_MAX],
            "C_plus_dx": float(DX_CPLUS),
            "C_plus_y_values": [float(y) for y in Y_GRID],
            "real_axis_x_range": [X_MIN, X_MAX],
            "real_axis_dx": float(DX_REAL),
        },
        "characters": {},
    }

    for name in TARGET_CHARACTERS:
        print(f"[05] Analyzing {name} at mp.dps={DPS}...", flush=True)
        char_res = analyze_character(name)
        results["characters"][name] = char_res
        gmin = char_res["global_minima_C_plus"]
        psum = char_res["phase_summary"]
        val = char_res["validation_against_reference"]
        print(
            f"     B_chi={char_res['B_chi_float']:+.12g}, "
            f"strict_HB={char_res['strict_hb_positive_everywhere']}, "
            f"min_norm_HB={gmin['min_norm_hb_margin_float']:.6e}, "
            f"min_K={gmin['min_K_zz_float']:.6e}, "
            f"phi' in [{psum['min_phi_prime_float']:.4f}, {psum['max_phi_prime_float']:.4f}], "
            f"zeros={val['num_phase_zeros_in_m15_25']}/{val['num_ref_zeros_in_m15_25']} "
            f"(max_diff={val['max_zero_abs_diff']})",
            flush=True,
        )

    out_path = MODULE_DIR / "hb_phase_results.json"
    results["numerical_scope"] = "Floating-point Hermite–Biehler and kernel values on the sampled grid. The reference comparison uses a sign scan of the same completed L-function."
    out_path.write_text(json.dumps(results, indent=2) + "\n")
    print(f"[05] Wrote {out_path}", flush=True)

    # Hard assertions to fail loudly if any Hermite-Biehler or phase property fails
    for name, cr in results["characters"].items():
        assert cr["strict_hb_positive_everywhere"], f"HB positivity failed for {name}"
        assert cr["max_hb_identity_rel_err"] < 1e-40, f"HB identity error too large for {name}"
        assert cr["derivative_and_schwarz_checks"]["max_E_schwarz_err"] < 1e-45, f"E# mismatch for {name}"
        assert cr["phase_summary"]["strictly_increasing_on_grid"], f"Phase not increasing for {name}"
        assert cr["phase_summary"]["min_phi_prime_float"] > 0.0, f"phi' <= 0 for {name}"
        assert cr["validation_against_reference"]["count_matches"], f"Zero count mismatch for {name}"
        assert cr["validation_against_reference"]["max_zero_abs_diff"] < 1e-46, f"Zero diff too large for {name}"
        assert max(z["abs_xi_at_gamma"] for z in cr["phase_crossing_zeros"]) < 1e-50, f"|xi(gamma)| too large for {name}"
        assert cr["jet_tower_layer_r2_check"]["all_strict_hb_positive"], f"r=2 layer HB failed for {name}"
    print("[05] All strict Hermite-Biehler, kernel, phase, and zero assertions PASSED.", flush=True)


if __name__ == "__main__":
    main()
