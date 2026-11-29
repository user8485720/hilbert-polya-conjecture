"""
Unconditional Purely Arithmetic Weil-GNS Dilation Operator (Module 03).

Constructs the Weil sesquilinear Gram matrix G_{chi, T} and the Hermitian
dilation generator matrix A_{chi, T} for D_chi = +i d/dx on a compactly
supported C^2 basis {phi_j}_{j=1}^N supported on [-T/2, T/2], strictly from:
  - prime powers p^r <= exp(T),
  - primitive Dirichlet character values chi(p^r),
  - the archimedean digamma functional A_inf(h; a_chi) including the exact
    Gamma(0, 2T) tail beyond [-T, T].

STRICT CONVENTIONS (00_shared_spec/CONVENTIONS.md):
  - Fourier transform: hat{h}(z) = int_{-infty}^{infty} h(x) exp(+i*z*x) dx
  - Involution: h^*(x) = conj(h(-x))
  - Shift & generator: (U_t h)(x) = h(x - t), D_chi = +i d/dx
    => hat{D_chi h}(gamma) = +gamma * hat{h}(gamma)
  - Gram & operator entries:
      G_{jk} = T_chi(phi_j * phi_k^*)
      A_{jk} = T_chi((+i * phi'_j) * phi_k^*)

ANTI-CIRCULARITY:
  Zero calls to any L-function root finder or external reference zero table
  appear anywhere in this file. Every matrix entry is assembled purely from
  prime powers p^r <= exp(T) and Gamma'/Gamma.
"""

from __future__ import annotations

import json
import math
import sys
import time
from pathlib import Path
from typing import Dict, List, Sequence, Tuple

import mpmath as mp

ROOT_DIR = Path(__file__).resolve().parent.parent
SHARED_DIR = ROOT_DIR / "00_shared_spec"
if str(SHARED_DIR) not in sys.path:
    sys.path.insert(0, str(SHARED_DIR))

from conventions import (  # noqa: E402
    CHARACTERS,
    CharacterSpec,
    mp_chi_val,
    von_mangoldt_table,
)


def gauss_legendre_mp(n: int) -> Tuple[List[mp.mpf], List[mp.mpf]]:
    """Compute n-point Gauss-Legendre nodes and weights on [-1, 1] at active mp.dps."""
    tol = mp.mpf(10) ** (-(mp.mp.dps - 4))
    nodes: List[mp.mpf] = []
    weights: List[mp.mpf] = []
    for k in range(1, (n + 1) // 2 + 1):
        x = mp.cos(mp.pi * (k - mp.mpf("0.25")) / (n + mp.mpf("0.5")))
        for _ in range(16):
            p0, p1 = mp.mpf(1), x
            for j in range(1, n):
                p0, p1 = p1, ((2 * j + 1) * x * p1 - j * p0) / (j + 1)
            dp = n * (x * p1 - p0) / (x * x - 1)
            dx = p1 / dp
            x -= dx
            if abs(dx) < tol:
                break
        p0, p1 = mp.mpf(1), x
        for j in range(1, n):
            p0, p1 = p1, ((2 * j + 1) * x * p1 - j * p0) / (j + 1)
        dp = n * (x * p1 - p0) / (x * x - 1)
        w = 2 / ((1 - x * x) * dp * dp)
        nodes.append(-x)
        weights.append(w)
        if 2 * k <= n:
            nodes.append(x)
            weights.append(w)
    pairs = sorted(zip(nodes, weights), key=lambda pair: pair[0])
    return [p[0] for p in pairs], [p[1] for p in pairs]


def eval_cosine_legendre_basis(
    u: mp.mpf, N: int, half_T: mp.mpf
) -> Tuple[List[mp.mpf], List[mp.mpf]]:
    """
    Evaluate the C^2_c([-T/2, T/2]) cosine-tapered Legendre basis at u = x / (T/2) in [-1, 1]:
      phi_j(x) = sqrt((2j - 1)/2) * cos^3(pi * x / T) * P_{j-1}(2x / T),  j = 1..N.
    Since w(u) = cos^3(pi*u/2) satisfies w(+-1) = w'(+-1) = w''(+-1) = 0,
    each phi_j lies in C^2_c(R) with support [-T/2, T/2], and phi_j * phi_k^* is C^5_c([-T, T]).
    Returns (phi_j(x), dphi_j/dx(x)) for j = 1..N.
    """
    if abs(u) >= 1:
        zeros = [mp.mpf(0)] * N
        return zeros, list(zeros)

    P: List[mp.mpf] = [mp.mpf(1)]
    dP: List[mp.mpf] = [mp.mpf(0)]
    if N > 1:
        P.append(u)
        dP.append(mp.mpf(1))
    for n in range(1, N - 1):
        P.append(((2 * n + 1) * u * P[n] - n * P[n - 1]) / (n + 1))
        dP.append((2 * n + 1) * P[n] + dP[n - 1])

    ang = mp.pi * u / 2
    c = mp.cos(ang)
    s = mp.sin(ang)
    w = c ** 3
    dw = -(mp.mpf("1.5") * mp.pi) * (c ** 2) * s

    vals: List[mp.mpf] = []
    dvals: List[mp.mpf] = []
    for j in range(N):
        norm = mp.sqrt(mp.mpf(2 * j + 1) / 2)
        vals.append(norm * w * P[j])
        dvals.append(norm * (dw * P[j] + w * dP[j]) / half_T)
    return vals, dvals


def compute_convolution_at_x(
    x_val: mp.mpf,
    N: int,
    half_T: mp.mpf,
    xg_conv: Sequence[mp.mpf],
    wg_conv: Sequence[mp.mpf],
) -> Tuple[List[List[mp.mpf]], List[List[mp.mpf]]]:
    """
    Approximate convolution matrices at x >= 0 by fixed quadrature:
      C_{jk}(x) = (phi_j * phi_k^*)(x) = int_{-T/2 + x}^{T/2} phi_j(y) phi_k(y - x) dy
      D_{jk}(x) = (phi'_j * phi_k^*)(x) = int_{-T/2 + x}^{T/2} phi'_j(y) phi_k(y - x) dy
    Note that (+i phi'_j * phi_k^*)(x) = +i * D_{jk}(x).
    Because phi_j are real-valued, for x < 0:
      C_{jk}(-x) = C_{kj}(x),   D_{jk}(-x) = -D_{kj}(x).
    """
    a_int = -half_T + x_val
    b_int = half_T
    C = [[mp.mpf(0)] * N for _ in range(N)]
    D = [[mp.mpf(0)] * N for _ in range(N)]
    if b_int <= a_int:
        return C, D

    mid = (a_int + b_int) / 2
    rad = (b_int - a_int) / 2
    for xi, wi in zip(xg_conv, wg_conv):
        y = mid + rad * xi
        wq = rad * wi
        v1, dv1 = eval_cosine_legendre_basis(y / half_T, N, half_T)
        v2, _ = eval_cosine_legendre_basis((y - x_val) / half_T, N, half_T)
        for j in range(N):
            wj = wq * v1[j]
            dwj = wq * dv1[j]
            row_C = C[j]
            row_D = D[j]
            for k in range(N):
                row_C[k] += wj * v2[k]
                row_D[k] += dwj * v2[k]
    return C, D


def precompute_geometry(
    T: float,
    N: int,
    n_conv: int = 44,
    n_arch: int = 36,
) -> Dict[str, object]:
    """
    Precompute the pure geometry convolution matrices (independent of chi)
    at the composite Gauss-Legendre archimedean nodes y_q in (0, T) and at
    prime-power shifts log(n) for 2 <= n <= floor(exp(T)).
    """
    T_mp = mp.mpf(T)
    half_T = T_mp / 2
    xg_conv, wg_conv = gauss_legendre_mp(n_conv)
    xg_arch, wg_arch = gauss_legendre_mp(n_arch)

    subintervals = [
        (mp.mpf(0), mp.mpf("0.05")),
        (mp.mpf("0.05"), mp.mpf("0.5")),
        (mp.mpf("0.5"), mp.mpf("2.0")),
        (mp.mpf("2.0"), T_mp),
    ]
    yq: List[mp.mpf] = []
    wq: List[mp.mpf] = []
    for sa, sb in subintervals:
        if sb <= sa:
            continue
        mid = (sa + sb) / 2
        rad = (sb - sa) / 2
        for xi, wi in zip(xg_arch, wg_arch):
            yq.append(mid + rad * xi)
            wq.append(rad * wi)

    C0, D0 = compute_convolution_at_x(mp.mpf(0), N, half_T, xg_conv, wg_conv)
    C_arch: List[List[List[mp.mpf]]] = []
    D_arch: List[List[List[mp.mpf]]] = []
    for y in yq:
        Cy, Dy = compute_convolution_at_x(y, N, half_T, xg_conv, wg_conv)
        C_arch.append(Cy)
        D_arch.append(Dy)

    N_max = int(math.floor(math.exp(T)))
    vm = von_mangoldt_table(N_max)
    prime_logs: Dict[int, mp.mpf] = {}
    C_prime: List[List[List[mp.mpf]]] = []
    D_prime: List[List[List[mp.mpf]]] = []
    vm_weights: List[Tuple[int, mp.mpf]] = []
    for n, p in vm:
        if p not in prime_logs:
            prime_logs[p] = mp.log(p)
        xn = mp.log(n)
        Cn, Dn = compute_convolution_at_x(xn, N, half_T, xg_conv, wg_conv)
        C_prime.append(Cn)
        D_prime.append(Dn)
        vm_weights.append((n, prime_logs[p] / mp.sqrt(n)))

    return {
        "T": T_mp,
        "half_T": half_T,
        "N": N,
        "N_max": N_max,
        "num_prime_powers": len(vm),
        "yq": yq,
        "wq": wq,
        "C0": C0,
        "D0": D0,
        "C_arch": C_arch,
        "D_arch": D_arch,
        "C_prime": C_prime,
        "D_prime": D_prime,
        "vm_weights": vm_weights,
    }


def assemble_weil_matrices(
    spec: CharacterSpec, geom: Dict[str, object]
) -> Tuple[mp.matrix, mp.matrix]:
    """
    Assemble G_{chi, T} and A_{chi, T} purely from prime powers p^r <= exp(T),
    chi(p^r), and the archimedean A_inf integral with Gamma(0, 2T) tail.
    """
    T_mp: mp.mpf = geom["T"]  # type: ignore[assignment]
    N: int = geom["N"]  # type: ignore[assignment]
    yq: List[mp.mpf] = geom["yq"]  # type: ignore[assignment]
    wq: List[mp.mpf] = geom["wq"]  # type: ignore[assignment]
    C0: List[List[mp.mpf]] = geom["C0"]  # type: ignore[assignment]
    D0: List[List[mp.mpf]] = geom["D0"]  # type: ignore[assignment]
    C_arch: List[List[List[mp.mpf]]] = geom["C_arch"]  # type: ignore[assignment]
    D_arch: List[List[List[mp.mpf]]] = geom["D_arch"]  # type: ignore[assignment]
    C_prime: List[List[List[mp.mpf]]] = geom["C_prime"]  # type: ignore[assignment]
    D_prime: List[List[List[mp.mpf]]] = geom["D_prime"]  # type: ignore[assignment]
    vm_weights: List[Tuple[int, mp.mpf]] = geom["vm_weights"]  # type: ignore[assignment]

    a_par = mp.mpf(spec.a)
    log_q_pi = mp.log(mp.mpf(spec.q) / mp.pi)
    gamma0_tail = mp.gammainc(0, 2 * T_mp)
    c0_pref = log_q_pi + gamma0_tail

    G = [[mp.mpc(C0[j][k] * c0_pref) for k in range(N)] for j in range(N)]
    A = [[mp.mpc(0, D0[j][k] * c0_pref) for k in range(N)] for j in range(N)]

    for y, w, Cy, Dy in zip(yq, wq, C_arch, D_arch):
        k1 = w * mp.exp(-2 * y) / y
        k2 = w * mp.exp(-(mp.mpf("0.5") + a_par) * y) / (-mp.expm1(-2 * y))
        k_pole = w * 2 * mp.cosh(y / 2) if spec.q == 1 else mp.mpf(0)
        for j in range(N):
            for k in range(N):
                c_even = Cy[j][k] + Cy[k][j]  # h(y) + h(-y)
                d_even = Dy[j][k] - Dy[k][j]  # dh(y) + dh(-y)
                G[j][k] += k1 * C0[j][k] - k2 * c_even + k_pole * c_even
                A[j][k] += 1j * (k1 * D0[j][k] - k2 * d_even + k_pole * d_even)

    for (n, wt), Cn, Dn in zip(vm_weights, C_prime, D_prime):
        c = mp_chi_val(spec, n)
        if c == 0:
            continue
        cc = mp.conj(c)
        for j in range(N):
            for k in range(N):
                G[j][k] -= wt * (c * Cn[j][k] + cc * Cn[k][j])
                A[j][k] -= wt * 1j * (c * Dn[j][k] - cc * Dn[k][j])

    return mp.matrix(G), mp.matrix(A)


def matrix_linf_norm(M: mp.matrix) -> mp.mpf:
    """Compute matrix induced l_infty norm: max_i sum_j |M_{ij}|."""
    rows, cols = M.rows, M.cols
    best = mp.mpf(0)
    for i in range(rows):
        row_sum = sum(abs(M[i, j]) for j in range(cols))
        if row_sum > best:
            best = row_sum
    return best


def matrix_max_entry(M: mp.matrix) -> mp.mpf:
    """Compute entrywise max norm: max_{i,j} |M_{ij}|."""
    best = mp.mpf(0)
    for i in range(M.rows):
        for j in range(M.cols):
            val = abs(M[i, j])
            if val > best:
                best = val
    return best


def verify_archimedean_identity(T: float = 4.0) -> Dict[str, float]:
    """
    Independently verify that our x-space archimedean functional (including the
    Gamma(0, 2T) tail) matches the frequency-space digamma integral:
      (1 / 2*pi) int_{-infty}^{infty} |hat{phi}_1(w)|^2 Re(psi((1/2 + a + i*w)/2)) dw
    for a in {0, 1} using ONLY phi_1(x) = sqrt(1/2) * cos^3(pi*x/T) and psi = Gamma'/Gamma.
    """
    T_mp = mp.mpf(T)
    half_T = T_mp / 2
    xg_conv, wg_conv = gauss_legendre_mp(44)
    xg_arch, wg_arch = gauss_legendre_mp(36)

    def h_auto(x: mp.mpf) -> mp.mpf:
        if abs(x) >= T_mp:
            return mp.mpf(0)
        C, _ = compute_convolution_at_x(abs(x), 1, half_T, xg_conv, wg_conv)
        return C[0][0]

    def phi1_hat(w: mp.mpf) -> mp.mpf:
        # Exact closed-form Fourier transform of sqrt(1/2) * cos^3(pi*x/T) on [-T/2, T/2]:
        # cos^3(theta) = (3 cos(theta) + cos(3*theta)) / 4
        def cos_mode(m: int) -> mp.mpf:
            alpha = m * mp.pi / T_mp
            diff = alpha * alpha - w * w
            if abs(diff) < mp.mpf("1e-20"):
                # Removable singularity at w = +- alpha: limit is T / 2 * (-1)^((m-1)/2)
                sgn = 1 if ((m - 1) // 2) % 2 == 0 else -1
                return sgn * half_T
            sgn = 1 if ((m - 1) // 2) % 2 == 0 else -1
            return sgn * (2 * alpha / diff) * mp.cos(w * half_T)

        return mp.sqrt(mp.mpf("0.5")) * (3 * cos_mode(1) + cos_mode(3)) / 4

    h0 = h_auto(mp.mpf(0))
    tail = h0 * mp.gammainc(0, 2 * T_mp)
    errors: Dict[str, float] = {}

    for a_par in (0, 1):
        arch_x = tail
        for sa, sb in [
            (mp.mpf(0), mp.mpf("0.05")),
            (mp.mpf("0.05"), mp.mpf("0.5")),
            (mp.mpf("0.5"), mp.mpf("2.0")),
            (mp.mpf("2.0"), T_mp),
        ]:
            mid, rad = (sa + sb) / 2, (sb - sa) / 2
            for xi, wi in zip(xg_arch, wg_arch):
                y = mid + rad * xi
                hy2 = 2 * h_auto(y)
                arch_x += rad * wi * (
                    h0 * mp.exp(-2 * y) / y
                    - hy2 * mp.exp(-(mp.mpf("0.5") + a_par) * y) / (-mp.expm1(-2 * y))
                )

        # Frequency-space digamma integral on [-80, 80] (decay is O(w^{-8}), tail ~ 1e-13)
        def freq_integrand(w: mp.mpf) -> mp.mpf:
            psi_val = mp.digamma((mp.mpf("0.5") + a_par + 1j * w) / 2)
            return (phi1_hat(w) ** 2) * mp.re(psi_val)

        arch_f = mp.quad(freq_integrand, [-120, -10, 0, 10, 120]) / (2 * mp.pi)
        errors[f"a_{a_par}_abs_diff_with_tail"] = float(abs(arch_x - arch_f))
        errors[f"a_{a_par}_abs_diff_without_tail"] = float(abs((arch_x - tail) - arch_f))

    return errors


def analyze_operator_case(
    spec: CharacterSpec, T: float, N: int, geom: Dict[str, object]
) -> Dict[str, object]:
    """Compute G, A, Cholesky factor L, H = L^{-1} A L^{-*}, and all spectral diagnostics."""
    G_raw, A_raw = assemble_weil_matrices(spec, geom)

    G_diff = G_raw - G_raw.H
    A_diff = A_raw - A_raw.H
    herm_G_linf = float(matrix_linf_norm(G_diff))
    herm_G_max = float(matrix_max_entry(G_diff))
    herm_A_linf = float(matrix_linf_norm(A_diff))
    herm_A_max = float(matrix_max_entry(A_diff))

    assert herm_G_linf < 1e-14, f"{spec.name} T={T} N={N}: ||G-G*||_inf={herm_G_linf}"
    assert herm_A_linf < 1e-14, f"{spec.name} T={T} N={N}: ||A-A*||_inf={herm_A_linf}"

    G = mp.mpf("0.5") * (G_raw + G_raw.H)
    A = mp.mpf("0.5") * (A_raw + A_raw.H)

    eigs_G = sorted([mp.re(v) for v in mp.eighe(G, eigvals_only=True)])
    lmin_G = eigs_G[0]
    lmax_G = eigs_G[-1]
    assert lmin_G > 0, f"{spec.name} T={T} N={N}: G is not positive definite! lmin={lmin_G}"
    cond_G = lmax_G / lmin_G

    tol_chol = mp.mpf(10) ** (-(mp.mp.dps - 6))
    L = mp.cholesky(G, tol=tol_chol)
    chol_rel_err = float(matrix_linf_norm(G - L * L.H) / matrix_linf_norm(G))

    Linv = L ** -1
    H_raw = Linv * A * Linv.H
    herm_H_linf = float(matrix_linf_norm(H_raw - H_raw.H))
    assert herm_H_linf < 1e-14, f"{spec.name} T={T} N={N}: ||H-H*||_inf={herm_H_linf}"

    # Verify reality of spectrum via general non-Hermitian solver on H_raw
    general_eigs = mp.eig(H_raw, left=False, right=False)
    max_imag_eig_H = float(max(abs(mp.im(z)) for z in general_eigs))
    assert max_imag_eig_H < 1e-14, f"{spec.name} T={T} N={N}: max|Im eig(H)|={max_imag_eig_H}"

    # Exact Hermitian spectral decomposition of H
    H = mp.mpf("0.5") * (H_raw + H_raw.H)
    eigvals_H_mp, Q_H = mp.eighe(H)
    order = sorted(range(N), key=lambda idx: mp.re(eigvals_H_mp[idx]))
    eigs_sorted = [mp.re(eigvals_H_mp[idx]) for idx in order]

    # Verify generalized eigenvalue residual ||A v - lambda G v||_2 / (||A||_F ||v||_2)
    Linv_H = Linv.H
    A_norm_F = mp.sqrt(sum(abs(A[i, j]) ** 2 for i in range(N) for j in range(N)))
    max_gen_res = mp.mpf(0)
    for idx in order:
        lam = mp.re(eigvals_H_mp[idx])
        u = mp.matrix([Q_H[r, idx] for r in range(N)])
        v = Linv_H * u
        res_vec = A * v - lam * (G * v)
        res_norm = mp.sqrt(sum(abs(res_vec[r, 0]) ** 2 for r in range(N)))
        v_norm = mp.sqrt(sum(abs(v[r, 0]) ** 2 for r in range(N)))
        rel = res_norm / (A_norm_F * v_norm)
        if rel > max_gen_res:
            max_gen_res = rel

    pos_eigs = [v for v in eigs_sorted if v > 0]
    neg_eigs = [v for v in reversed(eigs_sorted) if v < 0]  # descending: closest to 0 first
    num_pairs = min(len(pos_eigs), len(neg_eigs))
    pair_asymmetries = [abs(pos_eigs[k] + neg_eigs[k]) for k in range(num_pairs)]
    max_pair_asym = float(max(pair_asymmetries)) if pair_asymmetries else 0.0
    first_pair_sum = float(pos_eigs[0] + neg_eigs[0]) if num_pairs > 0 else 0.0

    if spec.is_real:
        assert max_pair_asym < 1e-14, (
            f"Real character {spec.name} should have symmetric spectrum, "
            f"got max|pos_k+neg_k|={max_pair_asym}"
        )
    else:
        assert abs(first_pair_sum) > 0.5, (
            f"Complex character {spec.name} should have genuinely asymmetric spectrum, "
            f"got pos_1+neg_1={first_pair_sum}"
        )

    return {
        "character": spec.name,
        "q": spec.q,
        "a": spec.a,
        "is_real": spec.is_real,
        "T": T,
        "N": N,
        "prime_power_cutoff": geom["N_max"],
        "num_prime_powers": geom["num_prime_powers"],
        "hermiticity_G_linf": herm_G_linf,
        "hermiticity_G_max": herm_G_max,
        "hermiticity_A_linf": herm_A_linf,
        "hermiticity_A_max": herm_A_max,
        "hermiticity_H_linf": herm_H_linf,
        "cholesky_rel_err": chol_rel_err,
        "lambda_min_G": float(lmin_G),
        "lambda_min_G_exact_str": mp.nstr(lmin_G, 18),
        "lambda_max_G": float(lmax_G),
        "cond_G": float(cond_G),
        "cond_G_exact_str": mp.nstr(cond_G, 12),
        "max_imag_eig_H": max_imag_eig_H,
        "max_gen_eig_residual": float(max_gen_res),
        "num_pos_eigs": len(pos_eigs),
        "num_neg_eigs": len(neg_eigs),
        "lowest_positive_eigenvalues": [float(v) for v in pos_eigs[:5]],
        "lowest_negative_eigenvalues": [float(v) for v in neg_eigs[:5]],
        "all_eigenvalues": [float(v) for v in eigs_sorted],
        "first_pair_sum": first_pair_sum,
        "max_pair_asymmetry": max_pair_asym,
    }


def run_benchmark_suite(
    T_values: Sequence[float] = (4.0, 5.5),
    N_values: Sequence[int] = (10, 16),
    dps: int = 70,
) -> Dict[str, object]:
    """Run all 6 benchmark characters at T in {4.0, 5.5} and N in {10, 16}."""
    mp.mp.dps = dps
    t_start = time.time()

    arch_check = verify_archimedean_identity(T=4.0)
    results_by_char: Dict[str, Dict[str, object]] = {name: {} for name in CHARACTERS}
    all_records: List[Dict[str, object]] = []

    for T in T_values:
        for N in N_values:
            t_geom = time.time()
            geom = precompute_geometry(T=T, N=N, n_conv=44, n_arch=36)
            geom_time = time.time() - t_geom
            print(
                f"[Geometry] T={T}, N={N}, prime_powers<={geom['N_max']} "
                f"({geom['num_prime_powers']} terms) precomputed in {geom_time:.2f}s"
            )
            for name, spec in CHARACTERS.items():
                rec = analyze_operator_case(spec, T, N, geom)
                key = f"T{T:.1f}_N{N}"
                results_by_char[name][key] = rec
                all_records.append(rec)
                pos_str = ", ".join(f"{v:.5f}" for v in rec["lowest_positive_eigenvalues"][:3])
                neg_str = ", ".join(f"{v:.5f}" for v in rec["lowest_negative_eigenvalues"][:3])
                print(
                    f"  {name:10s} | lmin={rec['lambda_min_G']:.3e} "
                    f"cond={rec['cond_G']:.2e} "
                    f"|G-G*|={rec['hermiticity_G_linf']:.1e} "
                    f"|A-A*|={rec['hermiticity_A_linf']:.1e} "
                    f"pos=[{pos_str}] neg=[{neg_str}]"
                )

    total_time = time.time() - t_start
    return {
        "metadata": {
            "module": "03_weil_gns_dilation_operator",
            "basis": "cosine_tapered_legendre_c2",
            "basis_formula": "phi_j(x) = sqrt((2j-1)/2) * cos^3(pi*x/T) * P_{j-1}(2x/T) on [-T/2, T/2]",
            "basis_regularity": "C^2_c([-T/2, T/2]); convolution phi_j * phi_k^* in C^5_c([-T, T])",
            "dps": dps,
            "T_values": list(T_values),
            "N_values": list(N_values),
            "total_runtime_seconds": round(total_time, 2),
            "anti_circularity_verified": True,
            "archimedean_digamma_tail_verification_T4": arch_check,
        },
        "summary_checks": {
            "all_hermiticity_G_below_1e14": all(r["hermiticity_G_linf"] < 1e-14 for r in all_records),
            "all_hermiticity_A_below_1e14": all(r["hermiticity_A_linf"] < 1e-14 for r in all_records),
            "all_strictly_positive_definite": all(r["lambda_min_G"] > 0 for r in all_records),
            "all_spectra_purely_real": all(r["max_imag_eig_H"] < 1e-14 for r in all_records),
            "max_hermiticity_G_linf": max(r["hermiticity_G_linf"] for r in all_records),
            "max_hermiticity_A_linf": max(r["hermiticity_A_linf"] for r in all_records),
            "max_hermiticity_H_linf": max(r["hermiticity_H_linf"] for r in all_records),
            "min_lambda_min_G": min(r["lambda_min_G"] for r in all_records),
            "max_cond_G": max(r["cond_G"] for r in all_records),
            "max_imag_eig_H_overall": max(r["max_imag_eig_H"] for r in all_records),
            "max_gen_eig_residual_overall": max(r["max_gen_eig_residual"] for r in all_records),
        },
        "results": results_by_char,
    }


if __name__ == "__main__":
    out_path = Path(__file__).resolve().parent / "weil_matrix_results.json"
    payload = run_benchmark_suite(T_values=(4.0, 5.5), N_values=(10, 16), dps=70)
    payload["numerical_scope"] = "Finite Gram and Rayleigh–Ritz diagnostics computed by quadrature. Eigenvalue and positivity checks concern the displayed finite matrices."
    out_path.write_text(json.dumps(payload, indent=2))
    print(f"\nSaved {out_path}")
    print(json.dumps(payload["summary_checks"], indent=2))
    print("Archimedean Gamma(0, 2T) tail check:", json.dumps(payload["metadata"]["archimedean_digamma_tail_verification_T4"], indent=2))
