"""
Shared mathematical conventions, primitive Dirichlet characters, completed
L-functions xi_chi(z), and purely arithmetic Guinand-Weil explicit-formula
distributions T_chi(h) for the Hilbert-Polya adaptation of Alpoge's GRH proof.

Fourier and character conventions:
1. Spectral variable: s = 1/2 + i*z, so L(1/2 + i*gamma, chi) = 0 <=> xi_chi(gamma) = 0.
2. Spectral xi-function:
   - q = 1: Lambda(s, chi_0) = 0.5 * s * (s - 1) * pi^(-s/2) * Gamma(s/2) * zeta(s), eps = 1.
   - q > 1 (primitive mod q, chi(-1) = (-1)^a, a in {0, 1}):
     Lambda(s, chi) = (q/pi)^((s+a)/2) * Gamma((s+a)/2) * L(s, chi),
     Lambda(s, chi) = eps(chi) * Lambda(1 - s, conj(chi)), eps(chi) = tau(chi) / (i^a * sqrt(q)),
     xi_chi(z) = eps(chi)^(-1/2) * Lambda(1/2 + i*z, chi),
     with sign of eps(chi)^(-1/2) fixed so Re(xi_chi(0)) > 0 when xi_chi(0) != 0.
   - Reality identity for every primitive character:
     conj(xi_chi(conj(z))) = xi_chi(z). Thus xi_chi(x) is real for real x.
3. Fourier transform and involution:
   - hat{h}(z) = int_{-infty}^{infty} h(x) * exp(+i*z*x) dx.
   - h^*(x) = conj(h(-x))  =>  hat{h_1 * h_2^*}(z) = hat{h_1}(z) * conj(hat{h_2}(conj(z))).
   - Unitary shift (U_t h)(x) = h(x - t)  =>  hat{U_t h}(z) = exp(+i*z*t) * hat{h}(z).
   - Self-adjoint generator: D_chi = +i * d/dx  =>  hat{D_chi h}(gamma) = +gamma * hat{h}(gamma).
4. Guinand-Weil functional in arithmetic form:
   T_chi(h) = h(0) * log(q/pi) + A_inf(h; a_chi) + delta_{q,1} * int h(x) * 2*cosh(x/2) dx
              - sum_{n>=2} (Lambda(n)/sqrt(n)) * (chi(n)*h(+log n) + conj(chi(n))*h(-log n)).
"""

from __future__ import annotations

import json
import math
from dataclasses import dataclass
from pathlib import Path
from typing import Callable, Dict, List, Optional, Tuple

import mpmath as mp


@dataclass(frozen=True)
class CharacterSpec:
    name: str
    q: int
    a: int  # parity: chi(-1) = (-1)^a
    values: Tuple[complex, ...]  # chi(r) for r = 0..q-1
    is_real: bool
    description: str

    def eval(self, n: int) -> complex:
        return self.values[n % self.q]


def build_character_catalog() -> Dict[str, CharacterSpec]:
    """Return the six benchmark primitive Dirichlet characters."""
    omega3 = complex(mp.exp(2j * mp.pi / 3))
    # For q=7, 3 is a primitive root: 3^0=1, 3^1=3, 3^2=2, 3^3=6=-1, 3^4=4, 3^5=5.
    # Cubic even character: chi_7^(1)(3) = exp(2*pi*i/3) => chi(-1) = chi(3^3) = 1 (a=0).
    chi7_vals = [0j] * 7
    pow3 = 1
    for k in range(6):
        chi7_vals[pow3] = omega3 ** k
        pow3 = (pow3 * 3) % 7

    return {
        "zeta": CharacterSpec(
            name="zeta",
            q=1,
            a=0,
            values=(1 + 0j,),
            is_real=True,
            description="Riemann zeta function (q=1, trivial character, a=0)",
        ),
        "chi_m3": CharacterSpec(
            name="chi_m3",
            q=3,
            a=1,
            values=(0 + 0j, 1 + 0j, -1 + 0j),
            is_real=True,
            description="Odd real Kronecker character (-3/.), q=3, a=1",
        ),
        "chi_m4": CharacterSpec(
            name="chi_m4",
            q=4,
            a=1,
            values=(0 + 0j, 1 + 0j, 0 + 0j, -1 + 0j),
            is_real=True,
            description="Odd real character mod 4 (-4/.), q=4, a=1",
        ),
        "chi_5_real": CharacterSpec(
            name="chi_5_real",
            q=5,
            a=0,
            values=(0 + 0j, 1 + 0j, -1 + 0j, -1 + 0j, 1 + 0j),
            is_real=True,
            description="Even real Legendre character (./5), q=5, a=0",
        ),
        "chi_5_1": CharacterSpec(
            name="chi_5_1",
            q=5,
            a=1,
            values=(0 + 0j, 1 + 0j, 1j, -1j, -1 + 0j),
            is_real=False,
            description="Odd complex primitive character mod 5 with chi(2)=+i, q=5, a=1",
        ),
        "chi_7_1": CharacterSpec(
            name="chi_7_1",
            q=7,
            a=0,
            values=tuple(chi7_vals),
            is_real=False,
            description="Even complex primitive cubic character mod 7 with chi(3)=exp(2pi i/3), q=7, a=0",
        ),
    }


CHARACTERS = build_character_catalog()


def mp_chi_val(spec: CharacterSpec, n: int) -> mp.mpc:
    """High-precision algebraic evaluation of chi(n) in mpmath."""
    r = n % spec.q
    if spec.q == 1:
        return mp.mpf(1)
    if spec.name == "chi_m3":
        return mp.mpf(0 if r == 0 else (1 if r == 1 else -1))
    if spec.name == "chi_m4":
        return mp.mpf(0 if r % 2 == 0 else (1 if r == 1 else -1))
    if spec.name == "chi_5_real":
        return mp.mpf({0: 0, 1: 1, 2: -1, 3: -1, 4: 1}[r])
    if spec.name == "chi_5_1":
        return {
            0: mp.mpc(0),
            1: mp.mpc(1),
            2: mp.mpc(0, 1),
            3: mp.mpc(0, -1),
            4: mp.mpc(-1),
        }[r]
    if spec.name == "chi_7_1":
        if r == 0:
            return mp.mpc(0)
        # 3^k mod 7
        exps = {1: 0, 3: 1, 2: 2, 6: 3, 4: 4, 5: 5}
        k = exps[r] % 3
        return mp.exp(2j * mp.pi * k / 3)
    raise ValueError(f"Unknown character {spec.name}")


def gauss_sum_mp(spec: CharacterSpec) -> mp.mpc:
    if spec.q == 1:
        return mp.mpc(1)
    s = mp.mpc(0)
    for r in range(1, spec.q):
        s += mp_chi_val(spec, r) * mp.exp(2j * mp.pi * r / spec.q)
    return s


def root_number_mp(spec: CharacterSpec) -> mp.mpc:
    if spec.q == 1:
        return mp.mpc(1)
    tau = gauss_sum_mp(spec)
    return tau / ((mp.mpc(0, 1) ** spec.a) * mp.sqrt(spec.q))


def dirichlet_L_mp(spec: CharacterSpec, s: mp.mpc) -> mp.mpc:
    """Exact analytic continuation of L(s, chi) via Hurwitz zeta."""
    s = mp.mpc(s)
    if spec.q == 1:
        return mp.zeta(s)
    q = spec.q
    if s == 1:
        # The Hurwitz poles cancel because a nonprincipal character sums to zero.
        return -mp.fsum(mp_chi_val(spec, r) * mp.digamma(mp.mpf(r) / q)
                        for r in range(1, q)) / q
    total = mp.mpc(0)
    for r in range(1, q):
        c = mp_chi_val(spec, r)
        if c != 0:
            total += c * mp.zeta(s, mp.mpf(r) / q)
    return total * (mp.mpf(q) ** (-s))


def completed_Lambda_mp(spec: CharacterSpec, s: mp.mpc) -> mp.mpc:
    s = mp.mpc(s)
    if s.real < mp.mpf("0.5"):
        return root_number_mp(spec) * mp.conj(completed_Lambda_mp(spec, 1 - mp.conj(s)))
    if spec.q == 1:
        if s == 1:
            return mp.mpf("0.5")
        return mp.mpf("0.5") * s * (s - 1) * (mp.pi ** (-s / 2)) * mp.gamma(s / 2) * mp.zeta(s)
    a = spec.a
    return ((mp.mpf(spec.q) / mp.pi) ** ((s + a) / 2)) * mp.gamma((s + a) / 2) * dirichlet_L_mp(spec, s)


def _eps_inv_sqrt_mp(spec: CharacterSpec) -> mp.mpc:
    if spec.q == 1:
        return mp.mpc(1)
    eps = root_number_mp(spec)
    u = 1 / mp.sqrt(eps)
    # Fix branch sign so xi_chi(0) > 0 when Lambda(1/2, chi) != 0
    val0 = u * completed_Lambda_mp(spec, mp.mpf("0.5"))
    if mp.re(val0) < 0:
        u = -u
    return u


def xi_chi_mp(spec: CharacterSpec, z: mp.mpc) -> mp.mpc:
    """
    Spectral entire function xi_chi(z) = eps(chi)^(-1/2) * Lambda(1/2 + i*z, chi).
    Strictly real on R for ALL primitive characters (real or complex).
    """
    z = mp.mpc(z)
    u = _eps_inv_sqrt_mp(spec)
    return u * completed_Lambda_mp(spec, mp.mpf("0.5") + 1j * z)


def von_mangoldt_table(N_max: int) -> List[Tuple[int, int]]:
    """Return list of (n, base_prime_p) for prime powers 2 <= n <= N_max."""
    if N_max < 2:
        return []
    is_prime = [True] * (N_max + 1)
    is_prime[0] = is_prime[1] = False
    for p in range(2, int(math.isqrt(N_max)) + 1):
        if is_prime[p]:
            for m in range(p * p, N_max + 1, p):
                is_prime[m] = False
    entries: List[Tuple[int, int]] = []
    for p in range(2, N_max + 1):
        if is_prime[p]:
            pk = p
            while pk <= N_max:
                entries.append((pk, p))
                pk *= p
    entries.sort()
    return entries


def A_inf_freq(spec: CharacterSpec, h_hat: Callable[[mp.mpc], mp.mpc], W_max: float = 120.0) -> mp.mpc:
    """
    Frequency-space archimedean term:
      (1 / 2*pi) * int_{-infty}^{infty} hat{h}(w) * Re(psi((1/2 + a + i*w)/2)) dw
    """
    a = spec.a

    def integrand(w: mp.mpf) -> mp.mpc:
        w_m = mp.mpf(w)
        psi_val = mp.digamma((mp.mpf("0.5") + a + 1j * w_m) / 2)
        return h_hat(w_m) * mp.re(psi_val)

    return mp.quad(integrand, [-W_max, 0, W_max]) / (2 * mp.pi)


def A_inf_xspace(spec: CharacterSpec, h: Callable[[mp.mpf], mp.mpc], T_max: float = 20.0) -> mp.mpc:
    """
    Physical x-space archimedean term for h supported (or negligible) outside [-T_max, T_max]:
      int_0^{T_max} ( h(0)*exp(-2y)/y - (h(y)+h(-y))*exp(-(1/2+a)*y)/(1-exp(-2y)) ) dy
      + h(0) * Gamma(0, 2*T_max)
    The Gamma(0, 2*T_max) tail = int_{T_max}^{infty} h(0)*exp(-2y)/y dy contributes at finite support widths, including the windows used in the numerical examples.
    """
    a = spec.a
    if not mp.isfinite(T_max) or T_max <= 0:
        raise ValueError("T_max must be finite and positive")
    h0 = h(mp.mpf(0))

    def integrand(y: mp.mpf) -> mp.mpc:
        y = mp.mpf(y)
        if y == 0 or y < mp.eps:
            return h0 * (mp.mpf(a) - mp.mpf("2.5"))
        term1 = h0 * mp.exp(-2 * y) / y
        term2 = (h(y) + h(-y)) * mp.exp(-(mp.mpf("0.5") + a) * y) / (-mp.expm1(-2 * y))
        return term1 - term2

    pts = [mp.mpf(0), mp.mpf("0.01"), mp.mpf("0.2"), mp.mpf("1.5")]
    pts = [p for p in pts if p < T_max] + [mp.mpf(T_max)]
    return mp.quad(integrand, pts) + h0 * mp.gammainc(0, 2 * mp.mpf(T_max))


def T_chi_arithmetic(
    spec: CharacterSpec,
    h: Callable[[mp.mpf], mp.mpc],
    T_supp: float,
    use_xspace_arch: bool = True,
    h_hat: Optional[Callable[[mp.mpc], mp.mpc]] = None,
) -> mp.mpc:
    """
    Evaluate the purely arithmetic Guinand-Weil distribution T_chi(h)
    for h supported in [-T_supp, T_supp] (or negligibly small outside).
    Uses the conductor, parity, pole contribution, archimedean term, and prime powers p^r <= exp(T_supp).
    """
    val = h(mp.mpf(0)) * mp.log(mp.mpf(spec.q) / mp.pi)
    if use_xspace_arch:
        val += A_inf_xspace(spec, h, T_max=T_supp)
    else:
        if h_hat is None:
            raise ValueError("frequency-space quadrature requires h_hat")
        val += A_inf_freq(spec, h_hat)

    if spec.q == 1:
        pole_int = mp.quad(lambda x: h(x) * 2 * mp.cosh(x / 2), [-T_supp, 0, T_supp])
        val += pole_int

    N_max = int(math.floor(math.exp(T_supp)))
    vm = von_mangoldt_table(N_max)
    prime_logs: Dict[int, mp.mpf] = {}
    prime_sum = mp.mpc(0)
    for n, p in vm:
        if p not in prime_logs:
            prime_logs[p] = mp.log(p)
        lam_n = prime_logs[p]
        xn = mp.log(n)
        c = mp_chi_val(spec, n)
        if c != 0:
            prime_sum += (lam_n / mp.sqrt(n)) * (c * h(xn) + mp.conj(c) * h(-xn))
    val -= prime_sum
    return val


def find_l_zeros(
    spec: CharacterSpec,
    t_min: float,
    t_max: float,
    step: float = 0.05,
    dps: int = 50,
) -> List[mp.mpf]:
    """
    For post-hoc comparison, sample sign-changing zeros in [t_min, t_max]
    using sign changes of xi_chi on R. Even zeros or close pairs may be missed.
    """
    if not all(map(mp.isfinite, (t_min, t_max, step))) or step <= 0 or t_max < t_min:
        raise ValueError("require finite endpoints, t_min <= t_max and step > 0")
    if dps < 8:
        raise ValueError("dps must be at least 8")
    with mp.workdps(dps):
        xs: List[mp.mpf] = []
        vals: List[mp.mpf] = []
        n_steps = int(math.ceil((t_max - t_min) / step))
        for k in range(n_steps + 1):
            x = mp.mpf(t_min) + k * mp.mpf(step)
            if x > t_max:
                x = mp.mpf(t_max)
            xs.append(x)
            vals.append(mp.re(xi_chi_mp(spec, x)))

        roots: List[mp.mpf] = []
        for k in range(len(xs) - 1):
            v1, v2 = vals[k], vals[k + 1]
            if v1 == 0:
                roots.append(xs[k])
            elif v1 * v2 < 0:
                root = mp.findroot(
                    lambda t: mp.re(xi_chi_mp(spec, t)),
                    (xs[k], xs[k + 1]),
                    solver="anderson",
                    tol=mp.mpf(10) ** (-(dps - 5)),
                )
                roots.append(mp.re(root))
        if vals[-1] == 0:
            roots.append(xs[-1])
        # Adjacent sign-changing intervals are disjoint; preserve close distinct roots.
        dedup: List[mp.mpf] = []
        for r in roots:
            if not dedup or r != dedup[-1]:
                dedup.append(r)
        return dedup



def verify_all_conventions() -> Dict[str, object]:
    mp.mp.dps = 55
    report: Dict[str, object] = {"dps": 55, "characters": {}}
    sigma = mp.mpf("0.45")
    x0 = mp.mpf("0.15")
    lam0 = mp.mpf("1.3")

    def h_test(x: mp.mpf) -> mp.mpc:
        return mp.exp(-((x - x0) ** 2) / (2 * sigma ** 2)) * mp.exp(-1j * lam0 * x)

    def h_hat_test(z: mp.mpc) -> mp.mpc:
        w = z - lam0
        return mp.sqrt(2 * mp.pi) * sigma * mp.exp(1j * w * x0) * mp.exp(-(sigma ** 2) * (w ** 2) / 2)

    for name, spec in CHARACTERS.items():
        # 1. Check reality of xi_chi on R (complex test points x = -7.3, +4.2, +11.7)
        max_imag_xi = max(abs(mp.im(xi_chi_mp(spec, mp.mpf(pt)))) for pt in [-7.3, -1.7, 0.4, 4.2, 11.7])

        # 2. Find zeros in [-60, 60] for validation
        zeros = find_l_zeros(spec, -60.0, 60.0, step=0.1, dps=55)
        pos_zeros = [z for z in zeros if z > 0]
        neg_zeros = [z for z in zeros if z < 0]

        # 3. Check explicit formula T_chi(h) == sum_gamma h_hat(gamma)
        # Note: for T_supp = 6.0, exp(-(6.0)^2/(2*0.45^2)) ~ 1e-39.
        T_arith_x = T_chi_arithmetic(spec, h_test, T_supp=6.0, use_xspace_arch=True)
        T_arith_f = T_chi_arithmetic(spec, h_test, T_supp=6.0, use_xspace_arch=False, h_hat=h_hat_test)
        zero_sum = sum(h_hat_test(z) for z in zeros)

        err_x = abs(T_arith_x - zero_sum)
        err_f = abs(T_arith_f - zero_sum)

        report["characters"][name] = {
            "q": spec.q,
            "a": spec.a,
            "is_real": spec.is_real,
            "eps_chi": [float(mp.re(root_number_mp(spec))), float(mp.im(root_number_mp(spec)))],
            "max_imag_xi_on_R": float(max_imag_xi),
            "num_zeros_in_m60_60": len(zeros),
            "first_5_pos_zeros": [mp.nstr(z, 30) for z in pos_zeros[:5]],
            "first_5_neg_zeros_desc": [mp.nstr(z, 30) for z in sorted(neg_zeros, reverse=True)[:5]],
            "T_arith_xspace": [mp.nstr(mp.re(T_arith_x), 25), mp.nstr(mp.im(T_arith_x), 25)],
            "T_arith_freq": [mp.nstr(mp.re(T_arith_f), 25), mp.nstr(mp.im(T_arith_f), 25)],
            "zero_sum": [mp.nstr(mp.re(zero_sum), 25), mp.nstr(mp.im(zero_sum), 25)],
            "abs_err_xspace_vs_zeros": float(err_x),
            "abs_err_freq_vs_zeros": float(err_f),
            "abs_err_xspace_vs_freq": float(abs(T_arith_x - T_arith_f)),
        }
    return report


if __name__ == "__main__":
    out_dir = Path(__file__).resolve().parent
    rep = verify_all_conventions()
    (out_dir / "reference_zeros_for_validation_only.json").write_text(
        json.dumps(rep, indent=2)
    )
    print(json.dumps({
        k: {
            "max_imag_xi": v["max_imag_xi_on_R"],
            "err_x_vs_zeros": v["abs_err_xspace_vs_zeros"],
            "err_f_vs_zeros": v["abs_err_freq_vs_zeros"],
            "first_pos": v["first_5_pos_zeros"][:2],
            "first_neg": v["first_5_neg_zeros_desc"][:2],
        }
        for k, v in rep["characters"].items()
    }, indent=2))
