# Finite numerical checks C1–C7

C1 tests positivity of ten $8\times8$ Weil matrices, one for each of five characters at support parameters $T=4$ and $T=5.5$. Every matrix has positive pivots. The smallest reported lower bound for a least eigenvalue exceeds $2.24\times10^{-16}$. C2 tests five characters at 26 real points and 12 upper-half-plane points each. Every sampled phase derivative is positive, and the smallest lower bound for a sampled Hermite–Biehler margin exceeds $6.99\times10^{-9}$. Extending these conclusions to every test function or every point requires a separate argument. [C1–C2 results](cert_partA.json)

C3–C7 cover screw-function and trace-power comparisons, finite operator spectra, theta Gram matrices, model Landau barriers, perturbed carrier matrices, and Dirac gauge and WKB calculations. The individual records identify the inputs and give the measured values. [C3–C7 results](cert_partB.json) · [Scope of each check](section_certificates.tex)

## Running the checks

From the repository root, run the following command with Python 3, mpmath, NumPy, SciPy and SymPy installed. Use the interpreter with assertions enabled.

```sh
python3 research/12_computer_certificates/run_all_certificates.py --diagnostics-only
```

Add `--part-a` for C1–C2 or `--part-b` for C3–C7. A full run writes both part files and the combined summary. A partial run updates the selected part file. When comparing results across files, matching `run_id` values identify outputs from the same invocation.

| Outcome | Default mode | `--diagnostics-only` |
| --- | --- | --- |
| Every selected finite check passes, theorem-level certification remains open | Exit 2 | Exit 0 |
| A selected check fails, returns an invalid result or raises an error | Exit 1 | Exit 1 |

The combined record contains the individual measurements under `certificates.Cn.diagnostic`, along with source hashes and dependency versions. For a completed run, `diagnostics_passed` gives the result of the selected finite checks. The separate `certification_status` field gives the status of the associated theorem-level claim. [Combined results](certificates_summary.json)

## Interpreting bounds

Decimal endpoints and their binary64 lower and upper bounds are rounded outwards. In C1 and C2, `width_digits` measures the width of the serialized interval relative to its midpoint when it excludes zero, and its absolute width when it contains zero. A strictly positive lower endpoint establishes a sign once all arithmetic and truncation errors are enclosed. A residual interval containing zero is compatible with both an exact identity and a small nonzero residual.

**Spectral isolation.** C3 compares trace-power bounds with a root near a supplied starting value. Identifying that root as the lowest requires ordering information. C4 uses a supplied spectral gap in its Kato–Temple intervals. Agreement with a nearby root leaves the gap as a hypothesis. [C3 source](cert_03_suzuki_simplicity.py) · [C4 source](cert_04_prime_operator_spectra.py)

**Carrier and Mellin calculations.** C6 bounds the Euler–Maclaurin remainder of each Mellin sum separately in each residue class, using the periodic Bernoulli bound. Its carrier matrices and Fourier transforms also use finite quadrature. The 64-point Fourier sum omits the quadrature remainder, and the small-diagonal series uses fixed padding. A conclusion about the numbers of positive and negative eigenvalues of the continuum operator would require bounds on those errors. [C6 source](cert_06_krein_ghost_elimination.py)

**WKB quadrature.** C7 removes the turning-point singularity and uses four Gauss–Legendre panels of order 80. For a positive turning point $s$, the transformed integrand before scaling is

$$
g(z)=z^2\sqrt{H(4sz^2)},\qquad H(w)=\int_0^1 e^{-vw}\,dv.
$$

The nearest possible square-root singularity has imaginary distance $\sqrt{\pi/(4s)}$ from the real axis. C7 checks that the chosen radius $R$ lies below this distance. On each disk of radius $R$ about the integration segment, $|g|\le M=(1+R)^2e^{2sR^2}$. Cauchy's derivative estimate and the Gauss–Legendre remainder then bound the error on a panel of half-length $h$ and order $n$ by

$$
\frac{2hM}{(2n+1)\binom{2n}{n}^2}\left(\frac{2h}{R}\right)^{2n}.
$$

The reported remainder sums the four panel bounds before multiplication by the known prefactor. [C7 source](cert_07_concrete_l2_dirac_gauge.py)
