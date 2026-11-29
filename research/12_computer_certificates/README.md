# Running and reading the finite diagnostics

The filenames C1–C7 identify seven numerical programs. Their individual predicates and remaining mathematical assumptions are listed in [the paper section](section_certificates.tex). Current manifests live in this directory. The [upstream snapshots](historical/README.md) preserve the previous generator's original output and precision labels.

The [November 29 verified guest run](certificates_summary.json) completed all seven finite diagnostics under run ID `e241d632-2632-4f26-b7d0-c936df4367d6`. Both part manifests carry that ID. The guest also passed all five regression tests. The full run records `certification_status: not_established`.

In a suitable execution environment with Python, mpmath, NumPy, SciPy and SymPy available, invoke the finite checks from the repository root.

```sh
python3 research/12_computer_certificates/run_all_certificates.py --diagnostics-only
```

The full invocation produces the full summary and both part manifests with a shared run ID. An invocation with `--part-a` (C1–C2) or `--part-b` (C3–C7) only refreshes that part. Check the run ID before combining records. The runner serializes writers, starts each module in a fresh process, and writes reports atomically. It records source hashes relative to this directory, including the shared conventions module, and records the Python and dependency versions. Exceptions and malformed, missing, or nonfinite results fail the run. Optimized Python disables assertions, so the diagnostic runner rejects it.

| Result | Default exit | With `--diagnostics-only` |
| --- | --- | --- |
| All selected finite checks pass, theorem-level certification open | 2 | 0 |
| A selected check fails, errors or lacks a valid result | 1 | 1 |

A checked-in `run_status` of `not_run` records that no revised result is available. A stopped process can leave `in_progress`. The `diagnostics_passed` field gives the conjunction of all selected checks only once a run finishes. Program results appear under `certificates.Cn.diagnostic`. They contain the finite measurements and local assertions. An absent, stale or incomplete run supplies no positive evidence.

A small independent regression suite exercises scoped exit codes, stale reports, malformed payloads, disabled assertions and directed endpoint formatting. Run it with `python3 research/12_computer_certificates/tests/test_reporting.py -v`.

## Reading interval output

Decimal endpoint strings round outwards from the exact binary endpoint. Binary64 lower and upper bounds are separately rounded outwards. In C1 and C2, `width_digits` describes the serialized bounds, with relative width away from zero and absolute width for intervals containing zero. A printed midpoint, working precision, or small width alone supplies no error bound for an omitted term.

Some finite predicates admit explicit interval arguments. For example, a strictly positive Hermitian LDL pivot sequence proves positive definiteness once the input matrix entries have valid enclosures and Hermiticity is known by construction. For C2, an established interval for a sampled margin with positive lower endpoint settles its sign there. A residual that encloses zero permits both equality and small nonzero values, so the gauge and identity diagnostics report this weaker event.

The revised C6 Mellin sums use the periodic Bernoulli bound for the Euler–Maclaurin remainder, summed separately over residue classes. Other C6 computations still use finite quadrature for carrier matrix entries and Fourier transforms. The 64-point Fourier sum has no truncation term, and the small-diagonal series adds fixed padding. Rounded nodes and weights alone cannot bound the missing integral error in these cases. The C6 output therefore does not certify continuum carrier inertias. The C4 Kato–Temple windows use explicitly supplied isolation gaps. Testing agreement with a seeded root does not independently verify the gap.

The C7 WKB comparison uses four order-80 Gauss–Legendre panels after removing a turning-point singularity. For each sample, put s equal to the positive turning point. The unscaled integrand is z² times the square root of H(4sz²), where H(w) is the integral of exp(−vw) over 0 ≤ v ≤ 1. Its possible square-root singularities have imaginary distance at least sqrt(π/(4s)) from the real axis. The code checks that the selected Cauchy radius R is smaller than that distance. The integrand is bounded by M = (1+R)² exp(2sR²) on the radius-R disks about the integration segment. For one panel of half-length h and order n, Cauchy's derivative estimate and the classical Gauss–Legendre remainder give an integral error at most 2h M (2h/R)^(2n) / ((2n+1) binomial(2n,n)²). The reported per-sample bound includes all four panels before multiplication by the known prefactor.
