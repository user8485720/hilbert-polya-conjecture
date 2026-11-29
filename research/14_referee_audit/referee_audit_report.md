# Numerical checks on the spectral construction

A finite restriction of the Weil form can test both positivity and the sign convention for the dilation generator. The complex Dirichlet character modulo 5 is particularly informative. Its positive and negative branches have different magnitudes, so reversing the generator changes a directly observable quantity.

## The six-dimensional Weil form

Take six test functions on $[-2.5,2.5]$ with envelope $\cos^3(\pi x/5)$ and carrier frequencies $-15,-7,-4,4,7,15$. Their correlations have support in $[-5,5]$, so the arithmetic part of each matrix entry uses only the 47 prime powers below $e^5$. The independent calculation evaluates the explicit formula at 55 decimal working digits and solves $A v=\lambda G v$. Here $G$ is the Gram matrix of the restricted Weil form and $A$ represents the generator on the same tests.

| Character | Smallest eigenvalue of $G$ | Negative Ritz value nearest zero | Positive Ritz value nearest zero |
| --- | ---: | ---: | ---: |
| Riemann zeta | $8.23135\times10^{-11}$ | $-14.13472541$ | $14.13472541$ |
| Complex $\chi_5^{(1)}$ | $0.0381889$ | $-4.13290515$ | $6.18359030$ |

For zeta, the first positive Ritz value differs from the reference ordinate by about $2.7\times10^{-7}$. For $\chi_5^{(1)}$, the two quoted Ritz values have the signs and magnitudes of the reference ordinates $-4.13290371$ and $6.18357820$. Positivity here concerns the six-dimensional test space. A result for the completed operator would also have to control the form on the whole domain, convergence of the finite spectra, and spectral multiplicity. [Calculation and reference comparisons](audit_20261129.json)

## Completed functions and an off-line perturbation

For four characters, the sampled Hermite–Biehler margin $|E_\chi(z)|^2-|E_\chi^\#(z)|^2$ is positive at five points in the upper half-plane. Across these twenty evaluations the smallest margin is approximately $6.06\times10^{-7}$. This tests the completed-function formula at specified arguments. Positivity throughout the half-plane requires an analytic argument. [Numerical method](independent_hp_audit.py)

A different experiment inserts a conjugate pair at imaginary displacements $\pm0.20$ and evaluates the form on an odd wavepacket at scale $T=7.5$. The pair contributes approximately $-4.00747\times10^{-4}$. For zeta, the unperturbed arithmetic norm is approximately $4.99\times10^{-8}$, so this particular perturbation makes the norm negative. The calculation explains how an inserted pair changes the finite form. Excluding an actual off-line zero requires an arithmetic bound on the unperturbed family of tests. [Wavepacket and finite-section figures](../13_figures/README.md)

## Scope of the evidence

The source analysis follows selected function calls and searches for access to named reference-zero routines. Array contents, hardcoded ordinates, and mathematical assumptions require separate inspection. For example, the potential experiment includes four rounded ordinates in an Abel quadrature comparison. The eight-level potential fit uses a different input, a tapered prime counting formula. [Potential construction](../16_concrete_l2_dirac_schrodinger/concrete_l2_hamiltonians.py)

The interval calculations record finite matrices, points, residuals and precision settings. Their scope depends on which quantities have rigorous enclosures, including quadrature remainders and inputs to the reported intervals. The table above gives rounded computed values. [Interval diagnostics and limitations](../12_computer_certificates/)

The module 17 implication from a Rallis–theta bound to RH and Dirichlet GRH takes the witnesses `h_zeta_cap` and `h_dir_cap` as explicit hypotheses. The 29 November numerical report includes no fresh Lean kernel verification. The standalone Lean project has its own declarations, dependencies and verification procedure. [Conditional theorem statement](../17_lean4_formalization/HilbertPolyaAlpoge/MainTheorems.lean) · [Standalone formalization](../../lean/)

## Data and reproduction

The machine-readable records preserve the numerical values and their inputs for this edition and the earlier release. The figure manifest identifies the data behind the published plots. [29 November 2026 record](audit_20261129.json) · [Earlier release record](audit_final.json) · [Figure data manifest](../13_figures/figure_inputs.json)

From the repository root, the following commands recompute the finite diagnostics, check the pinned module 17 declarations, and write a new referee report. The numerical driver uses mpmath, the manuscript check uses pdflatex, and the formal check uses Lake and the Lean/Mathlib versions specified by the package.

```sh
python3 research/12_computer_certificates/run_all_certificates.py --diagnostics-only
(cd research/17_lean4_formalization && python3 verify_lean_proofs.py)
python3 research/14_referee_audit/independent_hp_audit.py --output /tmp/hp-audit.json
```
