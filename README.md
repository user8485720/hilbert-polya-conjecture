# A Hilbert–Pólya operator for the zeros of zeta and Dirichlet L-functions

**The standalone Lean development constructs a self-adjoint operator whose eigenvalues are exactly the ordinates of the nontrivial zeros of the Riemann zeta function. Each zero contributes its analytic multiplicity.** The same construction works for every Dirichlet character, with zeros taken in the open critical strip. The arithmetic input is the Alpöge–Claude proof of Dirichlet GRH included in the repository. [Theorem](lean/src/Main.lean) · [Operator and proof](lean/src/HilbertPolya.lean) · [Technical writeup](WRITEUP.md) · [Manuscript (PDF)](paper/main.pdf)

**For zeta, the Euler product also determines an exact operator.** Derivatives at a single real point determine a sequence of moments. Orthogonalizing polynomials gives a tridiagonal matrix, and subtracting its traces recovers the extra eigenvectors at a multiple zero. The definition takes prime powers and the gamma factor as inputs. The proof that the construction works in every degree uses positivity equivalent to RH, supplied here by the repository’s arithmetic theorem. A direct proof of positivity from the prime sums would give an independent spectral explanation. [Construction and determinant](research/09_prime_only_spectral_numerics/prime_moment_operator.md) · [Proved positivity ranges](research/09_prime_only_spectral_numerics/prime_positivity_region.md)

## The operator

Write a zero as $\rho=\tfrac12+i\gamma$, and let $m_\gamma$ denote its order. For each distinct ordinate take a copy of $\mathbb C^{m_\gamma}$. On their Hilbert direct sum define

$$
(Tu)_\gamma=\gamma u_\gamma,\qquad
D(T)=\left\{u\in\mathcal H:\sum_\gamma \gamma^2\lVert u_\gamma\rVert^2<\infty\right\}.
$$

The domain matters because the ordinates are unbounded. Both equations $(T\pm iI)u=g$ can be solved one coordinate at a time by division by $\gamma\pm i$. The solution lies in $D(T)$ for every $g\in\mathcal H$. Together with density and symmetry this proves self-adjointness. If a zero has order three, its block has three independent eigenvectors. Putting mass three on a single scalar coordinate would give only one. [Realization predicate](lean/src/Statements.lean) · [Multiplicity proof](lean/src/HilbertPolya.lean)

![A polynomial with a double zero at ordinate one and a simple zero at ordinate three gives a diagonal operator with entries one, one and three](research/13_figures/zero-multiplicity.svg)

In this finite example, two coordinate directions have eigenvalue $1$. This is how the diagonal construction retains the order of a zero.

The principal declarations in the [Lean project](lean/README.md) are

```lean
hilbertPolya : HilbertPolyaConjecture
generalizedHilbertPolya : GeneralizedHilbertPolyaConjecture

hilbertPolya_iff_riemannHypothesis :
  HilbertPolyaConjecture ↔ RiemannHypothesis

generalizedHilbertPolya_iff_dirichletGRH :
  GeneralizedHilbertPolyaConjecture ↔ DirichletLZerosOnLine
```

## Proof guide

| Step | Argument and source |
| --- | --- |
| Put every zero on the line | The arithmetic development proves nonvanishing to the right of the critical line. The functional equation gives the statement for zeros throughout the open strip. [Arithmetic theorem](lean/src/New/Main.lean) |
| Build the operator and recover multiplicity | The index contains one copy of an ordinate per unit of analytic order. The full domain gives both resolvent ranges, and restriction to a coordinate block computes the dimension of each eigenspace. [Construction](lean/src/HilbertPolya.lean) |
| Derive RH from a spectral realization | Given a nontrivial zero $s=1/2+iz$, the spectral correspondence gives an eigenvector with eigenvalue $z$. Symmetry forces $z$ to be real. This direction starts from a realization accounting for **every** zero. [Converse and equivalence](lean/src/HilbertPolya.lean) |
| Prove positivity directly from primes | For the zeta Jacobi model, positivity at every degree of one fixed moment sequence suffices. The explicit formula controls an infinite range. For the Weil pairing, the existing theta-lift argument still takes a positive measure as input. [Moment inequalities](research/09_prime_only_spectral_numerics/prime_positivity_region.md) · [Theta-lift hypotheses](research/17_lean4_formalization/HilbertPolyaAlpoge/AlpogeThetaPositivity.lean) |

## What twelve prime moments recover

At $s=16$, a sum over 604 prime powers through 4096 and a bound on its tail certify twelve moments. They determine a six-point quadrature and, using critical-line verification through height 1000, place the first positive zeta ordinate in **$(14.134722,14.134802)$** and prove it is simple. The calculation uses no tabulated ordinates. A separate theta-kernel count checks the identification. [Moment calculation](research/09_prime_only_spectral_numerics/prime_moment_operator.md#a-six-point-quadrature-and-the-first-zeta-ordinate) · [Independent zero count](research/09_prime_only_spectral_numerics/first_zero_rouche.md)

## What the primes recover numerically

The Galerkin experiment uses compactly supported test functions. At support width $T$ only prime powers $p^k\le e^T$ enter the prime sum. The solver assembles the Gram and moment matrices, solves a finite eigenvalue problem, then compares the Ritz values with reference zeros. The complex character modulo five gives a particularly clear test of the sign convention. Its closest positive and negative ordinates are approximately $+6.184$ and $-4.133$, so reflecting one branch would visibly miss the other. [Solver](research/09_prime_only_spectral_numerics/prime_only_hp_solver.py) · [Recorded values](research/09_prime_only_spectral_numerics/prime_eigenvalues.json) · [Figure guide](research/13_figures/README.md)

At $T=8.5$, the positive Ritz value for this character is $6.183578184$. It differs from the reference ordinate by about $1.14\times10^{-8}$, while its numerical residual estimate is about $1.48\times10^{-3}$. The [worked example](WRITEUP.md#a-worked-prime-side-calculation) gives all four window sizes.

![Nearest negative and positive Ritz ordinates for six characters, showing symmetric real-character pairs and asymmetric complex-character pairs](research/13_figures/spectral-branches.svg)

The open circles are reference ordinates. The filled points are Ritz values computed from primes. At this scale they overlap. The [residual comparison](WRITEUP.md#a-worked-prime-side-calculation) shows the difference at a scale where it can be measured.

## Reproduce the checks

Both Lean projects pin Lean 4.35.0 and Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`. From the repository root, the following commands build and inspect the standalone theorem and the separate conditional library. The verifiers check the toolchain, build the package, and inspect the expected axiom declarations. [Standalone build guide](lean/README.md) · [Standalone manifest](lean/lake-manifest.json) · [Section 17 manifest](research/17_lean4_formalization/lake-manifest.json)

```sh
(cd lean && python3 verify_standalone.py)
(cd research/17_lean4_formalization && python3 verify_lean_proofs.py)
python3 -I research/09_prime_only_spectral_numerics/certify_euler_moments.py
python3 -I research/09_prime_only_spectral_numerics/first_zero_rouche.py
python3 research/12_computer_certificates/run_all_certificates.py --diagnostics-only
python3 research/14_referee_audit/independent_hp_audit.py
```

The [numerical methods](research/12_computer_certificates/README.md) describe the matrix, quadrature and residual calculations. The [verification report](research/14_referee_audit/referee_audit_report.md) gives the scope of the available evidence. For the analytical chapters, see the [research guide](research/README.md) and [manuscript source](paper/main.tex). The embedded GRH proof has its own [attribution](lean/NOTICE) and [license](lean/LICENSE).
