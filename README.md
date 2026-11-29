# A Hilbert–Pólya operator for the zeros of zeta and Dirichlet L-functions

**The standalone Lean development constructs a self-adjoint operator whose eigenvalues are exactly the ordinates of the nontrivial zeros of the Riemann zeta function. Each zero contributes its analytic multiplicity.** The same construction works for every Dirichlet character, with zeros taken in the open critical strip. The arithmetic input is the Alpöge–Claude proof of Dirichlet GRH included in the repository. [Theorem](lean/src/Main.lean) · [Operator and proof](lean/src/HilbertPolya.lean) · [Technical writeup](WRITEUP.md) · [Manuscript (PDF)](paper/main.pdf)

**Can the operator itself explain why all the zeros lie on the critical line?** The proved operator uses the zeros to define its coordinates. The second part of the project starts from the primes and asks whether the same spectrum emerges. A finite prime sum already produces matrices whose eigenvalues approximate individual zero ordinates. The outstanding problem is to identify the spectrum of a single self-adjoint arithmetic operator, with its domain and multiplicities, over the whole critical strip. [Prime-side construction](research/09_prime_only_spectral_numerics/section_prime_numerics.tex) · [Positivity argument](research/02_positivity_transfer_functor/section_positivity_transfer.tex) · [Proof obligations](WRITEUP.md#where-the-proposed-arithmetic-explanation-needs-a-proof)

## The operator

Write a zero as $\rho=\tfrac12+i\gamma$, and let $m_\gamma$ denote its order. For each distinct ordinate take a copy of $\mathbb C^{m_\gamma}$. On their Hilbert direct sum define

$$
(Tu)_\gamma=\gamma u_\gamma,\qquad
D(T)=\left\{u\in\mathcal H:\sum_\gamma \gamma^2\lVert u_\gamma\rVert^2<\infty\right\}.
$$

The domain matters because the ordinates are unbounded. Both equations $(T\pm iI)u=g$ can be solved one coordinate at a time by division by $\gamma\pm i$. The solution lies in $D(T)$ for every $g\in\mathcal H$. Together with density and symmetry this proves self-adjointness. If a zero has order three, its block has three independent eigenvectors. Putting mass three on a single scalar coordinate would give only one. [Realization predicate](lean/src/Statements.lean) · [Multiplicity proof](lean/src/HilbertPolya.lean)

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
| Locate the missing arithmetic step | The Weil pairing exists on test functions before one knows its sign. Section 17 takes a positive spectral measure as input. An independent operator proof would have to obtain positivity for that very pairing from the prime-side arithmetic and establish spectral completeness. [Positive measure in Lean](research/17_lean4_formalization/HilbertPolyaAlpoge/AlpogeThetaPositivity.lean) · [Growth-bound hypotheses](research/17_lean4_formalization/HilbertPolyaAlpoge/MainTheorems.lean) |

## What the primes recover numerically

The Galerkin experiment uses compactly supported test functions. At support width $T$ only prime powers $p^k\le e^T$ enter the prime sum. The solver assembles the Gram and moment matrices, solves a finite eigenvalue problem, then compares the Ritz values with reference zeros. The complex character modulo five gives a particularly clear test of the sign convention. Its closest positive and negative ordinates are approximately $+6.184$ and $-4.133$, so reflecting one branch would visibly miss the other. [Solver](research/09_prime_only_spectral_numerics/prime_only_hp_solver.py) · [Recorded values](research/09_prime_only_spectral_numerics/prime_eigenvalues.json) · [Figure guide](research/13_figures/README.md)

At $T=8.5$, the positive Ritz value for this character is $6.183578184$. It differs from the reference ordinate by about $1.14\times10^{-8}$, while its numerical residual estimate is about $1.48\times10^{-3}$. The [worked example](WRITEUP.md#a-worked-prime-side-calculation) gives all four window sizes.

![Finite Ritz spectra at four prime cutoffs for zeta and three Dirichlet characters](research/13_figures/fig2_prime_only_spectra_zeta_and_dirichlet.png)

The horizontal lines are reference ordinates. The points and error bars come from the finite prime-side calculation. The [figure guide](research/13_figures/README.md) identifies the inputs to each panel.

## Reproduce the checks

Both Lean projects pin Lean 4.35.0 and Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`. From the repository root, the following commands build and inspect the standalone theorem and the separate conditional library. The verifiers check the toolchain, build the package, and inspect the expected axiom declarations. [Standalone build guide](lean/README.md) · [Standalone manifest](lean/lake-manifest.json) · [Section 17 manifest](research/17_lean4_formalization/lake-manifest.json)

```sh
(cd lean && python3 verify_standalone.py)
(cd research/17_lean4_formalization && python3 verify_lean_proofs.py)
python3 research/12_computer_certificates/run_all_certificates.py --diagnostics-only
python3 research/14_referee_audit/independent_hp_audit.py
```

All seven finite numerical checks and five reporting regressions passed in the audit VM. The C1–C7 reports record the source hashes and run identifier. The last full Lean kernel results are historical. The audit tested the two verifiers with valid and invalid compiler responses. The [research guide](research/README.md) maps the analytical chapters, code and numerical evidence. [Numerical checks](research/12_computer_certificates/) · [Referee report](research/14_referee_audit/referee_audit_report.md) · [Monograph source](paper/main.tex) · [GRH attribution](lean/NOTICE) · [License](lean/LICENSE)
