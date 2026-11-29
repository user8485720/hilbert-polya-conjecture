# A Hilbert–Pólya operator for the zeros of zeta and Dirichlet L-functions

The aim is to construct a self-adjoint operator from the primes whose spectrum explains why the zeros lie on the critical line. Prime dilations of an integer-counting function give two commuting self-adjoint operators. For a nontrivial zero $\rho$, they record its ordinate and its signed horizontal displacement, with its multiplicity,
$$
 H\longleftrightarrow\Im\rho,\qquad D\longleftrightarrow\Re\rho-\tfrac12.
$$
**The open step in the prime-first construction is to prove $D=0$ from ordinary prime sums.** The construction establishes this through height 117 on a 74-dimensional subspace. On the full space, a single additive edge measures $D$, and correlations of additive shifts of the Liouville function recover its positive spectral subspace. [Full dilation spectrum](research/09_prime_only_spectral_numerics/full_dilation_spectrum.md) · [Singular values from the Euler product](research/09_prime_only_spectral_numerics/singular_dilation_determinants.md) · [Certified finite operator](research/09_prime_only_spectral_numerics/real_axis_operator.md#the-finite-operator-through-height-117)

**The standalone Lean development constructs a self-adjoint operator whose eigenvalues are exactly the ordinates of the nontrivial zeros of the Riemann zeta function. Each zero contributes its analytic multiplicity.** The same construction works for every Dirichlet character, with zeros taken in the open critical strip. The arithmetic input is the Alpöge–Claude proof of Dirichlet GRH included in the repository. [Theorem](lean/src/Main.lean) · [Operator and proof](lean/src/HilbertPolya.lean) · [Technical writeup](WRITEUP.md) · [Manuscript (PDF)](paper/main.pdf)

**For zeta, the Euler product also determines an exact operator.** Derivatives at one real point determine its moments. Orthogonalizing polynomials gives a tridiagonal matrix, and subtracting traces recovers the extra eigenvectors at a multiple zero. A companion proof obtains positivity in every degree from the repository’s one-sided prime estimate and its auxiliary quadratic-twist theorem. It then identifies the operator determinant with the completed zeta function. The construction and the positivity transfer are written proofs. [Positivity from prime sums](research/09_prime_only_spectral_numerics/prime_sum_positivity.md) · [Operator and multiplicities](research/09_prime_only_spectral_numerics/prime_moment_operator.md)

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
| Prove positivity for the zeta moment operator | Subtract the continuous main term from a weighted prime sum. Two integrations by parts put the remainder under an integrable bound. An auxiliary twist then lets the explicit formula exclude a negative contribution to each moment test. [Prime-sum proof](research/09_prime_only_spectral_numerics/prime_sum_positivity.md) · [Scope of the untwisted argument](research/09_prime_only_spectral_numerics/prime_sum_positivity.md#the-untwisted-prime-sum) |

## What the untwisted Euler product recovers

At $s=16$, 604 prime powers through 4096 and an explicit tail bound certify a six-point quadrature from twelve moments. With 32 moments, the untwisted calculation isolates the first two simple zeta zeros. Interpolating 521 real Euler products locates 37 critical-line sign changes below height 117. A sixteenth-power sum proves that these zeros are simple and exhaust that range, and gives strict positivity at every degree for $j\le55(n+1)$. The first ordinate lies in $(14.134723,14.134735)$. A separate calculation counts this zero using the theta kernel. [Untwisted proof](research/09_prime_only_spectral_numerics/untwisted_cone.md) · [Twelve-moment quadrature](research/09_prime_only_spectral_numerics/prime_moment_operator.md#a-six-point-quadrature-and-the-first-zeta-ordinate) · [Independent zero count](research/09_prime_only_spectral_numerics/first_zero_rouche.md)

The published verification of zeta zeros through height $3\cdot10^{12}$ gives strict positivity at every degree throughout $j/(n+1)\le (3\cdot10^{12}-8)^2/(961/4)$, a slope above $3.74\cdot10^{22}$. [Finite-height theorem](research/09_prime_only_spectral_numerics/prime_positivity_region.md#what-a-verified-finite-height-gives-at-all-degrees)

For an open set of slopes $j/(n+1)$ of positive lower asymptotic density, the untwisted differences are strictly positive at every degree. The proof bounds the largest negative contribution of each conjugate pair using unconditional spacing and mean-square estimates for ordinary zeta. A local matrix of ordinary prime sums detects a single off-line pair at a nearby half-integer height. Proving its lower eigenvalue bound at every grid point would establish positivity on every fixed cone. [Local prime matrix](research/09_prime_only_spectral_numerics/local_prime_matrix.md) · [Large-slope positivity theorem](research/09_prime_only_spectral_numerics/prime_positivity_region.md#positivity-on-intervals-at-arbitrarily-large-slopes)

The remaining question is whether the ordinary primes force positivity at every slope. Write $\theta(t)=\sum_{p\le t}\log p$ over primes. Integrating the positive part of $(\theta(t)-t)/\sqrt t$ against $dt/t$ on $[X,2X\log X]$ gives a test whose growth exponent equals the supremum of the distances of the zeros from the critical line. A subpower upper bound along any unbounded sequence of these intervals would suffice. A Möbius divisor estimate accounts for the main term $t$ with root-mean-square error $O(\sqrt Y/\log^2 Y)$ on each block $[Y,2Y]$. The remaining signed sum involves quotients $t/j$ with $j\ll Y^{1/3}(\log Y)^6$. [Ordinary prime criterion](research/09_prime_only_spectral_numerics/prime_sum_positivity.md#a-one-sided-integral-over-a-finite-interval-of-ordinary-primes) · [Möbius divisor estimates](research/09_prime_only_spectral_numerics/mobius_prime_bounds.md) · [Gaussian prime sums](research/09_prime_only_spectral_numerics/gaussian_prime_pairs.md#a-single-arithmetic-progression-and-ordinary-primes-suffice)

The same smoothed ordinary prime sum is recovered, with root-mean-square error $O(\sqrt{X\log X})$, from squared Frobenius traces on elliptic curves of analytic and algebraic rank zero. The Liouville function gives another arithmetic test through its square-divisor identity. [Rank-zero elliptic curve average](research/09_prime_only_spectral_numerics/prime_sum_positivity.md#an-ordinary-prime-sum-from-rank-zero-elliptic-curves) · [Liouville sums and correlations](research/09_prime_only_spectral_numerics/liouville_correlations.md)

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
python3 -I research/09_prime_only_spectral_numerics/certify_euler_moments.py --untwisted-cone
python3 research/09_prime_only_spectral_numerics/certify_interpolated_cone.py
python3 research/09_prime_only_spectral_numerics/certify_hardy_compression.py
python3 -I research/09_prime_only_spectral_numerics/first_zero_rouche.py
python3 research/12_computer_certificates/run_all_certificates.py --diagnostics-only
python3 research/14_referee_audit/independent_hp_audit.py
```

The [numerical methods](research/12_computer_certificates/README.md) describe the matrix, quadrature and residual calculations. The [verification report](research/14_referee_audit/referee_audit_report.md) gives the scope of the available evidence. For the analytical chapters, see the [research guide](research/README.md) and [manuscript source](paper/main.tex). The embedded GRH proof has its own [attribution](lean/NOTICE) and [license](lean/LICENSE).
