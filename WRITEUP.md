# From zeros to an operator, and from primes to a spectral problem

A zero of order $m$ gives an $m$-dimensional eigenspace in the diagonal construction. An arithmetic construction asks a different question. Can the primes alone determine the ordinates and the dimensions of their eigenspaces? Self-adjointness would force the ordinates to be real if one could first identify every nontrivial zero, including any hypothetical zero off the critical line, with an eigenvalue.

## The exact operator

Write $P(s)$ for the nontrivial-zero predicate of the chosen function $L$. For a Dirichlet character the predicate in the standalone project uses the open critical strip. Let $Z$ be the set of distinct real $\gamma$ with $P(1/2+i\gamma)$ and let $m_\gamma$ be the analytic order of that zero. Define

$$
\mathcal H=\bigoplus_{\gamma\in Z}\mathbb C^{m_\gamma},\qquad
(Tu)_\gamma=\gamma u_\gamma,\qquad
D(T)=\left\{u\in\mathcal H:\sum_{\gamma\in Z}\gamma^2\|u_\gamma\|^2<\infty\right\}.
$$

Finite-support vectors give density, and real multiplication gives symmetry. Given $g\in\mathcal H$, each equation $(T\pm iI)u=g$ has the solution $u_\gamma=g_\gamma/(\gamma\pm i)$. Both $1/(\gamma\pm i)$ and $\gamma/(\gamma\pm i)$ have modulus at most one, so $u\in D(T)$. Both ranges are therefore the full Hilbert space. This proves self-adjointness on the stated domain. The eigenspace at $\gamma$ is precisely its coordinate block and has dimension $m_\gamma$. A zero of order three, for example, contributes three independent eigenvectors.

The embedded arithmetic result puts every nontrivial zero on the line, making this indexing exhaustive. For the reverse implication, suppose instead one is given a symmetric operator with the stated correspondence for *all* nontrivial zeros. For any zero $s=1/2+iz$, that correspondence supplies a nonzero eigenvector with eigenvalue $z$. Symmetry forces $z\in\mathbb R$ and hence $\operatorname{Re}s=1/2$. The exact equivalence holds for the repository's definition, which requires the zero/eigenvalue correspondence and the analytic multiplicities. [Realization predicate](lean/src/Statements.lean) · [Equivalence proof](lean/src/HilbertPolya.lean) · [Composition with the GRH core](lean/src/Main.lean)

## A zeta operator determined by prime moments

Evaluate the completed Euler product at $s=1/2+\sqrt w$ with $w>1/4$. The derivatives of its logarithm determine moments $p_k$. When $b_n=w^n p_{n+1}$ is a moment sequence of a positive measure on $[0,1]$, multiplication by the polynomial variable gives a self-adjoint tridiagonal operator. Each atom initially contributes one eigenvector. Subtract the traces of its powers from the corresponding moments and repeat. A zero of order $m$ survives exactly $m$ stages. The direct sum $J$ of these operators is positive, injective and trace class. With $A=(J^{-1}-wI)^{1/2}$ on its spectral domain, $A\oplus(-A)$ has the signed zeta ordinates as eigenvalues and $\det(I-t^2 A^{-2})=\xi(1/2+it)/\xi(1/2)$.

The definition needs no zero ordinates or orders. Its positive inner product follows from the inequalities $d_{n,j}=\sum_{\ell=0}^j(-1)^\ell\binom j\ell b_{n+\ell}\ge0$ at one fixed $w$. The companion proof derives all of them from the one-sided estimate for the weighted prime remainder and the zero-density theorem for auxiliary twists. It uses the explicit formula with a rational test in a complex parameter. A value with negative real part would give a pole with nonzero residue, while the centered prime integral extends holomorphically there. The determinant identity then gives the complete zeta spectrum. The argument uses the arithmetic inputs upstream of the repository’s GRH theorem. For the ordinary zeta prime sum alone, 32 enclosed moments prove positivity at every degree on $j\le2(n+1)$. Covering every fixed slope remains open in that argument. [Positivity proof](research/09_prime_only_spectral_numerics/prime_sum_positivity.md) · [Operator and determinant](research/09_prime_only_spectral_numerics/prime_moment_operator.md) · [Direct estimates on the untwisted sum](research/09_prime_only_spectral_numerics/untwisted_cone.md)

## Where the proposed arithmetic explanation needs a proof

**The Weil pairing.** Given the explicit-formula distribution $\mathcal T_\chi$, set $[f,g]_\chi=\mathcal T_\chi(f*g^*)$ on compactly supported smooth test functions. With the positive-exponent Fourier convention, $+i\,d/dx$ acts by multiplication by the real Fourier variable. Simultaneous translation leaves $f*g^*$ invariant. If the pairing is positive semidefinite, one can quotient by its null space and complete in its norm. Symmetry alone also holds for an indefinite pairing, in which a nonreal eigenvalue can have a nonzero vector of zero squared norm. Deriving positivity for the arithmetic pairing is therefore essential. [Arithmetic conventions](research/00_shared_spec/CONVENTIONS.md) · [Weil–GNS analysis](research/03_weil_gns_dilation_operator/)

**What the theta-lift argument supplies.** Positivity of a finite Gram matrix $\Theta^*\Theta$ supplies inequalities on its own space. An application to every Weil test function requires a map between the two spaces and an identity or controlled limit for their quadratic forms. Section 17's `ThetaPosData` contains a measure and a set of positive-mass points among its fields. The definition of `positivityTransfer` returns that supplied measure. The cap theorem in the same project proves that two growth inequalities at a hypothetical off-line zero are incompatible. At a zero already on the line its cap hypothesis is vacuous. Reading the hypotheses in these two declarations locates the missing arithmetic argument precisely. [Theta positivity definitions](research/17_lean4_formalization/HilbertPolyaAlpoge/AlpogeThetaPositivity.lean) · [Cap theorem](research/17_lean4_formalization/HilbertPolyaAlpoge/MainTheorems.lean) · [Arithmetic discussion](research/02_positivity_transfer_functor/) · [Kreĭn model](research/15_explanatory_krein_ghost_operator/)

**The Dirac candidate.** On a regular interval a sufficiently regular positive definite canonical Hamiltonian can be put in optical coordinates $s(t)=\int_0^t\sqrt{\det H(u)}\,du$ and gauged to a Dirac differential expression. For real data with an off-diagonal potential, its formal square has scalar partner potentials $w^2+w'$ and $w^2-w'$. To identify a global operator one must also determine the optical endpoint, the self-adjoint domain and its spectral data. There is a concrete obstruction for the implemented smoothed Toeplitz form. In the chapter's normalization its norm has a Lebesgue term $\|f\|_2^2$ in addition to a sum over atoms weighted by $m_\gamma\operatorname{sinc}^4(\gamma\delta/4)$ at smoothing width $\delta>0$. The target zero-counting measure is purely atomic with masses $m_\gamma$. The difference persists at the level of the exact forms, even with perfect numerical precision. A theorem relating the two spectral measures would be needed. [Canonical model](research/06_canonical_dirac_hamiltonians/) · [Gauge and boundary conditions](research/16_concrete_l2_dirac_schrodinger/)

**Multiplicity.** In scalar $L^2(\sum_\gamma m_\gamma\delta_\gamma)$, a single atom spans a one-dimensional eigenspace regardless of its mass. The prime-moment construction recovers the missing dimensions by trace subtraction. The graded Weil construction and the Suzuki compressions investigate this issue in the test-function models. [Trace subtraction](research/09_prime_only_spectral_numerics/prime_moment_operator.md#3-cyclic-jacobi-matrices-and-recovery-of-multiplicities) · [Graded Weil construction](research/04_multiplicity_obstruction_and_fock_lift/) · [Suzuki compressions](research/07_suzuki_compressions_simplicity/)

## A worked prime-side calculation

Take the complex character modulo five with $\chi(2)=i$. For a test window of width $T$, the explicit formula reduces its prime contribution to a sum over $p^k\leq e^T$. On a finite test basis $\phi_j$, form the Gram matrix $G$ from the Weil pairing and the moment matrix $A$ by applying $+i\,d/dx$ to the first test input. The Ritz equation is $Ac=\lambda Gc$. This computation has a built-in test for a sign error. The nearest positive and negative ordinates for this character have different magnitudes. [Fourier convention](research/00_shared_spec/CONVENTIONS.md) · [Galerkin assembly](research/09_prime_only_spectral_numerics/prime_only_hp_solver.py)

| Support width $T$ | Matrix dimension | Prime powers in the sum | First positive Ritz value | First negative Ritz value |
| ---: | ---: | ---: | ---: | ---: |
| 4.0 | 19 | 24 | 6.183578349 | −4.132903470 |
| 5.5 | 19 | 68 | 6.183578205 | −4.132904138 |
| 7.0 | 21 | 209 | 6.183578196 | −4.132903705 |
| 8.5 | 21 | 698 | 6.183578184 | −4.132903706 |

The table gives Ritz values to nine decimal places. At $T=8.5$, the reported positive value is about $1.14\times10^{-8}$ from the reference ordinate, while its residual estimate is about $1.48\times10^{-3}$. The much smaller observed error measures agreement with an independent numerical comparison. The residual alone neither certifies eight decimals nor identifies an individual eigenvalue. The observed error is smallest at $T=7$ among these four cases. [Full trajectories and reference provenance](research/09_prime_only_spectral_numerics/prime_eigenvalues.json)

![Positive-branch Ritz residual estimates and observed errors against the reference zero at four support widths for the complex character modulo five](research/13_figures/ritz-residuals.svg)

The vertical axis is logarithmic. Each point is one finite calculation. The residual estimates come from the moment matrices, while the observed errors use the reference ordinate after diagonalization. [Data and plotting source](research/13_figures/plot_ritz_comparison.py)

## How to read the numerical results

| Calculation | What the data can establish |
| --- | --- |
| Prime-side Ritz matrices | Assembly uses a bounded prime-power sum and archimedean terms. The comparison stage uses reference ordinates. Agreement on a finite window measures approximation quality. A continuum eigenvalue enclosure also requires validated matrix entries and residuals, spectral identification and, when naming an individual eigenvalue, its isolation. [Solver](research/09_prime_only_spectral_numerics/) |
| Hermite–Biehler and trace-power calculations | Complex values, finite positive matrices and trace-defect estimates probe specific parameters. A simplicity window requires rigorous enclosures for the full defect used in its inequality. [De Branges study](research/05_hermite_biehler_de_branges/) · [Trace-power study](research/07_suzuki_compressions_simplicity/) |
| Abelian splitting, determinants and higher rank | Factorization gives a comparison between the individual character spectra and their union. Several determinant and spacing calculations use $\xi$ or reference zeros as inputs. The higher-rank results have their own hypotheses. [Adelic examples](research/08_connes_adelic_spectral_triple/) · [Determinants and spacings](research/10_berry_keating_semiclassical_gue/) · [Higher rank](research/11_automorphic_gln_extension/) |
| C1–C7 | Inspect each predicate, its input, the precision of its arithmetic and the proof of any tail or quadrature bound. The C6 Mellin calculation and C7 WKB calculation give explicit remainder budgets. C6 also uses fixed-order quadratures for its carrier and Fourier computations, whose continuum errors still need bounds. The runner reports these finite checks separately from theorem-level certification. [Runner and checks](research/12_computer_certificates/) |
| Figures and referee checks | The plotted finite models include synthetic off-line modes, assumed envelopes, and post-hoc reference comparisons. The figure guide gives the data and mathematical interpretation for each panel. [Figures](research/13_figures/) · [Audit scope and provenance](research/14_referee_audit/referee_audit_report.md) |

## Verifying the source

Section 17's four-tier theorem takes GRH, spectral data, positivity of the particular form and finite-window estimates as arguments. The standalone project's master theorem combines the existence theorem with analytic and algebraic identities. Its Witten square and matrix gauge identities do not assert that the Dirac potential has the complete zeta spectrum. The actual theorem signatures and proof terms determine which hypotheses apply to each conclusion. [Section 17 declarations](research/17_lean4_formalization/HilbertPolyaAlpoge/MainTheorems.lean) · [Standalone master theorem](lean/src/SatisfyingHilbertPolya.lean)

Build and check the two projects separately. They pin Lean and Mathlib independently. The [README](README.md) gives the build commands and attribution for the embedded proof. For the finite checks, the [C1–C7 guide](research/12_computer_certificates/README.md) specifies the error budgets and the meaning of each exit code. The [referee report](research/14_referee_audit/referee_audit_report.md) records the scope of the independent checks. The chapters and figures are assembled by the [monograph source](paper/main.tex).
