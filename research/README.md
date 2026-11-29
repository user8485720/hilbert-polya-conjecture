# Arithmetic approaches to the Hilbert–Pólya problem

A spectral proof of RH would begin with an operator defined from arithmetic data. It would establish self-adjointness and then show that every nontrivial zero occurs as a spectral parameter, with its analytic order. The [standalone proof](../lean/README.md) supplies an exact operator using the zeros. These studies ask which parts of the construction can instead be recovered from primes, test functions and theta lifts.

## The analytical questions

| Question | Where to read |
| --- | --- |
| How can prime powers determine the full zeta spectrum? | The [Jacobi construction](09_prime_only_spectral_numerics/prime_moment_operator.md) gives the domain and multiplicities. The [all-degree proof](09_prime_only_spectral_numerics/prime_sum_positivity.md) uses a weighted prime estimate and an auxiliary character family. The [untwisted calculation](09_prime_only_spectral_numerics/untwisted_cone.md) uses real Euler-product samples and a fourteenth-power sum to prove strict positivity for $j\le40(n+1)$ at every degree. |
| What arithmetic estimate is available? | The one-sided prime estimate and its use in Landau's argument are stated in the [arithmetic chapter](01_alpoge_grh_architecture/section_alpoge_architecture.tex). The [positivity chapter](02_positivity_transfer_functor/section_positivity_transfer.tex) explains how positivity follows once the zeros are known to lie on the line. |
| When does differentiation on test functions give a Hilbert-space operator? | The [Weil–GNS chapter](03_weil_gns_dilation_operator/section_weil_gns.tex) constructs the generator from a positive pairing. The [Kreĭn chapter](15_explanatory_krein_ghost_operator/section_why_rh_holds.tex) examines the indefinite pairing and the growth estimate that would exclude a nonreal spectral parameter. |
| How can an eigenspace remember a multiple zero? | The [multiplicity chapter](04_multiplicity_obstruction_and_fock_lift/section_multiplicity_fock.tex) explains the loss of dimension in the scalar construction and the graded repair. The [compression study](07_suzuki_compressions_simplicity/) gives the trace-defect inequality that would certify simplicity on a specified interval. |
| Can a differential operator recover the full spectrum? | The [de Branges chapter](05_hermite_biehler_de_branges/), [canonical-system construction](06_canonical_dirac_hamiltonians/section_canonical_systems.tex) and [Dirac model](16_concrete_l2_dirac_schrodinger/) connect entire functions to a first-order system. The smoothed construction has an additional continuous contribution to its spectral measure. |
| Which steps carry over to other spectral models? | The [adelic study](08_connes_adelic_spectral_triple/) examines abelian factorization. The [Berry–Keating study](10_berry_keating_semiclassical_gue/) computes what the dilation model and its counting law can reproduce. The [automorphic study](11_automorphic_gln_extension/) states the additional hypotheses in higher rank. |

## Computations and verification

The [shared conventions](00_shared_spec/CONVENTIONS.md) fix the Fourier sign and the benchmark characters. The [Ritz solver](09_prime_only_spectral_numerics/prime_only_hp_solver.py) constructs finite matrices from the prime and archimedean terms. The [worked example](../WRITEUP.md#a-worked-prime-side-calculation) follows one complex character through the comparison with reference zeros.

For reproducibility, the [figure guide](13_figures/README.md) traces each plot to its data. The [numerical checks](12_computer_certificates/README.md) describe the finite predicates, error bounds and run records. The [referee report](14_referee_audit/referee_audit_report.md) explains which claims those checks support. The [structural Lean library](17_lean4_formalization/HilbertPolyaAlpoge/MainTheorems.lean) gives the exact hypotheses of the conditional operator theorems.

The numeric prefixes are stable study identifiers. The [compiled paper](../paper/main.pdf) orders the material by argument. In the original release these same directories were located at the repository root.
