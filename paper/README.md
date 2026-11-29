# Hilbert–Pólya operators for zeta and Dirichlet L-functions

The [manuscript (PDF)](main.pdf) opens with the self-adjoint diagonal operator and the proof of its spectral multiplicities. The later chapters investigate whether one can construct the same spectrum directly from the arithmetic of the primes. The [short proof guide](../lean/README.md) links the existence theorem to its Lean declarations.

| To read about | Start with |
| --- | --- |
| The exact operator, its domain and both resolvent ranges | [Opening theorem](sections/sec00_intro.tex) |
| The passage from a one-sided prime estimate to a positive Weil form | [Arithmetic estimate](../research/01_alpoge_grh_architecture/section_alpoge_architecture.tex) · [Positivity](../research/02_positivity_transfer_functor/section_positivity_transfer.tex) |
| The finite Dirac model and its spectral measure | [Canonical systems](../research/06_canonical_dirac_hamiltonians/section_canonical_systems.tex) · [Dirac gauge](../research/16_concrete_l2_dirac_schrodinger/section_concrete_l2_hamiltonians.tex) |
| What the finite matrices recover | [Prime-derived Ritz values](../research/09_prime_only_spectral_numerics/section_prime_numerics.tex) · [Numerical methods](../research/12_computer_certificates/section_certificates.tex) |
| The spectral identification for the Dirac candidate | [Conclusion](sections/sec13_conclusion.tex) |

A companion note constructs a zeta operator from Euler-product moments. The one-sided estimate for weighted prime sums and the auxiliary twist theorem supply positivity in every degree. Trace subtraction recovers analytic multiplicities and the resulting operator has the completed zeta function as its paired determinant. [Construction](../research/09_prime_only_spectral_numerics/prime_moment_operator.md) · [Arithmetic positivity proof](../research/09_prime_only_spectral_numerics/prime_sum_positivity.md)

To typeset the paper from the repository root with pdfLaTeX, run

```sh
cd paper
pdflatex -no-shell-escape -halt-on-error main.tex
pdflatex -no-shell-escape -halt-on-error main.tex
pdflatex -no-shell-escape -halt-on-error main.tex
```

The [master source](main.tex) includes the chapters and figure PDFs by relative path. The [figure guide](../research/13_figures/README.md) describes the data and rendering instructions.
