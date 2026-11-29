# Figure sources and reproduction

## Figures in the proof guide

- The finite polynomial example pairs a double zero at ordinate 1 and a simple zero at ordinate 3 with eigenspaces of dimensions 2 and 1. [Zero multiplicity](zero-multiplicity.svg)
- At $T=8.5$, the four real characters have symmetric first branches, while the complex character modulo 5 gives $-4.133$ and $+6.184$ and the character modulo 7 gives $-6.201$ and $+4.356$. [Spectral branches](spectral-branches.svg)
- For the complex character modulo 5, both the positive-branch residual estimate and the error against the reference ordinate $6.18357819545$ reach their sampled minima at $T=7$ and increase at $T=8.5$. [Ritz residuals](ritz-residuals.svg)

The Ritz values are matched by rank within each sign branch after the numerical residual filter $\varepsilon\leq 2$. The reference samples come from sign changes, which can miss zeros. A rigorous error enclosure for the residual would require control of the numerical integration. The two Ritz figures read the [module 09 spectral data](../09_prime_only_spectral_numerics/prime_eigenvalues.json). Recreate them from the repository root using the Python standard library. [Plotting source](plot_ritz_comparison.py)

```sh
python3 -I research/13_figures/plot_ritz_comparison.py
```

## Manuscript figures

The figures compare finite operator spectra with reference zeros, examine the signs of Weil forms, and show how an assumed analytic bound enters a numerical model. Each PDF has a matching PNG. The [data manifest](figure_inputs.json) identifies the source tables, dense arrays, rendering libraries and published images. Its input paths are relative to `research/`.

| Figure | Data and interpretation |
| --- | --- |
| [Concrete potentials](fig_flagship_concrete_l2_dirac_potentials.pdf) | Modules 06 and 16 supply finite-section KGL and gauge calculations. Panel (c) adds synthetic quartets to the kernel. Panel (d) fits eight finite-interval levels using a smooth counting function and tapered prime sums, then overlays reference-zero errors. The fit uses a Neumann condition at 0 and Dirichlet condition at 1.35. The half-line spectral identification remains an analytic question. |
| [0. Kreĭn bifurcation](fig0_why_rh_holds_krein_ghost_bifurcation.pdf) | Module 15 perturbs finite matrix pencils with an inserted pair. Panel (c) compares a calculated wavepacket deficit with the chosen envelope $C_\chi e^{0.01T}$, where $C_\chi=\sqrt q(1+\log q)$. The intersections depend on these constants. The figure does not measure an arithmetic theta norm. |
| [1. positivity transfer](fig1_alpoge_to_hp_functor.pdf) | Module 02 computes Gram matrices for 24 steps of a finite Gaussian-integer lattice model. Module 01 calculates finite Riesz sums and a Landau threshold using a specified envelope with $C_0=1$. Extending this bound to all scales requires independent justification. |
| [2. prime spectra](fig2_prime_only_spectra_zeta_and_dirichlet.pdf) | Module 09 supplies finite Ritz values and KB residuals. The horizontal reference lines and error inset use separately supplied zero ordinates. Identifying a nearest spectral point does not establish a zero's index or multiplicity. |
| [3. Hermite–Biehler and phase](fig3_hermite_biehler_and_de_branges_phase.pdf) | Modules 05 and 06 evaluate completed functions on grids, extract phase crossings and plot a shifted ratio. The renderer sets the ratio modulus to 1 on the real axis using reflection. The boundary line is an analytic input. |
| [4. canonical Hamiltonian](fig4_canonical_hamiltonian_and_screw_kernel.pdf) | Module 06 supplies a sampled regularized kernel, reconstructed matrices and residuals for finite KGL and ODE computations. The inset reports the residual for the discretized equation. |
| [5. multiplicity and simplicity](fig5_fejer_weil_multiplicity_and_suzuki_simplicity.pdf) | Modules 04 and 07 supply windowed Fejér estimates, synthetic/natural multiplicity examples, and finite trace-power defects. The displayed simplicity radii depend on the moment and compression estimates. |
| [6. Dedekind splitting and spacings](fig6_dedekind_abelian_spectral_splitting.pdf) | Modules 08 and 10 supply factor zeros, branch counts, and completed-function comparisons. The staircase and histogram use sign changes of a real critical-line function. Panel (c) uses Cauchy reconstruction from the completed function. The two histograms have 199 and 185 spacings. The Wigner curves are reference distributions. |

## Reproducing the manuscript figures

The first command draws the figures from the supplied dense arrays and module tables. The second recalculates the dense arrays and compares selected samples with the same tables. Run either command from the repository root.

```sh
SOURCE_DATE_EPOCH=1795881600 OPENBLAS_NUM_THREADS=1 python3 research/13_figures/make_hp_figures.py --output-dir /tmp/hp-figures-replay
python3 research/13_figures/make_hp_figures.py --recompute --output-dir /tmp/hp-figures-recomputed
```

The published figures use the fixed epoch in the first command for PDF metadata. Rendering requires NumPy, SciPy and Matplotlib. Recalculating the dense arrays also uses mpmath, SymPy and the numerical methods in the contributing modules. For each rendering, the data manifest records the software versions and SHA-256 hashes of the inputs and figures. [Figure renderer](make_hp_figures.py) · [Earlier release figures](https://github.com/user8485720/hilbert-polya-conjecture/tree/796ef78a710d66e3d4901aaa5cce2903c110f5bf/13_figures)
