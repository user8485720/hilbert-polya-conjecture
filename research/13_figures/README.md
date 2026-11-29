# Figure sources and reproduction

The eight PDF/PNG pairs illustrate finite operator calculations and comparisons with completed L-functions. Each row identifies the data source and the conclusions its panels support.

This edition re-rendered all eight figures in an isolated Linux environment from the released dense arrays and the module JSON files in this checkout. The [render manifest](figure_inputs.json) gives hashes for the 12 rendering inputs, the dense cache and all 16 output files. Input paths in this manifest are relative to `research/`. It also records the actual package versions. The [earlier figure set](https://github.com/user8485720/hilbert-polya-conjecture/tree/796ef78a710d66e3d4901aaa5cce2903c110f5bf/13_figures) preserves the original captions and images.

| Figure | Data and interpretation |
| --- | --- |
| Flagship, concrete potentials | Modules 06 and 16 supply finite-section KGL and gauge calculations. Panel (c) adds synthetic quartets to the kernel. Panel (d) fits eight finite-interval levels using a smooth counting function and tapered prime sums, then overlays reference-zero errors. The fit uses a Neumann condition at 0 and Dirichlet condition at 1.35. The half-line spectral identification remains an analytic question. |
| 0, Kreĭn bifurcation | Module 15 perturbs finite matrix pencils with an inserted pair. Panel (c) compares a calculated wavepacket deficit with the chosen envelope $C_\chi e^{0.01T}$, where $C_\chi=\sqrt q(1+\log q)$. The intersections depend on these constants. The figure does not measure an arithmetic theta norm. |
| 1, positivity transfer | Module 02 computes Gram matrices for 24 steps of a finite Gaussian-integer lattice model. Module 01 calculates finite Riesz sums and a Landau threshold using a specified envelope with $C_0=1$. Extending this bound to all scales requires independent justification. |
| 2, prime spectra | Module 09 supplies finite Ritz values and KB residuals. The horizontal reference lines and error inset use separately supplied zero ordinates. Identifying a nearest spectral point does not establish a zero's index or multiplicity. |
| 3, Hermite–Biehler and phase | Modules 05 and 06 evaluate completed functions on grids, extract phase crossings and plot a shifted ratio. The renderer sets the ratio modulus to 1 on the real axis using reflection. The boundary line is an analytic input. |
| 4, canonical Hamiltonian | Module 06 supplies a sampled regularized kernel, reconstructed matrices and residuals for finite KGL and ODE computations. The inset reports the residual for the discretized equation. |
| 5, multiplicity and simplicity | Modules 04 and 07 supply windowed Fejér estimates, synthetic/natural multiplicity examples, and finite trace-power defects. The displayed simplicity radii depend on the moment and compression estimates. |
| 6, Dedekind splitting and spacings | Modules 08 and 10 supply factor zeros, branch counts, and completed-function comparisons. The staircase and histogram use sign changes of a real critical-line function. Panel (c) uses Cauchy reconstruction from the completed function. The two histograms have 199 and 185 spacings. The Wigner curves are reference distributions. |

## Replay or recompute

From the repository root in the isolated execution environment, the first command reads the released dense arrays and the module JSON files. The second recalculates dense arrays and compares selected samples with the supplied module outputs. Both renderers still read module outputs. Reproducing those underlying numerical experiments requires running their own drivers.

```sh
python3 research/13_figures/make_hp_figures.py --output-dir /tmp/hp-figures-replay
python3 research/13_figures/make_hp_figures.py --recompute --output-dir /tmp/hp-figures-recomputed
```

Cached rendering uses NumPy, SciPy and Matplotlib. Dense regeneration also imports mpmath, SymPy and the helper modules listed in the [renderer](make_hp_figures.py). A successful run writes eight PDF/PNG pairs and `figure_inputs.json`, recording the input and output hashes, cache mode, and package versions. Regeneration also writes the new dense cache to the selected directory. The released dense cache has SHA-256 `2b3b41a52c1ce33fa0f05bf7cf464bb92f732eab957ad860647d9aee51fc69c9`. It has no original environment manifest. A replay can therefore check the plotted arrays and panels without promising identical file bytes across fonts or rendering-library versions.
