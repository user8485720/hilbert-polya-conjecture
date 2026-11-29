# A self-adjoint operator for zeta and Dirichlet zeros

**For the Riemann zeta function and for every Dirichlet character, Lean constructs a self-adjoint operator whose eigenvalues are exactly the ordinates of the selected zeros, with their analytic multiplicities.** For zeta the theorem selects all nontrivial zeros. For a Dirichlet $L$-function it selects the zeros in $0<\operatorname{Re}s<1$. The arithmetic proof puts those zeros on the critical line. The operator construction then uses their ordinates and orders as its coordinates. [hilbertPolya](src/Main.lean#L17) · [generalizedHilbertPolya](src/Main.lean#L20) · [IsHilbertPolyaRealization](src/Statements.lean#L22-L32)

## The operator and its domain

Let $f$ denote the chosen function and $\Gamma_f$ the set of distinct ordinates of its selected zeros. A zero at $\rho_\gamma=\tfrac12+i\gamma$ has order $m_\gamma$. On the Hilbert direct sum $H_f=\bigoplus_{\gamma\in\Gamma_f}\mathbb C^{m_\gamma}$, set

$$
(Tu)_\gamma=\gamma u_\gamma,\qquad
D(T)=\left\{u\in H_f \;\middle|\; \sum_{\gamma\in\Gamma_f}\gamma^2\lVert u_\gamma\rVert^2<\infty\right\}.
$$

Finitely supported vectors give density, and the real diagonal gives symmetry. For each $g\in H_f$, the solution of $(T\pm iI)u=g$ is $u_\gamma=g_\gamma/(\gamma\pm i)$. Both $u$ and $Tu$ lie in $H_f$ because $|\gamma\pm i|\ge 1$ and $|\gamma/(\gamma\pm i)|\le 1$. Thus both ranges are all of $H_f$, which proves self-adjointness on the displayed domain. The eigenspace at $\gamma$ is precisely its coordinate block, so its complex dimension is $m_\gamma$. [Domain and resolvent proof](src/HilbertPolya.lean#L16-L32) · [Eigenvalue correspondence and multiplicity](src/HilbertPolya.lean#L33-L49)

## Proof guide

| Step | Argument | Lean declaration |
| --- | --- | --- |
| Locate the zeros | The embedded arithmetic proof establishes nonvanishing to the right of the critical line, with the pole excluded. Its zeta and Dirichlet corollaries give the critical-line statements used below. | [New.grh](src/New/Main.lean#L45) · [Zero location](src/New/Main.lean#L58-L62) |
| Construct the realization | At each selected zero, analyticity and nonvanishing at $2$ give a finite positive order. The construction uses one coordinate per unit of that order. | [hasHP_of_criticalLine](src/HilbertPolya.lean#L9-L20) · [Zeta and Dirichlet specializations](src/HilbertPolya.lean#L50-L53) |
| Recover RH from a realization | Every selected zero $s=\tfrac12+iz$ must supply a nonzero eigenvector with eigenvalue $z$. Symmetry forces $z$ to be real. This gives the reverse implication in both equivalence theorems. | [Converse](src/HilbertPolya.lean#L6-L8) · [Equivalences](src/HilbertPolya.lean#L50-L53) |

The package also collects identities for the completed zeta function, a Dirac potential and a multiplicity-weighted trace. Its separate cap criterion assumes upper and lower bounds on a common pairing. The unconditional RH conjunct uses the embedded arithmetic proof. [Supplementary theorem](src/SatisfyingHilbertPolya.lean#L134) · [Cap hypothesis](src/SatisfyingHilbertPolya.lean#L24-L46)

## Reproduce the checks

From the repository root, use Python 3.9 or later and Lake on your `PATH`. The project pins Lean 4.35.0, Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679` and the revisions of its dependencies. [Toolchain](lean-toolchain) · [Lake configuration](lakefile.toml) · [Dependency manifest](lake-manifest.json)

```sh
cd 18_standalone_hilbert_polya
python3 verify_standalone.py
```

The verifier checks the selected Lean version, builds the default package targets, scans the local Lean sources, checks compiled artifact freshness and runs the ten declared axiom queries. It writes the result to `standalone_verification_report.json`. To see the kernel’s declaration-by-declaration output after the build, run the command below in the same directory. A bounded-wave build is also available through `python3 build_throttled.py` (Python 3.11 or later). [Verifier](verify_standalone.py) · [Axiom queries](scripts/PrintAxioms.lean) · [Optional builder](build_throttled.py)

```sh
lake env lean scripts/PrintAxioms.lean
```

The archived run on 29 November 2026 reported that all ten audited declarations depended only on axioms in `{propext, Classical.choice, Quot.sound}`. It found no forbidden source constructs in its scan and recorded current artifacts for all 796 source modules. These results apply to the snapshot before the source notices and verifier changes. [Archived verification report](standalone_verification_report.json)

<details>
<summary>Source-size provenance</summary>

The archived snapshot contained 792 GRH modules and four files for the Hilbert–Pólya statements, construction, final theorems and supplementary results. Its 49,514 source lines included 49,498 nonblank code lines, compared with 113,245 source lines in the earlier standalone edition. Adding 794 one-line license notices brought the physical source count to 50,308. [Snapshot breakdown](standalone_verification_report.json) · [Edition changes](NOTICE)

</details>

## Attribution

The GRH proof is due to Levent Alpöge with Claude. This edition adapts the compact Lean sources and extends the statements and main theorems with the spectral realization. The embedded GRH sources carry the Apache License, Version 2.0. [License](LICENSE) · [Copyright and modification notices](NOTICE) · [Mathlib attribution](ATTRIBUTION.md)
