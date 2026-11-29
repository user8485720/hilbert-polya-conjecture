module

public import HilbertPolyaAlpoge.MainTheorems

@[expose] public section

/-!
# Kernel Axiom Audit (`HilbertPolyaAlpoge.AxiomAudit`)

Prints the Lean 4 kernel axiom dependencies for every headline theorem across all modules
(`CoreDefs`, `CompletedXiAndMathlibBridge`, `KreinGhostElimination`, `AlpogeThetaPositivity`,
`WeilGNSAndMultiplicity`, `HermiteBiehlerAndSuzuki`, `ConcreteL2DiracSchrodinger`,
`AdelicGLdAndNumerics`, and `MainTheorems`). All declarations must depend exclusively on a
subset of `{propext, Classical.choice, Quot.sound}` with zero `sorryAx` or custom axioms.
-/

-- Master synthesis theorems (MainTheorems)
#print axioms HilbertPolyaAlpoge.causal_hilbert_polya_arrow_to_rh_and_dirichlet_grh
#print axioms HilbertPolyaAlpoge.unconditional_hilbert_polya_structural_bundle
#print axioms HilbertPolyaAlpoge.alpoge_grh_yields_four_tier_hilbert_polya_realizations

-- Module L1: Reality & Mathlib / grh-lean bridge
#print axioms HilbertPolyaAlpoge.xi_schwarz_reflection_universal
#print axioms HilbertPolyaAlpoge.xi_neg_reflection_dual
#print axioms HilbertPolyaAlpoge.even_xi_linear_constant_zero
#print axioms HilbertPolyaAlpoge.dirichletL_zerosOnLine_of_nonvanishing
#print axioms HilbertPolyaAlpoge.riemannZeta_zerosOnLine_of_dirichletNonvanishing
#print axioms HilbertPolyaAlpoge.riemannHypothesis_iff_spectral_zeros_real
#print axioms HilbertPolyaAlpoge.dirichlet_critStrip_spectral_zeros_real_iff

-- Module L2: Causal Kreĭn-Ghost Elimination & Lax-Phillips defect
#print axioms HilbertPolyaAlpoge.convStar_translate
#print axioms HilbertPolyaAlpoge.convStar_dilationGen_symm
#print axioms HilbertPolyaAlpoge.krein_eigenvalue_ghost_dichotomy
#print axioms HilbertPolyaAlpoge.U_pair_u_plus_normSq
#print axioms HilbertPolyaAlpoge.I_ghost_exp_lower
#print axioms HilbertPolyaAlpoge.ibp_threefold_phi_deriv3
#print axioms HilbertPolyaAlpoge.causal_rallis_theta_ghost_elimination
#print axioms HilbertPolyaAlpoge.causal_critical_line_of_rallis_theta_cap
#print axioms HilbertPolyaAlpoge.lpDefectMode_l2_normSq
#print axioms HilbertPolyaAlpoge.mellin_tail_eval
#print axioms HilbertPolyaAlpoge.coprime_two_three_euler_factor_ne_zero

-- Module L3: Alpöge Theta Positivity & Bost-Sha Balance
#print axioms HilbertPolyaAlpoge.rallisGram_strict_pos_iff_injective
#print axioms HilbertPolyaAlpoge.bostChainSlope_le_uniform
#print axioms HilbertPolyaAlpoge.bost_arakelov_inj_form
#print axioms HilbertPolyaAlpoge.eisenstein_sha_asymptotically_negligible
#print axioms HilbertPolyaAlpoge.phi4Bell_integral_eq_one
#print axioms HilbertPolyaAlpoge.phi4Bell_second_moment
#print axioms HilbertPolyaAlpoge.positivityTransfer_weil_strict_pos

-- Module L4: Weil-GNS, Multiplicity Drop, Fejér-Weil, & Graded Fock-Weil
#print axioms HilbertPolyaAlpoge.weilGNSQuotientMap_injective
#print axioms HilbertPolyaAlpoge.multiplicity_drop_scalar_le_one
#print axioms HilbertPolyaAlpoge.multiplicity_drop_witness
#print axioms HilbertPolyaAlpoge.fejerKernelHat_fourier_integral
#print axioms HilbertPolyaAlpoge.fejer_weil_multiplicity_limit
#print axioms HilbertPolyaAlpoge.laplace_residue_non_cancellation
#print axioms HilbertPolyaAlpoge.H_fock_symmetric
#print axioms HilbertPolyaAlpoge.H_fock_hilbert_schmidt_resolvent
#print axioms HilbertPolyaAlpoge.H_fock_exact_multiplicity
#print axioms HilbertPolyaAlpoge.H_fock_exact_trace_formula

-- Module L5: Hermite-Biehler, Canonical Systems, Suzuki Inner & Trace-Power Simplicity
#print axioms HilbertPolyaAlpoge.strict_hb_of_hadamard_real_zeros
#print axioms HilbertPolyaAlpoge.real_zeros_of_strict_hb
#print axioms HilbertPolyaAlpoge.deBrangesKernel_diag_pos
#print axioms HilbertPolyaAlpoge.phase_deriv_at_zero
#print axioms HilbertPolyaAlpoge.symplectic_lagrange_deriv
#print axioms HilbertPolyaAlpoge.symplectic_pairing_invariant
#print axioms HilbertPolyaAlpoge.blaschkeFactor_norm_lt_one
#print axioms HilbertPolyaAlpoge.blaschkeFactor_norm_eq_one_real
#print axioms HilbertPolyaAlpoge.jensen_bessel_even_power_trace
#print axioms HilbertPolyaAlpoge.suzuki_simplicity_window_certificate_of_defect

-- Module L6: Concrete Unweighted L² Dirac, Witten SUSY, KGL Causality, & WKB
#print axioms HilbertPolyaAlpoge.diracPotentialV_eq_gauge_conjugate
#print axioms HilbertPolyaAlpoge.dirac_ode_iff_canonical_ode
#print axioms HilbertPolyaAlpoge.symplectic_wronskian_constant
#print axioms HilbertPolyaAlpoge.witten_susy_square_factorization
#print axioms HilbertPolyaAlpoge.kgl_causal_lightcone_agreement
#print axioms HilbertPolyaAlpoge.soliton_susy_wall_blowup
#print axioms HilbertPolyaAlpoge.global_kgl_coercivity
#print axioms HilbertPolyaAlpoge.confining_wkb_exact_action

-- Module L7: Berry-Keating No-Go, Krylov-Bogoliubov, Artin-Dedekind, & GL_d TFAE
#print axioms HilbertPolyaAlpoge.bkMellinMap_isometry
#print axioms HilbertPolyaAlpoge.bk_no_point_spectrum
#print axioms HilbertPolyaAlpoge.krylov_bogoliubov_spectral_distance
#print axioms HilbertPolyaAlpoge.finite_hermitian_rayleigh_ritz_bound
#print axioms HilbertPolyaAlpoge.character_orthogonality
#print axioms HilbertPolyaAlpoge.artin_dedekind_direct_sum_multiplicity
#print axioms HilbertPolyaAlpoge.weyl_asymmetric_branch_cancellation
#print axioms HilbertPolyaAlpoge.AutomorphicSpectralPackage.gl_d_automorphic_hilbert_polya_tfae

end
