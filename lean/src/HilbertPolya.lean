import Statements
noncomputable section
open Complex Filter Topology
private abbrev HasHP (f : ℂ → ℂ) (P : ℂ → Prop) := ∃ (H : Type) (iN : NormedAddCommGroup H) (iI : InnerProductSpace ℂ H) (iC : CompleteSpace H), let _ := iN; let _ := iI; let _ := iC; ∃ (D : Submodule ℂ H) (T : D →ₗ[ℂ] H), IsHilbertPolyaRealization f P H D T
private abbrev H2 (ι : Type) := lp (fun _ : ι => ℂ) 2
private lemma re_eq_half {f : ℂ → ℂ} {P : ℂ → Prop} : HasHP f P → ∀ s, P s → s.re = 1 / 2 := by rintro ⟨_, _, _, _, _, _, _, hsym, _, _, hspec, _⟩ s hs; obtain ⟨z, v, hv, hTv, rfl⟩ := (hspec s).1 hs; have h := hsym v v; rw [hTv, inner_smul_left, inner_smul_right] at h; simp [conj_eq_iff_im.1 (mul_right_cancel₀ (inner_self_ne_zero.2 fun e => hv (Subtype.ext e)) h)]
theorem riemannHypothesis_of_hilbertPolya : HilbertPolyaConjecture → RiemannHypothesis := fun h _ hz hnt h1 => re_eq_half h _ ⟨hz, hnt, h1⟩
theorem dirichletGRH_of_generalizedHilbertPolya : GeneralizedHilbertPolyaConjecture → DirichletLZerosOnLine := fun h N _ χ _ h0 h1 hz => re_eq_half (h N χ) _ ⟨h0, h1, hz⟩
private lemma hasHP_of_criticalLine {f : ℂ → ℂ} {P : ℂ → Prop} (hf : ∀ s ≠ 1, DifferentiableAt ℂ f s)
    (hf2 : f 2 ≠ 0) (hline : ∀ s, P s → s.re = 1 / 2) (hzero : ∀ s, P s → f s = 0) : HasHP f P := by
  classical
  have hAn : AnalyticOnNhd ℂ f {1}ᶜ := DifferentiableOn.analyticOnNhd (fun _ h => (hf _ h).differentiableWithinAt) isOpen_compl_singleton
  have hmpos s (hs : P s) (hs1 : s ≠ 1 := fun h => by have := hline s hs; norm_num [h] at this) :=
    ENat.toNat_pos ((hAn s hs1).analyticOrderAt_ne_zero.2 (hzero s hs)) fun h => hf2 <|
      hAn.eqOn_zero_of_preconnected_of_eventuallyEq_zero (isConnected_compl_singleton_of_one_lt_rank (by simp) _).isPreconnected hs1 (analyticOrderAt_eq_top.1 h) (by norm_num)
  let ι := Σ x : {γ : ℝ // P (1 / 2 + I * γ)}, Fin (analyticOrderNatAt f (1 / 2 + I * x.1))
  let D : Submodule ℂ (H2 ι) := ⟨⟨⟨{u | Memℓp (fun i => (i.1.1 : ℂ) * u i) 2}, fun ha hb => (ha.add hb).mono' fun _ => by simp [mul_add]⟩,
    (0 : H2 ι).2.mono' fun _ => by simp⟩, fun c _ hu => (hu.const_smul c).mono' fun _ => by simp [smul_eq_mul, mul_left_comm]⟩
  let T : D →ₗ[ℂ] H2 ι := ⟨⟨fun u => ⟨fun i => (i.1.1 : ℂ) * u.1 i, u.2⟩, fun _ _ => by ext; exact mul_add _ _ _⟩, fun _ _ => by ext; simp [smul_eq_mul, mul_left_comm]⟩
  let e (i : ι) (c : ℂ) : D := ⟨lp.single 2 i c, (lp.single 2 i ((i.1.1 : ℂ) * c) : H2 ι).2.mono' fun j => by rcases eq_or_ne j i with rfl | h <;> simp [lp.single_apply, *]⟩
  have he i c : T (e i c) = (i.1.1 : ℂ) • (e i c : H2 ι) := by ext j; rw [lp.coeFn_smul]; rcases eq_or_ne j i with rfl | h <;> simp [T, e, lp.single_apply, *]
  have hsurj (η : ℝ) (hη : |η| = 1) (g : H2 ι) : ∃ u : D, T u + (η * I) • (u : H2 ι) = g :=
    let d i : ℂ := (i.1.1 : ℂ) + η * I; have hd1 i : 1 ≤ ‖d i‖ := by simpa [d, hη] using abs_im_le_norm (d i)
    ⟨⟨⟨fun i => g i / d i, g.2.mono' fun i => by rw [norm_div]; exact div_le_self (norm_nonneg _) (hd1 i)⟩,
      g.2.mono' fun i => by simpa [d, mul_div_assoc, div_mul_eq_mul_div] using mul_le_of_le_one_left (norm_nonneg (g i)) (div_le_one_of_le₀ (by simpa [d] using abs_re_le_norm (d i)) (norm_nonneg _))⟩,
      by ext i; exact (add_mul ..).symm.trans (mul_div_cancel₀ _ (norm_ne_zero_iff.1 (by linarith [hd1 i])))⟩
  refine ⟨H2 ι, inferInstance, inferInstance, inferInstance, D, T,
    fun u => mem_closure_of_tendsto (lp.hasSum_single (by norm_num) u) (.of_forall fun _ => D.sum_mem fun i _ => (e i (u i)).2),
    fun u v => by rw [lp.inner_eq_tsum, lp.inner_eq_tsum]; exact tsum_congr fun i => by simp [T, RCLike.inner_apply]; ring,
    fun g => by simpa using hsurj 1 (by norm_num) g,
    fun g => by simpa [sub_eq_add_neg, neg_smul] using hsurj (-1) (by norm_num) g,
    fun s => ⟨fun hs =>
      have hs' : 1 / 2 + I * (s.im : ℂ) = s := Complex.ext (by simp [hline s hs]) (by simp)
      let i₀ : ι := ⟨⟨s.im, hs'.symm ▸ hs⟩, ⟨0, hmpos _ (hs'.symm ▸ hs)⟩⟩
      ⟨s.im, e i₀ 1, fun hv => by simpa [e, lp.single_apply] using congrArg (fun w : D => (w : H2 ι) i₀) hv, he i₀ 1, hs'.symm⟩,
      fun ⟨_, v, hv, hTv, hse⟩ => let ⟨i, hi⟩ : ∃ i, (v : H2 ι) i ≠ 0 := not_forall.1 fun h => hv (Subtype.ext (by ext i; exact h i))
        hse ▸ (mul_right_cancel₀ hi (by simpa [T, lp.coeFn_smul] using congrArg (fun w : H2 ι => w i) hTv)) ▸ i.1.2⟩,
    fun z hz =>
      have hz' : (z.re : ℂ) = z := Complex.ext rfl (by simp [(by simpa using hline _ hz : z.im = 0)])
      let x₀ : {γ : ℝ // P (1 / 2 + I * γ)} := ⟨z.re, hz'.symm ▸ hz⟩
      let φ : LinearMap.ker (T - z • D.subtype) →ₗ[ℂ] (Fin (analyticOrderNatAt f (1 / 2 + I * x₀.1)) → ℂ) := ⟨⟨fun u k => (u.1 : H2 ι) ⟨x₀, k⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
      by simpa [x₀, hz'] using (LinearEquiv.ofBijective φ
        ⟨fun u v huv => sub_eq_zero.1 <| Subtype.ext <| Subtype.ext <| by
            ext ⟨x, k⟩; rcases eq_or_ne x x₀ with rfl | h
            · simp [sub_eq_zero]; exact congrFun huv k
            · have h0 : (T (u - v).1 - z • ((u - v).1 : H2 ι)) ⟨x, k⟩ = 0 := congrArg (fun w : H2 ι => w ⟨x, k⟩) (u - v).2; rw [lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply] at h0
              exact (mul_eq_zero.1 (by simpa [T, sub_mul] using h0)).resolve_left fun hd => h (Subtype.ext (ofReal_inj.1 ((sub_eq_zero.1 hd).trans hz'.symm))),
         fun w => ⟨⟨∑ k, e ⟨x₀, k⟩ (w k), LinearMap.mem_ker.2 <| by simp [map_sum, he, x₀, hz']⟩,
           by ext j; change ((∑ k, e ⟨x₀, k⟩ (w k) : D) : H2 ι) ⟨x₀, j⟩ = w j; rw [AddSubmonoidClass.coe_finsetSum, lp.coeFn_sum, Finset.sum_apply]; simp [e, ι, lp.single_apply, Pi.single_apply]⟩⟩).finrank_eq.trans (Module.finrank_fin_fun ℂ)⟩
theorem hilbertPolya_of_riemannHypothesis (hRH : RiemannHypothesis) : HilbertPolyaConjecture := hasHP_of_criticalLine (fun _ => differentiableAt_riemannZeta) (riemannZeta_ne_zero_of_one_le_re (by norm_num)) (fun s hs => hRH s hs.1 hs.2.1 hs.2.2) (fun _ hs => hs.1)
theorem hilbertPolya_iff_riemannHypothesis : HilbertPolyaConjecture ↔ RiemannHypothesis := ⟨riemannHypothesis_of_hilbertPolya, hilbertPolya_of_riemannHypothesis⟩
theorem generalizedHilbertPolya_of_dirichletGRH (hGRH : DirichletLZerosOnLine) : GeneralizedHilbertPolyaConjecture := fun N _ χ => hasHP_of_criticalLine (fun _ h => DirichletCharacter.differentiableAt_LFunction χ _ (.inl h)) (DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inr (by norm_num)) (by norm_num)) (fun s hs => hGRH N χ s hs.1 hs.2.1 hs.2.2) (fun _ hs => hs.2.2)
theorem generalizedHilbertPolya_iff_dirichletGRH : GeneralizedHilbertPolyaConjecture ↔ DirichletLZerosOnLine := ⟨dirichletGRH_of_generalizedHilbertPolya, generalizedHilbertPolya_of_dirichletGRH⟩
