import Main
namespace SatisfyingHP
noncomputable section
section EntireXi
open Complex
def riemannXi (z : ℂ) : ℂ := 1 - (z ^ 2 + 1 / 4) * completedRiemannZeta₀ (1 / 2 + I * z)
theorem differentiable_riemannXi : Differentiable ℂ riemannXi := (differentiable_const 1).sub (((differentiable_pow 2).add_const _).mul (differentiable_completedZeta₀.comp ((differentiable_id.const_mul I).const_add (1 / 2))))
theorem riemannXi_even (z : ℂ) : riemannXi (-z) = riemannXi z := by simp only [riemannXi, neg_sq, show (1 / 2 : ℂ) + I * -z = 1 - (1 / 2 + I * z) by ring, completedRiemannZeta₀_one_sub]
theorem riemannXi_eq_zero_iff (z : ℂ) : riemannXi z = 0 ↔ IsNontrivialZetaZero (1 / 2 + I * z) := by
  set s : ℂ := 1 / 2 + I * z; have hfac : z ^ 2 + 1 / 4 = -(s * (s - 1)) := by linear_combination z ^ 2 * I_sq
  rcases eq_or_ne s 0 with h | hs0; · rw [riemannXi, hfac, h]; simp [IsNontrivialZetaZero, riemannZeta_zero]
  rcases eq_or_ne s 1 with h | hs1; · rw [riemannXi, hfac, h]; simp [IsNontrivialZetaZero]
  have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm; rw [show riemannXi z = s * (s - 1) * completedRiemannZeta s by rw [show riemannXi z = 1 - (z ^ 2 + 1 / 4) * completedRiemannZeta₀ s from rfl, hfac, completedRiemannZeta_eq]; field_simp; ring, mul_eq_zero, or_iff_right (mul_ne_zero hs0 (sub_ne_zero.mpr hs1))]
  refine ⟨fun hΛ => ⟨by rw [riemannZeta_def_of_ne_zero hs0, hΛ, zero_div], fun ⟨n, hn⟩ => riemannZeta_ne_zero_of_one_lt_re (s := 1 - s) (by simp [hn]; linarith) (by rw [riemannZeta_def_of_ne_zero h1s, completedRiemannZeta_one_sub, hΛ, zero_div]), hs1⟩, fun ⟨hζ, hnt, _⟩ => (div_eq_zero_iff.mp (riemannZeta_def_of_ne_zero hs0 ▸ hζ)).resolve_right fun hΓ => match Gammaℝ_eq_zero_iff.mp hΓ with | ⟨0, hn⟩ => hs0 (by simpa using hn) | ⟨n + 1, hn⟩ => hnt ⟨n, by push_cast at hn ⊢; linear_combination hn⟩⟩
end EntireXi
section CausalKreinGhost
open Complex Real MeasureTheory
def translate (t : ℝ) (h : ℝ → ℂ) (x : ℝ) : ℂ := h (x - t)
def dilationGen (h : ℝ → ℂ) (x : ℝ) : ℂ := I * deriv h x
def convStar (h₁ h₂ : ℝ → ℂ) (x : ℝ) : ℂ := ∫ y : ℝ, h₁ y * starRingEnd ℂ (h₂ (y - x))
theorem convStar_translate (t : ℝ) (h₁ h₂ : ℝ → ℂ) : convStar (translate t h₁) (translate t h₂) = convStar h₁ h₂ := by ext x; simpa [convStar, translate, sub_right_comm] using integral_sub_right_eq_self (fun u : ℝ => h₁ u * starRingEnd ℂ (h₂ (u - x))) t
theorem convStar_dilationGen_symm {h₁ h₂ : ℝ → ℂ} (hs₁ : HasCompactSupport h₁) (hc₁ : ContDiff ℝ 1 h₁) (_ : HasCompactSupport h₂) (hc₂ : ContDiff ℝ 1 h₂) : convStar (dilationGen h₁) h₂ = convStar h₁ (dilationGen h₂) := by ext x; have hi {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) (hs : HasCompactSupport f) : Integrable (f * fun y => starRingEnd ℂ (g (y - x))) := (hf.mul (continuous_star.comp (hg.comp (continuous_sub_right x)))).integrable_of_hasCompactSupport hs.mul_right; simp only [convStar, dilationGen, map_mul, conj_I, mul_assoc, integral_const_mul, show ∀ a b : ℂ, a * (-I * b) = -I * (a * b) by intros; ring]; rw [integral_mul_deriv_eq_deriv_mul_of_integrable (fun y _ => (hc₁.differentiable one_ne_zero y).hasDerivAt) (fun y _ => by simpa [Function.comp_def, Complex.star_def] using ((hc₂.differentiable one_ne_zero (y - x)).hasDerivAt.scomp y ((hasDerivAt_id y).sub_const x)).star) (hi hc₁.continuous (hc₂.continuous_deriv le_rfl) hs₁) (hi (hc₁.continuous_deriv le_rfl) hc₂.continuous hs₁.deriv) (hi hc₁.continuous hc₂.continuous hs₁)]; ring
theorem krein_ghost_vanishing_self_pairing {V : Type*} [SMul ℂ V] (B : V → V → ℂ) (hL : ∀ c u v, B (c • u) v = c * B u v) (hS : ∀ u v, starRingEnd ℂ (B u v) = B v u) (D : V → V) (hD : ∀ u v, B (D u) v = B u (D v)) {ψ : V} {z : ℂ} (hψ : D ψ = z • ψ) (him : z.im ≠ 0) : B ψ ψ = 0 := (mul_eq_zero.mp (by rw [sub_mul, sub_eq_zero, ← hL z ψ ψ, ← hψ, hD ψ ψ, ← hS (D ψ) ψ, hψ, hL, map_mul, hS])).resolve_left fun h => him (Complex.conj_eq_iff_im.mp (sub_eq_zero.mp h).symm)
theorem causal_critical_line_of_cap (s : ℂ) (h : let δ₀ := |s.re - 1 / 2|
      0 < δ₀ → ∃ (ε c₀ C_cap C_pos : ℝ) (B : ℕ) (pairing : ℝ → ℝ), 0 < ε ∧ ε < δ₀ ∧ 0 < c₀ ∧
        ∀ T : ℝ, 1 ≤ T → -C_cap * Real.exp (ε * T) ≤ pairing T ∧
          pairing T ≤ C_pos * (1 + T) ^ B - c₀ * Real.exp (δ₀ * T)) : s.re = 1 / 2 := by
  by_contra hne
  obtain ⟨ε, c₀, C_cap, C_pos, B, pairing, hε0, hε, hc₀, hb⟩ := h (abs_pos.mpr (sub_ne_zero.mpr hne))
  set δ₀ := |s.re - 1 / 2|; set M := B.factorial * Real.exp ε / ε ^ B
  set K := |C_cap| + |C_pos| * M; set T := max 1 (K / (c₀ * (δ₀ - ε))); have h1 : 1 ≤ T := le_max_left _ _
  have hpow : (1 + T) ^ B ≤ M * Real.exp (ε * T) := by
    have := (div_le_iff₀ (by positivity)).mp (Real.pow_div_factorial_le_exp (ε * (1 + T)) (by positivity) B)
    rw [mul_pow, show ε * (1 + T) = ε + ε * T by ring, Real.exp_add] at this
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
  have hK : c₀ * Real.exp ((δ₀ - ε) * T) ≤ K := le_of_mul_le_mul_right (by
    rw [mul_assoc, ← Real.exp_add, show (δ₀ - ε) * T + ε * T = δ₀ * T by ring]
    nlinarith [(hb T h1).1, (hb T h1).2, le_abs_self C_cap, le_abs_self C_pos, abs_nonneg C_pos,
      Real.exp_pos (ε * T), pow_nonneg (by linarith : (0 : ℝ) ≤ 1 + T) B, hpow]) (Real.exp_pos (ε * T))
  have hT : K ≤ T * (c₀ * (δ₀ - ε)) := (div_le_iff₀ (mul_pos hc₀ (sub_pos.mpr hε))).mp (le_max_right _ _)
  nlinarith [Real.add_one_le_exp ((δ₀ - ε) * T)]
theorem riemannHypothesis_of_cap (h : ∀ s : ℂ, IsNontrivialZetaZero s → let δ₀ := |s.re - 1 / 2|
      0 < δ₀ → ∃ (ε c₀ C_cap C_pos : ℝ) (B : ℕ) (pairing : ℝ → ℝ), 0 < ε ∧ ε < δ₀ ∧ 0 < c₀ ∧
        ∀ T : ℝ, 1 ≤ T → -C_cap * Real.exp (ε * T) ≤ pairing T ∧
          pairing T ≤ C_pos * (1 + T) ^ B - c₀ * Real.exp (δ₀ * T)) : RiemannHypothesis :=
  fun s hz hnt hs1 => causal_critical_line_of_cap s (h s ⟨hz, hnt, hs1⟩)
end CausalKreinGhost
section ConcreteDiracSUSY
open Complex Matrix
def J₂ : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]
def σz : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]
def σx : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
def iwasawaR (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![a, b / a; 0, 1 / a]
def unimodularM (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![a ^ 2, b; b, (1 + b ^ 2) / a ^ 2]
def potentialV0 (a a' b b' : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![0, a' / a; a' / a, b' - 2 * b * a' / a]
def so2Rot (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Real.cos θ • 1 + Real.sin θ • J₂
def diracV1 (a a' b b' θ : ℝ) : ℝ := -((b' - 2 * b * a' / a) / 2) * Real.cos (2 * θ) - (a' / a) * Real.sin (2 * θ)
def diracV2 (a a' b b' θ : ℝ) : ℝ := -((b' - 2 * b * a' / a) / 2) * Real.sin (2 * θ) + (a' / a) * Real.cos (2 * θ)
def diracPotentialV (a a' b b' θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := diracV1 a a' b b' θ • σz + diracV2 a a' b b' θ • σx
theorem diracPotentialV_eq_gauge_conjugate (a a' b b' θ : ℝ) : diracPotentialV a a' b b' θ = so2Rot θ * (potentialV0 a a' b b' - ((b' - 2 * b * a' / a) / 2) • 1) * so2Rot (-θ) := by ext i j; fin_cases i <;> fin_cases j <;> simp [diracPotentialV, diracV1, diracV2, potentialV0, so2Rot, σz, σx, J₂, mul_apply, Fin.sum_univ_two, Real.cos_two_mul, Real.sin_two_mul] <;> (ring_nf; simp only [Real.sin_sq]; ring)
theorem diracPotentialV_symm (a a' b b' θ : ℝ) : (diracPotentialV a a' b b' θ)ᵀ = diracPotentialV a a' b b' θ := by ext i j; fin_cases i <;> fin_cases j <;> simp [diracPotentialV, σz, σx]
theorem diracPotentialV_trace (a a' b b' θ : ℝ) : trace (diracPotentialV a a' b b' θ) = 0 := by simp [diracPotentialV, trace, Fin.sum_univ_two, σz, σx]
theorem pointwise_norm_isometry {a b θ : ℝ} (ha : a ≠ 0) (y : Fin 2 → ℝ) : ∑ i : Fin 2, (so2Rot θ *ᵥ (iwasawaR a b *ᵥ y)) i ^ 2 = y ⬝ᵥ (unimodularM a b *ᵥ y) := by simp [so2Rot, iwasawaR, unimodularM, J₂, dotProduct, mulVec, Fin.sum_univ_two]; field_simp; ring_nf; simp only [Real.sin_sq]; ring
theorem real_char_chiral_vanishing (a a' : ℝ) {b b' θ : ℝ} (hb : b = 0) (hb' : b' = 0) (hθ : θ = 0) : diracPotentialV a a' b b' θ = (a' / a) • σx := by simp [hb, hb', hθ, diracPotentialV, diracV1, diracV2]
def wittenOp (w : ℝ → ℂ) (Ψ : ℝ → Fin 2 → ℂ) (s : ℝ) : Fin 2 → ℂ :=
  ![deriv (fun u => Ψ u 1) s + w s * Ψ s 1, -deriv (fun u => Ψ u 0) s + w s * Ψ s 0]
theorem witten_susy_square {ψ₁ ψ₂ w : ℝ → ℂ} {s : ℝ} (hψ₁ : ContDiffAt ℝ 2 ψ₁ s) (hψ₂ : ContDiffAt ℝ 2 ψ₂ s) (hw : ContDiffAt ℝ 1 w s) : wittenOp w (wittenOp w (fun u => ![ψ₁ u, ψ₂ u])) s 0 = -iteratedDeriv 2 ψ₁ s + (w s ^ 2 + deriv w s) * ψ₁ s ∧ wittenOp w (wittenOp w (fun u => ![ψ₁ u, ψ₂ u])) s 1 = -iteratedDeriv 2 ψ₂ s + (w s ^ 2 - deriv w s) * ψ₂ s := by have h {f : ℝ → ℂ} (hf : ContDiffAt ℝ 2 f s) := And.intro ((hf.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt ((hw.differentiableAt one_ne_zero).hasDerivAt.mul (hf.differentiableAt two_ne_zero).hasDerivAt); simp only [wittenOp, cons_val_zero, cons_val_one, iteratedDeriv_succ', iteratedDeriv_zero]; exact ⟨by erw [((h hψ₁).1.neg.add (h hψ₁).2).deriv]; ring, by erw [((h hψ₂).1.add (h hψ₂).2).deriv]; ring⟩
end ConcreteDiracSUSY
section GradedFockZeta
open Complex
def multOp {ι : Type*} (γ : ι → ℝ) (u : lp (fun _ : ι => ℂ) 2) : ι → ℂ := fun i => (γ i : ℂ) * u i
def scalarEigenspace {ι : Type*} (γ : ι → ℝ) (lam : ℝ) : Submodule ℂ (lp (fun _ : ι => ℂ) 2) where
  carrier := {u | ∀ i, multOp γ u i = (lam : ℂ) * u i}
  zero_mem' i := by simp [multOp]
  add_mem' hu hv i := by simpa [multOp, mul_add] using congrArg₂ (· + ·) (hu i) (hv i)
  smul_mem' c _ hu i := by simpa [multOp, mul_left_comm] using congrArg (c * ·) (hu i)
theorem scalar_multiplicity_drop {ι : Type*} {γ : ι → ℝ} (hγ : Function.Injective γ) (lam : ℝ) : Module.finrank ℂ (scalarEigenspace γ lam) ≤ 1 := by
  classical
  let f : scalarEigenspace γ lam →ₗ[ℂ] ℂ := ⟨⟨fun u => if h : ∃ i, γ i = lam then u.1 h.choose else 0, fun _ _ => by split_ifs <;> simp⟩, fun _ _ => by split_ifs <;> simp⟩; simpa using f.finrank_le_finrank_of_injective <| (injective_iff_map_eq_zero f).mpr fun u hu => (by ext i; by_cases hi : γ i = lam; { have h : ∃ j, γ j = lam := ⟨i, hi⟩; rw [hγ (hi.trans h.choose_spec.symm)]; simpa [f, h] using hu }; { exact (mul_eq_zero.mp (by simpa [multOp, sub_mul] using sub_eq_zero.mpr (u.2 i))).resolve_left (sub_ne_zero.mpr fun e => hi (Complex.ofReal_injective e)) })
abbrev ZetaFockIdx := Σ x : {γ : ℝ // IsNontrivialZetaZero (1 / 2 + I * γ)}, Fin (analyticOrderNatAt riemannZeta (1 / 2 + I * x.1))
abbrev ZetaFockSpace := lp (fun _ : ZetaFockIdx => ℂ) 2
def ZetaFockDom : Submodule ℂ ZetaFockSpace where
  carrier := {u | Memℓp (fun p : ZetaFockIdx => (p.1.1 : ℂ) * u p) 2}
  zero_mem' := (congrArg (Memℓp · 2) (funext fun _ => by simp)).mpr zero_memℓp
  add_mem' hu hv := (congrArg (Memℓp · 2) (funext fun _ => by simp [mul_add])).mpr (hu.add hv)
  smul_mem' c _ hu := (congrArg (Memℓp · 2) (funext fun _ => by simp [mul_left_comm])).mpr (hu.const_smul c)
def zetaFockOp : ZetaFockDom →ₗ[ℂ] ZetaFockSpace where
  toFun u := ⟨fun p => (p.1.1 : ℂ) * u.1 p, u.2⟩
  map_add' _ _ := by ext p; exact mul_add _ _ _
  map_smul' _ _ := by ext p; simp [mul_left_comm]
theorem zetaFockOp_symm (u v : ZetaFockDom) : inner ℂ (zetaFockOp u) (v : ZetaFockSpace) = inner ℂ (u : ZetaFockSpace) (zetaFockOp v) := by simp only [lp.inner_eq_tsum, zetaFockOp, LinearMap.coe_mk, AddHom.coe_mk, RCLike.inner_apply, map_mul, Complex.conj_ofReal]; exact tsum_congr fun _ => by ring
theorem fock_zeta_exact_trace (φ : ℝ → ℂ) (hsum : Summable (fun p : ZetaFockIdx => ‖φ p.1.1‖)) : ∑' p : ZetaFockIdx, φ p.1.1 = ∑' x : {γ : ℝ // IsNontrivialZetaZero (1 / 2 + I * γ)}, (analyticOrderNatAt riemannZeta (1 / 2 + I * x.1) : ℂ) * φ x.1 := by rw [hsum.of_norm.tsum_sigma' fun _ => (hasSum_fintype _).summable]; exact tsum_congr fun _ => by simp [tsum_fintype]
end GradedFockZeta
section BerryKeatingWKB
open Complex Real MeasureTheory
theorem bk_no_point_spectrum {ψ : ℝ → ℂ} {γ : ℝ} (hdiff : DifferentiableOn ℝ ψ (Set.Ioi 0)) (heig : ∀ x : ℝ, 0 < x → -I * ((x : ℂ) * deriv ψ x + (1 / 2 : ℂ) * ψ x) = (γ : ℂ) * ψ x) (hl2 : IntegrableOn (fun x : ℝ => ‖ψ x‖ ^ 2) (Set.Ioi 0)) : ∀ x : ℝ, 0 < x → ψ x = 0 := by let c : ℂ := 1 / 2 - I * γ; let g : ℝ → ℂ := fun u => Complex.exp (c * u) * ψ (Real.exp u); have hd : ∀ u : ℝ, HasDerivAt g 0 u := fun u => (((Complex.hasDerivAt_exp (c * u)).scomp u ((hasDerivAt_id u).ofReal_comp.const_mul c)).mul ((hdiff.differentiableAt (isOpen_Ioi.mem_nhds (Real.exp_pos u))).hasDerivAt.scomp u (Real.hasDerivAt_exp u))).congr_deriv <| (by simp only [smul_eq_mul, Complex.real_smul, Complex.ofReal_one, Function.comp_def, mul_one]; linear_combination Complex.exp (c * u) * (I * heig (Real.exp u) (Real.exp_pos u) + ((Real.exp u : ℂ) * deriv ψ (Real.exp u) + 1 / 2 * ψ (Real.exp u)) * I_sq)); have hc : ∀ u, g u = g 0 := fun u => is_const_of_deriv_eq_zero (fun v => (hd v).differentiableAt) (fun v => (hd v).deriv) u 0; have h0 : g 0 = 0 := norm_eq_zero.mp <| sq_eq_zero_iff.mp <| (integrable_const_iff.mp <| (by simpa [show (fun u => Real.exp u * ‖ψ (Real.exp u)‖ ^ 2) = fun _ => ‖g 0‖ ^ 2 from funext fun u => (by rw [← hc u, norm_mul, mul_pow, Complex.norm_exp, ← Real.exp_nat_mul]; simp [c]), smul_eq_mul] using (integrable_comp_exp (fun x : ℝ => ‖ψ x‖ ^ 2)).2 hl2)).resolve_right fun h => absurd h.measure_univ_lt_top (by simp); exact fun x hx => by simpa [g, Real.exp_log hx, Complex.exp_ne_zero] using (hc (Real.log x)).trans h0
theorem confining_wkb_exact_action {q T : ℝ} (hq : 0 < q) (hT : 0 < T) (h4 : 4 * π / q < T) :
    let s_turn : ℝ := (1 / 2) * Real.log (q * T / (4 * π))
    let u₀ : ℝ := 4 * π / (q * T)
    (1 / π) * ∫ s in (0 : ℝ)..s_turn, Real.sqrt (T ^ 2 - (16 * π ^ 2 / q ^ 2) * Real.exp (4 * s)) =
      (T / (2 * π)) * (Real.log ((1 + Real.sqrt (1 - u₀ ^ 2)) / u₀) - Real.sqrt (1 - u₀ ^ 2)) := by
  intro s_turn u₀
  let u : ℝ → ℝ := fun s => u₀ * Real.exp (2 * s); let r : ℝ → ℝ := fun s => Real.sqrt (1 - u s ^ 2)
  let F : ℝ → ℝ := fun s => (T / 2) * (r s - Real.log (1 + r s) + 2 * s)
  let f : ℝ → ℝ := fun s => Real.sqrt (T ^ 2 - (16 * π ^ 2 / q ^ 2) * Real.exp (4 * s))
  have hus : u s_turn = 1 := by
    simp only [u, u₀, s_turn, ← mul_assoc]; norm_num; rw [Real.exp_log (by positivity)]; field_simp
  have hFd : ∀ s ∈ Set.Ioo 0 s_turn, HasDerivAt F (f s) s := fun s hs => by
    have hu1 : u s < 1 := hus ▸ mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith [hs.2])) (by positivity)
    have h1mu : 0 < 1 - u s ^ 2 := by nlinarith [hu1, show 0 < u s by positivity]
    have hu : HasDerivAt u (2 * u s) s :=
      (((Real.hasDerivAt_exp (2 * s)).comp s ((hasDerivAt_id s).const_mul 2)).const_mul u₀).congr_deriv (by dsimp [u]; ring)
    have hr : HasDerivAt r (-(4 * u s ^ 2) / (2 * r s)) s :=
      (((hasDerivAt_const s 1).sub (hu.pow 2)).sqrt h1mu.ne').congr_deriv (by dsimp [r]; ring)
    refine (((hr.sub (((hasDerivAt_const s 1).add hr).log (by dsimp; positivity))).add
      ((hasDerivAt_id s).const_mul 2)).const_mul (T / 2)).congr_deriv ?_
    have hrpos : 0 < r s := Real.sqrt_pos.mpr h1mu; simp only [Pi.add_apply, zero_add, mul_one]
    rw [show (T / 2) * (-(4 * u s ^ 2) / (2 * r s) - -(4 * u s ^ 2) / (2 * r s) / (1 + r s) + 2) = T * r s by
      field_simp; nlinarith [Real.sq_sqrt h1mu.le], ← Real.sqrt_sq hT.le, ← Real.sqrt_mul (sq_nonneg T)]
    congr 1; dsimp [u, u₀]; rw [mul_pow, ← Real.exp_nat_mul, show (↑(2 : ℕ) : ℝ) * (2 * s) = 4 * s by ring]; field_simp; ring
  change (1 / π) * ∫ s in (0 : ℝ)..s_turn, f s = _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (mul_pos (by norm_num) (Real.log_pos ((one_lt_div (by positivity)).mpr ((div_lt_iff₀' hq).mp h4)))).le
    (Continuous.continuousOn (by dsimp only [F, r, u]; fun_prop (disch := intro _; positivity))) hFd
    ((by dsimp only [f]; fun_prop : Continuous f).intervalIntegrable 0 s_turn),
    show F s_turn = T * s_turn by dsimp [F, r]; rw [hus]; norm_num; ring,
    show F 0 = (T / 2) * (Real.sqrt (1 - u₀ ^ 2) - Real.log (1 + Real.sqrt (1 - u₀ ^ 2))) by dsimp [F, r, u]; simp,
    Real.log_div (by positivity) (by positivity), show Real.log u₀ = -2 * s_turn by
      rw [show u₀ = (q * T / (4 * π))⁻¹ by dsimp [u₀]; field_simp, Real.log_inv]; dsimp [s_turn]; ring]
  ring
end BerryKeatingWKB
section Master
open Complex Matrix
theorem satisfying_hilbert_polya_master :
    HilbertPolyaConjecture ∧
    GeneralizedHilbertPolyaConjecture ∧
    RiemannHypothesis ∧
    DirichletLZerosOnLine ∧
    Differentiable ℂ riemannXi ∧
    (∀ z : ℂ, riemannXi (-z) = riemannXi z) ∧
    (∀ z : ℂ, riemannXi z = 0 ↔ IsNontrivialZetaZero (1 / 2 + I * z)) ∧
    (∀ t h₁ h₂, convStar (translate t h₁) (translate t h₂) = convStar h₁ h₂) ∧
    (∀ {h₁ h₂ : ℝ → ℂ}, HasCompactSupport h₁ → ContDiff ℝ 1 h₁ →
      HasCompactSupport h₂ → ContDiff ℝ 1 h₂ →
      convStar (dilationGen h₁) h₂ = convStar h₁ (dilationGen h₂)) ∧
    (∀ {V : Type} [SMul ℂ V] (B : V → V → ℂ),
      (∀ c u v, B (c • u) v = c * B u v) → (∀ u v, starRingEnd ℂ (B u v) = B v u) →
      ∀ (D : V → V), (∀ u v, B (D u) v = B u (D v)) →
      ∀ {ψ : V} {z : ℂ}, D ψ = z • ψ → z.im ≠ 0 → B ψ ψ = 0) ∧
    ((∀ s : ℂ, IsNontrivialZetaZero s → let δ₀ := |s.re - 1 / 2|
      0 < δ₀ → ∃ (ε c₀ C_cap C_pos : ℝ) (B : ℕ) (pairing : ℝ → ℝ), 0 < ε ∧ ε < δ₀ ∧ 0 < c₀ ∧
        ∀ T : ℝ, 1 ≤ T → -C_cap * Real.exp (ε * T) ≤ pairing T ∧
          pairing T ≤ C_pos * (1 + T) ^ B - c₀ * Real.exp (δ₀ * T)) → RiemannHypothesis) ∧
    (∀ a a' b b' θ : ℝ, (diracPotentialV a a' b b' θ)ᵀ = diracPotentialV a a' b b' θ) ∧
    (∀ a a' b b' θ : ℝ, Matrix.trace (diracPotentialV a a' b b' θ) = 0) ∧
    (∀ {a b θ : ℝ}, a ≠ 0 → ∀ y : Fin 2 → ℝ,
      ∑ i : Fin 2, (so2Rot θ *ᵥ (iwasawaR a b *ᵥ y)) i ^ 2 = y ⬝ᵥ (unimodularM a b *ᵥ y)) ∧
    (∀ (a a' : ℝ) {b b' θ : ℝ}, b = 0 → b' = 0 → θ = 0 →
      diracPotentialV a a' b b' θ = (a' / a) • σx) ∧
    (∀ {ψ₁ ψ₂ w : ℝ → ℂ} {s : ℝ},
      ContDiffAt ℝ 2 ψ₁ s → ContDiffAt ℝ 2 ψ₂ s → ContDiffAt ℝ 1 w s →
      wittenOp w (wittenOp w (fun u => ![ψ₁ u, ψ₂ u])) s 0 =
        -iteratedDeriv 2 ψ₁ s + (w s ^ 2 + deriv w s) * ψ₁ s ∧
      wittenOp w (wittenOp w (fun u => ![ψ₁ u, ψ₂ u])) s 1 =
        -iteratedDeriv 2 ψ₂ s + (w s ^ 2 - deriv w s) * ψ₂ s) ∧
    (∀ {ι : Type} {γ : ι → ℝ}, Function.Injective γ →
      ∀ lam : ℝ, Module.finrank ℂ (scalarEigenspace γ lam) ≤ 1) ∧
    (∀ u v : ZetaFockDom,
      inner ℂ (zetaFockOp u) (v : ZetaFockSpace) = inner ℂ (u : ZetaFockSpace) (zetaFockOp v)) ∧
    (∀ (φ : ℝ → ℂ), Summable (fun p : ZetaFockIdx => ‖φ p.1.1‖) →
      ∑' p : ZetaFockIdx, φ p.1.1 =
        ∑' x : {γ : ℝ // IsNontrivialZetaZero (1 / 2 + I * γ)},
          (analyticOrderNatAt riemannZeta (1 / 2 + I * x.1) : ℂ) * φ x.1) ∧
    (∀ {ψ : ℝ → ℂ} {γ : ℝ}, DifferentiableOn ℝ ψ (Set.Ioi 0) →
      (∀ x : ℝ, 0 < x → -I * ((x : ℂ) * deriv ψ x + (1 / 2 : ℂ) * ψ x) = (γ : ℂ) * ψ x) →
      MeasureTheory.IntegrableOn (fun x : ℝ => ‖ψ x‖ ^ 2) (Set.Ioi 0) →
      ∀ x : ℝ, 0 < x → ψ x = 0) ∧
    (∀ {q T : ℝ}, 0 < q → 0 < T → 4 * Real.pi / q < T →
      let s_turn : ℝ := (1 / 2) * Real.log (q * T / (4 * Real.pi))
      let u₀ : ℝ := 4 * Real.pi / (q * T)
      (1 / Real.pi) * ∫ s in (0 : ℝ)..s_turn,
        Real.sqrt (T ^ 2 - (16 * Real.pi ^ 2 / q ^ 2) * Real.exp (4 * s)) =
          (T / (2 * Real.pi)) *
            (Real.log ((1 + Real.sqrt (1 - u₀ ^ 2)) / u₀) - Real.sqrt (1 - u₀ ^ 2))) :=
  ⟨_root_.hilbertPolya, _root_.generalizedHilbertPolya, _root_.riemannHypothesis,
    _root_.LFunction_eq_zero_re,
    differentiable_riemannXi, riemannXi_even, riemannXi_eq_zero_iff, convStar_translate,
    fun hs₁ hc₁ hs₂ hc₂ => convStar_dilationGen_symm hs₁ hc₁ hs₂ hc₂,
    fun {_V} _ B hL hS D hD {_ψ _z} hψ him => krein_ghost_vanishing_self_pairing B hL hS D hD hψ him,
    riemannHypothesis_of_cap, diracPotentialV_symm, diracPotentialV_trace,
    fun ha y => pointwise_norm_isometry ha y,
    fun a a' {_b _b' _θ} hb hb' hθ => real_char_chiral_vanishing a a' hb hb' hθ,
    fun h1 h2 hw => witten_susy_square h1 h2 hw,
    fun hγ lam => scalar_multiplicity_drop hγ lam,
    zetaFockOp_symm, fock_zeta_exact_trace,
    fun hd he hl2 => bk_no_point_spectrum hd he hl2,
    fun hq hT h4 => confining_wkb_exact_action hq hT h4⟩
end Master
end
end SatisfyingHP
