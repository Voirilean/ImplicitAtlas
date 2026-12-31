import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Lift.DivisorChart

/-! Local `C^{max 1 l}` moving intersection branch via the Banach IFT in a divisor chart. -/
noncomputable section
open scoped Manifold ContDiff ENNReal Topology
namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Lift
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open Set Filter

variable {g n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] {M_symp : ClosedSymplectic E X}
  {atlas : ThickeningAtlas} {J : TameJ M_symp} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  {a : ThickenedMap J β α} {k : ℕ} {p : ℝ}

/-- Local `C^{max 1 l}` moving intersection near a single transverse intersection branch `z₀`. -/
theorem local_moving_intersection
    {l : ℕ} (M : Model a k p) (c : Coordinates M)
    (d : ThickeningDatum g n atlas J)
    (hinc : d.incident a.domain a.u)
    {z₀ : a.domain.curve.N} (hz₀_car : a.u (a.domain.curve.ν z₀) ∈ d.D.carrier)
    {R₁ : Set M.U} (hR₁_open : IsOpen R₁) (h0R₁ : (0 : M.U) ∈ R₁)
    (hvary : letI := J.ac.manifold
      ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, M.U)) 𝓘(ℝ, E) (max 1 l : ℕ)
        (fun q : a.domain.curve.N × M.U => vary c q.2 (a.domain.curve.ν q.1))
        (Set.univ ×ˢ R₁)) :
    ∃ (R_loc : Set M.U) (V_loc : Set a.domain.curve.N) (x_loc : M.U → a.domain.curve.N),
      IsOpen R_loc ∧ (0 : M.U) ∈ R_loc ∧ R_loc ⊆ R₁ ∧
      IsOpen V_loc ∧ z₀ ∈ V_loc ∧
      x_loc 0 = z₀ ∧
      ContMDiffOn 𝓘(ℝ, M.U) 𝓘(ℝ, ℂ) (max 1 l : ℕ) x_loc R_loc ∧
      ∀ t ∈ R_loc,
        x_loc t ∈ V_loc ∧
        (∀ z ∈ V_loc, vary c t (a.domain.curve.ν z) ∉ d.D.bdry) ∧
        (∀ z ∈ V_loc, vary c t (a.domain.curve.ν z) ∈ d.D.carrier ↔ z = x_loc t) ∧
        a.domain.curve.ν (x_loc t) ∉ specialPoints a.domain ∧
        Function.Surjective (normalDerivative d.D a.domain (vary c t)
          (a.domain.curve.ν (x_loc t))) := by
  letI : IsManifold 𝓘(ℝ, E) ∞ X := J.ac.manifold
  letI : IsManifold 𝓘(ℝ, E) 1 X := IsManifold.of_le (n := ∞) (by simp)
  letI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  letI : IsManifold 𝓘(ℝ, ℂ) 1 a.domain.curve.N := IsManifold.of_le (n := ∞) (by simp)
  have hz₀_nbdry : a.u (a.domain.curve.ν z₀) ∉ d.D.bdry := fun hb => by
    have hmem : a.domain.curve.ν z₀ ∈ a.u ⁻¹' d.D.bdry := hb
    rw [hinc.2.1] at hmem; exact hmem
  have hz₀_nspec : a.domain.curve.ν z₀ ∉ specialPoints a.domain := (hinc.2.2.1 _ hz₀_car).1
  have hz₀_surj : Function.Surjective (normalDerivative d.D a.domain a.u (a.domain.curve.ν z₀)) :=
    (hinc.2.2.1 _ hz₀_car).2
  obtain ⟨c_D, hc_D, hx₀_src, p_D, _, hnorm_surj, htang₀, hcases₀⟩ :=
    d.D.localModel (a.u (a.domain.curve.ν z₀)) hz₀_car
  have hcar : ∀ y ∈ c_D.source, (y ∈ d.D.carrier ↔ p_D (c_D y) = 0) ∧ y ∉ d.D.bdry := by
    rcases hcases₀ with ⟨_, h⟩ | ⟨hb, _⟩
    · exact h
    · exact (hz₀_nbdry hb).elim
  set ψ := chartAt ℂ z₀
  set w₀ : ℂ := ψ z₀
  have hψ0 : ψ.symm w₀ = z₀ := ψ.left_inv (mem_chart_source ℂ z₀)
  set G : M.U × ℂ → ℝ × ℝ := fun q => p_D (c_D (vary c q.1 (a.domain.curve.ν (ψ.symm q.2))))
  have hG0 : G (0, w₀) = 0 := by
    simp only [G, vary_zero, hψ0]; exact (hcar _ hx₀_src).1.1 hz₀_car
  have hG_smooth : ContDiffAt ℝ (max 1 l : ℕ) G (0, w₀) := by
    have hψs : ContMDiffAt 𝓘(ℝ, M.U × ℂ) 𝓘(ℝ, ℂ) (max 1 l : ℕ)
        (fun q : M.U × ℂ => ψ.symm q.2) (0, w₀) :=
      ((contMDiffOn_chart_symm (n := ∞).of_le (mod_cast le_top)).contMDiffAt
        (ψ.open_target.mem_nhds (mem_chart_target ℂ z₀))).comp (0, w₀) contDiffAt_snd.contMDiffAt
    have hv_at : ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, M.U)) 𝓘(ℝ, E) (max 1 l : ℕ)
        (fun q : a.domain.curve.N × M.U => vary c q.2 (a.domain.curve.ν q.1)) (ψ.symm w₀, 0) := by
      rw [hψ0]; exact hvary.contMDiffAt ((isOpen_univ.prod hR₁_open).mem_nhds ⟨mem_univ _, h0R₁⟩)
    have hvu := hv_at.comp (0, w₀) (hψs.prod_mk contDiffAt_fst.contMDiffAt)
    have hcD_at : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) (max 1 l : ℕ) c_D
        (vary c 0 (a.domain.curve.ν (ψ.symm w₀))) := by
      rw [vary_zero, hψ0]
      exact ((contMDiffOn_of_mem_maximalAtlas hc_D).of_le (mod_cast le_top)).contMDiffAt
        (c_D.open_source.mem_nhds hx₀_src)
    exact contMDiffAt_iff_contDiffAt.1
      ((p_D.contDiff.contMDiff.contMDiffAt.of_le (mod_cast le_top)).comp (0, w₀)
        (hcD_at.comp (0, w₀) hvu))
  set Lw : ℂ →L[ℝ] ℝ × ℝ := fderiv ℝ (fun w : ℂ => G (0, w)) w₀
  have hLw_surj : Function.Surjective Lw := by
    have hψ_surj := surjective_mfderiv_chart_symm z₀ (mem_chart_target ℂ z₀)
    have hc_D_at : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) c_D (a.u (a.domain.curve.ν z₀)) :=
      ((contMDiffOn_of_mem_maximalAtlas hc_D).mdifferentiableOn (by simp)).mdifferentiableAt
        (c_D.open_source.mem_nhds hx₀_src)
    have hu_at : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (a.u ∘ a.domain.curve.ν) z₀ :=
      (a.smooth.mdifferentiable (by simp)) z₀
    have hψ_at : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ.symm w₀ :=
      (contMDiffOn_chart_symm (n := ∞).mdifferentiableOn (by simp)).mdifferentiableAt
        (ψ.open_target.mem_nhds (mem_chart_target ℂ z₀))
    have hLw_eq : Lw = p_D.comp ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c_D (a.u (a.domain.curve.ν z₀))).comp
        ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (a.u ∘ a.domain.curve.ν) z₀).comp
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ.symm w₀))) := by
      have h1 := p_D.hasFDerivAt.hasMFDerivAt.comp (a.u (a.domain.curve.ν z₀)) hc_D_at.hasMFDerivAt
      have h2 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) ((⇑p_D ∘ ↑c_D) ∘ (a.u ∘ a.domain.curve.ν))
          (ψ.symm w₀)
          ((p_D.comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c_D (a.u (a.domain.curve.ν z₀)))).comp
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (a.u ∘ a.domain.curve.ν) z₀)) := by
        rw [hψ0]; exact h1.comp z₀ hu_at.hasMFDerivAt
      simpa only [Lw, G, vary_zero, Function.comp_def] using
        (h2.comp w₀ hψ_at.hasMFDerivAt).hasFDerivAt.fderiv
    rw [hLw_eq]
    intro y
    obtain ⟨v, hv⟩ := hnorm_surj y
    have hsup := (normalDerivative_surjective_iff d.D a.domain a.u (a.domain.curve.ν z₀)).1 hz₀_surj
    obtain ⟨u1, ⟨dz, hdz⟩, u2, hu2, hsum⟩ := Submodule.mem_sup.1
      (show v ∈ LinearMap.range (curveDerivative a.domain a.u (a.domain.curve.ν z₀)) ⊔
        d.D.tangent (a.domain.curve.ν z₀ |> a.u) from hsup.symm ▸ Submodule.mem_top)
    have hb : branchAt a.domain (a.domain.curve.ν z₀) = z₀ :=
      branchAt_unique a.domain (a.domain.curve.ν z₀) hz₀_nspec z₀ rfl
    have hu1_eq : u1 = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (a.u ∘ a.domain.curve.ν) z₀ (dz : ℂ) := by
      rw [← hdz]; unfold curveDerivative
      generalize branchAt a.domain (a.domain.curve.ν z₀) = b at hb dz ⊢
      subst hb; rfl
    obtain ⟨dw, hdw⟩ := hψ_surj (show TangentSpace 𝓘(ℝ, ℂ) (ψ.symm w₀) from (dz : ℂ))
    have hu2_ker : p_D (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c_D (a.u (a.domain.curve.ν z₀)) u2) = 0 := by
      rw [htang₀] at hu2; exact hu2
    refine ⟨dw, ?_⟩
    rw [← hv, ← hsum, map_add]
    change p_D (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c_D (a.u (a.domain.curve.ν z₀))
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (a.u ∘ a.domain.curve.ν) z₀
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ.symm w₀ dw))) =
      p_D (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c_D (a.u (a.domain.curve.ν z₀)) u1) +
      p_D (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c_D (a.u (a.domain.curve.ν z₀)) u2)
    rw [show (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ.symm w₀ dw : ℂ) = (dz : ℂ) from hdw,
      ← hu1_eq, hu2_ker, add_zero]
  have hLw_bij : Function.Bijective Lw := by
    have hfin : Module.finrank ℝ ℂ = Module.finrank ℝ (ℝ × ℝ) := by
      simp [Complex.finrank_real_complex]
    exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).2 hLw_surj, hLw_surj⟩
  let B : ℂ ≃L[ℝ] ℝ × ℝ := ContinuousLinearEquiv.ofBijective Lw
    (LinearMap.ker_eq_bot.2 hLw_bij.1) (LinearMap.range_eq_top.2 hLw_bij.2)
  set Φ : M.U × ℂ → M.U × (ℝ × ℝ) := fun q => (q.1, G q)
  have hΦ_smooth : ContDiffAt ℝ (max 1 l : ℕ) Φ (0, w₀) := contDiffAt_fst.prod hG_smooth
  have hG_strict : HasStrictFDerivAt G (fderiv ℝ G (0, w₀)) (0, w₀) :=
    hG_smooth.hasStrictFDerivAt (by exact_mod_cast le_max_left 1 l)
  have hΦ_strict : HasStrictFDerivAt Φ
      ((ContinuousLinearMap.fst ℝ M.U ℂ).prod (fderiv ℝ G (0, w₀))) (0, w₀) :=
    (hasStrictFDerivAt_fst (𝕜 := ℝ)).prod hG_strict
  set A : M.U →L[ℝ] ℝ × ℝ := (fderiv ℝ G (0, w₀)).comp (ContinuousLinearMap.inl ℝ M.U ℂ)
  have hLw_eq_inr : (fderiv ℝ G (0, w₀)).comp (ContinuousLinearMap.inr ℝ M.U ℂ) = Lw := by
    have h1 := hG_strict.hasFDerivAt.comp w₀
      ((hasFDerivAt_const (0 : M.U) w₀).prod (hasFDerivAt_id w₀))
    exact h1.fderiv.symm
  have hG_split : ∀ (dt : M.U) (dw : ℂ), fderiv ℝ G (0, w₀) (dt, dw) = A dt + B dw := by
    intro dt dw
    have hp : (dt, dw) = ContinuousLinearMap.inl ℝ M.U ℂ dt +
        ContinuousLinearMap.inr ℝ M.U ℂ dw := by ext <;> simp
    rw [hp, map_add, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply,
      hLw_eq_inr]; rfl
  let DΦ_lin : (M.U × ℂ) ≃ₗ[ℝ] (M.U × (ℝ × ℝ)) :=
    { toLinearMap := ((ContinuousLinearMap.fst ℝ M.U ℂ).prod (fderiv ℝ G (0, w₀))).toLinearMap
      invFun := fun q => (q.1, B.symm (q.2 - A q.1))
      left_inv := fun ⟨dt, dw⟩ => Prod.ext rfl (by
        change B.symm (fderiv ℝ G (0, w₀) (dt, dw) - A dt) = dw
        rw [hG_split, add_sub_cancel_left, B.symm_apply_apply])
      right_inv := fun ⟨dt, dy⟩ => Prod.ext rfl (by
        change fderiv ℝ G (0, w₀) (dt, B.symm (dy - A dt)) = dy
        rw [hG_split, B.apply_symm_apply, add_sub_cancel]) }
  let DΦ : (M.U × ℂ) ≃L[ℝ] (M.U × (ℝ × ℝ)) :=
    { DΦ_lin with
      continuous_toFun := ((ContinuousLinearMap.fst ℝ M.U ℂ).prod (fderiv ℝ G (0, w₀))).continuous
      continuous_invFun := continuous_fst.prod_mk
        (B.symm.continuous.comp (continuous_snd.sub (A.continuous.comp continuous_fst))) }
  have hΦ_equiv : HasStrictFDerivAt Φ (DΦ : (M.U × ℂ) →L[ℝ] (M.U × (ℝ × ℝ))) (0, w₀) := hΦ_strict
  let eΦ := hΦ_equiv.toPartialHomeomorph Φ
  have hinv_smooth : ContDiffAt ℝ (max 1 l : ℕ) eΦ.symm (0, (0 : ℝ × ℝ)) := by
    have h0eq : Φ (0, w₀) = (0, (0 : ℝ × ℝ)) := Prod.ext rfl hG0
    rw [← h0eq]
    exact hΦ_smooth.to_localInverse hΦ_equiv.hasFDerivAt (by exact_mod_cast le_max_left 1 l)
  set w_fun : M.U → ℂ := fun t => (eΦ.symm (t, 0)).2
  set x_loc : M.U → a.domain.curve.N := fun t => ψ.symm (w_fun t)
  have hw_zero : w_fun 0 = w₀ := by
    have hleft := eΦ.left_inv hΦ_equiv.mem_toPartialHomeomorph_source
    have hcoe : eΦ (0, w₀) = (0, (0 : ℝ × ℝ)) := Prod.ext rfl hG0
    rw [hcoe] at hleft; exact congrArg Prod.snd hleft
  have hx_zero : x_loc 0 = z₀ := by simp only [x_loc, hw_zero, hψ0]
  have hw_smooth : ContDiffAt ℝ (max 1 l : ℕ) w_fun 0 :=
    contDiffAt_snd.comp (0 : M.U)
      (hinv_smooth.comp (0 : M.U) (contDiffAt_id.prod contDiffAt_const))
  have hx_cont0 : ContinuousAt x_loc 0 := by
    have hψc : ContinuousAt ψ.symm (w_fun 0) := by
      rw [hw_zero]; exact ψ.continuousAt_symm (mem_chart_target ℂ z₀)
    exact ContinuousAt.comp (g := ψ.symm) (f := w_fun) hψc hw_smooth.continuousAt
  have hnspec_open : IsOpen (a.domain.curve.ν ⁻¹' specialPoints a.domain)ᶜ :=
    (isClosed_preimage_specialPoints a.domain).isOpen_compl
  obtain ⟨R_a, W_a, hRa_open, h0Ra, hWa_open, hw0Wa, hWa_tgt, hRaWa_sub⟩ :
      ∃ R_a : Set M.U, ∃ W_a : Set ℂ, IsOpen R_a ∧ (0 : M.U) ∈ R_a ∧
        IsOpen W_a ∧ w₀ ∈ W_a ∧ W_a ⊆ ψ.target ∧ R_a ×ˢ W_a ⊆ eΦ.source := by
    have hmem : (0, w₀) ∈ eΦ.source ∩ (Set.univ ×ˢ ψ.target) :=
      ⟨hΦ_equiv.mem_toPartialHomeomorph_source, mem_univ _, mem_chart_target ℂ z₀⟩
    obtain ⟨R_a, W_a, hRa, hWa, h0Ra, hw0Wa, hsub⟩ :=
      isOpen_prod_iff.1 (eΦ.open_source.inter (isOpen_univ.prod ψ.open_target)) 0 w₀ hmem
    exact ⟨R_a, W_a, hRa, h0Ra, hWa, hw0Wa,
      fun w hw => (hsub (show (0, w) ∈ R_a ×ˢ W_a from ⟨h0Ra, hw⟩)).2.2,
      fun q hq => (hsub hq).1⟩
  obtain ⟨R_b, V_b, hRb_open, h0Rb, hRb_sub, hVb_open, hz0Vb, hRbVb_cD⟩ :
      ∃ R_b : Set M.U, ∃ V_b : Set a.domain.curve.N, IsOpen R_b ∧ (0 : M.U) ∈ R_b ∧
        R_b ⊆ R₁ ∧ IsOpen V_b ∧ z₀ ∈ V_b ∧
        ∀ t ∈ R_b, ∀ z ∈ V_b, vary c t (a.domain.curve.ν z) ∈ c_D.source := by
    have hopen : IsOpen ((Set.univ ×ˢ R₁) ∩
        (fun q : a.domain.curve.N × M.U => vary c q.2 (a.domain.curve.ν q.1)) ⁻¹' c_D.source) :=
      hvary.continuousOn.isOpen_inter_preimage (isOpen_univ.prod hR₁_open) c_D.open_source
    have hmem : (z₀, (0 : M.U)) ∈ (Set.univ ×ˢ R₁) ∩
        (fun q : a.domain.curve.N × M.U => vary c q.2 (a.domain.curve.ν q.1)) ⁻¹' c_D.source :=
      ⟨⟨mem_univ _, h0R₁⟩, by simpa [vary_zero] using hx₀_src⟩
    obtain ⟨V_b, R_b, hVb, hRb, hz0Vb, h0Rb, hsub⟩ := isOpen_prod_iff.1 hopen z₀ 0 hmem
    exact ⟨R_b, V_b, hRb, h0Rb,
      fun t ht => (hsub (show (z₀, t) ∈ V_b ×ˢ R_b from ⟨hz0Vb, ht⟩)).1.2,
      hVb, hz0Vb, fun t ht z hz => (hsub (show (z, t) ∈ V_b ×ˢ R_b from ⟨hz, ht⟩)).2⟩
  set V_loc : Set a.domain.curve.N :=
    V_b ∩ (a.domain.curve.ν ⁻¹' specialPoints a.domain)ᶜ ∩ (ψ.source ∩ ψ ⁻¹' W_a)
  have hVloc_open : IsOpen V_loc :=
    (hVb_open.inter hnspec_open).inter (ψ.isOpen_inter_preimage hWa_open)
  have hz0Vloc : z₀ ∈ V_loc := ⟨⟨hz0Vb, hz₀_nspec⟩, mem_chart_source ℂ z₀, hw0Wa⟩
  have hsurj_ev : ∀ᶠ t in 𝓝 (0 : M.U),
      Function.Surjective (fderiv ℝ (fun w : ℂ => G (t, w)) (w_fun t)) := by
    have hG_1 : ContDiffAt ℝ 1 G (0, w₀) := hG_smooth.of_le (by exact_mod_cast le_max_left 1 l)
    have hG_on : ∀ᶠ q in 𝓝 ((0 : M.U), w₀), ContDiffAt ℝ 1 G q := hG_1.eventually (by simp)
    have hfderiv_cont : ContinuousAt (fderiv ℝ G) (0, w₀) :=
      (hG_1.fderiv_right (m := 0) (by simp)).continuousAt
    have hT_cont : ContinuousAt (fun t : M.U =>
        B.symm.toContinuousLinearMap.comp
          ((fderiv ℝ G (t, w_fun t)).comp (ContinuousLinearMap.inr ℝ M.U ℂ))) 0 := by
      have h1 : ContinuousAt (fun t : M.U => (t, w_fun t)) 0 :=
        continuousAt_id.prod hw_smooth.continuousAt
      have hf0 : ContinuousAt (fderiv ℝ G) (0, w_fun 0) := by rwa [hw_zero]
      have h2 : ContinuousAt (fun t : M.U => fderiv ℝ G (t, w_fun t)) 0 :=
        ContinuousAt.comp (g := fderiv ℝ G) (f := fun t : M.U => (t, w_fun t)) hf0 h1
      exact ((ContinuousLinearMap.compL ℝ ℂ (ℝ × ℝ) ℂ B.symm.toContinuousLinearMap).continuous.comp
        ((ContinuousLinearMap.compL ℝ ℂ (M.U × ℂ) (ℝ × ℝ)).flip
          (ContinuousLinearMap.inr ℝ M.U ℂ)).continuous).continuousAt.comp h2
    have hT0 : B.symm.toContinuousLinearMap.comp
        ((fderiv ℝ G (0, w_fun 0)).comp (ContinuousLinearMap.inr ℝ M.U ℂ)) = 1 := by
      rw [hw_zero, hLw_eq_inr]; ext dw; exact B.symm_apply_apply dw
    have hnorm : ∀ᶠ t in 𝓝 (0 : M.U),
        ‖1 - B.symm.toContinuousLinearMap.comp
          ((fderiv ℝ G (t, w_fun t)).comp (ContinuousLinearMap.inr ℝ M.U ℂ))‖ < 1 := by
      have hsub_cont : ContinuousAt (fun t : M.U =>
          ‖1 - B.symm.toContinuousLinearMap.comp
            ((fderiv ℝ G (t, w_fun t)).comp (ContinuousLinearMap.inr ℝ M.U ℂ))‖) 0 :=
        (continuous_norm.comp (continuous_const (y := (1 : ℂ →L[ℝ] ℂ)).sub
          continuous_id)).continuousAt.comp hT_cont
      have hsub0 : ‖1 - B.symm.toContinuousLinearMap.comp
          ((fderiv ℝ G (0, w_fun 0)).comp (ContinuousLinearMap.inr ℝ M.U ℂ))‖ < 1 := by
        rw [hT0, sub_self, norm_zero]; norm_num
      exact hsub_cont.eventually (Iio_mem_nhds hsub0)
    have hG_at_t : ∀ᶠ t in 𝓝 (0 : M.U), DifferentiableAt ℝ G (t, w_fun t) := by
      have h1 : Tendsto (fun t : M.U => (t, w_fun t)) (𝓝 0) (𝓝 (0, w₀)) := by
        simpa [hw_zero] using (continuousAt_id.prod hw_smooth.continuousAt).tendsto
      exact h1.eventually (hG_on.mono fun q hq => hq.differentiableAt le_rfl)
    filter_upwards [hnorm, hG_at_t] with t ht_norm ht_diff
    set T : ℂ →L[ℝ] ℂ := B.symm.toContinuousLinearMap.comp
      ((fderiv ℝ G (t, w_fun t)).comp (ContinuousLinearMap.inr ℝ M.U ℂ))
    have hu : IsUnit T := by
      let h1 := Units.oneSub (1 - T) ht_norm
      have heq : (h1 : ℂ →L[ℝ] ℂ) = T := by
        change (1 : ℂ →L[ℝ] ℂ) - (1 - T) = T; abel
      exact heq ▸ h1.isUnit
    have hT_surj : Function.Surjective T := by
      obtain ⟨u, hu_eq⟩ := hu
      rw [← hu_eq]
      intro y
      exact ⟨(↑u⁻¹ : ℂ →L[ℝ] ℂ) y, by
        change ((u : ℂ →L[ℝ] ℂ) * (↑u⁻¹ : ℂ →L[ℝ] ℂ)) y = y; simp⟩
    have hf_eq : fderiv ℝ (fun w : ℂ => G (t, w)) (w_fun t) =
        (fderiv ℝ G (t, w_fun t)).comp (ContinuousLinearMap.inr ℝ M.U ℂ) :=
      (ht_diff.hasFDerivAt.comp (w_fun t)
        ((hasFDerivAt_const t (w_fun t)).prod (hasFDerivAt_id (w_fun t)))).fderiv
    rw [hf_eq]
    intro y
    obtain ⟨dw, hdw⟩ := hT_surj (B.symm y)
    exact ⟨dw, B.symm.injective hdw⟩
  have hR_ev : ∀ᶠ t in 𝓝 (0 : M.U),
      t ∈ R_a ∧ t ∈ R_b ∧ (t, (0 : ℝ × ℝ)) ∈ eΦ.target ∧ w_fun t ∈ W_a ∧ x_loc t ∈ V_loc ∧
      ContDiffAt ℝ (max 1 l : ℕ) w_fun t ∧
      Function.Surjective (fderiv ℝ (fun w : ℂ => G (t, w)) (w_fun t)) := by
    have h0tgt : ((0 : M.U), (0 : ℝ × ℝ)) ∈ eΦ.target := by
      have hmap := eΦ.map_source hΦ_equiv.mem_toPartialHomeomorph_source
      have hcoe : eΦ (0, w₀) = (0, (0 : ℝ × ℝ)) := Prod.ext rfl hG0
      rwa [hcoe] at hmap
    have h1 := (continuousAt_id.prod continuousAt_const).eventually (eΦ.open_target.mem_nhds h0tgt)
    have h1w := hw_smooth.continuousAt.eventually (hWa_open.mem_nhds (hw_zero.symm ▸ hw0Wa))
    have h2 := hx_cont0.eventually (hVloc_open.mem_nhds (hx_zero.symm ▸ hz0Vloc))
    have h3 : ∀ᶠ t in 𝓝 (0 : M.U), ContDiffAt ℝ (max 1 l : ℕ) w_fun t :=
      hw_smooth.eventually (by simp)
    filter_upwards [hRa_open.mem_nhds h0Ra, hRb_open.mem_nhds h0Rb, h1, h1w, h2, h3, hsurj_ev] with
      t hta htb ht1 htw ht2 ht3 ht4
    exact ⟨hta, htb, ht1, htw, ht2, ht3, ht4⟩
  obtain ⟨R_loc, hRloc_sub, hRloc_open, h0Rloc⟩ := _root_.eventually_nhds_iff.1 hR_ev
  refine ⟨R_loc, V_loc, x_loc, hRloc_open, h0Rloc, fun t ht => hRb_sub (hRloc_sub t ht).2.1,
    hVloc_open, hz0Vloc, hx_zero, ?_, fun t ht => ?_⟩
  · intro t ht
    obtain ⟨_, _, _, htw, _, hw_t, _⟩ := hRloc_sub t ht
    have hψs : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (max 1 l : ℕ) ψ.symm (w_fun t) :=
      ((contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (x := z₀) (n := ∞)).of_le
        (WithTop.coe_le_coe.2 le_top)).contMDiffAt (ψ.open_target.mem_nhds (hWa_tgt htw))
    exact (hψs.comp t hw_t.contMDiffAt).contMDiffWithinAt
  · obtain ⟨htRa, htRb, ht_tgt, htw, hx_Vloc, _, ht_surj⟩ := hRloc_sub t ht
    have hx_mem_eΦ : eΦ (eΦ.symm (t, 0)) = (t, 0) := eΦ.right_inv ht_tgt
    have hx_fst : (eΦ.symm (t, 0)).1 = t := congrArg Prod.fst hx_mem_eΦ
    have hx_snd_eq : eΦ.symm (t, 0) = (t, w_fun t) := Prod.ext hx_fst rfl
    have hG_xt : G (t, w_fun t) = 0 := by
      have := congrArg Prod.snd hx_mem_eΦ; rwa [hx_snd_eq] at this
    have hiff : ∀ z ∈ V_loc, vary c t (a.domain.curve.ν z) ∈ d.D.carrier ↔ z = x_loc t := by
      intro z hz
      rw [(hcar _ (hRbVb_cD t htRb z hz.1.1)).1]
      constructor
      · intro hp0
        have hΦz : eΦ (t, ψ z) = (t, 0) := by
          change (t, G (t, ψ z)) = (t, 0)
          exact Prod.ext rfl (by simpa only [G, ψ.left_inv hz.2.1] using hp0)
        have hw_eq : ψ z = w_fun t := congrArg Prod.snd
          ((eΦ.left_inv (hRaWa_sub (show (t, ψ z) ∈ R_a ×ˢ W_a from ⟨htRa, hz.2.2⟩))).symm.trans
            (congrArg eΦ.symm hΦz))
        exact (ψ.left_inv hz.2.1).symm.trans (congrArg ψ.symm hw_eq)
      · rintro rfl
        simpa only [G, x_loc, ψ.left_inv hx_Vloc.2.1] using hG_xt
    refine ⟨hx_Vloc, fun z hz => (hcar _ (hRbVb_cD t htRb z hz.1.1)).2, hiff, hx_Vloc.1.2, ?_⟩
    have hv_at : ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, M.U)) 𝓘(ℝ, E) 1
        (fun q : a.domain.curve.N × M.U => vary c q.2 (a.domain.curve.ν q.1)) (x_loc t, t) :=
      (hvary.of_le (by exact_mod_cast le_max_left 1 l)).contMDiffAt
        ((isOpen_univ.prod hR₁_open).mem_nhds ⟨mem_univ _, hRb_sub htRb⟩)
    have hv_mdiff : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E)
        (vary c t ∘ a.domain.curve.ν) (x_loc t) :=
      (hv_at.comp (x_loc t) (contMDiffAt_id.prod_mk contMDiffAt_const)).mdifferentiableAt le_rfl
    have hw_tgt : w_fun t ∈ ψ.target := hWa_tgt htw
    have hψxt : ψ (x_loc t) = w_fun t := ψ.right_inv hw_tgt
    have hGt_diff : DifferentiableAt ℝ (fun w : ℂ => G (t, w)) (ψ (x_loc t)) := by
      rw [hψxt]
      have hψs : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 ψ.symm (w_fun t) :=
        ((contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (x := z₀) (n := ∞)).of_le
          (WithTop.coe_le_coe.2 le_top)).contMDiffAt (ψ.open_target.mem_nhds hw_tgt)
      have hcD_at : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 1 c_D (vary c t (a.domain.curve.ν (x_loc t))) :=
        ((contMDiffOn_of_mem_maximalAtlas hc_D).of_le
          (WithTop.coe_le_coe.2 le_top)).contMDiffAt
          (c_D.open_source.mem_nhds (hRbVb_cD t htRb (x_loc t) hx_Vloc.1.1))
      have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) 1 (fun w : ℂ => G (t, w)) (w_fun t) :=
        (p_D.contDiff.contMDiff.contMDiffAt.of_le
          (WithTop.coe_le_coe.2 le_top)).comp (w_fun t)
          (hcD_at.comp (w_fun t) (hv_at.comp (w_fun t) (hψs.prod_mk contMDiffAt_const)))
      exact (contMDiffAt_iff_contDiffAt.1 h1).differentiableAt le_rfl
    exact surjective_normalDerivative_of_chart d hc_D hcar hx_Vloc.1.2
      (hRbVb_cD t htRb (x_loc t) hx_Vloc.1.1) ((hiff (x_loc t) hx_Vloc).2 rfl) hv_mdiff
      (surjective_fderiv_chartAt_of_chartAt (z₀ := z₀) (z := x_loc t)
        (f := fun z => p_D (c_D (vary c t (a.domain.curve.ν z))))
        hx_Vloc.2.1 hGt_diff (by rwa [hψxt]))

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Lift
