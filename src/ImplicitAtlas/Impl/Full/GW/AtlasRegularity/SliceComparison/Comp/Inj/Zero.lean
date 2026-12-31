import ImplicitAtlas.Specs.Full.GW.SliceHomeoStages

/-!
# A transverse zero stays unique under `C¹` convergence
-/

noncomputable section
set_option autoImplicit false
open scoped ContDiff Topology
open Filter Set Metric

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Inj.Zero

/-- Maps `F j → F0` in `C¹` on a disc, composed with a local equation `hfun` which is
transverse to `F0` at the origin, have at most one zero close to the origin. -/
theorem zeros_unique {K : Type*} {l : Filter K} {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (F : K → ℂ → G) (F0 : ℂ → G) (hfun : G → ℝ × ℝ) (Ω : Set G)
    (hΩo : IsOpen Ω) (h0Ω : (0:G) ∈ Ω) (hfunsm : ContDiffOn ℝ ∞ hfun Ω) (ρ : ℝ) (hρ : 0 < ρ)
    (hF0 : ContDiffOn ℝ ∞ F0 (ball 0 ρ)) (hF00 : F0 0 = 0)
    (hF : ∀ᶠ j in l, ContDiffOn ℝ ∞ (F j) (ball 0 ρ))
    (hunif : TendstoUniformlyOn F F0 l (ball 0 ρ))
    (δ : ℝ) (hδ : 0 < δ)
    (hC1 : ∀ c, 0 < c → ∀ᶠ j in l, ∀ w ∈ closedBall (0:ℂ) δ,
      ‖fderiv ℝ (F j) w - fderiv ℝ F0 w‖ ≤ c)
    (hsurj : Function.Surjective ((fderiv ℝ hfun 0).comp (fderiv ℝ F0 0))) :
    ∃ δ' : ℝ, 0 < δ' ∧ δ' < ρ ∧ ∀ᶠ j in l,
      (∀ ζ ∈ closedBall (0:ℂ) δ', F j ζ ∈ Ω) ∧
      ∀ z1 ∈ closedBall (0:ℂ) δ', ∀ z2 ∈ closedBall (0:ℂ) δ',
        hfun (F j z1) = 0 → hfun (F j z2) = 0 → z1 = z2 := by
  have h1le : (1 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  obtain ⟨A0, hA0⟩ : ∃ A0 : ℂ →L[ℝ] G, A0 = fderiv ℝ F0 0 := ⟨_, rfl⟩
  obtain ⟨L0, hL0d⟩ : ∃ L0 : ℂ →L[ℝ] ℝ × ℝ, L0 = (fderiv ℝ hfun 0).comp A0 := ⟨_, rfl⟩
  have hL0 : Function.Surjective L0 := by rw [hL0d, hA0]; exact hsurj
  have hinj0 : Function.Injective L0 :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L0.toLinearMap)
      (by rw [Complex.finrank_real_complex, Module.finrank_prod, Module.finrank_self])).2 hL0
  obtain ⟨M, hM, hMv⟩ : ∃ M : ℝ, 0 < M ∧ ∀ v : ℂ, ‖v‖ ≤ M * ‖L0 v‖ := by
    let e0 : ℂ ≃L[ℝ] ℝ × ℝ :=
      (LinearEquiv.ofBijective L0.toLinearMap ⟨hinj0, hL0⟩).toContinuousLinearEquiv
    refine ⟨‖(e0.symm : ℝ × ℝ →L[ℝ] ℂ)‖ + 1, by positivity, fun v => ?_⟩
    have hv : (e0.symm : ℝ × ℝ →L[ℝ] ℂ) (L0 v) = v := e0.symm_apply_apply v
    calc ‖v‖ = ‖(e0.symm : ℝ × ℝ →L[ℝ] ℂ) (L0 v)‖ := by rw [hv]
      _ ≤ ‖(e0.symm : ℝ × ℝ →L[ℝ] ℂ)‖ * ‖L0 v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖(e0.symm : ℝ × ℝ →L[ℝ] ℂ)‖ + 1) * ‖L0 v‖ := by
          gcongr; exact le_add_of_nonneg_right zero_le_one
  have hfundc : ContinuousOn (fderiv ℝ hfun) Ω := hfunsm.continuousOn_fderiv_of_isOpen hΩo h1le
  have hΦ : ContinuousOn (fun q : G × (ℂ →L[ℝ] G) => (fderiv ℝ hfun q.1).comp q.2)
      (Ω ×ˢ univ) :=
    (hfundc.comp continuousOn_fst (fun q hq => hq.1)).clm_comp continuousOn_snd
  have hΦat : ContinuousAt (fun q : G × (ℂ →L[ℝ] G) => (fderiv ℝ hfun q.1).comp q.2) (0, A0) :=
    hΦ.continuousAt ((hΩo.prod isOpen_univ).mem_nhds ⟨h0Ω, trivial⟩)
  obtain ⟨ε, hε, hεP⟩ : ∃ ε > 0, ∀ y : G, ∀ A : ℂ →L[ℝ] G, ‖y‖ < ε →
      ‖A - A0‖ < ε → y ∈ Ω ∧ ‖(fderiv ℝ hfun y).comp A - L0‖ ≤ 1/(2*M) := by
    have h1 : ∀ᶠ q : G × (ℂ →L[ℝ] G) in 𝓝 (0, A0),
        q.1 ∈ Ω ∧ ‖(fderiv ℝ hfun q.1).comp q.2 - L0‖ ≤ 1/(2*M) := by
      have h2 : ∀ᶠ q : G × (ℂ →L[ℝ] G) in 𝓝 (0, A0), q.1 ∈ Ω :=
        continuous_fst.tendsto ((0 : G), A0) (hΩo.mem_nhds h0Ω)
      have h3 := hΦat.tendsto.eventually
        (Metric.closedBall_mem_nhds _ (show (0:ℝ) < 1/(2*M) by positivity))
      filter_upwards [h2, h3] with q q2 q3
      rw [hL0d]
      exact ⟨q2, mem_closedBall_iff_norm.1 q3⟩
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 h1
    refine ⟨ε, hε, fun y A hy hA => hb (y := (y, A)) ?_⟩
    rw [Prod.dist_eq]
    exact max_lt (by rwa [dist_zero_right]) (by rwa [dist_eq_norm])
  have hF0d : DifferentiableAt ℝ F0 0 :=
    (hF0.differentiableOn h1le).differentiableAt (ball_mem_nhds 0 hρ)
  have hF0dc : ContinuousAt (fderiv ℝ F0) 0 :=
    (hF0.continuousOn_fderiv_of_isOpen isOpen_ball h1le).continuousAt (ball_mem_nhds 0 hρ)
  obtain ⟨δ', hδ', hδ'δ, hδ'ρ, hsm'⟩ : ∃ δ' : ℝ, 0 < δ' ∧ δ' ≤ δ ∧ δ' < ρ ∧
      ∀ w ∈ closedBall (0:ℂ) δ', ‖F0 w‖ < ε/2 ∧ ‖fderiv ℝ F0 w - A0‖ < ε/2 := by
    have h1 : ∀ᶠ w in 𝓝 (0:ℂ), ‖F0 w‖ < ε/2 ∧ ‖fderiv ℝ F0 w - A0‖ < ε/2 := by
      have h2 := hF0d.continuousAt.tendsto.eventually (Metric.ball_mem_nhds (F0 0) (half_pos hε))
      have h3 := hF0dc.tendsto.eventually
        (Metric.ball_mem_nhds (fderiv ℝ F0 0) (half_pos hε))
      filter_upwards [h2, h3] with w w2 w3
      rw [hF00] at w2
      rw [hA0]
      exact ⟨mem_ball_zero_iff.1 w2, mem_ball_iff_norm.1 w3⟩
    obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.1 h1
    refine ⟨min (min δ (ρ/2)) (r/2), lt_min (lt_min hδ (half_pos hρ)) (half_pos hr),
      (min_le_left _ _).trans (min_le_left _ _),
      lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (half_lt_self hρ),
      fun w hw => hb ?_⟩
    exact lt_of_le_of_lt (mem_closedBall.1 hw)
      (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr))
  have hclose : ∀ᶠ j in l, ∀ w ∈ closedBall (0:ℂ) δ', ‖F j w - F0 w‖ < ε/2 := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hunif (ε/2) (half_pos hε)] with j hj w hw
    rw [← dist_eq_norm, dist_comm]
    exact hj w (mem_ball.2 (lt_of_le_of_lt (mem_closedBall.1 hw) hδ'ρ))
  refine ⟨δ', hδ', hδ'ρ, ?_⟩
  filter_upwards [hF, hclose, hC1 (ε/4) (by positivity)] with j hFj hcl hd
  have hGd : ∀ ζ ∈ closedBall (0:ℂ) δ', F j ζ ∈ Ω ∧
      HasFDerivWithinAt (hfun ∘ F j) ((fderiv ℝ hfun (F j ζ)).comp (fderiv ℝ (F j) ζ))
        (closedBall (0:ℂ) δ') ζ ∧
      ‖(fderiv ℝ hfun (F j ζ)).comp (fderiv ℝ (F j) ζ) - L0‖ ≤ 1/(2*M) := by
    intro ζ hζ
    have hζρ : ζ ∈ ball (0:ℂ) ρ := mem_ball.2 (lt_of_le_of_lt (mem_closedBall.1 hζ) hδ'ρ)
    have hζδ : ζ ∈ closedBall (0:ℂ) δ := closedBall_subset_closedBall hδ'δ hζ
    have hy : ‖F j ζ‖ < ε := by
      have t1 := norm_add_le (F j ζ - F0 ζ) (F0 ζ)
      rw [sub_add_cancel] at t1
      have t2 := hcl ζ hζ
      have t3 := (hsm' ζ hζ).1
      linarith
    have hA : ‖fderiv ℝ (F j) ζ - A0‖ < ε := by
      have t1 := norm_add_le (fderiv ℝ (F j) ζ - fderiv ℝ F0 ζ) (fderiv ℝ F0 ζ - A0)
      rw [sub_add_sub_cancel] at t1
      have t2 := hd ζ hζδ
      have t3 := (hsm' ζ hζ).2
      linarith
    obtain ⟨hyΩ, hΦle⟩ := hεP _ _ hy hA
    refine ⟨hyΩ, ?_, hΦle⟩
    have hFd : DifferentiableAt ℝ (F j) ζ :=
      (hFj.differentiableOn h1le).differentiableAt (isOpen_ball.mem_nhds hζρ)
    have hh : HasFDerivAt hfun (fderiv ℝ hfun (F j ζ)) (F j ζ) :=
      ((hfunsm.differentiableOn h1le).differentiableAt (hΩo.mem_nhds hyΩ)).hasFDerivAt
    exact (hh.comp ζ hFd.hasFDerivAt).hasFDerivWithinAt
  refine ⟨fun ζ hζ => (hGd ζ hζ).1, fun z1 hz1 z2 hz2 hG1 hG2 => ?_⟩
  have hb : ‖(hfun ∘ F j) z2 - (hfun ∘ F j) z1 - L0 (z2 - z1)‖ ≤ 1/(2*M) * ‖z2 - z1‖ :=
    (convex_closedBall (0:ℂ) δ').norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (f := hfun ∘ F j) (f' := fun ζ => (fderiv ℝ hfun (F j ζ)).comp (fderiv ℝ (F j) ζ))
      (φ := L0) (fun ζ hζ => (hGd ζ hζ).2.1) (fun ζ hζ => (hGd ζ hζ).2.2) hz1 hz2
  rw [Function.comp_apply, Function.comp_apply, hG1, hG2, sub_self, zero_sub, norm_neg] at hb
  have hZZ : z2 - z1 = 0 := by
    have h3 := hMv (z2 - z1)
    have h4 : M * ‖L0 (z2 - z1)‖ ≤ ‖z2 - z1‖ / 2 := by
      refine (mul_le_mul_of_nonneg_left hb hM.le).trans_eq ?_
      field_simp
      ring
    have h5 := norm_nonneg (z2 - z1)
    exact norm_le_zero_iff.1 (by linarith)
  exact (sub_eq_zero.1 hZZ).symm

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Inj.Zero
