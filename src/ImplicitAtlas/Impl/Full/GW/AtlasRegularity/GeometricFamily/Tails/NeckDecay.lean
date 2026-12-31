import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Tails.Wirtinger

/-!
# Sharp exponential decay on a long cylinder

If `v = ∂_θ w` satisfies `∂_s v = -(2π)⁻¹ (R ∂_θ v + ∂_θ g)` with `R` a skew isometry and `g`
a small perturbation, then `f(s) = ∫ ‖v(s,θ)‖² dθ` satisfies `f'' ≥ (2μ)² f`, hence decays
like `e^{-2μ d}` away from the ends of the cylinder.
-/

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Tails

open MeasureTheory Set Filter
open scoped InnerProductSpace Real ContDiff Topology

/-- A convex comparison: `f'' ≥ λ² f` and `f ≥ 0` force decay from both ends. -/
lemma le_exp_ends {lam T1 T2 : ℝ} (hlam : 0 < lam) {f f' f'' : ℝ → ℝ}
    (hf0 : ∀ s ∈ Icc T1 T2, 0 ≤ f s)
    (h1 : ∀ s ∈ Icc T1 T2, HasDerivAt f (f' s) s)
    (h2 : ∀ s ∈ Icc T1 T2, HasDerivAt f' (f'' s) s)
    (hc : ∀ s ∈ Icc T1 T2, lam ^ 2 * f s ≤ f'' s) :
    ∀ s ∈ Icc T1 T2,
      f s ≤ Real.exp (-lam * (s - T1)) * f T1 + Real.exp (-lam * (T2 - s)) * f T2 := by
  intro s hs
  have hT1 : T1 ∈ Icc T1 T2 := ⟨le_rfl, hs.1.trans hs.2⟩
  have hT2 : T2 ∈ Icc T1 T2 := ⟨hs.1.trans hs.2, le_rfl⟩
  set A := f T1 with hAdef
  set B := f T2 with hBdef
  have hA : 0 ≤ A := hf0 T1 hT1
  have hB : 0 ≤ B := hf0 T2 hT2
  set E1 := fun x => Real.exp (-lam * (x - T1)) with hE1def
  set E2 := fun x => Real.exp (-lam * (T2 - x)) with hE2def
  have hE1 : ∀ x, HasDerivAt E1 (-lam * E1 x) x := fun x => by
    have := (((hasDerivAt_id x).sub_const T1).const_mul (-lam)).exp
    refine this.congr_deriv ?_
    simp only [hE1def, id]; ring
  have hE2 : ∀ x, HasDerivAt E2 (lam * E2 x) x := fun x => by
    have := (((hasDerivAt_id x).const_sub T2).const_mul (-lam)).exp
    refine this.congr_deriv ?_
    simp only [hE2def, id]; ring
  set h := fun x => f x - (E1 x * A + E2 x * B) with hh_def
  set h' := fun x => f' x - (-lam * E1 x * A + lam * E2 x * B) with hh'_def
  set h'' := fun x => f'' x - (lam ^ 2 * E1 x * A + lam ^ 2 * E2 x * B) with hh''_def
  have hh : ∀ x ∈ Icc T1 T2, HasDerivAt h (h' x) x := fun x hx =>
    (h1 x hx).sub (((hE1 x).mul_const A).add ((hE2 x).mul_const B))
  have hh' : ∀ x ∈ Icc T1 T2, HasDerivAt h' (h'' x) x := by
    intro x hx
    have := (h2 x hx).sub ((((hE1 x).const_mul (-lam)).mul_const A).add
      (((hE2 x).const_mul lam).mul_const B))
    refine this.congr_deriv ?_
    simp only [hh''_def]; ring
  suffices h s ≤ 0 by
    simp only [hh_def] at this
    exact sub_nonpos.1 this
  by_contra hpos
  push_neg at hpos
  obtain ⟨x0, hx0, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨s, hs⟩
    (fun x hx => (hh x hx).continuousAt.continuousWithinAt)
  have hx0pos : 0 < h x0 := lt_of_lt_of_le hpos (hmax hs)
  have hends1 : h T1 ≤ 0 := by
    have h0 : E1 T1 = 1 := by simp [hE1def]
    have := mul_nonneg (Real.exp_pos (-lam * (T2 - T1))).le hB
    simp only [hh_def, h0, one_mul, ← hAdef]
    simp only [hE2def]
    linarith
  have hends2 : h T2 ≤ 0 := by
    have h0 : E2 T2 = 1 := by simp [hE2def]
    have := mul_nonneg (Real.exp_pos (-lam * (T2 - T1))).le hA
    simp only [hh_def, h0, one_mul, ← hBdef]
    simp only [hE1def]
    linarith
  have hint : x0 ∈ Ioo T1 T2 := by
    refine ⟨lt_of_le_of_ne hx0.1 fun e => ?_, lt_of_le_of_ne hx0.2 fun e => ?_⟩
    · exact absurd hx0pos (not_lt.2 (e ▸ hends1))
    · exact absurd hx0pos (not_lt.2 (e.symm ▸ hends2))
  have hloc : IsLocalMax h x0 := hmax.isLocalMax (Icc_mem_nhds hint.1 hint.2)
  have hd0 : h' x0 = 0 := hloc.hasDerivAt_eq_zero (hh x0 hx0)
  have hdd : 0 < h'' x0 := by
    have hcx : lam ^ 2 * h x0 ≤ h'' x0 := by
      have := hc x0 hx0
      simp only [hh_def, hh''_def]
      nlinarith
    exact lt_of_lt_of_le (mul_pos (pow_pos hlam 2) hx0pos) hcx
  have hslope := hasDerivAt_iff_tendsto_slope.1 (hh' x0 hx0)
  have hev : ∀ᶠ x in 𝓝[>] x0, 0 < h' x := by
    have := (hslope.mono_left (nhdsWithin_mono x0 (s := Ioi x0) (t := {x0}ᶜ)
      fun x hx => ne_of_gt hx)).eventually (eventually_gt_nhds hdd)
    filter_upwards [this, self_mem_nhdsWithin] with x hx hx'
    rw [slope_def_field, hd0, sub_zero] at hx
    exact (div_pos_iff_of_pos_right (sub_pos.2 hx')).1 hx
  obtain ⟨u, hu, hsub⟩ := (mem_nhdsWithin_Ioi_iff_exists_Ioo_subset' hint.2).1 hev
  set x1 := (x0 + min u T2) / 2 with hx1def
  have hmin : x0 < min u T2 := lt_min hu hint.2
  have h01 : x0 < x1 := by rw [hx1def]; linarith
  have h1m : x1 < min u T2 := by rw [hx1def]; linarith
  have hx1I : x1 ∈ Icc T1 T2 :=
    ⟨le_of_lt (hint.1.trans h01), le_of_lt (lt_of_lt_of_le h1m (min_le_right _ _))⟩
  have hsubI : Icc x0 x1 ⊆ Icc T1 T2 := Icc_subset_Icc hx0.1 hx1I.2
  have hmono : StrictMonoOn h (Icc x0 x1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc x0 x1)
      (fun x hx => (hh x (hsubI hx)).continuousAt.continuousWithinAt) fun x hx => ?_
    rw [interior_Icc] at hx
    rw [(hh x (hsubI (Ioo_subset_Icc_self hx))).deriv]
    exact hsub ⟨hx.1, lt_trans hx.2 (lt_of_lt_of_le h1m (min_le_left _ _))⟩
  have := hmono (left_mem_Icc.2 h01.le) (right_mem_Icc.2 h01.le) h01
  exact absurd (hmax hx1I) (not_le.2 this)

section Partial

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Partial derivative in the longitudinal variable. -/
noncomputable def dS (F : ℝ × ℝ → G) : ℝ × ℝ → G := fun p => fderiv ℝ F p (1, 0)

/-- Partial derivative in the circle variable. -/
noncomputable def dT (F : ℝ × ℝ → G) : ℝ × ℝ → G := fun p => fderiv ℝ F p (0, 1)

variable {I : Set ℝ} {F : ℝ × ℝ → G}

lemma isOpen_strip (hI : IsOpen I) : IsOpen (I ×ˢ (univ : Set ℝ)) := hI.prod isOpen_univ

lemma contDiffOn_dS (hI : IsOpen I) (hF : ContDiffOn ℝ ∞ F (I ×ˢ univ)) :
    ContDiffOn ℝ ∞ (dS F) (I ×ˢ univ) :=
  (hF.fderiv_of_isOpen (isOpen_strip hI) (m := ∞) (by exact_mod_cast le_refl _)).clm_apply
    contDiffOn_const

lemma contDiffOn_dT (hI : IsOpen I) (hF : ContDiffOn ℝ ∞ F (I ×ˢ univ)) :
    ContDiffOn ℝ ∞ (dT F) (I ×ˢ univ) :=
  (hF.fderiv_of_isOpen (isOpen_strip hI) (m := ∞) (by exact_mod_cast le_refl _)).clm_apply
    contDiffOn_const

lemma contDiffAt_strip (hI : IsOpen I) (hF : ContDiffOn ℝ ∞ F (I ×ˢ univ)) {s θ : ℝ}
    (hs : s ∈ I) : ContDiffAt ℝ ∞ F (s, θ) :=
  hF.contDiffAt ((isOpen_strip hI).mem_nhds ⟨hs, mem_univ _⟩)

lemma hasDerivAt_dS (hI : IsOpen I) (hF : ContDiffOn ℝ ∞ F (I ×ˢ univ)) {s θ : ℝ}
    (hs : s ∈ I) : HasDerivAt (fun x => F (x, θ)) (dS F (s, θ)) s := by
  have h1 : HasDerivAt (fun x : ℝ => (x, θ)) ((1:ℝ), (0:ℝ)) s :=
    (hasDerivAt_id s).prod (hasDerivAt_const s θ)
  have h2 : HasFDerivAt F (fderiv ℝ F (s, θ)) ((fun x : ℝ => (x, θ)) s) :=
    ((contDiffAt_strip hI hF hs).differentiableAt
      (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))).hasFDerivAt
  exact h2.comp_hasDerivAt s h1

lemma hasDerivAt_dT (hI : IsOpen I) (hF : ContDiffOn ℝ ∞ F (I ×ˢ univ)) {s θ : ℝ}
    (hs : s ∈ I) : HasDerivAt (fun x => F (s, x)) (dT F (s, θ)) θ := by
  have h1 : HasDerivAt (fun x : ℝ => (s, x)) ((0:ℝ), (1:ℝ)) θ :=
    (hasDerivAt_const θ s).prod (hasDerivAt_id θ)
  have h2 : HasFDerivAt F (fderiv ℝ F (s, θ)) ((fun x : ℝ => (s, x)) θ) :=
    ((contDiffAt_strip hI hF hs).differentiableAt
      (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))).hasFDerivAt
  exact h2.comp_hasDerivAt θ h1

lemma continuous_slice (hF : ContinuousOn F (I ×ˢ univ)) {s : ℝ} (hs : s ∈ I) :
    Continuous fun θ => F (s, θ) :=
  hF.comp_continuous (by fun_prop) fun _ => ⟨hs, mem_univ _⟩

lemma dS_dT (hI : IsOpen I) (hF : ContDiffOn ℝ ∞ F (I ×ˢ univ)) {s θ : ℝ} (hs : s ∈ I) :
    dS (dT F) (s, θ) = dT (dS F) (s, θ) := by
  have hat := contDiffAt_strip hI hF (θ := θ) hs
  have hd : DifferentiableAt ℝ (fderiv ℝ F) (s, θ) :=
    (hat.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiableAt le_rfl
  have hsym := hat.isSymmSndFDerivAt (by
    rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)
  have key : ∀ a : ℝ × ℝ, fderiv ℝ (fun q => fderiv ℝ F q a) (s, θ)
      = (fderiv ℝ (fderiv ℝ F) (s, θ)).flip a := fun a => by
    have := fderiv_clm_apply hd (differentiableAt_const (c := a) (x := (s, θ)))
    simpa using this
  show fderiv ℝ (fun q => fderiv ℝ F q (0, 1)) (s, θ) (1, 0)
    = fderiv ℝ (fun q => fderiv ℝ F q (1, 0)) (s, θ) (0, 1)
  rw [key, key]
  exact hsym (1, 0) (0, 1)

lemma fderiv_periodic (hI : IsOpen I) (hper : ∀ s ∈ I, ∀ θ, F (s, θ + 1) = F (s, θ)) {s θ : ℝ}
    (hs : s ∈ I) : fderiv ℝ F (s, θ + 1) = fderiv ℝ F (s, θ) := by
  have h : (fun q : ℝ × ℝ => F (q + (0, 1))) =ᶠ[𝓝 (s, θ)] F := by
    filter_upwards [(isOpen_strip hI).mem_nhds (x := (s, θ)) ⟨hs, mem_univ _⟩] with q hq
    have := hper q.1 hq.1 q.2
    simpa [Prod.add_def] using this
  have := h.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp_add_right] at this
  simpa using this

lemma dS_periodic (hI : IsOpen I) (hper : ∀ s ∈ I, ∀ θ, F (s, θ + 1) = F (s, θ)) :
    ∀ s ∈ I, ∀ θ, dS F (s, θ + 1) = dS F (s, θ) := fun s hs θ => by
  simp only [dS, fderiv_periodic hI hper hs]

lemma dT_periodic (hI : IsOpen I) (hper : ∀ s ∈ I, ∀ θ, F (s, θ + 1) = F (s, θ)) :
    ∀ s ∈ I, ∀ θ, dT F (s, θ + 1) = dT F (s, θ) := fun s hs θ => by
  simp only [dT, fderiv_periodic hI hper hs]

/-- Differentiation of the circle average. -/
lemma hasDerivAt_circle [CompleteSpace G] (hI : IsOpen I) {F F' : ℝ × ℝ → G}
    (hF : ContinuousOn F (I ×ˢ univ)) (hF' : ContinuousOn F' (I ×ˢ univ))
    (hd : ∀ s ∈ I, ∀ θ, HasDerivAt (fun s => F (s, θ)) (F' (s, θ)) s) {s : ℝ} (hs : s ∈ I) :
    HasDerivAt (fun s => ∫ θ in (0:ℝ)..1, F (s, θ)) (∫ θ in (0:ℝ)..1, F' (s, θ)) s := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hI s hs
  have hK : IsCompact (Metric.closedBall s (δ/2) ×ˢ Icc (0:ℝ) 1) :=
    (isCompact_closedBall _ _).prod isCompact_Icc
  have hsub : Metric.closedBall s (δ/2) ⊆ I :=
    (Metric.closedBall_subset_ball (half_lt_self hδ)).trans hball
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    (hF'.mono (prod_mono hsub (subset_univ _)))
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun x θ => F (x, θ)) (F' := fun x θ => F' (x, θ)) (bound := fun _ => C)
    (half_pos hδ) ?_ ((continuous_slice hF hs).intervalIntegrable _ _)
    (continuous_slice hF' hs).aestronglyMeasurable ?_ intervalIntegrable_const ?_).2
  · filter_upwards [hI.mem_nhds hs] with x hx
    exact (continuous_slice hF hx).aestronglyMeasurable
  · refine Eventually.of_forall fun θ hθ x hx => hC (x, θ) ⟨Metric.ball_subset_closedBall hx, ?_⟩
    rw [uIoc_of_le zero_le_one] at hθ
    exact Ioc_subset_Icc_self hθ
  · exact Eventually.of_forall fun θ _ x hx => hd x (hsub (Metric.ball_subset_closedBall hx)) θ

end Partial

section Decay

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

omit [FiniteDimensional ℝ H] in
/-- Integration by parts on the circle. -/
lemma circle_by_parts {I : Set ℝ} (hI : IsOpen I) {X Y : ℝ × ℝ → H}
    (hX : ContDiffOn ℝ ∞ X (I ×ˢ univ)) (hY : ContDiffOn ℝ ∞ Y (I ×ˢ univ))
    (hXp : ∀ s ∈ I, ∀ θ, X (s, θ + 1) = X (s, θ))
    (hYp : ∀ s ∈ I, ∀ θ, Y (s, θ + 1) = Y (s, θ)) {s : ℝ} (hs : s ∈ I) :
    ∫ θ in (0:ℝ)..1, ⟪X (s, θ), dT Y (s, θ)⟫_ℝ
      = -∫ θ in (0:ℝ)..1, ⟪dT X (s, θ), Y (s, θ)⟫_ℝ := by
  have c1 : Continuous fun θ => ⟪X (s, θ), dT Y (s, θ)⟫_ℝ :=
    (continuous_slice hX.continuousOn hs).inner
      (continuous_slice (contDiffOn_dT hI hY).continuousOn hs)
  have c2 : Continuous fun θ => ⟪dT X (s, θ), Y (s, θ)⟫_ℝ :=
    (continuous_slice (contDiffOn_dT hI hX).continuousOn hs).inner
      (continuous_slice hY.continuousOn hs)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (f := fun θ => ⟪X (s, θ), Y (s, θ)⟫_ℝ)
    (f' := fun θ => ⟪X (s, θ), dT Y (s, θ)⟫_ℝ + ⟪dT X (s, θ), Y (s, θ)⟫_ℝ)
    (fun θ _ => (hasDerivAt_dT hI hX hs).inner ℝ (hasDerivAt_dT hI hY hs))
    ((c1.add c2).intervalIntegrable _ _)
  have h10 : ⟪X (s, 1), Y (s, 1)⟫_ℝ - ⟪X (s, 0), Y (s, 0)⟫_ℝ = 0 := by
    have hx := hXp s hs 0
    have hy := hYp s hs 0
    rw [zero_add] at hx hy
    rw [hx, hy, sub_self]
  rw [h10, intervalIntegral.integral_add (c1.intervalIntegrable _ _)
    (c2.intervalIntegrable _ _)] at hftc
  exact eq_neg_of_add_eq_zero_left hftc

private lemma young {x y c : ℝ} (hc : 0 < c) : 2 * x * y ≤ c * x ^ 2 + c⁻¹ * y ^ 2 := by
  have h : 0 ≤ c⁻¹ * (c * x - y) ^ 2 := mul_nonneg (inv_nonneg.2 hc.le) (sq_nonneg _)
  have e : c⁻¹ * (c * x - y) ^ 2 = c * x ^ 2 + c⁻¹ * y ^ 2 - 2 * x * y := by
    field_simp; ring
  linarith

/-- **Sharp decay on a long cylinder.** -/
theorem neck_sharp_decay (R : H →L[ℝ] H) (hRskew : ∀ a b, ⟪R a, b⟫_ℝ = -⟪a, R b⟫_ℝ)
    (hRiso : ∀ a, ‖R a‖ = ‖a‖) {I : Set ℝ} (hI : IsOpen I) {T1 T2 : ℝ} (hsub : Icc T1 T2 ⊆ I)
    {v g : ℝ × ℝ → H} (hv : ContDiffOn ℝ ∞ v (I ×ˢ univ)) (hg : ContDiffOn ℝ ∞ g (I ×ˢ univ))
    (hvper : ∀ s ∈ I, ∀ θ, v (s, θ + 1) = v (s, θ))
    (hgper : ∀ s ∈ I, ∀ θ, g (s, θ + 1) = g (s, θ))
    (hmean : ∀ s ∈ I, ∫ θ in (0:ℝ)..1, v (s, θ) = 0)
    (heq : ∀ s ∈ I, ∀ θ, dS v (s, θ) = -(2 * π)⁻¹ • (R (dT v (s, θ)) + dT g (s, θ)))
    {μ κ : ℝ} (hμ : 0 < μ) (hκ : 0 < κ) (hμκ : 4 * μ ^ 2 + 20 * κ ≤ 4)
    (hgT : ∀ s ∈ Icc T1 T2, ∫ θ in (0:ℝ)..1, ‖dT g (s, θ)‖ ^ 2
      ≤ κ ^ 2 * ∫ θ in (0:ℝ)..1, ‖dT v (s, θ)‖ ^ 2)
    (hgS : ∀ s ∈ Icc T1 T2, ∫ θ in (0:ℝ)..1, ‖dS g (s, θ)‖ ^ 2
      ≤ κ ^ 2 * ∫ θ in (0:ℝ)..1, ‖dT v (s, θ)‖ ^ 2) :
    ∀ s ∈ Icc T1 T2, ∫ θ in (0:ℝ)..1, ‖v (s, θ)‖ ^ 2
      ≤ Real.exp (-(2 * μ) * (s - T1)) * (∫ θ in (0:ℝ)..1, ‖v (T1, θ)‖ ^ 2)
        + Real.exp (-(2 * μ) * (T2 - s)) * (∫ θ in (0:ℝ)..1, ‖v (T2, θ)‖ ^ 2) := by
  have h2π : (0:ℝ) < 2 * π := by positivity
  have hvS := contDiffOn_dS hI hv
  have hvT := contDiffOn_dT hI hv
  have hgS' := contDiffOn_dS hI hg
  have hgT' := contDiffOn_dT hI hg
  have hvSS := contDiffOn_dS hI hvS
  refine le_exp_ends (by positivity : 0 < 2 * μ)
    (f := fun s => ∫ θ in (0:ℝ)..1, ‖v (s, θ)‖ ^ 2)
    (f' := fun s => ∫ θ in (0:ℝ)..1, 2 * ⟪v (s, θ), dS v (s, θ)⟫_ℝ)
    (f'' := fun s => ∫ θ in (0:ℝ)..1,
      2 * (⟪v (s, θ), dS (dS v) (s, θ)⟫_ℝ + ⟪dS v (s, θ), dS v (s, θ)⟫_ℝ))
    (fun s _ => intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _) ?_ ?_ ?_
  · intro s hs
    exact hasDerivAt_circle hI (F := fun p => ‖v p‖ ^ 2) (F' := fun p => 2 * ⟪v p, dS v p⟫_ℝ)
      (hv.continuousOn.norm.pow 2)
      (continuousOn_const.mul (hv.continuousOn.inner hvS.continuousOn))
      (fun x hx θ => (hasDerivAt_dS hI hv hx).norm_sq) (hsub hs)
  · intro s hs
    exact hasDerivAt_circle hI (F := fun p => 2 * ⟪v p, dS v p⟫_ℝ)
      (F' := fun p => 2 * (⟪v p, dS (dS v) p⟫_ℝ + ⟪dS v p, dS v p⟫_ℝ))
      (continuousOn_const.mul (hv.continuousOn.inner hvS.continuousOn))
      (continuousOn_const.mul ((hv.continuousOn.inner hvSS.continuousOn).add
        (hvS.continuousOn.inner hvS.continuousOn)))
      (fun x hx θ => ((hasDerivAt_dS hI hv hx).inner ℝ (hasDerivAt_dS hI hvS hx)).const_mul 2)
      (hsub hs)
  · intro s hs
    have hsI := hsub hs
    have cv : Continuous fun θ => v (s, θ) := continuous_slice hv.continuousOn hsI
    have cvS : Continuous fun θ => dS v (s, θ) := continuous_slice hvS.continuousOn hsI
    have cvT : Continuous fun θ => dT v (s, θ) := continuous_slice hvT.continuousOn hsI
    have cgS : Continuous fun θ => dS g (s, θ) := continuous_slice hgS'.continuousOn hsI
    have cgT : Continuous fun θ => dT g (s, θ) := continuous_slice hgT'.continuousOn hsI
    have cvSS : Continuous fun θ => dS (dS v) (s, θ) := continuous_slice hvSS.continuousOn hsI
    set a : ℝ → H := fun θ => (2 * π)⁻¹ • R (dT v (s, θ)) with ha
    set b : ℝ → H := fun θ => (2 * π)⁻¹ • dT g (s, θ) with hb
    have ca : Continuous a := (R.continuous.comp cvT).const_smul _
    have cb : Continuous b := cgT.const_smul _
    have hab : ∀ θ, dS v (s, θ) = -(a θ + b θ) := fun θ => by
      rw [heq s hsI θ]; simp only [ha, hb, neg_smul, smul_add, neg_add]
    have hna : ∀ θ, ‖dT v (s, θ)‖ = 2 * π * ‖a θ‖ := fun θ => by
      simp only [ha, norm_smul, hRiso, norm_inv, Real.norm_eq_abs, abs_of_pos h2π]
      field_simp
    have hdd : ∀ θ, dS (dS v) (s, θ)
        = -(2 * π)⁻¹ • (R (dT (dS v) (s, θ)) + dT (dS g) (s, θ)) := by
      intro θ
      have h1 := hasDerivAt_dS hI hvS (θ := θ) hsI
      have h2 := ((R.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_dS hI hvT (θ := θ) hsI)).add
        (hasDerivAt_dS hI hgT' (θ := θ) hsI)).const_smul (-(2 * π)⁻¹)
      have he : (fun x => dS v (x, θ)) =ᶠ[𝓝 s]
          fun x => -(2 * π)⁻¹ • (R (dT v (x, θ)) + dT g (x, θ)) := by
        filter_upwards [hI.mem_nhds hsI] with x hx using heq x hx θ
      rw [h1.unique (h2.congr_of_eventuallyEq he), dS_dT hI hv hsI, dS_dT hI hg hsI]
    have hparts : ∫ θ in (0:ℝ)..1, ⟪v (s, θ), dS (dS v) (s, θ)⟫_ℝ
        = (∫ θ in (0:ℝ)..1, ⟪a θ, a θ + b θ⟫_ℝ)
          + (2 * π)⁻¹ * ∫ θ in (0:ℝ)..1, ⟪dT v (s, θ), dS g (s, θ)⟫_ℝ := by
      have c1 : Continuous fun θ => ⟪v (s, θ), R (dT (dS v) (s, θ))⟫_ℝ :=
        cv.inner (R.continuous.comp
          (continuous_slice (contDiffOn_dT hI hvS).continuousOn hsI))
      have c2 : Continuous fun θ => ⟪v (s, θ), dT (dS g) (s, θ)⟫_ℝ :=
        cv.inner (continuous_slice (contDiffOn_dT hI hgS').continuousOn hsI)
      have hRv : ContDiffOn ℝ ∞ (fun p => R (v p)) (I ×ˢ univ) := R.contDiff.comp_contDiffOn hv
      have hRvT : ∀ θ, dT (fun p => R (v p)) (s, θ) = R (dT v (s, θ)) := fun θ =>
        (hasDerivAt_dT hI hRv hsI).unique
          (R.hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_dT hI hv hsI))
      have P1 : ∫ θ in (0:ℝ)..1, ⟪v (s, θ), R (dT (dS v) (s, θ))⟫_ℝ
          = ∫ θ in (0:ℝ)..1, ⟪R (dT v (s, θ)), dS v (s, θ)⟫_ℝ := by
        have h := circle_by_parts hI hRv hvS (fun x hx θ => by rw [hvper x hx θ])
          (dS_periodic hI hvper) hsI
        simp only [hRvT] at h
        rw [← neg_neg (∫ θ in (0:ℝ)..1, ⟪R (dT v (s, θ)), dS v (s, θ)⟫_ℝ), ← h,
          ← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun θ _ => ?_
        show ⟪v (s, θ), R (dT (dS v) (s, θ))⟫_ℝ = -⟪R (v (s, θ)), dT (dS v) (s, θ)⟫_ℝ
        rw [hRskew, neg_neg]
      have P2 := circle_by_parts hI hv hgS' hvper (dS_periodic hI hgper) hsI
      have e1 : ∫ θ in (0:ℝ)..1, ⟪v (s, θ), dS (dS v) (s, θ)⟫_ℝ
          = -(2 * π)⁻¹ * ((∫ θ in (0:ℝ)..1, ⟪v (s, θ), R (dT (dS v) (s, θ))⟫_ℝ)
            + ∫ θ in (0:ℝ)..1, ⟪v (s, θ), dT (dS g) (s, θ)⟫_ℝ) := by
        rw [← intervalIntegral.integral_add (c1.intervalIntegrable _ _)
          (c2.intervalIntegrable _ _), ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun θ _ => ?_
        show ⟪v (s, θ), dS (dS v) (s, θ)⟫_ℝ = -(2 * π)⁻¹ *
          (⟪v (s, θ), R (dT (dS v) (s, θ))⟫_ℝ + ⟪v (s, θ), dT (dS g) (s, θ)⟫_ℝ)
        rw [hdd θ, inner_smul_right, inner_add_right]
      have e2 : ∫ θ in (0:ℝ)..1, ⟪a θ, a θ + b θ⟫_ℝ
          = -(2 * π)⁻¹ * ∫ θ in (0:ℝ)..1, ⟪R (dT v (s, θ)), dS v (s, θ)⟫_ℝ := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun θ _ => ?_
        show ⟪a θ, a θ + b θ⟫_ℝ = -(2 * π)⁻¹ * ⟪R (dT v (s, θ)), dS v (s, θ)⟫_ℝ
        rw [hab θ, inner_neg_right]
        simp only [ha, real_inner_smul_left]
        ring
      rw [e1, e2, P1, P2]
      ring
    have cin : Continuous fun θ => ⟪a θ, a θ + b θ⟫_ℝ := ca.inner (ca.add cb)
    have cvg : Continuous fun θ => ⟪dT v (s, θ), dS g (s, θ)⟫_ℝ := cvT.inner cgS
    have hf'' : ∫ θ in (0:ℝ)..1,
          2 * (⟪v (s, θ), dS (dS v) (s, θ)⟫_ℝ + ⟪dS v (s, θ), dS v (s, θ)⟫_ℝ)
        = ∫ θ in (0:ℝ)..1, (2 * ‖a θ + b θ‖ ^ 2 + 2 * ⟪a θ, a θ + b θ⟫_ℝ
            + π⁻¹ * ⟪dT v (s, θ), dS g (s, θ)⟫_ℝ) := by
      have c1 : Continuous fun θ => ⟪v (s, θ), dS (dS v) (s, θ)⟫_ℝ := cv.inner cvSS
      have c2 : Continuous fun θ => ⟪dS v (s, θ), dS v (s, θ)⟫_ℝ := cvS.inner cvS
      have c3 : Continuous fun θ => ‖a θ + b θ‖ ^ 2 := (ca.add cb).norm.pow 2
      have e3 : ∫ θ in (0:ℝ)..1, ⟪dS v (s, θ), dS v (s, θ)⟫_ℝ
          = ∫ θ in (0:ℝ)..1, ‖a θ + b θ‖ ^ 2 :=
        intervalIntegral.integral_congr fun θ _ => by
          show ⟪dS v (s, θ), dS v (s, θ)⟫_ℝ = ‖a θ + b θ‖ ^ 2
          rw [real_inner_self_eq_norm_sq, hab θ, norm_neg]
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _),
        hparts, e3,
        intervalIntegral.integral_add, intervalIntegral.integral_add,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
      · have hπ : π ≠ 0 := Real.pi_ne_zero
        field_simp
        ring
      · exact (c3.const_smul (2:ℝ)).intervalIntegrable _ _
      · exact (cin.const_smul (2:ℝ)).intervalIntegrable _ _
      · exact ((c3.const_smul (2:ℝ)).add (cin.const_smul (2:ℝ))).intervalIntegrable _ _
      · exact (cvg.const_smul π⁻¹).intervalIntegrable _ _
    set A := ∫ θ in (0:ℝ)..1, ‖a θ‖ ^ 2 with hA
    set B := ∫ θ in (0:ℝ)..1, ‖b θ‖ ^ 2 with hB
    set C := ∫ θ in (0:ℝ)..1, ‖dS g (s, θ)‖ ^ 2 with hC
    have hD : ∫ θ in (0:ℝ)..1, ‖dT v (s, θ)‖ ^ 2 = (2 * π) ^ 2 * A := by
      rw [hA, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun θ _ => by
        show ‖dT v (s, θ)‖ ^ 2 = (2 * π) ^ 2 * ‖a θ‖ ^ 2
        rw [hna θ, mul_pow]
    have hBA : B ≤ κ ^ 2 * A := by
      have e : B = ((2 * π)⁻¹) ^ 2 * ∫ θ in (0:ℝ)..1, ‖dT g (s, θ)‖ ^ 2 := by
        rw [hB, ← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun θ _ => by
          show ‖b θ‖ ^ 2 = ((2 * π)⁻¹) ^ 2 * ‖dT g (s, θ)‖ ^ 2
          simp only [hb, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos h2π, mul_pow]
      have := hgT s hs
      rw [hD] at this
      rw [e]
      have hπ : π ≠ 0 := Real.pi_ne_zero
      calc ((2 * π)⁻¹) ^ 2 * ∫ θ in (0:ℝ)..1, ‖dT g (s, θ)‖ ^ 2
          ≤ ((2 * π)⁻¹) ^ 2 * (κ ^ 2 * ((2 * π) ^ 2 * A)) :=
            mul_le_mul_of_nonneg_left this (sq_nonneg _)
        _ = κ ^ 2 * A := by field_simp; ring
    have hCA : C ≤ (2 * π * κ) ^ 2 * A := by
      have := hgS s hs
      rw [hD, ← hC] at this
      calc C ≤ κ ^ 2 * ((2 * π) ^ 2 * A) := this
        _ = (2 * π * κ) ^ 2 * A := by ring
    have hA0 : 0 ≤ A := intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _
    have hfA : ∫ θ in (0:ℝ)..1, ‖v (s, θ)‖ ^ 2 ≤ A := by
      have := wirtinger (fun θ => v (s, θ)) (fun θ => dT v (s, θ))
        (fun θ => hasDerivAt_dT hI hv hsI) cvT (fun θ => hvper s hsI θ) (hmean s hsI)
      rw [hD] at this
      exact le_of_mul_le_mul_left this (by positivity)
    have hc : 0 < 2 * π * κ := by positivity
    have hlow : 4 * A - 3 * (κ * A + κ⁻¹ * B) - ((2 * π * κ) * A + (2 * π * κ)⁻¹ * C)
        ≤ ∫ θ in (0:ℝ)..1, (2 * ‖a θ + b θ‖ ^ 2 + 2 * ⟪a θ, a θ + b θ⟫_ℝ
            + π⁻¹ * ⟪dT v (s, θ), dS g (s, θ)⟫_ℝ) := by
      have i1 : IntervalIntegrable (fun θ => ‖a θ‖ ^ 2) volume 0 1 :=
        (ca.norm.pow 2).intervalIntegrable _ _
      have i2 : IntervalIntegrable (fun θ => ‖b θ‖ ^ 2) volume 0 1 :=
        (cb.norm.pow 2).intervalIntegrable _ _
      have i3 : IntervalIntegrable (fun θ => ‖dS g (s, θ)‖ ^ 2) volume 0 1 :=
        (cgS.norm.pow 2).intervalIntegrable _ _
      have i4 : IntervalIntegrable (fun θ => 4 * ‖a θ‖ ^ 2) volume 0 1 := i1.const_mul 4
      have i5 : IntervalIntegrable (fun θ => 3 * (κ * ‖a θ‖ ^ 2 + κ⁻¹ * ‖b θ‖ ^ 2)) volume 0 1 :=
        ((i1.const_mul κ).add (i2.const_mul κ⁻¹)).const_mul 3
      have i6 : IntervalIntegrable (fun θ => (2 * π * κ) * ‖a θ‖ ^ 2
          + (2 * π * κ)⁻¹ * ‖dS g (s, θ)‖ ^ 2) volume 0 1 :=
        (i1.const_mul _).add (i3.const_mul _)
      have e : ∫ θ in (0:ℝ)..1, (4 * ‖a θ‖ ^ 2 - 3 * (κ * ‖a θ‖ ^ 2 + κ⁻¹ * ‖b θ‖ ^ 2)
            - ((2 * π * κ) * ‖a θ‖ ^ 2 + (2 * π * κ)⁻¹ * ‖dS g (s, θ)‖ ^ 2))
          = 4 * A - 3 * (κ * A + κ⁻¹ * B) - ((2 * π * κ) * A + (2 * π * κ)⁻¹ * C) := by
        rw [intervalIntegral.integral_sub (i4.sub i5) i6, intervalIntegral.integral_sub i4 i5,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_add (i1.const_mul κ) (i2.const_mul κ⁻¹),
          intervalIntegral.integral_add (i1.const_mul _) (i3.const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      rw [← e]
      refine intervalIntegral.integral_mono_on zero_le_one ((i4.sub i5).sub i6) ?_ fun θ _ => ?_
      · exact ((((ca.add cb).norm.pow 2).const_smul (2:ℝ)).add (cin.const_smul (2:ℝ))
          |>.add (cvg.const_smul π⁻¹)).intervalIntegrable _ _
      · have h1 : ‖a θ + b θ‖ ^ 2 = ‖a θ‖ ^ 2 + 2 * ⟪a θ, b θ⟫_ℝ + ‖b θ‖ ^ 2 :=
          norm_add_sq_real _ _
        have h2 : ⟪a θ, a θ + b θ⟫_ℝ = ‖a θ‖ ^ 2 + ⟪a θ, b θ⟫_ℝ := by
          rw [inner_add_right, real_inner_self_eq_norm_sq]
        have h3 := neg_le_of_abs_le (abs_real_inner_le_norm (a θ) (b θ))
        have h4 := neg_le_of_abs_le (abs_real_inner_le_norm (dT v (s, θ)) (dS g (s, θ)))
        rw [hna θ] at h4
        have h5 : -(2 * ‖a θ‖ * ‖dS g (s, θ)‖) ≤ π⁻¹ * ⟪dT v (s, θ), dS g (s, θ)⟫_ℝ := by
          have h6 := mul_le_mul_of_nonneg_left h4 (inv_nonneg.2 Real.pi_pos.le)
          have e : π⁻¹ * -(2 * π * ‖a θ‖ * ‖dS g (s, θ)‖) = -(2 * ‖a θ‖ * ‖dS g (s, θ)‖) := by
            field_simp
            ring
          rwa [e] at h6
        have y1 := young (x := ‖a θ‖) (y := ‖b θ‖) hκ
        have y2 := young (x := ‖a θ‖) (y := ‖dS g (s, θ)‖) hc
        have hb2 := sq_nonneg ‖b θ‖
        rw [h1, h2]
        linarith
    have hfinal : (2 * μ) ^ 2 * A ≤ 4 * A - 3 * (κ * A + κ⁻¹ * B)
        - ((2 * π * κ) * A + (2 * π * κ)⁻¹ * C) := by
      have h1 : κ⁻¹ * B ≤ κ * A := by
        calc κ⁻¹ * B ≤ κ⁻¹ * (κ ^ 2 * A) := mul_le_mul_of_nonneg_left hBA (inv_nonneg.2 hκ.le)
          _ = κ * A := by field_simp; ring
      have h2 : (2 * π * κ)⁻¹ * C ≤ (2 * π * κ) * A := by
        calc (2 * π * κ)⁻¹ * C ≤ (2 * π * κ)⁻¹ * ((2 * π * κ) ^ 2 * A) :=
              mul_le_mul_of_nonneg_left hCA (inv_nonneg.2 hc.le)
          _ = (2 * π * κ) * A := by
              rw [sq, mul_assoc (2 * π * κ), inv_mul_cancel_left₀ hc.ne']
      have hπ : π ≤ 7 / 2 := by linarith [Real.pi_lt_d2]
      have h3 : (2 * π * κ) * A ≤ 7 * κ * A :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hκ.le) hA0
      have h4 : (4 * μ ^ 2 + 20 * κ) * A ≤ 4 * A := mul_le_mul_of_nonneg_right hμκ hA0
      linarith
    show (2 * μ) ^ 2 * (∫ θ in (0:ℝ)..1, ‖v (s, θ)‖ ^ 2) ≤ _
    refine le_trans (mul_le_mul_of_nonneg_left hfA (sq_nonneg _)) (hfinal.trans ?_)
    exact hlow.trans (le_of_eq hf''.symm)

end Decay

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Tails
