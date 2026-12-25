import ImplicitAtlas.Specs.Full.MC.SmallHamiltonian
import ImplicitAtlas.Impl.Full.MC.GradientFlowExistence.Proof
import ImplicitAtlas.Impl.Full.MC.SmallHamiltonianMorse.Linear

/-!
# Small autonomous Hamiltonians and the Morse identification

Pardon pp.105–106 and Lemma 10.5.4: for small `ε > 0` the time one map of `ε H₀` fixes
exactly the critical points of the Morse function `H₀`, all fixed points are nondegenerate,
and the Conley–Zehnder index of a constant orbit is the Morse index.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

namespace ImplicitAtlas.Impl.Full.MC.SmallHamiltonianMorse

open ImplicitAtlas.Full ImplicitAtlas.Full.MC
open ImplicitAtlas.Impl.Full.MC.GradientFlowExistence

attribute [local instance 2000] t2_normed

theorem one_add_one_le_smooth : (1 : WithTop ℕ∞) + 1 ≤ ∞ := by
  rw [← WithTop.coe_one, ← WithTop.coe_add]
  exact WithTop.coe_le_coe.mpr le_top

section Flows

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  [CompactSpace X] [T2Space X]
  (Z : ∀ x : X, TangentSpace 𝓘(ℝ, E) x)

theorem hasDerivAt_chart_curve (p : X) (γ : ℝ → X) (t : ℝ)
    (hγ : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t ((1 : ℝ →L[ℝ] ℝ).smulRight (Z (γ t))))
    (hmem : γ t ∈ (chartAt E p).source) :
    HasDerivAt (fun s => extChartAt 𝓘(ℝ, E) p (γ s))
      (chartField Z p (extChartAt 𝓘(ℝ, E) p (γ t))) t := by
  have hc : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p) (γ t) :=
    (contMDiffAt_extChartAt' (I := 𝓘(ℝ, E)) (n := ∞) hmem).mdifferentiableAt
      (by exact_mod_cast le_top)
  have h := hc.hasMFDerivAt.comp t hγ
  have h' := (hasMFDerivAt_iff_hasFDerivAt.mp h).hasDerivAt
  refine h'.congr_deriv ?_
  have hsrc : γ t ∈ (extChartAt 𝓘(ℝ, E) p).source := by
    rw [extChartAt_source]
    exact hmem
  rw [chartField_eq, (extChartAt 𝓘(ℝ, E) p).left_inv hsrc, mfderiv_chart p _ hmem]
  change tangentCoordChange 𝓘(ℝ, E) (γ t) p (γ t) ((1 : ℝ) • (Z (γ t) : E)) = _
  rw [one_smul]

variable (hZ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
    (fun x => (⟨x, Z x⟩ : TangentBundle 𝓘(ℝ, E) X)))
  (φ : ℝ → X → X) (h0 : ∀ x, φ 0 x = x) (hφ : ∀ x, IsIntegralCurve (fun t => φ t x) Z)
  (hg : ∀ s t x, φ (s + t) x = φ s (φ t x))
  (hs : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (fun z : ℝ × X => φ z.1 z.2))

set_option maxHeartbeats 4000000 in
include hZ h0 hφ hs in
/-- There are no short nonconstant periodic orbits. -/
theorem no_short_period : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x, 0 < s → φ s x = x → Z x = 0 := by
  have hloc : ∀ p ∈ (univ : Set X), ∀ᶠ z : ℝ × X in 𝓝 (0, p),
      0 < z.1 → φ z.1 z.2 = z.2 → Z z.2 = 0 := by
    intro p _
    set c := extChartAt 𝓘(ℝ, E) p with hc
    set y0 := c p with hy0
    set V := chartField Z p with hVdef
    have hV : ContDiffOn ℝ ∞ V c.target := contDiffOn_chartField Z hZ p
    have hopen : IsOpen c.target := isOpen_extChartAt_target p
    obtain ⟨ρ, hρ, hρsub⟩ := Metric.isOpen_iff.mp hopen y0 (mem_extChartAt_target p)
    set r := ρ / 2 with hr
    have hr0 : 0 < r := by positivity
    have hsub : Metric.closedBall y0 r ⊆ c.target :=
      (Metric.closedBall_subset_ball (by rw [hr]; linarith)).trans hρsub
    have hfd : ContinuousOn (fderiv ℝ V) c.target :=
      hV.continuousOn_fderiv_of_isOpen hopen (by exact_mod_cast le_top)
    obtain ⟨C, hC⟩ := (isCompact_closedBall y0 r).exists_bound_of_continuousOn (hfd.mono hsub)
    set L := max C 0 with hL
    have hL0 : 0 ≤ L := le_max_right _ _
    have hlip : ∀ a ∈ Metric.closedBall y0 r, ∀ b ∈ Metric.closedBall y0 r,
        ‖V b - V a‖ ≤ L * ‖b - a‖ := fun a ha b hb =>
      (convex_closedBall y0 r).norm_image_sub_le_of_norm_fderiv_le
        (fun x hx => (hV.contDiffAt (hopen.mem_nhds (hsub hx))).differentiableAt
          (by exact_mod_cast le_top))
        (fun x hx => (hC x hx).trans (le_max_left _ _)) ha hb
    set O : Set X := c.source ∩ c ⁻¹' Metric.ball y0 r with hOdef
    have hO : O ∈ 𝓝 p := Filter.inter_mem (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) p)
      ((continuousAt_extChartAt (I := 𝓘(ℝ, E)) p).preimage_mem_nhds (Metric.ball_mem_nhds _ hr0))
    have hG : ∀ᶠ z : ℝ × X in 𝓝 (0, p), φ z.1 z.2 ∈ O := by
      have h := hs.continuous.tendsto ((0 : ℝ), p)
      simp only [h0] at h
      exact h.eventually_mem hO
    rw [nhds_prod_eq, eventually_prod_iff] at hG
    obtain ⟨pa, hpa, pb, hpb, hG⟩ := hG
    obtain ⟨η, hη, hηa⟩ := Metric.eventually_nhds_iff.mp hpa
    set δ := min η (1 / (2 * (L + 1))) with hδ
    have hδ0 : 0 < δ := lt_min hη (by positivity)
    have h1 : ∀ᶠ z : ℝ × X in 𝓝 (0, p), dist z.1 0 < δ ∧ pb z.2 := by
      rw [nhds_prod_eq]
      exact Filter.Eventually.prod_mk (Metric.ball_mem_nhds (0 : ℝ) hδ0) hpb
    filter_upwards [h1] with z hz hpos hper
    obtain ⟨hz1, hz2⟩ := hz
    set s := z.1 with hsdef
    set x := z.2 with hxdef
    rw [Real.dist_eq, sub_zero, abs_of_pos hpos] at hz1
    have hmem : ∀ t ∈ Icc (0 : ℝ) s, φ t x ∈ O := by
      intro t ht
      refine hG (hηa ?_) hz2
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      exact lt_of_le_of_lt ht.2 (hz1.trans_le (min_le_left _ _))
    have h0mem : (0 : ℝ) ∈ Icc (0 : ℝ) s := ⟨le_rfl, hpos.le⟩
    have hxs : x ∈ c.source := by
      have := (hmem 0 h0mem).1
      rwa [h0] at this
    set y : ℝ → E := fun t => c (φ t x) with hydef
    have hy : ∀ t ∈ Icc (0 : ℝ) s, HasDerivAt y (V (y t)) t := fun t ht =>
      hasDerivAt_chart_curve Z p (fun t => φ t x) t (hφ x t)
        (by rw [← extChartAt_source 𝓘(ℝ, E)]; exact (hmem t ht).1)
    have hball : ∀ t ∈ Icc (0 : ℝ) s, y t ∈ Metric.closedBall y0 r := fun t ht =>
      Metric.ball_subset_closedBall (hmem t ht).2
    have hys : y s = y 0 := by
      change c (φ s x) = c (φ 0 x)
      rw [hper, h0]
    have hyc : ContinuousOn y (Icc 0 s) := fun t ht => (hy t ht).continuousAt.continuousWithinAt
    obtain ⟨tm, htm, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hpos.le)
      (f := fun t => ‖y t - y 0‖) (hyc.sub continuousOn_const).norm
    set m := ‖y tm - y 0‖ with hm
    set z0 := V (y 0) with hz0
    have hmb : ∀ t ∈ Icc (0 : ℝ) s, ‖V (y t) - z0‖ ≤ L * m := fun t ht =>
      (hlip _ (hball 0 h0mem) _ (hball t ht)).trans (mul_le_mul_of_nonneg_left (hmax ht) hL0)
    have h2 : ‖z0‖ ≤ L * m := by
      have hw : ∀ t ∈ Icc (0 : ℝ) s,
          HasDerivWithinAt (fun t => y t - t • z0) (V (y t) - z0) (Icc 0 s) t := by
        intro t ht
        have h := (hy t ht).sub ((hasDerivAt_id t).smul_const z0)
        rw [one_smul] at h
        exact h.hasDerivWithinAt
      have := norm_image_sub_le_of_norm_deriv_le_segment' hw
        (fun t ht => hmb t (Ico_subset_Icc_self ht)) s (right_mem_Icc.mpr hpos.le)
      have e : y s - s • z0 - (y 0 - (0 : ℝ) • z0) = -(s • z0) := by
        rw [hys, zero_smul, sub_zero]
        abel
      rw [e, norm_neg, norm_smul, Real.norm_of_nonneg hpos.le, sub_zero, mul_comm (L * m)] at this
      exact le_of_mul_le_mul_left this hpos
    have h3 : m ≤ (‖z0‖ + L * m) * s := by
      have hbound : ∀ t ∈ Ico (0 : ℝ) s, ‖V (y t)‖ ≤ ‖z0‖ + L * m := by
        intro t ht
        have := norm_le_norm_add_norm_sub' (V (y t)) z0
        linarith [hmb t (Ico_subset_Icc_self ht)]
      have := norm_image_sub_le_of_norm_deriv_le_segment'
        (fun t ht => (hy t ht).hasDerivWithinAt) hbound tm htm
      rw [sub_zero] at this
      exact this.trans (mul_le_mul_of_nonneg_left htm.2
        (add_nonneg (norm_nonneg _) (mul_nonneg hL0 (norm_nonneg _))))
    have h4 : 2 * L * s < 1 := by
      have h5 : s < 1 / (2 * (L + 1)) := hz1.trans_le (min_le_right _ _)
      rw [lt_div_iff₀ (by positivity)] at h5
      have h6 : s * (2 * L) ≤ s * (2 * (L + 1)) :=
        mul_le_mul_of_nonneg_left (by linarith) hpos.le
      have e : 2 * L * s = s * (2 * L) := by ring
      linarith
    have hm0 : m = 0 := by
      have hm' : 0 ≤ m := norm_nonneg _
      have h6 : m ≤ 2 * L * s * m :=
        calc m ≤ (‖z0‖ + L * m) * s := h3
          _ ≤ (L * m + L * m) * s :=
            mul_le_mul_of_nonneg_right (add_le_add_right h2 _) hpos.le
          _ = 2 * L * s * m := by ring
      have h7 : (1 - 2 * L * s) * m ≤ 0 := by
        have e : (1 - 2 * L * s) * m = m - 2 * L * s * m := by ring
        linarith
      refine le_antisymm (le_of_not_lt fun hlt => ?_) hm'
      have := mul_pos (show 0 < 1 - 2 * L * s by linarith) hlt
      linarith
    have hz00 : z0 = 0 := by
      rw [hm0, mul_zero] at h2
      exact norm_le_zero_iff.mp h2
    have hzero : (tangentCoordChange 𝓘(ℝ, E) x p x (Z x) : E) = 0 := by
      have h5 : V (c x) = 0 := by
        have e : y 0 = c x := by
          change c (φ 0 x) = c x
          rw [h0]
        rw [← e, ← hz0]
        exact hz00
      rw [hVdef, chartField_eq, ← hc, c.left_inv hxs] at h5
      exact h5
    have h := psi_coord p (c x) (c.map_source hxs) (Z x : E)
    rw [← hc, c.left_inv hxs, hzero, map_zero] at h
    exact h.symm
  exact (isCompact_univ.eventually_forall_of_forall_eventually hloc).mono
    fun s h x => h x (mem_univ x)

include hs in
theorem smooth_time (s : ℝ) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (φ s) :=
  hs.comp (contMDiff_const.prod_mk contMDiff_id)

include hZ h0 hφ hg hs in
/-- The linearization of the flow at a zero of the vector field is the exponential of the
derivative of the vector field. -/
theorem mfderiv_flow (p : X) (hfix : ∀ s, φ s p = p) (s : ℝ) :
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ s) p : E →L[ℝ] E) =
      NormedSpace.exp ℝ (s • fderiv ℝ (chartField Z p) (extChartAt 𝓘(ℝ, E) p p)) := by
  set c := extChartAt 𝓘(ℝ, E) p with hc
  set y0 := c p with hy0
  set V := chartField Z p with hVdef
  set D : ℝ → E →L[ℝ] E := fun s => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ s) p with hDdef
  have hmd : ∀ s q, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (φ s) q := fun s q =>
    (smooth_time φ hs s q).mdifferentiableAt (by exact_mod_cast le_top)
  have hD : ∀ s, D s = fderiv ℝ (fun y => c (φ s (c.symm y))) y0 := by
    intro s
    change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ s) p = _
    rw [(hmd s p).mfderiv, ModelWithCorners.range_eq_univ, fderivWithin_univ]
    change fderiv ℝ (writtenInExtChartAt 𝓘(ℝ, E) 𝓘(ℝ, E) p (φ s)) y0 = _
    unfold writtenInExtChartAt
    rw [hfix s]
    rfl
  have hD0 : D 0 = 1 := by
    change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ 0) p = _
    rw [show φ 0 = id from funext h0, mfderiv_id]
    rfl
  have hDg : ∀ s t, D (s + t) = (D s).comp (D t) := by
    intro s t
    have key : ∀ q, q = p → (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ s) q : E →L[ℝ] E) = D s := by
      rintro q rfl
      rfl
    change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ (s + t)) p = _
    rw [show φ (s + t) = φ s ∘ φ t from funext fun x => hg s t x,
      mfderiv_comp p (hmd s _) (hmd t p)]
    exact congrArg (fun L : E →L[ℝ] E => L.comp (D t)) (key _ (hfix t))
  set G : ℝ × E → E := fun z => c (φ z.1 (c.symm z.2)) with hGdef
  set W : Set (ℝ × E) := {z | z.2 ∈ c.target ∧ φ z.1 (c.symm z.2) ∈ c.source} with hWdef
  have hinner : ContinuousOn (fun z : ℝ × E => φ z.1 (c.symm z.2)) (Prod.snd ⁻¹' c.target) :=
    hs.continuous.comp_continuousOn (continuous_fst.continuousOn.prod
      ((continuousOn_extChartAt_symm p).comp continuous_snd.continuousOn fun _ h => h))
  have hWo : IsOpen W := hinner.isOpen_inter_preimage
    ((isOpen_extChartAt_target p).preimage continuous_snd) (isOpen_extChartAt_source p)
  have hGs : ContDiffOn ℝ ∞ G W := by
    have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
        (fun z : ℝ × E => c.symm z.2) W :=
      (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) p).comp contMDiff_snd.contMDiffOn
        fun z hz => hz.1
    have h2 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
        (fun z : ℝ × E => φ z.1 (c.symm z.2)) W :=
      hs.comp_contMDiffOn (contMDiff_fst.contMDiffOn.prod_mk h1)
    have h3 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ G W :=
      (contMDiffOn_extChartAt (I := 𝓘(ℝ, E)) (n := ∞) (x := p)).comp h2 fun z hz => by
        have := hz.2
        rwa [hc, extChartAt_source] at this
    rw [← contMDiffOn_iff_contDiffOn, modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact h3
  have hpW : ∀ s, (s, y0) ∈ W := by
    intro s
    have hps : c.symm y0 = p := c.left_inv (mem_extChartAt_source p)
    refine ⟨mem_extChartAt_target p, ?_⟩
    change φ s (c.symm y0) ∈ c.source
    rw [hps, hfix s]
    exact mem_extChartAt_source p
  have hGc : ∀ z ∈ W, ContDiffAt ℝ ∞ G z := fun z hz => hGs.contDiffAt (hWo.mem_nhds hz)
  have hGd : ∀ z ∈ W, HasFDerivAt G (fderiv ℝ G z) z := fun z hz =>
    ((hGc z hz).differentiableAt (by exact_mod_cast le_top)).hasFDerivAt
  set G2 := fderiv ℝ (fderiv ℝ G) (0, y0) with hG2
  have hG2d : HasFDerivAt (fderiv ℝ G) G2 (0, y0) :=
    (((hGc _ (hpW 0)).fderiv_right (m := 1) one_add_one_le_smooth).differentiableAt
      le_rfl).hasFDerivAt
  have hDv : ∀ s v, D s v = fderiv ℝ G (s, y0) (0, v) := by
    intro s v
    have h1 : HasFDerivAt (fun y : E => (s, y)) (ContinuousLinearMap.inr ℝ ℝ E) y0 :=
      (hasFDerivAt_const s y0).prod (hasFDerivAt_id y0)
    have h2 := (hGd _ (hpW s)).comp y0 h1
    have h3 : fderiv ℝ (fun y => c (φ s (c.symm y))) y0 =
        (fderiv ℝ G (s, y0)).comp (ContinuousLinearMap.inr ℝ ℝ E) := h2.fderiv
    rw [hD, h3]
    rfl
  have hV : ∀ v, HasDerivAt (fun h => D h v) (fderiv ℝ V y0 v) 0 := by
    intro v
    have h1 : HasDerivAt (fun h : ℝ => (h, y0)) ((1 : ℝ), (0 : E)) 0 :=
      (hasDerivAt_id (0 : ℝ)).prod (hasDerivAt_const (0 : ℝ) y0)
    have h2 := hG2d.comp_hasDerivAt (0 : ℝ) h1
    have h3 := h2.clm_apply (hasDerivAt_const (0 : ℝ) ((0 : ℝ), v))
    rw [map_zero, add_zero] at h3
    have hsym : G2 (1, 0) (0, v) = G2 (0, v) (1, 0) :=
      second_derivative_symmetric_of_eventually
        (Filter.mem_of_superset (hWo.mem_nhds (hpW 0)) hGd) hG2d _ _
    have h4 : HasFDerivAt (fun y : E => fderiv ℝ G (0, y))
        (G2.comp (ContinuousLinearMap.inr ℝ ℝ E)) y0 :=
      hG2d.comp y0 ((hasFDerivAt_const (0 : ℝ) y0).prod (hasFDerivAt_id y0))
    have h5 := h4.clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : E)) y0)
    have h6 : (fun y => fderiv ℝ G (0, y) (1, 0)) =ᶠ[𝓝 y0] V := by
      have hmem : ∀ᶠ y in 𝓝 y0, y ∈ c.target :=
        (isOpen_extChartAt_target p).mem_nhds (mem_extChartAt_target p)
      filter_upwards [hmem] with y hy
      have hq : c.symm y ∈ c.source := c.map_target hy
      have hW : ((0 : ℝ), y) ∈ W := ⟨hy, by
        change φ 0 (c.symm y) ∈ c.source
        rw [h0]
        exact hq⟩
      have ha : HasDerivAt (fun h : ℝ => G (h, y)) (fderiv ℝ G (0, y) (1, 0)) 0 := by
        have hp1 : HasDerivAt (fun h : ℝ => (h, y)) ((1 : ℝ), (0 : E)) 0 :=
          (hasDerivAt_id (0 : ℝ)).prod (hasDerivAt_const (0 : ℝ) y)
        exact (hGd _ hW).comp_hasDerivAt (0 : ℝ) hp1
      have hb := hasDerivAt_chart_curve Z p (fun h => φ h (c.symm y)) 0 (hφ _ 0)
        (by
          change φ 0 (c.symm y) ∈ (chartAt E p).source
          rw [h0, ← extChartAt_source 𝓘(ℝ, E)]
          exact hq)
      simp only [h0, ← hc, c.right_inv hy] at hb
      exact ha.unique hb
    have h7 : HasFDerivAt V
        ((fderiv ℝ G (0, y0)).comp 0 + (G2.comp (ContinuousLinearMap.inr ℝ ℝ E)).flip (1, 0))
        y0 := h5.congr_of_eventuallyEq h6.symm
    have h8 : G2 (0, v) (1, 0) = fderiv ℝ V y0 v := by
      rw [h7.fderiv, ContinuousLinearMap.comp_zero, zero_add]
      rfl
    have h9 : HasDerivAt (fun h => fderiv ℝ G (h, y0) (0, v)) (fderiv ℝ V y0 v) 0 := by
      rw [← h8, ← hsym]
      exact h3
    exact h9.congr_of_eventuallyEq (Eventually.of_forall fun h => hDv h v)
  exact eq_exp_of_group _ D hD0 hDg hV s

end Flows

/-! ### The Hamiltonian vector field of a closed symplectic manifold -/

section Hamiltonian

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] (M : GW.ClosedSymplectic E X) (H₀ : X → ℝ)
  (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ H₀)

theorem smooth_mul {g : X → ℝ} (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ g) (ε : ℝ) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun x => ε * g x) :=
  (ContinuousLinearMap.mul ℝ ℝ ε).contDiff.contMDiff.comp hg

include hf in
theorem ham_smul (ε : ℝ) (x : X) :
    AN.hamiltonianField M.symp (fun y => ε * H₀ y) x =
      ε • AN.hamiltonianField M.symp H₀ x := by
  have h1 := ((ContinuousLinearMap.mul ℝ ℝ ε).hasMFDerivAt (x := H₀ x)).comp x
    ((hf x).mdifferentiableAt (by exact_mod_cast le_top)).hasMFDerivAt
  have hd : ∀ w : TangentSpace 𝓘(ℝ, E) x,
      (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun y => ε * H₀ y) x w) =
        ε * (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) H₀ x w) := by
    intro w
    have e : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun y => ε * H₀ y) x = _ := h1.mfderiv
    rw [e]
    rfl
  refine sub_eq_zero.mp (M.symp.nondegenerate x _ fun w => ?_)
  rw [map_sub, LinearMap.sub_apply, AN.hamiltonianField_spec, _root_.map_smul,
    LinearMap.smul_apply, AN.hamiltonianField_spec]
  exact sub_eq_zero.mpr (hd w)

include hf in
/-- The derivative of the Hamiltonian vector field at a zero is the Hessian. -/
theorem omega_fderiv_field (p : X) (hp : AN.hamiltonianField M.symp H₀ p = 0) (u w : E) :
    letI := M.symp.manifold
    M.symp.omega p (fderiv ℝ (chartField (fun x => AN.hamiltonianField M.symp H₀ x) p)
      (extChartAt 𝓘(ℝ, E) p p) u) w = hessian E H₀ p u w := by
  letI := M.symp.manifold
  haveI := M.symp.finite
  haveI := M.compact
  haveI := M.hausdorff
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  set Z := fun x => AN.hamiltonianField M.symp H₀ x with hZdef
  have hZ := contMDiff_hamiltonian M H₀ hf
  set c := extChartAt 𝓘(ℝ, E) p with hc
  set y0 := c p with hy0
  set V := chartField Z p with hVdef
  have hopen : IsOpen c.target := isOpen_extChartAt_target p
  have hy0t : y0 ∈ c.target := mem_extChartAt_target p
  have hps : c.symm y0 = p := c.left_inv (mem_extChartAt_source p)
  have hV : ContDiffOn ℝ ∞ V c.target := contDiffOn_chartField Z hZ p
  have hVd : HasFDerivAt V (fderiv ℝ V y0) y0 :=
    ((hV.contDiffAt (hopen.mem_nhds hy0t)).differentiableAt (by exact_mod_cast le_top)).hasFDerivAt
  have hV0 : V y0 = 0 := by
    have key : ∀ q, q = p → (tangentCoordChange 𝓘(ℝ, E) q p q (Z q) : E) = 0 := by
      rintro q rfl
      change (tangentCoordChange 𝓘(ℝ, E) q q q (AN.hamiltonianField M.symp H₀ q) : E) = 0
      rw [hp, map_zero]
    exact key _ hps
  set g := H₀ ∘ c.symm with hgdef
  have hgs : ContDiffOn ℝ ∞ g c.target :=
    contMDiffOn_iff_contDiffOn.mp (hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm p))
  have hid : ∀ y ∈ c.target, ∀ w : E,
      AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega p y (V y) w = fderiv ℝ g y w := by
    intro y hy w
    have hpsi : psi p y (V y) = (Z (c.symm y) : E) := psi_coord p y hy _
    rw [chart_form_eq M p y hy, ← hc, hpsi]
    change M.symp.omega (c.symm y) (AN.hamiltonianField M.symp H₀ (c.symm y)) (psi p y w) = _
    rw [AN.hamiltonianField_spec]
    exact (fderiv_chart H₀ hf p y hy w).symm
  have hpsi0 : ∀ a : E, psi p y0 a = a := by
    intro a
    have h := psi_coord p y0 hy0t a
    have key : ∀ q, q = p → (tangentCoordChange 𝓘(ℝ, E) q p q a : E) = a := by
      rintro q rfl
      exact tangentCoordChange_self (mem_extChartAt_source q)
    rwa [← hc, key _ hps] at h
  set b := Module.finBasis ℝ E with hb
  set Lf : E → (E →L[ℝ] ℝ) := fun y => ∑ i,
    (AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega p y (b i) w) •
      LinearMap.toContinuousLinearMap (b.coord i) with hLdef
  have hLv : ∀ y ∈ c.target, ∀ v : E,
      Lf y v = AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega p y v w := by
    intro y hy v
    have hlin : ∀ a : E, AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega p y a w =
        ((M.symp.omega (c.symm y)).flip (psi p y w)).comp (psi p y).toLinearMap a :=
      fun a => chart_form_eq M p y hy a w
    rw [hlin, hLdef]
    simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, hlin, smul_eq_mul]
    conv_rhs => rw [← b.sum_repr v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [_root_.map_smul, smul_eq_mul, mul_comm]
    rfl
  have hLd : DifferentiableAt ℝ Lf y0 := by
    refine DifferentiableAt.sum fun i _ => DifferentiableAt.smul_const ?_ _
    exact ((M.symp.smooth p (b i) w).contDiffAt (hopen.mem_nhds hy0t)).differentiableAt
      (by exact_mod_cast le_top)
  have h1 := hLd.hasFDerivAt.clm_apply hVd
  have hg2 : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) y0) y0 :=
    ((((hgs.contDiffAt (hopen.mem_nhds hy0t)).fderiv_right (m := 1)
      one_add_one_le_smooth)).differentiableAt le_rfl).hasFDerivAt
  have h2 := hg2.clm_apply (hasFDerivAt_const w y0)
  have heq : (fun y => Lf y (V y)) =ᶠ[𝓝 y0] fun y => fderiv ℝ g y w := by
    filter_upwards [hopen.mem_nhds hy0t] with y hy
    rw [hLv y hy, hid y hy]
  have h3 := (h2.congr_of_eventuallyEq heq).unique h1
  have h4 := DFunLike.congr_fun h3 u
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.zero_apply, map_zero, zero_add, ContinuousLinearMap.flip_apply,
    hV0, add_zero] at h4
  rw [hLv y0 hy0t, chart_form_eq M p y0 hy0t, ← hc, hpsi0, hpsi0] at h4
  have key : ∀ q, q = p → M.symp.omega q (fderiv ℝ V y0 u) w =
      M.symp.omega p (fderiv ℝ V y0 u) w := by
    rintro q rfl
    rfl
  rw [key _ hps] at h4
  exact h4.symm

include M hf in
theorem hessian_symm (p : X) (u w : E) : hessian E H₀ p u w = hessian E H₀ p w u := by
  letI := M.symp.manifold
  set c := extChartAt 𝓘(ℝ, E) p with hc
  set g := H₀ ∘ c.symm with hgdef
  have hopen : IsOpen c.target := isOpen_extChartAt_target p
  have hy0t : c p ∈ c.target := mem_extChartAt_target p
  have hgs : ContDiffOn ℝ ∞ g c.target :=
    contMDiffOn_iff_contDiffOn.mp (hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm p))
  have hg1 : ∀ y ∈ c.target, HasFDerivAt g (fderiv ℝ g y) y := fun y hy =>
    ((hgs.contDiffAt (hopen.mem_nhds hy)).differentiableAt (by exact_mod_cast le_top)).hasFDerivAt
  have hg2 : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) (c p)) (c p) :=
    ((((hgs.contDiffAt (hopen.mem_nhds hy0t)).fderiv_right (m := 1)
      one_add_one_le_smooth)).differentiableAt le_rfl).hasFDerivAt
  exact second_derivative_symmetric_of_eventually
    (Filter.mem_of_superset (hopen.mem_nhds hy0t) hg1) hg2 u w

end Hamiltonian

/-! ### The identification -/

theorem proved :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (X : Type) [TopologicalSpace X]
      [ChartedSpace E X] (M : GW.ClosedSymplectic E X),
      ∀ (J : CompatibleJ M) (H₀ : X → ℝ), SmallHamiltonianIdentification M J H₀ := by
  intro E _ _ X _ _ M J H₀ F hF
  have hM : IsMorse E H₀ := hF.1
  have hf := hM.1
  letI := M.symp.manifold
  haveI := M.symp.finite
  haveI := M.compact
  haveI := M.hausdorff
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  haveI : IsManifold 𝓘(ℝ, E) 1 X := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  set Z := fun x => AN.hamiltonianField M.symp H₀ x with hZdef
  have hZ := contMDiff_hamiltonian M H₀ hf
  have hZ1 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1
      (fun x => (⟨x, Z x⟩ : TangentBundle 𝓘(ℝ, E) X)) := hZ.of_le (by exact_mod_cast le_top)
  obtain ⟨φ, h0, hφ, hg, hs⟩ := exists_flow Z hZ
  have hcrit : ∀ p, p ∈ criticalLocus E H₀ ↔ Z p = 0 := by
    intro p
    rw [mem_criticalLocus_iff M J H₀ hf]
    change J.val.ac.endo p (Z p) = 0 ↔ Z p = 0
    constructor
    · intro h
      have := J.val.ac.sq p (Z p)
      rw [h, map_zero] at this
      exact neg_eq_zero.mp this.symm
    · intro h
      rw [h, map_zero]
  have hfix : ∀ q, Z q = 0 → ∀ s, φ s q = q := by
    intro q hq s
    have hconst : IsIntegralCurve (fun _ : ℝ => q) Z := by
      intro t
      have h : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun _ : ℝ => q) t
          (0 : TangentSpace 𝓘(ℝ, ℝ) t →L[ℝ] TangentSpace 𝓘(ℝ, E) q) := hasMFDerivAt_const q t
      have e : ((1 : ℝ →L[ℝ] ℝ).smulRight (Z q : E)) = (0 : ℝ →L[ℝ] E) := by
        refine ContinuousLinearMap.ext fun a => ?_
        change a • (Z q : E) = 0
        rw [hq]
        exact smul_zero a
      change HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun _ : ℝ => q) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (Z q : E))
      rw [e]
      exact h
    exact congrFun (isIntegralCurve_Ioo_eq_of_contMDiff_boundaryless hZ1 (hφ q) hconst (h0 q)) s
  -- the rescaled flows
  have hcurve : ∀ (ε : ℝ) (τ : ℝ → ℝ), (∀ s, HasDerivAt τ ε s) → ∀ (s : ℝ) (x : X),
      HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s => φ (τ s) x) s
        ((1 : ℝ →L[ℝ] ℝ).smulRight
          (AN.hamiltonianField M.symp (fun y => ε * H₀ y) (φ (τ s) x))) := by
    intro ε τ hτ s x
    have h := (hφ x (τ s)).comp s (hτ s).hasFDerivAt.hasMFDerivAt
    refine h.congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
    change ((1 : ℝ) • ε) • (Z (φ (τ s) x) : E) =
      (1 : ℝ) • (AN.hamiltonianField M.symp (fun y => ε * H₀ y) (φ (τ s) x) : E)
    rw [ham_smul M H₀ hf, one_smul, one_smul]
  have hlin : ∀ (ε s : ℝ), HasDerivAt (fun s : ℝ => ε * s) ε s := fun ε s => by
    simpa using (hasDerivAt_id s).const_mul ε
  have hslice : ∀ s, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (φ s) := smooth_time φ hs
  have huniq : ∀ (ε : ℝ) (H : HF.Hamiltonian M), (∀ x t, H.value x t = ε * H₀ x) →
      ∀ (Φ : HF.Flow H), ∀ t ∈ Icc (0 : ℝ) 1, Φ.evolution t = φ (ε * t) := by
    intro ε H hH Φ t ht
    have hY := contMDiff_hamiltonian M (fun y => ε * H₀ y) (smooth_mul hf ε)
    have hY1 := hY.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by exact_mod_cast le_top)
    funext x
    set u : ℝ → X := fun s => Φ.evolution s x with hu
    have hval : ∀ s : ℝ, (fun y => H.value y (s : AN.FloerTime)) = fun y => ε * H₀ y :=
      fun s => funext fun y => hH y s
    have hud : ∀ s ∈ Icc (0 : ℝ) 1, HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) u s
        ((1 : ℝ →L[ℝ] ℝ).smulRight
          (AN.hamiltonianField M.symp (fun y => ε * H₀ y) (u s))) := by
      intro s hs'
      have h := Φ.solves x s hs'
      refine h.1.hasMFDerivAt.congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
      have h2 := h.2
      rw [hval] at h2
      refine h2.trans ?_
      exact (one_smul ℝ _).symm
    set w : ℝ → X := fun s => φ (ε * s + (-(ε / 2))) (u (1 / 2)) with hw
    have hwd : ∀ s, HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) w s
        ((1 : ℝ →L[ℝ] ℝ).smulRight
          (AN.hamiltonianField M.symp (fun y => ε * H₀ y) (w s))) :=
      fun s => hcurve ε (fun s => ε * s + (-(ε / 2)))
        (fun s => (hlin ε s).add_const _) s _
    have hwu : EqOn w u (Ioo 0 1) := by
      refine isIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless (t₀ := 1 / 2)
        ⟨by norm_num, by norm_num⟩ hY1 (fun s _ => hwd s)
        (fun s hs' => hud s (Ioo_subset_Icc_self hs')) ?_
      change φ (ε * (1 / 2) + (-(ε / 2))) (u (1 / 2)) = u (1 / 2)
      rw [show ε * (1 / 2) + (-(ε / 2)) = 0 by ring, h0]
    have hwu' : EqOn w u (Icc 0 1) := by
      refine hwu.of_subset_closure
        (fun s _ => (hwd s).1.continuousWithinAt)
        (fun s hs' => (hud s hs').1.continuousWithinAt) Ioo_subset_Icc_self ?_
      rw [closure_Ioo (zero_ne_one)]
    have hx : φ (-(ε / 2)) (u (1 / 2)) = x := by
      have h := hwu' (left_mem_Icc.mpr zero_le_one)
      change φ (ε * 0 + (-(ε / 2))) (u (1 / 2)) = Φ.evolution 0 x at h
      rwa [mul_zero, zero_add, Φ.initial] at h
    have hhalf : u (1 / 2) = φ (ε / 2) x := by
      conv_rhs => rw [← hx]
      rw [← hg, add_neg_cancel, h0]
    have h := hwu' ht
    change φ (ε * t + (-(ε / 2))) (u (1 / 2)) = u t at h
    change u t = φ (ε * t) x
    rw [← h, hhalf, ← hg]
    congr 1
    ring
  have hfin := finite_criticalLocus M H₀ hM
  set A : X → (E →L[ℝ] E) := fun p =>
    fderiv ℝ (chartField Z p) (extChartAt 𝓘(ℝ, E) p p) with hAdef
  have hAh : ∀ p ∈ criticalLocus E H₀, ∀ u w : E,
      M.symp.omega p (A p u) w = hessian E H₀ p u w := fun p hp u w =>
    omega_fderiv_field M H₀ hf p ((hcrit p).mp hp) u w
  have hAinj : ∀ p ∈ criticalLocus E H₀, Function.Injective (A p) := by
    intro p hp
    refine (injective_iff_map_eq_zero _).mpr fun u hu => ?_
    refine hM.2 p hp ?_
    rw [map_zero]
    refine ContinuousLinearMap.ext fun w => ?_
    have h := hAh p hp u w
    rw [hu, map_zero, LinearMap.zero_apply] at h
    exact h.symm
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), (∀ x, 0 < s → φ s x = x → Z x = 0) ∧
      ∀ p ∈ criticalLocus E H₀, ∀ v : E,
        NormedSpace.exp ℝ (s • A p) v = v → s = 0 ∨ v = 0 :=
    (no_short_period Z hZ φ h0 hφ hs).and
      (hfin.eventually_all.mpr fun p hp => eventually_exp_nondeg (A p) (hAinj p hp))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  have hsmall : ∀ s : ℝ, 0 < s → s < δ → (∀ x, φ s x = x → Z x = 0) ∧
      ∀ p ∈ criticalLocus E H₀, ∀ v : E, NormedSpace.exp ℝ (s • A p) v = v → v = 0 := by
    intro s hs0 hsδ
    have h := hball (show dist s 0 < δ by rwa [Real.dist_eq, sub_zero, abs_of_pos hs0])
    exact ⟨fun x => h.1 x hs0, fun p hp v hv => (h.2 p hp v hv).resolve_left hs0.ne'⟩
  have hD : ∀ p, Z p = 0 → ∀ s : ℝ,
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ s) p : E →L[ℝ] E) = NormedSpace.exp ℝ (s • A p) :=
    fun p hp s => mfderiv_flow Z hZ φ h0 hφ hg hs p (hfix p hp) s
  refine ⟨δ, hδ, ⟨fun ε t x => φ (ε * t) x, ?_, δ, hδ, ?_⟩, ?_⟩
  · intro ε _
    let H : HF.Hamiltonian M :=
      ⟨fun x _ => ε * H₀ x, (smooth_mul hf ε).comp contMDiff_fst⟩
    refine ⟨H, ⟨fun t x => φ (ε * t) x, fun x => ?_, ?_, fun x t _ => ?_,
      fun t _ => hslice _⟩, fun _ _ => rfl, fun _ _ => rfl⟩
    · change φ (ε * 0) x = x
      rw [mul_zero, h0]
    · refine (hs.comp (ContMDiff.prod_mk ?_ contMDiff_snd)).contMDiffOn
      exact (ContinuousLinearMap.mul ℝ ℝ ε).contDiff.contMDiff.comp contMDiff_fst
    · have h := hcurve ε (fun s => ε * s) (hlin ε) t x
      change MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s => φ (ε * s) x) t ∧
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s => φ (ε * s) x) t (1 : ℝ) =
          AN.hamiltonianField M.symp (fun y => ε * H₀ y) (φ (ε * t) x)
      refine ⟨h.mdifferentiableAt, ?_⟩
      rw [h.mfderiv]
      exact one_smul ℝ _
  · intro ε hε0 hεδ p
    refine ⟨?_, fun hp t => hfix p ((hcrit p).mp hp) _⟩
    change φ (ε * 1) p = p ↔ p ∈ criticalLocus E H₀
    rw [mul_one, hcrit]
    exact ⟨(hsmall ε hε0 hεδ).1 p, fun h => hfix p h ε⟩
  · rintro ε ⟨hε0, hεδ⟩ H hH D Φ
    have hev1 : Φ.evolution 1 = φ ε := by
      rw [huniq ε H hH Φ 1 (right_mem_Icc.mpr zero_le_one), mul_one]
    refine ⟨?_, fun p hp => ?_⟩
    · intro x e v hv
      have aux : ∀ (g g' : X → X), g = g' → ∀ (e : g x = x),
          (e ▸ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) g x v : TangentSpace 𝓘(ℝ, E) x) = v →
          g' x = x ∧ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) g' x : E →L[ℝ] E) v = v := by
        rintro g _ rfl e hv
        have key : ∀ (y : X) (e : y = x) (w : E),
            (e ▸ (w : TangentSpace 𝓘(ℝ, E) y) : TangentSpace 𝓘(ℝ, E) x) = w := by
          intro y e w
          subst e
          rfl
        exact ⟨e, (key _ e _).symm.trans hv⟩
      obtain ⟨hx, hxv⟩ := aux _ _ hev1 e hv
      have hZx := (hsmall ε hε0 hεδ).1 x hx
      rw [hD x hZx] at hxv
      exact (hsmall ε hε0 hεδ).2 x ((hcrit x).mpr hZx) v hxv
    · have hZp := (hcrit p).mp hp
      let u : HF.Cap (fun _ : HF.LoopCircle => p) := ⟨ContinuousMap.const _ p, fun _ => rfl⟩
      let l : HF.NullLoop M p := ⟨fun _ => p, contMDiff_const, ⟨u⟩, Joined.refl p⟩
      have hode : HF.orbitODE H l.loop := by
        intro t
        refine ⟨mdifferentiableAt_const, ?_⟩
        have hval : (fun y => H.value y (t : AN.FloerTime)) = fun y => ε * H₀ y :=
          funext fun y => hH y t
        change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun _ : ℝ => p) t (1 : ℝ) =
          AN.hamiltonianField M.symp (fun y => H.value y (t : AN.FloerTime)) p
        rw [mfderiv_const, hval, ham_smul M H₀ hf]
        change (0 : E) = ε • (Z p : E)
        rw [hZp]
        exact (smul_zero ε).symm
      refine ⟨⟨⟨l, HF.capClass D (γ := l.loop) u⟩, hode⟩, rfl, ?_⟩
      -- frame, splitting and index
      obtain ⟨n, T, hT⟩ := exists_symplectic_frame (E := E) (M.symp.omega p)
        (J.val.ac.endo p).toLinearMap (M.symp.skew p) (J.val.ac.sq p) (J.property.2 p)
        (J.property.1 p)
      let h : E →ₗ[ℝ] E →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (fun a b => hessian E H₀ p a b)
        (fun a b c => by simp only [map_add, ContinuousLinearMap.add_apply])
        (fun r a b => by simp only [_root_.map_smul, ContinuousLinearMap.smul_apply])
        (fun a b c => map_add _ _ _) (fun r a b => _root_.map_smul _ _ _)
      have hsymm : ∀ a b, h a b = h b a := fun a b => hessian_symm M H₀ hf p a b
      have hnd : ∀ a, (∀ b, h a b = 0) → a = 0 := by
        intro a ha
        refine hM.2 p hp ?_
        rw [map_zero]
        exact ContinuousLinearMap.ext ha
      obtain ⟨N, P, hN, hsum, hdim, hneg, hpos⟩ :=
        exists_splitting h hsymm hnd (morseIndex E H₀ p) rfl
      set B : ℝ → HF.CZ.Mat n := fun t => T.symm.toLinearMap ∘ₗ
        (NormedSpace.exp ℝ ((t * ε) • A p)).toLinearMap ∘ₗ T.toLinearMap with hBdef
      have hindex : HF.CZ.index B (morseIndex E H₀ p : ℤ) := by
        refine regularIndex_exp (F := E) (M.symp.omega p) h (A p) (M.symp.skew p)
          (hAh p hp) hsymm ε hε0 (fun s hs0 hsε v hv => ?_) T hT N P hsum hdim hneg hpos _ hN
          B (fun _ _ => rfl)
        exact (hsmall s hs0 (lt_of_le_of_lt hsε hεδ)).2 p hp v hv
      refine ⟨u, n, B, rfl, ⟨fun _ => T, fun _ v w => hT v w, fun v => show Continuous (fun _ : HF.CappingDisk =>
        (⟨p, T v⟩ : TangentBundle 𝓘(ℝ, E) X)) from continuous_const, ?_⟩,
        hindex⟩
      intro t ht v
      have hevt := huniq ε H hH Φ t ht
      have hpt : Φ.evolution t p = p := by
        rw [hevt]
        exact hfix p hZp _
      have hdt : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ.evolution t) p : E →L[ℝ] E) (T v) =
          T (B t v) := by
        rw [hevt, hD p hZp]
        change _ = T (T.symm (NormedSpace.exp ℝ ((t * ε) • A p) (T v)))
        rw [T.apply_symm_apply, mul_comm ε t]
        rfl
      have key : ∀ (y : X) (w : E), y = p → w = T (B t v) →
          (⟨p, T (B t v)⟩ : TangentBundle 𝓘(ℝ, E) X) = ⟨y, w⟩ := by
        rintro y w rfl rfl
        rfl
      exact key _ _ hpt hdt

end ImplicitAtlas.Impl.Full.MC.SmallHamiltonianMorse
