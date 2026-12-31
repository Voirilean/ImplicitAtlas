import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion.TargetFrames
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion.PlaneMollify

/-!
Zero-extension of compactly supported `W^{m, p}` functions across open supersets, and
`W^{m, q}` regularity in any `Cover` for smooth sections supported in a single chart core.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion

set_option maxHeartbeats 800000

open MeasureTheory Set Filter Topology Metric
open scoped Manifold ContDiff ENNReal Classical
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevChartBanach
open ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.GW.Vertical

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}

/-- Smooth cutoff equal to `1` on an open neighborhood of a compact `K ⊆ W` and supported in `W`. -/
theorem exists_smooth_cutoff {W K : Set PlaneCoord} (hW : IsOpen W) (hK : IsCompact K)
    (hKW : K ⊆ W) :
    ∃ (η : PlaneCoord → ℝ) (O : Set PlaneCoord),
      ContDiff ℝ ∞ η ∧ IsOpen O ∧ K ⊆ O ∧ (∀ x ∈ O, η x = 1) ∧
      HasCompactSupport η ∧ tsupport η ⊆ W := by
  have hpt : ∀ x : PlaneCoord, ∃ r : ℝ, 0 < r ∧ (x ∈ K → closedBall x (2 * r) ⊆ W) := by
    intro x
    by_cases hx : x ∈ K
    · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hW x (hKW hx)
      refine ⟨ε / 3, by linarith, fun _ y hy => hball (lt_of_le_of_lt (mem_closedBall.mp hy) (by linarith))⟩
    · exact ⟨1, zero_lt_one, fun h => False.elim (hx h)⟩
  choose rad hrad hcb using hpt
  let bump : ∀ x : PlaneCoord, ContDiffBump x :=
    fun x => ⟨rad x, 2 * rad x, hrad x, by linarith [hrad x]⟩
  obtain ⟨F₀, hFK₀, hF₀fin, hF₀cov⟩ := hK.elim_finite_subcover_image
    (fun x _ => isOpen_ball (x := x) (ε := rad x))
    (fun x hx => Set.mem_biUnion hx (mem_ball_self (hrad x)))
  let F : Finset PlaneCoord := hF₀fin.toFinset
  have hFK : ∀ x ∈ F, x ∈ K := fun x hx => hFK₀ (hF₀fin.mem_toFinset.mp hx)
  have hFcov : K ⊆ ⋃ x ∈ F, ball x (rad x) := by
    intro y hy
    obtain ⟨x, hx, hyx⟩ := Set.mem_iUnion₂.mp (hF₀cov hy)
    exact Set.mem_biUnion (hF₀fin.mem_toFinset.mpr hx) hyx
  let η : PlaneCoord → ℝ := fun y => 1 - ∏ x ∈ F, (1 - (bump x) y)
  let O : Set PlaneCoord := ⋃ x ∈ F, ball x (rad x)
  let K' : Set PlaneCoord := ⋃ x ∈ F, closedBall x (2 * rad x)
  have hK'comp : IsCompact K' := F.isCompact_biUnion fun x _ => isCompact_closedBall _ _
  have hK'W : K' ⊆ W := Set.iUnion₂_subset fun x hx => hcb x (hFK x hx)
  have hsupp_sub : Function.support η ⊆ K' := by
    intro y hy
    by_contra hyK'
    apply hy
    have hprod : ∏ x ∈ F, (1 - (bump x) y) = 1 := by
      refine Finset.prod_eq_one fun x hx => ?_
      have hyx : y ∉ closedBall x (2 * rad x) := fun h => hyK' (Set.mem_biUnion hx h)
      have hb0 : (bump x) y = 0 := by
        by_contra hne
        exact hyx (ball_subset_closedBall ((bump x).support_eq ▸ Function.mem_support.mpr hne))
      simp [hb0]
    simp [η, hprod]
  refine ⟨η, O, ?_, isOpen_biUnion fun _ _ => isOpen_ball, hFcov, ?_,
    HasCompactSupport.of_support_subset_isCompact hK'comp hsupp_sub,
    (closure_minimal hsupp_sub hK'comp.isClosed).trans hK'W⟩
  · have hprod_cd : ∀ s : Finset PlaneCoord, ContDiff ℝ ∞ (fun y => ∏ x ∈ s, (1 - (bump x) y)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using (contDiff_const (c := (1 : ℝ)))
      | @insert a s ha ih =>
        simpa [Finset.prod_insert ha] using (contDiff_const.sub (bump a).contDiff).mul ih
    exact contDiff_const.sub (hprod_cd F)
  · intro y hy
    obtain ⟨x, hxF, hyx⟩ := Set.mem_iUnion₂.mp hy
    have hb1 : (bump x) y = 1 := (bump x).one_of_mem_closedBall (ball_subset_closedBall hyx)
    have hprod : ∏ x' ∈ F, (1 - (bump x') y) = 0 :=
      Finset.prod_eq_zero hxF (by simp [hb1])
    simp [η, hprod]

private theorem chartWeakDeriv_restrict_loc {U V : Set PlaneCoord} (hVU : V ⊆ U)
    {v : PlaneCoord} {h g : PlaneCoord → ℝ} (hd : chartWeakDeriv U v h g) :
    chartWeakDeriv V v h g :=
  ⟨hd.1.mono_set hVU, hd.2.1.mono_set hVU, fun φ hφ => by
    have hφU : IsChartTestFunction U φ := ⟨hφ.1, hφ.2.1, hφ.2.2.trans hVU⟩
    have hts : ∀ x ∉ V, fderiv ℝ φ x v = 0 ∧ φ x = 0 := fun x hx =>
      ⟨by
        have h0 : φ =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
          not_mem_tsupport_iff_eventuallyEq.1 fun h' => hx (hφ.2.2 h')
        rw [h0.fderiv_eq, fderiv_const_apply]; rfl,
       image_eq_zero_of_nmem_tsupport fun h' => hx (hφ.2.2 h')⟩
    have e1 : ∫ x in V, h x * fderiv ℝ φ x v = ∫ x in U, h x * fderiv ℝ φ x v := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by rw [(hts x hx).1, mul_zero]),
        setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
          rw [(hts x fun hv => hx (hVU hv)).1, mul_zero])]
    have e2 : ∫ x in V, g x * φ x = ∫ x in U, g x * φ x := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by rw [(hts x hx).2, mul_zero]),
        setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
          rw [(hts x fun hv => hx (hVU hv)).2, mul_zero])]
    rw [e1, e2]; exact hd.2.2 φ hφU⟩

private theorem locallyIntegrableOn_indicator_of_vanish {U W₂ K : Set PlaneCoord}
    (hU : IsOpen U) (hW₂ : IsOpen W₂) (hK : IsCompact K) (hKW : K ⊆ W₂)
    {h : PlaneCoord → ℝ} (hh : LocallyIntegrableOn h (W₂ ∩ U) volume)
    (hh0 : h =ᵐ[volume.restrict ((W₂ ∩ U) \ K)] 0) :
    LocallyIntegrableOn ((W₂ ∩ U).indicator h) U volume := by
  set W := W₂ ∩ U
  have hW : IsOpen W := hW₂.inter hU
  have hWU : W ⊆ U := Set.inter_subset_right
  intro x hxU
  by_cases hx : x ∈ W
  · obtain ⟨s, hs, hint⟩ := hh x hx
    refine ⟨s ∩ W, mem_nhdsWithin_of_mem_nhds
      (Filter.inter_mem (hW.nhdsWithin_eq hx ▸ hs) (hW.mem_nhds hx)), ?_⟩
    refine (hint.mono_set Set.inter_subset_left).congr_fun_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Set.inter_subset_right
      (ae_restrict_mem hW.measurableSet)] with y hy
    exact (indicator_of_mem hy h).symm
  · have hxK : x ∉ K := fun h => hx ⟨hKW h, hxU⟩
    refine ⟨U ∩ Kᶜ, mem_nhdsWithin_of_mem_nhds
      ((hU.inter hK.isClosed.isOpen_compl).mem_nhds ⟨hxU, hxK⟩), ?_⟩
    have h0 : W.indicator h =ᵐ[volume.restrict (U ∩ Kᶜ)] (0 : PlaneCoord → ℝ) := by
      have hae := (ae_restrict_iff' (hW.sdiff hK.isClosed).measurableSet).1 hh0
      filter_upwards [ae_restrict_mem (hU.inter hK.isClosed.isOpen_compl).measurableSet,
        ae_restrict_of_ae hae] with y hy hy0
      by_cases hyW : y ∈ W
      · rw [indicator_of_mem hyW]; exact hy0 ⟨hyW, hy.2⟩
      · rw [indicator_of_not_mem hyW]; rfl
    exact (integrable_zero _ _ _).congr h0.symm

private theorem chartWeakDeriv_extend {U W₂ K : Set PlaneCoord} (hU : IsOpen U) (hW₂ : IsOpen W₂)
    (hK : IsCompact K) (hKW : K ⊆ W₂) {v : PlaneCoord} {h g : PlaneCoord → ℝ}
    (hd : chartWeakDeriv (W₂ ∩ U) v h g)
    (hh0 : h =ᵐ[volume.restrict ((W₂ ∩ U) \ K)] 0)
    (hg0 : g =ᵐ[volume.restrict ((W₂ ∩ U) \ K)] 0) :
    chartWeakDeriv U v ((W₂ ∩ U).indicator h) ((W₂ ∩ U).indicator g) := by
  set W := W₂ ∩ U
  have hW : IsOpen W := hW₂.inter hU
  have hWU : W ⊆ U := Set.inter_subset_right
  obtain ⟨η, O, hη_cd, hO_open, hKO, hη1, hη_cs, hη_sub⟩ := exists_smooth_cutoff hW₂ hK hKW
  refine ⟨locallyIntegrableOn_indicator_of_vanish hU hW₂ hK hKW hd.1 hh0,
    locallyIntegrableOn_indicator_of_vanish hU hW₂ hK hKW hd.2.1 hg0, fun φ hφ => ?_⟩
  let φ₁ : PlaneCoord → ℝ := fun x => η x * φ x
  let φ₂ : PlaneCoord → ℝ := fun x => (1 - η x) * φ x
  have hφ₁ : IsChartTestFunction W φ₁ := by
    have hts1 : tsupport φ₁ ⊆ tsupport η :=
      closure_minimal (fun x hx => subset_tsupport η fun h0 => hx (by simp [φ₁, h0])) isClosed_closure
    have hts2 : tsupport φ₁ ⊆ tsupport φ :=
      closure_minimal (fun x hx => subset_tsupport φ fun h0 => hx (by simp [φ₁, h0])) isClosed_closure
    exact ⟨fun m => (hη_cd.of_le (by exact_mod_cast le_top)).mul (hφ.1 m),
      hη_cs.isCompact.of_isClosed_subset isClosed_closure hts1,
      fun x hx => ⟨hη_sub (hts1 hx), hφ.2.2 (hts2 hx)⟩⟩
  have hφ₂_zero : ∀ x ∈ O, φ₂ x = 0 ∧ fderiv ℝ φ₂ x v = 0 := by
    intro x hx
    have hev : φ₂ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [hO_open.mem_nhds hx] with y hy
      simp [φ₂, hη1 y hy]
    exact ⟨hev.self_of_nhds, by rw [hev.fderiv_eq, fderiv_const_apply]; rfl⟩
  have hsum : ∀ x, φ x = φ₁ x + φ₂ x ∧ fderiv ℝ φ x v = fderiv ℝ φ₁ x v + fderiv ℝ φ₂ x v := by
    intro x
    have h1 : φ = fun y => φ₁ y + φ₂ y := by funext y; simp only [φ₁, φ₂]; ring
    refine ⟨by simp only [φ₁, φ₂]; ring, ?_⟩
    have hd1 : DifferentiableAt ℝ φ₁ x :=
      ((hη_cd.of_le (by exact_mod_cast le_top)).differentiable le_rfl x).mul
        ((hφ.1 1).differentiable le_rfl x)
    have hd2 : DifferentiableAt ℝ φ₂ x :=
      ((contDiff_const.sub (hη_cd.of_le (by exact_mod_cast le_top))).differentiable le_rfl x).mul
        ((hφ.1 1).differentiable le_rfl x)
    rw [show fderiv ℝ φ x = fderiv ℝ (fun y => φ₁ y + φ₂ y) x from by rw [← h1],
      fderiv_add hd1 hd2, ContinuousLinearMap.add_apply]
  have hae_h : ∀ᵐ x ∂volume.restrict U,
      W.indicator h x * fderiv ℝ φ x v = W.indicator h x * fderiv ℝ φ₁ x v := by
    have h0 := (ae_restrict_iff' (hW.sdiff hK.isClosed).measurableSet).1 hh0
    filter_upwards [ae_restrict_mem hU.measurableSet, ae_restrict_of_ae h0] with x hxU hx0
    rw [(hsum x).2, mul_add]
    by_cases hxO : x ∈ O
    · rw [(hφ₂_zero x hxO).2, mul_zero, add_zero]
    · have hxK : x ∉ K := fun h => hxO (hKO h)
      by_cases hxW : x ∈ W
      · rw [indicator_of_mem hxW, hx0 ⟨hxW, hxK⟩, Pi.zero_apply, zero_mul, zero_mul, add_zero]
      · rw [indicator_of_not_mem hxW, zero_mul, zero_mul, add_zero]
  have hae_g : ∀ᵐ x ∂volume.restrict U,
      W.indicator g x * φ x = W.indicator g x * φ₁ x := by
    have h0 := (ae_restrict_iff' (hW.sdiff hK.isClosed).measurableSet).1 hg0
    filter_upwards [ae_restrict_mem hU.measurableSet, ae_restrict_of_ae h0] with x hxU hx0
    rw [(hsum x).1, mul_add]
    by_cases hxO : x ∈ O
    · rw [(hφ₂_zero x hxO).1, mul_zero, add_zero]
    · have hxK : x ∉ K := fun h => hxO (hKO h)
      by_cases hxW : x ∈ W
      · rw [indicator_of_mem hxW, hx0 ⟨hxW, hxK⟩, Pi.zero_apply, zero_mul, zero_mul, add_zero]
      · rw [indicator_of_not_mem hxW, zero_mul, zero_mul, add_zero]
  rw [integral_congr_ae hae_h, integral_congr_ae hae_g]
  have e1 : ∫ x in U, W.indicator h x * fderiv ℝ φ₁ x v = ∫ x in W, h x * fderiv ℝ φ₁ x v := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
        rw [indicator_of_not_mem (fun h => hx (hWU h)), zero_mul]),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
        have h0 : φ₁ =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
          not_mem_tsupport_iff_eventuallyEq.1 fun h' => hx (hφ₁.2.2 h')
        rw [h0.fderiv_eq, fderiv_const_apply]; simp)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    by_cases hxW : x ∈ W
    · rw [indicator_of_mem hxW]
    · have h0 : φ₁ =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
        not_mem_tsupport_iff_eventuallyEq.1 fun h' => hxW (hφ₁.2.2 h')
      rw [indicator_of_not_mem hxW, h0.fderiv_eq, fderiv_const_apply]; simp
  have e2 : ∫ x in U, W.indicator g x * φ₁ x = ∫ x in W, g x * φ₁ x := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
        rw [indicator_of_not_mem (fun h => hx (hWU h)), zero_mul]),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
        rw [image_eq_zero_of_nmem_tsupport (fun h' => hx (hφ₁.2.2 h')), mul_zero])]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    by_cases hxW : x ∈ W
    · rw [indicator_of_mem hxW]
    · rw [indicator_of_not_mem hxW, image_eq_zero_of_nmem_tsupport (fun h' => hxW (hφ₁.2.2 h')),
        zero_mul, mul_zero]
  rw [e1, e2]
  exact hd.2.2 φ₁ hφ₁

/-- Zero-extension of a compactly supported `W^{m, p}(W₂ ∩ U)` function to `U`
preserves `IsChartSobolev` and does not increase `chartSobolevNorm`. -/
theorem chartSobolevNorm_extend_zero {U W₂ K : Set PlaneCoord} (hU : IsOpen U) (hW₂ : IsOpen W₂)
    (hK : IsCompact K) (hKW : K ⊆ W₂) {m : ℕ} {p : ℝ≥0∞} (hp : IsSobolevExponent p)
    {f : PlaneCoord → ℝ} (hfW : IsChartSobolev (W₂ ∩ U) m p f)
    (hsupp : ∀ x ∈ U, x ∉ K → f x = 0) :
    IsChartSobolev U m p f ∧ chartSobolevNorm U m p f ≤ chartSobolevNorm (W₂ ∩ U) m p f := by
  set W := W₂ ∩ U
  have hW : IsOpen W := hW₂.inter hU
  have hWU : W ⊆ U := Set.inter_subset_right
  obtain ⟨G, hG⟩ := hfW
  have hword : ∀ (w : List PlaneCoord) (g : PlaneCoord → ℝ),
      chartWeakDerivWord W w f g →
      g =ᵐ[volume.restrict (W \ K)] 0 ∧ chartWeakDerivWord U w f (W.indicator g) := by
    intro w
    induction w with
    | nil =>
      intro g hg
      have hf0 : f =ᵐ[volume.restrict (W \ K)] 0 :=
        (ae_restrict_iff' (hW.sdiff hK.isClosed).measurableSet).2
          (Eventually.of_forall fun x hx => hsupp x (hWU hx.1) hx.2)
      refine ⟨EventuallyEq.trans (EventuallyEq.symm
        (ae_mono (Measure.restrict_mono diff_subset le_rfl) hg)) hf0, ?_⟩
      have hg' := (ae_restrict_iff' hW.measurableSet).1 hg
      filter_upwards [ae_restrict_mem hU.measurableSet, ae_restrict_of_ae hg'] with x hxU hxg
      by_cases hxW : x ∈ W
      · rw [indicator_of_mem hxW]; exact hxg hxW
      · rw [indicator_of_not_mem hxW]; exact hsupp x hxU (fun h => hxW ⟨hKW h, hxU⟩)
    | cons v w ih =>
      rintro g ⟨h, hw, hd⟩
      obtain ⟨hh0, hwU⟩ := ih h hw
      have h0d : chartWeakDeriv (W \ K) v 0 0 :=
        ⟨(locallyIntegrable_const (0 : ℝ)).locallyIntegrableOn _,
         (locallyIntegrable_const (0 : ℝ)).locallyIntegrableOn _, fun _ _ => by simp⟩
      have hg0 : g =ᵐ[volume.restrict (W \ K)] 0 :=
        weakWordUnique_ae (W \ K) (hW.sdiff hK.isClosed) [v] h 0 g 0 hh0
          ⟨h, EventuallyEq.rfl, chartWeakDeriv_restrict_loc diff_subset hd⟩
          ⟨0, EventuallyEq.rfl, h0d⟩
      exact ⟨hg0, W.indicator h, hwU, chartWeakDeriv_extend hU hW₂ hK hKW hd hh0 hg0⟩
  have hjetU : HasChartWeakJet U m p f (fun ab => W.indicator (G ab)) := by
    intro ab hab
    refine ⟨(hword _ _ (hG ab hab).1).2, ?_⟩
    have hmem : Memℒp (W.indicator (G ab)) p (volume.restrict U) := by
      have h1 : Memℒp (W.indicator (G ab)) p volume :=
        (memℒp_indicator_iff_restrict hW.measurableSet).2 (hG ab hab).2
      exact h1.restrict U
    exact hmem
  refine ⟨⟨fun ab => W.indicator (G ab), hjetU⟩, ?_⟩
  unfold chartSobolevNorm chartSobolevENorm
  rw [weakJetNormAgreement_ae U hU m p f _ hjetU, weakJetNormAgreement_ae W hW m p f G hG]
  have hle : ∀ ab ∈ chartMultiIndices m,
      ∫⁻ x in U, (‖W.indicator (G ab) x‖₊ : ℝ≥0∞) ^ p.toReal ∂volume ≤
      ∫⁻ x in W, (‖G ab x‖₊ : ℝ≥0∞) ^ p.toReal ∂volume := by
    intro ab _
    have hppos : 0 < p.toReal := ENNReal.toReal_pos (lt_of_lt_of_le one_pos hp.1.le).ne' hp.2.ne
    have hfun : ∀ x, (‖W.indicator (G ab) x‖₊ : ℝ≥0∞) ^ p.toReal =
        W.indicator (fun y => (‖G ab y‖₊ : ℝ≥0∞) ^ p.toReal) x := by
      intro x
      by_cases hx : x ∈ W
      · simp [indicator_of_mem hx]
      · simp [indicator_of_not_mem hx, ENNReal.zero_rpow_of_pos hppos]
    simp_rw [hfun]
    rw [lintegral_indicator hW.measurableSet, Measure.restrict_restrict hW.measurableSet,
      Set.inter_eq_self_of_subset_left hWU]
  have hfin : (∑ ab ∈ chartMultiIndices m,
      ∫⁻ x in W, (‖G ab x‖₊ : ℝ≥0∞) ^ p.toReal ∂volume) ^ (1 / p.toReal) ≠ ⊤ := by
    refine ENNReal.rpow_ne_top_of_nonneg (by positivity) ?_
    refine (ENNReal.sum_lt_top.2 fun ab hab => ?_).ne
    rw [lintegral_nnnorm_rpow_eq _ hp]
    exact ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg (hG ab hab).2.eLpNorm_ne_top
  exact ENNReal.toReal_mono hfin (ENNReal.rpow_le_rpow (Finset.sum_le_sum hle) (by positivity))

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion
end
