import ImplicitAtlas.Specs.Full.EL.FloerGluingSurjDefectSplit
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue.SectionPreglue
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.IndexAdd.CommFormula
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtTail.Window
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence.FamilyOps
import ImplicitAtlas.Impl.Full.EL.FredholmDeterminant.Basic

/-!
# Pointwise a.e. neck formula for the preglued kernel defect

On the open box `U_neck = (-1/2, 3/2) × (-5/2, 5/2)` containing `gluingNeckBox = [0, 1] × [-2, 2]`,
any representative `η` of `stabilizedValue d.glued.op L₃ (d.preglueKernel e C₁.L C₂.L x)` satisfies
`gluingNeckTubeExpr d A η y = ((1/2) * deriv floerCut (y 1)) • tubeExpr₁ (reflectAt false (y + !₂[0, -L]))
  + (-(1/2) * deriv floerCut (-(y 1))) • tubeExpr₂ (y + !₂[0, L])`
almost everywhere, because the stabilization terms cancel on `|y 1| > 1`, `ξ₃ = 0` on `|y 1| < 1`,
and the axial `(0,1)`-projection of `ds ⊗ ξ` evaluated on `∂_s` is `(1/2) • ξ` independent of `J`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.SurjDefectDecay

open Set Filter Topology MeasureTheory Metric
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtTail
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open scoped Manifold ContDiff ENNReal

/-- Open box containing `gluingNeckBox = [0, 1] × [-2, 2]`. -/
def neckOpenBox : Set PlaneCoord :=
  Tube.box (-1 / 2) (3 / 2) (-5 / 2) (5 / 2)

theorem isOpen_neckOpenBox : IsOpen neckOpenBox :=
  Tube.isOpen_box _ _ _ _

theorem gluingNeckBox_subset_neckOpenBox : gluingNeckBox ⊆ neckOpenBox := by
  intro y hy
  have h1 := abs_le.1 hy.2.2
  exact ⟨⟨by linarith [hy.1], by linarith [hy.2.1]⟩, ⟨by linarith [h1.1], by linarith [h1.2]⟩⟩

/-! ### 1. Measure zero of horizontal lines `y 1 = c` -/

private theorem volume_line_eq_zero (c : ℝ) :
    volume {y : PlaneCoord | y 1 = c} = 0 := by
  let H : AffineSubspace ℝ PlaneCoord :=
    { carrier := {y : PlaneCoord | y 1 = c}
      smul_vsub_vadd_mem := fun r p₁ p₂ p₃ hp₁ hp₂ hp₃ => by
        show (r • (p₁ - p₂) + p₃) 1 = c
        simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        rw [hp₁, hp₂, hp₃]; ring }
  have hne : H ≠ ⊤ := by
    intro htop
    have hm : (!₂[(0 : ℝ), c + 1] : PlaneCoord) ∈ H := by rw [htop]; trivial
    have h1 : (!₂[(0 : ℝ), c + 1] : PlaneCoord) 1 = c := hm
    simp at h1
  exact Measure.addHaar_affineSubspace volume H hne

/-! ### 2. Weak-derivative helpers (translation, smooth axis multiplier, zero) -/

private theorem locallyIntegrableOn_continuous_mul {U : Set PlaneCoord} {a f : PlaneCoord → ℝ}
    (ha : Continuous a) (hf : LocallyIntegrableOn f U volume) :
    LocallyIntegrableOn (fun y => a y * f y) U volume := by
  intro x hx
  obtain ⟨s, hs, hint⟩ := hf x hx
  let t : Set PlaneCoord := {y | ‖a y‖ ≤ ‖a x‖ + 1}
  have ht : t ∈ 𝓝 x := ha.continuousAt.norm.eventually (Iic_mem_nhds (lt_add_one _))
  refine ⟨s ∩ t, Filter.inter_mem hs (nhdsWithin_le_nhds ht), ?_⟩
  have hmeas : MeasurableSet t := (isClosed_le ha.norm continuous_const).measurableSet
  have hbdd : ∀ᵐ y ∂volume.restrict (s ∩ t), ‖a y‖ ≤ ‖a x‖ + 1 :=
    ae_mono (Measure.restrict_mono inter_subset_right le_rfl)
      ((ae_restrict_mem hmeas).mono fun y hy => hy)
  exact (hint.mono_set inter_subset_left).bdd_mul' ha.aestronglyMeasurable hbdd

private theorem weakDeriv_congr_both {U : Set PlaneCoord} {v : PlaneCoord}
    {f f' g g' : PlaneCoord → ℝ}
    (hf : f =ᵐ[volume.restrict U] f') (hg : g =ᵐ[volume.restrict U] g')
    (h : chartWeakDeriv U v f g) : chartWeakDeriv U v f' g' := by
  have loc_congr : ∀ {a b : PlaneCoord → ℝ}, a =ᵐ[volume.restrict U] b →
      LocallyIntegrableOn a U volume → LocallyIntegrableOn b U volume := fun hab ha x hx => by
    obtain ⟨s, hs, hint⟩ := ha x hx
    exact ⟨s ∩ U, Filter.inter_mem hs self_mem_nhdsWithin,
      (hint.mono_set inter_subset_left).congr_fun_ae
        (ae_mono (Measure.restrict_mono inter_subset_right le_rfl) hab)⟩
  refine ⟨loc_congr hf h.1, loc_congr hg h.2.1, fun φ hφ => ?_⟩
  have e1 : (∫ y in U, f' y * fderiv ℝ φ y v) = ∫ y in U, f y * fderiv ℝ φ y v :=
    integral_congr_ae (hf.mono fun y hy => by dsimp only; rw [hy])
  have e2 : (∫ y in U, g' y * φ y) = ∫ y in U, g y * φ y :=
    integral_congr_ae (hg.mono fun y hy => by dsimp only; rw [hy])
  rw [e1, e2]
  exact h.2.2 φ hφ

private theorem weakDeriv_zero {U : Set PlaneCoord} (v : PlaneCoord) :
    chartWeakDeriv U v (fun _ => 0) (fun _ => 0) :=
  ⟨locallyIntegrableOn_zero, locallyIntegrableOn_zero, fun _ _ => by simp⟩

private theorem weakDeriv_mul_smooth_axis {U : Set PlaneCoord} (hU : IsOpen U) {d : Fin 2}
    {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) {f g : PlaneCoord → ℝ}
    (hfg : chartWeakDeriv U (planeDir d) f g) :
    chartWeakDeriv U (planeDir d) (fun y => a (y 1) * f y)
      (fun y => a (y 1) * g y + (if d = 1 then deriv a (y 1) * f y else 0)) := by
  have ha_pl : ContDiff ℝ ∞ (fun y : PlaneCoord => a (y 1)) :=
    ha.comp (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff
  have hda_c : Continuous (fun y : PlaneCoord => deriv a (y 1)) :=
    ((ha.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤) :
      (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))).continuous_deriv le_rfl).comp
      (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
  have hfd : ∀ y : PlaneCoord, fderiv ℝ (fun z : PlaneCoord => a (z 1)) y (planeDir d) =
      if d = 1 then deriv a (y 1) else 0 := by
    intro y
    have h1 : HasDerivAt a (deriv a (y 1)) (y 1) :=
      (ha.differentiable (by simp) (y 1)).hasDerivAt
    have h2 : HasFDerivAt (fun z : PlaneCoord => a (z 1))
        ((deriv a (y 1)) • (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ)) y := by
      have hc := h1.hasFDerivAt.comp y (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).hasFDerivAt
      convert hc using 1
      ext v; simp [mul_comm]
    rw [h2.fderiv]
    fin_cases d <;> simp [planeDir, EuclideanSpace.single_apply]
  have hloc1 : LocallyIntegrableOn (fun y => a (y 1) * f y) U volume :=
    locallyIntegrableOn_continuous_mul ha_pl.continuous hfg.1
  have hloc_da : LocallyIntegrableOn (fun y => (if d = 1 then deriv a (y 1) else 0) * f y) U volume := by
    split_ifs
    · exact locallyIntegrableOn_continuous_mul hda_c hfg.1
    · simp only [zero_mul]; exact locallyIntegrableOn_zero
  have hloc2 : LocallyIntegrableOn
      (fun y => a (y 1) * g y + (if d = 1 then deriv a (y 1) * f y else 0)) U volume := by
    refine (locallyIntegrableOn_continuous_mul ha_pl.continuous hfg.2.1).add ?_
    split_ifs
    · exact locallyIntegrableOn_continuous_mul hda_c hfg.1
    · exact locallyIntegrableOn_zero
  refine ⟨hloc1, hloc2, fun φ hφ => ?_⟩
  have haφ : IsChartTestFunction U (fun y => a (y 1) * φ y) :=
    ⟨fun m => (ha_pl.of_le (by exact_mod_cast (le_top : (m : ℕ∞) ≤ ⊤) :
        (m : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))).mul (hφ.1 m),
      hφ.2.1.mul_left, (tsupport_mul_subset_right (f := fun y => a (y 1)) (g := φ)).trans hφ.2.2⟩
  have hfderiv : ∀ y, fderiv ℝ (fun z => a (z 1) * φ z) y (planeDir d) =
      a (y 1) * fderiv ℝ φ y (planeDir d) +
      (if d = 1 then deriv a (y 1) else 0) * φ y := by
    intro y
    have hda' : HasFDerivAt (fun z : PlaneCoord => a (z 1))
        (fderiv ℝ (fun z : PlaneCoord => a (z 1)) y) y :=
      (ha_pl.differentiable (by simp) y).hasFDerivAt
    have hdφ' : HasFDerivAt φ (fderiv ℝ φ y) y := ((hφ.1 1).differentiable le_rfl y).hasFDerivAt
    have hmul := congrArg (fun L => L (planeDir d)) (hda'.mul hdφ').fderiv
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
      hfd y] at hmul
    linarith
  have hstep := hfg.2.2 (fun y => a (y 1) * φ y) haφ
  have hφ1 : ContDiff ℝ 1 φ := hφ.1 1
  have hdφc : Continuous (fun y => fderiv ℝ φ y (planeDir d)) :=
    (hφ1.continuous_fderiv le_rfl).clm_apply continuous_const
  have hd0 : ∀ y, y ∉ tsupport φ → fderiv ℝ φ y (planeDir d) = 0 := by
    intro y hy
    have : fderiv ℝ φ y = 0 := by by_contra hne; exact hy (support_fderiv_subset ℝ hne)
    rw [this]; rfl
  have h0 : ∀ y, y ∉ tsupport φ → φ y = 0 := fun y hy => image_eq_zero_of_nmem_tsupport hy
  have i1 : IntegrableOn (fun y => (a (y 1) * f y) * fderiv ℝ φ y (planeDir d)) U volume :=
    Seminorm.integrableOn_mul_test hU hloc1 hdφc hφ.2.1 hφ.2.2 hd0
  have i2 : IntegrableOn (fun y => ((if d = 1 then deriv a (y 1) else 0) * f y) * φ y) U volume :=
    Seminorm.integrableOn_mul_test hU hloc_da hφ1.continuous hφ.2.1 hφ.2.2 h0
  have i3 : IntegrableOn (fun y => (a (y 1) * g y) * φ y) U volume :=
    Seminorm.integrableOn_mul_test hU
      (locallyIntegrableOn_continuous_mul ha_pl.continuous hfg.2.1) hφ1.continuous hφ.2.1 hφ.2.2 h0
  have hlhs : (∫ y in U, f y * fderiv ℝ (fun z => a (z 1) * φ z) y (planeDir d)) =
      (∫ y in U, (a (y 1) * f y) * fderiv ℝ φ y (planeDir d)) +
      (∫ y in U, ((if d = 1 then deriv a (y 1) else 0) * f y) * φ y) := by
    rw [← integral_add i1 i2]
    refine setIntegral_congr_fun hU.measurableSet fun y _ => ?_
    rw [hfderiv y]; ring
  have hrhs : (∫ y in U, g y * (a (y 1) * φ y)) = ∫ y in U, (a (y 1) * g y) * φ y :=
    setIntegral_congr_fun hU.measurableSet fun y _ => by ring
  rw [hlhs, hrhs] at hstep
  have hadd : (∫ y in U, (a (y 1) * g y + (if d = 1 then deriv a (y 1) * f y else 0)) * φ y) =
      (∫ y in U, (a (y 1) * g y) * φ y) +
      (∫ y in U, ((if d = 1 then deriv a (y 1) else 0) * f y) * φ y) := by
    rw [← integral_add i3 i2]
    refine setIntegral_congr_fun hU.measurableSet fun y _ => ?_
    split_ifs <;> ring
  rw [hadd]
  linarith

private theorem weakDeriv_translate {U : Set PlaneCoord} (hU : IsOpen U) (c : PlaneCoord)
    {v : PlaneCoord} {f g : PlaneCoord → ℝ}
    (h : chartWeakDeriv ((fun y => y + c) '' U) v f g) :
    chartWeakDeriv U v (fun y => f (y + c)) (fun y => g (y + c)) := by
  have hV : IsOpen ((fun y => y + c) '' U) :=
    (Homeomorph.addRight c).isOpenMap U hU
  have hloc : ∀ {h' : PlaneCoord → ℝ}, LocallyIntegrableOn h' ((fun y => y + c) '' U) volume →
      LocallyIntegrableOn (fun y => h' (y + c)) U volume := by
    intro h' hh' x hx
    obtain ⟨s, hs, hint⟩ := hh' (x + c) ⟨x, hx, rfl⟩
    have hs' : s ∈ 𝓝 (x + c) := by rwa [hV.nhdsWithin_eq ⟨x, hx, rfl⟩] at hs
    obtain ⟨r, hr, hbr⟩ := Metric.mem_nhds_iff.1 hs'
    refine ⟨ball x r, nhdsWithin_le_nhds (ball_mem_nhds x hr), ?_⟩
    have hpre : (fun y : PlaneCoord => y + c) ⁻¹' ball (x + c) r = ball x r := by
      ext y; simp [mem_ball, dist_eq_norm]
    have hres : MeasurePreserving (fun y : PlaneCoord => y + c)
        (volume.restrict (ball x r)) (volume.restrict (ball (x + c) r)) := by
      have h0 := (measurePreserving_add_right volume c).restrict_preimage
        (isOpen_ball : IsOpen (ball (x + c) r)).measurableSet
      rwa [hpre] at h0
    exact (hres.integrable_comp_emb (measurableEmbedding_addRight c)).2 (hint.mono_set hbr)
  refine ⟨hloc h.1, hloc h.2.1, fun φ hφ => ?_⟩
  let ψ : PlaneCoord → ℝ := fun z => φ (z - c)
  have hts : tsupport ψ = (fun y => y + c) '' tsupport φ := by
    have hsupp : Function.support ψ = (fun y => y + c) '' Function.support φ := by
      ext z
      simp only [Function.mem_support, mem_image, ψ]
      constructor
      · intro hz; exact ⟨z - c, hz, sub_add_cancel z c⟩
      · rintro ⟨y, hy, rfl⟩; simpa using hy
    have hcl := (Homeomorph.addRight c).image_closure (Function.support φ)
    rw [tsupport, hsupp]
    exact hcl.symm
  have hψ : IsChartTestFunction ((fun y => y + c) '' U) ψ :=
    ⟨fun m => (hφ.1 m).comp (contDiff_id.sub contDiff_const),
      by rw [HasCompactSupport, hts]; exact hφ.2.1.image (continuous_id.add continuous_const),
      hts ▸ image_mono hφ.2.2⟩
  have hstep := h.2.2 ψ hψ
  have hfd : ∀ y : PlaneCoord, fderiv ℝ ψ (y + c) v = fderiv ℝ φ y v := by
    intro y
    have h1 : HasFDerivAt φ (fderiv ℝ φ y) (y + c - c) := by
      simpa using ((hφ.1 1).differentiable le_rfl y).hasFDerivAt
    have h2 : HasFDerivAt (fun z : PlaneCoord => z - c) (ContinuousLinearMap.id ℝ PlaneCoord) (y + c) :=
      (hasFDerivAt_id (y + c)).sub_const c
    have hc := h1.comp (y + c) h2
    change fderiv ℝ (φ ∘ fun z : PlaneCoord => z - c) (y + c) v = fderiv ℝ φ y v
    rw [hc.fderiv]
    simp
  have hpreU : (fun y : PlaneCoord => y + c) ⁻¹' ((fun y => y + c) '' U) = U :=
    preimage_image_eq U (add_left_injective c)
  have hmp : MeasurePreserving (fun y : PlaneCoord => y + c)
      (volume.restrict U) (volume.restrict ((fun y => y + c) '' U)) := by
    have h0 := (measurePreserving_add_right volume c).restrict_preimage hV.measurableSet
    rwa [hpreU] at h0
  have e1 : (∫ z in (fun y => y + c) '' U, f z * fderiv ℝ ψ z v) =
      ∫ y in U, f (y + c) * fderiv ℝ φ y v := by
    rw [← hmp.integral_comp (measurableEmbedding_addRight c) (fun z => f z * fderiv ℝ ψ z v)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp [hfd y]
  have e2 : (∫ z in (fun y => y + c) '' U, g z * ψ z) = ∫ y in U, g (y + c) * φ y := by
    rw [← hmp.integral_comp (measurableEmbedding_addRight c) (fun z => g z * ψ z)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp [ψ]
  rw [e1, e2] at hstep
  exact hstep

/-! ### 3. Koszul connection agreement under axial shift -/

private theorem lc_eq_of_J_eq_shift
    {T : FloerTarget} {p₁ q₁ p₂ q₂ : FloerEnd T} {k₁ k₂ : ℕ} {δ₁ δ₂ : ℝ}
    {P₁ : FloerCylinderPath T p₁ q₁} {hP₁ : P₁.admissible k₁ δ₁} {u₁ : FloerCylinderMap T p₁ q₁}
    {P₂ : FloerCylinderPath T p₂ q₂} {hP₂ : P₂.admissible k₂ δ₂} {u₂ : FloerCylinderMap T p₂ q₂}
    (C₁ : FloerConnectionData ⟨T, p₁, q₁, P₁, u₁, k₁, δ₁, hP₁⟩)
    (C₂ : FloerConnectionData ⟨T, p₂, q₂, P₂, u₂, k₂, δ₂, hP₂⟩)
    (s₁ s₂ : ℝ) (hJ : P₁.J s₁ = P₂.J s₂)
    (a : T.M) (y : T.E) (hy : y ∈ (extChartAt T.I a).target) :
    C₁.lc s₁ a y = C₂.lc s₂ a y := by
  let F₁ : FloerCylinderInput := ⟨T, p₁, q₁, P₁, u₁, k₁, δ₁, hP₁⟩
  let F₂ : FloerCylinderInput := ⟨T, p₂, q₂, P₂, u₂, k₂, δ₂, hP₂⟩
  have hmet : ∀ z v w, F₁.metricAt s₁ a z v w = F₂.metricAt s₂ a z v w := fun z v w => by
    unfold FloerCylinderInput.metricAt FloerCylinderInput.floerMetric
    dsimp only [F₁, F₂]
    rw [hJ]; rfl
  have hpos : ∀ v : F₁.target.E, v ≠ 0 → 0 < F₁.metricAt s₁ a y v v := by
    intro v hv
    refine F₁.floerMetric_pos s₁ _ _ ?_
    intro h0
    letI := F₁.target.σ.manifold
    have hinv := FloerConnectionSection.Connection.toCoords_fromCoords F₁ a hy v
    have hzero : F₁.toCoords a ((F₁.localChart a).symm y) (F₁.fromCoords a y v) = 0 := by
      rw [h0, map_zero]
    exact hv (hinv.symm.trans hzero)
  have hsym1 : ∀ v w, F₁.metricAt s₁ a y v w = F₁.metricAt s₁ a y w v :=
    fun v w => F₁.floerMetric_symm s₁ _ _ _
  have koszul1 : ∀ (u v w : F₁.target.E),
      2 * F₁.metricAt s₁ a y (C₁.lc s₁ a y u v) w =
        fderiv ℝ (fun z => F₁.metricAt s₁ a z v w) y u +
        fderiv ℝ (fun z => F₁.metricAt s₁ a z w u) y v -
        fderiv ℝ (fun z => F₁.metricAt s₁ a z u v) y w := by
    intro u v w
    have m1 := C₁.metric s₁ a y hy u v w
    have m2 := C₁.metric s₁ a y hy v w u
    have m3 := C₁.metric s₁ a y hy w u v
    have s1 := C₁.symmetric s₁ a y hy u v
    have s2 := C₁.symmetric s₁ a y hy v w
    have s3 := C₁.symmetric s₁ a y hy w u
    rw [← s1] at m2; rw [← s2] at m3; rw [← s3] at m1
    linarith [hsym1 w (C₁.lc s₁ a y u v), hsym1 v (C₁.lc s₁ a y w u), hsym1 (C₁.lc s₁ a y v w) u]
  have koszul2 : ∀ (u v w : F₁.target.E),
      2 * F₁.metricAt s₁ a y (C₂.lc s₂ a y u v) w =
        fderiv ℝ (fun z => F₁.metricAt s₁ a z v w) y u +
        fderiv ℝ (fun z => F₁.metricAt s₁ a z w u) y v -
        fderiv ℝ (fun z => F₁.metricAt s₁ a z u v) y w := by
    intro u v w
    have m1 := C₂.metric s₂ a y hy u v w
    have m2 := C₂.metric s₂ a y hy v w u
    have m3 := C₂.metric s₂ a y hy w u v
    have s1 := C₂.symmetric s₂ a y hy u v
    have s2 := C₂.symmetric s₂ a y hy v w
    have s3 := C₂.symmetric s₂ a y hy w u
    have he1 : (fun z => F₂.metricAt s₂ a z v w) = (fun z => F₁.metricAt s₁ a z v w) :=
      funext fun z => (hmet z v w).symm
    have he2 : (fun z => F₂.metricAt s₂ a z w u) = (fun z => F₁.metricAt s₁ a z w u) :=
      funext fun z => (hmet z w u).symm
    have he3 : (fun z => F₂.metricAt s₂ a z u v) = (fun z => F₁.metricAt s₁ a z u v) :=
      funext fun z => (hmet z u v).symm
    rw [he1, ← hmet, ← hmet] at m1
    rw [he2, ← hmet, ← hmet] at m2
    rw [he3, ← hmet, ← hmet] at m3
    rw [← s1] at m2; rw [← s2] at m3; rw [← s3] at m1
    linarith [hsym1 w (C₂.lc s₂ a y u v), hsym1 v (C₂.lc s₂ a y w u), hsym1 (C₂.lc s₂ a y v w) u]
  ext u v
  by_contra hne
  set d := C₁.lc s₁ a y u v - C₂.lc s₂ a y u v
  have hd : d ≠ 0 := sub_ne_zero.mpr hne
  have hzero : F₁.metricAt s₁ a y d d = 0 := by
    have h1 : F₁.metricAt s₁ a y (C₁.lc s₁ a y u v) d = F₁.metricAt s₁ a y (C₂.lc s₂ a y u v) d := by
      linarith [koszul1 u v d, koszul2 u v d]
    have hlin : F₁.metricAt s₁ a y (C₁.lc s₁ a y u v - C₂.lc s₂ a y u v) d =
        F₁.metricAt s₁ a y (C₁.lc s₁ a y u v) d - F₁.metricAt s₁ a y (C₂.lc s₂ a y u v) d := by
      unfold FloerCylinderInput.metricAt FloerCylinderInput.floerMetric
      simp only [map_sub, LinearMap.sub_apply, ContinuousLinearMap.sub_apply]
    change F₁.metricAt s₁ a y (C₁.lc s₁ a y u v - C₂.lc s₂ a y u v) d = 0
    rw [hlin, h1, sub_self]
  linarith [hpos d hd]

private theorem pv_agree_shift
    {T : FloerTarget} {k : ℕ} {δ : ℝ} {p₁ q₁ p₂ q₂ : FloerEnd T}
    {P₁ : FloerCylinderPath T p₁ q₁} {hP₁ : P₁.admissible k δ} {u₁ : FloerCylinderMap T p₁ q₁}
    {P₂ : FloerCylinderPath T p₂ q₂} {hP₂ : P₂.admissible k δ} {u₂ : FloerCylinderMap T p₂ q₂}
    (C₁ : FloerConnectionData ⟨T, p₁, q₁, P₁, u₁, k, δ, hP₁⟩)
    (C₂ : FloerConnectionData ⟨T, p₂, q₂, P₂, u₂, k, δ, hP₂⟩)
    (shift : ℝ) (y : PlaneCoord)
    (hH : P₁.H (y 1) = P₂.H (y 1 + shift))
    (hJ : P₁.J (y 1) = P₂.J (y 1 + shift))
    (hu : u₁.outward true y = u₂.outward true (y + !₂[0, shift]))
    (base : T.M) (hy_src : u₁.outward true y ∈ (extChartAt T.I base).source)
    (ξ0 : T.E) (U0 V0 : (ℝ × ℝ) →L[ℝ] T.E) (v : ℝ × ℝ) :
    floerPrincipalValue C₁ .trajectory base (floerTS y) ξ0 U0 V0 v =
      floerPrincipalValue C₂ .trajectory base (floerTS (y + !₂[0, shift])) ξ0 U0 V0 v := by
  letI := T.σ.manifold
  letI := T.σ.finite
  let X₁ : FloerCylinderInput := ⟨T, p₁, q₁, P₁, u₁, k, δ, hP₁⟩
  let X₂ : FloerCylinderInput := ⟨T, p₂, q₂, P₂, u₂, k, δ, hP₂⟩
  have hts0 : (y + !₂[0, shift]) 0 = y 0 := by simp
  have hts1 : (y + !₂[0, shift]) 1 = y 1 + shift := by simp
  have hy_tgt : X₁.localMap base (floerTS y) ∈ (extChartAt T.I base).target :=
    (extChartAt T.I base).map_source hy_src
  have hloc_eq : X₁.localMap base (floerTS y) = X₂.localMap base (floerTS (y + !₂[0, shift])) := by
    show extChartAt T.I base (u₁.outward true y) =
      extChartAt T.I base (u₂.outward true (y + !₂[0, shift]))
    rw [hu]
  have hcx_eq : X₁.complexAt (y 1) base = X₂.complexAt (y 1 + shift) base := by
    funext w; ext u
    unfold FloerCylinderInput.complexAt
    dsimp only [X₁, X₂]
    rw [hJ]; rfl
  have hfld_eq : X₁.fieldAt (floerTS y) base = X₂.fieldAt (floerTS (y + !₂[0, shift])) base := by
    funext w
    unfold FloerCylinderInput.fieldAt
    have e0 : (floerTS (y + !₂[0, shift])).1 = (floerTS y).1 := hts0
    have e1 : (floerTS (y + !₂[0, shift])).2 = y 1 + shift := hts1
    have e2 : (floerTS y).2 = y 1 := rfl
    dsimp only [X₁, X₂]
    rw [e0, e1, e2, hH]; rfl
  have hlc_eq : C₁.lc (y 1) base (X₁.localMap base (floerTS y)) =
      C₂.lc (y 1 + shift) base (X₁.localMap base (floerTS y)) :=
    lc_eq_of_J_eq_shift C₁ C₂ (y 1) (y 1 + shift) hJ base _ hy_tgt
  have hcor_eq : C₁.corrected (y 1) base (X₁.localMap base (floerTS y)) =
      C₂.corrected (y 1 + shift) base (X₁.localMap base (floerTS y)) := by
    unfold FloerConnectionData.corrected
    dsimp only
    rw [hcx_eq, hlc_eq]
  have htor_eq : C₁.torsion (y 1) base (X₁.localMap base (floerTS y)) =
      C₂.torsion (y 1 + shift) base (X₁.localMap base (floerTS y)) := by
    unfold FloerConnectionData.torsion
    rw [hcor_eq]
  have e1 : (floerTS (y + !₂[0, shift])).2 = y 1 + shift := hts1
  have e2 : (floerTS y).2 = y 1 := rfl
  unfold floerPrincipalValue floerPrincipalTensor
  rw [e1, e2]
  dsimp only [X₁, X₂] at hloc_eq hcx_eq hfld_eq hlc_eq hcor_eq htor_eq ⊢
  rw [← hloc_eq, hcx_eq, hfld_eq, hcor_eq, htor_eq]

private theorem principalValue_smul_add_snd {F : FloerCylinderInput} (C : FloerConnectionData F)
    (a : F.target.M) (z : ℝ × ℝ) (c : ℝ) (ξ : F.target.E)
    (D dD L₁ : (ℝ × ℝ) →L[ℝ] F.target.E) (v : ℝ × ℝ) :
    floerPrincipalValue C .trajectory a z (c • ξ) D (c • dD + L₁) v =
      c • floerPrincipalValue C .trajectory a z ξ D dD v +
      cylinderProject (F.complexAt z.2 a (F.localMap a z)) L₁ v := by
  have hten : ∀ w, floerPrincipalTensor C .trajectory a z (F.localMap a z)
      (c • ξ) D (c • dD + L₁) w =
      c • floerPrincipalTensor C .trajectory a z (F.localMap a z) ξ D dD w + L₁ w := by
    intro w
    simp only [floerPrincipalTensor_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, map_add, _root_.map_smul, smul_add]
    rw [smul_comm w.1 c, smul_comm FloerHamiltonianConvention.trajectory.coeff c]
    module
  unfold floerPrincipalValue cylinderProject
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply, hten, map_add, _root_.map_smul, smul_add]
  module

private theorem principalValue_zero {F : FloerCylinderInput} (C : FloerConnectionData F)
    (a : F.target.M) (z : ℝ × ℝ) (D : (ℝ × ℝ) →L[ℝ] F.target.E) (v : ℝ × ℝ) :
    floerPrincipalValue C .trajectory a z 0 D 0 v = 0 := by
  have h := principalValue_smul_add_snd C a z 0 0 D 0 0 v
  simp only [zero_smul, add_zero] at h
  rw [h]
  unfold cylinderProject
  simp

/-! ### 4. Local a.e. Leibniz formula on `|y 1| < 1`, `1 < y 1`, and `y 1 < -1` -/

/-- On an open set `S` where `ξ =ᵐ 0`, any weak image `η` satisfies `η y (planeDir 1) = 0` a.e. -/
private theorem weakEquation_zero_on_open {X : FloerCylinderInput} (C : FloerConnectionData X)
    {ξ : FloerAlong X} {η : FloerForms X} (hw : FloerWeakEquation C .trajectory ξ η)
    {S : Set PlaneCoord} (hS : IsOpen S) (hξ0 : ξ =ᵐ[volume.restrict S] 0) :
    ∀ᵐ y ∂(volume.restrict S), η y (planeDir 1) = 0 := by
  letI := X.target.σ.manifold
  letI := X.target.σ.finite
  classical
  let c0 : FloerNormChoice X := Classical.choice (Norm.floerNormChoice_nonempty X)
  have h0cov : (0 : PlaneCoord) ∈ ⋃ j : Fin c0.m, (c0.patch j).region :=
    c0.covers (show (0 : PlaneCoord) ∈ {y : PlaneCoord | 0 ≤ y 0 ∧ y 0 ≤ 1 ∧ |y 1| ≤ c0.cut} from
      ⟨le_rfl, zero_le_one, by simp [c0.zero_le_cut]⟩)
  let j0 : Fin c0.m := Classical.choose (mem_iUnion.1 h0cov)
  let edim := (c0.patch j0).dim
  let ef := (c0.patch j0).frame
  have hloc : ∀ z ∈ S, ∃ r > 0, ball z r ⊆ S ∧
      ∀ᵐ y ∂(volume.restrict (ball z r)), η y (planeDir 1) = 0 := by
    intro z hz
    have hsrc_open : IsOpen {y : PlaneCoord | X.liftMap y ∈ (extChartAt X.target.I (X.liftMap z)).source} :=
      (isOpen_extChartAt_source (I := X.target.I) (X.liftMap z)).preimage (Norm.continuous_liftMap X)
    have hO : IsOpen ({y : PlaneCoord | X.liftMap y ∈ (extChartAt X.target.I (X.liftMap z)).source} ∩ S) :=
      hsrc_open.inter hS
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hO z ⟨mem_extChartAt_source (I := X.target.I) _, hz⟩
    refine ⟨r / 2, half_pos hr, (ball_subset_ball (by linarith)).trans (hsub.trans inter_subset_right), ?_⟩
    have hbr : ∀ w ∈ closedBall z (r / 2),
        X.liftMap w ∈ (extChartAt X.target.I (X.liftMap z)).source ∧ w ∈ S :=
      fun w hw => hsub (closedBall_subset_ball (by linarith) hw)
    let P : FloerPatch X :=
      ⟨X.liftMap z, edim, ef, ball z (r / 2), isOpen_ball,
        (isCompact_closedBall z (r / 2)).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall,
        fun w hw => (hbr w (closure_ball_subset_closedBall hw)).1⟩
    obtain ⟨U, _, hU⟩ := (hw P).1
    have hball_sub : ball z (r / 2) ⊆ S :=
      fun w hw => (hbr w (ball_subset_closedBall hw)).2
    have hξ0_ball : ξ =ᵐ[volume.restrict (ball z (r / 2))] 0 :=
      ae_restrict_of_ae_restrict_of_subset hball_sub hξ0
    have hj : P.IsFirstJet ξ U (fun _ _ => 0) := by
      refine ⟨hU.1, fun d i => ?_⟩
      refine weakDeriv_congr_both ?_ (ae_of_all _ fun _ => by simp) (weakDeriv_zero (planeDir d))
      filter_upwards [hξ0_ball] with y hy
      show (0 : ℝ) = ef (X.toCoords (X.liftMap z) (X.liftMap y) (ξ y)) i
      rw [hy]; simp
    have hfd := (hw P).2 U (fun _ _ => 0) hj
    filter_upwards [hfd, hξ0_ball, ae_restrict_mem isOpen_ball.measurableSet] with y hy hξy hyb
    have hysrc := (hbr y (ball_subset_closedBall hyb)).1
    have hto : X.toCoords (X.liftMap z) (X.liftMap y) (η y (planeDir 1)) = 0 := by
      rw [hy (planeDir 1)]
      have hvc : P.vCoord ξ y = 0 := by simp [FloerPatch.vCoord, hξy]
      have hcol : FloerColumns.atPoint (F := X) (fun _ _ => 0) y = 0 :=
        ContinuousLinearMap.ext fun w => by simp [FloerColumns.atPoint]
      rw [hvc, hcol, principalValue_zero]
    have hinj := FloerConnectionSection.Connection.fromCoords_toCoords X (X.liftMap z) hysrc.1 (η y (planeDir 1))
    change (mfderiv X.target.I 𝓘(ℝ, X.target.E) (X.localChart (X.liftMap z)) (X.liftMap y))
      (η y (planeDir 1)) = 0 at hto
    rw [hto, map_zero] at hinj
    exact hinj.symm
  -- Upgrade from local balls to `S` via second countability
  haveI : SecondCountableTopology PlaneCoord :=
    (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.isInducing.secondCountableTopology
  have hcov : S = ⋃ z : {z // z ∈ S}, ball z.1 (Classical.choose (hloc z.1 z.2)) := by
    ext y
    simp only [mem_iUnion, Subtype.exists]
    constructor
    · intro hy
      exact ⟨y, hy, mem_ball_self (Classical.choose_spec (hloc y hy)).1⟩
    · rintro ⟨z, hz, hy⟩
      exact (Classical.choose_spec (hloc z hz)).2.1 hy
  obtain ⟨t, ht_count, ht_cov⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun z : {z // z ∈ S} => ball z.1 (Classical.choose (hloc z.1 z.2)))
    (fun _ => isOpen_ball)
  rw [← hcov] at ht_cov
  rw [← ht_cov]
  rw [ae_restrict_biUnion_iff _ ht_count]
  intro z _
  exact (Classical.choose_spec (hloc z.1 z.2)).2.2

set_option maxHeartbeats 400000 in
/-- Local a.e. Leibniz formula for `a(y 1) • ξ₂(y + !₂[0, shift])` evaluated at `planeDir 1`. -/
private theorem weakEquation_shift_mul_axis
    {T : FloerTarget} {k : ℕ} {δ : ℝ} {p₁ q₁ p₂ q₂ : FloerEnd T}
    {P₁ : FloerCylinderPath T p₁ q₁} {hP₁ : P₁.admissible k δ} {u₁ : FloerCylinderMap T p₁ q₁}
    {P₂ : FloerCylinderPath T p₂ q₂} {hP₂ : P₂.admissible k δ} {u₂ : FloerCylinderMap T p₂ q₂}
    (C₁ : FloerConnectionData ⟨T, p₁, q₁, P₁, u₁, k, δ, hP₁⟩)
    (C₂ : FloerConnectionData ⟨T, p₂, q₂, P₂, u₂, k, δ, hP₂⟩)
    (shift : ℝ) (a : ℝ → ℝ) (ha : ContDiff ℝ ∞ a)
    {S : Set PlaneCoord} (hS : IsOpen S)
    (hH : ∀ y ∈ S, P₁.H (y 1) = P₂.H (y 1 + shift))
    (hJ : ∀ y ∈ S, P₁.J (y 1) = P₂.J (y 1 + shift))
    (hu : ∀ y ∈ S, u₁.outward true y = u₂.outward true (y + !₂[0, shift]))
    {ξ₁ ξ₂ : PlaneCoord → T.E} {η₁ η₂ : PlaneCoord → (PlaneCoord →L[ℝ] T.E)}
    (hw₁ : FloerWeakEquation C₁ .trajectory ξ₁ η₁)
    (hw₂ : FloerWeakEquation C₂ .trajectory ξ₂ η₂)
    (hξ_eq : ξ₁ =ᵐ[volume.restrict S] fun y => a (y 1) • ξ₂ (y + !₂[0, shift])) :
    ∀ᵐ y ∂(volume.restrict S),
      η₁ y (planeDir 1) =
        a (y 1) • η₂ (y + !₂[0, shift]) (planeDir 1) +
        ((1 / 2 : ℝ) * deriv a (y 1)) • ξ₂ (y + !₂[0, shift]) := by
  letI := T.σ.manifold
  letI := T.σ.finite
  let X₁ : FloerCylinderInput := ⟨T, p₁, q₁, P₁, u₁, k, δ, hP₁⟩
  let X₂ : FloerCylinderInput := ⟨T, p₂, q₂, P₂, u₂, k, δ, hP₂⟩
  let c : PlaneCoord := !₂[0, shift]
  classical
  let c0 : FloerNormChoice X₁ := Classical.choice (Norm.floerNormChoice_nonempty X₁)
  have h0cov : (0 : PlaneCoord) ∈ ⋃ j : Fin c0.m, (c0.patch j).region :=
    c0.covers (show (0 : PlaneCoord) ∈ {y : PlaneCoord | 0 ≤ y 0 ∧ y 0 ≤ 1 ∧ |y 1| ≤ c0.cut} from
      ⟨le_rfl, zero_le_one, by simp [c0.zero_le_cut]⟩)
  let j0 : Fin c0.m := Classical.choose (mem_iUnion.1 h0cov)
  let edim := (c0.patch j0).dim
  let ef := (c0.patch j0).frame
  have hloc : ∀ z ∈ S, ∃ r > 0, ball z r ⊆ S ∧
      ∀ᵐ y ∂(volume.restrict (ball z r)),
        η₁ y (planeDir 1) =
          a (y 1) • η₂ (y + c) (planeDir 1) +
          ((1 / 2 : ℝ) * deriv a (y 1)) • ξ₂ (y + c) := by
    intro z hz
    have hsrc_open : IsOpen {y : PlaneCoord | X₁.liftMap y ∈ (extChartAt T.I (X₁.liftMap z)).source} :=
      (isOpen_extChartAt_source (I := T.I) (X₁.liftMap z)).preimage (Norm.continuous_liftMap X₁)
    have hO : IsOpen ({y : PlaneCoord | X₁.liftMap y ∈ (extChartAt T.I (X₁.liftMap z)).source} ∩ S) :=
      hsrc_open.inter hS
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hO z ⟨mem_extChartAt_source (I := T.I) _, hz⟩
    refine ⟨r / 2, half_pos hr, (ball_subset_ball (by linarith)).trans (hsub.trans inter_subset_right), ?_⟩
    have hbr : ∀ w ∈ closedBall z (r / 2),
        X₁.liftMap w ∈ (extChartAt T.I (X₁.liftMap z)).source ∧ w ∈ S :=
      fun w hw => hsub (closedBall_subset_ball (by linarith) hw)
    let P_1 : FloerPatch X₁ :=
      ⟨X₁.liftMap z, edim, ef, ball z (r / 2), isOpen_ball,
        (isCompact_closedBall z (r / 2)).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall,
        fun w hw => (hbr w (closure_ball_subset_closedBall hw)).1⟩
    have himg_ball : (fun y => y + c) '' ball z (r / 2) = ball (z + c) (r / 2) := by
      ext w; simp only [mem_image, mem_ball, dist_eq_norm]
      constructor
      · rintro ⟨y, hy, rfl⟩; simpa using hy
      · intro hw
        refine ⟨w - c, ?_, sub_add_cancel w c⟩
        have hsub_eq : w - c - z = w - (z + c) := by abel
        rwa [hsub_eq]
    let P_2 : FloerPatch X₂ :=
      ⟨X₁.liftMap z, edim, ef, ball (z + c) (r / 2), isOpen_ball,
        (isCompact_closedBall (z + c) (r / 2)).of_isClosed_subset isClosed_closure
          closure_ball_subset_closedBall,
        fun w hw => by
          have hw' : w - c ∈ closedBall z (r / 2) := by
            have := closure_ball_subset_closedBall hw
            simp only [mem_closedBall, dist_eq_norm] at this ⊢
            have hsub_eq : w - c - z = w - (z + c) := by abel
            rwa [hsub_eq]
          have h1 := hbr (w - c) hw'
          have heq := hu (w - c) h1.2
          have hwc : w - c + c = w := sub_add_cancel w c
          change u₂.outward true w ∈ (extChartAt T.I (X₁.liftMap z)).source
          rw [← hwc, ← heq]
          exact h1.1⟩
    obtain ⟨U₂, V₂, hj₂⟩ := (hw₂ P_2).1
    let U₁ : FloerColumns X₁ := fun d y => U₂ d (y + c)
    let V₁ : FloerColumns X₁ := fun d y =>
      a (y 1) • V₂ d (y + c) +
        if d = 1 then deriv a (y 1) • P_1.vCoord (fun w => ξ₂ (w + c)) y else 0
    have hball_sub : ball z (r / 2) ⊆ S :=
      fun w hw => (hbr w (ball_subset_closedBall hw)).2
    have hξ_ball : ξ₁ =ᵐ[volume.restrict (ball z (r / 2))] fun y => a (y 1) • ξ₂ (y + c) :=
      ae_restrict_of_ae_restrict_of_subset hball_sub hξ_eq
    have hj₁ : P_1.IsFirstJet ξ₁ U₁ V₁ := by
      refine ⟨fun d i => ?_, fun d i => ?_⟩
      · have hj₂' : chartWeakDeriv ((fun y => y + c) '' ball z (r / 2)) (planeDir d)
            (fun y => P_2.frame (P_2.uCoord y) i) (fun y => P_2.frame (U₂ d y) i) := by
          rw [himg_ball]; exact hj₂.1 d i
        have ht := weakDeriv_translate isOpen_ball c hj₂'
        refine weakDeriv_congr_both ?_ EventuallyEq.rfl ht
        filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
        have h1 := hbr y (ball_subset_closedBall hy)
        change ef (extChartAt T.I (X₁.liftMap z) (u₂.outward true (y + c))) i =
          ef (extChartAt T.I (X₁.liftMap z) (u₁.outward true y)) i
        rw [hu y h1.2]
      · have hj₂' : chartWeakDeriv ((fun y => y + c) '' ball z (r / 2)) (planeDir d)
            (fun y => P_2.frame (P_2.vCoord ξ₂ y) i) (fun y => P_2.frame (V₂ d y) i) := by
          rw [himg_ball]; exact hj₂.2 d i
        have ht := weakDeriv_translate isOpen_ball c hj₂'
        have hmul := weakDeriv_mul_smooth_axis isOpen_ball ha ht
        refine weakDeriv_congr_both ?_ ?_ hmul
        · filter_upwards [hξ_ball, ae_restrict_mem isOpen_ball.measurableSet] with y hξy hy
          have h1 := hbr y (ball_subset_closedBall hy)
          have heq : X₂.liftMap (y + c) = X₁.liftMap y := (hu y h1.2).symm
          show a (y 1) * ef (X₁.toCoords (X₁.liftMap z) (X₂.liftMap (y + c)) (ξ₂ (y + c))) i =
            ef (X₁.toCoords (X₁.liftMap z) (X₁.liftMap y) (ξ₁ y)) i
          rw [hξy, heq, _root_.map_smul, _root_.map_smul]; rfl
        · filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
          have h1 := hbr y (ball_subset_closedBall hy)
          have heq : X₂.liftMap (y + c) = X₁.liftMap y := (hu y h1.2).symm
          show a (y 1) * ef (V₂ d (y + c)) i +
              (if d = 1 then deriv a (y 1) *
                ef (X₁.toCoords (X₁.liftMap z) (X₂.liftMap (y + c)) (ξ₂ (y + c))) i else 0) =
            ef (a (y 1) • V₂ d (y + c) +
              if d = 1 then deriv a (y 1) • X₁.toCoords (X₁.liftMap z) (X₁.liftMap y) (ξ₂ (y + c))
              else 0) i
          rw [heq]
          split_ifs <;> simp [map_add, _root_.map_smul]
    have hfd₁ := (hw₁ P_1).2 U₁ V₁ hj₁
    have hfd₂_raw := (hw₂ P_2).2 U₂ V₂ hj₂
    -- Pull `hfd₂_raw` back along `y ↦ y + c`
    have hpre_ball : (fun y : PlaneCoord => y + c) ⁻¹' ball (z + c) (r / 2) = ball z (r / 2) := by
      ext y; simp [mem_ball, dist_eq_norm]
    have hmp : MeasurePreserving (fun y : PlaneCoord => y + c)
        (volume.restrict (ball z (r / 2))) (volume.restrict (ball (z + c) (r / 2))) := by
      rw [← hpre_ball]
      exact (measurePreserving_add_right volume c).restrict_preimage isOpen_ball.measurableSet
    have hfd₂ : ∀ᵐ y ∂(volume.restrict (ball z (r / 2))), ∀ v : PlaneCoord,
        X₂.toCoords (X₁.liftMap z) (X₂.liftMap (y + c)) (η₂ (y + c) v) =
          floerPrincipalValue C₂ .trajectory (X₁.liftMap z) (floerTS (y + c))
            (P_2.vCoord ξ₂ (y + c)) (FloerColumns.atPoint (F := X₂) U₂ (y + c))
            (FloerColumns.atPoint (F := X₂) V₂ (y + c)) (floerTS v) :=
      hmp.quasiMeasurePreserving.ae hfd₂_raw
    filter_upwards [hfd₁, hfd₂, hξ_ball, ae_restrict_mem isOpen_ball.measurableSet]
      with y hy₁ hy₂ hξy hyb
    have h1 := hbr y (ball_subset_closedBall hyb)
    have hysrc := h1.1
    have hto : X₁.toCoords (X₁.liftMap z) (X₁.liftMap y) (η₁ y (planeDir 1)) =
        X₁.toCoords (X₁.liftMap z) (X₁.liftMap y)
          (a (y 1) • η₂ (y + c) (planeDir 1) +
            ((1 / 2 : ℝ) * deriv a (y 1)) • ξ₂ (y + c)) := by
      rw [hy₁ (planeDir 1)]
      let L₁ : (ℝ × ℝ) →L[ℝ] T.E :=
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv a (y 1) • P_1.vCoord (fun w => ξ₂ (w + c)) y)
      have hvc : P_1.vCoord ξ₁ y = a (y 1) • P_1.vCoord (fun w => ξ₂ (w + c)) y := by
        simp [FloerPatch.vCoord, hξy, _root_.map_smul]
      have hcol : FloerColumns.atPoint (F := X₁) V₁ y =
          a (y 1) • FloerColumns.atPoint (F := X₂) V₂ (y + c) + L₁ := by
        refine ContinuousLinearMap.ext fun w => ?_
        dsimp only [X₁, X₂]
        simp only [FloerColumns.atPoint, V₁, L₁, ContinuousLinearMap.add_apply,
          ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
          show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) = 1 from rfl, ↓reduceIte, add_zero]
        simp only [smul_add]
        rw [smul_comm w.1 (a (y 1)), smul_comm w.2 (a (y 1))]
        abel
      have hUcol : FloerColumns.atPoint (F := X₁) U₁ y = FloerColumns.atPoint (F := X₂) U₂ (y + c) := rfl
      rw [hvc, hcol, hUcol, principalValue_smul_add_snd]
      have hkey : ∀ (m₁ m₂ : T.M) (_ : m₁ = m₂) (w : T.E),
          (mfderiv T.I 𝓘(ℝ, T.E) (extChartAt T.I (X₁.liftMap z)) m₁ w : T.E) =
          (mfderiv T.I 𝓘(ℝ, T.E) (extChartAt T.I (X₁.liftMap z)) m₂ w : T.E) := by
        rintro m _ rfl _; rfl
      have hterm1 : floerPrincipalValue C₁ .trajectory (X₁.liftMap z) (floerTS y)
          (P_1.vCoord (fun w => ξ₂ (w + c)) y)
          (FloerColumns.atPoint (F := X₂) U₂ (y + c))
          (FloerColumns.atPoint (F := X₂) V₂ (y + c)) (floerTS (planeDir 1)) =
          X₁.toCoords (X₁.liftMap z) (X₁.liftMap y) (η₂ (y + c) (planeDir 1)) := by
        rw [pv_agree_shift C₁ C₂ shift y (hH y h1.2) (hJ y h1.2) (hu y h1.2) (X₁.liftMap z) hysrc]
        have hvp : P_1.vCoord (fun w => ξ₂ (w + c)) y = P_2.vCoord ξ₂ (y + c) :=
          hkey _ _ (hu y h1.2) _
        rw [hvp, ← hy₂ (planeDir 1)]
        exact (hkey _ _ (hu y h1.2) _).symm
      have hterm2 : cylinderProject (X₁.complexAt (floerTS y).2 (X₁.liftMap z)
            (X₁.localMap (X₁.liftMap z) (floerTS y))) L₁ (floerTS (planeDir 1)) =
          ((1 / 2 : ℝ) * deriv a (y 1)) •
            X₁.toCoords (X₁.liftMap z) (X₁.liftMap y) (ξ₂ (y + c)) := by
        have hrot : cylinderRotation (floerTS (planeDir 1)) = (1, 0) := by
          change ((1 : ℝ), -(0 : ℝ)) = (1, 0); rw [neg_zero]
        have hts1 : floerTS (planeDir 1) = (0, 1) := floerTS_axis
        have hL10 : L₁ (1, 0) = 0 := by
          simp [L₁]
        unfold cylinderProject
        rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hrot, hts1, hL10,
          map_zero, add_zero]
        simp only [L₁, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_snd',
          one_smul, smul_smul, one_mul, FloerPatch.vCoord]
        rfl
      rw [hterm1, hterm2, map_add, _root_.map_smul, _root_.map_smul]
    have hL := FloerConnectionSection.Connection.fromCoords_toCoords X₁ (X₁.liftMap z) hysrc.1
      (η₁ y (planeDir 1))
    have hR := FloerConnectionSection.Connection.fromCoords_toCoords X₁ (X₁.liftMap z) hysrc.1
      (a (y 1) • η₂ (y + c) (planeDir 1) + ((1 / 2 : ℝ) * deriv a (y 1)) • ξ₂ (y + c))
    rw [← hL, ← hR]
    exact congrArg _ hto
  haveI : SecondCountableTopology PlaneCoord :=
    (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.isInducing.secondCountableTopology
  have hcov : S = ⋃ z : {z // z ∈ S}, ball z.1 (Classical.choose (hloc z.1 z.2)) := by
    ext y
    simp only [mem_iUnion, Subtype.exists]
    constructor
    · intro hy; exact ⟨y, hy, mem_ball_self (Classical.choose_spec (hloc y hy)).1⟩
    · rintro ⟨z, hz, hy⟩; exact (Classical.choose_spec (hloc z hz)).2.1 hy
  obtain ⟨t, ht_count, ht_cov⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun z : {z // z ∈ S} => ball z.1 (Classical.choose (hloc z.1 z.2)))
    (fun _ => isOpen_ball)
  rw [← hcov] at ht_cov
  rw [← ht_cov, ae_restrict_biUnion_iff _ ht_count]
  intro z _
  exact (Classical.choose_spec (hloc z.1 z.2)).2.2

/-! ### 5. Main neck a.e. identity -/

/-- On `neckOpenBox = (-1/2, 3/2) × (-5/2, 5/2)`, the tube expression of any defect representative `η`
is a.e. equal to the sum of the two cutoff-derivative tail terms. -/
theorem neck_defect_ae_eq
    {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    (A : FloerTube q) {L : ℝ} {d : FloerGluingDiagram m₁ m₂} (hd : d.IsPregluing A L)
    (C₁ : FloerCompactStabilization m₁) (C₂ : FloerCompactStabilization m₂)
    {L₃ : FamilyDet.Aux (C₁.n + C₂.n) →ₗ[ℝ] d.glued.Y}
    {e : (FamilyDet.Aux C₁.n × FamilyDet.Aux C₂.n) ≃ₗ[ℝ] FamilyDet.Aux (C₁.n + C₂.n)}
    (hstab : IsGluedStab d C₁ C₂ L₃ e)
    (x : stabilizedKernel m₁.op C₁.L × stabilizedKernel m₂.op C₂.L)
    {ξ₁ ξ₂ : PlaneCoord → T.E}
    (hξ₁ : m₁.src.rel (x.1 : FamilyDet.Aux C₁.n × m₁.W).2 ξ₁)
    (hξ₂ : m₂.src.rel (x.2 : FamilyDet.Aux C₂.n × m₂.W).2 ξ₂)
    {η : PlaneCoord → (PlaneCoord →L[ℝ] T.E)}
    (hη : d.glued.tgt.rel (stabilizedValue d.glued.op L₃ (d.preglueKernel e C₁.L C₂.L x)) η) :
    gluingNeckTubeExpr d A η =ᵐ[volume.restrict neckOpenBox]
      fun y =>
        ((1 / 2 : ℝ) * deriv floerCut (y 1)) •
          m₁.stage.includeData.1.raw.tubeExpr false A ξ₁ (reflectAt false (y + !₂[0, -L])) +
        (-(1 / 2 : ℝ) * deriv floerCut (-(y 1))) •
          m₂.stage.includeData.1.raw.tubeExpr true A ξ₂ (y + !₂[0, L]) := by
  let a₁ := (x.1 : FamilyDet.Aux C₁.n × m₁.W).1
  let w₁ := (x.1 : FamilyDet.Aux C₁.n × m₁.W).2
  let a₂ := (x.2 : FamilyDet.Aux C₂.n × m₂.W).1
  let w₂ := (x.2 : FamilyDet.Aux C₂.n × m₂.W).2
  have hker₁ : m₁.op w₁ = -C₁.L a₁ := by
    have h0 : stabilizedValue m₁.op C₁.L (a₁, w₁) = 0 := x.1.2
    rw [stabilizedValue_apply] at h0
    exact eq_neg_of_add_eq_zero_right h0
  have hker₂ : m₂.op w₂ = -C₂.L a₂ := by
    have h0 : stabilizedValue m₂.op C₂.L (a₂, w₂) = 0 := x.2.2
    rw [stabilizedValue_apply] at h0
    exact eq_neg_of_add_eq_zero_right h0
  obtain ⟨η₁, hη₁, _⟩ := C₁.away a₁
  obtain ⟨η₂, hη₂, _⟩ := C₂.away a₂
  have hη₁_neg : m₁.tgt.rel (m₁.op w₁) (-η₁) := by
    rw [hker₁]
    simpa using m₁.tgt.isRealization.rel_smul (-1 : ℝ) (C₁.L a₁) η₁ hη₁
  have hη₂_neg : m₂.tgt.rel (m₂.op w₂) (-η₂) := by
    rw [hker₂]
    simpa using m₂.tgt.isRealization.rel_smul (-1 : ℝ) (C₂.L a₂) η₂ hη₂
  obtain ⟨ξ₃, hξ₃, hξ₃_ae⟩ := d.preglue_rep w₁ w₂ ξ₁ ξ₂ hξ₁ hξ₂
  obtain ⟨η_stab, hη_stab, hη_stab_ae⟩ := hstab.2.2 a₁ a₂ η₁ η₂ hη₁ hη₂
  obtain ⟨η_op_raw, hη_op⟩ := d.glued.tgt.isRealization.exists_rep (d.glued.op (d.preglue (w₁, w₂)))
  let η_op : PlaneCoord → (PlaneCoord →L[ℝ] T.E) := η_op_raw
  have hη_sum : d.glued.tgt.rel (stabilizedValue d.glued.op L₃ (d.preglueKernel e C₁.L C₂.L x))
      (η_stab + η_op) := by
    change d.glued.tgt.rel (L₃ (e.toLinearMap (a₁, a₂)) + d.glued.op (d.preglue (w₁, w₂)))
      (η_stab + η_op)
    exact d.glued.tgt.isRealization.rel_add _ _ _ _ hη_stab hη_op
  have hη_ae : AEEqOnPlane η (η_stab + η_op) :=
    HoferLocal.Coherence.targetModel_rel_ae_eq d.glued.tgt hη hη_sum
  obtain ⟨C_d⟩ := d.glued.models.1
  obtain ⟨C_1⟩ := m₁.models.1
  obtain ⟨C_2⟩ := m₂.models.1
  have hwd : FloerWeakEquation C_d .trajectory ξ₃ η_op := d.glued.models.weak C_d hξ₃ hη_op
  have hw₁ : FloerWeakEquation C_1 .trajectory ξ₁ (-η₁) := m₁.models.weak C_1 hξ₁ hη₁_neg
  have hw₂ : FloerWeakEquation C_2 .trajectory ξ₂ (-η₂) := m₂.models.weak C_2 hξ₂ hη₂_neg
  have hshift : d.shift = !₂[0, -L] := hd.1
  -- Three open regions: `|y 1| < 1`, `1 < y 1`, `y 1 < -1`
  have h1c : Continuous (fun y : PlaneCoord => y 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
  let S_mid : Set PlaneCoord := {y | |y 1| < 1}
  let S_pos : Set PlaneCoord := {y | 1 < y 1}
  let S_neg : Set PlaneCoord := {y | y 1 < -1}
  have hS_mid : IsOpen S_mid := isOpen_lt h1c.abs continuous_const
  have hS_pos : IsOpen S_pos := isOpen_lt continuous_const h1c
  have hS_neg : IsOpen S_neg := isOpen_lt h1c continuous_const
  -- Region 1: `|y 1| < 1`
  have hmid : ∀ᵐ y ∂(volume.restrict S_mid), η_op y (planeDir 1) = 0 := by
    refine weakEquation_zero_on_open C_d hwd hS_mid ?_
    filter_upwards [ae_restrict_of_ae hξ₃_ae, ae_restrict_mem hS_mid.measurableSet] with y hy hys
    have h1 := abs_lt.1 (show |y 1| < 1 from hys)
    rw [hy, floerCut_zero_of_le_one (by linarith), floerCut_zero_of_le_one (by linarith)]
    simp
  -- Region 2: `1 < y 1`
  have hpos : ∀ᵐ y ∂(volume.restrict S_pos),
      η_op y (planeDir 1) =
        floerCut (y 1) • (-η₁ (y + !₂[0, -L]) (planeDir 1)) +
        ((1 / 2 : ℝ) * deriv floerCut (y 1)) • ξ₁ (y + !₂[0, -L]) := by
    refine @weakEquation_shift_mul_axis T k δ p r p q
      d.glued.stage.includeData.1.raw.path d.glued.stage.includeData.1.raw.small
      d.glued.stage.includeData.1.raw.map
      m₁.stage.includeData.1.raw.path m₁.stage.includeData.1.raw.small
      m₁.stage.includeData.1.raw.map
      C_d C_1 (-L) floerCut contDiff_floerCut S_pos hS_pos
      (fun y hy => by simpa [sub_eq_add_neg] using (hd.2.2.2.1 (y 1) (by linarith [show 1 < y 1 from hy])).1)
      (fun y hy => by simpa [sub_eq_add_neg] using (hd.2.2.2.1 (y 1) (by linarith [show 1 < y 1 from hy])).2)
      (fun y hy => by
        show d.glued.stage.map.u (y 0, y 1) = m₁.stage.map.u ((y + !₂[0, -L]) 0, (y + !₂[0, -L]) 1)
        simp only [PiLp.add_apply, show (!₂[(0 : ℝ), -L] : PlaneCoord) 0 = 0 by simp,
          show (!₂[(0 : ℝ), -L] : PlaneCoord) 1 = -L by simp, add_zero]
        simpa [sub_eq_add_neg] using hd.2.2.2.2.2.1 (y 0) (y 1) (le_of_lt hy))
      ξ₃ ξ₁ η_op (-η₁) hwd hw₁ ?_
    filter_upwards [ae_restrict_of_ae hξ₃_ae, ae_restrict_mem hS_pos.measurableSet] with y hy hys
    have hcut0 : floerCut (-(y 1)) = 0 := floerCut_zero_of_le_one (by linarith [show 1 < y 1 from hys])
    rw [hy, hshift, hcut0]
    simp
  -- Region 3: `y 1 < -1`
  have hneg : ∀ᵐ y ∂(volume.restrict S_neg),
      η_op y (planeDir 1) =
        floerCut (-(y 1)) • (-η₂ (y + !₂[0, L]) (planeDir 1)) +
        ((1 / 2 : ℝ) * deriv (fun s => floerCut (-s)) (y 1)) • ξ₂ (y + !₂[0, L]) := by
    refine @weakEquation_shift_mul_axis T k δ p r q r
      d.glued.stage.includeData.1.raw.path d.glued.stage.includeData.1.raw.small
      d.glued.stage.includeData.1.raw.map
      m₂.stage.includeData.1.raw.path m₂.stage.includeData.1.raw.small
      m₂.stage.includeData.1.raw.map
      C_d C_2 L (fun s => floerCut (-s))
      (contDiff_floerCut.comp contDiff_neg) S_neg hS_neg
      (fun y hy => (hd.2.2.2.2.1 (y 1) (by linarith [show y 1 < -1 from hy])).1)
      (fun y hy => (hd.2.2.2.2.1 (y 1) (by linarith [show y 1 < -1 from hy])).2)
      (fun y hy => by
        show d.glued.stage.map.u (y 0, y 1) = m₂.stage.map.u ((y + !₂[0, L]) 0, (y + !₂[0, L]) 1)
        simp only [PiLp.add_apply, show (!₂[(0 : ℝ), L] : PlaneCoord) 0 = 0 by simp,
          show (!₂[(0 : ℝ), L] : PlaneCoord) 1 = L by simp, add_zero]
        exact hd.2.2.2.2.2.2.1 (y 0) (y 1) (le_of_lt hy))
      ξ₃ ξ₂ η_op (-η₂) hwd hw₂ ?_
    filter_upwards [ae_restrict_of_ae hξ₃_ae, ae_restrict_mem hS_neg.measurableSet] with y hy hys
    have hsub : y - !₂[0, -L] = y + !₂[0, L] := by
      ext i; fin_cases i <;> simp [sub_eq_add_neg]
    rw [hy, hshift, hsub, floerCut_zero_of_le_one (by linarith [show y 1 < -1 from hys])]
    simp
  -- Combine the three regions; the lines `y 1 = ±1` have measure zero
  have hline1 : ∀ᵐ y : PlaneCoord, y 1 ≠ 1 := by
    rw [ae_iff]; simpa using volume_line_eq_zero 1
  have hline2 : ∀ᵐ y : PlaneCoord, y 1 ≠ -1 := by
    rw [ae_iff]; simpa using volume_line_eq_zero (-1)
  have hmid_all : ∀ᵐ y : PlaneCoord, y ∈ S_mid → η_op y (planeDir 1) = 0 :=
    (ae_restrict_iff' hS_mid.measurableSet).1 hmid
  have hpos_all : ∀ᵐ y : PlaneCoord, y ∈ S_pos →
      η_op y (planeDir 1) =
        floerCut (y 1) • (-η₁ (y + !₂[0, -L]) (planeDir 1)) +
        ((1 / 2 : ℝ) * deriv floerCut (y 1)) • ξ₁ (y + !₂[0, -L]) :=
    (ae_restrict_iff' hS_pos.measurableSet).1 hpos
  have hneg_all : ∀ᵐ y : PlaneCoord, y ∈ S_neg →
      η_op y (planeDir 1) =
        floerCut (-(y 1)) • (-η₂ (y + !₂[0, L]) (planeDir 1)) +
        ((1 / 2 : ℝ) * deriv (fun s => floerCut (-s)) (y 1)) • ξ₂ (y + !₂[0, L]) :=
    (ae_restrict_iff' hS_neg.measurableSet).1 hneg
  have hderiv_neg : ∀ s : ℝ, deriv (fun t => floerCut (-t)) s = -deriv floerCut (-s) := by
    intro s
    have h1 : HasDerivAt floerCut (deriv floerCut (-s)) (-s) :=
      (contDiff_floerCut.differentiable (by simp) (-s)).hasDerivAt
    have h2 : HasDerivAt (fun t : ℝ => -t) (-1) s := (hasDerivAt_id s).neg
    simpa using (h1.comp s h2).deriv
  have hd_zero_le : ∀ s : ℝ, s < 1 → deriv floerCut s = 0 := by
    intro s hs
    have hev : floerCut =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_Iio.mem_nhds hs] with t ht
      exact floerCut_zero_of_le_one (le_of_lt ht)
    rw [hev.deriv_eq, deriv_const]
  refine ae_restrict_of_ae ?_
  filter_upwards [hη_ae, hη_stab_ae, hmid_all, hpos_all, hneg_all, hline1, hline2]
    with y hηy hstaby hmy hpy hny hne1 hne2
  have hsub : y - !₂[0, -L] = y + !₂[0, L] := by
    ext i; fin_cases i <;> simp [sub_eq_add_neg]
  have hη_val : η y (planeDir 1) =
      floerCut (y 1) • η₁ (y + !₂[0, -L]) (planeDir 1) +
      floerCut (-(y 1)) • η₂ (y + !₂[0, L]) (planeDir 1) +
      η_op y (planeDir 1) := by
    have := congrArg (fun f : PlaneCoord →L[ℝ] T.E => f (planeDir 1)) hηy
    simp only [Pi.add_apply, ContinuousLinearMap.add_apply] at this
    rw [this]
    have h2 := congrArg (fun f : PlaneCoord →L[ℝ] T.E => f (planeDir 1)) hstaby
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, hshift, hsub] at h2
    rw [h2]
  -- Case split on `y 1 < -1`, `-1 < y 1 < 1`, `1 < y 1`
  by_cases hlt1 : y 1 < -1
  · have hη_eq : η y (planeDir 1) = (-(1 / 2 : ℝ) * deriv floerCut (-(y 1))) • ξ₂ (y + !₂[0, L]) := by
      rw [hη_val, hny hlt1, hderiv_neg, floerCut_zero_of_le_one (by linarith)]
      simp only [zero_smul, zero_add, smul_neg, add_neg_cancel_left]
      ring_nf
    unfold gluingNeckTubeExpr
    rw [hη_eq, _root_.map_smul, hd_zero_le (y 1) (by linarith)]
    simp only [mul_zero, zero_smul, zero_add]
    have hu_eq : floerPoint d.glued.stage.map y = floerPoint m₂.stage.map (y + !₂[0, L]) := by
      show d.glued.stage.map.u (y 0, y 1) = m₂.stage.map.u ((y + !₂[0, L]) 0, (y + !₂[0, L]) 1)
      simp only [PiLp.add_apply, show (!₂[(0 : ℝ), L] : PlaneCoord) 0 = 0 by simp,
        show (!₂[(0 : ℝ), L] : PlaneCoord) 1 = L by simp, add_zero]
      exact hd.2.2.2.2.2.2.1 (y 0) (y 1) (le_of_lt hlt1)
    have hts0 : ((y + !₂[0, L]) 0 : FloerTime) = (y 0 : FloerTime) := by simp
    show (-(1 / 2 : ℝ) * deriv floerCut (-(y 1))) •
        mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (y 0 : FloerTime)) (floerPoint d.glued.stage.map y)
          (ξ₂ (y + !₂[0, L])) =
      (-(1 / 2 : ℝ) * deriv floerCut (-(y 1))) •
        mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log ((y + !₂[0, L]) 0 : FloerTime))
          (m₂.stage.map.outward true (y + !₂[0, L])) (ξ₂ (reflectAt true (y + !₂[0, L])))
    rw [hts0, show reflectAt true (y + !₂[0, L]) = y + !₂[0, L] by simp [reflectAt]]
    congr 1
    have hkey : ∀ (m₁' m₂' : T.M) (_ : m₁' = m₂') (w : T.E),
        mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (y 0 : FloerTime)) m₁' w =
        mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (y 0 : FloerTime)) m₂' w := by
      rintro m _ rfl _; rfl
    exact hkey _ _ hu_eq _
  · by_cases hgt1 : 1 < y 1
    · have hη_eq : η y (planeDir 1) = ((1 / 2 : ℝ) * deriv floerCut (y 1)) • ξ₁ (y + !₂[0, -L]) := by
        have hcut0 : floerCut (-(y 1)) = 0 := floerCut_zero_of_le_one (by linarith)
        rw [hη_val, hpy hgt1, hcut0]
        simp only [zero_smul, add_zero, smul_neg, add_neg_cancel_left]
      unfold gluingNeckTubeExpr
      rw [hη_eq, _root_.map_smul, hd_zero_le (-(y 1)) (by linarith)]
      simp only [mul_zero, zero_smul, add_zero]
      have hrefl2 : reflectAt false (reflectAt false (y + !₂[0, -L])) = y + !₂[0, -L] := by
        ext i; fin_cases i <;> simp [reflectAt, planeDir] <;> ring
      have hu_eq : floerPoint d.glued.stage.map y =
          m₁.stage.map.outward false (reflectAt false (y + !₂[0, -L])) := by
        show d.glued.stage.map.u (y 0, y 1) =
          m₁.stage.map.u ((reflectAt false (y + !₂[0, -L]) 0 : FloerTime),
            -(reflectAt false (y + !₂[0, -L]) 1))
        rw [refl_zero, refl_one]
        simp only [Bool.false_eq_true, ↓reduceIte, neg_neg, PiLp.add_apply,
          show (!₂[(0 : ℝ), -L] : PlaneCoord) 0 = 0 by simp,
          show (!₂[(0 : ℝ), -L] : PlaneCoord) 1 = -L by simp, add_zero]
        simpa [sub_eq_add_neg] using hd.2.2.2.2.2.1 (y 0) (y 1) (le_of_lt hgt1)
      have hts0 : (reflectAt false (y + !₂[0, -L]) 0 : FloerTime) = (y 0 : FloerTime) := by
        rw [refl_zero]; simp
      show ((1 / 2 : ℝ) * deriv floerCut (y 1)) •
          mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (y 0 : FloerTime)) (floerPoint d.glued.stage.map y)
            (ξ₁ (y + !₂[0, -L])) =
        ((1 / 2 : ℝ) * deriv floerCut (y 1)) •
          mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (reflectAt false (y + !₂[0, -L]) 0 : FloerTime))
            (m₁.stage.map.outward false (reflectAt false (y + !₂[0, -L])))
            (ξ₁ (reflectAt false (reflectAt false (y + !₂[0, -L]))))
      rw [hts0, hrefl2]
      congr 1
      have hkey : ∀ (m₁' m₂' : T.M) (_ : m₁' = m₂') (w : T.E),
          mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (y 0 : FloerTime)) m₁' w =
          mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (y 0 : FloerTime)) m₂' w := by
        rintro m _ rfl _; rfl
      exact hkey _ _ hu_eq _
    · -- `-1 < y 1 < 1`
      have hmidy : |y 1| < 1 := abs_lt.2 ⟨lt_of_le_of_ne (not_lt.1 hlt1) (Ne.symm hne2),
        lt_of_le_of_ne (not_lt.1 hgt1) hne1⟩
      have hη_eq : η y (planeDir 1) = 0 := by
        rw [hη_val, hmy hmidy, floerCut_zero_of_le_one (by linarith [(abs_lt.1 hmidy).2]),
          floerCut_zero_of_le_one (by linarith [(abs_lt.1 hmidy).1])]
        simp
      unfold gluingNeckTubeExpr
      rw [hη_eq, map_zero, hd_zero_le (y 1) (abs_lt.1 hmidy).2,
        hd_zero_le (-(y 1)) (by linarith [(abs_lt.1 hmidy).1])]
      simp

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.SurjDefectDecay

end
