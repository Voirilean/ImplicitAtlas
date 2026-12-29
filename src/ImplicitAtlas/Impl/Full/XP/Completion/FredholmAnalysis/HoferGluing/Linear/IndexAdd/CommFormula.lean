import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.IndexAdd.Rotation
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerThickening.Bridge.Weak

/-!
# Compactness of the `SO(2)` rotation commutator ([FH93, Prop. 9])

For `rs : RotationSystem nd`, proves that
`conjComm rs := rs.Ψ.symm ∘ (rs.D₃.prodMap rs.Dq) ∘ rs.Φ - rs.D₁.prodMap rs.D₂`
is a compact operator `(rs.W₁ × rs.W₂) →L[ℝ] (rs.Y₁ × rs.Y₂)`:
1. On representatives `(ξ₁, ξ₂)`, `conjComm rs (w₁, w₂)` is represented by the zeroth-order
   forms `(θ'(y₁) • projDs Jq y (ξ₂ y), -θ'(y₁) • projDs Jq y (ξ₁ y))`, supported in `|y₁| ≤ 1`.
2. Since `θ'` vanishes outside `[-1, 1]` and `W^{k,2} ↪ W^{k-1,2}` is compact on compact balls
   (`Compact.region_rellich`), both off-diagonal blocks are compact, hence `conjComm rs` is compact.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.IndexAdd

open Set Filter Topology MeasureTheory Metric
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open scoped Manifold ContDiff ENNReal

/-! ### 1. The zeroth-order `(0,1)`-projection of `ds ⊗ ξ` along `q.loop` -/

/-- The `(0,1)`-projection `π^{0,1}_{Jq}(ds ⊗ ξ)` at `q.loop (y 0)`. -/
def projDs {T : FloerTarget} (q : FloerEnd T) (Jq : AlmostComplexStructure T.I T.M)
    (y : PlaneCoord) (ξ : T.E) : PlaneCoord →L[ℝ] T.E :=
  let vJ : T.E := Jq.endo (q.loop (y 0 : FloerTime)) ξ
  (1 / 2 : ℝ) •
    ((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).smulRight ξ -
      (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).smulRight vJ)

theorem projDs_apply {T : FloerTarget} (q : FloerEnd T) (Jq : AlmostComplexStructure T.I T.M)
    (y : PlaneCoord) (ξ : T.E) (v : PlaneCoord) :
    projDs q Jq y ξ v =
      (1 / 2 : ℝ) • (v 1 • ξ - v 0 • (show T.E from Jq.endo (q.loop (y 0 : FloerTime)) ξ)) := by
  simp [projDs]

theorem projDs_toCoords {T : FloerTarget} {p' q' : FloerEnd T} {k : ℕ} {δ : ℝ}
    {P' : FloerCylinderPath T p' q'} {hP' : P'.admissible k δ} {u' : FloerCylinderMap T p' q'}
    (q : FloerEnd T) (Jq : AlmostComplexStructure T.I T.M)
    (b : T.M) (y : PlaneCoord)
    (hm : u'.outward true y ∈ (extChartAt T.I b).source)
    (hJ : P'.J (y 1) = Jq)
    (hu : u'.outward true y = q.loop (y 0 : FloerTime))
    (ξ : T.E) (v : PlaneCoord) :
    let X : FloerCylinderInput := ⟨T, p', q', P', u', k, δ, hP'⟩
    X.toCoords b (X.liftMap y) (projDs q Jq y ξ v) =
      cylinderProject (X.complexAt (floerTS y).2 b (X.localMap b (floerTS y)))
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (X.toCoords b (X.liftMap y) ξ))
        (floerTS v) := by
  letI := T.σ.manifold
  let X : FloerCylinderInput := ⟨T, p', q', P', u', k, δ, hP'⟩
  have h1 : (X.localChart b).symm (X.localMap b (floerTS y)) = X.liftMap y :=
    (extChartAt T.I b).left_inv hm
  have hfc : X.fromCoords b (X.localMap b (floerTS y)) (X.toCoords b (X.liftMap y) ξ) = ξ :=
    FloerConnectionSection.Connection.fromCoords_toCoords X b hm.1 ξ
  have hcx : X.complexAt (floerTS y).2 b (X.localMap b (floerTS y))
      (X.toCoords b (X.liftMap y) ξ) =
      X.toCoords b (X.liftMap y) (show T.E from Jq.endo (q.loop (y 0 : FloerTime)) ξ) := by
    unfold FloerCylinderInput.complexAt
    simp only [ContinuousLinearMap.comp_apply]
    rw [h1]
    have hts2 : (floerTS y).2 = y 1 := rfl
    rw [hts2]
    have hstep : (show T.E from (X.path.J (y 1)).endo (X.liftMap y)
        (X.fromCoords b (X.localMap b (floerTS y)) (X.toCoords b (X.liftMap y) ξ))) =
        (show T.E from Jq.endo (q.loop (y 0 : FloerTime)) ξ) := by
      have hfc' : (X.fromCoords b (X.localMap b (floerTS y)) (X.toCoords b (X.liftMap y) ξ) :
          TangentSpace T.I (X.liftMap y)) = ξ := hfc
      rw [hfc']
      have hlift : X.liftMap y = q.loop (y 0 : FloerTime) := hu
      have hJ' : X.path.J (y 1) = Jq := hJ
      rw [hJ']
      have key : ∀ (m₁ m₂ : T.M) (hm : m₁ = m₂) (w : T.E),
          (show T.E from Jq.endo m₁ w) = (show T.E from Jq.endo m₂ w) := by rintro m _ rfl _; rfl
      exact key _ _ hlift ξ
    exact congrArg (X.toCoords b (X.liftMap y)) hstep
  dsimp only
  rw [projDs_apply, _root_.map_smul, map_sub, _root_.map_smul, _root_.map_smul]
  unfold cylinderProject
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    cylinderRotation, floerTS]
  dsimp only [X, floerTS] at hcx
  rw [neg_smul, map_neg, _root_.map_smul, hcx, sub_eq_add_neg]

/-! ### 2. Weak-equation Leibniz rule and Koszul connection agreement -/

private theorem lc_eq_of_J_eq {T : FloerTarget} {p₁ q₁ p₂ q₂ : FloerEnd T} {k₁ k₂ : ℕ} {δ₁ δ₂ : ℝ}
    {P₁ : FloerCylinderPath T p₁ q₁} {hP₁ : P₁.admissible k₁ δ₁} {u₁ : FloerCylinderMap T p₁ q₁}
    {P₂ : FloerCylinderPath T p₂ q₂} {hP₂ : P₂.admissible k₂ δ₂} {u₂ : FloerCylinderMap T p₂ q₂}
    (C₁ : FloerConnectionData ⟨T, p₁, q₁, P₁, u₁, k₁, δ₁, hP₁⟩)
    (C₂ : FloerConnectionData ⟨T, p₂, q₂, P₂, u₂, k₂, δ₂, hP₂⟩)
    (s : ℝ) (hJ : P₁.J s = P₂.J s)
    (a : T.M) (y : T.E) (hy : y ∈ (extChartAt T.I a).target) :
    C₁.lc s a y = C₂.lc s a y := by
  let F₁ : FloerCylinderInput := ⟨T, p₁, q₁, P₁, u₁, k₁, δ₁, hP₁⟩
  let F₂ : FloerCylinderInput := ⟨T, p₂, q₂, P₂, u₂, k₂, δ₂, hP₂⟩
  have hmet : ∀ z v w, F₁.metricAt s a z v w = F₂.metricAt s a z v w := fun z v w => by
    unfold FloerCylinderInput.metricAt FloerCylinderInput.floerMetric
    dsimp only [F₁, F₂]
    rw [hJ]; rfl
  have hpos : ∀ v : F₁.target.E, v ≠ 0 → 0 < F₁.metricAt s a y v v := by
    intro v hv
    refine F₁.floerMetric_pos s _ _ ?_
    intro h0
    letI := F₁.target.σ.manifold
    have hinv := FloerConnectionSection.Connection.toCoords_fromCoords F₁ a hy v
    have hzero : F₁.toCoords a ((F₁.localChart a).symm y) (F₁.fromCoords a y v) = 0 := by
      rw [h0, map_zero]
    exact hv (hinv.symm.trans hzero)
  have hsym1 : ∀ v w, F₁.metricAt s a y v w = F₁.metricAt s a y w v :=
    fun v w => F₁.floerMetric_symm s _ _ _
  have koszul : ∀ (C : FloerConnectionData F₁) (u v w : F₁.target.E),
      2 * F₁.metricAt s a y (C.lc s a y u v) w =
        fderiv ℝ (fun z => F₁.metricAt s a z v w) y u +
        fderiv ℝ (fun z => F₁.metricAt s a z w u) y v -
        fderiv ℝ (fun z => F₁.metricAt s a z u v) y w := by
    intro C u v w
    have m1 := C.metric s a y hy u v w
    have m2 := C.metric s a y hy v w u
    have m3 := C.metric s a y hy w u v
    have s1 := C.symmetric s a y hy u v
    have s2 := C.symmetric s a y hy v w
    have s3 := C.symmetric s a y hy w u
    rw [← s1] at m2
    rw [← s2] at m3
    rw [← s3] at m1
    have h1 := hsym1 w (C.lc s a y u v)
    have h2 := hsym1 v (C.lc s a y w u)
    have h3 := hsym1 (C.lc s a y v w) u
    linarith
  have koszul2 : ∀ (u v w : F₁.target.E),
      2 * F₁.metricAt s a y (C₂.lc s a y u v) w =
        fderiv ℝ (fun z => F₁.metricAt s a z v w) y u +
        fderiv ℝ (fun z => F₁.metricAt s a z w u) y v -
        fderiv ℝ (fun z => F₁.metricAt s a z u v) y w := by
    intro u v w
    have m1 := C₂.metric s a y hy u v w
    have m2 := C₂.metric s a y hy v w u
    have m3 := C₂.metric s a y hy w u v
    have s1 := C₂.symmetric s a y hy u v
    have s2 := C₂.symmetric s a y hy v w
    have s3 := C₂.symmetric s a y hy w u
    have he1 : (fun z => F₂.metricAt s a z v w) = (fun z => F₁.metricAt s a z v w) :=
      funext fun z => (hmet z v w).symm
    have he2 : (fun z => F₂.metricAt s a z w u) = (fun z => F₁.metricAt s a z w u) :=
      funext fun z => (hmet z w u).symm
    have he3 : (fun z => F₂.metricAt s a z u v) = (fun z => F₁.metricAt s a z u v) :=
      funext fun z => (hmet z u v).symm
    rw [he1, ← hmet, ← hmet] at m1
    rw [he2, ← hmet, ← hmet] at m2
    rw [he3, ← hmet, ← hmet] at m3
    rw [← s1] at m2
    rw [← s2] at m3
    rw [← s3] at m1
    have h1 := hsym1 w (C₂.lc s a y u v)
    have h2 := hsym1 v (C₂.lc s a y w u)
    have h3 := hsym1 (C₂.lc s a y v w) u
    linarith
  ext u v
  by_contra hne
  set d := C₁.lc s a y u v - C₂.lc s a y u v
  have hd : d ≠ 0 := sub_ne_zero.mpr hne
  have hzero : F₁.metricAt s a y d d = 0 := by
    have h1 : F₁.metricAt s a y (C₁.lc s a y u v) d = F₁.metricAt s a y (C₂.lc s a y u v) d := by
      linarith [koszul C₁ u v d, koszul2 u v d]
    have hlin : F₁.metricAt s a y (C₁.lc s a y u v - C₂.lc s a y u v) d =
        F₁.metricAt s a y (C₁.lc s a y u v) d - F₁.metricAt s a y (C₂.lc s a y u v) d := by
      unfold FloerCylinderInput.metricAt FloerCylinderInput.floerMetric
      simp only [map_sub, LinearMap.sub_apply, ContinuousLinearMap.sub_apply]
    change F₁.metricAt s a y (C₁.lc s a y u v - C₂.lc s a y u v) d = 0
    rw [hlin, h1, sub_self]
  linarith [hpos d hd]

private theorem locallyIntegrableOn_continuous_mul' {U : Set PlaneCoord} {a f : PlaneCoord → ℝ}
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

private theorem weakDeriv_mul_smooth_axis {U : Set PlaneCoord} (hU : IsOpen U) {d : Fin 2}
    {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) {f g : PlaneCoord → ℝ}
    (hfg : chartWeakDeriv U (planeDir d) f g) :
    chartWeakDeriv U (planeDir d) (fun y => a (y 1) * f y)
      (fun y => a (y 1) * g y + (if d = 1 then deriv a (y 1) * f y else 0)) := by
  have ha_pl : ContDiff ℝ ∞ (fun y : PlaneCoord => a (y 1)) :=
    ha.comp (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff
  have hda_c : Continuous (fun y : PlaneCoord => deriv a (y 1)) :=
    ((ha.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤) : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))).continuous_deriv le_rfl).comp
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
    locallyIntegrableOn_continuous_mul' ha_pl.continuous hfg.1
  have hloc_da : LocallyIntegrableOn (fun y => (if d = 1 then deriv a (y 1) else 0) * f y) U volume := by
    split_ifs
    · exact locallyIntegrableOn_continuous_mul' hda_c hfg.1
    · simp only [zero_mul]; exact locallyIntegrableOn_zero
  have hloc2 : LocallyIntegrableOn (fun y => a (y 1) * g y + (if d = 1 then deriv a (y 1) * f y else 0)) U volume := by
    refine (locallyIntegrableOn_continuous_mul' ha_pl.continuous hfg.2.1).add ?_
    split_ifs
    · exact locallyIntegrableOn_continuous_mul' hda_c hfg.1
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
    have : fderiv ℝ φ y = 0 := by
      by_contra hne; exact hy (support_fderiv_subset ℝ hne)
    rw [this]; rfl
  have h0 : ∀ y, y ∉ tsupport φ → φ y = 0 := fun y hy => image_eq_zero_of_nmem_tsupport hy
  have i1 : IntegrableOn (fun y => (a (y 1) * f y) * fderiv ℝ φ y (planeDir d)) U volume :=
    Seminorm.integrableOn_mul_test hU hloc1 hdφc hφ.2.1 hφ.2.2 hd0
  have i2 : IntegrableOn (fun y => ((if d = 1 then deriv a (y 1) else 0) * f y) * φ y) U volume :=
    Seminorm.integrableOn_mul_test hU hloc_da hφ1.continuous hφ.2.1 hφ.2.2 h0
  have i3 : IntegrableOn (fun y => (a (y 1) * g y) * φ y) U volume :=
    Seminorm.integrableOn_mul_test hU
      (locallyIntegrableOn_continuous_mul' ha_pl.continuous hfg.2.1) hφ1.continuous hφ.2.1 hφ.2.2 h0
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

private theorem weakDeriv_add' {U : Set PlaneCoord} (hU : IsOpen U) {v : PlaneCoord}
    {f₁ g₁ f₂ g₂ : PlaneCoord → ℝ}
    (h1 : chartWeakDeriv U v f₁ g₁) (h2 : chartWeakDeriv U v f₂ g₂) :
    chartWeakDeriv U v (fun y => f₁ y + f₂ y) (fun y => g₁ y + g₂ y) := by
  refine ⟨h1.1.add h2.1, h1.2.1.add h2.2.1, fun φ hφ => ?_⟩
  have hφ1 : ContDiff ℝ 1 φ := hφ.1 1
  have hdφc : Continuous (fun y => fderiv ℝ φ y v) :=
    (hφ1.continuous_fderiv le_rfl).clm_apply continuous_const
  have hd0 : ∀ y, y ∉ tsupport φ → fderiv ℝ φ y v = 0 := by
    intro y hy
    have : fderiv ℝ φ y = 0 := by by_contra hne; exact hy (support_fderiv_subset ℝ hne)
    rw [this]; rfl
  have h0 : ∀ y, y ∉ tsupport φ → φ y = 0 := fun y hy => image_eq_zero_of_nmem_tsupport hy
  have i1 := Seminorm.integrableOn_mul_test hU h1.1 hdφc hφ.2.1 hφ.2.2 hd0
  have i2 := Seminorm.integrableOn_mul_test hU h2.1 hdφc hφ.2.1 hφ.2.2 hd0
  have j1 := Seminorm.integrableOn_mul_test hU h1.2.1 hφ1.continuous hφ.2.1 hφ.2.2 h0
  have j2 := Seminorm.integrableOn_mul_test hU h2.2.1 hφ1.continuous hφ.2.1 hφ.2.2 h0
  have e1 : (∫ y in U, (f₁ y + f₂ y) * fderiv ℝ φ y v) =
      (∫ y in U, f₁ y * fderiv ℝ φ y v) + ∫ y in U, f₂ y * fderiv ℝ φ y v := by
    rw [← integral_add i1 i2]
    exact setIntegral_congr_fun hU.measurableSet fun y _ => by ring
  have e2 : (∫ y in U, (g₁ y + g₂ y) * φ y) =
      (∫ y in U, g₁ y * φ y) + ∫ y in U, g₂ y * φ y := by
    rw [← integral_add j1 j2]
    exact setIntegral_congr_fun hU.measurableSet fun y _ => by ring
  rw [e1, e2, h1.2.2 φ hφ, h2.2.2 φ hφ]; ring

private theorem weakDeriv_congr_both' {U : Set PlaneCoord} {v : PlaneCoord}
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

private theorem principalValue_linear_blend {F : FloerCylinderInput} (C : FloerConnectionData F)
    (a : F.target.M) (z : ℝ × ℝ) (c₁ c₂ : ℝ) (ξ₁ ξ₂ : F.target.E)
    (D dD₁ dD₂ L₁ L₂ : (ℝ × ℝ) →L[ℝ] F.target.E) (v : ℝ × ℝ) :
    floerPrincipalValue C .trajectory a z (c₁ • ξ₁ + c₂ • ξ₂) D
        (c₁ • dD₁ + c₂ • dD₂ + L₁ + L₂) v =
      c₁ • floerPrincipalValue C .trajectory a z ξ₁ D dD₁ v +
      c₂ • floerPrincipalValue C .trajectory a z ξ₂ D dD₂ v +
      cylinderProject (F.complexAt z.2 a (F.localMap a z)) L₁ v +
      cylinderProject (F.complexAt z.2 a (F.localMap a z)) L₂ v := by
  have hten : ∀ w, floerPrincipalTensor C .trajectory a z (F.localMap a z)
      (c₁ • ξ₁ + c₂ • ξ₂) D (c₁ • dD₁ + c₂ • dD₂ + L₁ + L₂) w =
      c₁ • floerPrincipalTensor C .trajectory a z (F.localMap a z) ξ₁ D dD₁ w +
      c₂ • floerPrincipalTensor C .trajectory a z (F.localMap a z) ξ₂ D dD₂ w +
      L₁ w + L₂ w := by
    intro w
    simp only [floerPrincipalTensor_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, map_add, _root_.map_smul, smul_add]
    rw [smul_comm w.1 c₁, smul_comm w.1 c₂,
      smul_comm FloerHamiltonianConvention.trajectory.coeff c₁,
      smul_comm FloerHamiltonianConvention.trajectory.coeff c₂]
    module
  unfold floerPrincipalValue cylinderProject
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply, hten, map_add, _root_.map_smul, smul_add]
  module

/-- Agreement of `floerPrincipalValue` for two Floer inputs coinciding on an open `s`-interval. -/
private theorem pv_agree {T : FloerTarget} {k : ℕ} {δ : ℝ}
    {p₁ q₁ p₂ q₂ : FloerEnd T}
    {P₁ : FloerCylinderPath T p₁ q₁} {hP₁ : P₁.admissible k δ} {u₁ : FloerCylinderMap T p₁ q₁}
    {P₂ : FloerCylinderPath T p₂ q₂} {hP₂ : P₂.admissible k δ} {u₂ : FloerCylinderMap T p₂ q₂}
    (C₁ : FloerConnectionData ⟨T, p₁, q₁, P₁, u₁, k, δ, hP₁⟩)
    (C₂ : FloerConnectionData ⟨T, p₂, q₂, P₂, u₂, k, δ, hP₂⟩)
    (s_open : Set ℝ)
    (hH : ∀ s ∈ s_open, P₁.H s = P₂.H s)
    (hJ : ∀ s ∈ s_open, P₁.J s = P₂.J s)
    (hu : ∀ w : PlaneCoord, w 1 ∈ s_open → u₁.outward true w = u₂.outward true w)
    (base : T.M) (y : PlaneCoord) (hy_s : y 1 ∈ s_open)
    (hy_src : u₁.outward true y ∈ (extChartAt T.I base).source)
    (ξ0 : T.E) (U0 V0 : (ℝ × ℝ) →L[ℝ] T.E) (v : ℝ × ℝ) :
    floerPrincipalValue C₁ .trajectory base (floerTS y) ξ0 U0 V0 v =
      floerPrincipalValue C₂ .trajectory base (floerTS y) ξ0 U0 V0 v := by
  letI := T.σ.manifold
  letI := T.σ.finite
  let X₁ : FloerCylinderInput := ⟨T, p₁, q₁, P₁, u₁, k, δ, hP₁⟩
  let X₂ : FloerCylinderInput := ⟨T, p₂, q₂, P₂, u₂, k, δ, hP₂⟩
  have hy_tgt : X₁.localMap base (floerTS y) ∈ (extChartAt T.I base).target :=
    (extChartAt T.I base).map_source hy_src
  have hloc_eq : X₁.localMap base (floerTS y) = X₂.localMap base (floerTS y) := by
    show extChartAt T.I base (u₁.outward true y) = extChartAt T.I base (u₂.outward true y)
    rw [hu y hy_s]
  have hcx_eq : X₁.complexAt (y 1) base = X₂.complexAt (y 1) base := by
    funext w; ext u
    unfold FloerCylinderInput.complexAt
    dsimp only [X₁, X₂]
    rw [hJ (y 1) hy_s]; rfl
  have hfld_eq : X₁.fieldAt (floerTS y) base = X₂.fieldAt (floerTS y) base := by
    funext w
    unfold FloerCylinderInput.fieldAt
    have hts2 : (floerTS y).2 = y 1 := rfl
    dsimp only [X₁, X₂]
    rw [hts2, hH (y 1) hy_s]; rfl
  have hlc_eq : C₁.lc (y 1) base (X₁.localMap base (floerTS y)) =
      C₂.lc (y 1) base (X₁.localMap base (floerTS y)) :=
    lc_eq_of_J_eq C₁ C₂ (y 1) (hJ (y 1) hy_s) base _ hy_tgt
  have hcor_eq : C₁.corrected (y 1) base (X₁.localMap base (floerTS y)) =
      C₂.corrected (y 1) base (X₁.localMap base (floerTS y)) := by
    unfold FloerConnectionData.corrected
    dsimp only
    rw [hcx_eq, hlc_eq]
  have htor_eq : C₁.torsion (y 1) base (X₁.localMap base (floerTS y)) =
      C₂.torsion (y 1) base (X₁.localMap base (floerTS y)) := by
    unfold FloerConnectionData.torsion
    rw [hcor_eq]
  have hts2 : (floerTS y).2 = y 1 := rfl
  unfold floerPrincipalValue floerPrincipalTensor
  rw [hts2]
  dsimp only [X₁, X₂] at hloc_eq hcx_eq hfld_eq hlc_eq hcor_eq htor_eq ⊢
  rw [← hloc_eq, hcx_eq, hfld_eq, hcor_eq, htor_eq]

private theorem cylinderProject_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : E →L[ℝ] E) : cylinderProject J (0 : (ℝ × ℝ) →L[ℝ] E) = 0 := by
  refine ContinuousLinearMap.ext fun w => ?_
  simp [cylinderProject]

private theorem cylinderProject_smul {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : E →L[ℝ] E) (c : ℝ) (M : (ℝ × ℝ) →L[ℝ] E) :
    cylinderProject J ((c : ℝ) • M) = (c : ℝ) • cylinderProject J M := by
  refine ContinuousLinearMap.ext fun w => ?_
  simp only [cylinderProject, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply, _root_.map_smul, ← smul_add, smul_comm (1 / 2 : ℝ) c]

/-- Positive region `1 < z 1` local a.e. Leibniz identity for `weakEquation_blend`. -/
private theorem weakEquation_blend_pos
    {T : FloerTarget} {p_d q_d p_p q_p p_n q_n : FloerEnd T} {k : ℕ} {δ : ℝ}
    {P_d : FloerCylinderPath T p_d q_d} {hP_d : P_d.admissible k δ} {u_d : FloerCylinderMap T p_d q_d}
    {P_p : FloerCylinderPath T p_p q_p} {hP_p : P_p.admissible k δ} {u_p : FloerCylinderMap T p_p q_p}
    (q : FloerEnd T) (Jq : AlmostComplexStructure T.I T.M)
    (a b : ℝ → ℝ) (hb_pos : ∀ s, 1 ≤ s → b s = 0)
    (ha_pos_const : ∃ ca, ∀ s, 1 ≤ s → a s = ca)
    (hpos_H : ∀ s, -2 ≤ s → P_d.H s = P_p.H s)
    (hpos_J : ∀ s, -2 ≤ s → P_d.J s = P_p.J s)
    (hpos_u : ∀ y : PlaneCoord, -2 ≤ y 1 → u_d.outward true y = u_p.outward true y)
    (C_d : FloerConnectionData ⟨T, p_d, q_d, P_d, u_d, k, δ, hP_d⟩)
    (C_p : FloerConnectionData ⟨T, p_p, q_p, P_p, u_p, k, δ, hP_p⟩)
    {ξ_p ξ_n : PlaneCoord → T.E}
    {η_d η_p η_n : PlaneCoord → (PlaneCoord →L[ℝ] T.E)}
    (hwp : FloerWeakEquation C_p .trajectory ξ_p η_p)
    (hwd : FloerWeakEquation C_d .trajectory (fun y => a (y 1) • ξ_p y + b (y 1) • ξ_n y) η_d)
    (z : PlaneCoord) (hgt : 1 < z 1) :
    ∃ r > 0, ∀ᵐ y ∂volume.restrict (ball z r),
      η_d y = a (y 1) • η_p y + b (y 1) • η_n y +
        deriv a (y 1) • projDs q Jq y (ξ_p y) +
        deriv b (y 1) • projDs q Jq y (ξ_n y) := by
  letI := T.σ.manifold
  letI := T.σ.finite
  let X_d : FloerCylinderInput := ⟨T, p_d, q_d, P_d, u_d, k, δ, hP_d⟩
  let X_p : FloerCylinderInput := ⟨T, p_p, q_p, P_p, u_p, k, δ, hP_p⟩
  classical
  let RHS : PlaneCoord → (PlaneCoord →L[ℝ] T.E) := fun y =>
    a (y 1) • η_p y + b (y 1) • η_n y +
      deriv a (y 1) • projDs q Jq y (ξ_p y) +
      deriv b (y 1) • projDs q Jq y (ξ_n y)
  have h1c : Continuous (fun y : PlaneCoord => y 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
  have hsrc_open : IsOpen {y : PlaneCoord | X_d.liftMap y ∈ (extChartAt T.I (X_d.liftMap z)).source} :=
    (isOpen_extChartAt_source (I := T.I) (X_d.liftMap z)).preimage (Norm.continuous_liftMap X_d)
  have hz_src : z ∈ {y : PlaneCoord | X_d.liftMap y ∈ (extChartAt T.I (X_d.liftMap z)).source} :=
    mem_extChartAt_source (I := T.I) _
  let c0 : FloerNormChoice X_d := Classical.choice (Norm.floerNormChoice_nonempty X_d)
  have h0cov : (0 : PlaneCoord) ∈ ⋃ j : Fin c0.m, (c0.patch j).region :=
    c0.covers (show (0 : PlaneCoord) ∈ {y : PlaneCoord | 0 ≤ y 0 ∧ y 0 ≤ 1 ∧ |y 1| ≤ c0.cut} from
      ⟨le_rfl, zero_le_one, by simp [c0.zero_le_cut]⟩)
  let j0 : Fin c0.m := Classical.choose (mem_iUnion.1 h0cov)
  let edim := (c0.patch j0).dim
  let ef := (c0.patch j0).frame
  have hO : IsOpen ({y : PlaneCoord | X_d.liftMap y ∈ (extChartAt T.I (X_d.liftMap z)).source} ∩
      {y : PlaneCoord | 1 < y 1}) := hsrc_open.inter (isOpen_lt continuous_const h1c)
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hO z ⟨hz_src, hgt⟩
  refine ⟨r / 2, half_pos hr, ?_⟩
  have hbr : ∀ w ∈ closedBall z (r / 2),
      X_d.liftMap w ∈ (extChartAt T.I (X_d.liftMap z)).source ∧ 1 < w 1 :=
    fun w hw => hsub (closedBall_subset_ball (by linarith) hw)
  let Pd : FloerPatch X_d :=
    ⟨X_d.liftMap z, edim, ef, ball z (r / 2), isOpen_ball,
      (isCompact_closedBall z (r / 2)).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall,
      fun w hw => (hbr w (closure_ball_subset_closedBall hw)).1⟩
  let Pp : FloerPatch X_p :=
    ⟨X_d.liftMap z, edim, ef, ball z (r / 2), isOpen_ball,
      (isCompact_closedBall z (r / 2)).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall,
      fun w hw => by
        have h1 := hbr w (closure_ball_subset_closedBall hw)
        change u_p.outward true w ∈ (extChartAt T.I (X_d.liftMap z)).source
        rw [← hpos_u w (by linarith [h1.2])]; exact h1.1⟩
  obtain ⟨Up, Vp, hjp⟩ := (hwp Pp).1
  obtain ⟨ca, hca⟩ := ha_pos_const
  have hda0 : ∀ y ∈ ball z (r / 2), deriv a (y 1) = 0 := by
    intro y hy
    have hy1 : 1 < y 1 := (hbr y (ball_subset_closedBall hy)).2
    have hev : a =ᶠ[𝓝 (y 1)] fun _ => ca := by
      filter_upwards [isOpen_Ioi.mem_nhds hy1] with t ht
      exact hca t (le_of_lt ht)
    rw [hev.deriv_eq, deriv_const]
  have hdb0 : ∀ y ∈ ball z (r / 2), deriv b (y 1) = 0 := by
    intro y hy
    have hy1 : 1 < y 1 := (hbr y (ball_subset_closedBall hy)).2
    have hev : b =ᶠ[𝓝 (y 1)] fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_Ioi.mem_nhds hy1] with t ht
      exact hb_pos t (le_of_lt ht)
    rw [hev.deriv_eq, deriv_const]
  have hjd : Pd.IsFirstJet (fun y => a (y 1) • ξ_p y + b (y 1) • ξ_n y) Up (fun d y => ca • Vp d y) := by
    refine ⟨fun d i => ?_, fun d i => ?_⟩
    · refine weakDeriv_congr_both' ?_ EventuallyEq.rfl (hjp.1 d i)
      filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
      have hy1 : 1 < y 1 := (hbr y (ball_subset_closedBall hy)).2
      simp only [FloerPatch.uCoord, FloerCylinderInput.localMap, Pp, Pd, X_p, X_d]
      change ef (extChartAt T.I (X_d.liftMap z) (u_p.outward true y)) i =
        ef (extChartAt T.I (X_d.liftMap z) (u_d.outward true y)) i
      rw [hpos_u y (by linarith)]
    · have hsm := Seminorm.weakDeriv_smul ca (hjp.2 d i)
      refine weakDeriv_congr_both' ?_ ?_ hsm
      · filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
        have hy1 : 1 < y 1 := (hbr y (ball_subset_closedBall hy)).2
        simp only [FloerPatch.vCoord, Pp, Pd, hca (y 1) (le_of_lt hy1), hb_pos (y 1) (le_of_lt hy1),
          zero_smul, add_zero, _root_.map_smul, Pi.smul_apply, smul_eq_mul]
        change ca * ef (X_d.toCoords (X_d.liftMap z) (X_p.liftMap y) (ξ_p y)) i =
          ca * ef (X_d.toCoords (X_d.liftMap z) (X_d.liftMap y) (ξ_p y)) i
        have heq : X_p.liftMap y = X_d.liftMap y := (hpos_u y (by linarith)).symm
        rw [heq]
      · filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y _
        simp only [Pp, Pd, _root_.map_smul, Pi.smul_apply, smul_eq_mul]; rfl
  have hfp := (hwp Pp).2 Up Vp hjp
  have hfd := (hwd Pd).2 Up (fun d y => ca • Vp d y) hjd
  filter_upwards [hfp, hfd, ae_restrict_mem isOpen_ball.measurableSet] with y hyp hyd hyb
  have hy1 : 1 < y 1 := (hbr y (ball_subset_closedBall hyb)).2
  have hysrc : X_d.liftMap y ∈ (extChartAt T.I (X_d.liftMap z)).source :=
    (hbr y (ball_subset_closedBall hyb)).1
  refine ContinuousLinearMap.ext fun v => ?_
  have hinj : ∀ u : T.E,
      X_d.fromCoords (X_d.liftMap z) (extChartAt T.I (X_d.liftMap z) (X_d.liftMap y))
        (X_d.toCoords (X_d.liftMap z) (X_d.liftMap y) u) = u :=
    fun u => FloerConnectionSection.Connection.fromCoords_toCoords X_d (X_d.liftMap z) hysrc.1 u
  have hto : X_d.toCoords (X_d.liftMap z) (X_d.liftMap y) (η_d y v) =
      X_d.toCoords (X_d.liftMap z) (X_d.liftMap y) (RHS y v) := by
    rw [hyd v]
    simp only [RHS, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      hca (y 1) (le_of_lt hy1), hb_pos (y 1) (le_of_lt hy1),
      hda0 y hyb, hdb0 y hyb, zero_smul, add_zero, _root_.map_smul]
    have hvc : Pd.vCoord (fun y => a (y 1) • ξ_p y + b (y 1) • ξ_n y) y =
        ca • Pp.vCoord ξ_p y + (0 : ℝ) • 0 := by
      simp only [FloerPatch.vCoord, hca (y 1) (le_of_lt hy1), hb_pos (y 1) (le_of_lt hy1),
        zero_smul, add_zero, _root_.map_smul]
      have heq : X_d.liftMap y = X_p.liftMap y := hpos_u y (by linarith)
      show ca • X_d.toCoords (X_d.liftMap z) (X_d.liftMap y) (ξ_p y) =
        ca • X_d.toCoords (X_d.liftMap z) (X_p.liftMap y) (ξ_p y)
      rw [heq]
    have hcol : FloerColumns.atPoint (F := X_d) (fun d y => ca • Vp d y) y =
        ca • FloerColumns.atPoint (F := X_p) Vp y + (0 : ℝ) • 0 + 0 + 0 := by
      refine ContinuousLinearMap.ext fun w => ?_
      dsimp only [X_d, X_p]
      simp only [FloerColumns.atPoint, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smul_apply, ContinuousLinearMap.zero_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', zero_smul, add_zero]
      rw [smul_add, smul_comm w.1 ca, smul_comm w.2 ca]
    rw [hvc, hcol, principalValue_linear_blend]
    simp only [zero_smul, cylinderProject_zero, ContinuousLinearMap.zero_apply, add_zero]
    congr 1
    rw [pv_agree C_d C_p (Ioi (1 : ℝ))
      (fun s hs => hpos_H s (by linarith [show 1 < s from hs]))
      (fun s hs => hpos_J s (by linarith [show 1 < s from hs]))
      (fun w hw => hpos_u w (by linarith [show 1 < w 1 from hw]))
      (X_d.liftMap z) y hy1 hysrc]
    refine (hyp v).symm.trans ?_
    have heq_y : X_d.liftMap y = X_p.liftMap y := hpos_u y (by linarith)
    show X_d.toCoords (X_d.liftMap z) (X_p.liftMap y) (η_p y v) =
      X_d.toCoords (X_d.liftMap z) (X_d.liftMap y) (η_p y v)
    rw [heq_y]
  have := congrArg (X_d.fromCoords (X_d.liftMap z) (extChartAt T.I (X_d.liftMap z) (X_d.liftMap y))) hto
  rwa [hinj, hinj] at this

/-- Negative region `z 1 < -1` local a.e. Leibniz identity for `weakEquation_blend`. -/
private theorem weakEquation_blend_neg
    {T : FloerTarget} {p_d q_d p_p q_p p_n q_n : FloerEnd T} {k : ℕ} {δ : ℝ}
    {P_d : FloerCylinderPath T p_d q_d} {hP_d : P_d.admissible k δ} {u_d : FloerCylinderMap T p_d q_d}
    {P_n : FloerCylinderPath T p_n q_n} {hP_n : P_n.admissible k δ} {u_n : FloerCylinderMap T p_n q_n}
    (q : FloerEnd T) (Jq : AlmostComplexStructure T.I T.M)
    (a b : ℝ → ℝ) (ha_neg : ∀ s ≤ -1, a s = 0)
    (hb_neg_const : ∃ cb, ∀ s ≤ -1, b s = cb)
    (hneg_H : ∀ s ≤ 2, P_d.H s = P_n.H s)
    (hneg_J : ∀ s ≤ 2, P_d.J s = P_n.J s)
    (hneg_u : ∀ y : PlaneCoord, y 1 ≤ 2 → u_d.outward true y = u_n.outward true y)
    (C_d : FloerConnectionData ⟨T, p_d, q_d, P_d, u_d, k, δ, hP_d⟩)
    (C_n : FloerConnectionData ⟨T, p_n, q_n, P_n, u_n, k, δ, hP_n⟩)
    {ξ_p ξ_n : PlaneCoord → T.E}
    {η_d η_p η_n : PlaneCoord → (PlaneCoord →L[ℝ] T.E)}
    (hwn : FloerWeakEquation C_n .trajectory ξ_n η_n)
    (hwd : FloerWeakEquation C_d .trajectory (fun y => a (y 1) • ξ_p y + b (y 1) • ξ_n y) η_d)
    (z : PlaneCoord) (hlt : z 1 < -1) :
    ∃ r > 0, ∀ᵐ y ∂volume.restrict (ball z r),
      η_d y = a (y 1) • η_p y + b (y 1) • η_n y +
        deriv a (y 1) • projDs q Jq y (ξ_p y) +
        deriv b (y 1) • projDs q Jq y (ξ_n y) := by
  letI := T.σ.manifold
  letI := T.σ.finite
  let X_d : FloerCylinderInput := ⟨T, p_d, q_d, P_d, u_d, k, δ, hP_d⟩
  let X_n : FloerCylinderInput := ⟨T, p_n, q_n, P_n, u_n, k, δ, hP_n⟩
  classical
  let RHS : PlaneCoord → (PlaneCoord →L[ℝ] T.E) := fun y =>
    a (y 1) • η_p y + b (y 1) • η_n y +
      deriv a (y 1) • projDs q Jq y (ξ_p y) +
      deriv b (y 1) • projDs q Jq y (ξ_n y)
  have h1c : Continuous (fun y : PlaneCoord => y 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
  have hsrc_open : IsOpen {y : PlaneCoord | X_d.liftMap y ∈ (extChartAt T.I (X_d.liftMap z)).source} :=
    (isOpen_extChartAt_source (I := T.I) (X_d.liftMap z)).preimage (Norm.continuous_liftMap X_d)
  have hz_src : z ∈ {y : PlaneCoord | X_d.liftMap y ∈ (extChartAt T.I (X_d.liftMap z)).source} :=
    mem_extChartAt_source (I := T.I) _
  let c0 : FloerNormChoice X_d := Classical.choice (Norm.floerNormChoice_nonempty X_d)
  have h0cov : (0 : PlaneCoord) ∈ ⋃ j : Fin c0.m, (c0.patch j).region :=
    c0.covers (show (0 : PlaneCoord) ∈ {y : PlaneCoord | 0 ≤ y 0 ∧ y 0 ≤ 1 ∧ |y 1| ≤ c0.cut} from
      ⟨le_rfl, zero_le_one, by simp [c0.zero_le_cut]⟩)
  let j0 : Fin c0.m := Classical.choose (mem_iUnion.1 h0cov)
  let edim := (c0.patch j0).dim
  let ef := (c0.patch j0).frame
  have hO : IsOpen ({y : PlaneCoord | X_d.liftMap y ∈ (extChartAt T.I (X_d.liftMap z)).source} ∩
      {y : PlaneCoord | y 1 < -1}) := hsrc_open.inter (isOpen_lt h1c continuous_const)
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hO z ⟨hz_src, hlt⟩
  refine ⟨r / 2, half_pos hr, ?_⟩
  have hbr : ∀ w ∈ closedBall z (r / 2),
      X_d.liftMap w ∈ (extChartAt T.I (X_d.liftMap z)).source ∧ w 1 < -1 :=
    fun w hw => hsub (closedBall_subset_ball (by linarith) hw)
  let Pd : FloerPatch X_d :=
    ⟨X_d.liftMap z, edim, ef, ball z (r / 2), isOpen_ball,
      (isCompact_closedBall z (r / 2)).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall,
      fun w hw => (hbr w (closure_ball_subset_closedBall hw)).1⟩
  let Pn : FloerPatch X_n :=
    ⟨X_d.liftMap z, edim, ef, ball z (r / 2), isOpen_ball,
      (isCompact_closedBall z (r / 2)).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall,
      fun w hw => by
        have h1 := hbr w (closure_ball_subset_closedBall hw)
        change u_n.outward true w ∈ (extChartAt T.I (X_d.liftMap z)).source
        rw [← hneg_u w (by linarith [h1.2])]; exact h1.1⟩
  obtain ⟨Un, Vn, hjn⟩ := (hwn Pn).1
  obtain ⟨cb, hcb⟩ := hb_neg_const
  have hda0 : ∀ y ∈ ball z (r / 2), deriv a (y 1) = 0 := by
    intro y hy
    have hy1 : y 1 < -1 := (hbr y (ball_subset_closedBall hy)).2
    have hev : a =ᶠ[𝓝 (y 1)] fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_Iio.mem_nhds hy1] with t ht
      exact ha_neg t (le_of_lt ht)
    rw [hev.deriv_eq, deriv_const]
  have hdb0 : ∀ y ∈ ball z (r / 2), deriv b (y 1) = 0 := by
    intro y hy
    have hy1 : y 1 < -1 := (hbr y (ball_subset_closedBall hy)).2
    have hev : b =ᶠ[𝓝 (y 1)] fun _ => cb := by
      filter_upwards [isOpen_Iio.mem_nhds hy1] with t ht
      exact hcb t (le_of_lt ht)
    rw [hev.deriv_eq, deriv_const]
  have hjd : Pd.IsFirstJet (fun y => a (y 1) • ξ_p y + b (y 1) • ξ_n y) Un (fun d y => cb • Vn d y) := by
    refine ⟨fun d i => ?_, fun d i => ?_⟩
    · refine weakDeriv_congr_both' ?_ EventuallyEq.rfl (hjn.1 d i)
      filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
      have hy1 : y 1 < -1 := (hbr y (ball_subset_closedBall hy)).2
      simp only [FloerPatch.uCoord, FloerCylinderInput.localMap, Pn, Pd, X_n, X_d]
      change ef (extChartAt T.I (X_d.liftMap z) (u_n.outward true y)) i =
        ef (extChartAt T.I (X_d.liftMap z) (u_d.outward true y)) i
      rw [hneg_u y (by linarith)]
    · have hsm := Seminorm.weakDeriv_smul cb (hjn.2 d i)
      refine weakDeriv_congr_both' ?_ ?_ hsm
      · filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
        have hy1 : y 1 < -1 := (hbr y (ball_subset_closedBall hy)).2
        simp only [FloerPatch.vCoord, Pn, Pd, ha_neg (y 1) (le_of_lt hy1), hcb (y 1) (le_of_lt hy1),
          zero_smul, zero_add, _root_.map_smul, Pi.smul_apply, smul_eq_mul]
        change cb * ef (X_d.toCoords (X_d.liftMap z) (X_n.liftMap y) (ξ_n y)) i =
          cb * ef (X_d.toCoords (X_d.liftMap z) (X_d.liftMap y) (ξ_n y)) i
        have heq : X_n.liftMap y = X_d.liftMap y := (hneg_u y (by linarith)).symm
        rw [heq]
      · filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y _
        simp only [Pn, Pd, _root_.map_smul, Pi.smul_apply, smul_eq_mul]; rfl
  have hfn := (hwn Pn).2 Un Vn hjn
  have hfd := (hwd Pd).2 Un (fun d y => cb • Vn d y) hjd
  filter_upwards [hfn, hfd, ae_restrict_mem isOpen_ball.measurableSet] with y hyn hyd hyb
  have hy1 : y 1 < -1 := (hbr y (ball_subset_closedBall hyb)).2
  have hysrc : X_d.liftMap y ∈ (extChartAt T.I (X_d.liftMap z)).source :=
    (hbr y (ball_subset_closedBall hyb)).1
  refine ContinuousLinearMap.ext fun v => ?_
  have hinj : ∀ u : T.E,
      X_d.fromCoords (X_d.liftMap z) (extChartAt T.I (X_d.liftMap z) (X_d.liftMap y))
        (X_d.toCoords (X_d.liftMap z) (X_d.liftMap y) u) = u :=
    fun u => FloerConnectionSection.Connection.fromCoords_toCoords X_d (X_d.liftMap z) hysrc.1 u
  have hto : X_d.toCoords (X_d.liftMap z) (X_d.liftMap y) (η_d y v) =
      X_d.toCoords (X_d.liftMap z) (X_d.liftMap y) (RHS y v) := by
    rw [hyd v]
    simp only [RHS, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ha_neg (y 1) (le_of_lt hy1), hcb (y 1) (le_of_lt hy1),
      hda0 y hyb, hdb0 y hyb, zero_smul, zero_add, add_zero, _root_.map_smul]
    have hvc : Pd.vCoord (fun y => a (y 1) • ξ_p y + b (y 1) • ξ_n y) y =
        (0 : ℝ) • 0 + cb • Pn.vCoord ξ_n y := by
      simp only [FloerPatch.vCoord, ha_neg (y 1) (le_of_lt hy1), hcb (y 1) (le_of_lt hy1),
        zero_smul, zero_add, _root_.map_smul]
      have heq : X_d.liftMap y = X_n.liftMap y := hneg_u y (by linarith)
      show cb • X_d.toCoords (X_d.liftMap z) (X_d.liftMap y) (ξ_n y) =
        cb • X_d.toCoords (X_d.liftMap z) (X_n.liftMap y) (ξ_n y)
      rw [heq]
    have hcol : FloerColumns.atPoint (F := X_d) (fun d y => cb • Vn d y) y =
        (0 : ℝ) • 0 + cb • FloerColumns.atPoint (F := X_n) Vn y + 0 + 0 := by
      refine ContinuousLinearMap.ext fun w => ?_
      dsimp only [X_d, X_n]
      simp only [FloerColumns.atPoint, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smul_apply, ContinuousLinearMap.zero_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', zero_smul, zero_add, add_zero]
      rw [smul_add, smul_comm w.1 cb, smul_comm w.2 cb]
    rw [hvc, hcol, principalValue_linear_blend]
    simp only [zero_smul, cylinderProject_zero, ContinuousLinearMap.zero_apply, zero_add, add_zero]
    congr 1
    rw [pv_agree C_d C_n (Iio (-1 : ℝ))
      (fun s hs => hneg_H s (by linarith [show s < -1 from hs]))
      (fun s hs => hneg_J s (by linarith [show s < -1 from hs]))
      (fun w hw => hneg_u w (by linarith [show w 1 < -1 from hw]))
      (X_d.liftMap z) y hy1 hysrc]
    refine (hyn v).symm.trans ?_
    have heq_y : X_d.liftMap y = X_n.liftMap y := hneg_u y (by linarith)
    show X_d.toCoords (X_d.liftMap z) (X_n.liftMap y) (η_n y v) =
      X_d.toCoords (X_d.liftMap z) (X_d.liftMap y) (η_n y v)
    rw [heq_y]
  have := congrArg (X_d.fromCoords (X_d.liftMap z) (extChartAt T.I (X_d.liftMap z) (X_d.liftMap y))) hto
  rwa [hinj, hinj] at this

/-- Middle neck `-2 < z 1 < 2` local a.e. Leibniz identity for `weakEquation_blend`. -/
private theorem weakEquation_blend_neck
    {T : FloerTarget} {p_d q_d p_p q_p p_n q_n : FloerEnd T} {k : ℕ} {δ : ℝ}
    {P_d : FloerCylinderPath T p_d q_d} {hP_d : P_d.admissible k δ} {u_d : FloerCylinderMap T p_d q_d}
    {P_p : FloerCylinderPath T p_p q_p} {hP_p : P_p.admissible k δ} {u_p : FloerCylinderMap T p_p q_p}
    {P_n : FloerCylinderPath T p_n q_n} {hP_n : P_n.admissible k δ} {u_n : FloerCylinderMap T p_n q_n}
    (q : FloerEnd T) (Jq : AlmostComplexStructure T.I T.M)
    (a b : ℝ → ℝ) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hpos_H : ∀ s, -2 ≤ s → P_d.H s = P_p.H s)
    (hpos_J : ∀ s, -2 ≤ s → P_d.J s = P_p.J s)
    (hpos_u : ∀ y : PlaneCoord, -2 ≤ y 1 → u_d.outward true y = u_p.outward true y)
    (hneg_H : ∀ s ≤ 2, P_d.H s = P_n.H s)
    (hneg_J : ∀ s ≤ 2, P_d.J s = P_n.J s)
    (hneg_u : ∀ y : PlaneCoord, y 1 ≤ 2 → u_d.outward true y = u_n.outward true y)
    (hneck_J : ∀ s, -2 ≤ s → s ≤ 2 → P_d.J s = Jq)
    (hneck_u : ∀ y : PlaneCoord, -2 ≤ y 1 → y 1 ≤ 2 → u_d.outward true y = q.loop (y 0 : FloerTime))
    (C_d : FloerConnectionData ⟨T, p_d, q_d, P_d, u_d, k, δ, hP_d⟩)
    (C_p : FloerConnectionData ⟨T, p_p, q_p, P_p, u_p, k, δ, hP_p⟩)
    (C_n : FloerConnectionData ⟨T, p_n, q_n, P_n, u_n, k, δ, hP_n⟩)
    {ξ_p ξ_n : PlaneCoord → T.E}
    {η_d η_p η_n : PlaneCoord → (PlaneCoord →L[ℝ] T.E)}
    (hwp : FloerWeakEquation C_p .trajectory ξ_p η_p)
    (hwn : FloerWeakEquation C_n .trajectory ξ_n η_n)
    (hwd : FloerWeakEquation C_d .trajectory (fun y => a (y 1) • ξ_p y + b (y 1) • ξ_n y) η_d)
    (z : PlaneCoord) (hz_mid : -2 < z 1 ∧ z 1 < 2) :
    ∃ r > 0, ∀ᵐ y ∂volume.restrict (ball z r),
      η_d y = a (y 1) • η_p y + b (y 1) • η_n y +
        deriv a (y 1) • projDs q Jq y (ξ_p y) +
        deriv b (y 1) • projDs q Jq y (ξ_n y) := by
  letI := T.σ.manifold
  letI := T.σ.finite
  let X_d : FloerCylinderInput := ⟨T, p_d, q_d, P_d, u_d, k, δ, hP_d⟩
  let X_p : FloerCylinderInput := ⟨T, p_p, q_p, P_p, u_p, k, δ, hP_p⟩
  let X_n : FloerCylinderInput := ⟨T, p_n, q_n, P_n, u_n, k, δ, hP_n⟩
  classical
  let RHS : PlaneCoord → (PlaneCoord →L[ℝ] T.E) := fun y =>
    a (y 1) • η_p y + b (y 1) • η_n y +
      deriv a (y 1) • projDs q Jq y (ξ_p y) +
      deriv b (y 1) • projDs q Jq y (ξ_n y)
  have h1c : Continuous (fun y : PlaneCoord => y 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
  have hsrc_open : IsOpen {y : PlaneCoord | X_d.liftMap y ∈ (extChartAt T.I (X_d.liftMap z)).source} :=
    (isOpen_extChartAt_source (I := T.I) (X_d.liftMap z)).preimage (Norm.continuous_liftMap X_d)
  have hz_src : z ∈ {y : PlaneCoord | X_d.liftMap y ∈ (extChartAt T.I (X_d.liftMap z)).source} :=
    mem_extChartAt_source (I := T.I) _
  let c0 : FloerNormChoice X_d := Classical.choice (Norm.floerNormChoice_nonempty X_d)
  have h0cov : (0 : PlaneCoord) ∈ ⋃ j : Fin c0.m, (c0.patch j).region :=
    c0.covers (show (0 : PlaneCoord) ∈ {y : PlaneCoord | 0 ≤ y 0 ∧ y 0 ≤ 1 ∧ |y 1| ≤ c0.cut} from
      ⟨le_rfl, zero_le_one, by simp [c0.zero_le_cut]⟩)
  let j0 : Fin c0.m := Classical.choose (mem_iUnion.1 h0cov)
  let edim := (c0.patch j0).dim
  let ef := (c0.patch j0).frame
  have hO : IsOpen ({y : PlaneCoord | X_d.liftMap y ∈ (extChartAt T.I (X_d.liftMap z)).source} ∩
      ({y : PlaneCoord | -2 < y 1} ∩ {y : PlaneCoord | y 1 < 2})) :=
    hsrc_open.inter ((isOpen_lt continuous_const h1c).inter (isOpen_lt h1c continuous_const))
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hO z ⟨hz_src, hz_mid⟩
  refine ⟨r / 2, half_pos hr, ?_⟩
  have hbr : ∀ w ∈ closedBall z (r / 2),
      X_d.liftMap w ∈ (extChartAt T.I (X_d.liftMap z)).source ∧ -2 < w 1 ∧ w 1 < 2 :=
    fun w hw => hsub (closedBall_subset_ball (by linarith) hw)
  let Pd : FloerPatch X_d :=
    ⟨X_d.liftMap z, edim, ef, ball z (r / 2), isOpen_ball,
      (isCompact_closedBall z (r / 2)).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall,
      fun w hw => (hbr w (closure_ball_subset_closedBall hw)).1⟩
  let Pp : FloerPatch X_p :=
    ⟨X_d.liftMap z, edim, ef, ball z (r / 2), isOpen_ball,
      (isCompact_closedBall z (r / 2)).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall,
      fun w hw => by
        have h1 := hbr w (closure_ball_subset_closedBall hw)
        change u_p.outward true w ∈ (extChartAt T.I (X_d.liftMap z)).source
        rw [← hpos_u w (le_of_lt h1.2.1)]; exact h1.1⟩
  let Pn : FloerPatch X_n :=
    ⟨X_d.liftMap z, edim, ef, ball z (r / 2), isOpen_ball,
      (isCompact_closedBall z (r / 2)).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall,
      fun w hw => by
        have h1 := hbr w (closure_ball_subset_closedBall hw)
        change u_n.outward true w ∈ (extChartAt T.I (X_d.liftMap z)).source
        rw [← hneg_u w (le_of_lt h1.2.2)]; exact h1.1⟩
  obtain ⟨Up, Vp, hjp⟩ := (hwp Pp).1
  obtain ⟨Un, Vn, hjn⟩ := (hwn Pn).1
  have hUn_eq : ∀ d, Un d =ᵐ[volume.restrict (ball z (r / 2))] Up d := by
    intro d
    have hcomp : ∀ i, (fun y => ef (Un d y) i) =ᵐ[volume.restrict (ball z (r / 2))]
        fun y => ef (Up d y) i := by
      intro i
      have hu_eq : (fun y => ef (Pn.uCoord y) i) =ᵐ[volume.restrict (ball z (r / 2))]
          fun y => ef (Pp.uCoord y) i := by
        filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
        have h1 := hbr y (ball_subset_closedBall hy)
        change ef (extChartAt T.I (X_d.liftMap z) (u_n.outward true y)) i =
          ef (extChartAt T.I (X_d.liftMap z) (u_p.outward true y)) i
        rw [← hneg_u y (le_of_lt h1.2.2), hpos_u y (le_of_lt h1.2.1)]
      exact FloerThickening.Bridge.weak_unique isOpen_ball
        (weakDeriv_congr_both' hu_eq EventuallyEq.rfl (hjn.1 d i)) (hjp.1 d i)
    filter_upwards [ae_all_iff.2 hcomp] with y hy
    exact ef.injective (funext hy)
  let Vd : FloerColumns X_d := fun d y =>
    a (y 1) • Vp d y + b (y 1) • Vn d y +
      (if d = 1 then deriv a (y 1) • Pd.vCoord ξ_p y + deriv b (y 1) • Pd.vCoord ξ_n y else 0)
  have hjd : Pd.IsFirstJet (fun y => a (y 1) • ξ_p y + b (y 1) • ξ_n y) Up Vd := by
    refine ⟨fun d i => ?_, fun d i => ?_⟩
    · refine weakDeriv_congr_both' ?_ EventuallyEq.rfl (hjp.1 d i)
      filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
      have h1 := hbr y (ball_subset_closedBall hy)
      change ef (extChartAt T.I (X_d.liftMap z) (u_p.outward true y)) i =
        ef (extChartAt T.I (X_d.liftMap z) (u_d.outward true y)) i
      rw [hpos_u y (le_of_lt h1.2.1)]
    · have h1 := weakDeriv_mul_smooth_axis isOpen_ball ha (hjp.2 d i)
      have h2 := weakDeriv_mul_smooth_axis isOpen_ball hb (hjn.2 d i)
      have hsum := weakDeriv_add' isOpen_ball h1 h2
      refine weakDeriv_congr_both' ?_ ?_ hsum
      · filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
        have h1' := hbr y (ball_subset_closedBall hy)
        have heqp : X_p.liftMap y = X_d.liftMap y := (hpos_u y (le_of_lt h1'.2.1)).symm
        have heqn : X_n.liftMap y = X_d.liftMap y := (hneg_u y (le_of_lt h1'.2.2)).symm
        show a (y 1) * ef (X_d.toCoords (X_d.liftMap z) (X_p.liftMap y) (ξ_p y)) i +
            b (y 1) * ef (X_d.toCoords (X_d.liftMap z) (X_n.liftMap y) (ξ_n y)) i =
          ef (X_d.toCoords (X_d.liftMap z) (X_d.liftMap y) (a (y 1) • ξ_p y + b (y 1) • ξ_n y)) i
        rw [heqp, heqn, map_add, _root_.map_smul, _root_.map_smul, map_add,
          _root_.map_smul, _root_.map_smul]
        rfl
      · filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
        have h1' := hbr y (ball_subset_closedBall hy)
        have heqp : X_p.liftMap y = X_d.liftMap y := (hpos_u y (le_of_lt h1'.2.1)).symm
        have heqn : X_n.liftMap y = X_d.liftMap y := (hneg_u y (le_of_lt h1'.2.2)).symm
        show a (y 1) * ef (Vp d y) i +
            (if d = 1 then deriv a (y 1) * ef (X_d.toCoords (X_d.liftMap z) (X_p.liftMap y) (ξ_p y)) i else 0) +
            (b (y 1) * ef (Vn d y) i +
              if d = 1 then deriv b (y 1) * ef (X_d.toCoords (X_d.liftMap z) (X_n.liftMap y) (ξ_n y)) i else 0) =
          ef (a (y 1) • Vp d y + b (y 1) • Vn d y +
            if d = 1 then deriv a (y 1) • X_d.toCoords (X_d.liftMap z) (X_d.liftMap y) (ξ_p y) +
              deriv b (y 1) • X_d.toCoords (X_d.liftMap z) (X_d.liftMap y) (ξ_n y) else 0) i
        rw [heqp, heqn]
        split_ifs <;> simp [map_add, _root_.map_smul] <;> ring
  have hfp := (hwp Pp).2 Up Vp hjp
  have hfn := (hwn Pn).2 Un Vn hjn
  have hfd := (hwd Pd).2 Up Vd hjd
  filter_upwards [hfp, hfn, hfd, hUn_eq 0, hUn_eq 1, ae_restrict_mem isOpen_ball.measurableSet]
    with y hyp hyn hyd hU0 hU1 hyb
  have h1' := hbr y (ball_subset_closedBall hyb)
  have hysrc := h1'.1
  refine ContinuousLinearMap.ext fun v => ?_
  have hinj : ∀ u : T.E,
      X_d.fromCoords (X_d.liftMap z) (extChartAt T.I (X_d.liftMap z) (X_d.liftMap y))
        (X_d.toCoords (X_d.liftMap z) (X_d.liftMap y) u) = u :=
    fun u => FloerConnectionSection.Connection.fromCoords_toCoords X_d (X_d.liftMap z) hysrc.1 u
  have hto : X_d.toCoords (X_d.liftMap z) (X_d.liftMap y) (η_d y v) =
      X_d.toCoords (X_d.liftMap z) (X_d.liftMap y) (RHS y v) := by
    rw [hyd v]
    let L₁ : (ℝ × ℝ) →L[ℝ] T.E :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv a (y 1) • Pd.vCoord ξ_p y)
    let L₂ : (ℝ × ℝ) →L[ℝ] T.E :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv b (y 1) • Pd.vCoord ξ_n y)
    have hvc : Pd.vCoord (fun y => a (y 1) • ξ_p y + b (y 1) • ξ_n y) y =
        a (y 1) • Pd.vCoord ξ_p y + b (y 1) • Pd.vCoord ξ_n y := by
      simp [FloerPatch.vCoord, map_add, _root_.map_smul]
    have hcol : FloerColumns.atPoint (F := X_d) Vd y =
        a (y 1) • FloerColumns.atPoint (F := X_p) Vp y +
        b (y 1) • FloerColumns.atPoint (F := X_n) Vn y + L₁ + L₂ := by
      refine ContinuousLinearMap.ext fun w => ?_
      dsimp only [X_d, X_p, X_n]
      simp only [FloerColumns.atPoint, Vd, L₁, L₂, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) = 1 from rfl, ↓reduceIte, add_zero]
      simp only [smul_add]
      rw [smul_comm w.1 (a (y 1)), smul_comm w.1 (b (y 1)),
        smul_comm w.2 (a (y 1)), smul_comm w.2 (b (y 1))]
      abel
    rw [hvc, hcol, principalValue_linear_blend]
    have hUeq : FloerColumns.atPoint (F := X_d) Up y = FloerColumns.atPoint (F := X_n) Un y := by
      refine ContinuousLinearMap.ext fun w => ?_
      simp only [FloerColumns.atPoint, hU0, hU1]
    have hkey : ∀ (m₁ m₂ : T.M) (hm : m₁ = m₂) (w : T.E),
        (mfderiv T.I 𝓘(ℝ, T.E) (extChartAt T.I (X_d.liftMap z)) m₁ w : T.E) =
        (mfderiv T.I 𝓘(ℝ, T.E) (extChartAt T.I (X_d.liftMap z)) m₂ w : T.E) := by
      rintro m _ rfl _; rfl
    have hterm1 : floerPrincipalValue C_d .trajectory (X_d.liftMap z) (floerTS y)
        (Pd.vCoord ξ_p y) (FloerColumns.atPoint (F := X_d) Up y)
        (FloerColumns.atPoint (F := X_p) Vp y) (floerTS v) =
        X_d.toCoords (X_d.liftMap z) (X_d.liftMap y) (η_p y v) := by
      rw [pv_agree C_d C_p (Ioo (-2 : ℝ) 2)
        (fun s hs => hpos_H s (le_of_lt hs.1))
        (fun s hs => hpos_J s (le_of_lt hs.1))
        (fun w hw => hpos_u w (le_of_lt hw.1))
        (X_d.liftMap z) y h1'.2 hysrc]
      have hvp : Pd.vCoord ξ_p y = Pp.vCoord ξ_p y := hkey _ _ (hpos_u y (le_of_lt h1'.2.1)) _
      rw [hvp]
      refine (hyp v).symm.trans ?_
      exact (hkey _ _ (hpos_u y (le_of_lt h1'.2.1)) _).symm
    have hterm2 : floerPrincipalValue C_d .trajectory (X_d.liftMap z) (floerTS y)
        (Pd.vCoord ξ_n y) (FloerColumns.atPoint (F := X_d) Up y)
        (FloerColumns.atPoint (F := X_n) Vn y) (floerTS v) =
        X_d.toCoords (X_d.liftMap z) (X_d.liftMap y) (η_n y v) := by
      rw [hUeq, pv_agree C_d C_n (Ioo (-2 : ℝ) 2)
        (fun s hs => hneg_H s (le_of_lt hs.2))
        (fun s hs => hneg_J s (le_of_lt hs.2))
        (fun w hw => hneg_u w (le_of_lt hw.2))
        (X_d.liftMap z) y h1'.2 hysrc]
      have hvn : Pd.vCoord ξ_n y = Pn.vCoord ξ_n y := hkey _ _ (hneg_u y (le_of_lt h1'.2.2)) _
      rw [hvn]
      refine (hyn v).symm.trans ?_
      exact (hkey _ _ (hneg_u y (le_of_lt h1'.2.2)) _).symm
    have hL₁ : cylinderProject (X_d.complexAt (floerTS y).2 (X_d.liftMap z)
        (X_d.localMap (X_d.liftMap z) (floerTS y))) L₁ (floerTS v) =
        deriv a (y 1) • X_d.toCoords (X_d.liftMap z) (X_d.liftMap y)
          (projDs q Jq y (ξ_p y) v) := by
      have hL₁_sm : L₁ = deriv a (y 1) • ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (Pd.vCoord ξ_p y)) := by
        refine ContinuousLinearMap.ext fun w => ?_
        simp only [L₁, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply,
          ContinuousLinearMap.coe_snd']
        exact smul_comm w.2 (deriv a (y 1)) _
      rw [hL₁_sm, cylinderProject_smul, ContinuousLinearMap.smul_apply]
      have hproj := projDs_toCoords (P' := P_d) (hP' := hP_d) (u' := u_d) q Jq (X_d.liftMap z) y hysrc
        (hneck_J (y 1) (le_of_lt h1'.2.1) (le_of_lt h1'.2.2))
        (hneck_u y (le_of_lt h1'.2.1) (le_of_lt h1'.2.2)) (ξ_p y) v
      exact congrArg (deriv a (y 1) • ·) hproj.symm
    have hL₂ : cylinderProject (X_d.complexAt (floerTS y).2 (X_d.liftMap z)
        (X_d.localMap (X_d.liftMap z) (floerTS y))) L₂ (floerTS v) =
        deriv b (y 1) • X_d.toCoords (X_d.liftMap z) (X_d.liftMap y)
          (projDs q Jq y (ξ_n y) v) := by
      have hL₂_sm : L₂ = deriv b (y 1) • ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (Pd.vCoord ξ_n y)) := by
        refine ContinuousLinearMap.ext fun w => ?_
        simp only [L₂, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply,
          ContinuousLinearMap.coe_snd']
        exact smul_comm w.2 (deriv b (y 1)) _
      rw [hL₂_sm, cylinderProject_smul, ContinuousLinearMap.smul_apply]
      have hproj := projDs_toCoords (P' := P_d) (hP' := hP_d) (u' := u_d) q Jq (X_d.liftMap z) y hysrc
        (hneck_J (y 1) (le_of_lt h1'.2.1) (le_of_lt h1'.2.2))
        (hneck_u y (le_of_lt h1'.2.1) (le_of_lt h1'.2.2)) (ξ_n y) v
      exact congrArg (deriv b (y 1) • ·) hproj.symm
    rw [hterm1, hterm2, hL₁, hL₂]
    simp only [RHS, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      map_add, _root_.map_smul]
  have := congrArg (X_d.fromCoords (X_d.liftMap z) (extChartAt T.I (X_d.liftMap z) (X_d.liftMap y))) hto
  rwa [hinj, hinj] at this

/-- Pointwise a.e. Leibniz identity for a smooth `y 1`-blending across a neck where the three
Floer data agree with `(q.loop, q.H, Jq)`. -/
private theorem weakEquation_blend
    {T : FloerTarget} {p_d q_d p_p q_p p_n q_n : FloerEnd T} {k : ℕ} {δ : ℝ}
    {P_d : FloerCylinderPath T p_d q_d} {hP_d : P_d.admissible k δ} {u_d : FloerCylinderMap T p_d q_d}
    {P_p : FloerCylinderPath T p_p q_p} {hP_p : P_p.admissible k δ} {u_p : FloerCylinderMap T p_p q_p}
    {P_n : FloerCylinderPath T p_n q_n} {hP_n : P_n.admissible k δ} {u_n : FloerCylinderMap T p_n q_n}
    (q : FloerEnd T) (Jq : AlmostComplexStructure T.I T.M)
    (a b : ℝ → ℝ) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (ha_neg : ∀ s ≤ -1, a s = 0) (hb_pos : ∀ s, 1 ≤ s → b s = 0)
    (ha_pos_const : ∃ ca, ∀ s, 1 ≤ s → a s = ca)
    (hb_neg_const : ∃ cb, ∀ s ≤ -1, b s = cb)
    (hpos_H : ∀ s, -2 ≤ s → P_d.H s = P_p.H s)
    (hpos_J : ∀ s, -2 ≤ s → P_d.J s = P_p.J s)
    (hpos_u : ∀ y : PlaneCoord, -2 ≤ y 1 → u_d.outward true y = u_p.outward true y)
    (hneg_H : ∀ s ≤ 2, P_d.H s = P_n.H s)
    (hneg_J : ∀ s ≤ 2, P_d.J s = P_n.J s)
    (hneg_u : ∀ y : PlaneCoord, y 1 ≤ 2 → u_d.outward true y = u_n.outward true y)
    (hneck_J : ∀ s, -2 ≤ s → s ≤ 2 → P_d.J s = Jq)
    (hneck_u : ∀ y : PlaneCoord, -2 ≤ y 1 → y 1 ≤ 2 → u_d.outward true y = q.loop (y 0 : FloerTime))
    (C_d : FloerConnectionData ⟨T, p_d, q_d, P_d, u_d, k, δ, hP_d⟩)
    (C_p : FloerConnectionData ⟨T, p_p, q_p, P_p, u_p, k, δ, hP_p⟩)
    (C_n : FloerConnectionData ⟨T, p_n, q_n, P_n, u_n, k, δ, hP_n⟩)
    {ξ_p ξ_n : PlaneCoord → T.E}
    {η_d η_p η_n : PlaneCoord → (PlaneCoord →L[ℝ] T.E)}
    (hwp : FloerWeakEquation C_p .trajectory ξ_p η_p)
    (hwn : FloerWeakEquation C_n .trajectory ξ_n η_n)
    (hwd : FloerWeakEquation C_d .trajectory (fun y => a (y 1) • ξ_p y + b (y 1) • ξ_n y) η_d) :
    ∀ᵐ y : PlaneCoord,
      η_d y = a (y 1) • η_p y + b (y 1) • η_n y +
        deriv a (y 1) • projDs q Jq y (ξ_p y) +
        deriv b (y 1) • projDs q Jq y (ξ_n y) := by
  classical
  let RHS : PlaneCoord → (PlaneCoord →L[ℝ] T.E) := fun y =>
    a (y 1) • η_p y + b (y 1) • η_n y +
      deriv a (y 1) • projDs q Jq y (ξ_p y) +
      deriv b (y 1) • projDs q Jq y (ξ_n y)
  have hlocal : ∀ z : PlaneCoord, ∃ r > 0, ∀ᵐ y ∂volume.restrict (ball z r), η_d y = RHS y := by
    intro z
    by_cases hgt : 1 < z 1
    · exact weakEquation_blend_pos (p_n := p_n) (q_n := q_n) q Jq a b hb_pos ha_pos_const
        hpos_H hpos_J hpos_u C_d C_p hwp hwd z hgt
    · by_cases hlt : z 1 < -1
      · exact weakEquation_blend_neg (p_p := p_p) (q_p := q_p) q Jq a b ha_neg hb_neg_const
          hneg_H hneg_J hneg_u C_d C_n hwn hwd z hlt
      · exact weakEquation_blend_neck q Jq a b ha hb hpos_H hpos_J hpos_u hneg_H hneg_J hneg_u
          hneck_J hneck_u C_d C_p C_n hwp hwn hwd z ⟨by linarith, by linarith⟩
  -- Patch countably many compact balls `closedBall 0 (n + 1)` covering `PlaneCoord`
  choose r hr0 hball using hlocal
  have hbn : ∀ n : ℕ, ∀ᵐ y ∂volume.restrict (closedBall (0 : PlaneCoord) (n + 1)), η_d y = RHS y := by
    intro n
    obtain ⟨t, ht⟩ := (isCompact_closedBall (0 : PlaneCoord) (n + 1)).elim_finite_subcover
      (fun z : PlaneCoord => ball z (r z)) (fun _ => isOpen_ball)
      (fun y _ => mem_iUnion.2 ⟨y, mem_ball_self (hr0 y)⟩)
    refine ae_restrict_of_ae_restrict_of_subset ht ?_
    have hunion : ∀ s : Finset PlaneCoord, ∀ᵐ y ∂volume.restrict (⋃ z ∈ s, ball z (r z)), η_d y = RHS y := by
      intro s
      induction s using Finset.induction with
      | empty => simp
      | @insert z s _ ih =>
        rw [Finset.set_biUnion_insert, ae_restrict_union_iff]
        exact ⟨hball z, ih⟩
    exact hunion t
  have hmem_n : ∀ n : ℕ, ∀ᵐ y ∂volume, y ∈ closedBall (0 : PlaneCoord) (n + 1) → η_d y = RHS y := fun n =>
    (ae_restrict_iff' Metric.isClosed_ball.measurableSet).1 (hbn n)
  filter_upwards [ae_all_iff.2 hmem_n] with y hy
  refine hy (Nat.ceil ‖y‖) ?_
  rw [mem_closedBall_zero_iff]
  linarith [Nat.le_ceil ‖y‖]

/-! ### 3. The conjugated commutator and its exact representative formula -/

/-- The conjugated commutator `Ψ⁻¹ ∘ (D₃ × Dq) ∘ Φ - (D₁ × D₂)`. -/
def conjComm {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    {nd : NeckGluingData T p q r k δ} (rs : RotationSystem nd) :
    (rs.W₁ × rs.W₂) →L[ℝ] (rs.Y₁ × rs.Y₂) :=
  (rs.Ψ.symm : (rs.Y₃ × rs.Yq) →L[ℝ] (rs.Y₁ × rs.Y₂)).comp
    ((rs.D₃.prodMap rs.Dq).comp (rs.Φ : (rs.W₁ × rs.W₂) →L[ℝ] (rs.W₃ × rs.Wq))) -
  rs.D₁.prodMap rs.D₂

private theorem rot_comm_alg₁ {E : Type*} [AddCommGroup E] [Module ℝ E]
    (c s θ' : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (e₁ e₂ p₁ p₂ : E) :
    c • (c • e₁ + s • e₂ + -(s * θ') • p₁ + (c * θ') • p₂) +
      (-s) • (c • e₂ + (-s) • e₁ + -(s * θ') • p₂ + -(c * θ') • p₁) - e₁ = θ' • p₂ := by
  have h1 : c * c + s * s = 1 := by nlinarith
  have h2 : c * (c * θ') + s * (s * θ') = θ' := by linear_combination θ' * hcs
  calc c • (c • e₁ + s • e₂ + -(s * θ') • p₁ + (c * θ') • p₂) +
        (-s) • (c • e₂ + (-s) • e₁ + -(s * θ') • p₂ + -(c * θ') • p₁) - e₁
      = (c * c + s * s - 1) • e₁ + (c * s - s * c) • e₂ +
        (-(c * (s * θ')) + s * (c * θ')) • p₁ + (c * (c * θ') + s * (s * θ')) • p₂ := by module
    _ = θ' • p₂ := by
        rw [show c * c + s * s - 1 = 0 by linarith, show c * s - s * c = 0 by ring,
          show -(c * (s * θ')) + s * (c * θ') = 0 by ring, h2]
        simp

private theorem rot_comm_alg₂ {E : Type*} [AddCommGroup E] [Module ℝ E]
    (c s θ' : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (e₁ e₂ p₁ p₂ : E) :
    s • (c • e₁ + s • e₂ + -(s * θ') • p₁ + (c * θ') • p₂) +
      c • (c • e₂ + (-s) • e₁ + -(s * θ') • p₂ + -(c * θ') • p₁) - e₂ = (-θ') • p₁ := by
  have h1 : s * s + c * c = 1 := by nlinarith
  have h2 : -(s * (s * θ')) - c * (c * θ') = -θ' := by linear_combination -θ' * hcs
  calc s • (c • e₁ + s • e₂ + -(s * θ') • p₁ + (c * θ') • p₂) +
        c • (c • e₂ + (-s) • e₁ + -(s * θ') • p₂ + -(c * θ') • p₁) - e₂
      = (s * c - c * s) • e₁ + (s * s + c * c - 1) • e₂ +
        (-(s * (s * θ')) - c * (c * θ')) • p₁ + (s * (c * θ') - c * (s * θ')) • p₂ := by module
    _ = (-θ') • p₁ := by
        rw [show s * c - c * s = 0 by ring, show s * s + c * c - 1 = 0 by linarith,
          h2, show s * (c * θ') - c * (s * θ') = 0 by ring]
        simp

/-- Exact zeroth-order representative formula for `conjComm rs`. -/
theorem conjComm_rep {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    {nd : NeckGluingData T p q r k δ} (rs : RotationSystem nd)
    (w₁ : rs.W₁) (w₂ : rs.W₂) (ξ₁ ξ₂ : PlaneCoord → T.E)
    (hξ₁ : rs.ms₁.rel w₁ ξ₁) (hξ₂ : rs.ms₂.rel w₂ ξ₂)
    (η₁' η₂' : PlaneCoord → (PlaneCoord →L[ℝ] T.E))
    (hη₁' : rs.mt₁.rel (conjComm rs (w₁, w₂)).1 η₁')
    (hη₂' : rs.mt₂.rel (conjComm rs (w₁, w₂)).2 η₂') :
    (∀ᵐ y : PlaneCoord, η₁' y = deriv rotTheta (y 1) • projDs q nd.Jq y (ξ₂ y)) ∧
    (∀ᵐ y : PlaneCoord, η₂' y = -(deriv rotTheta (y 1)) • projDs q nd.Jq y (ξ₁ y)) := by
  obtain ⟨C₁⟩ := rs.hD₁.1
  obtain ⟨C₂⟩ := rs.hD₂.1
  obtain ⟨C₃⟩ := rs.hD₃.1
  obtain ⟨Cq⟩ := rs.hDq.1
  obtain ⟨η₁₀, hη₁⟩ := rs.mt₁.isRealization.exists_rep (rs.D₁ w₁)
  obtain ⟨η₂₀, hη₂⟩ := rs.mt₂.isRealization.exists_rep (rs.D₂ w₂)
  obtain ⟨η₃₀, hη₃⟩ := rs.mt₃.isRealization.exists_rep (rs.D₃ (rs.Φ (w₁, w₂)).1)
  obtain ⟨ηq₀, hηq⟩ := rs.mtq.isRealization.exists_rep (rs.Dq (rs.Φ (w₁, w₂)).2)
  let η₁ : PlaneCoord → (PlaneCoord →L[ℝ] T.E) := η₁₀
  let η₂ : PlaneCoord → (PlaneCoord →L[ℝ] T.E) := η₂₀
  let η₃ : PlaneCoord → (PlaneCoord →L[ℝ] T.E) := η₃₀
  let ηq : PlaneCoord → (PlaneCoord →L[ℝ] T.E) := ηq₀
  change rs.mt₁.rel (rs.D₁ w₁) η₁ at hη₁
  change rs.mt₂.rel (rs.D₂ w₂) η₂ at hη₂
  change rs.mt₃.rel (rs.D₃ (rs.Φ (w₁, w₂)).1) η₃ at hη₃
  change rs.mtq.rel (rs.Dq (rs.Φ (w₁, w₂)).2) ηq at hηq
  have hΦ := rs.Φ_rep w₁ w₂ ξ₁ ξ₂ hξ₁ hξ₂
  have hw₁ := (rs.hD₁.2 C₁ w₁ ξ₁ hξ₁ η₁ (rs.mt₁.isRealization.rep_mem _ _ hη₁)).mp hη₁
  have hw₂ := (rs.hD₂.2 C₂ w₂ ξ₂ hξ₂ η₂ (rs.mt₂.isRealization.rep_mem _ _ hη₂)).mp hη₂
  have hw₃ := (rs.hD₃.2 C₃ _ _ hΦ.1 η₃ (rs.mt₃.isRealization.rep_mem _ _ hη₃)).mp hη₃
  have hwq := (rs.hDq.2 Cq _ _ hΦ.2 ηq (rs.mtq.isRealization.rep_mem _ _ hηq)).mp hηq
  have hblend₃ := weakEquation_blend q nd.Jq rotC rotS contDiff_rotC contDiff_rotS
    (fun s hs => rotC_of_le_neg_one hs) (fun s hs => rotS_of_one_le hs)
    ⟨1, fun s hs => rotC_of_one_le hs⟩ ⟨1, fun s hs => rotS_of_le_neg_one hs⟩
    nd.s₃_pos_H nd.s₃_pos_J nd.s₃_pos_map nd.s₃_neg_H nd.s₃_neg_J nd.s₃_neg_map
    (fun s h1 _ => by rw [nd.s₃_pos_J s h1, nd.s₁_neck_J s (by linarith)])
    (fun y h1 h2 => by rw [nd.s₃_pos_map y h1, nd.s₁_neck_map y h2])
    C₃ C₁ C₂ hw₁ hw₂ hw₃
  have hswap_q : rotFwd₂ ξ₁ ξ₂ = fun y => rotC (y 1) • ξ₂ y + (-(rotS (y 1))) • ξ₁ y := by
    funext y; simp [rotFwd₂, add_comm]
  rw [hswap_q] at hwq
  have hblendq := weakEquation_blend q nd.Jq rotC (fun s => -rotS s) contDiff_rotC contDiff_rotS.neg
    (fun s hs => rotC_of_le_neg_one hs) (fun s hs => by simp [rotS_of_one_le hs])
    ⟨1, fun s hs => rotC_of_one_le hs⟩ ⟨-1, fun s hs => by simp [rotS_of_le_neg_one hs]⟩
    (fun s hs => by rw [nd.sq_H, nd.s₂_neck_H s hs])
    (fun s hs => by rw [nd.sq_J, nd.s₂_neck_J s hs])
    (fun y hy => by rw [nd.sq_map, nd.s₂_neck_map y hy])
    (fun s hs => by rw [nd.sq_H, nd.s₁_neck_H s hs])
    (fun s hs => by rw [nd.sq_J, nd.s₁_neck_J s hs])
    (fun y hy => by rw [nd.sq_map, nd.s₁_neck_map y hy])
    (fun s _ _ => nd.sq_J s) (fun y _ _ => nd.sq_map y)
    Cq C₂ C₁ hw₂ hw₁ hwq
  have hΨ := rs.Ψ_symm_rep _ _ η₃ ηq hη₃ hηq
  have hrel₁ : rs.mt₁.rel (conjComm rs (w₁, w₂)).1 (rotInv₁ η₃ ηq - η₁) :=
    FloerOperatorBound.target_sub rs.mt₁ hΨ.1 hη₁
  have hrel₂ : rs.mt₂.rel (conjComm rs (w₁, w₂)).2 (rotInv₂ η₃ ηq - η₂) :=
    FloerOperatorBound.target_sub rs.mt₂ hΨ.2 hη₂
  have hae₁ := FloerOperatorBound.target_rep_ae rs.mt₁ hη₁' hrel₁
  have hae₂ := FloerOperatorBound.target_rep_ae rs.mt₂ hη₂' hrel₂
  have hdc : ∀ s, deriv rotC s = -(rotS s * deriv rotTheta s) := fun s => (hasDerivAt_rotC s).deriv
  have hds : ∀ s, deriv rotS s = rotC s * deriv rotTheta s := fun s => (hasDerivAt_rotS s).deriv
  have hdns : ∀ s, deriv (fun t => -rotS t) s = -(rotC s * deriv rotTheta s) := fun s =>
    ((hasDerivAt_rotS s).neg).deriv
  constructor
  · filter_upwards [hae₁, hblend₃, hblendq] with y e1 e3 eq
    rw [e1]
    change rotC (y 1) • η₃ y + (-(rotS (y 1))) • ηq y - η₁ y = _
    rw [e3, eq, hdc, hds, hdns]
    exact rot_comm_alg₁ (rotC (y 1)) (rotS (y 1)) (deriv rotTheta (y 1))
      (rotC_sq_add_rotS_sq (y 1)) (η₁ y) (η₂ y) (projDs q nd.Jq y (ξ₁ y)) (projDs q nd.Jq y (ξ₂ y))
  · filter_upwards [hae₂, hblend₃, hblendq] with y e2 e3 eq
    rw [e2]
    change rotS (y 1) • η₃ y + rotC (y 1) • ηq y - η₂ y = _
    rw [e3, eq, hdc, hds, hdns]
    exact rot_comm_alg₂ (rotC (y 1)) (rotS (y 1)) (deriv rotTheta (y 1))
      (rotC_sq_add_rotS_sq (y 1)) (η₁ y) (η₂ y) (projDs q nd.Jq y (ξ₁ y)) (projDs q nd.Jq y (ξ₂ y))


end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.IndexAdd
end
