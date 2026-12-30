import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal.TailHelpers
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerThickening.Bridge.Weak
import ImplicitAtlas.Specs.Full.EL.FloerGluingTubeIndepCtrlSplit
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerDerivative.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Basic

/-!
# Universal locality, axial-cutoff Leibniz rule, and axial-shift equivariance for Floer linearizations

Proves `floerDeriv_shift_leibniz`: if two `FloerOperatorDatum`s `X₁, X₂` agree on an open
axial set `S_open : Set ℝ` up to shift `s₀` (i.e. `H₂ s = H₁ (s + s₀)`, `J₂ s = J₁ (s + s₀)`,
`u₂ y = u₁ (y + s₀ • planeDir 1)` for `y 1 ∈ S_open`), and `ξ₂ y = a (y 1) • ξ₁ (y + s₀ • planeDir 1)`
a.e. on `{y | y 1 ∈ S_open}` for a smooth `a : ℝ → ℝ`, then a.e. on `{y | y 1 ∈ S_open}`:
```
η₂ y = a (y 1) • η₁ (y + s₀ • planeDir 1) +
  deriv a (y 1) • projDsAt (X₂.raw.path.J (y 1)) (X₂.raw.liftMap y) (ξ₁ (y + s₀ • planeDir 1))
```
Special cases give pure locality (`s₀ = 0, a = 1`), axial-cutoff Leibniz (`s₀ = 0`), and
shifted pregluing/parametrix Leibniz (`s₀ = ±L`).
-/

noncomputable section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal

open Set Filter Topology MeasureTheory Metric
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open scoped Manifold ContDiff ENNReal

section ProjDsAt

variable {T : FloerTarget}

/-- The `(0,1)`-projection `π^{0,1}_J(ds ⊗ ξ)` at a point `m : T.M`. -/
def projDsAt (J : AlmostComplexStructure T.I T.M) (m : T.M) (ξ : T.E) : PlaneCoord →L[ℝ] T.E :=
  let vJ : T.E := J.endo m ξ
  (1 / 2 : ℝ) •
    ((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).smulRight ξ -
      (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).smulRight vJ)

theorem projDsAt_apply (J : AlmostComplexStructure T.I T.M) (m : T.M) (ξ : T.E) (v : PlaneCoord) :
    projDsAt J m ξ v = (1 / 2 : ℝ) • (v 1 • ξ - v 0 • (show T.E from J.endo m ξ)) := by
  simp [projDsAt]

theorem projDsAt_toCoords {p' q' : FloerEnd T} {k : ℕ} {δ : ℝ}
    {P' : FloerCylinderPath T p' q'} {hP' : P'.admissible k δ} {u' : FloerCylinderMap T p' q'}
    (b : T.M) (y : PlaneCoord)
    (hm : u'.outward true y ∈ (extChartAt T.I b).source)
    (ξ : T.E) (v : PlaneCoord) :
    let X : FloerCylinderInput := ⟨T, p', q', P', u', k, δ, hP'⟩
    X.toCoords b (X.liftMap y) (projDsAt (P'.J (y 1)) (X.liftMap y) ξ v) =
      cylinderProject (X.complexAt (floerTS y).2 b (X.localMap b (floerTS y)))
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (X.toCoords b (X.liftMap y) ξ))
        (floerTS v) := by
  letI := T.σ.manifold
  let X : FloerCylinderInput := ⟨T, p', q', P', u', k, δ, hP'⟩
  have h1 : (X.localChart b).symm (X.localMap b (floerTS y)) = X.liftMap y :=
    (extChartAt T.I b).left_inv hm
  have hfc : X.fromCoords b (X.localMap b (floerTS y)) (X.toCoords b (X.liftMap y) ξ) = ξ :=
    Connection.fromCoords_toCoords X b hm.1 ξ
  have hcx : X.complexAt (floerTS y).2 b (X.localMap b (floerTS y))
      (X.toCoords b (X.liftMap y) ξ) =
      X.toCoords b (X.liftMap y) (show T.E from (P'.J (y 1)).endo (X.liftMap y) ξ) := by
    unfold FloerCylinderInput.complexAt
    simp only [ContinuousLinearMap.comp_apply]
    rw [h1]
    have hts2 : (floerTS y).2 = y 1 := rfl
    rw [hts2]
    exact congrArg (X.toCoords b (X.liftMap y)) (congrArg ((P'.J (y 1)).endo (X.liftMap y)) hfc)
  dsimp only
  rw [projDsAt_apply, _root_.map_smul, map_sub, _root_.map_smul, _root_.map_smul]
  unfold cylinderProject
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    cylinderRotation, floerTS]
  dsimp only [X, floerTS] at hcx
  rw [neg_smul, map_neg, _root_.map_smul, hcx, sub_eq_add_neg]

end ProjDsAt

section ShiftLeibniz

private theorem lc_eq_of_J_eq_at {T : FloerTarget} {p₁ q₁ p₂ q₂ : FloerEnd T} {k₁ k₂ : ℕ} {δ₁ δ₂ : ℝ}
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
    dsimp only [F₁, F₂]; rw [hJ]; rfl
  have hpos : ∀ v : F₁.target.E, v ≠ 0 → 0 < F₁.metricAt s₁ a y v v := fun v hv => by
    refine F₁.floerMetric_pos s₁ _ _ fun h0 => ?_
    letI := F₁.target.σ.manifold
    have hinv : F₁.toCoords a ((F₁.localChart a).symm y) (F₁.fromCoords a y v) = v :=
      Connection.toCoords_fromCoords F₁ a hy v
    exact hv (hinv.symm.trans (by rw [h0, map_zero]))
  have hsym1 : ∀ v w, F₁.metricAt s₁ a y v w = F₁.metricAt s₁ a y w v :=
    fun v w => F₁.floerMetric_symm s₁ _ _ _
  have koszul1 : ∀ (u v w : F₁.target.E),
      2 * F₁.metricAt s₁ a y (C₁.lc s₁ a y u v) w =
        fderiv ℝ (fun z => F₁.metricAt s₁ a z v w) y u +
        fderiv ℝ (fun z => F₁.metricAt s₁ a z w u) y v -
        fderiv ℝ (fun z => F₁.metricAt s₁ a z u v) y w := fun u v w => by
    have m1 := C₁.metric s₁ a y hy u v w
    have m2 := C₁.metric s₁ a y hy v w u
    have m3 := C₁.metric s₁ a y hy w u v
    rw [← C₁.symmetric s₁ a y hy u v] at m2
    rw [← C₁.symmetric s₁ a y hy v w] at m3
    rw [← C₁.symmetric s₁ a y hy w u] at m1
    have h1 := hsym1 w (C₁.lc s₁ a y u v)
    have h2 := hsym1 v (C₁.lc s₁ a y w u)
    have h3 := hsym1 (C₁.lc s₁ a y v w) u
    linarith
  have koszul2 : ∀ (u v w : F₁.target.E),
      2 * F₁.metricAt s₁ a y (C₂.lc s₂ a y u v) w =
        fderiv ℝ (fun z => F₁.metricAt s₁ a z v w) y u +
        fderiv ℝ (fun z => F₁.metricAt s₁ a z w u) y v -
        fderiv ℝ (fun z => F₁.metricAt s₁ a z u v) y w := fun u v w => by
    have m1 := C₂.metric s₂ a y hy u v w
    have m2 := C₂.metric s₂ a y hy v w u
    have m3 := C₂.metric s₂ a y hy w u v
    have he1 : (fun z => F₂.metricAt s₂ a z v w) = fun z => F₁.metricAt s₁ a z v w := funext fun z => (hmet z v w).symm
    have he2 : (fun z => F₂.metricAt s₂ a z w u) = fun z => F₁.metricAt s₁ a z w u := funext fun z => (hmet z w u).symm
    have he3 : (fun z => F₂.metricAt s₂ a z u v) = fun z => F₁.metricAt s₁ a z u v := funext fun z => (hmet z u v).symm
    rw [he1, ← hmet, ← hmet] at m1
    rw [he2, ← hmet, ← hmet] at m2
    rw [he3, ← hmet, ← hmet] at m3
    rw [← C₂.symmetric s₂ a y hy u v] at m2
    rw [← C₂.symmetric s₂ a y hy v w] at m3
    rw [← C₂.symmetric s₂ a y hy w u] at m1
    have h1 := hsym1 w (C₂.lc s₂ a y u v)
    have h2 := hsym1 v (C₂.lc s₂ a y w u)
    have h3 := hsym1 (C₂.lc s₂ a y v w) u
    linarith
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

private theorem pv_agree_shift {T : FloerTarget} {k : ℕ} {δ : ℝ}
    {p₁ q₁ p₂ q₂ : FloerEnd T}
    {P₁ : FloerCylinderPath T p₁ q₁} {hP₁ : P₁.admissible k δ} {u₁ : FloerCylinderMap T p₁ q₁}
    {P₂ : FloerCylinderPath T p₂ q₂} {hP₂ : P₂.admissible k δ} {u₂ : FloerCylinderMap T p₂ q₂}
    (C₁ : FloerConnectionData ⟨T, p₁, q₁, P₁, u₁, k, δ, hP₁⟩)
    (C₂ : FloerConnectionData ⟨T, p₂, q₂, P₂, u₂, k, δ, hP₂⟩)
    (s₀ : ℝ) (base : T.M) (y : PlaneCoord)
    (hH : P₂.H (y 1) = P₁.H (y 1 + s₀))
    (hJ : P₂.J (y 1) = P₁.J (y 1 + s₀))
    (hu : u₂.outward true y = u₁.outward true (y + s₀ • planeDir 1))
    (hy_src : u₂.outward true y ∈ (extChartAt T.I base).source)
    (ξ0 : T.E) (U0 V0 : (ℝ × ℝ) →L[ℝ] T.E) (v : ℝ × ℝ) :
    floerPrincipalValue C₂ .trajectory base (floerTS y) ξ0 U0 V0 v =
      floerPrincipalValue C₁ .trajectory base (floerTS (y + s₀ • planeDir 1)) ξ0 U0 V0 v := by
  letI := T.σ.manifold
  letI := T.σ.finite
  let X₁ : FloerCylinderInput := ⟨T, p₁, q₁, P₁, u₁, k, δ, hP₁⟩
  let X₂ : FloerCylinderInput := ⟨T, p₂, q₂, P₂, u₂, k, δ, hP₂⟩
  have hy0 : (y + s₀ • planeDir 1) 0 = y 0 := by simp [planeDir]
  have hy1 : (y + s₀ • planeDir 1) 1 = y 1 + s₀ := by simp [planeDir]
  have hy_tgt : X₂.localMap base (floerTS y) ∈ (extChartAt T.I base).target :=
    (extChartAt T.I base).map_source hy_src
  have hloc_eq : X₂.localMap base (floerTS y) = X₁.localMap base (floerTS (y + s₀ • planeDir 1)) := by
    show extChartAt T.I base (u₂.outward true y) = extChartAt T.I base (u₁.outward true (y + s₀ • planeDir 1))
    rw [hu]
  have hcx_eq : X₂.complexAt (y 1) base = X₁.complexAt (y 1 + s₀) base := by
    funext w; ext u; unfold FloerCylinderInput.complexAt; dsimp only [X₁, X₂]; rw [hJ]; rfl
  have hfld_eq : X₂.fieldAt (floerTS y) base = X₁.fieldAt (floerTS (y + s₀ • planeDir 1)) base := by
    funext w; unfold FloerCylinderInput.fieldAt; dsimp only [X₁, X₂, floerTS]
    rw [hy0, hy1, hH]; rfl
  have hlc_eq : C₂.lc (y 1) base (X₂.localMap base (floerTS y)) =
      C₁.lc (y 1 + s₀) base (X₂.localMap base (floerTS y)) :=
    lc_eq_of_J_eq_at C₂ C₁ (y 1) (y 1 + s₀) hJ base _ hy_tgt
  have hcor_eq : C₂.corrected (y 1) base (X₂.localMap base (floerTS y)) =
      C₁.corrected (y 1 + s₀) base (X₂.localMap base (floerTS y)) := by
    unfold FloerConnectionData.corrected; dsimp only; rw [hcx_eq, hlc_eq]
  have htor_eq : C₂.torsion (y 1) base (X₂.localMap base (floerTS y)) =
      C₁.torsion (y 1 + s₀) base (X₂.localMap base (floerTS y)) := by
    unfold FloerConnectionData.torsion; rw [hcor_eq]
  unfold floerPrincipalValue floerPrincipalTensor
  have hts2a : (floerTS y).2 = y 1 := rfl
  have hts2b : (floerTS (y + s₀ • planeDir 1)).2 = y 1 + s₀ := hy1
  rw [hts2a, hts2b]
  dsimp only [X₁, X₂] at hloc_eq hcx_eq hfld_eq hlc_eq hcor_eq htor_eq ⊢
  rw [← hloc_eq, hcx_eq, hfld_eq, hcor_eq, htor_eq]

private theorem pv_smul_add_proj {F : FloerCylinderInput} (C : FloerConnectionData F)
    (a : F.target.M) (z : ℝ × ℝ) (c : ℝ) (ξ : F.target.E)
    (D dD L : (ℝ × ℝ) →L[ℝ] F.target.E) (v : ℝ × ℝ) :
    floerPrincipalValue C .trajectory a z (c • ξ) D (c • dD + L) v =
      c • floerPrincipalValue C .trajectory a z ξ D dD v +
      cylinderProject (F.complexAt z.2 a (F.localMap a z)) L v := by
  have hten : ∀ w, floerPrincipalTensor C .trajectory a z (F.localMap a z) (c • ξ) D (c • dD + L) w =
      c • floerPrincipalTensor C .trajectory a z (F.localMap a z) ξ D dD w + L w := fun w => by
    simp only [floerPrincipalTensor_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, map_add, _root_.map_smul, smul_add]
    rw [smul_comm w.1 c, smul_comm FloerHamiltonianConvention.trajectory.coeff c]
    module
  unfold floerPrincipalValue cylinderProject
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply, hten, map_add, _root_.map_smul, smul_add]
  module

private theorem weakDeriv_congr_both_loc {U : Set PlaneCoord} {v : PlaneCoord}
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
  rw [e1, e2]; exact h.2.2 φ hφ

private theorem weakDeriv_mul_axis_loc {U : Set PlaneCoord} (hU : IsOpen U) {d : Fin 2}
    {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) {f g : PlaneCoord → ℝ}
    (hfg : chartWeakDeriv U (planeDir d) f g) :
    chartWeakDeriv U (planeDir d) (fun y => a (y 1) * f y)
      (fun y => a (y 1) * g y + (if d = 1 then deriv a (y 1) * f y else 0)) := by
  have ha_pl : ContDiff ℝ ∞ (fun y : PlaneCoord => a (y 1)) :=
    ha.comp (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff
  have hda_c : Continuous (fun y : PlaneCoord => deriv a (y 1)) := by
    have h1 : Continuous (iteratedDeriv 1 a) := (contDiff_iteratedDeriv_axis ha 1).continuous
    rw [iteratedDeriv_one] at h1
    exact h1.comp (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
  have hloc_mul : ∀ {c h : PlaneCoord → ℝ}, Continuous c → LocallyIntegrableOn h U volume →
      LocallyIntegrableOn (fun y => c y * h y) U volume := by
    intro c h hc hh x hx
    obtain ⟨s, hs, hint⟩ := hh x hx
    let t : Set PlaneCoord := {y | ‖c y‖ ≤ ‖c x‖ + 1}
    have ht : t ∈ 𝓝 x := hc.continuousAt.norm.eventually (Iic_mem_nhds (lt_add_one _))
    refine ⟨s ∩ t, Filter.inter_mem hs (nhdsWithin_le_nhds ht), ?_⟩
    have hmeas : MeasurableSet t := (isClosed_le hc.norm continuous_const).measurableSet
    have hbdd : ∀ᵐ y ∂volume.restrict (s ∩ t), ‖c y‖ ≤ ‖c x‖ + 1 :=
      ae_mono (Measure.restrict_mono inter_subset_right le_rfl) ((ae_restrict_mem hmeas).mono fun _ hy => hy)
    exact (hint.mono_set inter_subset_left).bdd_mul' hc.aestronglyMeasurable hbdd
  have hloc1 : LocallyIntegrableOn (fun y => a (y 1) * f y) U volume := hloc_mul ha_pl.continuous hfg.1
  have hloc_da : LocallyIntegrableOn (fun y => (if d = 1 then deriv a (y 1) * f y else 0)) U volume := by
    by_cases hd : d = 1
    · simp only [if_pos hd]; exact hloc_mul hda_c hfg.1
    · simp only [if_neg hd]; exact fun _ _ => ⟨U, self_mem_nhdsWithin, integrableOn_zero⟩
  refine ⟨hloc1, (hloc_mul ha_pl.continuous hfg.2.1).add hloc_da, fun φ hφ => ?_⟩
  have hφ1 : ContDiff ℝ 1 φ := hφ.1 1
  have hdφc : Continuous (fun y => fderiv ℝ φ y (planeDir d)) :=
    (hφ1.continuous_fderiv le_rfl).clm_apply continuous_const
  have haφ : IsChartTestFunction U (fun y => a (y 1) * φ y) := by
    have hsupp_sub : tsupport (fun y => a (y 1) * φ y) ⊆ tsupport φ :=
      closure_mono fun y hy => Function.mem_support.2 (right_ne_zero_of_mul (Function.mem_support.1 hy))
    refine ⟨fun m => (ha_pl.of_le (by exact_mod_cast le_top)).mul (hφ.1 m),
      hφ.2.1.of_isClosed_subset isClosed_closure hsupp_sub, hsupp_sub.trans hφ.2.2⟩
  have hstep := hfg.2.2 (fun y => a (y 1) * φ y) haφ
  have hfderiv : ∀ y : PlaneCoord, fderiv ℝ (fun z => a (z 1) * φ z) y (planeDir d) =
      a (y 1) * fderiv ℝ φ y (planeDir d) + (if d = 1 then deriv a (y 1) else 0) * φ y := fun y => by
    have h1 : HasFDerivAt (fun z : PlaneCoord => a (z 1))
        ((deriv a (y 1)) • (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ)) y := by
      have ha' := (ha.differentiable (by simp) (y 1)).hasDerivAt.hasFDerivAt
      have hp := (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).hasFDerivAt (x := y)
      have hcomp := ha'.comp y hp
      have heq_clm : (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv a (y 1))).comp
          (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ) =
          (deriv a (y 1)) • (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ) := by
        ext v; simp [mul_comm]
      rwa [heq_clm] at hcomp
    have h2 := (hφ1.differentiable le_rfl y).hasFDerivAt
    rw [(h1.mul h2).fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, PiLp.proj_apply]
    fin_cases d <;> (simp [planeDir]; try ring)
  have h0 : ∀ y, y ∉ tsupport φ → φ y = 0 := fun y hy => image_eq_zero_of_nmem_tsupport hy
  have hd0 : ∀ y, y ∉ tsupport φ → fderiv ℝ φ y (planeDir d) = 0 := fun y hy => by
    have : fderiv ℝ φ y = 0 := by by_contra hne; exact hy (support_fderiv_subset ℝ hne)
    rw [this]; rfl
  have i1 := Seminorm.integrableOn_mul_test hU hloc1 hdφc hφ.2.1 hφ.2.2 hd0
  have i2 := Seminorm.integrableOn_mul_test hU hloc_da hφ1.continuous hφ.2.1 hφ.2.2 h0
  have i3 := Seminorm.integrableOn_mul_test hU (hloc_mul ha_pl.continuous hfg.2.1) hφ1.continuous hφ.2.1 hφ.2.2 h0
  have hlhs : (∫ y in U, f y * fderiv ℝ (fun z => a (z 1) * φ z) y (planeDir d)) =
      (∫ y in U, (a (y 1) * f y) * fderiv ℝ φ y (planeDir d)) +
      (∫ y in U, (if d = 1 then deriv a (y 1) * f y else 0) * φ y) := by
    rw [← integral_add i1 i2]
    exact setIntegral_congr_fun hU.measurableSet fun y _ => by rw [hfderiv y]; split_ifs <;> ring
  have hrhs : (∫ y in U, g y * (a (y 1) * φ y)) = ∫ y in U, (a (y 1) * g y) * φ y :=
    setIntegral_congr_fun hU.measurableSet fun _ _ => by ring
  rw [hlhs, hrhs] at hstep
  have hadd : (∫ y in U, (a (y 1) * g y + (if d = 1 then deriv a (y 1) * f y else 0)) * φ y) =
      (∫ y in U, (a (y 1) * g y) * φ y) + (∫ y in U, (if d = 1 then deriv a (y 1) * f y else 0) * φ y) := by
    rw [← integral_add i3 i2]
    exact setIntegral_congr_fun hU.measurableSet fun _ _ => by ring
  rw [hadd]; linarith

private theorem chartWeakDeriv_translate_loc {U : Set PlaneCoord} (hU : IsOpen U) (v₀ d : PlaneCoord)
    {f g : PlaneCoord → ℝ} (hfg : chartWeakDeriv U d f g) :
    chartWeakDeriv ((fun y => y + v₀) ⁻¹' U) d (fun y => f (y + v₀)) (fun y => g (y + v₀)) := by
  have hmp : MeasurePreserving (fun y : PlaneCoord => y + v₀) volume volume :=
    measurePreserving_add_right volume v₀
  have hemb := (Homeomorph.addRight v₀).measurableEmbedding
  have hloc : ∀ {h : PlaneCoord → ℝ}, LocallyIntegrableOn h U volume →
      LocallyIntegrableOn (fun y => h (y + v₀)) ((fun y => y + v₀) ⁻¹' U) volume := fun hh x hx => by
    obtain ⟨s, hs, hint⟩ := hh (x + v₀) hx
    rw [nhdsWithin_eq_nhds.2 (hU.mem_nhds hx)] at hs
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hs
    refine ⟨Metric.ball x r, nhdsWithin_le_nhds (Metric.ball_mem_nhds x hr), ?_⟩
    have hsub : (fun y => y + v₀) '' Metric.ball x r ⊆ s := by
      rintro _ ⟨y, hy, rfl⟩; exact hball (by simpa [Metric.mem_ball, dist_eq_norm, add_sub_add_right_eq_sub] using hy)
    have h2 := (hmp.integrableOn_comp_preimage hemb (s := (fun y => y + v₀) '' Metric.ball x r)).2 (hint.mono_set hsub)
    rwa [Set.preimage_image_eq _ (add_left_injective v₀)] at h2
  refine ⟨hloc hfg.1, hloc hfg.2.1, fun φ hφ => ?_⟩
  let ψ : PlaneCoord → ℝ := fun z => φ (z - v₀)
  have hψ_sm : ∀ m : ℕ, ContDiff ℝ m ψ := fun m => (hφ.1 m).comp (contDiff_id.sub contDiff_const)
  have hψ_supp : tsupport ψ = (fun y => y + v₀) '' tsupport φ := by
    have h1 : Function.support ψ = (fun y => y + v₀) '' Function.support φ := by
      ext z; simp only [Function.mem_support, Set.mem_image, ψ]
      exact ⟨fun hz => ⟨z - v₀, hz, sub_add_cancel z v₀⟩, fun ⟨y, hy, h⟩ => by subst h; simpa using hy⟩
    rw [tsupport, h1]
    exact ((Homeomorph.addRight v₀).image_closure (Function.support φ)).symm
  have hψ_test : IsChartTestFunction U ψ :=
    ⟨hψ_sm, show IsCompact (tsupport ψ) by rw [hψ_supp]; exact hφ.2.1.image (continuous_id.add continuous_const),
      by rw [hψ_supp]; rintro _ ⟨y, hy, rfl⟩; exact hφ.2.2 hy⟩
  have hfderiv : ∀ y, fderiv ℝ φ y d = fderiv ℝ ψ (y + v₀) d := fun y => by
    have hφ' : HasFDerivAt φ (fderiv ℝ φ y) (y + v₀ - v₀) := by
      rw [add_sub_cancel_right]; exact ((hφ.1 1).differentiable le_rfl y).hasFDerivAt
    have h1 : HasFDerivAt ψ ((fderiv ℝ φ y).comp (ContinuousLinearMap.id ℝ PlaneCoord)) (y + v₀) :=
      hφ'.comp (y + v₀) ((hasFDerivAt_id (y + v₀)).sub_const v₀)
    rw [h1.fderiv]; rfl
  have hpre_meas : MeasurableSet ((fun y : PlaneCoord => y + v₀) ⁻¹' U) :=
    (hU.preimage (continuous_add_right v₀)).measurableSet
  have hL : (∫ y in (fun y => y + v₀) ⁻¹' U, f (y + v₀) * fderiv ℝ φ y d) = ∫ z in U, f z * fderiv ℝ ψ z d := by
    calc (∫ y in (fun y => y + v₀) ⁻¹' U, f (y + v₀) * fderiv ℝ φ y d)
        = ∫ y in (fun y => y + v₀) ⁻¹' U, f (y + v₀) * fderiv ℝ ψ (y + v₀) d :=
          setIntegral_congr_fun hpre_meas fun y _ => by rw [hfderiv y]
      _ = ∫ z in U, f z * fderiv ℝ ψ z d :=
          hmp.setIntegral_preimage_emb hemb (fun z => f z * fderiv ℝ ψ z d) U
  have hR : (∫ y in (fun y => y + v₀) ⁻¹' U, g (y + v₀) * φ y) = ∫ z in U, g z * ψ z := by
    calc (∫ y in (fun y => y + v₀) ⁻¹' U, g (y + v₀) * φ y)
        = ∫ y in (fun y => y + v₀) ⁻¹' U, g (y + v₀) * ψ (y + v₀) :=
          setIntegral_congr_fun hpre_meas fun y _ => by simp only [ψ, add_sub_cancel_right]
      _ = ∫ z in U, g z * ψ z :=
          hmp.setIntegral_preimage_emb hemb (fun z => g z * ψ z) U
  rw [hL, hR]; exact hfg.2.2 ψ hψ_test

/-- Universal locality + axial-cutoff Leibniz + axial-shift equivariance for `FloerWeakEquation`. -/
theorem floerWeakEquation_shift_leibniz {T : FloerTarget} {k : ℕ} {δ : ℝ}
    {p₁ q₁ p₂ q₂ : FloerEnd T}
    {P₁ : FloerCylinderPath T p₁ q₁} {hP₁ : P₁.admissible k δ} {u₁ : FloerCylinderMap T p₁ q₁}
    {P₂ : FloerCylinderPath T p₂ q₂} {hP₂ : P₂.admissible k δ} {u₂ : FloerCylinderMap T p₂ q₂}
    (C₁ : FloerConnectionData ⟨T, p₁, q₁, P₁, u₁, k, δ, hP₁⟩)
    (C₂ : FloerConnectionData ⟨T, p₂, q₂, P₂, u₂, k, δ, hP₂⟩)
    (S_open : Set ℝ) (hS_open : IsOpen S_open) (s₀ : ℝ)
    (hH : ∀ s ∈ S_open, P₂.H s = P₁.H (s + s₀))
    (hJ : ∀ s ∈ S_open, P₂.J s = P₁.J (s + s₀))
    (hu : ∀ y : PlaneCoord, y 1 ∈ S_open → u₂.outward true y = u₁.outward true (y + s₀ • planeDir 1))
    {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a)
    {ξ₁ : PlaneCoord → T.E} {η₁ : PlaneCoord → (PlaneCoord →L[ℝ] T.E)}
    {ξ₂ : PlaneCoord → T.E} {η₂ : PlaneCoord → (PlaneCoord →L[ℝ] T.E)}
    (hw₁ : FloerWeakEquation C₁ .trajectory ξ₁ η₁)
    (hw₂ : FloerWeakEquation C₂ .trajectory ξ₂ η₂)
    (hξ : ∀ᵐ y ∂volume.restrict {y : PlaneCoord | y 1 ∈ S_open},
      ξ₂ y = a (y 1) • ξ₁ (y + s₀ • planeDir 1)) :
    ∀ᵐ y ∂volume.restrict {y : PlaneCoord | y 1 ∈ S_open},
      η₂ y = a (y 1) • η₁ (y + s₀ • planeDir 1) +
        deriv a (y 1) • projDsAt (P₂.J (y 1)) (u₂.outward true y) (ξ₁ (y + s₀ • planeDir 1)) := by
  letI := T.σ.manifold
  letI := T.σ.finite
  let X₁ : FloerCylinderInput := ⟨T, p₁, q₁, P₁, u₁, k, δ, hP₁⟩
  let X₂ : FloerCylinderInput := ⟨T, p₂, q₂, P₂, u₂, k, δ, hP₂⟩
  let U_S : Set PlaneCoord := {y : PlaneCoord | y 1 ∈ S_open}
  have hU_S : IsOpen U_S := hS_open.preimage (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
  let v₀ : PlaneCoord := s₀ • planeDir 1
  have hmp : MeasurePreserving (fun y : PlaneCoord => y + v₀) volume volume :=
    measurePreserving_add_right volume v₀
  have hball : ∀ z ∈ U_S, ∃ r > 0, ∀ᵐ y ∂volume.restrict (ball z r),
      η₂ y = a (y 1) • η₁ (y + v₀) + deriv a (y 1) • projDsAt (P₂.J (y 1)) (u₂.outward true y) (ξ₁ (y + v₀)) := by
    intro z hz
    have hsrc_open : IsOpen {y : PlaneCoord | X₂.liftMap y ∈ (extChartAt T.I (X₂.liftMap z)).source} :=
      (isOpen_extChartAt_source (I := T.I) (X₂.liftMap z)).preimage (Norm.continuous_liftMap X₂)
    have hO : IsOpen ({y : PlaneCoord | X₂.liftMap y ∈ (extChartAt T.I (X₂.liftMap z)).source} ∩ U_S) :=
      hsrc_open.inter hU_S
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hO z ⟨mem_extChartAt_source (I := T.I) _, hz⟩
    let c0 : FloerNormChoice X₂ := Classical.choice (Norm.floerNormChoice_nonempty X₂)
    have h0cov : (0 : PlaneCoord) ∈ ⋃ j : Fin c0.m, (c0.patch j).region :=
      c0.covers (show (0 : PlaneCoord) ∈ {y : PlaneCoord | 0 ≤ y 0 ∧ y 0 ≤ 1 ∧ |y 1| ≤ c0.cut} from
        ⟨le_rfl, zero_le_one, by simp [c0.zero_le_cut]⟩)
    let j0 : Fin c0.m := Classical.choose (mem_iUnion.1 h0cov)
    let edim := (c0.patch j0).dim
    let ef := (c0.patch j0).frame
    refine ⟨r / 2, half_pos hr, ?_⟩
    have hbr : ∀ w ∈ closedBall z (r / 2),
        X₂.liftMap w ∈ (extChartAt T.I (X₂.liftMap z)).source ∧ w 1 ∈ S_open :=
      fun w hw => hsub (closedBall_subset_ball (by linarith) hw)
    have hball_sub_U : ball z (r / 2) ⊆ U_S := fun w hw => (hbr w (ball_subset_closedBall hw)).2
    let P2 : FloerPatch X₂ :=
      ⟨X₂.liftMap z, edim, ef, ball z (r / 2), isOpen_ball,
        (isCompact_closedBall z (r / 2)).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall,
        fun w hw => (hbr w (closure_ball_subset_closedBall hw)).1⟩
    let P1 : FloerPatch X₁ :=
      ⟨X₂.liftMap z, edim, ef, ball (z + v₀) (r / 2), isOpen_ball,
        (isCompact_closedBall (z + v₀) (r / 2)).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall,
        fun w hw => by
          have hwm : w - v₀ ∈ closedBall z (r / 2) := by
            have h1 : dist w (z + v₀) ≤ r / 2 := closure_ball_subset_closedBall hw
            rw [Metric.mem_closedBall, dist_eq_norm, show w - v₀ - z = w - (z + v₀) by abel, ← dist_eq_norm]
            exact h1
          have h1 := hbr (w - v₀) hwm
          change u₁.outward true w ∈ (extChartAt T.I (X₂.liftMap z)).source
          have hw_eq : u₁.outward true w = u₂.outward true (w - v₀) := by
            have h2 : u₂.outward true (w - v₀) = u₁.outward true (w - v₀ + v₀) := hu (w - v₀) h1.2
            rw [sub_add_cancel] at h2
            exact h2.symm
          rw [hw_eq]; exact h1.1⟩
    obtain ⟨U1, V1, hj1⟩ := (hw₁ P1).1
    have hpre_ball : (fun y => y + v₀) ⁻¹' ball (z + v₀) (r / 2) = ball z (r / 2) := by
      ext y; simp [Metric.mem_ball, dist_eq_norm, add_sub_add_right_eq_sub]
    let U2 : FloerColumns X₂ := fun d y => U1 d (y + v₀)
    let V2 : FloerColumns X₂ := fun d y =>
      a (y 1) • V1 d (y + v₀) + (if d = 1 then deriv a (y 1) • P1.vCoord ξ₁ (y + v₀) else 0)
    have hξ_ball : ∀ᵐ y ∂volume.restrict (ball z (r / 2)), ξ₂ y = a (y 1) • ξ₁ (y + v₀) :=
      ae_mono (Measure.restrict_mono hball_sub_U le_rfl) hξ
    have hj2 : P2.IsFirstJet ξ₂ U2 V2 := by
      refine ⟨fun d i => ?_, fun d i => ?_⟩
      · have htr := chartWeakDeriv_translate_loc isOpen_ball v₀ (planeDir d) (hj1.1 d i)
        rw [hpre_ball] at htr
        refine weakDeriv_congr_both_loc ?_ EventuallyEq.rfl htr
        filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
        have hyS := (hbr y (ball_subset_closedBall hy)).2
        change ef (extChartAt T.I (X₂.liftMap z) (u₁.outward true (y + v₀))) i =
          ef (extChartAt T.I (X₂.liftMap z) (u₂.outward true y)) i
        rw [hu y hyS]
      · have htr := chartWeakDeriv_translate_loc isOpen_ball v₀ (planeDir d) (hj1.2 d i)
        rw [hpre_ball] at htr
        have hmul := weakDeriv_mul_axis_loc isOpen_ball ha htr
        refine weakDeriv_congr_both_loc ?_ ?_ hmul
        · filter_upwards [ae_restrict_mem isOpen_ball.measurableSet, hξ_ball] with y hy hyξ
          have hyS := (hbr y (ball_subset_closedBall hy)).2
          have hu_eq : X₁.liftMap (y + v₀) = X₂.liftMap y := (hu y hyS).symm
          change a (y 1) * ef (X₂.toCoords (X₂.liftMap z) (X₁.liftMap (y + v₀)) (ξ₁ (y + v₀))) i =
            ef (X₂.toCoords (X₂.liftMap z) (X₂.liftMap y) (ξ₂ y)) i
          rw [hu_eq, hyξ, _root_.map_smul, _root_.map_smul]; rfl
        · filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y _
          by_cases hd : d = 1
          · simp only [hd, ↓reduceIte, P1, P2, V2, map_add, _root_.map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; rfl
          · simp only [hd, ↓reduceIte, P1, P2, V2, add_zero, _root_.map_smul, Pi.smul_apply, smul_eq_mul]; rfl
    have hf1 := (hw₁ P1).2 U1 V1 hj1
    have hf2 := (hw₂ P2).2 U2 V2 hj2
    have hf1_tr : ∀ᵐ y ∂volume.restrict (ball z (r / 2)), ∀ v : PlaneCoord,
        X₁.toCoords (X₂.liftMap z) (X₁.liftMap (y + v₀)) (η₁ (y + v₀) v) =
          floerPrincipalValue C₁ .trajectory (X₂.liftMap z) (floerTS (y + v₀))
            (P1.vCoord ξ₁ (y + v₀))
            (FloerColumns.atPoint (F := X₁) U1 (y + v₀))
            (FloerColumns.atPoint (F := X₁) V1 (y + v₀)) (floerTS v) := by
      have h1 : ∀ᵐ w ∂volume, w ∈ ball (z + v₀) (r / 2) → ∀ v : PlaneCoord,
          X₁.toCoords (X₂.liftMap z) (X₁.liftMap w) (η₁ w v) =
            floerPrincipalValue C₁ .trajectory (X₂.liftMap z) (floerTS w) (P1.vCoord ξ₁ w)
              (FloerColumns.atPoint (F := X₁) U1 w) (FloerColumns.atPoint (F := X₁) V1 w) (floerTS v) := by
        dsimp only [FloerPatch.DerivativeFormula, P1] at hf1
        rwa [ae_restrict_iff' isOpen_ball.measurableSet] at hf1
      have h2 := hmp.quasiMeasurePreserving.ae h1
      rw [ae_restrict_iff' isOpen_ball.measurableSet]
      filter_upwards [h2] with y hy hyb
      exact hy (by simpa [Metric.mem_ball, dist_eq_norm, add_sub_add_right_eq_sub] using hyb)
    filter_upwards [hf1_tr, hf2, hξ_ball, ae_restrict_mem isOpen_ball.measurableSet] with y hy1 hy2 hyξ hyb
    have hbr_y := hbr y (ball_subset_closedBall hyb)
    have hysrc := hbr_y.1
    have hyS := hbr_y.2
    have hu_eq : X₂.liftMap y = X₁.liftMap (y + v₀) := hu y hyS
    refine ContinuousLinearMap.ext fun v => ?_
    have hinj : ∀ u : T.E,
        X₂.fromCoords (X₂.liftMap z) (extChartAt T.I (X₂.liftMap z) (X₂.liftMap y))
          (X₂.toCoords (X₂.liftMap z) (X₂.liftMap y) u) = u :=
      fun u => Connection.fromCoords_toCoords X₂ (X₂.liftMap z) hysrc.1 u
    have hto : X₂.toCoords (X₂.liftMap z) (X₂.liftMap y) (η₂ y v) =
        X₂.toCoords (X₂.liftMap z) (X₂.liftMap y)
          ((a (y 1) • η₁ (y + v₀) + deriv a (y 1) • projDsAt (P₂.J (y 1)) (u₂.outward true y) (ξ₁ (y + v₀))) v) := by
      rw [hy2 v]
      have hv_eq : P2.vCoord ξ₂ y = a (y 1) • P1.vCoord ξ₁ (y + v₀) := by
        change X₂.toCoords (X₂.liftMap z) (X₂.liftMap y) (ξ₂ y) =
          a (y 1) • X₁.toCoords (X₂.liftMap z) (X₁.liftMap (y + v₀)) (ξ₁ (y + v₀))
        rw [hyξ, _root_.map_smul, hu_eq]; rfl
      have hU_eq : FloerColumns.atPoint (F := X₂) U2 y = FloerColumns.atPoint (F := X₁) U1 (y + v₀) := rfl
      have hV_eq : FloerColumns.atPoint (F := X₂) V2 y =
          a (y 1) • FloerColumns.atPoint (F := X₁) V1 (y + v₀) +
            deriv a (y 1) • ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (P1.vCoord ξ₁ (y + v₀))) := by
        refine ContinuousLinearMap.ext fun ⟨w0, w1⟩ => ?_
        have h0 : V2 0 y = a (y 1) • V1 0 (y + v₀) := by
          change a (y 1) • V1 0 (y + v₀) + (if (0 : Fin 2) = 1 then _ else 0) = _
          simp
        have h1 : V2 1 y = a (y 1) • V1 1 (y + v₀) + deriv a (y 1) • P1.vCoord ξ₁ (y + v₀) := by
          change a (y 1) • V1 1 (y + v₀) + (if (1 : Fin 2) = 1 then _ else 0) = _
          simp
        change w0 • V2 0 y + w1 • V2 1 y =
          a (y 1) • (w0 • V1 0 (y + v₀) + w1 • V1 1 (y + v₀)) +
          deriv a (y 1) • (w1 • P1.vCoord ξ₁ (y + v₀))
        rw [h0, h1, smul_add, smul_add, smul_comm w0 (a (y 1)), smul_comm w1 (a (y 1)),
          smul_comm w1 (deriv a (y 1)), add_assoc]
      rw [hv_eq, hU_eq, hV_eq, pv_smul_add_proj]
      have hpv := pv_agree_shift C₁ C₂ s₀ (X₂.liftMap z) y (hH _ hyS) (hJ _ hyS) hu_eq hysrc
        (P1.vCoord ξ₁ (y + v₀)) (FloerColumns.atPoint (F := X₁) U1 (y + v₀))
        (FloerColumns.atPoint (F := X₁) V1 (y + v₀)) (floerTS v)
      rw [hpv, ← hy1 v]
      have hproj : cylinderProject (X₂.complexAt (floerTS y).2 (X₂.liftMap z) (X₂.localMap (X₂.liftMap z) (floerTS y)))
          (deriv a (y 1) • ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (P1.vCoord ξ₁ (y + v₀)))) (floerTS v) =
          deriv a (y 1) • X₂.toCoords (X₂.liftMap z) (X₂.liftMap y)
            (projDsAt (P₂.J (y 1)) (X₂.liftMap y) (ξ₁ (y + v₀)) v) := by
        have hpc : P1.vCoord ξ₁ (y + v₀) = X₂.toCoords (X₂.liftMap z) (X₂.liftMap y) (ξ₁ (y + v₀)) := by
          change X₁.toCoords (X₂.liftMap z) (X₁.liftMap (y + v₀)) (ξ₁ (y + v₀)) = _
          rw [← hu_eq]; rfl
        have hsm : ∀ (J0 : T.E →L[ℝ] T.E) (c : ℝ) (L : (ℝ × ℝ) →L[ℝ] T.E) (w : ℝ × ℝ),
            cylinderProject J0 (c • L) w = c • cylinderProject J0 L w := fun J0 c L w => by
          unfold cylinderProject
          simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
            ContinuousLinearMap.comp_apply, _root_.map_smul, smul_add]
          module
        rw [hpc, hsm, ← projDsAt_toCoords (X₂.liftMap z) y hysrc (ξ₁ (y + v₀)) v]
      rw [hproj]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, map_add, _root_.map_smul]
      have heq_to : X₁.toCoords (X₂.liftMap z) (X₁.liftMap (y + v₀)) (η₁ (y + v₀) v) =
          X₂.toCoords (X₂.liftMap z) (X₂.liftMap y) (η₁ (y + v₀) v) := by
        change T.toCoords (X₂.liftMap z) (X₁.liftMap (y + v₀)) (η₁ (y + v₀) v) =
          T.toCoords (X₂.liftMap z) (X₂.liftMap y) (η₁ (y + v₀) v)
        rw [hu_eq]
      rw [heq_to]; rfl
    calc η₂ y v
        = X₂.fromCoords (X₂.liftMap z) (extChartAt T.I (X₂.liftMap z) (X₂.liftMap y))
            (X₂.toCoords (X₂.liftMap z) (X₂.liftMap y) (η₂ y v)) := (hinj _).symm
      _ = X₂.fromCoords (X₂.liftMap z) (extChartAt T.I (X₂.liftMap z) (X₂.liftMap y))
            (X₂.toCoords (X₂.liftMap z) (X₂.liftMap y)
              ((a (y 1) • η₁ (y + v₀) + deriv a (y 1) • projDsAt (P₂.J (y 1)) (u₂.outward true y) (ξ₁ (y + v₀))) v)) :=
          congrArg _ hto
      _ = (a (y 1) • η₁ (y + v₀) + deriv a (y 1) • projDsAt (P₂.J (y 1)) (u₂.outward true y) (ξ₁ (y + v₀))) v := hinj _
  -- Assemble countable cover of `U_S` by explicit rational boxes (avoids SecondCountableTopology PlaneCoord)
  choose rad hrad hrad_ae using hball
  let box : ℤ × ℤ × ℕ → Set PlaneCoord := fun q =>
    {y : PlaneCoord | |y 0 - (q.1 : ℝ) / ((q.2.2 : ℝ) + 1)| < 1 / ((q.2.2 : ℝ) + 1) ∧
      |y 1 - (q.2.1 : ℝ) / ((q.2.2 : ℝ) + 1)| < 1 / ((q.2.2 : ℝ) + 1)}
  let good : Set (ℤ × ℤ × ℕ) := {q | ∃ z : U_S, box q ⊆ ball z.1 (rad z.1 z.2)}
  have hgood_ae : ∀ q ∈ good, ∀ᵐ y ∂volume, y ∈ box q →
      η₂ y = a (y 1) • η₁ (y + v₀) + deriv a (y 1) • projDsAt (P₂.J (y 1)) (u₂.outward true y) (ξ₁ (y + v₀)) := by
    rintro q ⟨⟨z, hz⟩, hsub_q⟩
    have h1 := hrad_ae z hz
    rw [ae_restrict_iff' isOpen_ball.measurableSet] at h1
    filter_upwards [h1] with y hy hyq
    exact hy (hsub_q hyq)
  have hall : ∀ᵐ y ∂volume, ∀ q ∈ good, y ∈ box q →
      η₂ y = a (y 1) • η₁ (y + v₀) + deriv a (y 1) • projDsAt (P₂.J (y 1)) (u₂.outward true y) (ξ₁ (y + v₀)) :=
    (ae_ball_iff (Set.to_countable good)).2 hgood_ae
  rw [ae_restrict_iff' hU_S.measurableSet]
  filter_upwards [hall] with y hy hyU
  obtain ⟨m, hm⟩ := exists_nat_gt (4 / rad y hyU)
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  let k0 : ℤ := ⌊y 0 * ((m : ℝ) + 1)⌋
  let k1 : ℤ := ⌊y 1 * ((m : ℝ) + 1)⌋
  let q : ℤ × ℤ × ℕ := (k0, k1, m)
  have hdiv_sub : ∀ a b c : ℝ, 0 < c → a - b / c = (a * c - b) / c := fun a b c hc => by field_simp
  have hyq : y ∈ box q := by
    have h0a : (k0 : ℝ) ≤ y 0 * ((m : ℝ) + 1) := Int.floor_le _
    have h0b : y 0 * ((m : ℝ) + 1) < (k0 : ℝ) + 1 := Int.lt_floor_add_one _
    have h1a : (k1 : ℝ) ≤ y 1 * ((m : ℝ) + 1) := Int.floor_le _
    have h1b : y 1 * ((m : ℝ) + 1) < (k1 : ℝ) + 1 := Int.lt_floor_add_one _
    refine ⟨?_, ?_⟩
    · rw [hdiv_sub _ _ _ hm_pos, abs_div, abs_of_pos hm_pos, div_lt_div_iff_of_pos_right hm_pos, abs_lt]
      constructor <;> linarith
    · rw [hdiv_sub _ _ _ hm_pos, abs_div, abs_of_pos hm_pos, div_lt_div_iff_of_pos_right hm_pos, abs_lt]
      constructor <;> linarith
  have hq_good : q ∈ good := by
    refine ⟨⟨y, hyU⟩, fun w hw => ?_⟩
    rw [Metric.mem_ball, dist_eq_norm, EuclideanSpace.norm_eq]
    have h2eq : (1 : ℝ) / ((m : ℝ) + 1) + 1 / ((m : ℝ) + 1) = 2 / ((m : ℝ) + 1) := by ring
    have h0w : |w 0 - y 0| < 2 / ((m : ℝ) + 1) := by
      have h1 := abs_sub_le (w 0) ((k0 : ℝ) / ((m : ℝ) + 1)) (y 0)
      rw [abs_sub_comm ((k0 : ℝ) / ((m : ℝ) + 1)) (y 0)] at h1
      linarith [hw.1, hyq.1, h2eq]
    have h1w : |w 1 - y 1| < 2 / ((m : ℝ) + 1) := by
      have h1 := abs_sub_le (w 1) ((k1 : ℝ) / ((m : ℝ) + 1)) (y 1)
      rw [abs_sub_comm ((k1 : ℝ) / ((m : ℝ) + 1)) (y 1)] at h1
      linarith [hw.2, hyq.2, h2eq]
    have h4 : 4 / ((m : ℝ) + 1) < rad y hyU := by
      rw [div_lt_iff₀ hm_pos]
      have hrp := hrad y hyU
      have hdiv := (div_lt_iff₀ hrp).1 hm
      nlinarith
    have hsq : ∑ i : Fin 2, ‖(w - y) i‖ ^ 2 < (rad y hyU) ^ 2 := by
      rw [Fin.sum_univ_two]
      have ha0 : ‖(w - y) 0‖ = |w 0 - y 0| := rfl
      have ha1 : ‖(w - y) 1‖ = |w 1 - y 1| := rfl
      rw [ha0, ha1]
      have h0s : |w 0 - y 0| ^ 2 < (2 / ((m : ℝ) + 1)) ^ 2 := by nlinarith [abs_nonneg (w 0 - y 0)]
      have h1s : |w 1 - y 1| ^ 2 < (2 / ((m : ℝ) + 1)) ^ 2 := by nlinarith [abs_nonneg (w 1 - y 1)]
      have hdiff : (4 / ((m : ℝ) + 1)) ^ 2 - 2 * (2 / ((m : ℝ) + 1)) ^ 2 = 8 / ((m : ℝ) + 1) ^ 2 := by
        field_simp; ring
      have hsum : 2 * (2 / ((m : ℝ) + 1)) ^ 2 ≤ (4 / ((m : ℝ) + 1)) ^ 2 := by
        have : (0 : ℝ) ≤ 8 / ((m : ℝ) + 1) ^ 2 := by positivity
        linarith
      have h4pos : (0 : ℝ) < 4 / ((m : ℝ) + 1) := by positivity
      have h4sq : (4 / ((m : ℝ) + 1)) ^ 2 < (rad y hyU) ^ 2 := by nlinarith [hrad y hyU]
      linarith
    calc Real.sqrt (∑ i : Fin 2, ‖(w - y) i‖ ^ 2)
        < Real.sqrt ((rad y hyU) ^ 2) := Real.sqrt_lt_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _) hsq
      _ = rad y hyU := Real.sqrt_sq (hrad y hyU).le
  exact hy q hq_good hyq

/-- Direct stage-level locality + axial-cutoff Leibniz + axial-shift equivariance for
`IsFloerLinearizationOn` on `FloerStage`s. -/
theorem floerStageDeriv_shift_leibniz {T : FloerTarget} {k : ℕ} {δ : ℝ}
    {p₁ q₁ p₂ q₂ : FloerEnd T} {R₁ R₂ : ℕ}
    {s₁ : FloerStage T p₁ q₁ k δ R₁} {s₂ : FloerStage T p₂ q₂ k δ R₂}
    {W₁ Y₁ W₂ Y₂ : Type}
    [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁]
    [NormedAddCommGroup W₂] [NormedSpace ℝ W₂] [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂]
    {ms₁ : FloerSourceModel s₁.includeData.1 W₁} {mt₁ : FloerTargetModel s₁.includeData.1 Y₁}
    {D₁ : W₁ →L[ℝ] Y₁} (hD₁ : IsFloerLinearizationOn ms₁ mt₁ D₁)
    {ms₂ : FloerSourceModel s₂.includeData.1 W₂} {mt₂ : FloerTargetModel s₂.includeData.1 Y₂}
    {D₂ : W₂ →L[ℝ] Y₂} (hD₂ : IsFloerLinearizationOn ms₂ mt₂ D₂)
    (S_open : Set ℝ) (hS_open : IsOpen S_open) (s₀ : ℝ)
    (hH : ∀ s ∈ S_open, s₂.path.H s = s₁.path.H (s + s₀))
    (hJ : ∀ s ∈ S_open, s₂.path.J s = s₁.path.J (s + s₀))
    (hu : ∀ y : PlaneCoord, y 1 ∈ S_open → s₂.map.outward true y = s₁.map.outward true (y + s₀ • planeDir 1))
    {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a)
    {w₁ : W₁} {ξ₁ : PlaneCoord → T.E} {η₁ : PlaneCoord → (PlaneCoord →L[ℝ] T.E)}
    (hξ₁ : ms₁.rel w₁ ξ₁) (hη₁ : mt₁.rel (D₁ w₁) η₁)
    {w₂ : W₂} {ξ₂ : PlaneCoord → T.E} {η₂ : PlaneCoord → (PlaneCoord →L[ℝ] T.E)}
    (hξ₂ : ms₂.rel w₂ ξ₂) (hη₂ : mt₂.rel (D₂ w₂) η₂)
    (hξ_eq : ∀ᵐ y ∂volume.restrict {y : PlaneCoord | y 1 ∈ S_open},
      ξ₂ y = a (y 1) • ξ₁ (y + s₀ • planeDir 1)) :
    ∀ᵐ y ∂volume.restrict {y : PlaneCoord | y 1 ∈ S_open},
      η₂ y = a (y 1) • η₁ (y + s₀ • planeDir 1) +
        deriv a (y 1) • projDsAt (s₂.path.J (y 1)) (s₂.map.outward true y) (ξ₁ (y + s₀ • planeDir 1)) := by
  obtain ⟨C₁⟩ := hD₁.1
  obtain ⟨C₂⟩ := hD₂.1
  have hw₁ : FloerWeakEquation C₁ .trajectory ξ₁ η₁ := hD₁.weak C₁ hξ₁ hη₁
  have hw₂ : FloerWeakEquation C₂ .trajectory ξ₂ η₂ := hD₂.weak C₂ hξ₂ hη₂
  exact floerWeakEquation_shift_leibniz C₁ C₂
    S_open hS_open s₀ hH hJ hu ha hw₁ hw₂ hξ_eq

/-- Pure locality (`s₀ = 0, a = 1`): if `s₁, s₂` agree on `S_open` and `ξ₁ =ᵐ ξ₂` on `S_open`,
then `η₁ =ᵐ η₂` on `S_open`. -/
theorem floerStageDeriv_local_eq {T : FloerTarget} {k : ℕ} {δ : ℝ}
    {p₁ q₁ p₂ q₂ : FloerEnd T} {R₁ R₂ : ℕ}
    {s₁ : FloerStage T p₁ q₁ k δ R₁} {s₂ : FloerStage T p₂ q₂ k δ R₂}
    {W₁ Y₁ W₂ Y₂ : Type}
    [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁]
    [NormedAddCommGroup W₂] [NormedSpace ℝ W₂] [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂]
    {ms₁ : FloerSourceModel s₁.includeData.1 W₁} {mt₁ : FloerTargetModel s₁.includeData.1 Y₁}
    {D₁ : W₁ →L[ℝ] Y₁} (hD₁ : IsFloerLinearizationOn ms₁ mt₁ D₁)
    {ms₂ : FloerSourceModel s₂.includeData.1 W₂} {mt₂ : FloerTargetModel s₂.includeData.1 Y₂}
    {D₂ : W₂ →L[ℝ] Y₂} (hD₂ : IsFloerLinearizationOn ms₂ mt₂ D₂)
    (S_open : Set ℝ) (hS_open : IsOpen S_open)
    (hH : ∀ s ∈ S_open, s₂.path.H s = s₁.path.H s)
    (hJ : ∀ s ∈ S_open, s₂.path.J s = s₁.path.J s)
    (hu : ∀ y : PlaneCoord, y 1 ∈ S_open → s₂.map.outward true y = s₁.map.outward true y)
    {w₁ : W₁} {ξ₁ : PlaneCoord → T.E} {η₁ : PlaneCoord → (PlaneCoord →L[ℝ] T.E)}
    (hξ₁ : ms₁.rel w₁ ξ₁) (hη₁ : mt₁.rel (D₁ w₁) η₁)
    {w₂ : W₂} {ξ₂ : PlaneCoord → T.E} {η₂ : PlaneCoord → (PlaneCoord →L[ℝ] T.E)}
    (hξ₂ : ms₂.rel w₂ ξ₂) (hη₂ : mt₂.rel (D₂ w₂) η₂)
    (hξ_eq : ∀ᵐ y ∂volume.restrict {y : PlaneCoord | y 1 ∈ S_open}, ξ₂ y = ξ₁ y) :
    ∀ᵐ y ∂volume.restrict {y : PlaneCoord | y 1 ∈ S_open}, η₂ y = η₁ y := by
  have h := floerStageDeriv_shift_leibniz hD₁ hD₂ S_open hS_open 0
    (fun s hs => by simpa using hH s hs) (fun s hs => by simpa using hJ s hs)
    (fun y hy => by simpa using hu y hy) (a := fun _ => (1 : ℝ)) contDiff_const
    hξ₁ hη₁ hξ₂ hη₂ (by filter_upwards [hξ_eq] with y hy; simpa using hy)
  filter_upwards [h] with y hy
  simpa [deriv_const] using hy

end ShiftLeibniz

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal

end
