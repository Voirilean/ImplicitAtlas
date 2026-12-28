import ImplicitAtlas.Specs.Full.EL.FloerHoferOrientation
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Index.Weight
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerDerivative.Basic

/-! # Exponential weight conjugation helpers for `FloerTransport`

Adapts the `expWeight` Banach isomorphisms and exact affine conjugation identity from
`FloerLinearization.Index.Weight` into reusable public lemmas for building `FloerDataFamily`
weight-change segments.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Existence.Weight

open Set Filter Topology MeasureTheory
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Index
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open scoped Manifold ContDiff ENNReal

/-! ### Conjugation construction -/

/-- Build a `Conjugation` record for any Fredholm operator and continuous linear equivalences. -/
def mkConjugation {W₁ Y₁ W Y : Type}
    [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (D : W₁ →L[ℝ] Y₁) (hD : fredholmCondition D) (e : W₁ ≃L[ℝ] W) (f : Y₁ ≃L[ℝ] Y) :
    Conjugation D e f := by
  let B : W →L[ℝ] Y := conjugated D e f
  have hker_fwd : ∀ a : operatorKernel D, e a.val ∈ LinearMap.ker B.toLinearMap := by
    intro a
    change f (D (e.symm (e a.val))) = 0
    have ha : D a.val = 0 := a.property
    rw [e.symm_apply_apply, ha, map_zero]
  have hker_bwd : ∀ b : operatorKernel B, e.symm b.val ∈ LinearMap.ker D.toLinearMap := by
    intro b
    have hb : f (D (e.symm b.val)) = 0 := b.property
    exact f.injective (hb.trans (map_zero f).symm)
  let kerEquiv : operatorKernel D ≃ₗ[ℝ] operatorKernel B :=
    { toFun := fun a => ⟨e a.val, hker_fwd a⟩
      invFun := fun b => ⟨e.symm b.val, hker_bwd b⟩
      left_inv := fun a => Subtype.ext (e.symm_apply_apply a.val)
      right_inv := fun b => Subtype.ext (e.apply_symm_apply b.val)
      map_add' := fun a b => Subtype.ext (map_add e a.val b.val)
      map_smul' := fun r a => Subtype.ext (map_smul e r a.val) }
  have hrange_fwd : LinearMap.range D.toLinearMap ≤
      (LinearMap.range B.toLinearMap).comap f.toLinearMap := by
    rintro _ ⟨w, rfl⟩
    exact ⟨e w, by change f (D (e.symm (e w))) = f (D w); rw [e.symm_apply_apply]⟩
  have hrange_bwd : LinearMap.range B.toLinearMap ≤
      (LinearMap.range D.toLinearMap).comap f.symm.toLinearMap := by
    rintro _ ⟨w, rfl⟩
    exact ⟨e.symm w, by change D (e.symm w) = f.symm (f (D (e.symm w))); rw [f.symm_apply_apply]⟩
  let cokerFwd : operatorCokernel D →ₗ[ℝ] operatorCokernel B :=
    Submodule.mapQ (LinearMap.range D.toLinearMap) (LinearMap.range B.toLinearMap)
      f.toLinearMap hrange_fwd
  let cokerBwd : operatorCokernel B →ₗ[ℝ] operatorCokernel D :=
    Submodule.mapQ (LinearMap.range B.toLinearMap) (LinearMap.range D.toLinearMap)
      f.symm.toLinearMap hrange_bwd
  let cokerEquiv : operatorCokernel D ≃ₗ[ℝ] operatorCokernel B :=
    LinearEquiv.ofLinear cokerFwd cokerBwd
      (by
        ext y
        change Submodule.Quotient.mk (f (f.symm y)) = Submodule.Quotient.mk y
        rw [f.apply_symm_apply])
      (by
        ext y
        change Submodule.Quotient.mk (f.symm (f y)) = Submodule.Quotient.mk y
        rw [f.symm_apply_apply])
  have hfred : fredholmCondition B := by
    haveI : FiniteDimensional ℝ (operatorKernel D) := hD.2.1
    haveI : FiniteDimensional ℝ (operatorCokernel D) := hD.2.2
    refine ⟨?_, ?_, ?_⟩
    · have hr : Set.range B = f '' Set.range D := by
        ext y
        constructor
        · rintro ⟨w, rfl⟩
          exact ⟨D (e.symm w), ⟨e.symm w, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
          exact ⟨e w, by change f (D (e.symm (e w))) = f (D w); rw [e.symm_apply_apply]⟩
      rw [hr]
      exact f.toHomeomorph.isClosed_image.mpr hD.1
    · exact Module.Finite.of_surjective kerEquiv.toLinearMap kerEquiv.surjective
    · exact Module.Finite.of_surjective cokerEquiv.toLinearMap cokerEquiv.surjective
  exact
    { ker := kerEquiv
      ker_apply := fun _ => rfl
      coker := cokerEquiv
      coker_apply := fun _ => rfl
      fredholm := hfred }

/-! ### Weak derivative & carrier helpers -/

private theorem locallyIntegrableOn_continuous_mul {U : Set PlaneCoord} {a f : PlaneCoord → ℝ}
    (ha : Continuous a) (hf : LocallyIntegrableOn f U volume) :
    LocallyIntegrableOn (fun y => a y * f y) U volume := by
  intro x hx
  obtain ⟨s, hs, hint⟩ := hf x hx
  let t : Set PlaneCoord := {y | ‖a y‖ ≤ ‖a x‖ + 1}
  have ht : t ∈ 𝓝 x := ha.continuousAt.norm.eventually (Iic_mem_nhds (lt_add_one _))
  refine ⟨s ∩ t, Filter.inter_mem hs (nhdsWithin_le_nhds ht), ?_⟩
  have hmeas : MeasurableSet t := isClosed_le ha.norm continuous_const |>.measurableSet
  have hbdd : ∀ᵐ y ∂volume.restrict (s ∩ t), ‖a y‖ ≤ ‖a x‖ + 1 := by
    have : ∀ᵐ y ∂volume.restrict t, ‖a y‖ ≤ ‖a x‖ + 1 :=
      (ae_restrict_mem hmeas).mono fun y hy => hy
    exact ae_mono (Measure.restrict_mono inter_subset_right le_rfl) this
  exact (hint.mono_set inter_subset_left).bdd_mul' ha.aestronglyMeasurable hbdd

private theorem weakDeriv_mul_smooth {U : Set PlaneCoord} (hU : IsOpen U) {v : PlaneCoord}
    {a f g : PlaneCoord → ℝ} (ha : ContDiff ℝ ∞ a) (hfg : chartWeakDeriv U v f g) :
    chartWeakDeriv U v (fun y => a y * f y)
      (fun y => a y * g y + fderiv ℝ a y v * f y) := by
  have ha1 : ContDiff ℝ 1 a := ha.of_le (by simp)
  have hda : Continuous (fun y => fderiv ℝ a y v) :=
    (ha1.continuous_fderiv le_rfl).clm_apply continuous_const
  have hloc1 : LocallyIntegrableOn (fun y => a y * f y) U volume :=
    locallyIntegrableOn_continuous_mul ha.continuous hfg.1
  have hloc2 : LocallyIntegrableOn (fun y => a y * g y + fderiv ℝ a y v * f y) U volume :=
    (locallyIntegrableOn_continuous_mul ha.continuous hfg.2.1).add
      (locallyIntegrableOn_continuous_mul hda hfg.1)
  refine ⟨hloc1, hloc2, fun φ hφ => ?_⟩
  have haφ : IsChartTestFunction U (fun y => a y * φ y) := by
    refine ⟨fun m => (ha.of_le (mod_cast le_top)).mul (hφ.1 m),
      hφ.2.1.mul_left, (tsupport_mul_subset_right (f := a) (g := φ)).trans hφ.2.2⟩
  have hfderiv : ∀ y, fderiv ℝ (fun z => a z * φ z) y v =
      a y * fderiv ℝ φ y v + fderiv ℝ a y v * φ y := by
    intro y
    have hda' : HasFDerivAt a (fderiv ℝ a y) y :=
      (ha.differentiable (by simp) y).hasFDerivAt
    have hdφ' : HasFDerivAt φ (fderiv ℝ φ y) y :=
      ((hφ.1 1).differentiable le_rfl y).hasFDerivAt
    have hmul := (hda'.mul hdφ').fderiv
    have := congrArg (fun L => L v) hmul
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul] at this
    linarith
  have hstep := hfg.2.2 (fun y => a y * φ y) haφ
  have hφ1 : ContDiff ℝ 1 φ := hφ.1 1
  have hdφc : Continuous (fun y => fderiv ℝ φ y v) :=
    (hφ1.continuous_fderiv le_rfl).clm_apply continuous_const
  have hd0 : ∀ y, y ∉ tsupport φ → fderiv ℝ φ y v = 0 := by
    intro y hy
    have : fderiv ℝ φ y = 0 := by
      by_contra hne
      exact hy (support_fderiv_subset ℝ hne)
    rw [this]; rfl
  have h0 : ∀ y, y ∉ tsupport φ → φ y = 0 := fun y hy => image_eq_zero_of_nmem_tsupport hy
  have i1 : IntegrableOn (fun y => (a y * f y) * fderiv ℝ φ y v) U volume :=
    Seminorm.integrableOn_mul_test hU hloc1 hdφc hφ.2.1 hφ.2.2 hd0
  have i2 : IntegrableOn (fun y => (fderiv ℝ a y v * f y) * φ y) U volume :=
    Seminorm.integrableOn_mul_test hU
      (locallyIntegrableOn_continuous_mul hda hfg.1) hφ1.continuous hφ.2.1 hφ.2.2 h0
  have i3 : IntegrableOn (fun y => (a y * g y) * φ y) U volume :=
    Seminorm.integrableOn_mul_test hU
      (locallyIntegrableOn_continuous_mul ha.continuous hfg.2.1) hφ1.continuous hφ.2.1 hφ.2.2 h0
  have hlhs : (∫ y in U, f y * fderiv ℝ (fun z => a z * φ z) y v) =
      (∫ y in U, (a y * f y) * fderiv ℝ φ y v) +
      (∫ y in U, (fderiv ℝ a y v * f y) * φ y) := by
    rw [← integral_add i1 i2]
    refine setIntegral_congr_fun hU.measurableSet fun y _ => ?_
    rw [hfderiv y]; ring
  have hrhs : (∫ y in U, g y * (a y * φ y)) = ∫ y in U, (a y * g y) * φ y :=
    setIntegral_congr_fun hU.measurableSet fun y _ => by ring
  rw [hlhs, hrhs] at hstep
  have hadd : (∫ y in U, (a y * g y + fderiv ℝ a y v * f y) * φ y) =
      (∫ y in U, (a y * g y) * φ y) + (∫ y in U, (fderiv ℝ a y v * f y) * φ y) := by
    rw [← integral_add i3 i2]
    exact setIntegral_congr_fun hU.measurableSet fun y _ => by ring
  rw [hadd]; linarith

private theorem locallyIntegrableOn_congr_ae {U : Set PlaneCoord} {f f' : PlaneCoord → ℝ}
    (hf : f =ᵐ[volume.restrict U] f') (h : LocallyIntegrableOn f U volume) :
    LocallyIntegrableOn f' U volume := by
  intro x hx
  obtain ⟨s, hs, hint⟩ := h x hx
  refine ⟨s ∩ U, Filter.inter_mem hs self_mem_nhdsWithin, ?_⟩
  exact (hint.mono_set inter_subset_left).congr_fun_ae
    (ae_mono (Measure.restrict_mono inter_subset_right le_rfl) hf)

private theorem weakDeriv_congr_both {U : Set PlaneCoord} (_hU : IsOpen U) {v : PlaneCoord}
    {f f' g g' : PlaneCoord → ℝ}
    (hf : f =ᵐ[volume.restrict U] f') (hg : g =ᵐ[volume.restrict U] g')
    (h : chartWeakDeriv U v f g) : chartWeakDeriv U v f' g' := by
  refine ⟨locallyIntegrableOn_congr_ae hf h.1, locallyIntegrableOn_congr_ae hg h.2.1, ?_⟩
  intro φ hφ
  have h1 : (∫ x in U, f' x * fderiv ℝ φ x v) = ∫ x in U, f x * fderiv ℝ φ x v :=
    integral_congr_ae (hf.symm.mono fun x hx => by dsimp only; rw [hx])
  have h2 : (∫ x in U, g' x * φ x) = ∫ x in U, g x * φ x :=
    integral_congr_ae (hg.symm.mono fun x hx => by dsimp only; rw [hx])
  rw [h1, h2, h.2.2 φ hφ]

def transportConn {X : FloerCylinderInput}
    {δ₁ δ₂ : ℝ} (h₁ : 0 < δ₁) (hl₁ : δ₁ ≤ X.δ) (h₂ : 0 < δ₂) (hl₂ : δ₂ ≤ X.δ)
    (C : FloerConnectionData (withWeightInput X h₁ hl₁)) :
    FloerConnectionData (withWeightInput X h₂ hl₂) where
  lc := C.lc
  smooth := C.smooth
  changes := C.changes
  symmetric := C.symmetric
  metric := C.metric

theorem weakEquation_of_transportConn {X : FloerCylinderInput}
    {δ₁ δ₂ : ℝ} {h₁ : 0 < δ₁} {hl₁ : δ₁ ≤ X.δ} {h₂ : 0 < δ₂} {hl₂ : δ₂ ≤ X.δ}
    {C : FloerConnectionData (withWeightInput X h₁ hl₁)}
    {mode : FloerHamiltonianConvention} {ξ : FloerAlong X} {η : FloerForms X}
    (h : FloerWeakEquation (transportConn h₁ hl₁ h₂ hl₂ C) mode ξ η) :
    FloerWeakEquation C mode ξ η := fun P =>
  h ⟨P.base, P.dim, P.frame, P.region, P.isOpen_region, P.isCompact_closure, P.inPatch⟩

private theorem localSobolev_mulAlong {X : FloerCylinderInput} {m : ℕ} (α : ℝ)
    {ξ : FloerAlong X} (hξ : X.IsLocalSobolev m ξ) :
    X.IsLocalSobolev m (mulAlong α ξ) := by
  intro P
  let M : PlaneCoord → Matrix (Fin P.dim) (Fin P.dim) ℝ :=
    fun y => Matrix.diagonal (fun _ => expWeight α y)
  have hM : ∀ r : ℕ, ContDiffOn ℝ r (fun y i j => M y i j) Set.univ := by
    intro r
    refine contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun j => ?_
    by_cases hij : i = j
    · subst hij
      simpa [M] using ((contDiff_expWeight α).of_le (mod_cast le_top)).contDiffOn
    · simpa [M, hij] using (contDiffOn_const (c := (0 : ℝ)))
  have hrel : IsChartRelCompact P.region Set.univ := ⟨P.isCompact_closure, Set.subset_univ _⟩
  have hp : IsSobolevExponent (2 : ℝ≥0∞) := ⟨by norm_num, by norm_num⟩
  obtain ⟨_, _, hmul⟩ := ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.matrixMultiplier
    (Fin P.dim) Set.univ isOpen_univ M hM m 2 hp P.region P.isOpen_region hrel
  have hres := (hmul (P.expr ξ) (hξ P)).1
  have heq : (fun y => (M y).mulVec (P.expr ξ y)) = P.expr (mulAlong α ξ) := by
    funext y i
    simp only [M, Matrix.mulVec_diagonal, FloerPatch.expr, mulAlong, _root_.map_smul,
      Pi.smul_apply, smul_eq_mul]
  rwa [heq] at hres

private theorem isLocalSobolev_weight_congr {X : FloerCylinderInput}
    {δ₁ δ₂ : ℝ} {hδ₁ : 0 < δ₁} {h1 : δ₁ ≤ X.δ} {hδ₂ : 0 < δ₂} {h2 : δ₂ ≤ X.δ}
    {m : ℕ} {ξ : PlaneCoord → X.target.E}
    (hξ : (withWeightInput X hδ₂ h2).IsLocalSobolev m ξ) :
    (withWeightInput X hδ₁ h1).IsLocalSobolev m ξ := fun P =>
  hξ ⟨P.base, P.dim, P.frame, P.region, P.isOpen_region, P.isCompact_closure, P.inPatch⟩

theorem mulAlong_mem_sourceCarrier {x : FloerOperatorDatum}
    {δ₁ δ₂ : ℝ} {hδ₁ : 0 < δ₁} {h1 : δ₁ ≤ x.raw.δ} {hδ₂ : 0 < δ₂} {h2 : δ₂ ≤ x.raw.δ}
    {c : FloerNormChoice x.raw} (hc : 2 ≤ c.cut) (α : ℝ) (hα : δ₁ = δ₂ - α)
    {ξ : PlaneCoord → x.raw.target.E}
    (hξ : ξ ∈ (transportChoice (hδ' := hδ₂) (hle := h2) c).sourceCarrier) :
    mulAlong α ξ ∈ (transportChoice (hδ' := hδ₁) (hle := h1) c).sourceCarrier := by
  refine ⟨?_, localSobolev_mulAlong α (isLocalSobolev_weight_congr hξ.2.1), fun b => ?_⟩
  · filter_upwards [hξ.1] with y hy
    simp only [mulAlong, expWeight_periodic, hy]
  · have htail : IsFloerTail x.raw.k (δ₂ - α) c.cut
        (fun y i => Real.exp (α * y 1) * x.raw.tubeExpr b (c.tube b) ξ y i) :=
      isFloerTail_mul_exp (α := α) (hξ.2.2 b)
    rw [← hα] at htail
    obtain ⟨G, hG, hfin⟩ := htail
    refine ⟨G, fun i ab hab => ?_, hfin⟩
    have hagree : (fun y => Real.exp (α * y 1) * x.raw.tubeExpr b (c.tube b) ξ y i) =ᵐ[
        volume.restrict (endStrip c.cut)]
        fun y => x.raw.tubeExpr b (c.tube b) (mulAlong α ξ) y i := by
      refine (ae_restrict_mem (Seminorm.isOpen_endStrip' c.cut).measurableSet).mono fun y hy => ?_
      have hy2 : 2 ≤ y 1 := le_trans hc hy.le
      simp only [FloerCylinderInput.tubeExpr, mulAlong, _root_.map_smul, Pi.smul_apply, smul_eq_mul,
        expWeight_reflectAt α b hy2]
      rfl
    refine ⟨?_, (hG i ab hab).2.1, (hG i ab hab).2.2⟩
    exact ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.word_congr_left
      hagree _ _ (hG i ab hab).1

theorem mulForms_mem_targetCarrier {x : FloerOperatorDatum}
    {δ₁ δ₂ : ℝ} {hδ₁ : 0 < δ₁} {h1 : δ₁ ≤ x.raw.δ} {hδ₂ : 0 < δ₂} {h2 : δ₂ ≤ x.raw.δ}
    {c : FloerNormChoice x.raw} (hc : 2 ≤ c.cut) (α : ℝ) (hα : δ₁ = δ₂ - α)
    {η : PlaneCoord → (PlaneCoord →L[ℝ] x.raw.target.E)}
    (hη : η ∈ (transportChoice (hδ' := hδ₂) (hle := h2) c).targetCarrier) :
    mulForms α η ∈ (transportChoice (hδ' := hδ₁) (hle := h1) c).targetCarrier := by
  refine ⟨?_, ?_, fun d => ?_⟩
  · filter_upwards [hη.1] with y hy
    simp only [mulForms, expWeight_periodic, hy]
  · filter_upwards [hη.2.1] with y hy v
    simp only [withWeightInput, FloerCylinderInput.liftMap] at hy
    simp only [withWeightInput, FloerCylinderInput.liftMap, mulForms,
      ContinuousLinearMap.smul_apply, hy v, _root_.map_smul, smul_neg]
  · refine ⟨localSobolev_mulAlong α (isLocalSobolev_weight_congr (hη.2.2 d).1), fun b => ?_⟩
    have htail : IsFloerTail (x.raw.k - 1) (δ₂ - α) c.cut
        (fun y i => Real.exp (α * y 1) * x.raw.tubeExpr b (c.tube b) (fun y => η y (planeDir d)) y i) :=
      isFloerTail_mul_exp (α := α) ((hη.2.2 d).2 b)
    rw [← hα] at htail
    obtain ⟨G, hG, hfin⟩ := htail
    refine ⟨G, fun i ab hab => ?_, hfin⟩
    have hagree : (fun y => Real.exp (α * y 1) *
          x.raw.tubeExpr b (c.tube b) (fun y => η y (planeDir d)) y i) =ᵐ[
        volume.restrict (endStrip c.cut)]
        fun y => x.raw.tubeExpr b (c.tube b) (fun y => mulForms α η y (planeDir d)) y i := by
      refine (ae_restrict_mem (Seminorm.isOpen_endStrip' c.cut).measurableSet).mono fun y hy => ?_
      have hy2 : 2 ≤ y 1 := le_trans hc hy.le
      simp only [FloerCylinderInput.tubeExpr, mulForms, ContinuousLinearMap.smul_apply,
        _root_.map_smul, Pi.smul_apply, smul_eq_mul, expWeight_reflectAt α b hy2]
      rfl
    refine ⟨?_, (hG i ab hab).2.1, (hG i ab hab).2.2⟩
    exact ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.word_congr_left
      hagree _ _ (hG i ab hab).1

/-! ### Banach isomorphisms induced by `expWeight` -/

private theorem eq_smul_of_tendsto_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : ℕ → E} {b c : E} {r : ℝ}
    (ha : Tendsto (fun j => a j - b) atTop (𝓝 0))
    (hb : Tendsto (fun j => r • a j - c) atTop (𝓝 0)) :
    r • b = c := by
  have h1 : Tendsto (fun j => r • (a j - b)) atTop (𝓝 0) := by
    simpa [smul_zero] using ha.const_smul r
  have h2 : Tendsto (fun j => r • (a j - b) - (r • a j - c)) atTop (𝓝 (0 - 0)) := h1.sub hb
  simp only [smul_sub, sub_sub_sub_cancel_left, sub_zero] at h2
  exact (sub_eq_zero.1 (tendsto_nhds_unique tendsto_const_nhds h2)).symm

private theorem source_mul_continuous {x : FloerOperatorDatum}
    {δa δb : ℝ} {ha : 0 < δa} {hal : δa ≤ x.raw.δ}
    {hb : 0 < δb} {hbl : δb ≤ x.raw.δ}
    {Wa Wb : Type} [NormedAddCommGroup Wa] [NormedSpace ℝ Wa] [CompleteSpace Wa]
    [NormedAddCommGroup Wb] [NormedSpace ℝ Wb] [CompleteSpace Wb]
    (msa : FloerSourceModel (withWeightDatum x ha hal) Wa)
    (msb : FloerSourceModel (withWeightDatum x hb hbl) Wb)
    (T : Wa →ₗ[ℝ] Wb)
    (hT : ∀ w ξ, msa.rel w ξ → msb.rel (T w) (mulAlong (δa - δb) ξ)) :
    Continuous T := by
  refine T.continuous_of_seq_closed_graph fun u w v hu hv => ?_
  choose ξs hξs using fun n => msa.isRealization.exists_rep (u n)
  obtain ⟨ξ, hξ⟩ := msa.isRealization.exists_rep w
  obtain ⟨ζ, hζ⟩ := msb.isRealization.exists_rep v
  have hts : Tendsto (fun n => msa.choice.sourceNorm (ξs n - ξ)) atTop (𝓝 0) := by
    have e : (fun n => msa.choice.sourceNorm (ξs n - ξ)) = fun n => ‖u n - w‖ := by
      funext n
      exact (msa.isRealization.norm_rep _ _ (FloerOperatorBound.source_sub msa (hξs n) hξ)).symm
    rw [e]; exact tendsto_iff_norm_sub_tendsto_zero.1 hu
  have htt : Tendsto (fun n => msb.choice.sourceNorm
      ((mulAlong (δa - δb) (ξs n) : FloerAlong (withWeightDatum x hb hbl).raw) - ζ)) atTop (𝓝 0) := by
    have e : (fun n => msb.choice.sourceNorm
        ((mulAlong (δa - δb) (ξs n) : FloerAlong (withWeightDatum x hb hbl).raw) - ζ)) =
        fun n => ‖T (u n) - v‖ := by
      funext n
      exact (msb.isRealization.norm_rep _ _
        (FloerOperatorBound.source_sub msb (hT _ _ (hξs n)) hζ)).symm
    rw [e]; exact tendsto_iff_norm_sub_tendsto_zero.1 hv
  have hev : ∀ j : ℕ, ∀ᶠ n in atTop,
      msa.choice.sourceNorm (ξs n - ξ) ≤ (1 / 2 : ℝ) ^ j ∧
      msb.choice.sourceNorm
        ((mulAlong (δa - δb) (ξs n) : FloerAlong (withWeightDatum x hb hbl).raw) - ζ) ≤
        (1 / 2 : ℝ) ^ j := by
    intro j
    have hpos : (0 : ℝ) < (1 / 2) ^ j := by positivity
    filter_upwards [hts.eventually (Iic_mem_nhds hpos), htt.eventually (Iic_mem_nhds hpos)]
      with n a b
    exact ⟨a, b⟩
  obtain ⟨φ, _, hφ⟩ := extraction_forall_of_eventually hev
  have ha' := (Seminorm.alongSeminorm (withWeightDatum x ha hal) msa.choice x.raw.k).2.2.2
    (fun j => ξs (φ j) - ξ)
    (fun j => msa.isRealization.rep_mem _ _ (FloerOperatorBound.source_sub msa (hξs (φ j)) hξ))
    (fun j => (hφ j).1)
  have hb' := (Seminorm.alongSeminorm (withWeightDatum x hb hbl) msb.choice x.raw.k).2.2.2
    (fun j => (mulAlong (δa - δb) (ξs (φ j)) : FloerAlong (withWeightDatum x hb hbl).raw) - ζ)
    (fun j => msb.isRealization.rep_mem _ _
      (FloerOperatorBound.source_sub msb (hT _ _ (hξs (φ j))) hζ))
    (fun j => (hφ j).2)
  have hae : AEEqOnPlane (mulAlong (δa - δb) ξ) ζ := by
    let ξs' : ℕ → PlaneCoord → x.raw.target.E := ξs
    let ξ' : PlaneCoord → x.raw.target.E := ξ
    let ζ' : PlaneCoord → x.raw.target.E := ζ
    filter_upwards [ha', hb'] with y hay hby
    change Tendsto (fun j => ξs' (φ j) y - ξ' y) atTop (𝓝 (0 : x.raw.target.E)) at hay
    change Tendsto (fun j => expWeight (δa - δb) y • ξs' (φ j) y - ζ' y)
      atTop (𝓝 (0 : x.raw.target.E)) at hby
    exact eq_smul_of_tendsto_zero hay hby
  exact msb.isRealization.unique _ _ _ hζ
    (msb.ae_rep (T w) _ _ (hT _ _ hξ) hae (msb.isRealization.rep_mem _ _ hζ))

theorem source_mul_iso_canon {x : FloerOperatorDatum}
    {δ₁ δ₂ : ℝ} {hδ₁ : 0 < δ₁} {h1 : δ₁ ≤ x.raw.δ} {hδ₂ : 0 < δ₂} {h2 : δ₂ ≤ x.raw.δ}
    {c : FloerNormChoice x.raw} (hc : 2 ≤ c.cut)
    {W₁ W₂ : Type} [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [CompleteSpace W₁]
    [NormedAddCommGroup W₂] [NormedSpace ℝ W₂] [CompleteSpace W₂]
    (ms₁ : FloerSourceModel (withWeightDatum x hδ₁ h1) W₁)
    (ms₂ : FloerSourceModel (withWeightDatum x hδ₂ h2) W₂)
    (hc₁ : ms₁.choice = transportChoice (hδ' := hδ₁) (hle := h1) c)
    (hc₂ : ms₂.choice = transportChoice (hδ' := hδ₂) (hle := h2) c) :
    ∃ e : W₂ ≃L[ℝ] W₁, ∀ w ξ, ms₂.rel w ξ → ms₁.rel (e w) (mulAlong (δ₂ - δ₁) ξ) := by
  have fwd : ∀ w : W₂, ∃ v : W₁, ∃ ξ, ms₂.rel w ξ ∧ ms₁.rel v (mulAlong (δ₂ - δ₁) ξ) := by
    intro w
    obtain ⟨ξ, hξ⟩ := ms₂.isRealization.exists_rep w
    have hm : ξ ∈ (transportChoice (hδ' := hδ₂) (hle := h2) c).sourceCarrier := by
      rw [← hc₂]; exact ms₂.isRealization.rep_mem _ _ hξ
    have hm' : mulAlong (δ₂ - δ₁) ξ ∈ ms₁.choice.sourceCarrier := by
      rw [hc₁]; exact mulAlong_mem_sourceCarrier hc (δ₂ - δ₁) (by ring) hm
    obtain ⟨v, hv⟩ := ms₁.isRealization.surj _ hm'
    exact ⟨v, ξ, hξ, hv⟩
  have bwd : ∀ v : W₁, ∃ w : W₂, ∃ ξ, ms₁.rel v ξ ∧ ms₂.rel w (mulAlong (δ₁ - δ₂) ξ) := by
    intro v
    obtain ⟨ξ, hξ⟩ := ms₁.isRealization.exists_rep v
    have hm : ξ ∈ (transportChoice (hδ' := hδ₁) (hle := h1) c).sourceCarrier := by
      rw [← hc₁]; exact ms₁.isRealization.rep_mem _ _ hξ
    have hm' : mulAlong (δ₁ - δ₂) ξ ∈ ms₂.choice.sourceCarrier := by
      rw [hc₂]; exact mulAlong_mem_sourceCarrier hc (δ₁ - δ₂) (by ring) hm
    obtain ⟨w, hw⟩ := ms₂.isRealization.surj _ hm'
    exact ⟨w, ξ, hξ, hw⟩
  choose f hf using fwd
  choose g hg using bwd
  have hf_rep : ∀ w ξ, ms₂.rel w ξ → ms₁.rel (f w) (mulAlong (δ₂ - δ₁) ξ) := by
    intro w ξ hξ
    obtain ⟨ξ₀, hξ₀, hv₀⟩ := hf w
    have hae : ∀ᵐ y : PlaneCoord, ξ₀ y = ξ y := FloerOperatorBound.source_rep_ae ms₂ hξ₀ hξ
    have hm' : mulAlong (δ₂ - δ₁) ξ ∈ ms₁.choice.sourceCarrier := by
      rw [hc₁]
      exact mulAlong_mem_sourceCarrier hc (δ₂ - δ₁) (by ring)
        (hc₂ ▸ ms₂.isRealization.rep_mem _ _ hξ)
    exact ms₁.ae_rep (f w) _ _ hv₀ (hae.mono fun y hy => by simp [mulAlong, hy]) hm'
  have hg_rep : ∀ v ξ, ms₁.rel v ξ → ms₂.rel (g v) (mulAlong (δ₁ - δ₂) ξ) := by
    intro v ξ hξ
    obtain ⟨ξ₀, hξ₀, hw₀⟩ := hg v
    have hae : ∀ᵐ y : PlaneCoord, ξ₀ y = ξ y := FloerOperatorBound.source_rep_ae ms₁ hξ₀ hξ
    have hm' : mulAlong (δ₁ - δ₂) ξ ∈ ms₂.choice.sourceCarrier := by
      rw [hc₂]
      exact mulAlong_mem_sourceCarrier hc (δ₁ - δ₂) (by ring)
        (hc₁ ▸ ms₁.isRealization.rep_mem _ _ hξ)
    exact ms₂.ae_rep (g v) _ _ hw₀ (hae.mono fun y hy => by simp [mulAlong, hy]) hm'
  have hmul_cancel : ∀ (α : ℝ) (ξ : PlaneCoord → x.raw.target.E),
      mulAlong (-α) (mulAlong α ξ) = ξ := by
    intro α ξ; funext y
    simp only [mulAlong, smul_smul, mul_comm (expWeight (-α) y), expWeight_mul_neg, one_smul]
  have hlin : ∀ (α : ℝ) (ξ₁ ξ₂ : PlaneCoord → x.raw.target.E),
      mulAlong α (ξ₁ + ξ₂) = mulAlong α ξ₁ + mulAlong α ξ₂ := fun _ _ _ => by
    funext y; simp [mulAlong, smul_add]
  have hsmul : ∀ (α r : ℝ) (ξ : PlaneCoord → x.raw.target.E),
      mulAlong α (r • ξ) = r • mulAlong α ξ := fun α r ξ => by
    funext y; exact smul_comm (expWeight α y) r (ξ y)
  let L : W₂ →ₗ[ℝ] W₁ :=
    { toFun := f
      map_add' := fun w w' => by
        obtain ⟨ξ, hξ⟩ := ms₂.isRealization.exists_rep w
        obtain ⟨ξ', hξ'⟩ := ms₂.isRealization.exists_rep w'
        have h1 := hf_rep _ _ (ms₂.isRealization.rel_add _ _ _ _ hξ hξ')
        rw [hlin] at h1
        exact ms₁.isRealization.unique _ _ _ h1
          (ms₁.isRealization.rel_add _ _ _ _ (hf_rep _ _ hξ) (hf_rep _ _ hξ'))
      map_smul' := fun r w => by
        obtain ⟨ξ, hξ⟩ := ms₂.isRealization.exists_rep w
        have h1 := hf_rep _ _ (ms₂.isRealization.rel_smul r _ _ hξ)
        rw [hsmul] at h1
        exact ms₁.isRealization.unique _ _ _ h1
          (ms₁.isRealization.rel_smul r _ _ (hf_rep _ _ hξ)) }
  let L' : W₁ →ₗ[ℝ] W₂ :=
    { toFun := g
      map_add' := fun v v' => by
        obtain ⟨ξ, hξ⟩ := ms₁.isRealization.exists_rep v
        obtain ⟨ξ', hξ'⟩ := ms₁.isRealization.exists_rep v'
        have h1 := hg_rep _ _ (ms₁.isRealization.rel_add _ _ _ _ hξ hξ')
        rw [hlin] at h1
        exact ms₂.isRealization.unique _ _ _ h1
          (ms₂.isRealization.rel_add _ _ _ _ (hg_rep _ _ hξ) (hg_rep _ _ hξ'))
      map_smul' := fun r v => by
        obtain ⟨ξ, hξ⟩ := ms₁.isRealization.exists_rep v
        have h1 := hg_rep _ _ (ms₁.isRealization.rel_smul r _ _ hξ)
        rw [hsmul] at h1
        exact ms₂.isRealization.unique _ _ _ h1
          (ms₂.isRealization.rel_smul r _ _ (hg_rep _ _ hξ)) }
  have hgf : ∀ w : W₂, g (f w) = w := by
    intro w
    obtain ⟨ξ, hξ⟩ := ms₂.isRealization.exists_rep w
    have h1 := hg_rep _ _ (hf_rep _ _ hξ)
    have : δ₁ - δ₂ = -(δ₂ - δ₁) := by ring
    rw [this, hmul_cancel] at h1
    exact ms₂.isRealization.unique _ _ _ h1 hξ
  have hfg : ∀ v : W₁, f (g v) = v := by
    intro v
    obtain ⟨ξ, hξ⟩ := ms₁.isRealization.exists_rep v
    have h1 := hf_rep _ _ (hg_rep _ _ hξ)
    have : δ₂ - δ₁ = -(δ₁ - δ₂) := by ring
    rw [this, hmul_cancel] at h1
    exact ms₁.isRealization.unique _ _ _ h1 hξ
  exact ⟨{ toLinearEquiv := LinearEquiv.ofLinear L L' (LinearMap.ext hfg) (LinearMap.ext hgf)
           continuous_toFun := source_mul_continuous ms₂ ms₁ L hf_rep
           continuous_invFun := source_mul_continuous ms₁ ms₂ L' hg_rep }, hf_rep⟩

private theorem target_mul_continuous {x : FloerOperatorDatum}
    {δa δb : ℝ} {ha : 0 < δa} {hal : δa ≤ x.raw.δ}
    {hb : 0 < δb} {hbl : δb ≤ x.raw.δ}
    {Ya Yb : Type} [NormedAddCommGroup Ya] [NormedSpace ℝ Ya] [CompleteSpace Ya]
    [NormedAddCommGroup Yb] [NormedSpace ℝ Yb] [CompleteSpace Yb]
    (mta : FloerTargetModel (withWeightDatum x ha hal) Ya)
    (mtb : FloerTargetModel (withWeightDatum x hb hbl) Yb)
    (T : Ya →ₗ[ℝ] Yb)
    (hT : ∀ w η, mta.rel w η → mtb.rel (T w) (mulForms (δa - δb) η)) :
    Continuous T := by
  refine T.continuous_of_seq_closed_graph fun u w v hu hv => ?_
  choose ηs hηs using fun n => mta.isRealization.exists_rep (u n)
  obtain ⟨η, hη⟩ := mta.isRealization.exists_rep w
  obtain ⟨ζ, hζ⟩ := mtb.isRealization.exists_rep v
  let ζs : ℕ → FloerForms (withWeightDatum x hb hbl).raw :=
    fun n => (mulForms (δa - δb) (ηs n) : FloerForms (withWeightDatum x hb hbl).raw) - ζ
  have hts : Tendsto (fun n => mta.choice.targetNorm (ηs n - η)) atTop (𝓝 0) := by
    have e : (fun n => mta.choice.targetNorm (ηs n - η)) = fun n => ‖u n - w‖ := by
      funext n
      exact (mta.isRealization.norm_rep _ _ (FloerOperatorBound.target_sub mta (hηs n) hη)).symm
    rw [e]; exact tendsto_iff_norm_sub_tendsto_zero.1 hu
  have htt : Tendsto (fun n => mtb.choice.targetNorm (ζs n)) atTop (𝓝 0) := by
    have e : (fun n => mtb.choice.targetNorm (ζs n)) = fun n => ‖T (u n) - v‖ := by
      funext n
      exact (mtb.isRealization.norm_rep _ _
        (FloerOperatorBound.target_sub mtb (hT _ _ (hηs n)) hζ)).symm
    rw [e]; exact tendsto_iff_norm_sub_tendsto_zero.1 hv
  have hev : ∀ j : ℕ, ∀ᶠ n in atTop,
      mta.choice.targetNorm (ηs n - η) ≤ (1 / 2 : ℝ) ^ j ∧
      mtb.choice.targetNorm (ζs n) ≤ (1 / 2 : ℝ) ^ j := by
    intro j
    have hpos : (0 : ℝ) < (1 / 2) ^ j := by positivity
    filter_upwards [hts.eventually (Iic_mem_nhds hpos), htt.eventually (Iic_mem_nhds hpos)]
      with n a b
    exact ⟨a, b⟩
  obtain ⟨φ, _, hφ⟩ := extraction_forall_of_eventually hev
  have hcomp_ae : ∀ d : Fin 2, ∀ᵐ y : PlaneCoord,
      (mulForms (δa - δb) η) y (planeDir d) = ζ y (planeDir d) := by
    intro d
    have ha_mem : ∀ j, (ηs (φ j) - η) ∈ mta.choice.targetCarrier := fun j =>
      mta.isRealization.rep_mem _ _ (FloerOperatorBound.target_sub mta (hηs (φ j)) hη)
    have ha' := (Seminorm.alongSeminorm (withWeightDatum x ha hal) mta.choice (x.raw.k - 1)).2.2.2
      (fun j y => (ηs (φ j) - η) y (planeDir d))
      (fun j => (FloerModels.mem_targetCarrier_iff.1 (ha_mem j)).2.2 d)
      (fun j => (FloerModels.targetNorm_component mta.choice (ηs (φ j) - η) d).trans (hφ j).1)
    have hb_mem : ∀ j, ζs (φ j) ∈ mtb.choice.targetCarrier := fun j =>
      mtb.isRealization.rep_mem _ _ (FloerOperatorBound.target_sub mtb (hT _ _ (hηs (φ j))) hζ)
    have hb' := (Seminorm.alongSeminorm (withWeightDatum x hb hbl) mtb.choice (x.raw.k - 1)).2.2.2
      (fun j y => ζs (φ j) y (planeDir d))
      (fun j => (FloerModels.mem_targetCarrier_iff.1 (hb_mem j)).2.2 d)
      (fun j => (FloerModels.targetNorm_component mtb.choice (ζs (φ j)) d).trans (hφ j).2)
    filter_upwards [ha', hb'] with y hay hby
    exact eq_smul_of_tendsto_zero hay hby
  have hae : AEEqOnPlane (mulForms (δa - δb) η) ζ := by
    filter_upwards [hcomp_ae 0, hcomp_ae 1] with y h0 h1
    refine ContinuousLinearMap.ext fun v => ?_
    have hv' : v = v 0 • planeDir 0 + v 1 • planeDir 1 := by
      ext i; fin_cases i <;> simp [planeDir, EuclideanSpace.single_apply]
    rw [hv', map_add, map_add, _root_.map_smul, _root_.map_smul, _root_.map_smul, _root_.map_smul,
      h0, h1]
  exact mtb.isRealization.unique _ _ _ hζ
    (mtb.ae_rep (T w) _ _ (hT _ _ hη) hae (mtb.isRealization.rep_mem _ _ hζ))

theorem target_mul_iso_canon {x : FloerOperatorDatum}
    {δ₁ δ₂ : ℝ} {hδ₁ : 0 < δ₁} {h1 : δ₁ ≤ x.raw.δ} {hδ₂ : 0 < δ₂} {h2 : δ₂ ≤ x.raw.δ}
    {c : FloerNormChoice x.raw} (hc : 2 ≤ c.cut)
    {Y₁ Y₂ : Type} [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [CompleteSpace Y₁]
    [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂] [CompleteSpace Y₂]
    (mt₁ : FloerTargetModel (withWeightDatum x hδ₁ h1) Y₁)
    (mt₂ : FloerTargetModel (withWeightDatum x hδ₂ h2) Y₂)
    (hc₁ : mt₁.choice = transportChoice (hδ' := hδ₁) (hle := h1) c)
    (hc₂ : mt₂.choice = transportChoice (hδ' := hδ₂) (hle := h2) c) :
    ∃ e : Y₂ ≃L[ℝ] Y₁, ∀ w η, mt₂.rel w η → mt₁.rel (e w) (mulForms (δ₂ - δ₁) η) := by
  have fwd : ∀ w : Y₂, ∃ v : Y₁, ∃ η, mt₂.rel w η ∧ mt₁.rel v (mulForms (δ₂ - δ₁) η) := by
    intro w
    obtain ⟨η, hη⟩ := mt₂.isRealization.exists_rep w
    have hm : η ∈ (transportChoice (hδ' := hδ₂) (hle := h2) c).targetCarrier := by
      rw [← hc₂]; exact mt₂.isRealization.rep_mem _ _ hη
    have hm' : mulForms (δ₂ - δ₁) η ∈ mt₁.choice.targetCarrier := by
      rw [hc₁]; exact mulForms_mem_targetCarrier hc (δ₂ - δ₁) (by ring) hm
    obtain ⟨v, hv⟩ := mt₁.isRealization.surj _ hm'
    exact ⟨v, η, hη, hv⟩
  have bwd : ∀ v : Y₁, ∃ w : Y₂, ∃ η, mt₁.rel v η ∧ mt₂.rel w (mulForms (δ₁ - δ₂) η) := by
    intro v
    obtain ⟨η, hη⟩ := mt₁.isRealization.exists_rep v
    have hm : η ∈ (transportChoice (hδ' := hδ₁) (hle := h1) c).targetCarrier := by
      rw [← hc₁]; exact mt₁.isRealization.rep_mem _ _ hη
    have hm' : mulForms (δ₁ - δ₂) η ∈ mt₂.choice.targetCarrier := by
      rw [hc₂]; exact mulForms_mem_targetCarrier hc (δ₁ - δ₂) (by ring) hm
    obtain ⟨w, hw⟩ := mt₂.isRealization.surj _ hm'
    exact ⟨w, η, hη, hw⟩
  choose f hf using fwd
  choose g hg using bwd
  have hf_rep : ∀ w η, mt₂.rel w η → mt₁.rel (f w) (mulForms (δ₂ - δ₁) η) := by
    intro w η hη
    obtain ⟨η₀, hη₀, hv₀⟩ := hf w
    have hae : ∀ᵐ y : PlaneCoord, η₀ y = η y := FloerOperatorBound.target_rep_ae mt₂ hη₀ hη
    have hm' : mulForms (δ₂ - δ₁) η ∈ mt₁.choice.targetCarrier := by
      rw [hc₁]
      exact mulForms_mem_targetCarrier hc (δ₂ - δ₁) (by ring)
        (hc₂ ▸ mt₂.isRealization.rep_mem _ _ hη)
    exact mt₁.ae_rep (f w) _ _ hv₀ (hae.mono fun y hy => by simp [mulForms, hy]) hm'
  have hg_rep : ∀ v η, mt₁.rel v η → mt₂.rel (g v) (mulForms (δ₁ - δ₂) η) := by
    intro v η hη
    obtain ⟨η₀, hη₀, hw₀⟩ := hg v
    have hae : ∀ᵐ y : PlaneCoord, η₀ y = η y := FloerOperatorBound.target_rep_ae mt₁ hη₀ hη
    have hm' : mulForms (δ₁ - δ₂) η ∈ mt₂.choice.targetCarrier := by
      rw [hc₂]
      exact mulForms_mem_targetCarrier hc (δ₁ - δ₂) (by ring)
        (hc₁ ▸ mt₁.isRealization.rep_mem _ _ hη)
    exact mt₂.ae_rep (g v) _ _ hw₀ (hae.mono fun y hy => by simp [mulForms, hy]) hm'
  have hmul_cancel : ∀ (α : ℝ) (η : PlaneCoord → (PlaneCoord →L[ℝ] x.raw.target.E)),
      mulForms (-α) (mulForms α η) = η := by
    intro α η; funext y
    simp only [mulForms, smul_smul, mul_comm (expWeight (-α) y), expWeight_mul_neg, one_smul]
  have hlin : ∀ (α : ℝ) (η₁ η₂ : PlaneCoord → (PlaneCoord →L[ℝ] x.raw.target.E)),
      mulForms α (η₁ + η₂) = mulForms α η₁ + mulForms α η₂ := fun _ _ _ => by
    funext y; simp [mulForms, smul_add]
  have hsmul : ∀ (α r : ℝ) (η : PlaneCoord → (PlaneCoord →L[ℝ] x.raw.target.E)),
      mulForms α (r • η) = r • mulForms α η := fun α r η => by
    funext y; exact smul_comm (expWeight α y) r (η y)
  let L : Y₂ →ₗ[ℝ] Y₁ :=
    { toFun := f
      map_add' := fun w w' => by
        obtain ⟨η, hη⟩ := mt₂.isRealization.exists_rep w
        obtain ⟨η', hη'⟩ := mt₂.isRealization.exists_rep w'
        have h1 := hf_rep _ _ (mt₂.isRealization.rel_add _ _ _ _ hη hη')
        rw [hlin] at h1
        exact mt₁.isRealization.unique _ _ _ h1
          (mt₁.isRealization.rel_add _ _ _ _ (hf_rep _ _ hη) (hf_rep _ _ hη'))
      map_smul' := fun r w => by
        obtain ⟨η, hη⟩ := mt₂.isRealization.exists_rep w
        have h1 := hf_rep _ _ (mt₂.isRealization.rel_smul r _ _ hη)
        rw [hsmul] at h1
        exact mt₁.isRealization.unique _ _ _ h1
          (mt₁.isRealization.rel_smul r _ _ (hf_rep _ _ hη)) }
  let L' : Y₁ →ₗ[ℝ] Y₂ :=
    { toFun := g
      map_add' := fun v v' => by
        obtain ⟨η, hη⟩ := mt₁.isRealization.exists_rep v
        obtain ⟨η', hη'⟩ := mt₁.isRealization.exists_rep v'
        have h1 := hg_rep _ _ (mt₁.isRealization.rel_add _ _ _ _ hη hη')
        rw [hlin] at h1
        exact mt₂.isRealization.unique _ _ _ h1
          (mt₂.isRealization.rel_add _ _ _ _ (hg_rep _ _ hη) (hg_rep _ _ hη'))
      map_smul' := fun r v => by
        obtain ⟨η, hη⟩ := mt₁.isRealization.exists_rep v
        have h1 := hg_rep _ _ (mt₁.isRealization.rel_smul r _ _ hη)
        rw [hsmul] at h1
        exact mt₂.isRealization.unique _ _ _ h1
          (mt₂.isRealization.rel_smul r _ _ (hg_rep _ _ hη)) }
  have hgf : ∀ w : Y₂, g (f w) = w := by
    intro w
    obtain ⟨η, hη⟩ := mt₂.isRealization.exists_rep w
    have h1 := hg_rep _ _ (hf_rep _ _ hη)
    have : δ₁ - δ₂ = -(δ₂ - δ₁) := by ring
    rw [this, hmul_cancel] at h1
    exact mt₂.isRealization.unique _ _ _ h1 hη
  have hfg : ∀ v : Y₁, f (g v) = v := by
    intro v
    obtain ⟨η, hη⟩ := mt₁.isRealization.exists_rep v
    have h1 := hf_rep _ _ (hg_rep _ _ hη)
    have : δ₂ - δ₁ = -(δ₁ - δ₂) := by ring
    rw [this, hmul_cancel] at h1
    exact mt₁.isRealization.unique _ _ _ h1 hη
  exact ⟨{ toLinearEquiv := LinearEquiv.ofLinear L L' (LinearMap.ext hfg) (LinearMap.ext hgf)
           continuous_toFun := target_mul_continuous mt₂ mt₁ L hf_rep
           continuous_invFun := target_mul_continuous mt₁ mt₂ L' hg_rep }, hf_rep⟩

/-- General `expWeight` source isomorphism between arbitrary models at weights `δ₁, δ₂ ≤ x.raw.δ`. -/
theorem source_mul_iso_any {x : FloerOperatorDatum}
    {δ₁ δ₂ : ℝ} {hδ₁ : 0 < δ₁} {h1 : δ₁ ≤ x.raw.δ} {hδ₂ : 0 < δ₂} {h2 : δ₂ ≤ x.raw.δ}
    {W₁ W₂ : Type} [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [CompleteSpace W₁]
    [NormedAddCommGroup W₂] [NormedSpace ℝ W₂] [CompleteSpace W₂]
    (ms₁ : FloerSourceModel (withWeightDatum x hδ₁ h1) W₁)
    (ms₂ : FloerSourceModel (withWeightDatum x hδ₂ h2) W₂) :
    ∃ e : W₂ ≃L[ℝ] W₁,
      (∀ w ξ, ms₂.rel w ξ → ms₁.rel (e w) (mulAlong (δ₂ - δ₁) ξ)) ∧
      (∀ v ξ, ms₁.rel v ξ → ms₂.rel (e.symm v) (mulAlong (δ₁ - δ₂) ξ)) := by
  obtain ⟨c, hc⟩ := exists_choice_ge_two x
  obtain ⟨W₁', instW₁g, instW₁s, hW₁c, ms₁', hms₁'⟩ :=
    FloerModels.proved.1 (withWeightDatum x hδ₁ h1) (transportChoice (hδ' := hδ₁) (hle := h1) c)
  obtain ⟨W₂', instW₂g, instW₂s, hW₂c, ms₂', hms₂'⟩ :=
    FloerModels.proved.1 (withWeightDatum x hδ₂ h2) (transportChoice (hδ' := hδ₂) (hle := h2) c)
  letI := instW₁g; letI := instW₁s; letI := hW₁c
  letI := instW₂g; letI := instW₂s; letI := hW₂c
  obtain ⟨e₁, he₁, _⟩ := FloerModels.proved.2.2.1 (withWeightDatum x hδ₁ h1) W₁' W₁ ms₁' ms₁
  obtain ⟨e₂, he₂, _⟩ := FloerModels.proved.2.2.1 (withWeightDatum x hδ₂ h2) W₂ W₂' ms₂ ms₂'
  obtain ⟨ec, hec⟩ := source_mul_iso_canon hc ms₁' ms₂' hms₁' hms₂'
  obtain ⟨ec_inv, hec_inv⟩ := source_mul_iso_canon hc ms₂' ms₁' hms₂' hms₁'
  let e : W₂ ≃L[ℝ] W₁ := (e₂.trans ec).trans e₁
  have hfwd : ∀ w ξ, ms₂.rel w ξ → ms₁.rel (e w) (mulAlong (δ₂ - δ₁) ξ) := fun w ξ hξ =>
    he₁ _ _ (hec _ _ (he₂ _ _ hξ))
  have hbwd : ∀ v ξ, ms₁.rel v ξ → ms₂.rel (e.symm v) (mulAlong (δ₁ - δ₂) ξ) := by
    intro v ξ hξ
    obtain ⟨e₁_inv, he₁_inv, _⟩ := FloerModels.proved.2.2.1 (withWeightDatum x hδ₁ h1) W₁ W₁' ms₁ ms₁'
    obtain ⟨e₂_inv, he₂_inv, _⟩ := FloerModels.proved.2.2.1 (withWeightDatum x hδ₂ h2) W₂' W₂ ms₂' ms₂
    let e' : W₁ ≃L[ℝ] W₂ := (e₁_inv.trans ec_inv).trans e₂_inv
    have he'_rep : ∀ v' ξ', ms₁.rel v' ξ' → ms₂.rel (e' v') (mulAlong (δ₁ - δ₂) ξ') :=
      fun v' ξ' hξ' => he₂_inv _ _ (hec_inv _ _ (he₁_inv _ _ hξ'))
    have hmul_cancel : mulAlong (δ₂ - δ₁) (mulAlong (δ₁ - δ₂) ξ) = ξ := by
      funext y
      simp only [mulAlong, smul_smul,
        show δ₁ - δ₂ = -(δ₂ - δ₁) by ring, expWeight_mul_neg, one_smul]
    have h1 := hfwd (e' v) _ (he'_rep v ξ hξ)
    rw [hmul_cancel] at h1
    have heeq : e (e' v) = v := ms₁.isRealization.unique _ _ _ h1 hξ
    have hsym : e.symm v = e' v := by
      calc e.symm v = e.symm (e (e' v)) := by rw [heeq]
        _ = e' v := e.symm_apply_apply _
    rw [hsym]
    exact he'_rep v ξ hξ
  exact ⟨e, hfwd, hbwd⟩

/-- General `expWeight` target isomorphism between arbitrary models at weights `δ₁, δ₂ ≤ x.raw.δ`. -/
theorem target_mul_iso_any {x : FloerOperatorDatum}
    {δ₁ δ₂ : ℝ} {hδ₁ : 0 < δ₁} {h1 : δ₁ ≤ x.raw.δ} {hδ₂ : 0 < δ₂} {h2 : δ₂ ≤ x.raw.δ}
    {Y₁ Y₂ : Type} [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [CompleteSpace Y₁]
    [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂] [CompleteSpace Y₂]
    (mt₁ : FloerTargetModel (withWeightDatum x hδ₁ h1) Y₁)
    (mt₂ : FloerTargetModel (withWeightDatum x hδ₂ h2) Y₂) :
    ∃ e : Y₂ ≃L[ℝ] Y₁,
      (∀ w η, mt₂.rel w η → mt₁.rel (e w) (mulForms (δ₂ - δ₁) η)) ∧
      (∀ v η, mt₁.rel v η → mt₂.rel (e.symm v) (mulForms (δ₁ - δ₂) η)) := by
  obtain ⟨c, hc⟩ := exists_choice_ge_two x
  obtain ⟨Y₁', instY₁g, instY₁s, hY₁c, mt₁', hmt₁'⟩ :=
    FloerModels.proved.2.1 (withWeightDatum x hδ₁ h1) (transportChoice (hδ' := hδ₁) (hle := h1) c)
  obtain ⟨Y₂', instY₂g, instY₂s, hY₂c, mt₂', hmt₂'⟩ :=
    FloerModels.proved.2.1 (withWeightDatum x hδ₂ h2) (transportChoice (hδ' := hδ₂) (hle := h2) c)
  letI := instY₁g; letI := instY₁s; letI := hY₁c
  letI := instY₂g; letI := instY₂s; letI := hY₂c
  obtain ⟨e₁, he₁, _⟩ := FloerModels.proved.2.2.2 (withWeightDatum x hδ₁ h1) Y₁' Y₁ mt₁' mt₁
  obtain ⟨e₂, he₂, _⟩ := FloerModels.proved.2.2.2 (withWeightDatum x hδ₂ h2) Y₂ Y₂' mt₂ mt₂'
  obtain ⟨ec, hec⟩ := target_mul_iso_canon hc mt₁' mt₂' hmt₁' hmt₂'
  obtain ⟨ec_inv, hec_inv⟩ := target_mul_iso_canon hc mt₂' mt₁' hmt₂' hmt₁'
  let e : Y₂ ≃L[ℝ] Y₁ := (e₂.trans ec).trans e₁
  have hfwd : ∀ w η, mt₂.rel w η → mt₁.rel (e w) (mulForms (δ₂ - δ₁) η) := fun w η hη =>
    he₁ _ _ (hec _ _ (he₂ _ _ hη))
  have hbwd : ∀ v η, mt₁.rel v η → mt₂.rel (e.symm v) (mulForms (δ₁ - δ₂) η) := by
    intro v η hη
    obtain ⟨e₁_inv, he₁_inv, _⟩ := FloerModels.proved.2.2.2 (withWeightDatum x hδ₁ h1) Y₁ Y₁' mt₁ mt₁'
    obtain ⟨e₂_inv, he₂_inv, _⟩ := FloerModels.proved.2.2.2 (withWeightDatum x hδ₂ h2) Y₂' Y₂ mt₂' mt₂
    let e' : Y₁ ≃L[ℝ] Y₂ := (e₁_inv.trans ec_inv).trans e₂_inv
    have he'_rep : ∀ v' η', mt₁.rel v' η' → mt₂.rel (e' v') (mulForms (δ₁ - δ₂) η') :=
      fun v' η' hη' => he₂_inv _ _ (hec_inv _ _ (he₁_inv _ _ hη'))
    have hmul_cancel : mulForms (δ₂ - δ₁) (mulForms (δ₁ - δ₂) η) = η := by
      funext y
      simp only [mulForms, smul_smul,
        show δ₁ - δ₂ = -(δ₂ - δ₁) by ring, expWeight_mul_neg, one_smul]
    have h1 := hfwd (e' v) _ (he'_rep v η hη)
    rw [hmul_cancel] at h1
    have heeq : e (e' v) = v := mt₁.isRealization.unique _ _ _ h1 hη
    have hsym : e.symm v = e' v := by
      calc e.symm v = e.symm (e (e' v)) := by rw [heeq]
        _ = e' v := e.symm_apply_apply _
    rw [hsym]
    exact he'_rep v η hη
  exact ⟨e, hfwd, hbwd⟩

/-! ### Exact affine conjugation identity -/

private theorem principalValue_smul_add {F : FloerCylinderInput} (C : FloerConnectionData F)
    (a : F.target.M) (z : ℝ × ℝ) (c : ℝ) (ξ : F.target.E)
    (D dD L : (ℝ × ℝ) →L[ℝ] F.target.E) (v : ℝ × ℝ) :
    floerPrincipalValue C .trajectory a z (c • ξ) D (c • dD + L) v =
      c • floerPrincipalValue C .trajectory a z ξ D dD v +
        cylinderProject (F.complexAt z.2 a (F.localMap a z)) L v := by
  have hten : ∀ w, floerPrincipalTensor C .trajectory a z (F.localMap a z) (c • ξ) D (c • dD + L) w =
      c • floerPrincipalTensor C .trajectory a z (F.localMap a z) ξ D dD w + L w := by
    intro w
    rw [floerPrincipalTensor_apply, floerPrincipalTensor_apply]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, _root_.map_smul,
      smul_add]
    rw [smul_comm (w.1) c, smul_comm (FloerHamiltonianConvention.trajectory.coeff) c]
    abel
  unfold floerPrincipalValue cylinderProject
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply, hten, map_add, _root_.map_smul, smul_add]
  module

theorem weakEquation_mulWeight_affine {X : FloerCylinderInput}
    (C : FloerConnectionData X) {ξ : FloerAlong X} {η₁ η₂ η_α : FloerForms X}
    (α β : ℝ) (hβ : β ≠ 0)
    (h1 : FloerWeakEquation C .trajectory ξ η₁)
    (h2 : FloerWeakEquation C .trajectory (mulAlong (-β) ξ) η₂)
    (hα : FloerWeakEquation C .trajectory (mulAlong (-α) ξ) η_α) :
    ∀ᵐ y : PlaneCoord,
      mulForms α η_α y = η₁ y + (α / β) • (mulForms β η₂ y - η₁ y) := by
  have key : ∀ P : FloerPatch X, ∀ᵐ y : PlaneCoord, y ∈ P.region →
      mulForms α η_α y = η₁ y + (α / β) • (mulForms β η₂ y - η₁ y) := by
    intro P
    obtain ⟨U, V, hj1⟩ := (h1 P).1
    have hVmul : ∀ γ : ℝ, P.IsFirstJet (mulAlong (-γ) ξ) U
        (fun d y => expWeight (-γ) y • V d y +
          (if d = 1 then (-γ * deriv absSmooth (y 1) * expWeight (-γ) y) • P.vCoord ξ y else 0)) := by
      intro γ
      refine ⟨hj1.1, fun d i => ?_⟩
      have hd := weakDeriv_mul_smooth P.isOpen_region (contDiff_expWeight (-γ)) (hj1.2 d i)
      refine weakDeriv_congr_both P.isOpen_region
        (Eventually.of_forall fun y => by
          simp [FloerPatch.vCoord, mulAlong, _root_.map_smul])
        (Eventually.of_forall fun y => ?_) hd
      have hfd : fderiv ℝ (expWeight (-γ)) y (planeDir d) =
          if d = 1 then -γ * deriv absSmooth (y 1) * expWeight (-γ) y else 0 := by
        rw [(hasFDerivAt_expWeight (-γ) y).fderiv]
        fin_cases d <;> simp [planeDir, EuclideanSpace.single_apply]
      rw [hfd]
      split_ifs with hd1 <;> simp [hd1, map_add, _root_.map_smul]
    have hf1 := (h1 P).2 U V hj1
    have hf2 := (h2 P).2 U _ (hVmul β)
    have hfα := (hα P).2 U _ (hVmul α)
    refine (ae_restrict_iff' P.isOpen_region.measurableSet).1 ?_
    filter_upwards [hf1, hf2, hfα, ae_restrict_mem P.isOpen_region.measurableSet]
      with y hy1 hy2 hyα hyP
    have hm : X.liftMap y ∈ (chartAt X.target.B P.base).source := by
      have h' : X.liftMap y ∈ (extChartAt X.target.I P.base).source := P.inPatch (subset_closure hyP)
      rwa [extChartAt_source] at h'
    have inj := ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection.fromCoords_toCoords
      X P.base hm
    refine ContinuousLinearMap.ext fun v => ?_
    let S0 : (ℝ × ℝ) →L[ℝ] X.target.E :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv absSmooth (y 1) • P.vCoord ξ y)
    have hVeq : ∀ γ : ℝ,
        FloerColumns.atPoint (F := X)
          (fun d z => expWeight (-γ) z • V d z +
            (if d = 1 then (-γ * deriv absSmooth (z 1) * expWeight (-γ) z) • P.vCoord ξ z else 0)) y =
        expWeight (-γ) y • FloerColumns.atPoint (F := X) V y +
          (-γ * expWeight (-γ) y) • S0 := by
      intro γ
      refine ContinuousLinearMap.ext fun w => ?_
      simp only [FloerColumns.atPoint, S0, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte, add_zero]
      module
    have hcoord : ∀ γ : ℝ, ∀ η : FloerForms X,
        (∀ w : PlaneCoord, X.toCoords P.base (X.liftMap y) (η y w) =
          floerPrincipalValue C .trajectory P.base (floerTS y) (P.vCoord (mulAlong (-γ) ξ) y)
            (FloerColumns.atPoint (F := X) U y)
            (FloerColumns.atPoint (F := X)
              (fun d z => expWeight (-γ) z • V d z +
                (if d = 1 then (-γ * deriv absSmooth (z 1) * expWeight (-γ) z) • P.vCoord ξ z else 0)) y)
            (floerTS w)) →
        X.toCoords P.base (X.liftMap y) (mulForms γ η y v) =
          X.toCoords P.base (X.liftMap y) (η₁ y v) -
            γ • cylinderProject (X.complexAt (floerTS y).2 P.base (X.localMap P.base (floerTS y)))
              S0 (floerTS v) := by
      intro γ η hηy
      have hvc : P.vCoord (mulAlong (-γ) ξ) y = expWeight (-γ) y • P.vCoord ξ y := by
        simp [FloerPatch.vCoord, mulAlong, _root_.map_smul]
      have h1' : X.toCoords P.base (X.liftMap y) (mulForms γ η y v) =
          expWeight γ y • X.toCoords P.base (X.liftMap y) (η y v) := by
        simp [mulForms, _root_.map_smul]
      rw [h1', hηy v, hvc, hVeq γ, principalValue_smul_add, ← hy1 v]
      have hcp : cylinderProject (X.complexAt (floerTS y).2 P.base (X.localMap P.base (floerTS y)))
          ((-γ * expWeight (-γ) y) • S0) (floerTS v) =
          (-γ * expWeight (-γ) y) •
            cylinderProject (X.complexAt (floerTS y).2 P.base (X.localMap P.base (floerTS y)))
              S0 (floerTS v) := by
        unfold cylinderProject
        simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
          ContinuousLinearMap.comp_apply, _root_.map_smul, smul_add]
        module
      rw [hcp, smul_add, smul_smul, expWeight_mul_neg, one_smul, smul_smul]
      have hmul : expWeight γ y * (-γ * expWeight (-γ) y) = -γ := by
        calc expWeight γ y * (-γ * expWeight (-γ) y)
            = -γ * (expWeight γ y * expWeight (-γ) y) := by ring
          _ = -γ * 1 := by rw [expWeight_mul_neg]
          _ = -γ := mul_one _
      rw [hmul, neg_smul, sub_eq_add_neg]
    have eqβ := hcoord β η₂ hy2
    have eqα := hcoord α η_α hyα
    have hto : X.toCoords P.base (X.liftMap y) (mulForms α η_α y v) =
        X.toCoords P.base (X.liftMap y)
          ((η₁ y + (α / β) • (mulForms β η₂ y - η₁ y)) v) := by
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.sub_apply, map_add, _root_.map_smul, map_sub]
      rw [eqα, eqβ]
      have hdiv : (α / β) * β = α := div_mul_cancel₀ α hβ
      rw [show (X.toCoords P.base (X.liftMap y) (η₁ y v) -
            β • cylinderProject (X.complexAt (floerTS y).2 P.base (X.localMap P.base (floerTS y)))
              S0 (floerTS v)) - X.toCoords P.base (X.liftMap y) (η₁ y v) =
          -(β • cylinderProject (X.complexAt (floerTS y).2 P.base (X.localMap P.base (floerTS y)))
              S0 (floerTS v)) by abel,
        smul_neg, smul_smul, hdiv, sub_eq_add_neg]
    have e2 := congrArg (X.fromCoords P.base (extChartAt X.target.I P.base (X.liftMap y))) hto
    exact (inj _).symm.trans (e2.trans (inj _))
  choose Q hQ _ using FloerBridge.exists_patch X
  haveI : SecondCountableTopology PlaneCoord :=
    (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.isInducing.secondCountableTopology
  obtain ⟨t, ht, htu⟩ := TopologicalSpace.isOpen_iUnion_countable (fun y => (Q y).region)
    (fun y => (Q y).isOpen_region)
  have h2' : ∀ᵐ z : PlaneCoord, ∀ y ∈ t, z ∈ (Q y).region →
      mulForms α η_α z = η₁ z + (α / β) • (mulForms β η₂ z - η₁ z) :=
    (ae_ball_iff ht).2 fun y _ => key (Q y)
  filter_upwards [h2'] with z hz
  have hm : z ∈ ⋃ y ∈ t, (Q y).region := by
    rw [htu]
    exact mem_iUnion.2 ⟨z, hQ z⟩
  obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 hm
  exact hz y hy hzy

/-- Given linearizations at weights `δ₁ < δ₂` and an intermediate weight `δs = δ₁ + s (δ₂ - δ₁)`,
conjugating `As` into `(W₁, Y₁)` yields the exact affine combination of `A₁` and `conjugated A₂ M₂ N₂`. -/
theorem affine_conj_eq {x : FloerOperatorDatum}
    {δ₁ δs : ℝ} (hδ₁ : 0 < δ₁) (hlt : δ₁ < x.raw.δ)
    (hδs : 0 < δs) (hδs_le : δs ≤ x.raw.δ) {s : ℝ} (hs : δs = δ₁ + s * (x.raw.δ - δ₁))
    {W₁ Y₁ W₂ Y₂ Ws Ys : Type}
    [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁]
    [NormedAddCommGroup W₂] [NormedSpace ℝ W₂] [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂]
    [NormedAddCommGroup Ws] [NormedSpace ℝ Ws] [NormedAddCommGroup Ys] [NormedSpace ℝ Ys]
    (ms₁ : FloerSourceModel (withWeightDatum x hδ₁ hlt.le) W₁)
    (mt₁ : FloerTargetModel (withWeightDatum x hδ₁ hlt.le) Y₁)
    (ms₂ : FloerSourceModel (withWeightDatum x x.raw.small.2.1 le_rfl) W₂)
    (mt₂ : FloerTargetModel (withWeightDatum x x.raw.small.2.1 le_rfl) Y₂)
    (mss : FloerSourceModel (withWeightDatum x hδs hδs_le) Ws)
    (mts : FloerTargetModel (withWeightDatum x hδs hδs_le) Ys)
    (A₁ : W₁ →L[ℝ] Y₁) (hA₁ : IsFloerLinearizationOn ms₁ mt₁ A₁)
    (A₂ : W₂ →L[ℝ] Y₂) (hA₂ : IsFloerLinearizationOn ms₂ mt₂ A₂)
    (As : Ws →L[ℝ] Ys) (hAs : IsFloerLinearizationOn mss mts As)
    (M₂ : W₂ ≃L[ℝ] W₁) (hM₂_inv : ∀ w ξ, ms₁.rel w ξ → ms₂.rel (M₂.symm w) (mulAlong (δ₁ - x.raw.δ) ξ))
    (N₂ : Y₂ ≃L[ℝ] Y₁) (hN₂ : ∀ w η, mt₂.rel w η → mt₁.rel (N₂ w) (mulForms (x.raw.δ - δ₁) η))
    (Ms : Ws ≃L[ℝ] W₁) (hMs_inv : ∀ w ξ, ms₁.rel w ξ → mss.rel (Ms.symm w) (mulAlong (δ₁ - δs) ξ))
    (Ns : Ys ≃L[ℝ] Y₁) (hNs : ∀ w η, mts.rel w η → mt₁.rel (Ns w) (mulForms (δs - δ₁) η)) :
    conjugated As Ms Ns = A₁ + s • (conjugated A₂ M₂ N₂ - A₁) := by
  ext w
  obtain ⟨C⟩ := hA₁.1
  obtain ⟨ξ, hξ⟩ := ms₁.isRealization.exists_rep w
  obtain ⟨η₁, hη₁⟩ := mt₁.isRealization.exists_rep (A₁ w)
  obtain ⟨η₂, hη₂⟩ := mt₂.isRealization.exists_rep (A₂ (M₂.symm w))
  obtain ⟨ηs, hηs⟩ := mts.isRealization.exists_rep (As (Ms.symm w))
  have hξ₂ : ms₂.rel (M₂.symm w) (mulAlong (-(x.raw.δ - δ₁)) ξ) := by
    have h := hM₂_inv w ξ hξ
    rwa [show δ₁ - x.raw.δ = -(x.raw.δ - δ₁) by ring] at h
  have hξs : mss.rel (Ms.symm w) (mulAlong (-(δs - δ₁)) ξ) := by
    have h := hMs_inv w ξ hξ
    rwa [show δ₁ - δs = -(δs - δ₁) by ring] at h
  have heq1 : FloerWeakEquation C .trajectory ξ η₁ := hA₁.weak C hξ hη₁
  have heq2 : FloerWeakEquation C .trajectory (mulAlong (-(x.raw.δ - δ₁)) ξ) η₂ :=
    weakEquation_of_transportConn (hA₂.weak (transportConn hδ₁ hlt.le x.raw.small.2.1 le_rfl C) hξ₂ hη₂)
  have heqs : FloerWeakEquation C .trajectory (mulAlong (-(δs - δ₁)) ξ) ηs :=
    weakEquation_of_transportConn (hAs.weak (transportConn hδ₁ hlt.le hδs hδs_le C) hξs hηs)
  have haff := weakEquation_mulWeight_affine C (δs - δ₁) (x.raw.δ - δ₁)
    (sub_ne_zero.mpr hlt.ne') heq1 heq2 heqs
  have hsdiv : (δs - δ₁) / (x.raw.δ - δ₁) = s := by
    rw [hs, add_sub_cancel_left, mul_div_cancel_right₀ _ (sub_ne_zero.mpr hlt.ne')]
  have hrel_rhs : mt₁.rel ((A₁ + s • (conjugated A₂ M₂ N₂ - A₁)) w)
      (η₁ + s • ((mulForms (x.raw.δ - δ₁) η₂ : FloerForms (withWeightDatum x hδ₁ hlt.le).raw) - η₁)) := by
    have hB₂w : mt₁.rel (conjugated A₂ M₂ N₂ w) (mulForms (x.raw.δ - δ₁) η₂) := hN₂ _ _ hη₂
    have hsub := FloerOperatorBound.target_sub mt₁ hB₂w hη₁
    have hsm := mt₁.isRealization.rel_smul s _ _ hsub
    exact mt₁.isRealization.rel_add _ _ _ _ hη₁ hsm
  have hrel_lhs : mt₁.rel (conjugated As Ms Ns w) (mulForms (δs - δ₁) ηs) := hNs _ _ hηs
  have hae' : AEEqOnPlane (mulForms (δs - δ₁) ηs)
      (η₁ + s • ((mulForms (x.raw.δ - δ₁) η₂ : FloerForms (withWeightDatum x hδ₁ hlt.le).raw) - η₁)) := by
    filter_upwards [haff] with y hy
    rw [hsdiv] at hy
    exact hy
  exact mt₁.isRealization.unique _ _ _
    (mt₁.ae_rep _ _ _ hrel_lhs hae' (mt₁.isRealization.rep_mem _ _ hrel_rhs)) hrel_rhs

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Existence.Weight
