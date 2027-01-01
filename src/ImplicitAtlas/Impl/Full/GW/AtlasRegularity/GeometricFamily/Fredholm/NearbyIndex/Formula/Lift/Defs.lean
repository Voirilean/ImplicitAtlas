import ImplicitAtlas.Specs.Full.GW.AtlasFredholmIndexFormulaParts
import ImplicitAtlas.Specs.Full.EL.SectionPointValues

/-!
# Lift Definitions and Holomorphic Chart Helpers

Shared definitions and basic geometry lemmas for
`XT3_GW_REG_FAMILY_FREDHOLM_INDEX_FORMULA_LIFT`.
All accesses to `B : BundleData` use named field projections only.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.FormulaParts
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Lift

variable {I : Context}

/-- Smoothness of the real frame `B.e` of `BundleData` on each chart source, matching
`exists_pullbackBundle` (`Bundle.lean`) and `Frames.smooth` (`Parts.lean`). -/
def FrameSmooth {g : G I} {p : g.D.P} (B : BundleData I g p) : Prop :=
  letI := I.J.ac.manifold
  ∀ (a : B.A) (v : Fin (Module.finrank ℝ I.V) → ℝ),
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V).tangent ∞
      (fun z : (fibCurve g p).N =>
        (⟨fibMap g p ((fibCurve g p).ν z), B.e a z v⟩ : TangentBundle 𝓘(ℝ, I.V) I.X))
      (B.bundle.S.chart a).source

/-- The fibre point in `g.D.C p` under a point of the abstract normalization `(fibCurve g p).N`. -/
def point (g : G I) (p : g.D.P) (z : (fibCurve g p).N) : g.D.C p :=
  g.D.S.P.realise (g.D.base p) ((fibCurve g p).ν z)

/-- The image of a point of `(fibCurve g p).N` in the normalizing Riemann surface `g.D.Riem p`. -/
def toRiem (g : G I) (p : g.D.P) (z : (fibCurve g p).N) : g.D.Riem p :=
  g.D.S.P.norm (g.D.base p) z

lemma point_eq_norm_nu (g : G I) (p : g.D.P) (z : (fibCurve g p).N) :
    point g p z = (g.D.norm p).ν (toRiem g p z) :=
  g.D.S.P.descent (g.D.base p) z

lemma fibMap_eq_u_point (g : G I) (p : g.D.P) (z : (fibCurve g p).N) :
    fibMap g p ((fibCurve g p).ν z) = g.u p (point g p z) := rfl

lemma fibMap_eq_u_norm_nu (g : G I) (p : g.D.P) (z : (fibCurve g p).N) :
    fibMap g p ((fibCurve g p).ν z) = g.u p ((g.D.norm p).ν (toRiem g p z)) := by
  rw [fibMap_eq_u_point, point_eq_norm_nu]

/-- Local coordinate readout of `w.fld p x` in the bundle frames `B.e`. -/
def coordField (g : G I) (w : W g) (p : g.D.P) (B : BundleData I g p) (x : (w.f p).X) :
    SectionFamily B.A (Fin (Module.finrank ℝ I.V)) :=
  fun a y =>
    let z := (B.bundle.S.chart a).symm y
    (B.e a z).symm (w.fld p x (point g p z))

/-- Local coordinate readout of `w.form p h` on `∂₀` in the bundle frames `B.e`. -/
def coordForm (g : G I) (w : W g) (p : g.D.P) (B : BundleData I g p) (h : (w.f p).H) :
    SectionFamily B.A (Fin (Module.finrank ℝ I.V)) :=
  fun a y =>
    let z := (B.bundle.S.chart a).symm y
    (B.e a z).symm
      (w.form p h (toRiem g p z)
        (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ)
          (fun u => toRiem g p ((B.bundle.S.chart a).symm u)) y (planeDir 0)))

/-- Pointwise overlap compatibility of `coordField` from `B.e_trans`. -/
lemma coordField_trans (g : G I) (w : W g) (p : g.D.P) (B : BundleData I g p) (x : (w.f p).X)
    (a b : B.A) {y : PlaneCoord}
    (hy : y ∈ ((B.bundle.S.chart a).symm.trans (B.bundle.S.chart b)).source) :
    coordField g w p B x b (B.bundle.S.chart b ((B.bundle.S.chart a).symm y)) =
      Matrix.mulVec (B.bundle.T.trans a b ((B.bundle.S.chart a).symm y))
        (coordField g w p B x a y) := by
  set z := (B.bundle.S.chart a).symm y
  have hza : z ∈ (B.bundle.S.chart a).source := (B.bundle.S.chart a).map_target hy.1
  have hzb : z ∈ (B.bundle.S.chart b).source := hy.2
  have hsymm : (B.bundle.S.chart b).symm (B.bundle.S.chart b z) = z :=
    (B.bundle.S.chart b).left_inv hzb
  unfold coordField
  dsimp only
  rw [hsymm]
  apply (B.e b z).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, B.e_trans a b z hza hzb,
    ContinuousLinearEquiv.apply_symm_apply]

/-- `coordField` is a compatible section family for `B.bundle.T`. -/
lemma coordField_compatible (g : G I) (w : W g) (p : g.D.P) (B : BundleData I g p) (x : (w.f p).X) :
    IsCompatibleFamily B.bundle.S B.bundle.T (coordField g w p B x) := fun a b =>
  (ae_restrict_mem (B.bundle.hasOpenOverlaps a b).measurableSet).mono fun _ hy =>
    coordField_trans g w p B x a b hy

/-- Real-linear identification `PlaneCoord →L[ℝ] ℂ` sending `y ↦ y 0 + y 1 * I`. -/
def planeToComplex : PlaneCoord →L[ℝ] ℂ :=
  (EuclideanSpace.proj (0 : Fin 2)).smulRight (1 : ℂ) +
    (EuclideanSpace.proj (1 : Fin 2)).smulRight Complex.I

/-- Inverse real-linear identification `ℂ →L[ℝ] PlaneCoord` sending `w ↦ ![w.re, w.im]`. -/
def complexToPlane : ℂ →L[ℝ] PlaneCoord :=
  Complex.reCLM.smulRight (planeDir 0) + Complex.imCLM.smulRight (planeDir 1)

lemma planeToComplex_apply (y : PlaneCoord) :
    planeToComplex y = ((y 0 : ℝ) : ℂ) + ((y 1 : ℝ) : ℂ) * Complex.I := by
  simp [planeToComplex, Complex.real_smul]

lemma complexToPlane_apply (w : ℂ) :
    complexToPlane w = (![w.re, w.im] : PlaneCoord) := by
  ext i
  fin_cases i <;> simp [complexToPlane, planeDir, EuclideanSpace.single_apply]

lemma planeToComplex_complexToPlane (w : ℂ) : planeToComplex (complexToPlane w) = w := by
  rw [complexToPlane_apply, planeToComplex_apply]
  exact Complex.re_add_im w

lemma complexToPlane_planeToComplex (y : PlaneCoord) : complexToPlane (planeToComplex y) = y := by
  rw [planeToComplex_apply, complexToPlane_apply]
  ext i
  fin_cases i <;> simp

lemma planeToComplex_planeDir_zero : planeToComplex (planeDir 0) = 1 := by
  simp [planeToComplex_apply, planeDir, EuclideanSpace.single_apply]

lemma planeToComplex_planeDir_one : planeToComplex (planeDir 1) = Complex.I := by
  simp [planeToComplex_apply, planeDir, EuclideanSpace.single_apply]

/-- Holomorphic `C^ω` maps between 1-dimensional complex manifolds are real `C^∞`. -/
lemma contMDiffOn_real_of_complex {M₁ M₂ : Type*}
    [TopologicalSpace M₁] [ChartedSpace ℂ M₁] [TopologicalSpace M₂] [ChartedSpace ℂ M₂]
    {f : M₁ → M₂} {s : Set M₁}
    (hf : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f s) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f s := by
  intro x hx
  have h := (contMDiffWithinAt_iff.mp (hf x hx))
  rw [contMDiffWithinAt_iff]
  exact ⟨h.1, (h.2.restrict_scalars ℝ).of_le le_top⟩

/-- The inverse chart `(B.bundle.S.chart a).symm` is real `C^∞` on `(B.bundle.S.chart a).target`. -/
lemma chart_symm_contMDiffOn {g : G I} {p : g.D.P} (B : BundleData I g p) (a : B.A) :
    ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (B.bundle.S.chart a).symm (B.bundle.S.chart a).target := by
  have hreal : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
      (fun w : ℂ => (B.bundle.S.chart a).symm ![w.re, w.im])
      {w : ℂ | (![w.re, w.im] : PlaneCoord) ∈ (B.bundle.S.chart a).target} :=
    contMDiffOn_real_of_complex (B.chart_holo a).2.2
  have hcomp : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞
      ((fun w : ℂ => (B.bundle.S.chart a).symm ![w.re, w.im]) ∘ planeToComplex)
      (B.bundle.S.chart a).target := by
    refine hreal.comp planeToComplex.contDiff.contMDiff.contMDiffOn fun y hy => ?_
    change (![(planeToComplex y).re, (planeToComplex y).im] : PlaneCoord) ∈ (B.bundle.S.chart a).target
    rw [← complexToPlane_apply, complexToPlane_planeToComplex]
    exact hy
  refine hcomp.congr fun y _ => ?_
  change (B.bundle.S.chart a).symm y =
    (B.bundle.S.chart a).symm (![(planeToComplex y).re, (planeToComplex y).im] : PlaneCoord)
  rw [← complexToPlane_apply, complexToPlane_planeToComplex]

/-- The chart `B.bundle.S.chart a` is real `C^∞` on `(B.bundle.S.chart a).source`. -/
lemma chart_contMDiffOn {g : G I} {p : g.D.P} (B : BundleData I g p) (a : B.A) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) ∞ (B.bundle.S.chart a) (B.bundle.S.chart a).source := by
  have hreal : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
      (fun z : (fibCurve g p).N => ((B.bundle.S.chart a z 0 : ℝ) : ℂ) +
        ((B.bundle.S.chart a z 1 : ℝ) : ℂ) * Complex.I) (B.bundle.S.chart a).source :=
    contMDiffOn_real_of_complex (B.chart_holo a).2.1
  have hcomp : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) ∞
      (complexToPlane ∘ fun z : (fibCurve g p).N => ((B.bundle.S.chart a z 0 : ℝ) : ℂ) +
        ((B.bundle.S.chart a z 1 : ℝ) : ℂ) * Complex.I) (B.bundle.S.chart a).source :=
    complexToPlane.contDiff.contMDiff.comp_contMDiffOn hreal
  refine hcomp.congr fun z _ => ?_
  change B.bundle.S.chart a z = complexToPlane (((B.bundle.S.chart a z 0 : ℝ) : ℂ) +
    ((B.bundle.S.chart a z 1 : ℝ) : ℂ) * Complex.I)
  rw [← planeToComplex_apply, complexToPlane_planeToComplex]

/-- `toRiem g p ∘ (B.bundle.S.chart a).symm` is real `C^∞` on `(B.bundle.S.chart a).target`. -/
lemma toRiem_chart_symm_contMDiffOn {g : G I} {p : g.D.P} (B : BundleData I g p) (a : B.A) :
    ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞
      (fun u => toRiem g p ((B.bundle.S.chart a).symm u)) (B.bundle.S.chart a).target := by
  have hnorm : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (toRiem g p) :=
    contMDiffOn_univ.mp (contMDiffOn_real_of_complex (g.D.S.P.norm (g.D.base p)).contMDiff.contMDiffOn)
  exact hnorm.comp_contMDiffOn (chart_symm_contMDiffOn B a)

/-- `toRiem g p ∘ (B.bundle.S.chart a).symm` is holomorphic: its differential maps
`planeDir 1` to `I * d(planeDir 0)`. -/
lemma toRiem_chart_symm_holo {g : G I} {p : g.D.P} (B : BundleData I g p) (a : B.A)
    {y : PlaneCoord} (hy : y ∈ (B.bundle.S.chart a).target) :
    (show ℂ from mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ)
      (fun u => toRiem g p ((B.bundle.S.chart a).symm u)) y (planeDir 1)) =
      Complex.I * (show ℂ from mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ)
        (fun u => toRiem g p ((B.bundle.S.chart a).symm u)) y (planeDir 0)) := by
  let fC : ℂ → g.D.Riem p := fun w => toRiem g p ((B.bundle.S.chart a).symm ![w.re, w.im])
  have hW_open : IsOpen {w : ℂ | (![w.re, w.im] : PlaneCoord) ∈ (B.bundle.S.chart a).target} := by
    have hpre : {w : ℂ | (![w.re, w.im] : PlaneCoord) ∈ (B.bundle.S.chart a).target} =
        complexToPlane ⁻¹' (B.bundle.S.chart a).target := by
      ext w; simp [complexToPlane_apply]
    rw [hpre]
    exact (B.bundle.S.isOpen_target a).preimage complexToPlane.continuous
  have hyW : planeToComplex y ∈ {w : ℂ | (![w.re, w.im] : PlaneCoord) ∈ (B.bundle.S.chart a).target} := by
    change (![(planeToComplex y).re, (planeToComplex y).im] : PlaneCoord) ∈ (B.bundle.S.chart a).target
    rw [← complexToPlane_apply, complexToPlane_planeToComplex]
    exact hy
  have hfC_holo : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω fC
      {w : ℂ | (![w.re, w.im] : PlaneCoord) ∈ (B.bundle.S.chart a).target} :=
    (g.D.S.P.norm (g.D.base p)).contMDiff.comp_contMDiffOn (B.chart_holo a).2.2
  have hfC_mdC : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) fC (planeToComplex y) :=
    (hfC_holo.contMDiffAt (hW_open.mem_nhds hyW)).mdifferentiableAt (by simp)
  have hfC_mdR : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) fC (planeToComplex y) :=
    ((contMDiffOn_real_of_complex hfC_holo).contMDiffAt (hW_open.mem_nhds hyW)).mdifferentiableAt (by simp)
  have hEqFun : (fun u => toRiem g p ((B.bundle.S.chart a).symm u)) = fC ∘ planeToComplex := by
    funext u
    change toRiem g p ((B.bundle.S.chart a).symm u) =
      toRiem g p ((B.bundle.S.chart a).symm (![(planeToComplex u).re, (planeToComplex u).im] : PlaneCoord))
    rw [← complexToPlane_apply, complexToPlane_planeToComplex]
  have hcomp : mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ)
      (fun u => toRiem g p ((B.bundle.S.chart a).symm u)) y =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) fC (planeToComplex y)).comp
        (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) planeToComplex y) := by
    rw [hEqFun]
    exact mfderiv_comp y hfC_mdR (planeToComplex.contDiff.contMDiff.mdifferentiable le_top y)
  have hpt_deriv : mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) planeToComplex y = planeToComplex := by
    rw [mfderiv_eq_fderiv]; exact planeToComplex.fderiv
  have hC_eq_R : ∀ v : ℂ,
      (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) fC (planeToComplex y) v) =
        (show ℂ from mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) fC (planeToComplex y) v) := by
    intro v
    have h2 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) fC (planeToComplex y)
        ((mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) fC (planeToComplex y)).restrictScalars ℝ) :=
      ⟨hfC_mdC.hasMFDerivAt.1, hfC_mdC.hasMFDerivAt.2.restrictScalars ℝ⟩
    rw [h2.mfderiv]; rfl
  have hcomp_apply : ∀ v : PlaneCoord,
      (show ℂ from mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ)
        (fun u => toRiem g p ((B.bundle.S.chart a).symm u)) y v) =
        (show ℂ from mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) fC (planeToComplex y) (planeToComplex v)) := by
    intro v
    rw [hcomp, hpt_deriv]
    exact hC_eq_R (planeToComplex v)
  rw [hcomp_apply (planeDir 1), hcomp_apply (planeDir 0),
    planeToComplex_planeDir_one, planeToComplex_planeDir_zero]
  simpa using (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) fC (planeToComplex y)).map_smul Complex.I (1 : ℂ)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Lift
end
