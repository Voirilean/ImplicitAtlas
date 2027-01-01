import Mathlib
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas.Basic

/-!
# Chart representation of the surface complex structure `j`

Defines `modelPullJ`, the pullback of `I * modelTgtVec` into `PlaneCoord` along each chart `a` of
`modelChartSystem`. Crucially, we do NOT assume any chart is holomorphic: we only use smoothness of
`modelChart` / `modelChart.symm` together with the complex manifold structure of `g.D.Riem p`.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted.Model
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas
open Set Metric Topology Filter

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Operator.Chart

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

variable {I : Context} {g : G I}

/-- The coordinate vector in `PlaneCoord` mapped by `d(chart.symm)` to `i · tgtVec`. -/
def modelPullJ (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) (a : ModelChart g p) (y : PlaneCoord) :
    PlaneCoord :=
  mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (modelChart hg hp a) ((modelChart hg hp a).symm y)
    (Complex.I * modelTgtVec hg hp a ((modelChart hg hp a).symm y))

lemma mfderiv_symm_planeDir_zero (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (a : ModelChart g p) {y : PlaneCoord} (hy : y ∈ (modelChart hg hp a).target) :
    mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (modelChart hg hp a).symm y (planeDir 0) =
      modelTgtVec hg hp a ((modelChart hg hp a).symm y) := by
  unfold modelTgtVec
  rw [(modelChart hg hp a).right_inv hy]
  rfl

lemma mfderiv_chart_comp_symm (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (a : ModelChart g p) {y : PlaneCoord} (hy : y ∈ (modelChart hg hp a).target) :
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (modelChart hg hp a) ((modelChart hg hp a).symm y)).comp
      (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (modelChart hg hp a).symm y) =
      ContinuousLinearMap.id ℝ PlaneCoord := by
  have hsymm_md : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (modelChart hg hp a).symm y :=
    ((modelChart_contMDiffOn_symm hg hp a).contMDiffAt
      ((modelChart_isOpen_target hg hp a).mem_nhds hy)).mdifferentiableAt (by simp)
  have hchart_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (modelChart hg hp a)
      ((modelChart hg hp a).symm y) :=
    ((modelChart_contMDiffOn_toFun hg hp a).contMDiffAt
      ((modelChart_isOpen_source hg hp a).mem_nhds ((modelChart hg hp a).map_target hy))).mdifferentiableAt
        (by simp)
  have hev : (modelChart hg hp a ∘ (modelChart hg hp a).symm) =ᶠ[𝓝 y] id := by
    filter_upwards [(modelChart_isOpen_target hg hp a).mem_nhds hy] with z hz
    exact (modelChart hg hp a).right_inv hz
  rw [← (hchart_md.hasMFDerivAt.comp y hsymm_md.hasMFDerivAt).mfderiv, hev.mfderiv_eq, mfderiv_id]
  rfl

lemma mfderiv_symm_comp_chart (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (a : ModelChart g p) {y : PlaneCoord} (hy : y ∈ (modelChart hg hp a).target) :
    (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (modelChart hg hp a).symm y).comp
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (modelChart hg hp a) ((modelChart hg hp a).symm y)) =
      ContinuousLinearMap.id ℝ ℂ := by
  set x := (modelChart hg hp a).symm y
  have hx : x ∈ (modelChart hg hp a).source := (modelChart hg hp a).map_target hy
  have hrinv : (modelChart hg hp a) x = y := (modelChart hg hp a).right_inv hy
  have hsymm_md : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (modelChart hg hp a).symm
      ((modelChart hg hp a) x) := by
    rw [hrinv]
    exact ((modelChart_contMDiffOn_symm hg hp a).contMDiffAt
      ((modelChart_isOpen_target hg hp a).mem_nhds hy)).mdifferentiableAt (by simp)
  have hchart_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (modelChart hg hp a) x :=
    ((modelChart_contMDiffOn_toFun hg hp a).contMDiffAt
      ((modelChart_isOpen_source hg hp a).mem_nhds hx)).mdifferentiableAt (by simp)
  have hev : ((modelChart hg hp a).symm ∘ modelChart hg hp a) =ᶠ[𝓝 x] id := by
    filter_upwards [(modelChart_isOpen_source hg hp a).mem_nhds hx] with z hz
    exact (modelChart hg hp a).left_inv hz
  have hcomp := (hsymm_md.hasMFDerivAt.comp x hchart_md.hasMFDerivAt).mfderiv
  rw [hrinv] at hcomp
  rw [← hcomp, hev.mfderiv_eq, mfderiv_id]
  rfl

lemma mfderiv_chart_tgtVec (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (a : ModelChart g p) {y : PlaneCoord} (hy : y ∈ (modelChart hg hp a).target) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (modelChart hg hp a) ((modelChart hg hp a).symm y)
      (modelTgtVec hg hp a ((modelChart hg hp a).symm y)) = planeDir 0 := by
  rw [← mfderiv_symm_planeDir_zero hg hp a hy]
  exact DFunLike.congr_fun (mfderiv_chart_comp_symm hg hp a hy) (planeDir 0)

lemma mfderiv_symm_modelPullJ (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (a : ModelChart g p) {y : PlaneCoord} (hy : y ∈ (modelChart hg hp a).target) :
    mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (modelChart hg hp a).symm y (modelPullJ hg hp a y) =
      Complex.I * modelTgtVec hg hp a ((modelChart hg hp a).symm y) := by
  unfold modelPullJ
  exact DFunLike.congr_fun (mfderiv_symm_comp_chart hg hp a hy) _

lemma modelPullJ_snd_ne_zero (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (a : ModelChart g p) {y : PlaneCoord} (hy : y ∈ (modelChart hg hp a).target) :
    modelPullJ hg hp a y 1 ≠ 0 := by
  intro h1
  have hw : modelPullJ hg hp a y = (modelPullJ hg hp a y 0) • planeDir 0 := by
    ext i
    fin_cases i <;> simp [planeDir, EuclideanSpace.single_apply, h1]
  have happ := congrArg (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (modelChart hg hp a).symm y) hw
  rw [mfderiv_symm_modelPullJ hg hp a hy, map_smul, mfderiv_symm_planeDir_zero hg hp a hy,
    Complex.real_smul] at happ
  have hne : modelTgtVec hg hp a ((modelChart hg hp a).symm y) ≠ 0 :=
    modelTgtVec_ne_zero hg hp a ((modelChart hg hp a).map_target hy)
  have hI : Complex.I = ((modelPullJ hg hp a y 0 : ℝ) : ℂ) := mul_right_cancel₀ hne happ
  have him := congrArg Complex.im hI
  simp at him

lemma contDiffOn_modelPullJ (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) (a : ModelChart g p) :
    ContDiffOn ℝ ∞ (modelPullJ hg hp a) (modelChart hg hp a).target := by
  intro y₀ hy₀
  suffices ContDiffAt ℝ ∞ (modelPullJ hg hp a) y₀ from this.contDiffWithinAt
  let fa := (modelChart hg hp a).symm
  let ca := modelChart hg hp a
  let x₀ := fa y₀
  let e : PartialHomeomorph (g.D.Riem p) ℂ := chartAt ℂ x₀
  let U : Set PlaneCoord := ca.target ∩ fa ⁻¹' e.source
  have hU_open : IsOpen U :=
    (modelChart_contMDiffOn_symm hg hp a).continuousOn.isOpen_inter_preimage
      (modelChart_isOpen_target hg hp a) e.open_source
  have hy₀U : y₀ ∈ U := ⟨hy₀, mem_chart_source ℂ x₀⟩
  let V : Set ℂ := e.target ∩ e.symm ⁻¹' ca.source
  have hV_open : IsOpen V :=
    e.symm.continuousOn.isOpen_inter_preimage e.open_target (modelChart_isOpen_source hg hp a)
  have hex₀V : e x₀ ∈ V := by
    refine ⟨e.map_source (mem_chart_source ℂ x₀), ?_⟩
    change e.symm (e x₀) ∈ ca.source
    rw [e.left_inv (mem_chart_source ℂ x₀)]
    exact ca.map_target hy₀
  have hF_sm : ContDiffOn ℝ ∞ (e ∘ fa) U := by
    intro y hy
    have h1 := (modelChart_contMDiffOn_symm hg hp a).contMDiffAt
      ((modelChart_isOpen_target hg hp a).mem_nhds hy.1)
    have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e (fa y) :=
      (contMDiffOn_chart (I := 𝓘(ℝ, ℂ)) (x := x₀)).contMDiffAt (e.open_source.mem_nhds hy.2)
    exact (contMDiffAt_iff_contDiffAt.mp (h2.comp y h1)).contDiffWithinAt
  have hG_sm : ContDiffOn ℝ ∞ (ca ∘ e.symm) V := by
    intro z hz
    have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e.symm z :=
      (contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (x := x₀)).contMDiffAt (e.open_target.mem_nhds hz.1)
    have h2 := (modelChart_contMDiffOn_toFun hg hp a).contMDiffAt
      ((modelChart_isOpen_source hg hp a).mem_nhds hz.2)
    exact (contMDiffAt_iff_contDiffAt.mp (h2.comp z h1)).contDiffWithinAt
  let expr : PlaneCoord → PlaneCoord :=
    fun y => fderiv ℝ (ca ∘ e.symm) (e (fa y)) (Complex.I * fderiv ℝ (e ∘ fa) y (planeDir 0))
  have hexpr_sm : ContDiffAt ℝ ∞ expr y₀ := by
    have hF_at : ContDiffAt ℝ ∞ (e ∘ fa) y₀ := hF_sm.contDiffAt (hU_open.mem_nhds hy₀U)
    have hdF_at : ContDiffAt ℝ ∞ (fun y => fderiv ℝ (e ∘ fa) y (planeDir 0)) y₀ :=
      (hF_at.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
    have hIdF : ContDiffAt ℝ ∞ (fun y => Complex.I * fderiv ℝ (e ∘ fa) y (planeDir 0)) y₀ :=
      contDiffAt_const.mul hdF_at
    have hG_at : ContDiffAt ℝ ∞ (ca ∘ e.symm) (e (fa y₀)) := hG_sm.contDiffAt (hV_open.mem_nhds hex₀V)
    have hdG_at : ContDiffAt ℝ ∞ (fun y => fderiv ℝ (ca ∘ e.symm) (e (fa y))) y₀ :=
      (hG_at.fderiv_right (m := ∞) (by simp)).comp y₀ hF_at
    exact hdG_at.clm_apply hIdF
  refine hexpr_sm.congr_of_eventuallyEq ?_
  filter_upwards [hU_open.mem_nhds hy₀U] with y hy
  let x := fa y
  let e' : PartialHomeomorph (g.D.Riem p) ℂ := chartAt ℂ x
  have hx_e : x ∈ e.source := hy.2
  have hx_e' : x ∈ e'.source := mem_chart_source ℂ x
  have hch_holo : DifferentiableAt ℂ (e ∘ e'.symm) (e' x) := by
    have h1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e'.symm (e' x) :=
      (contMDiffOn_chart_symm (I := 𝓘(ℂ, ℂ)) (x := x)).contMDiffAt
        (e'.open_target.mem_nhds (e'.map_source hx_e'))
    have h2 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e (e'.symm (e' x)) :=
      (contMDiffOn_chart (I := 𝓘(ℂ, ℂ)) (x := x₀)).contMDiffAt
        (e.open_source.mem_nhds (by rw [e'.left_inv hx_e']; exact hx_e))
    exact (contMDiffAt_iff_contDiffAt.mp (h2.comp (e' x) h1)).differentiableAt (by simp)
  set lam : ℂ := deriv (e ∘ e'.symm) (e' x)
  have hch_r : HasFDerivAt (e ∘ e'.symm)
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) lam).restrictScalars ℝ) (e' x) :=
    (hch_holo.hasDerivAt.hasFDerivAt).restrictScalars ℝ
  -- Relate `fderiv ℝ (e ∘ fa) y (planeDir 0)` to `lam * modelTgtVec a x`:
  have hfa_md : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) fa y :=
    ((modelChart_contMDiffOn_symm hg hp a).contMDiffAt
      ((modelChart_isOpen_target hg hp a).mem_nhds hy.1)).mdifferentiableAt (by simp)
  have he'fa_diff : DifferentiableAt ℝ (e' ∘ fa) y := by
    have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e' (fa y) :=
      (contMDiffOn_chart (I := 𝓘(ℝ, ℂ)) (x := x)).contMDiffAt (e'.open_source.mem_nhds hx_e')
    exact (contMDiffAt_iff_contDiffAt.mp (h1.comp y
      ((modelChart_contMDiffOn_symm hg hp a).contMDiffAt
        ((modelChart_isOpen_target hg hp a).mem_nhds hy.1)))).differentiableAt (by simp)
  have hmf_fa : mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) fa y = fderiv ℝ (e' ∘ fa) y := by
    rw [hfa_md.mfderiv]
    simp [e', x, extChartAt, fderivWithin_univ, Function.comp_def]
  have hev_F : (e ∘ fa) =ᶠ[𝓝 y] (e ∘ e'.symm) ∘ (e' ∘ fa) := by
    have hopen_fa : IsOpen (ca.target ∩ fa ⁻¹' e'.source) :=
      (modelChart_contMDiffOn_symm hg hp a).continuousOn.isOpen_inter_preimage
        (modelChart_isOpen_target hg hp a) e'.open_source
    filter_upwards [hopen_fa.mem_nhds ⟨hy.1, hx_e'⟩] with z hz
    simp only [Function.comp_apply, e'.left_inv hz.2]
  have hF_deriv : fderiv ℝ (e ∘ fa) y (planeDir 0) = lam * modelTgtVec hg hp a x := by
    have hcomp := (hch_r.comp y he'fa_diff.hasFDerivAt).fderiv
    rw [hev_F.fderiv_eq, hcomp, ContinuousLinearMap.comp_apply]
    change (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) lam) (fderiv ℝ (e' ∘ fa) y (planeDir 0)) = _
    simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_apply, smul_eq_mul,
      mul_comm]
    congr 1
    rw [← hmf_fa]
    exact mfderiv_symm_planeDir_zero hg hp a hy.1
  -- Relate `fderiv ℝ (ca ∘ e.symm) (e x) (lam * w)` to `mfderiv ca x w`:
  have hexV : e x ∈ V := by
    refine ⟨e.map_source hx_e, ?_⟩
    change e.symm (e x) ∈ ca.source
    rw [e.left_inv hx_e]
    exact ca.map_target hy.1
  have hG_diff : DifferentiableAt ℝ (ca ∘ e.symm) (e x) :=
    (hG_sm.contDiffAt (hV_open.mem_nhds hexV)).differentiableAt (by simp)
  have hev_G : (ca ∘ e.symm) ∘ (e ∘ e'.symm) =ᶠ[𝓝 (e' x)] (ca ∘ e'.symm) := by
    have hopen_e' : IsOpen (e'.target ∩ e'.symm ⁻¹' e.source) :=
      e'.symm.continuousOn.isOpen_inter_preimage e'.open_target e.open_source
    have hmem_e' : e' x ∈ e'.target ∩ e'.symm ⁻¹' e.source :=
      ⟨e'.map_source hx_e', by change e'.symm (e' x) ∈ e.source; rw [e'.left_inv hx_e']; exact hx_e⟩
    filter_upwards [hopen_e'.mem_nhds hmem_e'] with z hz
    simp only [Function.comp_apply, e.left_inv hz.2]
  have hca_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) ca x :=
    ((modelChart_contMDiffOn_toFun hg hp a).contMDiffAt
      ((modelChart_isOpen_source hg hp a).mem_nhds (ca.map_target hy.1))).mdifferentiableAt (by simp)
  have hca_mf : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) ca x = fderiv ℝ (ca ∘ e'.symm) (e' x) := by
    rw [hca_md.mfderiv]
    simp [e', x, extChartAt, fderivWithin_univ, Function.comp_def]
  have hG_comp : fderiv ℝ (ca ∘ e'.symm) (e' x) =
      (fderiv ℝ (ca ∘ e.symm) (e x)).comp
        ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) lam).restrictScalars ℝ) := by
    have hG_at : HasFDerivAt (ca ∘ e.symm) (fderiv ℝ (ca ∘ e.symm) (e x))
        ((e ∘ e'.symm) (e' x)) := by
      simpa [Function.comp_apply, e'.left_inv hx_e'] using hG_diff.hasFDerivAt
    have h1 := (hG_at.comp (e' x) hch_r).fderiv
    rw [← hev_G.fderiv_eq, h1]
  have hG_apply : ∀ w : ℂ,
      fderiv ℝ (ca ∘ e.symm) (e x) (lam * w) = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) ca x w := by
    intro w
    rw [hca_mf, hG_comp]
    exact congrArg (fderiv ℝ (ca ∘ e.symm) (e x)) (mul_comm lam w)
  dsimp only [expr, modelPullJ]
  rw [hF_deriv, ← mul_assoc, mul_comm Complex.I lam, mul_assoc, hG_apply]

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Operator.Chart
