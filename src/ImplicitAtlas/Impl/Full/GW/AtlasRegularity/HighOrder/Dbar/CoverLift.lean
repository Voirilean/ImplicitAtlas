import Mathlib
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Dbar.FiberTaylor
import ImplicitAtlas.Impl.Full.GW.VerticalCoords.Main
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.Rellich.JetShift
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.Rellich.Order

noncomputable section

open scoped Manifold ContDiff ENNReal Topology
open MeasureTheory Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.SectionExp.Mult
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.Rellich
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Dbar

section CoverLift

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  {a : ThickenedMap J β α}

/-- Open subset of `(H.coord i).target` on which `a.u ∘ ν ∘ (H.coord i).symm` lands in the target
chart at `H.center i`. -/
def coverFitSet (H : Cover a) (i : Fin H.count) : Set PlaneCoord :=
  (H.coord i).target ∩
    (fun y => a.u (a.domain.curve.ν ((H.coord i).symm y))) ⁻¹' (chartAt V (H.center i)).source

theorem isOpen_coverFitSet (H : Cover a) (i : Fin H.count) : IsOpen (coverFitSet H i) := by
  have hcont : ContinuousOn (fun y => a.u (a.domain.curve.ν ((H.coord i).symm y)))
      (H.coord i).target :=
    (a.smooth.continuous).comp_continuousOn (H.coord i).symm.continuousOn
  exact hcont.isOpen_inter_preimage (H.coord i).open_target (chartAt V (H.center i)).open_source

theorem relCompact_core_fitSet (H : Cover a) (i : Fin H.count) :
    IsChartRelCompact (H.core i) (coverFitSet H i) :=
  ⟨(H.compact i).1, fun y hy => ⟨(H.compact i).2 hy, H.fits i y hy⟩⟩

/-- Surface chart `H.coord i` restricted to `coverFitSet H i`. -/
def coverChart (H : Cover a) (i : Fin H.count) : PartialEquiv a.domain.curve.N PlaneCoord where
  toFun := H.coord i
  invFun := (H.coord i).symm
  source := (H.coord i).source ∩ H.coord i ⁻¹' coverFitSet H i
  target := coverFitSet H i
  map_source' _ hz := hz.2
  map_target' y hy := ⟨(H.coord i).map_target hy.1, by
    change H.coord i ((H.coord i).symm y) ∈ coverFitSet H i
    rwa [(H.coord i).right_inv hy.1]⟩
  left_inv' _ hz := (H.coord i).left_inv hz.1
  right_inv' _ hy := (H.coord i).right_inv hy.1

theorem isOpen_coverChart_source (H : Cover a) (i : Fin H.count) :
    IsOpen (coverChart H i).source :=
  (H.coord i).continuousOn.isOpen_inter_preimage (H.coord i).open_source (isOpen_coverFitSet H i)

private theorem contDiffOn_targetChartChange (H : Cover a) (i j : Fin H.count) :
    ContDiffOn ℝ ∞ (fun v : V => (chartAt V (H.center j)) ((chartAt V (H.center i)).symm v))
      ((chartAt V (H.center i)).symm.trans (chartAt V (H.center j))).source := by
  haveI : IsManifold 𝓘(ℝ, V) ∞ X := W.symp.manifold
  have h1 : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (chartAt V (H.center i)).symm
      ((chartAt V (H.center i)).symm.trans (chartAt V (H.center j))).source :=
    (contMDiffOn_chart_symm (I := 𝓘(ℝ, V))).mono inter_subset_left
  have h2 : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, V) ∞
      (fun v : V => (chartAt V (H.center j)) ((chartAt V (H.center i)).symm v))
      ((chartAt V (H.center i)).symm.trans (chartAt V (H.center j))).source :=
    (contMDiffOn_chart (I := 𝓘(ℝ, V))).comp h1 fun _ hv => hv.2
  exact contMDiffOn_iff_contDiffOn.1 h2

theorem coverChart_contDiffOn_change (H : Cover a) (i j : Fin H.count) (r : ℕ) :
    ContDiffOn ℝ r (fun y => coverChart H j ((coverChart H i).symm y))
      ((coverChart H i).symm.trans (coverChart H j)).source := by
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  have hmd : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord) ∞
      (fun y => H.coord j ((H.coord i).symm y))
      ((coverChart H i).symm.trans (coverChart H j)).source :=
    (H.smooth j).comp ((H.inv i).mono fun _ hy => hy.1.1) fun _ hy => hy.2.1
  exact (contMDiffOn_iff_contDiffOn.1 hmd).of_le (WithTop.coe_le_coe.mpr le_top)

/-- `ChartSystem` built from a `Cover a` by restricting each chart to `coverFitSet`. -/
def coverChartSystem (H : Cover a) : ChartSystem a.domain.curve.N (Fin H.count) where
  chart := coverChart H
  isOpen_target := isOpen_coverFitSet H
  cover z := by
    obtain ⟨i, hz, hc⟩ := H.covers z
    exact ⟨i, hz, (relCompact_core_fitSet H i).2 (subset_closure hc)⟩
  core := H.core
  isOpen_core := H.isOpen
  relCompact_core := relCompact_core_fitSet H
  core_cover z := by
    obtain ⟨i, hz, hc⟩ := H.covers z
    exact ⟨i, ⟨hz, (relCompact_core_fitSet H i).2 (subset_closure hc)⟩, hc⟩
  regularity := 0
  contDiffOn_change i j := coverChart_contDiffOn_change H i j 0

/-- Frame transition linear map from chart `i` to chart `j` at `z`. -/
def coverTransLin (H : Cover a) (i j : Fin H.count) (z : a.domain.curve.N) :
    (Fin H.dim → ℝ) →ₗ[ℝ] (Fin H.dim → ℝ) :=
  (H.frame.toLinearMap.comp
    (fderiv ℝ (fun v : V => (chartAt V (H.center j)) ((chartAt V (H.center i)).symm v))
      ((chartAt V (H.center i)) (a.u (a.domain.curve.ν z)))).toLinearMap).comp
    H.frame.symm.toLinearMap

/-- Frame transition matrix from chart `i` to chart `j` at `z`. -/
def coverTransMat (H : Cover a) (i j : Fin H.count) (z : a.domain.curve.N) :
    Matrix (Fin H.dim) (Fin H.dim) ℝ :=
  LinearMap.toMatrix' (coverTransLin H i j z)

private theorem coverTransLin_self (H : Cover a) (i : Fin H.count) {z : a.domain.curve.N}
    (hz : z ∈ (coverChart H i).source) :
    coverTransLin H i i z = LinearMap.id := by
  have hx : a.u (a.domain.curve.ν z) ∈ (chartAt V (H.center i)).source := by
    have h : a.u (a.domain.curve.ν ((H.coord i).symm (H.coord i z))) ∈
        (chartAt V (H.center i)).source := hz.2.2
    rwa [(H.coord i).left_inv hz.1] at h
  have ht : (chartAt V (H.center i)) (a.u (a.domain.curve.ν z)) ∈
      (chartAt V (H.center i)).target := (chartAt V (H.center i)).map_source hx
  have hev : (fun v : V => (chartAt V (H.center i)) ((chartAt V (H.center i)).symm v)) =ᶠ[𝓝
      ((chartAt V (H.center i)) (a.u (a.domain.curve.ν z)))] id := by
    filter_upwards [(chartAt V (H.center i)).open_target.mem_nhds ht] with v hv
    exact (chartAt V (H.center i)).right_inv hv
  have hfd : fderiv ℝ (fun v : V => (chartAt V (H.center i)) ((chartAt V (H.center i)).symm v))
      ((chartAt V (H.center i)) (a.u (a.domain.curve.ν z))) = ContinuousLinearMap.id ℝ V := by
    rw [hev.fderiv_eq, fderiv_id]
  ext v
  simp [coverTransLin, hfd]

private theorem coverTransLin_comp (H : Cover a) (i j k : Fin H.count) {z : a.domain.curve.N}
    (hi : z ∈ (coverChart H i).source) (hj : z ∈ (coverChart H j).source)
    (hk : z ∈ (coverChart H k).source) :
    (coverTransLin H j k z).comp (coverTransLin H i j z) = coverTransLin H i k z := by
  have hxi : a.u (a.domain.curve.ν z) ∈ (chartAt V (H.center i)).source := by
    have h : a.u (a.domain.curve.ν ((H.coord i).symm (H.coord i z))) ∈
        (chartAt V (H.center i)).source := hi.2.2
    rwa [(H.coord i).left_inv hi.1] at h
  have hxj : a.u (a.domain.curve.ν z) ∈ (chartAt V (H.center j)).source := by
    have h : a.u (a.domain.curve.ν ((H.coord j).symm (H.coord j z))) ∈
        (chartAt V (H.center j)).source := hj.2.2
    rwa [(H.coord j).left_inv hj.1] at h
  have hxk : a.u (a.domain.curve.ν z) ∈ (chartAt V (H.center k)).source := by
    have h : a.u (a.domain.curve.ν ((H.coord k).symm (H.coord k z))) ∈
        (chartAt V (H.center k)).source := hk.2.2
    rwa [(H.coord k).left_inv hk.1] at h
  set vi := (chartAt V (H.center i)) (a.u (a.domain.curve.ν z))
  set vj := (chartAt V (H.center j)) (a.u (a.domain.curve.ν z))
  set φij : V → V := fun v => (chartAt V (H.center j)) ((chartAt V (H.center i)).symm v)
  set φjk : V → V := fun v => (chartAt V (H.center k)) ((chartAt V (H.center j)).symm v)
  set φik : V → V := fun v => (chartAt V (H.center k)) ((chartAt V (H.center i)).symm v)
  have hvj : φij vi = vj := by
    dsimp only [φij, vi, vj]; rw [(chartAt V (H.center i)).left_inv hxi]
  have hmem_ij : vi ∈ ((chartAt V (H.center i)).symm.trans (chartAt V (H.center j))).source := by
    refine ⟨(chartAt V (H.center i)).map_source hxi, ?_⟩
    show (chartAt V (H.center i)).symm vi ∈ (chartAt V (H.center j)).source
    rwa [(chartAt V (H.center i)).left_inv hxi]
  have hmem_jk : vj ∈ ((chartAt V (H.center j)).symm.trans (chartAt V (H.center k))).source := by
    refine ⟨(chartAt V (H.center j)).map_source hxj, ?_⟩
    show (chartAt V (H.center j)).symm vj ∈ (chartAt V (H.center k)).source
    rwa [(chartAt V (H.center j)).left_inv hxj]
  have hdiff_ij : DifferentiableAt ℝ φij vi :=
    ((contDiffOn_targetChartChange H i j).contDiffAt
      (((chartAt V (H.center i)).symm.trans (chartAt V (H.center j))).open_source.mem_nhds
        hmem_ij)).differentiableAt (by simp)
  have hdiff_jk : DifferentiableAt ℝ φjk vj :=
    ((contDiffOn_targetChartChange H j k).contDiffAt
      (((chartAt V (H.center j)).symm.trans (chartAt V (H.center k))).open_source.mem_nhds
        hmem_jk)).differentiableAt (by simp)
  have hev : (φjk ∘ φij) =ᶠ[𝓝 vi] φik := by
    filter_upwards [((chartAt V (H.center i)).symm.trans
      (chartAt V (H.center j))).open_source.mem_nhds hmem_ij] with v hv
    dsimp only [Function.comp_apply, φjk, φij]
    have hv2 : (chartAt V (H.center i)).symm v ∈ (chartAt V (H.center j)).source := hv.2
    rw [(chartAt V (H.center j)).left_inv hv2]
  have hchain : (fderiv ℝ φjk vj).comp (fderiv ℝ φij vi) = fderiv ℝ φik vi := by
    rw [← hvj, ← fderiv_comp vi (by rwa [hvj]) hdiff_ij, hev.fderiv_eq]
  refine LinearMap.ext fun v => funext fun r' => ?_
  change H.frame ((fderiv ℝ φjk vj)
      (H.frame.symm (H.frame ((fderiv ℝ φij vi) (H.frame.symm v))))) r' =
    H.frame ((fderiv ℝ φik vi) (H.frame.symm v)) r'
  rw [H.frame.symm_apply_apply, ← ContinuousLinearMap.comp_apply, hchain]

theorem coverTransMat_contDiffOn (H : Cover a) (i j : Fin H.count) (r : ℕ) :
    ContDiffOn ℝ r
      (fun y => fun r' c' => coverTransMat H i j ((coverChart H i).symm y) r' c')
      ((coverChart H i).symm.trans (coverChart H j)).source := by
  haveI : IsManifold 𝓘(ℝ, V) ∞ X := W.symp.manifold
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  set S_ij := ((coverChart H i).symm.trans (coverChart H j)).source
  set U_ij := ((chartAt V (H.center i)).symm.trans (chartAt V (H.center j))).source
  have hU_open : IsOpen U_ij :=
    ((chartAt V (H.center i)).symm.trans (chartAt V (H.center j))).open_source
  have hγ : ContDiffOn ℝ ∞ (fun y => (chartAt V (H.center i))
      (a.u (a.domain.curve.ν ((H.coord i).symm y)))) S_ij := by
    have h1 : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, V) ∞
        (fun y => a.u (a.domain.curve.ν ((H.coord i).symm y))) S_ij :=
      a.smooth.comp_contMDiffOn ((H.inv i).mono fun _ hy => hy.1.1)
    have h2 : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, V) ∞
        (fun y => (chartAt V (H.center i)) (a.u (a.domain.curve.ν ((H.coord i).symm y)))) S_ij :=
      (contMDiffOn_chart (I := 𝓘(ℝ, V))).comp h1 fun _ hy => hy.1.2
    exact contMDiffOn_iff_contDiffOn.1 h2
  have hγ_maps : MapsTo (fun y => (chartAt V (H.center i))
      (a.u (a.domain.curve.ν ((H.coord i).symm y)))) S_ij U_ij := by
    intro y hy
    have hxi : a.u (a.domain.curve.ν ((H.coord i).symm y)) ∈ (chartAt V (H.center i)).source :=
      hy.1.2
    have hxj : a.u (a.domain.curve.ν ((H.coord i).symm y)) ∈ (chartAt V (H.center j)).source := by
      have hy21 : (H.coord i).symm y ∈ (H.coord j).source := hy.2.1
      have hz : a.u (a.domain.curve.ν ((H.coord j).symm (H.coord j ((H.coord i).symm y)))) ∈
          (chartAt V (H.center j)).source := hy.2.2.2
      rwa [(H.coord j).left_inv hy21] at hz
    refine ⟨(chartAt V (H.center i)).map_source hxi, ?_⟩
    show (chartAt V (H.center i)).symm
        ((chartAt V (H.center i)) (a.u (a.domain.curve.ν ((H.coord i).symm y)))) ∈
      (chartAt V (H.center j)).source
    rwa [(chartAt V (H.center i)).left_inv hxi]
  have hfd : ContDiffOn ℝ ∞
      (fderiv ℝ (fun v : V => (chartAt V (H.center j)) ((chartAt V (H.center i)).symm v))) U_ij :=
    (contDiffOn_targetChartChange H i j).fderiv_of_isOpen hU_open (by simp)
  have hcomp := hfd.comp hγ hγ_maps
  refine (contDiffOn_pi.2 fun r' => contDiffOn_pi.2 fun c' => ?_).of_le
    (WithTop.coe_le_coe.mpr le_top)
  have heval : ContDiff ℝ ∞ (fun L : V →L[ℝ] V => H.frame (L (H.frame.symm (Pi.single c' 1))) r') :=
    (((ContinuousLinearMap.proj (R := ℝ) r').comp (H.frame : V →L[ℝ] (Fin H.dim → ℝ))).comp
      (ContinuousLinearMap.apply ℝ V (H.frame.symm (Pi.single c' 1)))).contDiff
  exact (heval.comp_contDiffOn hcomp).congr fun y _ => by
    simp only [coverTransMat, coverTransLin, LinearMap.toMatrix'_apply, Function.comp_apply,
      LinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.coe_coe]
    have hsing : (fun j' : Fin H.dim => if j' = c' then (1 : ℝ) else 0) = Pi.single c' 1 := by
      funext j'; simp [Pi.single_apply]
    rw [hsing]
    rfl

/-- `BundleCocycle` for the tangent bundle pullback `u^* TX` over `coverChartSystem H`. -/
def coverCocycle (H : Cover a) : BundleCocycle (coverChartSystem H) (Fin H.dim) where
  trans := coverTransMat H
  trans_self i z hz := by
    simp [coverTransMat, coverTransLin_self H i hz]
  trans_comp i j k z hi hj hk := by
    simp only [coverTransMat, ← LinearMap.toMatrix'_comp, coverTransLin_comp H i j k hi hj hk]
  contDiffOn_trans i j := coverTransMat_contDiffOn H i j 0

theorem smoothNormalizedAtlas_cover (H : Cover a) :
    SmoothNormalizedAtlas (coverChartSystem H) (coverCocycle H) := by
  refine ⟨fun i => ⟨isOpen_coverChart_source H i,
      (H.coord i).continuousOn.mono inter_subset_left,
      (H.coord i).symm.continuousOn.mono (show coverFitSet H i ⊆ (H.coord i).target from inter_subset_left)⟩,
    fun i j => ⟨coverChart_contDiffOn_change H i j, coverTransMat_contDiffOn H i j⟩⟩

/-- Chart transition identity for `H.components` on every point of an overlap. -/
theorem components_overlap (H : Cover a)
    (s : ∀ z : a.domain.curve.N, TangentSpace 𝓘(ℝ, V) (a.u (a.domain.curve.ν z)))
    (i j : Fin H.count) {y : PlaneCoord}
    (hy : y ∈ ((coverChart H i).symm.trans (coverChart H j)).source) :
    (fun r' => H.components s j r' (H.coord j ((H.coord i).symm y))) =
      Matrix.mulVec (coverTransMat H i j ((H.coord i).symm y)) (fun c' => H.components s i c' y) := by
  haveI : IsManifold 𝓘(ℝ, V) ∞ X := W.symp.manifold
  haveI : IsManifold 𝓘(ℝ, V) 1 X := IsManifold.of_le (n := ∞) (mod_cast le_top)
  set z := (H.coord i).symm y
  set x := a.u (a.domain.curve.ν z)
  have hxi : x ∈ (chartAt V (H.center i)).source := hy.1.2
  have hy21 : z ∈ (H.coord j).source := hy.2.1
  have hxj : x ∈ (chartAt V (H.center j)).source := by
    have hz : a.u (a.domain.curve.ν ((H.coord j).symm (H.coord j z))) ∈
        (chartAt V (H.center j)).source := hy.2.2.2
    rwa [(H.coord j).left_inv hy21] at hz
  set φij : V → V := fun v => (chartAt V (H.center j)) ((chartAt V (H.center i)).symm v)
  have hmd_i : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H.center i)) x :=
    ((mdifferentiable_chart (I := 𝓘(ℝ, V)) (H.center i)).1 x hxi).mdifferentiableAt
      ((chartAt V (H.center i)).open_source.mem_nhds hxi)
  have hmem_ij : (chartAt V (H.center i)) x ∈
      ((chartAt V (H.center i)).symm.trans (chartAt V (H.center j))).source := by
    refine ⟨(chartAt V (H.center i)).map_source hxi, ?_⟩
    show (chartAt V (H.center i)).symm ((chartAt V (H.center i)) x) ∈
      (chartAt V (H.center j)).source
    rwa [(chartAt V (H.center i)).left_inv hxi]
  have hmd_φ : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) φij ((chartAt V (H.center i)) x) :=
    (((contDiffOn_targetChartChange H i j).contDiffAt
      (((chartAt V (H.center i)).symm.trans (chartAt V (H.center j))).open_source.mem_nhds
        hmem_ij)).differentiableAt (by simp)).mdifferentiableAt
  have hev : (φij ∘ chartAt V (H.center i)) =ᶠ[𝓝 x] chartAt V (H.center j) := by
    filter_upwards [(chartAt V (H.center i)).open_source.mem_nhds hxi] with w hw
    dsimp only [Function.comp_apply, φij]
    rw [(chartAt V (H.center i)).left_inv hw]
  have hmf : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H.center j)) x =
      (fderiv ℝ φij ((chartAt V (H.center i)) x)).comp
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H.center i)) x) := by
    rw [← hev.mfderiv_eq, mfderiv_comp x hmd_φ hmd_i, mfderiv_eq_fderiv]
  rw [show coverTransMat H i j z = LinearMap.toMatrix' (coverTransLin H i j z) from rfl,
    ← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  funext r'
  change H.frame (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H.center j))
      (a.u (a.domain.curve.ν ((H.coord j).symm (H.coord j z))))
      (s ((H.coord j).symm (H.coord j z)))) r' =
    H.frame ((fderiv ℝ φij ((chartAt V (H.center i)) x))
      (H.frame.symm (H.frame (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H.center i)) x (s z))))) r'
  rw [(H.coord j).left_inv hy21, H.frame.symm_apply_apply, hmf]
  rfl

/-- Every direction in `M.U` has `C¹` source components on the entire `coverFitSet M.H i`. -/
theorem contDiffOn_source_fitSet {k : ℕ} {p : ℝ} (M : Model a k p) (t : M.U) (i : Fin M.H.count)
    (j : Fin M.H.dim) :
    ContDiffOn ℝ 1 (M.H.source (M.ξ t) i j) (coverFitSet M.H i) := by
  intro y hy
  set z := (M.H.coord i).symm y
  obtain ⟨i', hz', hc'⟩ := M.H.covers z
  have hy_ov : y ∈ ((coverChart M.H i).symm.trans (coverChart M.H i')).source :=
    ⟨hy, hz', (relCompact_core_fitSet M.H i').2 (subset_closure hc')⟩
  have hopen_ov : IsOpen ((coverChart M.H i).symm.trans (coverChart M.H i')).source :=
    ((M.H.coord i).symm.continuousOn.mono
      (show coverFitSet M.H i ⊆ (M.H.coord i).target from inter_subset_left)).isOpen_inter_preimage
      (isOpen_coverFitSet M.H i) (isOpen_coverChart_source M.H i')
  have hφ_cont : ContinuousOn (fun w => M.H.coord i' ((M.H.coord i).symm w))
      ((coverChart M.H i).symm.trans (coverChart M.H i')).source :=
    (coverChart_contDiffOn_change M.H i i' 1).continuousOn
  set N_y := ((coverChart M.H i).symm.trans (coverChart M.H i')).source ∩
    (fun w => M.H.coord i' ((M.H.coord i).symm w)) ⁻¹' M.H.core i'
  have hNy_open : IsOpen N_y := hφ_cont.isOpen_inter_preimage hopen_ov (M.H.isOpen i')
  have hy_Ny : y ∈ N_y := ⟨hy_ov, hc'⟩
  have hcd_mat : ContDiffOn ℝ 1
      (fun w => fun r' c' => coverTransMat M.H i' i ((M.H.coord i').symm
        (M.H.coord i' ((M.H.coord i).symm w))) r' c') N_y := by
    have hsw : ContDiffOn ℝ 1
        (fun u => fun r' c' => coverTransMat M.H i' i ((coverChart M.H i').symm u) r' c')
        ((coverChart M.H i').symm.trans (coverChart M.H i)).source :=
      coverTransMat_contDiffOn M.H i' i 1
    refine hsw.comp ((coverChart_contDiffOn_change M.H i i' 1).mono inter_subset_left) ?_
    intro w hw
    have hw_mem : (M.H.coord i).symm w ∈ (M.H.coord i').source := hw.1.2.1
    refine ⟨hw.1.2.2, ?_⟩
    change (M.H.coord i').symm (M.H.coord i' ((M.H.coord i).symm w)) ∈ (coverChart M.H i).source
    rw [(M.H.coord i').left_inv hw_mem]
    exact (coverChart M.H i).map_target hw.1.1
  have hcd_comp : ∀ c' : Fin M.H.dim, ContDiffOn ℝ 1
      (fun w => M.H.source (M.ξ t) i' c' (M.H.coord i' ((M.H.coord i).symm w))) N_y := fun c' =>
    (Coords.contDiffOn_components M t i' c').comp
      ((coverChart_contDiffOn_change M.H i i' 1).mono inter_subset_left) (fun _ hw => hw.2)
  have hsum : ContDiffOn ℝ 1 (fun w => ∑ c' : Fin M.H.dim,
      coverTransMat M.H i' i ((M.H.coord i').symm (M.H.coord i' ((M.H.coord i).symm w))) j c' *
        M.H.source (M.ξ t) i' c' (M.H.coord i' ((M.H.coord i).symm w))) N_y :=
    ContDiffOn.sum fun c' _ =>
      (((contDiffOn_pi.1 ((contDiffOn_pi.1 hcd_mat) j)) c').mul (hcd_comp c'))
  refine ((hsum.contDiffAt (hNy_open.mem_nhds hy_Ny)).congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [hNy_open.mem_nhds hy_Ny] with w hw
  have hw_mem : (M.H.coord i).symm w ∈ (M.H.coord i').source := hw.1.2.1
  have hw_sw : M.H.coord i' ((M.H.coord i).symm w) ∈
      ((coverChart M.H i').symm.trans (coverChart M.H i)).source := by
    refine ⟨hw.1.2.2, ?_⟩
    change (M.H.coord i').symm (M.H.coord i' ((M.H.coord i).symm w)) ∈ (coverChart M.H i).source
    rw [(M.H.coord i').left_inv hw_mem]
    exact (coverChart M.H i).map_target hw.1.1
  have heq := congrFun (components_overlap M.H (fun z => M.ξ t (a.domain.curve.ν z)) i' i hw_sw) j
  dsimp only [Cover.source]
  rw [(M.H.coord i').left_inv hw_mem]
  rw [(M.H.coord i').left_inv hw_mem, (M.H.coord i).right_inv hw.1.1.1] at heq
  simpa [Matrix.mulVec, dotProduct] using heq

/-- Uniform `W^{k,p}` and `W^{k-1,p}` bounds for source components and their first coordinate
derivatives on enlarged open charts `U_i` (`core i ⊂⊂ U_i ⊂⊂ coverFitSet i`). -/
theorem exists_enlarged_source_bounds {k : ℕ} {p : ℝ} (M : Model a k p) :
    ∃ (U : Fin M.H.count → Set PlaneCoord) (C : ℝ),
      0 < C ∧
      (∀ i, IsOpen (U i)) ∧
      (∀ i, IsChartRelCompact (M.H.core i) (U i)) ∧
      (∀ i, IsChartRelCompact (U i) (coverFitSet M.H i)) ∧
      (∀ (t : M.U) (i : Fin M.H.count) (j : Fin M.H.dim),
        IsChartSobolev (U i) k (ENNReal.ofReal p) (M.H.source (M.ξ t) i j) ∧
        chartSobolevNorm (U i) k (ENNReal.ofReal p) (M.H.source (M.ξ t) i j) ≤ C * ‖t‖ ∧
        IsChartSobolev (U i) (k - 1) (ENNReal.ofReal p) (M.H.source (M.ξ t) i j) ∧
        chartSobolevNorm (U i) (k - 1) (ENNReal.ofReal p) (M.H.source (M.ξ t) i j) ≤ C * ‖t‖ ∧
        ∀ m : Fin 2,
          IsChartSobolev (U i) (k - 1) (ENNReal.ofReal p)
            (fun y => fderiv ℝ (M.H.source (M.ξ t) i j) y (planeDir m)) ∧
          chartSobolevNorm (U i) (k - 1) (ENNReal.ofReal p)
            (fun y => fderiv ℝ (M.H.source (M.ξ t) i j) y (planeDir m)) ≤ C * ‖t‖) := by
  have hex : ∀ i : Fin M.H.count, ∃ U : Set PlaneCoord,
      IsOpen U ∧ IsChartRelCompact (M.H.core i) U ∧ IsChartRelCompact U (coverFitSet M.H i) :=
    fun i => exists_intermediate_relCompact (isOpen_coverFitSet M.H i)
      (relCompact_core_fitSet M.H i)
  choose U hU hcoreU hUfit using hex
  have hp : IsSobolevExponent (ENNReal.ofReal p) := Coords.sobolevExponent M
  have hk1 : 1 ≤ k := by
    have h1 := M.order.1
    have h2 := M.order.2
    by_contra hlt
    have hk0 : k = 0 := by omega
    subst hk0
    simp at h2
    nlinarith
  obtain ⟨C, hC, hloc⟩ := local_bound (coverChartSystem M.H) (coverCocycle M.H)
    (smoothNormalizedAtlas_cover M.H) k (ENNReal.ofReal p) hp U hU hUfit
  refine ⟨U, C, hC, hU, hcoreU, hUfit, fun t i j => ?_⟩
  let s : SectionFamily (Fin M.H.count) (Fin M.H.dim) := fun i' y j' => M.H.source (M.ξ t) i' j' y
  have hs_mem : s ∈ sobolevSections (coverChartSystem M.H) (coverCocycle M.H) k (ENNReal.ofReal p) := by
    refine ⟨fun i₁ i₂ => ?_, fun i' j' => ((M.source (M.ξ t)).1 ⟨t, rfl⟩ i' j').1⟩
    have hopen_ov : IsOpen ((coverChart M.H i₁).symm.trans (coverChart M.H i₂)).source :=
      ((M.H.coord i₁).symm.continuousOn.mono
        (show coverFitSet M.H i₁ ⊆ (M.H.coord i₁).target from inter_subset_left)).isOpen_inter_preimage
        (isOpen_coverFitSet M.H i₁) (isOpen_coverChart_source M.H i₂)
    filter_upwards [ae_restrict_mem hopen_ov.measurableSet] with y hy
    exact components_overlap M.H (fun z => M.ξ t (a.domain.curve.ν z)) i₁ i₂ hy
  have hsnorm : sobolevNorm (coverChartSystem M.H) k (ENNReal.ofReal p) s = ‖t‖ := by
    rw [M.snorm t]
    rfl
  obtain ⟨hsob_k, hnorm_k⟩ := hloc s hs_mem i j
  rw [hsnorm] at hnorm_k
  obtain ⟨hsob_km1, hnorm_km1⟩ := chartSobolevNorm_mono_order (hU i) (Nat.sub_le k 1) hp hsob_k
  refine ⟨hsob_k, hnorm_k, hsob_km1, hnorm_km1.trans hnorm_k, fun m => ?_⟩
  have hcd : ContDiffOn ℝ 1 (M.H.source (M.ξ t) i j) (U i) :=
    (contDiffOn_source_fitSet M t i j).mono (subset_closure.trans (hUfit i).2)
  have hk_eq : (k - 1) + 1 = k := by omega
  obtain ⟨G, hG⟩ := hsob_k
  rw [← hk_eq] at hG
  have hwd_cl := extClassical_weak (v := planeDir m) (hU i) hcd
  have hwd_jet := unit_weakDeriv (Nat.succ_pos (k - 1)) hG m
  have hae : G (unitMultiIndex m) =ᵐ[volume.restrict (U i)]
      (fun y => fderiv ℝ (M.H.source (M.ξ t) i j) y (planeDir m)) :=
    extWd_unique (hU i) hwd_jet hwd_cl
  obtain ⟨hjet_d, hnorm_d⟩ := jet_shift (hU i) hp hG m
  refine ⟨⟨_, hasChartWeakJet_congr_fun hae _ hjet_d⟩, ?_⟩
  rw [← chartSobolevNorm_congr_ae hae]
  exact hnorm_d.trans (by rwa [hk_eq])

end CoverLift

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Dbar
