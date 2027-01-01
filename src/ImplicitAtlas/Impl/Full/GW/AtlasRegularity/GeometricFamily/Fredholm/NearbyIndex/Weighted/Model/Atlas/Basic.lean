import Mathlib
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas.Ends

/-!
# Assembly of `NearbyWeightedAtlas`

Assembles `WeightedAtlasData g p` for every `p ∈ g.D.Ω` from the smooth separated chart system
`modelChartSystem`, source/target bundle cocycles `modelSrcCocycle` / `modelTgtCocycle`, and
cylindrical bubble ends `modelEndGeom`, and proves `NearbyWeightedAtlas`.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted.Model
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open Set Topology Filter

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas.Basic

open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas

lemma contMDiffOn_modelTgtVec {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (a : ModelChart g p) :
    ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ).tangent ∞
      (fun y => (⟨(modelChart hg hp a).symm y, modelTgtVec hg hp a ((modelChart hg hp a).symm y)⟩ :
        TangentBundle 𝓘(ℝ, ℂ) (g.D.Riem p)))
      (modelChart hg hp a).target := by
  have hopen := modelChart_isOpen_target hg hp a
  have hsm := modelChart_contMDiffOn_symm hg hp a
  have htm : ContMDiffOn 𝓘(ℝ, PlaneCoord).tangent 𝓘(ℝ, ℂ).tangent ∞
      (tangentMapWithin 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (modelChart hg hp a).symm (modelChart hg hp a).target)
      (Bundle.TotalSpace.proj ⁻¹' (modelChart hg hp a).target) :=
    hsm.contMDiffOn_tangentMapWithin (by simp) hopen.uniqueMDiffOn
  have hsec : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord).tangent ∞
      (fun y : PlaneCoord => (⟨y, planeDir 0⟩ : TangentBundle 𝓘(ℝ, PlaneCoord) PlaneCoord))
      (modelChart hg hp a).target := by
    let e₀ := trivializationAt PlaneCoord
      (TangentSpace 𝓘(ℝ, PlaneCoord) : PlaneCoord → Type _) (0 : PlaneCoord)
    have hpair : ContMDiffOn 𝓘(ℝ, PlaneCoord) (𝓘(ℝ, PlaneCoord).prod 𝓘(ℝ, PlaneCoord)) ∞
        (fun y : PlaneCoord => (y, planeDir 0)) (modelChart hg hp a).target :=
      contMDiffOn_id.prod_mk contMDiffOn_const
    have hcomp := (e₀.contMDiffOn_symm (IB := 𝓘(ℝ, PlaneCoord)) (n := ∞)).comp hpair
      (fun y _ => by simp [e₀])
    refine hcomp.congr fun y _ => ?_
    have hmem : (⟨y, planeDir 0⟩ : TangentBundle 𝓘(ℝ, PlaneCoord) PlaneCoord) ∈ e₀.source := by
      simp [e₀]
    have heq : e₀ ⟨y, planeDir 0⟩ = (y, planeDir 0) := by
      ext <;> simp [e₀, tangentBundleCore]
    simp only [Function.comp_apply]
    rw [← heq]; exact (e₀.left_inv hmem).symm
  have hcomp := htm.comp hsec (fun y hy => hy)
  refine hcomp.congr fun y hy => ?_
  have hrinv : (modelChart hg hp a) ((modelChart hg hp a).symm y) = y :=
    (modelChart hg hp a).right_inv hy
  have hmf : mfderivWithin 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (modelChart hg hp a).symm
      (modelChart hg hp a).target y =
      mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (modelChart hg hp a).symm y :=
    mfderivWithin_eq_mfderiv (hopen.uniqueMDiffOn y hy)
      ((hsm.contMDiffAt (hopen.mem_nhds hy)).mdifferentiableAt (by simp))
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  change g.deriv p (fun w => (modelChart hg hp a).symm w)
      ((modelChart hg hp a) ((modelChart hg hp a).symm y)) (planeDir 0) =
    mfderivWithin 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (modelChart hg hp a).symm
      (modelChart hg hp a).target y (planeDir 0)
  rw [hrinv, hmf]
  rfl

/-- Complete `WeightedAtlasData g p` for any parameter `p ∈ g.D.Ω`. -/
def modelWeightedAtlasData {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) :
    WeightedAtlasData g p where
  A := ModelChart g p
  fintypeA := instFintypeModelChart g p
  S := modelChartSystem hg hp
  openOverlaps := modelChartSystem_hasOpenOverlaps hg hp
  smoothAtlas := modelChartSystem_isSmoothAtlas hg hp
  separatedAtlas := modelChartSystem_isSeparatedAtlas hg hp
  src := modelSrcCocycle hg hp
  tgt := modelTgtCocycle hg hp
  smoothSrc := modelSrcCocycle_isSmooth hg hp
  smoothTgt := modelTgtCocycle_isSmooth hg hp
  srcTriv := modelSrcTriv hg hp
  tgtTriv := modelTgtTriv hg hp
  tgtVec := modelTgtVec hg hp
  srcTriv_trans a b z _ _ v := modelSrcTriv_trans hg hp a b z v
  tgtTriv_trans a b _ ha _ h hanti := modelTgtTriv_trans hg hp a b ha h hanti
  endGeom := modelEndGeom hg hp
  end_dir _ := rfl
  end_start _ := le_rfl
  end_collar_gluing := modelEndGeom_validCollarGluing hg hp
  ends_disjoint := modelEndGeom_ends_disjoint hg hp
  end_change_eq e _ hy := modelEndGeom_change_eq hg hp e hy
  end_srcFrame_eq e _ hy v := modelEndGeom_srcFrame_eq hg hp e hy v
  end_tgtFrame_eq e _ hy h hanti := modelEndGeom_tgtFrame_eq hg hp e hy h hanti
  coreSurf_reg := modelEndGeom_coreSurf_reg hg hp
  end_strip_cover e _ hy := modelEndGeom_end_strip_cover hg hp e hy
  excised_subset_end e _ hy hreg := modelEndGeom_excised_subset_end hg hp e hy hreg
  source_open := modelChart_isOpen_source hg hp
  contMDiffOn_chart := modelChart_contMDiffOn_toFun hg hp
  contMDiffOn_symm := modelChart_contMDiffOn_symm hg hp
  srcTriv_smooth := contMDiffOn_srcTriv_symm hg hp
  tgtTriv_smooth := contMDiffOn_srcTriv_symm hg hp
  tgtVec_smooth := contMDiffOn_modelTgtVec hg hp
  tgtVec_ne a _ hz := modelTgtVec_ne_zero hg hp a hz

/-- Target theorem: for every good family `g` and `w`, `WeightedAtlasData g p` exists on a
neighbourhood of `0 : g.D.P`. -/
theorem proved : NearbyWeightedAtlas := by
  intro I _ g w hg _
  rcases hg.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hΩ_open, h0_mem, _⟩
  filter_upwards [hΩ_open.mem_nhds h0_mem] with p hp
  exact ⟨modelWeightedAtlasData hg hp⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas.Basic
