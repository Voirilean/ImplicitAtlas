import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Operator.Core.ResidualAntilinear

/-!
# Naturality of Chart Operators on the Punctured Core

Proves `OperatorIsNatural` on the punctured core for any `op` satisfying `Realizes` on the
concrete weighted model atlas `modelWeightedAtlasData hg hp`.

Uses only smoothness of charts (never holomorphicity): upgrades `a.e.` compatibility on
`puncturedOverlap a b` to everywhere compatibility via continuity, tests `Realizes` in charts
`a` and `b` on the local section `h z := (srcTriv a z)⁻¹ (s a (chart a z))`, and relates the
two derivatives at `t = 0` via `tgtTriv_trans` and `locResidualLinear_antilinear`.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set MeasureTheory Topology Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted.Model
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted.Model.OperatorParts
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas.Basic

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Operator.Core

set_option maxHeartbeats 2400000

/-- Main naturality theorem: any operator family realizing the linearized residual on
`modelWeightedAtlasData hg hp` is natural on the punctured core. -/
theorem modelOperator_isNatural {I : Context} {g : G I} (hg : g.Good) {p : g.D.P}
    (hp : p ∈ g.D.Ω) {e : g.D.S.E} {pts : Fin I.r → g.D.C p}
    {hx : ∀ i, (pts i).val ∈ g.D.reg}
    {op : (modelWeightedAtlasData hg hp).A → ChartFirstOrder (G.UnitFrame (I := I))}
    (hreal : Realizes (modelWeightedAtlasData hg hp) e pts hx op) :
    ((modelWeightedAtlasData hg hp).toData op (fun _ => dummyOp _) (fun _ => dummyLimit _)
      (fun _ => 0) (fun _ => 0)).OperatorIsNatural := by
  let A := modelWeightedAtlasData hg hp
  let D := A.toData op (fun _ => dummyOp _) (fun _ => dummyLimit _) (fun _ => 0) (fun _ => 0)
  intro s hcomp hsmooth a b
  have hopen_ab : IsOpen (D.puncturedOverlap a b) :=
    isOpen_puncturedOverlap_of_atlas D A.openOverlaps A.separatedAtlas a b
  have hopen_ba : IsOpen (D.puncturedOverlap b a) :=
    isOpen_puncturedOverlap_of_atlas D A.openOverlaps A.separatedAtlas b a
  have hopen_ta : IsOpen (D.puncturedTarget a) :=
    D.isOpen_puncturedTarget_of_separated A.separatedAtlas a
  have hopen_tb : IsOpen (D.puncturedTarget b) :=
    D.isOpen_puncturedTarget_of_separated A.separatedAtlas b
  -- Step 1: upgrade a.e. compatibility on `D.puncturedOverlap a b` to everywhere compatibility.
  have hcomp_all : ∀ y ∈ D.puncturedOverlap a b,
      s b (A.S.chart b ((A.S.chart a).symm y)) =
        Matrix.mulVec (A.src.trans a b ((A.S.chart a).symm y)) (s a y) := by
    have hchange_maps : Set.MapsTo (D.S.change a b) (D.puncturedOverlap a b) (D.puncturedTarget b) := by
      intro y hy
      have hsrc_b : (D.S.chart a).symm y ∈ (D.S.chart b).source := hy.1.2
      refine ⟨(D.S.chart b).map_source hsrc_b, ?_⟩
      change (D.S.chart b).symm (D.S.chart b ((D.S.chart a).symm y)) ∉ D.excisedSurf
      rw [(D.S.chart b).left_inv hsrc_b]
      exact hy.2
    have hlhs_cont : ContinuousOn (fun y => s b (A.S.chart b ((A.S.chart a).symm y)))
        (D.puncturedOverlap a b) :=
      (hsmooth b 0).continuousOn.comp
        ((A.smoothAtlas 0 a b).continuousOn.mono fun y hy => hy.1) hchange_maps
    have hrhs_cont : ContinuousOn
        (fun y => Matrix.mulVec (A.src.trans a b ((A.S.chart a).symm y)) (s a y))
        (D.puncturedOverlap a b) := by
      have hmat : ContinuousOn (fun y => fun i j => A.src.trans a b ((A.S.chart a).symm y) i j)
          (D.puncturedOverlap a b) :=
        (A.smoothSrc 0 a b).continuousOn.mono fun y hy => hy.1
      have hsa : ContinuousOn (s a) (D.puncturedOverlap a b) :=
        (hsmooth a 0).continuousOn.mono fun y hy => ⟨hy.1.1, hy.2⟩
      refine continuousOn_pi.mpr fun i => ?_
      change ContinuousOn (fun y => ∑ j, A.src.trans a b ((A.S.chart a).symm y) i j * s a y j)
        (D.puncturedOverlap a b)
      exact continuousOn_finset_sum _ fun j _ =>
        ((continuousOn_pi.mp (continuousOn_pi.mp hmat i) j).mul (continuousOn_pi.mp hsa j))
    exact eqOn_of_ae_eq_open hopen_ab hlhs_cont hrhs_cont (hcomp a b)
  -- Step 2: prove pointwise compatibility for every `y₀ ∈ D.puncturedOverlap a b`.
  refine ae_restrict_of_forall_mem hopen_ab.measurableSet fun y₀ hy₀ => ?_
  let z₀ : g.D.Riem p := (A.S.chart a).symm y₀
  let y₁ : PlaneCoord := A.S.chart b z₀
  have hy₀_tgt : y₀ ∈ (A.S.chart a).target := hy₀.1.1
  have hz₀_src_a : z₀ ∈ (A.S.chart a).source := (A.S.chart a).map_target hy₀_tgt
  have hz₀_src_b : z₀ ∈ (A.S.chart b).source := hy₀.1.2
  have hy₁_tgt : y₁ ∈ (A.S.chart b).target := (A.S.chart b).map_source hz₀_src_b
  have hy₁_symm : (A.S.chart b).symm y₁ = z₀ := (A.S.chart b).left_inv hz₀_src_b
  have hy₁_ov : y₁ ∈ D.puncturedOverlap b a := by
    refine ⟨⟨hy₁_tgt, ?_⟩, ?_⟩
    · show (A.S.chart b).symm y₁ ∈ (A.S.chart a).source
      rw [hy₁_symm]; exact hz₀_src_a
    · show (A.S.chart b).symm y₁ ∉ D.excisedSurf
      rw [hy₁_symm]; exact hy₀.2
  have hreg : ((g.D.norm p).ν z₀).val ∈ g.D.reg := by
    refine A.coreSurf_reg z₀ fun e' he' => hy₀.2 ?_
    exact Set.mem_iUnion.mpr ⟨e', he'⟩
  -- Local test section `h : g.D.Riem p → I.V` built from `s a` on `(A.S.chart a).source`.
  letI := Classical.decPred (· ∈ (A.S.chart a).source)
  let h : g.D.Riem p → I.V := fun z =>
    if z ∈ (A.S.chart a).source then (A.srcTriv a z).symm (s a (A.S.chart a z)) else 0
  have ha_ev : (fun y' => A.srcTriv a ((A.S.chart a).symm y') (h ((A.S.chart a).symm y'))) =ᶠ[𝓝 y₀]
      s a := by
    filter_upwards [(A.S.isOpen_target a).mem_nhds hy₀_tgt] with y' hy'
    have hsrc' : (A.S.chart a).symm y' ∈ (A.S.chart a).source := (A.S.chart a).map_target hy'
    simp only [h, hsrc', ↓reduceIte, LinearEquiv.apply_symm_apply, (A.S.chart a).right_inv hy']
  have hb_ev : (fun y' => A.srcTriv b ((A.S.chart b).symm y') (h ((A.S.chart b).symm y'))) =ᶠ[𝓝 y₁]
      s b := by
    filter_upwards [hopen_ba.mem_nhds hy₁_ov] with y' hy'
    have hz'_b : (A.S.chart b).symm y' ∈ (A.S.chart b).source := (A.S.chart b).map_target hy'.1.1
    have hz'_a : (A.S.chart b).symm y' ∈ (A.S.chart a).source := hy'.1.2
    let x' := A.S.chart a ((A.S.chart b).symm y')
    have hx'_symm : (A.S.chart a).symm x' = (A.S.chart b).symm y' :=
      (A.S.chart a).left_inv hz'_a
    have hx'_ov : x' ∈ D.puncturedOverlap a b := by
      refine ⟨⟨(A.S.chart a).map_source hz'_a, ?_⟩, ?_⟩
      · show (A.S.chart a).symm x' ∈ (A.S.chart b).source
        rw [hx'_symm]; exact hz'_b
      · show (A.S.chart a).symm x' ∉ D.excisedSurf
        rw [hx'_symm]; exact hy'.2
    have htr : A.srcTriv b ((A.S.chart b).symm y') (h ((A.S.chart b).symm y')) =
        (A.src.trans a b ((A.S.chart b).symm y')).mulVec
          (A.srcTriv a ((A.S.chart b).symm y') (h ((A.S.chart b).symm y'))) :=
      A.srcTriv_trans a b ((A.S.chart b).symm y') hz'_a hz'_b (h ((A.S.chart b).symm y'))
    have hha : A.srcTriv a ((A.S.chart b).symm y') (h ((A.S.chart b).symm y')) = s a x' := by
      simp only [h, hz'_a, ↓reduceIte, LinearEquiv.apply_symm_apply, x']
    have hcb : s b (A.S.chart b ((A.S.chart b).symm y')) =
        (A.src.trans a b ((A.S.chart b).symm y')).mulVec (s a x') := by
      simpa only [hx'_symm] using hcomp_all x' hx'_ov
    rw [htr, hha, ← hcb, (A.S.chart b).right_inv hy'.1.1]
  have hdiff_a : DifferentiableAt ℝ
      (fun y' => A.srcTriv a ((A.S.chart a).symm y') (h ((A.S.chart a).symm y'))) y₀ :=
    (((hsmooth a 1).contDiffAt (hopen_ta.mem_nhds ⟨hy₀_tgt, hy₀.2⟩)).differentiableAt
      le_rfl).congr_of_eventuallyEq ha_ev
  have hdiff_b : DifferentiableAt ℝ
      (fun y' => A.srcTriv b ((A.S.chart b).symm y') (h ((A.S.chart b).symm y'))) y₁ :=
    (((hsmooth b 1).contDiffAt (hopen_tb.mem_nhds ⟨hy₁_tgt, hy₁_ov.2⟩)).differentiableAt
      le_rfl).congr_of_eventuallyEq hb_ev
  have hda : HasDerivAt (fun t : ℝ => A.tgtTriv a z₀
        (locResidual p e pts hx (t • h) z₀ (A.tgtVec a z₀)))
      ((op a).applySmooth (s a) y₀) 0 := by
    have h1 := hreal a y₀ hy₀_tgt hreg h hdiff_a
    rwa [applySmooth_congr_of_eventuallyEq (op a) ha_ev] at h1
  have hdb : HasDerivAt (fun t : ℝ => A.tgtTriv b z₀
        (locResidual p e pts hx (t • h) z₀ (A.tgtVec b z₀)))
      ((op b).applySmooth (s b) y₁) 0 := by
    have h1 := hreal b y₁ hy₁_tgt (by rwa [hy₁_symm]) h hdiff_b
    rw [hy₁_symm] at h1
    rwa [applySmooth_congr_of_eventuallyEq (op b) hb_ev] at h1
  -- Step 3: relate the two curves for `t` near `0` via `tgtTriv_trans`.
  have hrel_ev : (fun t : ℝ => A.tgtTriv b z₀
        (locResidual p e pts hx (t • h) z₀ (A.tgtVec b z₀))) =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ => (A.tgt.trans a b z₀).mulVec
        (A.tgtTriv a z₀ (locResidual p e pts hx (t • h) z₀ (A.tgtVec a z₀))) := by
    letI := I.J.ac.manifold
    have hsrc_open : IsOpen g.tube.source := hg.2.2.2.1.1
    have hzero_mem : (⟨g.u p ((g.D.norm p).ν z₀), (0 : I.V)⟩ : I.TX) ∈ g.tube.source :=
      (hg.2.2.2.1.2.2.2.2.2.1 _).1
    have hcont : Continuous (fun t : ℝ => (⟨g.u p ((g.D.norm p).ν z₀), t • h z₀⟩ : I.TX)) :=
      (FiberBundle.continuous_totalSpaceMk I.V (TangentSpace 𝓘(ℝ, I.V))
        (g.u p ((g.D.norm p).ν z₀))).comp (continuous_id.smul continuous_const)
    have hev_src : ∀ᶠ t : ℝ in 𝓝 0,
        (⟨g.u p ((g.D.norm p).ν z₀), t • h z₀⟩ : I.TX) ∈ g.tube.source :=
      hcont.continuousAt.eventually (hsrc_open.mem_nhds (by simpa using hzero_mem))
    filter_upwards [hev_src] with t ht_src
    have ht_fwd : (g.u p ((g.D.norm p).ν z₀),
        g.tube.exp (g.u p ((g.D.norm p).ν z₀)) (t • h z₀)) ∈ g.tube.target :=
      (hg.2.2.2.1.2.2.2.2.2.2.1 _ ht_src).1
    have ht_bwd : (g.tube.exp (g.u p ((g.D.norm p).ν z₀)) (t • h z₀),
        g.u p ((g.D.norm p).ν z₀)) ∈ g.tube.target :=
      (hg.2.2.2.1.2.2.2.2.2.2.2 _ _ ht_fwd).1
    exact A.tgtTriv_trans a b z₀ hz₀_src_a hz₀_src_b
      (locResidualLinear p e pts hx (t • h) z₀)
      (locResidualLinear_antilinear hg p e pts hx (t • h) z₀ ht_bwd)
  have hdb' : HasDerivAt (fun t : ℝ => A.tgtTriv b z₀
        (locResidual p e pts hx (t • h) z₀ (A.tgtVec b z₀)))
      ((A.tgt.trans a b z₀).mulVec ((op a).applySmooth (s a) y₀)) 0 := by
    let Mclm : I.R →L[ℝ] I.R :=
      ⟨Matrix.mulVecLin (A.tgt.trans a b z₀), LinearMap.continuous_of_finiteDimensional _⟩
    have hmul : HasDerivAt (fun t : ℝ => (A.tgt.trans a b z₀).mulVec
          (A.tgtTriv a z₀ (locResidual p e pts hx (t • h) z₀ (A.tgtVec a z₀))))
        ((A.tgt.trans a b z₀).mulVec ((op a).applySmooth (s a) y₀)) 0 :=
      Mclm.hasFDerivAt.comp_hasDerivAt 0 hda
    exact hmul.congr_of_eventuallyEq hrel_ev
  exact hdb.unique hdb'

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Operator.Core
