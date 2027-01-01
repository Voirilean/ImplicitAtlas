import ImplicitAtlas.Specs.Full.GW.AtlasFredholmWeightedOperatorParts
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Operator.Core.FieldReg
import ImplicitAtlas.Impl.Full.EL.CylindricalElliptic.PuncturedCoreRegression
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Lifting.Weak

/-!
# Core Weak Equation on Punctured Targets

Combines `Lin`, `Realizes`, the `C¹` regularity of `fld ξ` in the model frames (`FieldReg.lean`),
and `weak_of_classical` to prove `(op a).WeakEquation (D.puncturedTarget a)` for every
`ξ : ↥(FrozenSubspace w p)` and every model chart `a : ModelChart g p`.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set MeasureTheory Topology Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted.Model
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted.Model.OperatorParts
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas.Basic
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Lifting

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Operator.Core

set_option maxHeartbeats 2400000

/-- Post-composing a derivative at `0` with a linear map from a finite-dimensional normed space. -/
lemma linearMap_hasDerivAt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →ₗ[ℝ] F) {f : ℝ → E} {f' : E} (hf : HasDerivAt f f' 0) :
    HasDerivAt (fun s : ℝ => L (f s)) (L f') 0 :=
  L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hf

/-- Monotonicity of `ChartFirstOrder.SmoothEllipticOn` under restriction to a subset. -/
lemma smoothEllipticOn_mono {ι : Type*} [Fintype ι] {L : ChartFirstOrder ι}
    {U V : Set PlaneCoord} (hL : L.SmoothEllipticOn V) (hUV : U ⊆ V) :
    L.SmoothEllipticOn U :=
  ⟨fun d i j m => (hL.1 d i j m).mono hUV,
   fun i j m => (hL.2.1 i j m).mono hUV,
   fun x hx ξ hξ => hL.2.2 x (hUV hx) ξ hξ⟩

/-- Pointwise classical equation on the punctured target of chart `a`, obtained by matching the
`Lin` and `Realizes` derivatives at `s = 0`. -/
lemma core_classical_eq {I : Context} {g : G I} {w : W g} (hg : g.Good)
    {p : g.D.P} (hp : p ∈ g.D.Ω) (hsp : w.SpacesAt p) (hlin : Lin w p)
    (hx : ∀ i, (w.pts p 0 i).val ∈ g.D.reg)
    {op : (modelWeightedAtlasData hg hp).A → ChartFirstOrder (G.UnitFrame (I := I))}
    (hreal : Realizes (modelWeightedAtlasData hg hp) g.D.S.center.param (w.pts p 0) hx op)
    (ξ : ↥(FrozenSubspace w p)) (a : ModelChart g p)
    {y : PlaneCoord}
    (hy : y ∈ ((modelWeightedAtlasData hg hp).toData op (fun _ => dummyOp _)
      (fun _ => dummyLimit _) (fun _ => 0) (fun _ => 0)).puncturedTarget a) :
    (((modelWeightedAtlasData hg hp).tgtMap w ((w.f p).D ξ.1)).1 a) y =
      (op a).applySmooth (((modelWeightedAtlasData hg hp).srcMap w ξ).1 a) y := by
  let A := modelWeightedAtlasData hg hp
  let D := A.toData op (fun _ => dummyOp _) (fun _ => dummyLimit _) (fun _ => 0) (fun _ => 0)
  have hopen : IsOpen (D.puncturedTarget a) :=
    D.isOpen_puncturedTarget_of_separated A.separatedAtlas a
  have hcd : ContDiffOn ℝ 1 ((A.srcMap w ξ).1 a) (D.puncturedTarget a) :=
    srcMap_contDiffOn_puncturedTarget hg hp hsp ξ a
  have hdiff : DifferentiableAt ℝ ((A.srcMap w ξ).1 a) y :=
    (hcd.contDiffAt (hopen.mem_nhds hy)).differentiableAt le_rfl
  let z : g.D.Riem p := (A.S.chart a).symm y
  have hreg : ((g.D.norm p).ν z).val ∈ g.D.reg := by
    refine A.coreSurf_reg z fun e' he' => hy.2 ?_
    exact Set.mem_iUnion.mpr ⟨e', he'⟩
  let h : g.D.Riem p → I.V := fun l => w.fld p ξ.1 ((g.D.norm p).ν l)
  have hd_real : HasDerivAt
      (fun s : ℝ => A.tgtTriv a z
        (locResidual p g.D.S.center.param (w.pts p 0) hx (s • h) z (A.tgtVec a z)))
      ((op a).applySmooth ((A.srcMap w ξ).1 a) y) 0 :=
    hreal a y hy.1 hreg h hdiff
  rcases hlin with ⟨hx', _, hlin_d⟩
  have hd_lin_raw : HasDerivAt
      (fun s : ℝ => locResidual p g.D.S.center.param (w.pts p 0) hx (s • h) z (A.tgtVec a z))
      (w.form p ((w.f p).D ξ.1) z (A.tgtVec a z)) 0 :=
    hlin_d ξ.1 ξ.2 z hreg (A.tgtVec a z)
  letI : FiniteDimensional ℝ I.V := I.J.ac.finite
  have hd_lin : HasDerivAt
      (fun s : ℝ => A.tgtTriv a z
        (locResidual p g.D.S.center.param (w.pts p 0) hx (s • h) z (A.tgtVec a z)))
      (A.tgtTriv a z (w.form p ((w.f p).D ξ.1) z (A.tgtVec a z))) 0 :=
    linearMap_hasDerivAt (A.tgtTriv a z).toLinearMap hd_lin_raw
  exact hd_lin.unique hd_real

/-- Core weak equation on `D.puncturedTarget a` for every `ξ : ↥(FrozenSubspace w p)` and chart `a`. -/
theorem core_weak_equation {I : Context} {g : G I} {w : W g} (hg : g.Good)
    {p : g.D.P} (hp : p ∈ g.D.Ω) (hsp : w.SpacesAt p) (hlin : Lin w p)
    (hx : ∀ i, (w.pts p 0 i).val ∈ g.D.reg)
    {op : (modelWeightedAtlasData hg hp).A → ChartFirstOrder (G.UnitFrame (I := I))}
    (hop : ∀ a, (op a).SmoothEllipticOn ((modelWeightedAtlasData hg hp).S.chart a).target)
    (hreal : Realizes (modelWeightedAtlasData hg hp) g.D.S.center.param (w.pts p 0) hx op)
    (ξ : ↥(FrozenSubspace w p)) (a : ModelChart g p) :
    (op a).WeakEquation
      (((modelWeightedAtlasData hg hp).toData op (fun _ => dummyOp _) (fun _ => dummyLimit _)
        (fun _ => 0) (fun _ => 0)).puncturedTarget a)
      (((modelWeightedAtlasData hg hp).srcMap w ξ).1 a)
      (((modelWeightedAtlasData hg hp).tgtMap w ((w.f p).D ξ.1)).1 a) := by
  let A := modelWeightedAtlasData hg hp
  let D := A.toData op (fun _ => dummyOp _) (fun _ => dummyLimit _) (fun _ => 0) (fun _ => 0)
  have hopen : IsOpen (D.puncturedTarget a) :=
    D.isOpen_puncturedTarget_of_separated A.separatedAtlas a
  have hell : (op a).SmoothEllipticOn (D.puncturedTarget a) :=
    smoothEllipticOn_mono (hop a) fun _ hy => hy.1
  have hr : ∀ j, ContDiffOn ℝ 1 (fun x => ((A.srcMap w ξ).1 a) x j) (D.puncturedTarget a) :=
    contDiffOn_pi.mp (srcMap_contDiffOn_puncturedTarget hg hp hsp ξ a)
  have hη : ((A.tgtMap w ((w.f p).D ξ.1)).1 a) =ᵐ[volume.restrict (D.puncturedTarget a)]
      (op a).applySmooth ((A.srcMap w ξ).1 a) :=
    ae_restrict_of_forall_mem hopen.measurableSet fun y hy =>
      core_classical_eq hg hp hsp hlin hx hreal ξ a hy
  exact weak_of_classical hopen (op a) hell hr EventuallyEq.rfl hη

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Operator.Core
