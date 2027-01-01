import ImplicitAtlas.Specs.Full.GW.AtlasFredholmWeightedModelParts
import ImplicitAtlas.Impl.Full.EL.CylindricalElliptic.PuncturedCoreRegression
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Codim.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Operator.Basic

noncomputable section
open scoped Topology ContDiff
open Filter MeasureTheory
open ImplicitAtlas.Full ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted.Model

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Basic

private lemma subsingleton_case (I : Context) [Subsingleton I.V] (g : G I) (w : W g)
    (hg : g.Good) (hw : w.Good) :
    ∀ᶠ p in 𝓝 (0 : g.D.P), Nonempty (WeightedFredholmModel w p) := by
  have hfr : Module.finrank ℝ I.V = 0 := Module.finrank_zero_of_subsingleton
  haveI hE : IsEmpty (G.UnitFrame (I := I)) := ⟨fun i => by have := i.isLt; omega⟩
  have hk : 6 ≤ g.D.k := hg.1.2.2.2.2.2.2.2.2.1
  have hδ0 : 0 < g.D.δ := hg.1.2.2.2.2.2.2.2.2.2.1
  have hδ1 : g.D.δ < 1 := hg.1.2.2.2.2.2.2.2.2.2.2.1
  filter_upwards [hw.2.2.2.2.2] with p hp
  have hSpaces := hp.1
  let S := PuncturedCoreRegression.torusChartSystem
  let triv : BundleCocycle S (G.UnitFrame (I := I)) :=
    { trans := fun _ _ _ => 1
      trans_self := fun _ _ _ => rfl
      trans_comp := fun _ _ _ _ _ _ _ => Matrix.one_mul 1
      contDiffOn_trans := fun _ _ => contDiffOn_const }
  let D : CylindricalEllipticData (G.UnitFrame (I := I)) :=
    { Surf := _
      A := _
      S := S
      src := triv
      tgt := triv
      op := fun _ => { A := fun _ _ => 0, B := fun _ => 0 }
      E := Empty
      endData := Empty.elim }
  have hAdm : D.Admissible g.D.k g.D.δ (1 / 2) :=
    { order := hk
      openOverlaps := PuncturedCoreRegression.torusChartSystem_hasOpenOverlaps
      smoothAtlas := PuncturedCoreRegression.torusChartSystem_isSmoothAtlas
      separatedAtlas := PuncturedCoreRegression.torusChartSystem_isSeparatedAtlas
      smoothSrc := fun _ _ _ => by dsimp [D, triv]; exact contDiffOn_const
      smoothTgt := fun _ _ _ => by dsimp [D, triv]; exact contDiffOn_const
      core_elliptic := fun _ =>
        ⟨fun _ i => hE.elim i, fun i => hE.elim i, fun _ _ _ _ =>
          ⟨fun _ _ _ => funext (fun i => hE.elim i),
           fun _ => ⟨0, funext (fun i => hE.elim i)⟩⟩⟩
      natural := fun _ _ _ _ _ =>
        Filter.Eventually.of_forall (fun _ => funext (fun i => hE.elim i))
      glue_natural := fun e => e.elim
      ends := fun e => e.elim
      ends_disjoint := fun e => e.elim
      weights := ⟨⟨hδ0, hδ1⟩, ⟨by norm_num, by norm_num⟩, fun e => e.1.elim⟩ }
  have hSrcNormZero : ∀ s : SrcTuple D, srcNorm D g.D.k s = 0 := fun s => by
    simp [srcNorm, CylindricalEllipticData.puncturedSobolevNorm, chartSobolevNormVec]
  have hTgtNormZero : ∀ t : TgtTuple D, tgtNorm D g.D.k g.D.δ (1 / 2) t = 0 := fun t => by
    simp [tgtNorm, CylindricalEllipticData.puncturedSobolevNorm, chartSobolevNormVec]
  have hFrozenZero : ∀ ξ : ↥(FrozenSubspace w p), ξ.1 = 0 := fun ξ => by
    apply hSpaces.2.2.2.2.1
    refine Prod.ext ?_ ?_
    · funext q
      exact Subsingleton.elim _ _
    · dsimp only
      rw [ξ.2.1, map_zero]
  have hFormZero : ∀ η : (w.f p).H, η = 0 := fun η => by
    apply hSpaces.2.2.2.2.2
    funext z v
    exact Subsingleton.elim _ _
  refine ⟨{
    D := D
    δm := 1 / 2
    admissible := hAdm
    srcMap := 0
    tgtMap := 0
    src_mem := fun _ =>
      ⟨⟨fun _ _ => Filter.Eventually.of_forall (fun _ => funext (fun i => hE.elim i)),
        fun _ i => hE.elim i⟩,
       fun e => e.elim, fun e => e.elim, fun e => e.elim⟩
    tgt_mem := fun _ =>
      ⟨⟨fun _ _ => Filter.Eventually.of_forall (fun _ => funext (fun i => hE.elim i)),
        fun _ i => hE.elim i⟩,
       fun e => e.elim, fun e => e.elim⟩
    weak_image := fun _ =>
      ⟨fun _ => ⟨MeasureTheory.locallyIntegrableOn_zero,
                 MeasureTheory.locallyIntegrableOn_zero,
                 fun b => hE.elim b⟩,
       fun e => e.elim⟩
    src_norm_equiv := ⟨1, 1, zero_lt_one, zero_lt_one, fun ξ => by
      rw [hFrozenZero ξ, norm_zero, hSrcNormZero]; simp⟩
    tgt_norm_equiv := ⟨1, 1, zero_lt_one, zero_lt_one, fun η => by
      rw [hFormZero η, norm_zero, hTgtNormZero]; simp⟩
    tgt_surj := fun t _ => ⟨0, hTgtNormZero _⟩
    codimSpace := Fin 0 → ℝ
    codimConstraint := 0
    codim_bound := ⟨0, le_rfl, fun _ _ => by simp⟩
    codim_ker := fun s _ => ⟨fun _ => ⟨0, hSrcNormZero _⟩, fun _ => rfl⟩
  }⟩

theorem proved : NearbyCylindricalModel := by
  intro I g w hg hw
  by_cases hV : Nontrivial I.V
  · haveI : Nontrivial I.V := hV
    rcases hg.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hΩ_open, h0_mem, _⟩
    have hΩ : ∀ᶠ p in 𝓝 (0 : g.D.P), p ∈ g.D.Ω := hΩ_open.mem_nhds h0_mem
    have hSpaces := ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.Basic.proved I g w hg hw
    have hCodim := ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Codim.Basic.proved I g w hg hw
    have hOp := ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Operator.Basic.proved I g w hg hw
    filter_upwards [hΩ, hSpaces, hCodim, hOp] with p hp hSp hCo hO
    let A := ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas.Basic.modelWeightedAtlasData hg hp
    rcases hSp hp with ⟨hSrcMem, hTgtMem, hSrcNorm, hTgtNorm, hTgtSurj⟩
    rcases hCo hp with ⟨C⟩
    rcases hO hp with ⟨O⟩
    exact ⟨{
      D := A.toData O.op O.endOp O.endLimit O.endJ O.endA
      δm := 1 / 2
      admissible := O.admissible
      srcMap := A.srcMap w
      tgtMap := A.tgtMap w
      src_mem := hSrcMem
      tgt_mem := hTgtMem
      weak_image := O.weak_image
      src_norm_equiv := hSrcNorm
      tgt_norm_equiv := hTgtNorm
      tgt_surj := hTgtSurj
      codimSpace := C.codimSpace
      codimConstraint := C.codimConstraint
      codim_bound := C.codim_bound
      codim_ker := C.codim_ker
    }⟩
  · haveI : Subsingleton I.V := not_nontrivial_iff_subsingleton.mp hV
    exact subsingleton_case I g w hg hw

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Basic
