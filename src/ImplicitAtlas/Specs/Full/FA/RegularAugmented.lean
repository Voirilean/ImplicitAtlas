import Mathlib
import ImplicitAtlas.Specs.Full.FA.ResolutionData
import ImplicitAtlas.Specs.Full.FA.RegularCounting
import ImplicitAtlas.Specs.Full.VA.VirtualFunctional

/-!
Pardon, *Implicit atlases and integral virtual fundamental classes* (arXiv:1309.2370v6),
(7.8.2), the augmented side: when every chart is regular and the virtual dimension is zero,
`s_*` of the chain `λ` is, up to a boundary, the vertex inclusion of the pushforward of a cone
cycle of the top closed stratum whose local values are those of the orientation section.

Only this case of (7.3.5) is needed: the top closed stratum is a closed manifold of dimension
zero and the other strata are empty.  `AugmentedQuasiIsoStatement` in general is not claimed.

Use in (7.8.2): `orientEval x g` can be taken to be the integer coefficient, with respect to the
point classes, of `ω.isOrientation t top ∅ x y₀ _ g`, which depends only on `A` and `ω`.  It agrees
with the value read through `ρ` by `PullbackIdentification.θ_interior` (at `I = ∅`) and `θ_ω`.
The point count of the pushforward is `VA.RegularPointCountStatement`, and `fund_class`
(`RegularMatrixCoefficient.Count` imports it from `Reduce`) compares the two multiples of `[E]`.
A checked draft of the assembly, with the `orientEval` step as its only extra hypothesis, is in
`docs/shared/notes/XT3_FLOER_COEFF_COUNT-drafts/Assembly.lean`.
-/

noncomputable section

namespace ImplicitAtlas.Full.FA.RegularMatrixCoefficient

open CategoryTheory
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.StratumTotal
  ImplicitAtlas.Full.FA.AugmentedFlow
open scoped Classical TensorProduct

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000

def RegularAugmentedStatement : Prop :=
  ∀ (X : SimpBase.{0}) (P : Generators.{0, 0} X.toSemiBase) (H : Type) [Group H]
    (E : EquivariantFlowCategoryDiagram X.toSemiBase P H)
    (A : EquivariantCornerAtlas E) (ω : CornerAtlas.EquivariantCoherentOrientation E A)
    (R : Type) [CommRing R], IsEverywhereRegular A.toCornerAtlas →
    ∀ {n : ℕ} (ρ : ResolutionData E A ω R n)
      (t : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P)) (ht : t.vdim = 0)
      (hs : ρ.pullbackDiagram.toFlowCategoryDiagram.X.Supp t),
      letI : ∀ t, Finite (ρ.subAtlasB.index t) :=
        Resolution.subAtlasBFinite ρ.B_finite ρ.subAtlasB_index
      let top := FModule.Strata.top ρ.pullbackDiagram.toFlowCategoryDiagram.X t hs
      let B := closedA ρ.augData t (le_refl top)
      let units := ρ.augData.units t top
      let d := (ρ.subAtlasB.atlas t top).baseStrata.dim ⟨top, le_refl top⟩
      d = 0 ∧ B.charts.reg ∅ = Set.univ ∧ B.boundary = ∅ ∧ GA.LocallyOrientable B ∧
      ∃ (u : GA.NormalProductLaws B R)
        (W : (HA.cone ((virtualBoundaryArrow B R units).app
          ⟨Set.univ, isCompact_univ⟩)).cycles 0)
        (zW : ((virtualRel B R units).obj (fullSupport _)).cycles d)
        (cv : (vectorMinus R B.lab Finset.univ).cycles 0)
        (y : (ρ.obstruction.obj t).X (-1)),
        HEq ((((virtualRel B R units).obj (fullSupport _)).iCycles d).hom zW)
          (((HA.cone ((virtualBoundaryArrow B R units).app
            ⟨Set.univ, isCompact_univ⟩)).iCycles 0).hom W).2 ∧
        (∀ x, IsConeValueAt B R units u W x
          (fun I y' _ hy w c => ResolutionPinning.IntValue ρ.augData top
            (ρ.pullbackAtlas.atlas t top).atlas (ρ.pullbackOrientation.O t top)
            (ρ.pullbackOrientation.isOrientation t top)
            (fun a => ⟨a.1, (ρ.subAtlasB_index a.1.1.triple a.2).val⟩)
            (fun J => ⟨fun z => ρ.subAtlasB_chartHomeo t top J z.val,
              (ρ.subAtlasB_chartHomeo t top J).continuous.comp continuous_subtype_val⟩)
            x ((1 : R) ⊗ₜ[ℤ] ρ.pullbackOrientation.ω t hs x.val) I y' hy w c)
          (fun I y' _ w c => ResolutionPinning.BdValue ρ.augData top
            (ρ.pullbackAtlas.atlas t top).atlas (ρ.pullbackOrientation.O t top)
            (ρ.pullbackOrientation.isOrientation t top)
            (fun a => ⟨a.1, (ρ.subAtlasB_index a.1.1.triple a.2).val⟩)
            (fun J => ⟨fun z => ρ.subAtlasB_chartHomeo t top J z.val,
              (ρ.subAtlasB_chartHomeo t top J).continuous.comp continuous_subtype_val⟩)
            x ((1 : R) ⊗ₜ[ℤ] ρ.pullbackOrientation.ω t hs x.val) I y' w c)) ∧
        ((vectorMinus R B.lab Finset.univ).homologyπ 0).hom cv =
          virtualPushClass B R units
            ((((virtualRel B R units).obj (fullSupport _)).homologyπ d).hom zW) ∧
        ((ρ.obstruction.obj t).XIsoOfEq
            (show FreeResolution.cochainDegree t = 0 by
              unfold FreeResolution.cochainDegree; omega)).hom.hom
            (((ρ.sStarData.app t).f (FreeResolution.cochainDegree t)).hom
              (ρ.chainSystem.chain t)) -
          ((ρ.obsIso t).inv.f 0).hom
            (((HA.vertexIncl (Resolution.obsDiagB (ρ.augObsCoh t)) top).f 0).hom
              (((vectorMinus R B.lab Finset.univ).iCycles 0).hom cv)) =
          ((ρ.obstruction.obj t).d (-1) 0).hom y

end ImplicitAtlas.Full.FA.RegularMatrixCoefficient
end
