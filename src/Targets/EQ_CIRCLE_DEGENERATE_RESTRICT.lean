import ImplicitAtlas.Specs.Full.EQ.FlowLocalization
import ImplicitAtlas.Impl.Full.EQ.CircleDegenerateRestrict.Main

open ImplicitAtlas.Full ImplicitAtlas.Full.EQ

theorem verify_EQ_CIRCLE_DEGENERATE_RESTRICT :
  ∀ (Z : FA.SimpBase.{0}) (P : FA.Generators.{0, 0} Z.toSemiBase) (H : Type) [Group H]
    (E : FA.EquivariantFlowCategoryDiagram Z.toSemiBase P H) (A : FA.EquivariantCornerAtlas E)
    (C : CircleFlowStructure E A) (B : ClosedFlowPartition C)
    (E0 : FA.EquivariantFlowCategoryDiagram Z.toSemiBase P H) (_i : ClosedFlowInclusion B E0)
    (R : Type) [CommRing R] (v : Z.cell 0)
    (reg : ∀ p : P.gen v,
      Set (FA.degenerateFlowSpace E (FA.degenerateSimplex Z v)
        (FA.degenerateSimplex_vertex Z v) (FA.degenerateSimplex_lastVertex Z v) 1 p p))
    (orient : ∀ p : P.gen v,
      FA.degenerateFlowSpace E (FA.degenerateSimplex Z v)
        (FA.degenerateSimplex_vertex Z v) (FA.degenerateSimplex_lastVertex Z v) 1 p p → R),
    FA.DegenerateSystemConditions E (FA.degenerateSimplex Z v)
      (FA.degenerateSimplex_vertex Z v) (FA.degenerateSimplex_lastVertex Z v) R reg orient →
    FA.DegenerateSystemConditions E0 (FA.degenerateSimplex Z v)
      (FA.degenerateSimplex_vertex Z v) (FA.degenerateSimplex_lastVertex Z v) R
      (fun _ => Set.univ) (fun _ _ => 1) :=
  @ImplicitAtlas.Full.EQ.CircleDegenerateRestrict.proved
