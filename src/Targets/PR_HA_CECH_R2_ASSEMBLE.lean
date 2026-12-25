import ImplicitAtlas.Specs.Full.XP.ProjectStatement
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.Proof

open CategoryTheory
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.DR

namespace ImplicitAtlas.Full.XP

theorem verify_pr_ha_cech_r2_assemble :
  (∀ {R X Y : Type} [CommRing R] [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y],
      CoverDirectedStatement X ∧ (∀ [IsEmpty X], EmptyCoverFinalStatement X ∧ EmptySpaceStatement R X) ∧
      (∀ F : OpenModule R X, CechComplexStatement F ∧ RefinementIndependenceStatement F) ∧
      (∀ {F G : OpenModule R X} (u : F.Hom G) {V W : OpenCechCover X} (f : CoverRefinement V W) (p : ℕ),
          CechMapStatement u f p) ∧
      (∀ [CompactSpace X] (F : OpenModule R X),
          CompactRefinementStatement X ∧ FiniteCoversStatement F ∧ CompactSupportsStatement F) ∧
      (∀ {j : C(X, Y)} (hj : Topology.IsOpenEmbedding j) (F : OpenModule R X),
          ExtensionByZeroStatement (j := j) (hj := hj) (F := F))) ∧
  (∀ (R : Type) [CommRing R] (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X],
      CompactCech.PureComparisonStatement R X ∧ CompactCech.PureColumnsComparisonStatement R X ∧
      CompactCech.OpenCompactComparisonStatement R X ∧ CompactCech.AcyclicStalksStatement R X ∧
      CompactCech.ConeSequenceStatement R X ∧ CompactCech.GermCocycleStatement R X ∧ CompactCech.HomotopySheafSelfStatement R X ∧
      CompactCech.LongExactSequenceStatement R X ∧ CompactCech.ModuleZeroStatement R X ∧ CompactCech.QuasiIsoInvarianceStatement R X ∧
      CompactCech.QuasiIsoOnStalksStatement R X ∧ CompactCech.StalksVanishStatement R X ∧ CompactCech.StalkwiseInvarianceStatement R X ∧
      CompactCech.HypercohomologySpectralSequenceStatement R X) ∧
  pureComparisonAll :=
  cech_purity_proved

end ImplicitAtlas.Full.XP
