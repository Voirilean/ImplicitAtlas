import ImplicitAtlas.Specs.Full.XP.ProjectStatement
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.OpenBasics.Proof
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.AlphaComparison.Proof
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.ExtensionByZero.Proof
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.NormalizedQuasiIso.Proof
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.NormalizedConeSequence.Proof
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.NormalizedSelfComparison.Proof
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.NormalizedStalkVanishing.Proof
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.NormalizedHyperSpectral.Proof
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.NormalizedStalkComparison.Proof
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.NormalizedPureComparison.Proof
import ImplicitAtlas.Impl.Full.HA.OpenCechSupports.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SheafImages.FiniteFiberRefinement.RefinementIndependence
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SheafImages.FiniteFiberRefinement.CechMapNaturality

/-!
# Čech cohomology and pure comparison: assembly

Pardon, arXiv:1309.2370, Appendices A.4 and A.5.  The open Čech theory (directedness, refinement
independence, functoriality, compact supports, extension by zero), the compact Čech theory of
K-presheaves (A.4.9–A.4.20) and the comparison for pure homotopy K-sheaves (Proposition A.5.4) are
collected from the accepted parts.
-/

open CategoryTheory
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.DR

namespace ImplicitAtlas.Full.XP

/-- Appendices A.4–A.5: all Čech statements together with Proposition A.5.4 for every ring. -/
theorem cech_purity_proved :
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
  pureComparisonAll := by
  refine ⟨?_, ?_, ?_⟩
  · intro R X Y _ _ _ _ _
    have h := cech_open_basics (R := R) (X := X)
    exact ⟨coverDirected X, h.1,
      fun F => ⟨h.2.1 F, FiniteFiberRefinement.RefinementIndependence.refinement_independence F⟩,
      fun u _ _ f p => FiniteFiberRefinement.CechMapNaturality.cechMap_naturality u f p,
      h.2.2, fun hj F => cech_extension_by_zero hj F⟩
  · intro R _ X _ _ _
    have hα := cech_alpha_comparison R X
    have hp := cech_norm_pure R X
    have hself := cech_norm_self R X
    have hs := cech_norm_stalk R X
    exact ⟨hp.1, hp.2, hα.2, hs.1, cech_norm_cone R X, hα.1, hself.1, hs.2.2.2, hself.2,
      cech_norm_quasi_iso R X, hs.2.2.1, cech_norm_vanish R X, hs.2.1, cech_norm_spectral R X⟩
  · intro R _ X _ _ _
    exact (cech_norm_pure R X).1

end ImplicitAtlas.Full.XP
