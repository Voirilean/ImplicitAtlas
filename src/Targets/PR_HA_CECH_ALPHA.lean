import ImplicitAtlas.Specs.Full.XP.ProjectStatement
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.AlphaComparison.Proof
open CategoryTheory
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.DR
namespace ImplicitAtlas.Full.XP
theorem verify_pr_ha_cech_alpha :
    ∀ (R : Type) [CommRing R] (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X],
      CompactCech.GermCocycleStatement R X ∧ CompactCech.OpenCompactComparisonStatement R X :=
  cech_alpha_comparison
end ImplicitAtlas.Full.XP
