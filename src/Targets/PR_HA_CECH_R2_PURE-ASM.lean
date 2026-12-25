import ImplicitAtlas.Specs.Full.XP.ProjectStatement
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.NormalizedPureComparison.Proof

noncomputable section
open CategoryTheory
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.DR ImplicitAtlas.Full.HA.CompactCech
namespace ImplicitAtlas.Full.XP
theorem verify_pr_ha_cech_r2_pure_asm :
  ∀ (R : Type) [CommRing R] (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X],
      CompactCech.PureComparisonStatement R X ∧ CompactCech.PureColumnsComparisonStatement R X :=
  cech_norm_pure

end ImplicitAtlas.Full.XP
