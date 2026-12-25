import ImplicitAtlas.Specs.Full.XP.ProjectStatement
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.NormalizedStalkComparison.Proof

open CategoryTheory
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.DR
namespace ImplicitAtlas.Full.XP
theorem verify_pr_ha_cech_r2_stalk :
    ∀ (R : Type) [CommRing R] (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X],
      CompactCech.AcyclicStalksStatement R X ∧ CompactCech.StalkwiseInvarianceStatement R X ∧ CompactCech.QuasiIsoOnStalksStatement R X ∧ CompactCech.LongExactSequenceStatement R X :=
  cech_norm_stalk
end ImplicitAtlas.Full.XP
