import ImplicitAtlas.Specs.Full.XP.ProjectStatement
import ImplicitAtlas.Specs.Full.HA.SheafComparison
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.NormalizedStalkComparison.ConeInvariance.Proof

open CategoryTheory
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.DR
namespace ImplicitAtlas.Full.XP
theorem verify_pr_ha_cech_r2_invar :
    ∀ (R : Type) [CommRing R] (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X],
      CompactCech.StalkwiseInvarianceStatement R X :=
  cech_norm_stalkwise
end ImplicitAtlas.Full.XP
