import ImplicitAtlas.Specs.Full.XP.ProjectStatement
import ImplicitAtlas.Specs.Full.HA.SheafComparison
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.NormalizedStalkComparison.ConePres.Proof

open CategoryTheory
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.DR
namespace ImplicitAtlas.Full.XP
theorem verify_pr_ha_cech_r2_conepres :
    ∀ (R : Type) [CommRing R] (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
      (F G : KComplex R X) (u : KArrow F G),
      (emptyDescent F → emptyDescent G → emptyDescent (kCone u)) ∧
      (compactContinuity F → compactContinuity G → compactContinuity (kCone u)) ∧
      (CompactCech.lowerVanishing F → CompactCech.lowerVanishing G →
        CompactCech.lowerVanishing (kCone u)) ∧
      (stalkQuasiIso u → CompactCech.acyclicStalks (kCone u)) :=
  cech_norm_cone_preserved
end ImplicitAtlas.Full.XP
