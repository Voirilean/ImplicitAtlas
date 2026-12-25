import ImplicitAtlas.Specs.Full.XP.ProjectStatement
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.NormalizedPureComparison.Truncation.Proof

noncomputable section
open CategoryTheory
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.DR ImplicitAtlas.Full.HA.CompactCech
namespace ImplicitAtlas.Full.XP
theorem verify_pr_ha_cech_r2_pure_trunc :
  ∀ (R X : Type) [CommRing R] [TopologicalSpace X] [CompactSpace X] [T2Space X],
    ∀ F : KComplex R X, pureK F →
      objectwiseIso (truncArrow F) ∧ stalkQuasiIso (zeroArrow F) ∧
      (emptyDescent (truncKComplex F) ∧ compactContinuity (truncKComplex F) ∧
        lowerVanishing (truncKComplex F)) ∧
      (emptyDescent (zeroKComplex F) ∧ compactContinuity (zeroKComplex F) ∧
        lowerVanishing (zeroKComplex F)) :=
  pure_truncation_data

end ImplicitAtlas.Full.XP
