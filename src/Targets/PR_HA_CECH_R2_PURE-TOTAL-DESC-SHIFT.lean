import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.NormalizedPureComparison.TotalDescent.Shift.Basic
noncomputable section
open CategoryTheory
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.DR ImplicitAtlas.Full.HA.CompactCech
namespace ImplicitAtlas.Full.XP
theorem verify_pr_ha_cech_r2_pure_total_desc_shift :
 ∀ (R X : Type) [CommRing R] [TopologicalSpace X] [CompactSpace X] [T2Space X],
    ∀ (F : KComplex R X) (p : ℤ),
      (homK F → homK (objectwiseShift F p)) ∧
      ((emptyDescent F ∧ compactContinuity F ∧ lowerVanishing F) →
        emptyDescent (objectwiseShift F p) ∧ compactContinuity (objectwiseShift F p) ∧
        lowerVanishing (objectwiseShift F p)) :=
  pureTotalShift
end ImplicitAtlas.Full.XP
