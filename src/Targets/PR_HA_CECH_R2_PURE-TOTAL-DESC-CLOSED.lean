import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.NormalizedPureComparison.TotalDescent.Closed.Basic
noncomputable section
open CategoryTheory
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.DR ImplicitAtlas.Full.HA.CompactCech
namespace ImplicitAtlas.Full.XP
theorem verify_pr_ha_cech_r2_pure_total_desc_closed :
 ∀ (R X : Type) [CommRing R] [TopologicalSpace X] [CompactSpace X] [T2Space X],
    ∀ (F : KComplex R X) (n : ℕ) (P : KFiltration F n),
      ((∀ j, homK (P.graded j)) → homK F) ∧
      ((∀ j, emptyDescent (P.graded j) ∧ compactContinuity (P.graded j) ∧
        lowerVanishing (P.graded j)) →
        emptyDescent F ∧ compactContinuity F ∧ lowerVanishing F) :=
  pureTotalClosed
end ImplicitAtlas.Full.XP
