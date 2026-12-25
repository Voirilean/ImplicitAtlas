import ImplicitAtlas.Specs.Full.XP.ProjectStatement
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.NormalizedPureComparison.TotalDescent.Proof

noncomputable section
open CategoryTheory
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.DR ImplicitAtlas.Full.HA.CompactCech
namespace ImplicitAtlas.Full.XP
theorem verify_pr_ha_cech_r2_pure_total_desc :
  ∀ (R X : Type) [CommRing R] [TopologicalSpace X] [CompactSpace X] [T2Space X],
    ∀ (A : KColumns R X) (n : ℕ),
      ((∀ p : ℕ, p ≤ n → homK (A.col p)) → homK (A.total n)) ∧
      ((∀ p : ℕ, p ≤ n → emptyDescent (A.col p) ∧
        compactContinuity (A.col p) ∧ lowerVanishing (A.col p)) →
        emptyDescent (A.total n) ∧ compactContinuity (A.total n) ∧ lowerVanishing (A.total n)) :=
  pure_total_descent

end ImplicitAtlas.Full.XP
