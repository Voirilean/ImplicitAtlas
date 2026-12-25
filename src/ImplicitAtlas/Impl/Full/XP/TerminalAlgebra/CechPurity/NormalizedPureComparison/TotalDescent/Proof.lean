import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.NormalizedPureComparison.TotalDescent.Filtration.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.NormalizedPureComparison.TotalDescent.Shift.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.NormalizedPureComparison.TotalDescent.Closed.Basic

noncomputable section
open CategoryTheory
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.DR ImplicitAtlas.Full.HA.CompactCech
namespace ImplicitAtlas.Full.XP

/-- Pardon A.2.11, applied to the actual finite column totalization. The same
tail filtration supplies both the full and the weaker descent assertions. -/
theorem pure_total_descent :
    ∀ (R X : Type) [CommRing R] [TopologicalSpace X] [CompactSpace X] [T2Space X],
    ∀ (A : KColumns R X) (n : ℕ),
      ((∀ p : ℕ, p ≤ n → homK (A.col p)) → homK (A.total n)) ∧
      ((∀ p : ℕ, p ≤ n → emptyDescent (A.col p) ∧
        compactContinuity (A.col p) ∧ lowerVanishing (A.col p)) →
        emptyDescent (A.total n) ∧ compactContinuity (A.total n) ∧ lowerVanishing (A.total n)) := by
  intro R X _ _ _ _ A n
  obtain ⟨P, hgrades⟩ := pureTotalFiltration R X A n
  have hclosed := pureTotalClosed R X (A.total n) (n+1) P
  constructor
  · intro h
    apply hclosed.1
    intro j
    rw [hgrades j]
    exact (pureTotalShift R X (A.col (n-j.val)) (-((n-j.val : ℕ) : ℤ))).1
      (h _ (Nat.sub_le n j.val))
  · intro h
    apply hclosed.2
    intro j
    rw [hgrades j]
    exact (pureTotalShift R X (A.col (n-j.val)) (-((n-j.val : ℕ) : ℤ))).2
      (h _ (Nat.sub_le n j.val))

end ImplicitAtlas.Full.XP
