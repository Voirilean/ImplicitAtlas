import ImplicitAtlas.Specs.Full.XP.ProjectStatementConvention
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Existence.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.Basic

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal

open ImplicitAtlas.Full.EL

/-- Reduction of `XT3_FA2_HOFER_LOCAL` from the completed coherence and existence cards
and the [FH93, Theorem 2] path-independence card. -/
theorem proved :
    FloerOrientationLocalSystem ∧ (∀ h : FamilyDet.PathLifting, FloerOrientationCoherent h) := by
  rcases Coherence.proved with ⟨hcoh, _hinv⟩
  refine ⟨?_, hcoh⟩
  intro h T p q k δ base m hcls
  have hconcat :
      ∀ (T' : FloerTarget) (p' q' : FloerEnd T') (k' : ℕ) (δ' : ℝ)
        (m₁ m₂ m₃ : FloerModelledDatum T' p' q' k' δ'),
        FloerTransport m₁ m₂ → FloerTransport m₂ m₃ → Nonempty (FloerTransport m₁ m₃) := by
    intro T' p' q' k' δ' m₁ m₂ m₃ t₁ t₂
    rcases hcoh h T' p' q' k' δ' m₁ m₂ m₃ t₁ t₂ with ⟨t₃, _ht₃⟩
    exact ⟨t₃⟩
  rcases Existence.proved hconcat T p q k δ base m hcls with ⟨t₀⟩
  refine ⟨t₀.orientation h, ⟨t₀, rfl⟩, ?_⟩
  intro c ⟨t₁, ht₁⟩
  rw [← ht₁]
  exact PathIndependence.proved h T p q k δ m base t₁ t₀

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal
end
