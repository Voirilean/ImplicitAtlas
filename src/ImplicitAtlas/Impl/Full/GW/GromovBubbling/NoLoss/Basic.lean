import ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Quantum.Basic
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Step.Basic
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Rigid.Basic

/-! Strong induction on the concentration potential, McDuff–Salamon, Theorem 5.3.1. -/

namespace ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Basic
open ImplicitAtlas.Full ImplicitAtlas.Full.GW

theorem proved :
    ∀ {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
      [ChartedSpace E X] (M : ClosedSymplectic E X) (D : GraphMetrics X), D.DMCompatible →
    (∀ (g n r : ℕ) (σ : Equiv.Perm (Fin r)),
      letI := D.curves.curves g (n+r)
      Continuous (DM.reorderClass (g := g) (n := n) σ)) →
    ∀ (J : TameJ M) (β : H₂ X) (g n : ℕ), EnergyFacts J → LocalFacts J →
      ∀ a : ℕ → StableMap J β g n,
      Bubbling.Marked D a → ∃ S : Bubbling.Marked D a, S.Rigid ∧ S.NoConcentration := by
  intro E X _ _ _ _ M D hD hR J β g n hE hL a S0
  obtain ⟨h, hh, hq⟩ := ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Quantum.Basic.proved M D hD hR J hE hL
  have wf : WellFounded ((· < ·) : ℕ∞ → ℕ∞ → Prop) := wellFounded_lt
  have key : ∀ m : ℕ∞, ∀ S : Bubbling.Marked D a, S.potential h = m →
      ∃ S' : Bubbling.Marked D a, S'.NoConcentration := by
    intro m
    induction m using wf.induction with
    | h m ih =>
      intro S hS
      by_cases hN : S.NoConcentration
      · exact ⟨S, hN⟩
      · obtain ⟨S', hlt⟩ := ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Step.Basic.proved M D hD hR J hE hL h hh hq β g n a S hN
        exact ih _ (hS ▸ hlt) S' rfl
  obtain ⟨S, hS⟩ := key _ S0 rfl
  exact ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Rigid.Basic.proved M D hD hR J hE hL β g n a S hS

end ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Basic
