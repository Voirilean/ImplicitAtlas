import ImplicitAtlas.Specs.Full.GW.GromovBubblingData
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.Marks.Basic
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Basic
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.Neck.Basic
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.Limit.Basic
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.Class.Basic
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.Assembly.Basic

/-! Gromov compactness (McDuff–Salamon, Theorem 5.3.1), assembled from six steps. -/

noncomputable section
open ImplicitAtlas.Full ImplicitAtlas.Full.GW
namespace ImplicitAtlas.Impl.Full.GW.GromovBubbling.Basic
open ImplicitAtlas.Impl.Full.GW.GromovBubbling

theorem proved :
    ∀ {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
      [ChartedSpace E X] (M : ClosedSymplectic E X) (D : GraphMetrics X), D.DMCompatible →
    (∀ (g n r : ℕ) (σ : Equiv.Perm (Fin r)),
      letI := D.curves.curves g (n+r)
      Continuous (DM.reorderClass (g := g) (n := n) σ)) →
    ∀ (J : TameJ M) (β : H₂ X) (g n : ℕ), EnergyFacts J → LocalFacts J →
      ∀ a : ℕ → StableMap J β g n, ∃ (b : StableMap J β g n) (ρ : DM.Rigidification b.domain),
        ∀ ε : ℝ, 0 < ε → ∀ k, ∃ m, k ≤ m ∧ (a m).classOf ∈ forgottenBall D b ρ ε := by
  intro E X _ _ _ _ M D hD hR J β g n hE hL a
  obtain ⟨S₀⟩ := Marks.Basic.proved M D hD hR J β g n hE hL a
  obtain ⟨S, hr, hn⟩ := NoLoss.Basic.proved M D hD hR J β g n hE hL a S₀
  have heq := Neck.Basic.proved M D hD hR J β g n hE hL a S hr hn
  obtain ⟨T⟩ := Limit.Basic.proved M D hD hR J β g n hE hL a S hr hn heq
  have hβ := Class.Basic.proved M D hD hR J β g n hE hL a S hr T
  exact Assembly.Basic.proved M D hD hR J β g n hE hL a S hr T hβ

end ImplicitAtlas.Impl.Full.GW.GromovBubbling.Basic
end
