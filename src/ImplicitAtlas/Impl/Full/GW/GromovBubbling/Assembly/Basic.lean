import ImplicitAtlas.Specs.Full.GW.GromovBubblingData
import ImplicitAtlas.Impl.Full.GW.GromovSeparated.Forget
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.AssemblyContract.Basic
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.AssemblyLift.Basic
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.AssemblyForget.Basic

noncomputable section

open ImplicitAtlas.Full ImplicitAtlas.Full.GW

namespace ImplicitAtlas.Impl.Full.GW.GromovBubbling.Assembly.Basic

theorem proved :
    ∀ {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
      [ChartedSpace E X] (M : ClosedSymplectic E X) (D : GraphMetrics X), D.DMCompatible →
    (∀ (g n r : ℕ) (σ : Equiv.Perm (Fin r)),
      letI := D.curves.curves g (n+r)
      Continuous (DM.reorderClass (g := g) (n := n) σ)) →
    ∀ (J : TameJ M) (β : H₂ X) (g n : ℕ), EnergyFacts J → LocalFacts J →
      ∀ a : ℕ → StableMap J β g n,
      ∀ S : Bubbling.Marked D a, S.Rigid → ∀ T : Bubbling.LimitMap S,
        PushesCurveClass S.C.val.curve.surface S.C.val.curve.ν T.u β →
        ∃ (b : StableMap J β g n) (ρ : DM.Rigidification b.domain),
          ∀ ε : ℝ, 0 < ε → ∀ k, ∃ m, k ≤ m ∧ (a m).classOf ∈ forgottenBall D b ρ ε := by
  intro E X _ _ _ _ M D hDM hReord J β g n hE hL a S hRig T hβ
  obtain ⟨b, p, hp, hu⟩ :=
    ImplicitAtlas.Impl.Full.GW.GromovBubbling.AssemblyContract.Basic.proved
      M D hDM hReord J β g n hE hL a S hRig T hβ
  obtain ⟨ρ, w, hw, hCw, φ, M_marks, hz, hLz, hSr, hφ, hContr, hGraph⟩ :=
    ImplicitAtlas.Impl.Full.GW.GromovBubbling.AssemblyLift.Basic.proved
      M D hDM hReord J β g n hE hL a S hRig T b p hp hu
  exact ⟨b, ρ,
    ImplicitAtlas.Impl.Full.GW.GromovBubbling.AssemblyForget.Basic.proved
      M D hDM hReord J β g n a S T b ρ p w hw hCw φ M_marks hz hLz hSr hφ hu hContr hGraph⟩

end ImplicitAtlas.Impl.Full.GW.GromovBubbling.Assembly.Basic
