import ImplicitAtlas.Specs.Full.GW.GromovWitten
import ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.Choice

open ImplicitAtlas.Full ImplicitAtlas.Full.GW

theorem verify_XT3_GWGB_CHOICE :
    ∀ {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X] [ChartedSpace E X]
    (M : ClosedSymplectic E X) (D : GraphMetrics X), D.DMCompatible →
    (∀ (g n r : ℕ) (σ : Equiv.Perm (Fin r)),
      letI := D.curves.curves g (n+r)
      Continuous (DM.reorderClass (g := g) (n := n) σ)) →
    ∀ (J : TameJ M) (β : H₂ X) (g n : ℕ),
      ChoiceIndependent D J β g n :=
  @ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.Choice.proved
