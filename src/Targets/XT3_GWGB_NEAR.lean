import ImplicitAtlas.Specs.Full.GW.GromovWitten
import ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.Near

open ImplicitAtlas.Full ImplicitAtlas.Full.GW

theorem verify_XT3_GWGB_NEAR :
    ∀ {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X] [ChartedSpace E X]
    (M : ClosedSymplectic E X) (D : GraphMetrics X), D.DMCompatible →
    (∀ (g n r : ℕ) (σ : Equiv.Perm (Fin r)),
      letI := D.curves.curves g (n+r)
      Continuous (DM.reorderClass (g := g) (n := n) σ)) →
    ∀ (J : TameJ M) (β : H₂ X) (g n : ℕ),
      DM.nearRefines (gromovBasis (J := J) (β := β) (g := g) (n := n) D) :=
  @ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.Near.proved
