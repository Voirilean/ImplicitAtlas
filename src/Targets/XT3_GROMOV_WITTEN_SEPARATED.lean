import ImplicitAtlas.Specs.Full.GW.GromovWitten
import ImplicitAtlas.Impl.Full.GW.GromovSeparated.Basic

open ImplicitAtlas.Full ImplicitAtlas.Full.GW

/-- Pardon Def. 9.1.3 · Gromov 拓扑是 Hausdorff 的 -/
theorem verify_XT3_GROMOV_WITTEN_SEPARATED :
    ∀ {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X] [ChartedSpace E X]
    (M : ClosedSymplectic E X) (D : GraphMetrics X), D.DMCompatible →
    (∀ (g n r : ℕ) (σ : Equiv.Perm (Fin r)),
      letI := D.curves.curves g (n+r)
      Continuous (DM.reorderClass (g := g) (n := n) σ)) →
    ∀ (J : TameJ M) (β : H₂ X) (g n : ℕ),
      DM.basisSeparated (gromovBasis (J := J) (β := β) (g := g) (n := n) D) :=
  @ImplicitAtlas.Impl.Full.GW.GromovSeparated.Basic.proved
