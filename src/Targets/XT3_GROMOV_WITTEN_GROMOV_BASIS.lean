import ImplicitAtlas.Specs.Full.GW.GromovWitten
import ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.Basic

open ImplicitAtlas.Full ImplicitAtlas.Full.GW

/-- Pardon Def. 9.1.3 · Gromov 邻域基：刚性化、选择无关与细化 -/
theorem verify_XT3_GROMOV_WITTEN_GROMOV_BASIS :
    ∀ {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X] [ChartedSpace E X]
    (M : ClosedSymplectic E X) (D : GraphMetrics X), D.DMCompatible →
    (∀ (g n r : ℕ) (σ : Equiv.Perm (Fin r)),
      letI := D.curves.curves g (n+r)
      Continuous (DM.reorderClass (g := g) (n := n) σ)) →
    ∀ (J : TameJ M) (β : H₂ X) (g n : ℕ),
      (∀ a : StableMap J β g n, Nonempty (DM.Rigidification a.domain)) ∧
      ChoiceIndependent D J β g n ∧
      DM.nearRefines (gromovBasis (J := J) (β := β) (g := g) (n := n) D) :=
  @ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.Basic.proved
