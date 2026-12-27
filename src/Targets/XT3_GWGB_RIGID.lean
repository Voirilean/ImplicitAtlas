import ImplicitAtlas.Specs.Full.GW.GromovWitten
import ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.Rigid

open ImplicitAtlas.Full ImplicitAtlas.Full.GW

theorem verify_XT3_GWGB_RIGID :
    ∀ {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X] [ChartedSpace E X]
    (M : ClosedSymplectic E X) (D : GraphMetrics X), D.DMCompatible →
    ∀ (J : TameJ M) (β : H₂ X) (g n : ℕ),
      ∀ a : StableMap J β g n, Nonempty (DM.Rigidification a.domain) :=
  @ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.Rigid.proved
