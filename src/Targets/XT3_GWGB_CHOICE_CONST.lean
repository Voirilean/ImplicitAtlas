import ImplicitAtlas.Specs.Full.GW.GromovWitten
import ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.ChoiceConstant

open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GW

theorem verify_XT3_GWGB_CHOICE_CONST :
    ∀ {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X] [ChartedSpace E X]
    (M : ClosedSymplectic E X) (J : TameJ M) (x : X), ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∀ (β : H₂ X) (g n : ℕ) (c : StableMap J β g n)
        (K : ConnectedComponents c.domain.curve.N),
        ImplicitAtlas.Full.DM.unstableRational c.domain K →
          ∃ z : c.domain.curve.N, ConnectedComponents.mk z = K ∧ c.u (c.domain.curve.ν z) ∉ U :=
  @ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.ChoiceConstant.proved
