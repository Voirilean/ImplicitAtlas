import ImplicitAtlas.Specs.Full.GW.AtlasCoverage
import ImplicitAtlas.Specs.Full.GW.GromovWitten
import ImplicitAtlas.Impl.Full.GW.FootLaws.Cont.Main

open ImplicitAtlas.Full ImplicitAtlas.Full.GW
open scoped Manifold ContDiff

/-- Pardon §9.2 · GW footprint 映射连续 -/
theorem verify_XT3_GW_ATLAS_FOOT_CONT :
    ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {X : Type} [TopologicalSpace X]
      [ChartedSpace V X] (W : ClosedSymplectic V X) (D : GraphMetrics X), D.DMCompatible →
      ∀ (atlas : ThickeningAtlas), atlas.Holomorphic →
      ∀ (J : TameJ W) (β : H₂ X) (g n : ℕ) (Idx : Type) [DecidableEq Idx]
        (data : Idx → ThickeningDatum g n atlas J)
        (hs : ∀ I : Finset Idx, Small.{0} (GWSpace data β I))
        (τ : ∀ I : Finset Idx, TopologicalSpace (GWSpace data β I)),
        (∀ I, Vertical.TopologyFor D (τ I)) →
        ∀ (h : ChartLaws data β hs τ) (hst : ForgetStableStatement data β)
          (hb : ForgetBijection hst) (I K : Finset Idx) (hIK : I ⊆ K),
            Continuous (chartPsi data β hs h hst hb I K hIK) :=
  @ImplicitAtlas.Impl.Full.GW.FootLaws.Cont.Main.proved
