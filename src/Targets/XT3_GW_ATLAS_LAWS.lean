import ImplicitAtlas.Specs.Full.GW.AtlasCoverage
import ImplicitAtlas.Specs.Full.GW.GromovWitten
import ImplicitAtlas.Impl.Full.GW.AtlasLaws.Main

open ImplicitAtlas.Full ImplicitAtlas.Full.GW
open scoped Manifold ContDiff

/-- Pardon §9.2 · GW 图册律（以正则性包为前提） -/
theorem verify_XT3_GW_ATLAS_LAWS :
    ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {X : Type} [TopologicalSpace X]
      [ChartedSpace V X] (W : ClosedSymplectic V X) (D : GraphMetrics X), D.DMCompatible →
      ∀ (atlas : ThickeningAtlas), atlas.Holomorphic →
      ∀ (J : TameJ W) (β : H₂ X) (g n : ℕ) (Idx : Type) [DecidableEq Idx]
        (data : Idx → ThickeningDatum g n atlas J)
        (hs : ∀ I : Finset Idx, Small.{0} (GWSpace data β I))
        (τ : ∀ I : Finset Idx, TopologicalSpace (GWSpace data β I)),
        (∀ I, Vertical.TopologyFor D (τ I)) →
        ∀ (h : ChartLaws data β hs τ) (hst : ForgetStableStatement data β)
          (hb : ForgetBijection hst),
          ∀ (hf : FootLaws data β hs h hst hb),
            Vertical.RegularityPackage data β D →
            ∀ c, FirstChernNumber J β c →
              AtlasLaws data β hs h (gwFootprints data β hs h hst hb hf)
                (virtualDimension g n (Module.finrank ℝ V) c) :=
  @ImplicitAtlas.Impl.Full.GW.AtlasLaws.Main.proved
