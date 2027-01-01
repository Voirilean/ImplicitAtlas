import ImplicitAtlas.Specs.Full.GW.AtlasCoverage
import ImplicitAtlas.Specs.Full.GW.GromovWitten
import ImplicitAtlas.Impl.Full.GW.AtlasLaws.Lifts

/-!
The atlas axioms of the genus-`g` Gromov–Witten implicit atlas, assuming the regularity
package (Pardon, Definition 3.1.1 and Theorem 9.2.10).
-/

namespace ImplicitAtlas.Impl.Full.GW.AtlasLaws.Main

open ImplicitAtlas.Full ImplicitAtlas.Full.GW
open scoped Manifold ContDiff

theorem proved :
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
                (virtualDimension g n (Module.finrank ℝ V) c) := by
  intro V _ _ X _ _ W D _ atlas _ J β g n Idx _ data hs τ hτ h hst hb hf hR c hc
  exact
    { compatible := AtlasLaws.compatible
      reg_open := fun I => AtlasLaws.reg_open hτ hR c hc I
      lifts := fun I K hIK y x hfoot hx => AtlasLaws.lifts hτ hR c hc I K hIK y x hfoot hx }

end ImplicitAtlas.Impl.Full.GW.AtlasLaws.Main
