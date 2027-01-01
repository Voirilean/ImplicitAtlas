import ImplicitAtlas.Specs.Full.GW.AtlasFredholmWeightedModelParts
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.SrcNorm.Lower.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.SrcNorm.Upper.Basic

open ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted.Model
open ImplicitAtlas.Full.EL

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.SrcNorm.Basic

theorem proved :
    ∀ (I : Context) [Nontrivial I.V] (g : G I) (w : W g) (hg : g.Good), w.Good →
      ∀ᶠ p in nhds (0 : g.D.P), ∀ (hp : p ∈ g.D.Ω),
        let A := ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas.Basic.modelWeightedAtlasData hg hp
        ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ ξ,
          C₁ * ‖ξ.1‖ ≤ srcNorm A.dummyData g.D.k (A.srcMap w ξ) ∧
            srcNorm A.dummyData g.D.k (A.srcMap w ξ) ≤ C₂ * ‖ξ.1‖ := by
  intro I _ g w hg hw
  have hL := ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.SrcNorm.Lower.Basic.proved I g w hg hw
  have hU := ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.SrcNorm.Upper.Basic.proved I g w hg hw
  filter_upwards [hL, hU] with p hpL hpU hp
  rcases hpL hp with ⟨C₁, hC₁, hlow⟩
  rcases hpU hp with ⟨C₂, hC₂, hup⟩
  exact ⟨C₁, C₂, hC₁, hC₂, fun ξ => ⟨hlow ξ, hup ξ⟩⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.SrcNorm.Basic
