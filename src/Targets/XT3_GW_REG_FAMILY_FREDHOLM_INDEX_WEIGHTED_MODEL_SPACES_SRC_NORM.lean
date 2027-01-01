import ImplicitAtlas.Specs.Full.GW.AtlasFredholmWeightedModelParts
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.SrcNorm.Basic

open ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted.Model
open ImplicitAtlas.Full.EL

theorem verify_XT3_GW_REG_FAMILY_FREDHOLM_INDEX_WEIGHTED_MODEL_SPACES_SRC_NORM :
    ∀ (I : Context) [Nontrivial I.V] (g : G I) (w : W g) (hg : g.Good), w.Good →
      ∀ᶠ p in nhds (0 : g.D.P), ∀ (hp : p ∈ g.D.Ω),
        let A := ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas.Basic.modelWeightedAtlasData hg hp
        ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ ξ,
          C₁ * ‖ξ.1‖ ≤ srcNorm A.dummyData g.D.k (A.srcMap w ξ) ∧
            srcNorm A.dummyData g.D.k (A.srcMap w ξ) ≤ C₂ * ‖ξ.1‖ :=
  @ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.SrcNorm.Basic.proved
