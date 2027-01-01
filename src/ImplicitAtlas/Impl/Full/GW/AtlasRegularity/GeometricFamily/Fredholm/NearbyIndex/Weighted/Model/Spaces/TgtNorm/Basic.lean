import ImplicitAtlas.Specs.Full.GW.AtlasFredholmWeightedModelParts
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.TgtNorm.Upper.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.TgtNorm.Lower.Basic

open ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted.Model
open ImplicitAtlas.Full.EL

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.TgtNorm.Basic

theorem proved :
    ∀ (I : Context) [Nontrivial I.V] (g : G I) (w : W g) (hg : g.Good), w.Good →
      ∀ᶠ p in nhds (0 : g.D.P), ∀ (hp : p ∈ g.D.Ω),
        let A := ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas.Basic.modelWeightedAtlasData hg hp
        ∃ C₃ C₄ : ℝ, 0 < C₃ ∧ 0 < C₄ ∧ ∀ η,
          C₃ * ‖η‖ ≤ tgtNorm A.dummyData g.D.k g.D.δ (1 / 2) (A.tgtMap w η) ∧
            tgtNorm A.dummyData g.D.k g.D.δ (1 / 2) (A.tgtMap w η) ≤ C₄ * ‖η‖ := by
  intro I _ g w hg hw
  have hUp := Upper.Basic.proved I g w hg hw
  have hLo := Lower.Basic.proved I g w hg hw
  filter_upwards [hUp, hLo] with p hU hL hp
  rcases hU hp with ⟨C₄, hC₄, hle⟩
  rcases hL hp with ⟨C₃, hC₃, hge⟩
  exact ⟨C₃, C₄, hC₃, hC₄, fun η => ⟨hge η, hle η⟩⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.TgtNorm.Basic
