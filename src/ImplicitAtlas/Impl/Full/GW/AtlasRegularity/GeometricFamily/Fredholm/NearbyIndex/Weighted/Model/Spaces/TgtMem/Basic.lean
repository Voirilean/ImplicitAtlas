import Mathlib
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.TgtMem.Compat
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.TgtMem.EndSobolev
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.TgtMem.Annulus

/-!
# Target Map Membership in `tgtSections`

Assembles punctured overlap compatibility, chartwise `W^{k-1,2}` Sobolev membership across
core disks, node discs, and active neck annuli, weighted `W^{k-1,2}` membership on bubble ends,
and collar gluing to prove `XT3_GW_REG_FAMILY_FREDHOLM_INDEX_WEIGHTED_MODEL_SPACES_TGT_MEM`.
-/

noncomputable section
open scoped Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted.Model
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas.Basic
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.TgtMem

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.TgtMem.Basic

theorem proved :
    ∀ (I : Context) [Nontrivial I.V] (g : G I) (w : W g) (hg : g.Good), w.Good →
      ∀ᶠ p in 𝓝 (0 : g.D.P), ∀ (hp : p ∈ g.D.Ω),
        let A := modelWeightedAtlasData hg hp
        ∀ η, A.tgtMap w η ∈ tgtSections A.dummyData g.D.k g.D.δ (1 / 2) := by
  intro I _ g w hg hw
  filter_upwards [hw.2.2.2.2.2] with p hsp hp
  dsimp only
  intro η
  have htgt : g.TargetSq p (w.form p η) (‖η‖ ^ 2) := hsp.1.2.2.2.1 η
  refine ⟨⟨tgtMap_isPuncturedCompatible w hg hp η htgt, ?_⟩,
    tgtMap_end_sobolev w hg hp η htgt,
    tgtMap_collar_glue w hg hp η htgt⟩
  intro a
  rcases a with i | e | j
  · exact tgtMap_sobolev_core w hg hp η htgt i
  · exact tgtMap_sobolev_node w hg hp η htgt e
  · exact tgtMap_sobolev_neck w hg hp η htgt j

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.TgtMem.Basic
