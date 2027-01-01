import ImplicitAtlas.Specs.Full.GW.AtlasFredholmWeightedOperatorParts
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Operator.Lin
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Operator.Chart.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Operator.Core.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Operator.Ends.Basic

/-! Assembly of the weighted model operator from the linearisation identity, the chart operators,
the core half and the end half. -/

noncomputable section
open Set Topology Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted.Model
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted.Model.OperatorParts
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas.Basic

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Operator.Basic

theorem proved :
    ∀ (I : Context) [Nontrivial I.V] (g : G I) (w : W g) (hg : g.Good), w.Good →
      ∀ᶠ p in nhds (0 : g.D.P), ∀ (hp : p ∈ g.D.Ω),
        Nonempty (WeightedOperatorData w (modelWeightedAtlasData hg hp)) := by
  intro I _ g w hg hw
  obtain ⟨-, -, -, -, -, -, -, -, hk, hδ0, hδ1, -⟩ := hg.1
  filter_upwards [Lin.linStatement I g w hg hw, Chart.Basic.proved I g hg,
    Core.Basic.proved I g w hg hw, Ends.Basic.proved I g w hg hw] with p hA hB hC hD hp
  have hlin : Lin w p := hA hp
  obtain ⟨hx, hb, hd⟩ := hlin
  obtain ⟨op, hsm, hr⟩ := hB hp (w.pts p 0) hx hb
  obtain ⟨hnat, hcore⟩ := hC hp ⟨hx, hb, hd⟩ hx op hsm hr
  obtain ⟨endOp, endLimit, endJ, endA, hends, hglue, hend⟩ := hD hp ⟨hx, hb, hd⟩ hx op hsm hr
  refine ⟨{
    op := op
    endOp := endOp
    endLimit := endLimit
    endJ := endJ
    endA := endA
    admissible := ?_
    weak_image := fun ξ => ⟨fun a => hcore ξ a, fun e => hend ξ e⟩ }⟩
  exact {
    order := hk
    openOverlaps := (modelWeightedAtlasData hg hp).openOverlaps
    smoothAtlas := (modelWeightedAtlasData hg hp).smoothAtlas
    separatedAtlas := (modelWeightedAtlasData hg hp).separatedAtlas
    smoothSrc := (modelWeightedAtlasData hg hp).smoothSrc
    smoothTgt := (modelWeightedAtlasData hg hp).smoothTgt
    core_elliptic := hsm
    natural := hnat
    glue_natural := hglue
    ends := hends
    ends_disjoint := (modelWeightedAtlasData hg hp).ends_disjoint
    weights := ⟨⟨hδ0, hδ1⟩, by norm_num, fun i => (i.2 : False).elim⟩ }

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Operator.Basic
