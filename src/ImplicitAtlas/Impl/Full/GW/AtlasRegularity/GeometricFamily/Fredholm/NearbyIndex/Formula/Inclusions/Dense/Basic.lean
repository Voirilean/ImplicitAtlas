import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Inclusions.Dense.Energy
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Inclusions.Dense.Section

/-! Density of Sobolev-realized forms in the weighted target norm. -/

noncomputable section

open scoped Manifold ContDiff Topology ENNReal
open MeasureTheory Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.FormulaParts
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.FormulaParts.InclusionsParts
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Inclusions.Dense.Basic

theorem proved :
    ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.FormulaParts.InclusionsParts.TargetDense := by
  intro I g hg
  have hΩ : g.D.Ω ∈ 𝓝 (0 : g.D.P) :=
    hg.1.2.2.2.2.2.2.2.2.2.2.2.2.1.mem_nhds hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  filter_upwards [hΩ] with p hp
  intro B Ysp _ _ _ RY h r hT ε hε
  obtain ⟨R, _, ⟨r', hr'⟩, hs⟩ := cut_energy hg hp hT hε
  obtain ⟨η, hη⟩ := RY.surj _ (formSec_mem hg hp B R hr')
  exact ⟨η, mulForm (cut R) h, fun a => hη a, ⟨r', hr'⟩, hs⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Inclusions.Dense.Basic
