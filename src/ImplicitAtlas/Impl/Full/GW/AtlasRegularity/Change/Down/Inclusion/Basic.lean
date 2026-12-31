import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion.SourceInclusion
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion.TargetDensity

/-!
Proof of `ImplicitAtlas.Full.GW.AtlasRegularityChangeDown.InclusionAndDensity`:
source inclusion `M₀.ξ v ∈ Set.range M.ξ` and target density
`Dense {y : M.Y | M.η y ∈ Set.range M₀.η}` under `max (k + 2) 6 ≤ k₀`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion.Basic

open ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.GW.AtlasRegularityChangeDown

theorem proved : InclusionAndDensity := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hk M M₀
  exact ⟨source_inclusion hk M M₀, target_density M M₀⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion.Basic
end
