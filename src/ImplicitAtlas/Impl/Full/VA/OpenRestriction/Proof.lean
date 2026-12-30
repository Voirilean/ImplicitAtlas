import ImplicitAtlas.Impl.Full.VA.OpenRestriction.Normal
import ImplicitAtlas.Impl.Full.VA.OpenRestriction.Lifts

/-! Open restriction of a cell-like stratified atlas, Pardon, Definition 6.1.6. -/

noncomputable section
namespace ImplicitAtlas.Full.VA

open OpenRestrict

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 600000

/-- Retain the prescribed underlying atlas, restrict the chart levels, and
pull back the normal orientation systems with the original incidence maps. -/
theorem stratified_atlas_open_restrict : StratifiedAtlasOpenRestrictStatement := by
  intro X X₀ S S₀ _ _ _ _ _ _ _ _ _ _ ι ι₀ _ _ d A f lab₀ P hP j V R φ hu hv
  let B : StratifiedAtlas X₀ S₀ ι₀ d := {
    atlas := GA.Atlas.ofPre P hP
    baseStrata := base R φ hv
    chartLevel := level R φ hv
    chart_lsc := lsc R φ hv
    chart_bd := bd R φ hv
    chart_inv := invariant R φ hv
    agree := OpenRestrict.agree R φ hv hP
    stratified_lifts := lifts R φ hv hP hu
    orientData := orient R φ hv
    normalCompat := compat R φ hv hP
  }
  exact ⟨B, rfl, level_eq R φ hv, base_eq R φ hv, rfl, fun _ => rfl, fun _ => rfl,
    fun _ _ _ _ => HEq.rfl⟩

end ImplicitAtlas.Full.VA
end
