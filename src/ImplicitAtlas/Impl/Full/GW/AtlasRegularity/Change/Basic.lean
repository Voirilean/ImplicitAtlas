import ImplicitAtlas.Specs.Full.GW.AtlasRegularityStages
import ImplicitAtlas.Impl.Full.GW.VerticalCover.Main
import ImplicitAtlas.Impl.Full.GW.VerticalModel.Main
import ImplicitAtlas.Impl.Full.GW.VerticalCoords.Main
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Iso.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Basic

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Basic

open ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages

theorem proved : Change := by
  intro E X _ _ _ _ M atlas J β D g n hD hatlas Idx _ data hCons
  intro A a b hab k p k' p' M₁ N f h
  obtain ⟨M₂, h', hh'⟩ :=
    Iso.Basic.proved M atlas J β D g n hD hatlas Idx data A a b hab k' p' N h
  obtain ⟨k₁, hk₁⟩ := hCons A a 2 (by norm_num) 1
  let k₀ : ℕ := max (max (k + 2) (k' + 2)) (max 6 k₁)
  have hk₀_six : 6 ≤ k₀ := le_trans (le_max_left 6 k₁) (le_max_right _ _)
  have hk₀_k1 : k₁ ≤ k₀ := le_trans (le_max_right 6 k₁) (le_max_right _ _)
  have hk_le : max (k + 2) 6 ≤ k₀ :=
    max_le (le_trans (le_max_left _ _) (le_max_left _ _)) hk₀_six
  have hk'_le : max (k' + 2) 6 ≤ k₀ :=
    max_le (le_trans (le_max_right _ _) (le_max_left _ _)) hk₀_six
  obtain ⟨H, _⟩ := exists_cover a.val
  have hord : ImplicitAtlas.Full.EL.evaluationOrder k₀ 1 2 := by
    refine ⟨by norm_num, ?_⟩
    have h6 : (6 : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast hk₀_six
    rw [Nat.cast_one]
    linarith
  obtain ⟨M₀, _⟩ := exists_model a.val H k₀ 2 hord
  obtain ⟨c₀, O₀, hO₀, h0O₀, hexp₀⟩ := exists_coordinates M₀
  have hprep : Prepared a.val k₀ 2 := ⟨M₀, c₀, O₀, hO₀, h0O₀, hexp₀⟩
  obtain ⟨M_hi, b_hi, _⟩ := hk₁ k₀ hk₀_k1 hprep
  have hup₁ := Up.Basic.proved M atlas J β D g n hD hatlas Idx data hCons A a k p k₀ hk_le M₁ M_hi f b_hi
  have hdn₁ := Down.Basic.proved M atlas J β D g n hD hatlas Idx data hCons A a k p k₀ hk_le M₁ M_hi f b_hi
  have hup₂ := Up.Basic.proved M atlas J β D g n hD hatlas Idx data hCons A a k' p' k₀ hk'_le M₂ M_hi h' b_hi
  have hdn₂ := Down.Basic.proved M atlas J β D g n hD hatlas Idx data hCons A a k' p' k₀ hk'_le M₂ M_hi h' b_hi
  exact ⟨fun hf => hh'.mp (hdn₂ (hup₁ hf)), fun hh => hdn₁ (hup₂ (hh'.mpr hh))⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Basic
