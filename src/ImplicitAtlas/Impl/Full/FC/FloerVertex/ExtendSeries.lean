import ImplicitAtlas.Impl.Full.FC.FloerVertex.Matrix

noncomputable section
open scoped Classical
namespace ImplicitAtlas.Full.FC
open FA
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

section Extend
variable {B T G : Type} (i : G → B) (j : G → T)

/-- Restriction to actual translates, followed by extension by
zero outside the image of the subgroup. The witness is unique
when i is injective. -/
def extendReadout (c : T → ℚ) (b : B) : ℚ :=
  if h : ∃ g, i g = b then c (j h.choose) else 0

theorem extendReadout_image (hi : Function.Injective i) (c : T → ℚ) (g : G) :
    extendReadout i j c (i g) = c (j g) := by
  unfold extendReadout
  let h : ∃ g', i g' = i g := ⟨g,rfl⟩
  rw [dif_pos h]
  exact congrArg (c ∘ j) (hi h.choose_spec)

theorem extendReadout_outside (c : T → ℚ) (b : B) (h : b ∉ Set.range i) :
    extendReadout i j c b = 0 := by
  unfold extendReadout
  exact dif_neg h

/-! Finite occupied grades and finite action sublevels are both
preserved by the actual injective reindexing with fixed shifts. -/
theorem extendReadout_finite (hj : Function.Injective j)
    (grB : B → ℤ) (acB : B → ℝ) (grT : T → ℤ) (acT : T → ℝ)
    (g₀ : ℤ) (a₀ : ℝ)
    (hg : ∀ g, grT (j g) = grB (i g) + g₀)
    (ha : ∀ g, acT (j g) = acB (i g) + a₀)
    (c : novikovSubmodule ℚ grT acT) : novikovFinite grB acB (extendReadout i j c.val) := by
  refine ⟨?_,?_⟩
  · apply (c.property.1.image (fun n => n - g₀)).subset
    rintro n ⟨b,hb,rfl⟩
    by_cases h : ∃ g, i g = b
    · let g := h.choose
      have he : i g = b := h.choose_spec
      have hn : c.val (j g) ≠ 0 := by
        simpa only [extendReadout,dif_pos h] using hb
      refine ⟨grT (j g),⟨j g,hn,rfl⟩,?_⟩
      simp [hg,he]
    · exact False.elim (hb (dif_neg h))
  · intro M
    let S : Set T := {t | c.val t ≠ 0 ∧ acT t < M + a₀}
    have hS : S.Finite := c.property.2 (M + a₀)
    apply ((hS.preimage (hj.injOn : Set.InjOn j (j ⁻¹' S))).image i).subset
    intro b hb
    by_cases h : ∃ g, i g = b
    · let g := h.choose
      have he : i g = b := h.choose_spec
      have hn : c.val (j g) ≠ 0 := by
        simpa only [extendReadout,dif_pos h] using hb.1
      refine ⟨g,⟨hn,?_⟩,he⟩
      rw [ha,he]
      linarith [hb.2]
    · exact False.elim (hb.1 (dif_neg h))

end Extend
end ImplicitAtlas.Full.FC
end
