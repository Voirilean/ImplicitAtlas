import ImplicitAtlas.Specs.Full.SA.RigidPullbackData
import ImplicitAtlas.Impl.Full.SA.PullFaces

/-! Integer orientation signs for rigid Čech pullback
(Pardon, footnote 42 on p. 119 and Definition A.9.4 on p. 131).
We compare orientations only on simplices that survive both pullbacks.
-/
noncomputable section
namespace ImplicitAtlas.Full.SA

variable {I J L : Type} [LinearOrder I] [LinearOrder J] [LinearOrder L]

/-- The identity has no inversions. -/
theorem pullSign_identity (S : Finset I) : pullSign id S = 1 := by
  have h : inversions id S = 0 := by
    unfold inversions
    apply Finset.card_eq_zero.mpr
    apply Finset.filter_eq_empty_iff.mpr
    intro p _ hp
    exact hp.1.not_lt hp.2
  rw [pullSign, h, pow_zero]

/-- On a non-collapsed simplex, the two successive comparisons of increasing
orientations agree with the comparison for the composite. -/
theorem pullSign_composite (a : I → J) (b : J → L) (S : Finset I)
    (h : Set.InjOn (b ∘ a) (S : Set I)) :
    pullSign (b ∘ a) S = pullSign a S * pullSign b (S.image a) := by
  induction S using Finset.induction_on with
  | empty => simp [pullSign, inversions]
  | @insert x T hx ih =>
    have hxS : x ∈ insert x T := Finset.mem_insert_self x T
    have ha : Set.InjOn a (↑(insert x T : Finset I) : Set I) :=
      fun _ hy _ hz he => h hy hz (congrArg b he)
    have hb : Set.InjOn b (↑((insert x T).image a) : Set J) := by
      intro y hy z hz he
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hz
      exact congrArg a (h hu hv he)
    have hi := ih (h.mono (fun _ ht => Finset.mem_insert_of_mem ht))
    have hxA := Finset.mem_image_of_mem a hxS
    have f := faceSign_mul_pullSign_erase_of_injOn (b ∘ a) h hxS
    have g := faceSign_mul_pullSign_erase_of_injOn a ha hxS
    have k := faceSign_mul_pullSign_erase_of_injOn b hb hxA
    rw [← image_erase_of_injOn a ha hxS] at k
    rw [Finset.erase_insert hx] at f g k
    rw [Finset.image_image] at k
    -- Delete x, its image, and its final image. Only the last face
    -- sign needs to be cancelled, and it is a unit over the integers.
    apply mul_right_cancel₀ (show faceSign ℤ ((insert x T).image (b ∘ a))
        ((b ∘ a) x) ≠ 0 by unfold faceSign; exact pow_ne_zero _ (by norm_num))
    rw [← f, hi, ← mul_assoc, g, mul_assoc, k, mul_assoc, Function.comp_apply]

end ImplicitAtlas.Full.SA
end
