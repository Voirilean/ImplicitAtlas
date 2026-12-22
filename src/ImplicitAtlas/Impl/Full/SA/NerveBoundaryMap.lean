import ImplicitAtlas.Specs.Full.SA.NerveOperators
import ImplicitAtlas.Impl.Full.SA.PullFaces

/-! Pardon A.9.9 and A.9.11, (A.9.9).
At a single partition, even a vertex map collapsing faces gives a chain map.
We evaluate one target coordinate, so the only cancellation needed is the
integer signed image-face identity from PullFaces. -/
noncomputable section
namespace ImplicitAtlas.Full.SA

variable (R : Type) [CommRing R]
  {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {P : Pieces X} {Q : Pieces Y} {p : ℕ}

private theorem nerveCastFaceSign {I : Type} [LinearOrder I] (S : Finset I) (v : I) :
    (faceSign ℤ S v : R) = faceSign R S v := by
  simp [faceSign]

private theorem nervePushCoeff (a : NerveArrow P Q) (S : nerveFaces P p)
    (U : nerveFaces Q p) (r : R) :
    letI := nerveOrder P
    letI := nerveOrder Q
    nerveMap R a p (Finsupp.single S r) U =
      if S.val.image a.vertex = U.val then r * (pullSign a.vertex S.val : R) else 0 := by
  letI := nerveOrder P
  letI := nerveOrder Q
  letI : DecidableEq (nerveFaces Q p) := Classical.typeDecidableEq _
  unfold nerveMap
  rw [Finsupp.linearCombination_single]
  by_cases h : Set.InjOn a.vertex (S.val : Set ↥P.parts)
  · rw [dif_pos h, Finsupp.smul_apply, Finsupp.single_apply]
    have hiff : a.imageFace S h = U ↔ S.val.image a.vertex = U.val := Subtype.ext_iff
    simp only [hiff, smul_eq_mul, mul_ite, mul_zero]
  · have hne : S.val.image a.vertex ≠ U.val := by
      intro he
      apply h
      apply Finset.card_image_iff.mp
      rw [he, U.2.1, S.2.1]
    rw [dif_neg h, if_neg hne, smul_zero, Finsupp.zero_apply]

private theorem nerveBoundaryCoeff (T : nerveFaces Q (p+1)) (U : nerveFaces Q p) (c : ℤ) :
    letI := nerveOrder Q
    nerveBoundary R Q p (Finsupp.single T (c : R)) U =
      ((∑ b ∈ T.val, if T.val.erase b = U.val then c * faceSign ℤ T.val b else 0 : ℤ) : R) := by
  letI := nerveOrder Q
  letI : DecidableEq (nerveFaces Q p) := Classical.typeDecidableEq _
  unfold nerveBoundary
  rw [Finsupp.linearCombination_single, Finset.smul_sum, Finsupp.finset_sum_apply,
    ← Finset.sum_coe_sort T.val (fun b => if T.val.erase b = U.val then
      c * faceSign ℤ T.val b else 0), Int.cast_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finsupp.smul_apply, Finsupp.single_apply]
  have hiff : nerveDelete T b = U ↔ T.val.erase b.val = U.val := Subtype.ext_iff
  simp only [hiff]
  split <;> simp [nerveCastFaceSign]

private theorem nerveMapBoundaryGenerator (a : NerveArrow P Q) (T : nerveFaces P (p+1)) :
    nerveBoundary R Q p (nerveMap R a (p+1) (Finsupp.single T 1)) =
      nerveMap R a p (nerveBoundary R P p (Finsupp.single T 1)) := by
  letI := nerveOrder P
  letI := nerveOrder Q
  apply Finsupp.ext
  intro U
  have hc : U.val.card + 1 = T.val.card := by rw [U.2.1, T.2.1]
  have hr : nerveMap R a p (nerveBoundary R P p (Finsupp.single T 1)) U =
      ((∑ v ∈ T.val, if (T.val.erase v).image a.vertex = U.val then
        faceSign ℤ T.val v * pullSign a.vertex (T.val.erase v) else 0 : ℤ) : R) := by
    unfold nerveBoundary
    rw [Finsupp.linearCombination_single, one_smul, map_sum, Finsupp.finset_sum_apply,
      ← Finset.sum_coe_sort T.val (fun v => if (T.val.erase v).image a.vertex = U.val then
        faceSign ℤ T.val v * pullSign a.vertex (T.val.erase v) else 0), Int.cast_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [nervePushCoeff]
    change (if (T.val.erase v.val).image a.vertex = U.val then
      faceSign R T.val v.val * (pullSign a.vertex (T.val.erase v.val) : R) else 0) = _
    split <;> simp [nerveCastFaceSign]
  rw [hr, pullSign_face a.vertex T.val U.val hc]
  unfold nerveMap
  rw [Finsupp.linearCombination_single, one_smul]
  by_cases h : Set.InjOn a.vertex (T.val : Set ↥P.parts)
  · rw [dif_pos h, if_pos (Finset.card_image_iff.mpr h)]
    exact nerveBoundaryCoeff R (a.imageFace T h) U (pullSign a.vertex T.val)
  · rw [dif_neg h, if_neg (mt Finset.card_image_iff.mp h), map_zero,
      Finsupp.zero_apply, Int.cast_zero]

/-- Pardon A.9.11: the oriented simplicial pushforward for a map of nerves
commutes with boundary over any commutative coefficient ring. -/
theorem nerveMap_boundary (a : NerveArrow P Q) (p : ℕ) (x : NerveGroup R P (p+1)) :
    nerveBoundary R Q p (nerveMap R a (p+1) x) =
      nerveMap R a p (nerveBoundary R P p x) := by
  refine Finsupp.induction_linear (p := fun z => nerveBoundary R Q p (nerveMap R a (p+1) z) =
    nerveMap R a p (nerveBoundary R P p z)) x ?_ ?_ ?_
  · simp
  · intro x y hx hy
    simp only [map_add, hx, hy]
  · intro T r
    have he : Finsupp.single T r = r • Finsupp.single T (1 : R) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [he, map_smul, map_smul, map_smul, map_smul, nerveMapBoundaryGenerator]

end ImplicitAtlas.Full.SA
end
