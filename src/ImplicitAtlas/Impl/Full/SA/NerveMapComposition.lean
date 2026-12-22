import ImplicitAtlas.Specs.Full.SA.NerveOperators
import ImplicitAtlas.Impl.Full.SA.PullOrientationComp

/-! The covariant maps on the summands of Pardon (A.9.9), pp. 132–133.
A vertex order fixes the basis orientation. Degenerate images have zero coefficient. -/

noncomputable section
namespace ImplicitAtlas.Full.SA

variable (R : Type) [CommRing R]
  {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {P : Pieces X} {Q : Pieces Y} {U : Pieces Z} {p : ℕ}

theorem nerveMap_kept (a : NerveArrow P Q) (S : nerveFaces P p) (r : R)
    (h : Set.InjOn a.vertex S.val) :
    letI := nerveOrder P
    letI := nerveOrder Q
    nerveMap R a p (Finsupp.single S r) =
      Finsupp.single (a.imageFace S h) (r * (pullSign a.vertex S.val : R)) := by
  classical
  simp only [nerveMap, Finsupp.linearCombination_single, dif_pos h,
    Finsupp.smul_single, smul_eq_mul]

theorem nerveMap_collapsed (a : NerveArrow P Q) (S : nerveFaces P p) (r : R)
    (h : ¬ Set.InjOn a.vertex S.val) :
    nerveMap R a p (Finsupp.single S r) = 0 := by
  classical
  simp only [nerveMap, Finsupp.linearCombination_single, dif_neg h, smul_zero]

theorem nerveMap_id (P : Pieces X) (p : ℕ) :
    nerveMap R (NerveArrow.identity P) p = LinearMap.id := by
  letI := nerveOrder P
  apply Finsupp.lhom_ext
  intro S r
  have h : Set.InjOn (NerveArrow.identity P).vertex S.val := fun _ _ _ _ e => e
  have e : (NerveArrow.identity P).imageFace S h = S := Subtype.ext Finset.image_id
  rw [nerveMap_kept R _ S r h, e, LinearMap.id_apply]
  change Finsupp.single S (r * (pullSign id S.val : R)) = _
  rw [pullSign_identity, Int.cast_one, mul_one]

/-- A composite survives precisely when each step preserves simplex dimension. -/
theorem nerveMap_comp (a : NerveArrow P Q) (b : NerveArrow Q U) (p : ℕ) :
    nerveMap R (a.comp b) p = (nerveMap R b p).comp (nerveMap R a p) := by
  letI := nerveOrder P
  letI := nerveOrder Q
  letI := nerveOrder U
  apply Finsupp.lhom_ext
  intro S r
  rw [LinearMap.comp_apply]
  by_cases ha : Set.InjOn a.vertex S.val
  · rw [nerveMap_kept R a S r ha]
    by_cases hb : Set.InjOn b.vertex (a.imageFace S ha).val
    · have hc : Set.InjOn (a.comp b).vertex S.val :=
        hb.comp ha fun _ hx => Finset.mem_image_of_mem _ hx
      have e : b.imageFace (a.imageFace S ha) hb = (a.comp b).imageFace S hc := by
        apply Subtype.ext
        exact Finset.image_image
      rw [nerveMap_kept R b _ _ hb, nerveMap_kept R _ _ _ hc, e]
      have hs : pullSign (a.comp b).vertex S.val =
          pullSign a.vertex S.val * pullSign b.vertex (a.imageFace S ha).val :=
        pullSign_composite a.vertex b.vertex S.val hc
      rw [hs, Int.cast_mul, mul_assoc]
    · have hc : ¬ Set.InjOn (a.comp b).vertex S.val := by
        intro h
        apply hb
        intro x hx y hy e
        change x ∈ S.val.image a.vertex at hx
        change y ∈ S.val.image a.vertex at hy
        obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
        exact congrArg a.vertex (h hu hv e)
      rw [nerveMap_collapsed R b _ _ hb, nerveMap_collapsed R _ _ _ hc]
  · have hc : ¬ Set.InjOn (a.comp b).vertex S.val :=
      fun h => ha fun _ hx _ hy e => h hx hy (congrArg b.vertex e)
    rw [nerveMap_collapsed R a S r ha, map_zero, nerveMap_collapsed R _ _ _ hc]

private theorem sign_eq_on {I J : Type} [LinearOrder I] [LinearOrder J]
    {f g : I → J} {S : Finset I} (h : Set.EqOn f g S) :
    pullSign f S = pullSign g S := by
  unfold pullSign inversions
  congr 2
  apply Finset.filter_congr
  intro pair hp
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp hp
  rw [h hx, h hy]

/-- Empty pieces of a partition are never in a generator of the nerve. -/
theorem nerveMap_congr (a b : NerveArrow P Q) (h : a.Agree b) (p : ℕ) :
    nerveMap R a p = nerveMap R b p := by
  letI := nerveOrder P
  letI := nerveOrder Q
  apply Finsupp.lhom_ext
  intro S r
  have he : Set.EqOn a.vertex b.vertex S.val :=
    fun v hv => h v (NerveArrow.actual_vertex S v hv)
  by_cases ha : Set.InjOn a.vertex S.val
  · have hb := ha.congr he
    have e : a.imageFace S ha = b.imageFace S hb := Subtype.ext (Finset.image_congr he)
    rw [nerveMap_kept R a S r ha, nerveMap_kept R b S r hb, e, sign_eq_on he]
  · have hb : ¬ Set.InjOn b.vertex S.val := fun h' => ha (h'.congr he.symm)
    rw [nerveMap_collapsed R a S r ha, nerveMap_collapsed R b S r hb]

end ImplicitAtlas.Full.SA
end
