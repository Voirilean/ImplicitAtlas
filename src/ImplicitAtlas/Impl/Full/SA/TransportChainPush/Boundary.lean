import Mathlib
import ImplicitAtlas.Impl.Full.SA.TransportChainPush.BoundaryKept

/-! Pardon, Definition A.9.11, equation (A.9.9). We check boundary compatibility
of the pushforward with local coefficients at the level of one map of nerves. -/

open CategoryTheory

noncomputable section
namespace ImplicitAtlas.Full.SA

variable (R : Type) [CommRing R] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {P : Pieces X} {Q : Pieces Y} {a : NerveArrow P Q}
  {F : NerveTransport R P} {G : NerveTransport R Q}

/-- Every noncollapsed deletion of a collapsed simplex has the entire image as its vertex set. -/
private theorem deletion_image_of_collapsed (a : NerveArrow P Q) {p : ℕ}
    (S : nerveFaces P (p+1)) (h : ¬ Set.InjOn a.vertex S.val) (v : ↥S.val)
    (hv : Set.InjOn a.vertex (nerveDelete S v).val) :
    letI := nerveOrder Q
    (nerveDelete S v).val.image a.vertex = S.val.image a.vertex := by
  letI := nerveOrder P
  letI := nerveOrder Q
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_image_of_mem _ (Finset.mem_of_mem_erase (a := v.val) ht)
  · rw [Finset.card_image_of_injOn hv, (nerveDelete S v).2.1]
    have hlt : (S.val.image a.vertex).card < S.val.card :=
      lt_of_le_of_ne Finset.card_image_le (mt Finset.card_image_iff.mp h)
    rw [S.2.1] at hlt
    exact Nat.le_of_lt_succ hlt

/-- Pardon A.9.11: pushforward commutes with the boundary on each generator, including
those whose simplex is collapsed by the vertex map. -/
theorem transportPush_boundary (u : TransportMap a F G) (p : ℕ)
    (S : nerveFaces P (p+1)) (x : ↥(F.fiber (transportMin S))) :
    transportPush R u p (transportBoundary R F p (DirectSum.lof R (nerveFaces P (p+1))
        (fun T : nerveFaces P (p+1) => ↥(F.fiber (transportMin T))) S x)) =
      transportBoundary R G p (transportPush R u (p+1) (DirectSum.lof R (nerveFaces P (p+1))
        (fun T : nerveFaces P (p+1) => ↥(F.fiber (transportMin T))) S x)) := by
  letI := nerveOrder P
  letI := nerveOrder Q
  by_cases h : Set.InjOn a.vertex S.val
  · exact transportPush_boundary_of_injOn R u p S x h
  rw [transportPush_collapsed R u (p+1) S x h, map_zero, transportBoundary_lof, map_sum]
  by_cases hex : ∃ v : ↥S.val, Set.InjOn a.vertex (nerveDelete S v).val
  swap
  · push_neg at hex
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [map_smul, transportPush_collapsed R u p _ _ (hex v), smul_zero]
  obtain ⟨w, hw⟩ := hex
  let U := a.imageFace (nerveDelete S w) hw
  have hU : U.val = S.val.image a.vertex := deletion_image_of_collapsed a S h w hw
  obtain ⟨z, hz⟩ := a.face S
  have hz₁ := hz _ (transportMin_mem S)
  have hz₂ : z ∈ closure (transportMin U).val := by
    have hm := transportMin_mem U
    rw [hU] at hm
    obtain ⟨t, ht, e⟩ := Finset.mem_image.mp hm
    rw [← e]
    exact hz t ht
  -- All surviving terms use the same transported generator, even if the minimum changes.
  let c := DirectSum.lof R (nerveFaces Q p) (fun T : nerveFaces Q p =>
    ↥(G.fiber (transportMin T))) U (transportEdge R G (a.vertex (transportMin S))
      (transportMin U) ⟨z, hz₁, hz₂⟩ ((u.app (transportMin S)).hom x))
  have hs := pullSign_face_of_not_injOn a.vertex U.val (by rw [U.2.1, S.2.1]) h
  have hc := congrArg (fun n : ℤ => (n : R) • c) hs
  simp only [Int.cast_zero, zero_smul, Int.cast_sum, Finset.sum_smul] at hc
  refine Eq.trans ?_ hc
  rw [← Finset.sum_coe_sort S.val]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hv : Set.InjOn a.vertex (nerveDelete S v).val
  · have e : (S.val.erase v.val).image a.vertex = U.val :=
      (deletion_image_of_collapsed a S h v hv).trans hU.symm
    have he : a.imageFace (nerveDelete S v) hv = U := Subtype.ext e
    have hzv : z ∈ closure (transportMin (a.imageFace (nerveDelete S v) hv)).val := by
      rw [he]
      exact hz₂
    rw [transportPush_kept R u p _ _ _ hv, if_pos e, Int.cast_mul, faceSign_eq_intCast R,
      transportPushCoefficient_delete R u S x v hv z hz₁ hzv]
    exact congrArg (fun y => (↑(faceSign ℤ S.val v.val) *
      (pullSign a.vertex (S.val.erase v.val) : R)) • y)
      (lof_edge_congr R (G := G) _ U he (a.vertex (transportMin S))
        ((u.app (transportMin S)).hom x) ⟨z, hz₁, hzv⟩ ⟨z, hz₁, hz₂⟩)
  · have hne : (S.val.erase v.val).image a.vertex ≠ U.val := by
      intro e
      apply hv
      apply Finset.card_image_iff.mp
      change ((S.val.erase v.val).image a.vertex).card = (nerveDelete S v).val.card
      rw [e, U.2.1, (nerveDelete S v).2.1]
    rw [map_smul, transportPush_collapsed R u p _ _ hv, smul_zero, if_neg hne,
      Int.cast_zero, zero_smul]

end ImplicitAtlas.Full.SA
end
