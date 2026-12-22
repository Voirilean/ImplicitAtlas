import Mathlib
import ImplicitAtlas.Specs.Full.SA.TransportChainPushDef
import ImplicitAtlas.Impl.Full.SA.PullFaces

/-!
# Pardon Def. A.9.11 · the pushforward of chains: kept/collapsed faces and the injective boundary

Pardon, arXiv:1309.2370v6, Def. A.9.11 (with the sign conventions of (A.9.9)).
For a transport map `u` along a nerve arrow `a`, the pushforward `transportPush R u p` of
`TransportChainPushDef` acts on a generator `(S, x)`:

* `transportPush_kept`: if `a.vertex` is injective on the vertices of the face `S`, it sends
  `r • (S, x)` to `(r * pullSign a.vertex S) • (a.imageFace S h, transportPushCoefficient R u S h x)`;
* `transportPush_collapsed`: otherwise it sends the generator to `0`.

The remaining statements are the auxiliary facts for the boundary formula on an injective face:
the image face of a face is the face of the image face (`imageFace_delete`), the coefficient pushed
along a deleted face is the coefficient pushed along the edge from `a.vertex (transportMin S)`
(`transportPushCoefficient_delete`, from the naturality of `u` and the triangle rule of `G`), and
finally `transportPush_boundary_of_injOn`, the equation `∂ ∘ push = push ∘ ∂` on a generator `(S, x)`
with `a.vertex` injective on `S`, using the sign identity `pullSign_face_of_injOn` of `PullFaces`.
-/

open CategoryTheory

noncomputable section
namespace ImplicitAtlas.Full.SA

variable (R : Type) [CommRing R] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {P : Pieces X} {Q : Pieces Y}

/-! ### Image faces -/

/-- The image of a vertex of the face is a vertex of the image face. -/
theorem imageFace_mem (a : NerveArrow P Q) {p : ℕ} (S : nerveFaces P p)
    (h : Set.InjOn a.vertex S.val) (v : ↥S.val) :
    a.vertex v.val ∈ (a.imageFace S h).val := by
  letI := nerveOrder Q
  exact Finset.mem_image_of_mem _ v.2

/-- On an injective face, deleting a vertex commutes with taking the image face. -/
theorem imageFace_delete (a : NerveArrow P Q) {p : ℕ} (S : nerveFaces P (p+1))
    (h : Set.InjOn a.vertex S.val) (v : ↥S.val)
    (hv : Set.InjOn a.vertex (nerveDelete S v).val) :
    a.imageFace (nerveDelete S v) hv =
      nerveDelete (a.imageFace S h) ⟨a.vertex v.val, imageFace_mem a S h v⟩ := by
  letI := nerveOrder P
  letI := nerveOrder Q
  apply Subtype.ext
  exact image_erase_of_injOn a.vertex h v.2

/-- A face of an injective face is injective. -/
theorem injOn_nerveDelete (a : NerveArrow P Q) {p : ℕ} (S : nerveFaces P (p+1))
    (h : Set.InjOn a.vertex S.val) (v : ↥S.val) :
    Set.InjOn a.vertex (nerveDelete S v).val := by
  letI := nerveOrder P
  exact h.mono fun _ ht => Finset.mem_of_mem_erase (a := v.val) ht

/-! ### The pushforward on generators -/

variable {a : NerveArrow P Q} {F : NerveTransport R P} {G : NerveTransport R Q}

/-- The pushforward of a generator over a non-collapsed face. -/
theorem transportPush_lof (u : TransportMap a F G) (p : ℕ) (S : nerveFaces P p)
    (x : ↥(F.fiber (transportMin S))) (h : Set.InjOn a.vertex S.val) :
    letI := nerveOrder P
    letI := nerveOrder Q
    transportPush R u p (DirectSum.lof R (nerveFaces P p)
        (fun T : nerveFaces P p => ↥(F.fiber (transportMin T))) S x) =
      (pullSign a.vertex S.val : R) • DirectSum.lof R (nerveFaces Q p)
        (fun T : nerveFaces Q p => ↥(G.fiber (transportMin T))) (a.imageFace S h)
        (transportPushCoefficient R u S h x) := by
  letI := nerveOrder P
  letI := nerveOrder Q
  simp only [transportPush, DirectSum.toModule_lof, dif_pos h, LinearMap.smul_apply,
    LinearMap.comp_apply]

/-- (A.9.11) Coordinate formula for the pushforward on a non-degenerate face. -/
theorem transportPush_kept (u : TransportMap a F G) (p : ℕ) (r : R) (S : nerveFaces P p)
    (x : ↥(F.fiber (transportMin S))) (h : Set.InjOn a.vertex S.val) :
    letI := nerveOrder P
    letI := nerveOrder Q
    transportPush R u p (r • DirectSum.lof R (nerveFaces P p)
        (fun T : nerveFaces P p => ↥(F.fiber (transportMin T))) S x) =
      (r * (pullSign a.vertex S.val : R)) • DirectSum.lof R (nerveFaces Q p)
        (fun T : nerveFaces Q p => ↥(G.fiber (transportMin T))) (a.imageFace S h)
        (transportPushCoefficient R u S h x) := by
  letI := nerveOrder P
  letI := nerveOrder Q
  rw [map_smul, transportPush_lof R u p S x h, smul_smul]

/-- (A.9.11) The pushforward sends a generator over a collapsed face to zero. -/
theorem transportPush_collapsed (u : TransportMap a F G) (p : ℕ) (S : nerveFaces P p)
    (x : ↥(F.fiber (transportMin S))) (h : ¬ Set.InjOn a.vertex S.val) :
    transportPush R u p (DirectSum.lof R (nerveFaces P p)
      (fun T : nerveFaces P p => ↥(F.fiber (transportMin T))) S x) = 0 := by
  simp only [transportPush, DirectSum.toModule_lof, dif_neg h, LinearMap.zero_apply]

/-! ### The coefficient along a deleted face -/

/-- The coefficient pushed forward along a deleted face is the coefficient obtained by transporting
`u` at the minimal vertex of `S` along the edge to the minimal vertex of the image of the deleted
face: naturality of `u` followed by the triangle rule of `G` (all the vertices involved share the
common point of `a.vertex (S)`). -/
theorem transportPushCoefficient_delete (u : TransportMap a F G) {p : ℕ}
    (S : nerveFaces P (p+1)) (x : ↥(F.fiber (transportMin S))) (v : ↥S.val)
    (hv : Set.InjOn a.vertex (nerveDelete S v).val) (y : Y)
    (hy1 : y ∈ closure (a.vertex (transportMin S)).val)
    (hy2 : y ∈ closure (transportMin (a.imageFace (nerveDelete S v) hv)).val) :
    transportPushCoefficient R u (nerveDelete S v) hv (transportFaceEdge R F S v x) =
      transportEdge R G (a.vertex (transportMin S))
        (transportMin (a.imageFace (nerveDelete S v) hv)) ⟨y, hy1, hy2⟩
        ((u.app (transportMin S)).hom x) := by
  letI := nerveOrder P
  letI := nerveOrder Q
  obtain ⟨z, hz⟩ := a.face S
  have hw1 : transportMin S ∈ S.val := transportMin_mem S
  have hw2 : transportMin (nerveDelete S v) ∈ S.val := transportMin_delete_mem S v
  have hzm : z ∈ closure (transportMin (a.imageFace (nerveDelete S v) hv)).val := by
    obtain ⟨t, ht, e⟩ := Finset.mem_image.mp
      (transportMin_mem (a.imageFace (nerveDelete S v) hv) :
        _ ∈ Finset.image a.vertex (nerveDelete S v).val)
    rw [← e]
    exact hz t (Finset.mem_of_mem_erase (a := v.val) ht)
  have hk : (closure (transportMin S).val ∩
      closure (transportMin (nerveDelete S v)).val).Nonempty := by
    obtain ⟨x0, hx0⟩ := S.2.2
    exact ⟨x0, hx0 _ hw1, hx0 _ hw2⟩
  have hl : (closure (a.vertex (transportMin S)).val ∩
      closure (a.vertex (transportMin (nerveDelete S v))).val).Nonempty :=
    ⟨z, hz _ hw1, hz _ hw2⟩
  have hnat := u.naturality (transportMin S) (transportMin (nerveDelete S v)) hk hl
  have e1 : (u.app (transportMin (nerveDelete S v))).hom (transportFaceEdge R F S v x) =
      transportEdge R G (a.vertex (transportMin S)) (a.vertex (transportMin (nerveDelete S v)))
        hl ((u.app (transportMin S)).hom x) := by
    have h2 := congrArg ModuleCat.Hom.hom hnat
    rw [ModuleCat.hom_comp, ModuleCat.hom_comp] at h2
    exact LinearMap.congr_fun h2 x
  have key := transportEdge_triangle R G (a.vertex (transportMin S))
    (a.vertex (transportMin (nerveDelete S v)))
    (transportMin (a.imageFace (nerveDelete S v) hv)) z (hz _ hw1) (hz _ hw2) hzm
    ((u.app (transportMin S)).hom x)
  simp only [transportPushCoefficient, LinearMap.comp_apply]
  rw [e1]
  exact key.symm

/-- Two generators over equal faces whose coefficients are obtained from the same element by a
transport to the minimal vertex of the face coincide. -/
theorem lof_edge_congr {p : ℕ} (T₁ T₂ : nerveFaces Q p) (e : T₁ = T₂) (w : ↥Q.parts)
    (c : ↥(G.fiber w)) (h₁ : (closure w.val ∩ closure (transportMin T₁).val).Nonempty)
    (h₂ : (closure w.val ∩ closure (transportMin T₂).val).Nonempty) :
    DirectSum.lof R (nerveFaces Q p) (fun T : nerveFaces Q p => ↥(G.fiber (transportMin T)))
        T₁ (transportEdge R G w (transportMin T₁) h₁ c) =
      DirectSum.lof R (nerveFaces Q p) (fun T : nerveFaces Q p => ↥(G.fiber (transportMin T)))
        T₂ (transportEdge R G w (transportMin T₂) h₂ c) := by
  subst e
  rfl

/-- The generator over the image of a deleted face is the deletion of the generator over the image
face, with the pushed coefficient. This is the key compatibility between the pushforward and the
face maps (Pardon (A.9.9)). -/
theorem transportPushCoefficient_faceEdge (u : TransportMap a F G) {p : ℕ}
    (S : nerveFaces P (p+1)) (x : ↥(F.fiber (transportMin S))) (h : Set.InjOn a.vertex S.val)
    (v : ↥S.val) (hv : Set.InjOn a.vertex (nerveDelete S v).val) :
    DirectSum.lof R (nerveFaces Q p) (fun T : nerveFaces Q p => ↥(G.fiber (transportMin T)))
        (a.imageFace (nerveDelete S v) hv)
        (transportPushCoefficient R u (nerveDelete S v) hv (transportFaceEdge R F S v x)) =
      DirectSum.lof R (nerveFaces Q p) (fun T : nerveFaces Q p => ↥(G.fiber (transportMin T)))
        (nerveDelete (a.imageFace S h) ⟨a.vertex v.val, imageFace_mem a S h v⟩)
        (transportFaceEdge R G (a.imageFace S h) ⟨a.vertex v.val, imageFace_mem a S h v⟩
          (transportPushCoefficient R u S h x)) := by
  letI := nerveOrder P
  letI := nerveOrder Q
  obtain ⟨z, hz⟩ := a.face S
  have hw1 : transportMin S ∈ S.val := transportMin_mem S
  -- the common point `z` lies in the closure of every vertex of the image face
  have hzI : ∀ q ∈ (a.imageFace S h).val, z ∈ closure q.val := by
    intro q hq
    obtain ⟨t, ht, e⟩ := Finset.mem_image.mp (hq : q ∈ Finset.image a.vertex S.val)
    rw [← e]
    exact hz t ht
  set b : ↥(a.imageFace S h).val := ⟨a.vertex v.val, imageFace_mem a S h v⟩ with hb
  have hT : a.imageFace (nerveDelete S v) hv = nerveDelete (a.imageFace S h) b :=
    imageFace_delete a S h v hv
  have hz1 : z ∈ closure (a.vertex (transportMin S)).val := hz _ hw1
  have hzT₁ : z ∈ closure (transportMin (a.imageFace (nerveDelete S v) hv)).val := by
    rw [hT]
    exact hzI _ (Finset.mem_of_mem_erase (a := b.val)
      (transportMin_mem (nerveDelete (a.imageFace S h) b)))
  have hzT₂ : z ∈ closure (transportMin (nerveDelete (a.imageFace S h) b)).val :=
    hzI _ (Finset.mem_of_mem_erase (a := b.val)
      (transportMin_mem (nerveDelete (a.imageFace S h) b)))
  have hzIF : z ∈ closure (transportMin (a.imageFace S h)).val :=
    hzI _ (transportMin_mem _)
  -- the left coefficient
  rw [transportPushCoefficient_delete R u S x v hv z hz1 hzT₁]
  -- the right coefficient: transport along `a.vertex (min S) → min IF → min (IF \ b)`
  have hc : transportFaceEdge R G (a.imageFace S h) b (transportPushCoefficient R u S h x) =
      transportEdge R G (a.vertex (transportMin S))
        (transportMin (nerveDelete (a.imageFace S h) b)) ⟨z, hz1, hzT₂⟩
        ((u.app (transportMin S)).hom x) := by
    rw [transportFaceEdge_eq R G (a.imageFace S h) b z hzIF hzT₂]
    simp only [transportPushCoefficient, LinearMap.comp_apply]
    exact (transportEdge_triangle R G (a.vertex (transportMin S))
      (transportMin (a.imageFace S h)) (transportMin (nerveDelete (a.imageFace S h) b)) z hz1
      hzIF hzT₂ ((u.app (transportMin S)).hom x)).symm
  rw [hc]
  exact lof_edge_congr R (G := G) (a.imageFace (nerveDelete S v) hv)
    (nerveDelete (a.imageFace S h) b) hT (a.vertex (transportMin S))
    ((u.app (transportMin S)).hom x) _ _

/-! ### The boundary on an injective face -/

/-- The sign `(-1)^{#{b ∈ T | b < a}}` with values in `R` is the image of the integral sign. -/
theorem faceSign_eq_intCast {I : Type} [LinearOrder I] (T : Finset I) (a : I) :
    faceSign R T a = ((faceSign ℤ T a : ℤ) : R) := by
  simp [faceSign]

/-- (A.9.11, A.9.9) The pushforward commutes with the boundary on a generator `(S, x)` such that
`a.vertex` is injective on the vertices of `S`: the faces of `S` are all injective, the deleted face
`S ∖ v` goes to the face `a.imageFace S ∖ a.vertex v` (`imageFace_delete`) with the coefficient
`transportPushCoefficient_faceEdge`, and the signs agree by `pullSign_face_of_injOn`
(`faceSign_mul_pullSign_erase_of_injOn`). -/
theorem transportPush_boundary_of_injOn (u : TransportMap a F G) (p : ℕ)
    (S : nerveFaces P (p+1)) (x : ↥(F.fiber (transportMin S))) (h : Set.InjOn a.vertex S.val) :
    transportPush R u p (transportBoundary R F p (DirectSum.lof R (nerveFaces P (p+1))
        (fun T : nerveFaces P (p+1) => ↥(F.fiber (transportMin T))) S x)) =
      transportBoundary R G p (transportPush R u (p+1) (DirectSum.lof R (nerveFaces P (p+1))
        (fun T : nerveFaces P (p+1) => ↥(F.fiber (transportMin T))) S x)) := by
  letI := nerveOrder P
  letI := nerveOrder Q
  -- reindexing of the vertices of `S` by the vertices of the image face
  let f : ↥S.val → ↥(a.imageFace S h).val := fun v => ⟨a.vertex v.val, imageFace_mem a S h v⟩
  have hf : Function.Bijective f := by
    constructor
    · intro v w hvw
      exact Subtype.ext (h v.2 w.2 (congrArg Subtype.val hvw))
    · rintro ⟨b, hb⟩
      obtain ⟨t, ht, e⟩ := Finset.mem_image.mp (hb : b ∈ Finset.image a.vertex S.val)
      exact ⟨⟨t, ht⟩, Subtype.ext e⟩
  rw [transportBoundary_lof, map_sum, transportPush_lof R u (p+1) S x h, map_smul,
    transportBoundary_lof, Finset.smul_sum, ← Function.Bijective.sum_comp hf]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [map_smul, transportPush_lof R u p (nerveDelete S v) _ (injOn_nerveDelete a S h v),
    transportPushCoefficient_faceEdge R u S x h v (injOn_nerveDelete a S h v), smul_smul,
    smul_smul]
  have hsign := congrArg (Int.cast : ℤ → R)
    (faceSign_mul_pullSign_erase_of_injOn a.vertex h v.2)
  simp only [Int.cast_mul] at hsign
  congr 1
  rw [faceSign_eq_intCast R, faceSign_eq_intCast R]
  exact hsign

end ImplicitAtlas.Full.SA
end
