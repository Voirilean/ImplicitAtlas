import Mathlib
import ImplicitAtlas.Impl.Full.SA.PullSigns

/-!
# Summing the Čech signs along the image faces (Pardon A.4 footnote 42, Def. A.9.4)

Pardon, arXiv:1309.2370v6, p. 119 (footnote 42) and pp. 130–131 (Definition A.9.4, formulas
(A.9.1)–(A.9.2)).  For a map `g : I → J` of linearly ordered index sets, a finite set `T ⊆ I` and a
finite set `U ⊆ J` with `|U| + 1 = |T|`, the faces of `T` which land on `U` are the `T ∖ {a}` with
`g (T ∖ {a}) = U`.  We prove the identity

`∑_{a ∈ T, g(T∖a) = U} faceSign T a · pullSign g (T∖a)`
`  = [g injective on T] · ∑_{b ∈ g(T), g(T)∖b = U} pullSign g T · faceSign g(T) b`

(`pullSign_face`).  Here `U` need *not* be contained in `g(T)`; `g` is arbitrary (no monotonicity,
no global injectivity), the index types may be infinite, and the signs are integers (no
invertibility of `2`).

* If `g` is injective on `T`, deleting `a` commutes with taking images, the sum is reindexed by
  `b = g a`, and the two signs agree termwise (`faceSign_mul_pullSign_erase_of_injOn`, a
  consequence of `pullSign_erase`).
* If `g` is not injective on `T`, a contributing face must keep `g` injective on `T ∖ {a}`
  (because `|U| = |T| - 1`), hence the collision of `g` on `T` is a single pair `{a, b}`, exactly
  these two faces contribute, and they cancel by `pullSign_pair`
  (`pullSign_face_of_not_injOn`).
-/

open CategoryTheory

noncomputable section
namespace ImplicitAtlas.Full.SA

variable {I J : Type} [LinearOrder I] [LinearOrder J]

/-- On a set where `g` is injective, deleting a point commutes with taking images. -/
theorem image_erase_of_injOn (g : I → J) {T : Finset I} (hg : Set.InjOn g (T : Set I))
    {a : I} (ha : a ∈ T) :
    (T.erase a).image g = (T.image g).erase (g a) := by
  ext y
  simp only [Finset.mem_image, Finset.mem_erase]
  constructor
  · rintro ⟨x, ⟨hxa, hx⟩, rfl⟩
    exact ⟨fun h => hxa (hg hx ha h), x, hx, rfl⟩
  · rintro ⟨hy, x, hx, rfl⟩
    exact ⟨x, ⟨fun h => hy (congrArg g h), hx⟩, rfl⟩

/-- If another element `b ∈ T` has the same image as `a`, deleting `a` does not change the image
of `T`. -/
theorem image_erase_eq_image_of_collision (g : I → J) {T : Finset I} {a b : I} (hb : b ∈ T)
    (hba : b ≠ a) (he : g b = g a) :
    (T.erase a).image g = T.image g := by
  ext y
  simp only [Finset.mem_image, Finset.mem_erase]
  constructor
  · rintro ⟨x, ⟨_, hx⟩, rfl⟩
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    by_cases hxa : x = a
    · exact ⟨b, ⟨hba, hb⟩, he.trans (congrArg g hxa.symm)⟩
    · exact ⟨x, ⟨hxa, hx⟩, rfl⟩

/-- **The two colliding faces cancel**, without ordering `a` and `b`. -/
theorem pullSign_pair_sum (g : I → J) {T : Finset I} {a b : I} (ha : a ∈ T) (hb : b ∈ T)
    (hne : a ≠ b) (he : g a = g b) (hu : ∀ x ∈ T, x ≠ a → x ≠ b → g x ≠ g a) :
    faceSign ℤ T a * pullSign g (T.erase a) + faceSign ℤ T b * pullSign g (T.erase b) = 0 := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact pullSign_pair g ha hb h he hu
  · rw [add_comm]
    refine pullSign_pair g hb ha h he.symm fun x hx h1 h2 => ?_
    rw [← he]
    exact hu x hx h2 h1

/-- **Termwise sign identity when `g` is injective on `T`.**  The signed face of `T` deleting `a`
equals the sign of `T` times the sign of the face of `g(T)` deleting `g a`. -/
theorem faceSign_mul_pullSign_erase_of_injOn (g : I → J) {T : Finset I}
    (hg : Set.InjOn g (T : Set I)) {a : I} (ha : a ∈ T) :
    faceSign ℤ T a * pullSign g (T.erase a) =
      pullSign g T * faceSign ℤ (T.image g) (g a) := by
  have hu : ∀ x ∈ T, x ≠ a → g x ≠ g a := fun x hx hxa h => hxa (hg hx ha h)
  have hfil : (T.image g).filter (fun y => y < g a) =
      (T.filter (fun x => g x < g a)).image g := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hlt⟩
      exact ⟨x, ⟨hx, hlt⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hlt⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, hlt⟩
  have hcard : ((T.image g).filter (fun y => y < g a)).card =
      (T.filter (fun x => g x < g a)).card := by
    rw [hfil]
    exact Finset.card_image_of_injOn
      (Set.InjOn.mono (fun x hx => (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).1) hg)
  have hP := pullSign_erase g ha hu
  have hsq : ((-1 : ℤ) ^ (T.filter (fun x => g x < g a)).card) *
      ((-1 : ℤ) ^ (T.filter (fun x => g x < g a)).card) = 1 := by
    rcases neg_one_pow_eq_or ℤ (T.filter (fun x => g x < g a)).card with h | h <;>
      rw [h] <;> norm_num
  have hF : faceSign ℤ (T.image g) (g a) = (-1 : ℤ) ^ (T.filter (fun x => g x < g a)).card := by
    unfold faceSign
    rw [hcard]
  rw [hP, hF]
  linear_combination (-(faceSign ℤ T a * pullSign g (T.erase a))) * hsq

/-- **Injective case of the face-sum identity.** -/
theorem pullSign_face_of_injOn (g : I → J) {T : Finset I} (U : Finset J)
    (hg : Set.InjOn g (T : Set I)) :
    (∑ a ∈ T, if (T.erase a).image g = U then
      faceSign ℤ T a * pullSign g (T.erase a) else 0) =
    ∑ b ∈ T.image g, if (T.image g).erase b = U then
      pullSign g T * faceSign ℤ (T.image g) b else 0 := by
  rw [Finset.sum_image hg]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [image_erase_of_injOn g hg ha, faceSign_mul_pullSign_erase_of_injOn g hg ha]

/-- **Collision case of the face-sum identity.**  If `g` is not injective on `T` and
`|U| + 1 = |T|`, the faces of `T` over `U` cancel in pairs (there are none, or exactly two). -/
theorem pullSign_face_of_not_injOn (g : I → J) {T : Finset I} (U : Finset J)
    (hcard : U.card + 1 = T.card) (hg : ¬ Set.InjOn g (T : Set I)) :
    (∑ a ∈ T, if (T.erase a).image g = U then
      faceSign ℤ T a * pullSign g (T.erase a) else 0) = 0 := by
  by_cases hex : ∃ a ∈ T, (T.erase a).image g = U
  swap
  · push_neg at hex
    exact Finset.sum_eq_zero fun a ha => if_neg (hex a ha)
  obtain ⟨a, ha, hU⟩ := hex
  -- a contributing face keeps `g` injective
  have hinjE : ∀ c ∈ T, (T.erase c).image g = U →
      Set.InjOn g ((T.erase c : Finset I) : Set I) := by
    intro c hc hcU
    apply Finset.card_image_iff.mp
    rw [hcU, Finset.card_erase_of_mem hc]
    omega
  have hinjA := hinjE a ha hU
  -- the collision of `g` on `T` is a pair `{a, b}`
  obtain ⟨b, hb, hba, hbe⟩ : ∃ b ∈ T, b ≠ a ∧ g b = g a := by
    unfold Set.InjOn at hg
    push_neg at hg
    obtain ⟨x, hx, y, hy, hxy, hne⟩ := hg
    by_cases hxa : x = a
    · exact ⟨y, hy, fun h => hne (hxa.trans h.symm), hxy.symm.trans (congrArg g hxa)⟩
    · by_cases hya : y = a
      · exact ⟨x, hx, hxa, hxy.trans (congrArg g hya)⟩
      · exact absurd (hinjA (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hxa, hx⟩))
          (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hya, hy⟩)) hxy) hne
  have hu : ∀ z ∈ T, z ≠ a → z ≠ b → g z ≠ g a := by
    intro z hz hza hzb hgz
    exact hzb (hinjA (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hza, hz⟩))
      (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hba, hb⟩)) (hgz.trans hbe.symm))
  -- only `a` and `b` contribute
  have hcontrib : ∀ c ∈ T, (T.erase c).image g = U → c = a ∨ c = b := by
    intro c hc hcU
    by_contra hcon
    push_neg at hcon
    have hinjC := hinjE c hc hcU
    exact hba (hinjC (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hcon.1.symm, ha⟩))
      (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hcon.2.symm, hb⟩)) hbe.symm).symm
  -- both of them do
  have hUb : (T.erase b).image g = U := by
    rw [← hU, image_erase_eq_image_of_collision g hb hba hbe,
      image_erase_eq_image_of_collision g ha hba.symm hbe.symm]
  have h₀ : ∀ c ∈ T, c ≠ a ∧ c ≠ b →
      (if (T.erase c).image g = U then
        faceSign ℤ T c * pullSign g (T.erase c) else 0) = 0 := by
    intro c hc hne
    refine if_neg fun hcU => ?_
    rcases hcontrib c hc hcU with h | h
    · exact hne.1 h
    · exact hne.2 h
  rw [Finset.sum_eq_add_of_mem a b ha hb hba.symm h₀, if_pos hU, if_pos hUb]
  exact pullSign_pair_sum g ha hb hba.symm hbe.symm hu

/-- **Face-sum identity along the image** (Pardon A.4 footnote 42, Definition A.9.4).  For
`|U| + 1 = |T|` the signed sum over the faces `T ∖ {a}` of `T` whose image is `U` equals, if `g` is
injective on `T`, the sum over the faces `g(T) ∖ {b}` of `g(T)` equal to `U`, weighted by
`pullSign g T · faceSign g(T) b`; and it vanishes when `g` is not injective on `T`.  No assumption
on `g`, on the index types, or on the coefficients (the signs are integers). -/
theorem pullSign_face (g : I → J) (T : Finset I) (U : Finset J) (h : U.card + 1 = T.card) :
    (∑ a ∈ T, if (T.erase a).image g = U then
      faceSign ℤ T a * pullSign g (T.erase a) else 0) =
    if (T.image g).card = T.card then
      ∑ b ∈ T.image g, if (T.image g).erase b = U then
        pullSign g T * faceSign ℤ (T.image g) b else 0
    else 0 := by
  by_cases hinj : (T.image g).card = T.card
  · rw [if_pos hinj]
    exact pullSign_face_of_injOn g U (Finset.card_image_iff.mp hinj)
  · rw [if_neg hinj]
    exact pullSign_face_of_not_injOn g U h (fun hg => hinj (Finset.card_image_iff.mpr hg))

end ImplicitAtlas.Full.SA
end
