import Mathlib
import ImplicitAtlas.Specs.Full.SA.FaceColumns
import ImplicitAtlas.Specs.Full.SA.PullOrientation

/-!
# Signs of the pullback of simplices (Pardon A.4 footnote 42, Def. A.9.4)

Pardon, arXiv:1309.2370v6, p. 119 (footnote 42) and pp. 130–131 (Definition A.9.4): for a map
`g : I → J` of linearly ordered index sets and a finite set `S ⊆ I` the sign `pullSign g S =
(-1)^{inv_g(S)}` compares the increasing orientation of `S` with that of its image, `inv_g(S)` being
the number of pairs `x < y` in `S` with `g y < g x`.  For an arbitrary linear order, arbitrary `g`
and coefficients in `ℤ` (no monotonicity, injectivity, finiteness of the index types or
invertibility of `2` is assumed) we prove

* `pullSign_erase`: if `g a` is attained only by `a` in `T`, then
  `pullSign g T = pullSign g (T \ {a}) · faceSign T a · (-1)^{#{x ∈ T | g x < g a}}`;
* `pullSign_pair`: if `a < b` are the *only* preimages of their common image in `T`, the two faces
  deleting `a` and `b` have opposite signed pullback signs:
  `faceSign T a · pullSign g (T \ {a}) + faceSign T b · pullSign g (T \ {b}) = 0`.

Both reduce to counting inversions by deleting a point (`inversions_erase`) and checking parity
point by point.
-/

open CategoryTheory

noncomputable section
namespace ImplicitAtlas.Full.SA

variable {I J : Type} [LinearOrder I] [LinearOrder J]

/-- The indicator `1` if `x < y` and `g y < g x` (an inversion of `g` on the pair `(x, y)`). -/
def invInd (g : I → J) (x y : I) : ℕ := if x < y ∧ g y < g x then 1 else 0

/-- The number of inversions is the double sum of the indicators. -/
theorem inversions_eq_sum (g : I → J) (S : Finset I) :
    inversions g S = ∑ x ∈ S, ∑ y ∈ S, invInd g x y := by
  unfold inversions invInd
  rw [Finset.card_filter, Finset.sum_product]

/-- Deleting a point `a ∈ S` removes exactly the inversions involving `a`. -/
theorem inversions_erase (g : I → J) {S : Finset I} {a : I} (ha : a ∈ S) :
    inversions g S = inversions g (S.erase a) +
      ∑ x ∈ S.erase a, (invInd g x a + invInd g a x) := by
  have h1 : ∀ f : I → ℕ, ∑ x ∈ S, f x = ∑ x ∈ S.erase a, f x + f a :=
    fun f => (Finset.sum_erase_add S f ha).symm
  have haa : invInd g a a = 0 := by simp [invInd]
  rw [inversions_eq_sum, inversions_eq_sum, h1]
  have h2 : ∀ x : I, ∑ y ∈ S, invInd g x y = ∑ y ∈ S.erase a, invInd g x y + invInd g x a :=
    fun x => h1 _
  simp only [h2, haa, Finset.sum_add_distrib, add_zero]
  ring

theorem neg_one_pow_eq_of_even_add {m n : ℕ} (h : Even (m + n)) :
    (-1 : ℤ) ^ m = (-1) ^ n := by
  rcases Nat.even_or_odd m with hm | hm
  · have hn : Even n := by
      rw [Nat.even_iff] at hm h ⊢; omega
    rw [hm.neg_one_pow, hn.neg_one_pow]
  · have hn : Odd n := by
      rw [Nat.odd_iff] at hm ⊢; rw [Nat.even_iff] at h; omega
    rw [hm.neg_one_pow, hn.neg_one_pow]

theorem neg_one_pow_add_eq_zero_of_odd_add {m n : ℕ} (h : Odd (m + n)) :
    (-1 : ℤ) ^ m + (-1) ^ n = 0 := by
  rcases Nat.even_or_odd m with hm | hm
  · have hn : Odd n := by
      rw [Nat.odd_iff] at h ⊢; rw [Nat.even_iff] at hm; omega
    rw [hm.neg_one_pow, hn.neg_one_pow]; norm_num
  · have hn : Even n := by
      rw [Nat.odd_iff] at h hm; rw [Nat.even_iff]; omega
    rw [hm.neg_one_pow, hn.neg_one_pow]; norm_num

/-- **Deleting a vertex with a unique image** (first identity).  If `a` is the only element of `T` with image `g a`, i.e. `g a ≠ g x` for all other
`x ∈ T`, then
`pullSign g T = pullSign g (T.erase a) · faceSign ℤ T a · (-1)^{#{x ∈ T | g x < g a}}`. -/
theorem pullSign_erase (g : I → J) {T : Finset I} {a : I} (ha : a ∈ T)
    (hu : ∀ x ∈ T, x ≠ a → g x ≠ g a) :
    pullSign g T = pullSign g (T.erase a) * faceSign ℤ T a *
      (-1 : ℤ) ^ (T.filter (fun x => g x < g a)).card := by
  have hP : (T.filter (fun x => x < a)).card = ∑ x ∈ T.erase a, (if x < a then 1 else 0) := by
    rw [Finset.card_filter, ← Finset.sum_erase_add T _ ha]; simp
  have hQ : (T.filter (fun x => g x < g a)).card =
      ∑ x ∈ T.erase a, (if g x < g a then 1 else 0) := by
    rw [Finset.card_filter, ← Finset.sum_erase_add T _ ha]; simp
  have hE : Even (∑ x ∈ T.erase a, ((invInd g x a + invInd g a x) +
      ((if x < a then 1 else 0) + (if g x < g a then 1 else 0)))) := by
    refine Finset.even_sum _ fun x hx => ?_
    have hxa : x ≠ a := (Finset.mem_erase.mp hx).1
    have hg : g x ≠ g a := hu x (Finset.mem_erase.mp hx).2 hxa
    unfold invInd
    rcases lt_or_gt_of_ne hxa with h1 | h1 <;> rcases lt_or_gt_of_ne hg with h2 | h2 <;>
      simp [h1, h2, h1.not_lt, h2.not_lt, h1.le, h2.le]
  have hinv := inversions_erase g ha
  unfold pullSign faceSign
  rw [← pow_add, ← pow_add]
  apply neg_one_pow_eq_of_even_add
  have key : inversions g T + (inversions g (T.erase a) + (T.filter (fun x => x < a)).card +
      (T.filter (fun x => g x < g a)).card) =
      (inversions g (T.erase a) + inversions g (T.erase a)) +
        ∑ x ∈ T.erase a, ((invInd g x a + invInd g a x) +
          ((if x < a then 1 else 0) + (if g x < g a then 1 else 0))) := by
    rw [hinv, hP, hQ]
    simp only [Finset.sum_add_distrib]
    ring
  rw [key]
  exact Even.add ⟨_, rfl⟩ hE

/-- **The two faces over a collision cancel** (second identity).  If `a < b` are *all* the
preimages in `T` of their common image `g a = g b` (any other collisions of `g` on `T` are allowed),
then the two signed faces cancel: `faceSign T a · pullSign g (T \ {a}) + faceSign T b · pullSign g (T \ {b}) = 0`. -/
theorem pullSign_pair (g : I → J) {T : Finset I} {a b : I} (ha : a ∈ T) (hb : b ∈ T)
    (hab : a < b) (he : g a = g b)
    (hu : ∀ x ∈ T, x ≠ a → x ≠ b → g x ≠ g a) :
    faceSign ℤ T a * pullSign g (T.erase a) + faceSign ℤ T b * pullSign g (T.erase b) = 0 := by
  have hba : b ∈ T.erase a := Finset.mem_erase.mpr ⟨hab.ne', hb⟩
  have hab' : a ∈ T.erase b := Finset.mem_erase.mpr ⟨hab.ne, ha⟩
  have hW : (T.erase b).erase a = (T.erase a).erase b := Finset.erase_right_comm
  have h1 := inversions_erase g hba
  have h2 := inversions_erase g hab'
  rw [hW] at h2
  have hPa : (T.filter (fun x => x < a)).card =
      ∑ x ∈ (T.erase a).erase b, (if x < a then 1 else 0) := by
    rw [Finset.card_filter, ← Finset.sum_erase_add T _ ha,
      ← Finset.sum_erase_add (T.erase a) _ hba]
    simp [hab.not_lt]
  have hPb : (T.filter (fun x => x < b)).card =
      ∑ x ∈ (T.erase a).erase b, (if x < b then 1 else 0) + 1 := by
    rw [Finset.card_filter, ← Finset.sum_erase_add T _ hb,
      ← Finset.sum_erase_add (T.erase b) _ hab', hW]
    simp [hab]
  have hE : Even (∑ x ∈ (T.erase a).erase b, (((if x < a then 1 else 0) + (if x < b then 1 else 0)) +
      ((invInd g x b + invInd g b x) + (invInd g x a + invInd g a x)))) := by
    refine Finset.even_sum _ fun x hx => ?_
    have hxb : x ≠ b := (Finset.mem_erase.mp hx).1
    have hx' := (Finset.mem_erase.mp hx).2
    have hxa : x ≠ a := (Finset.mem_erase.mp hx').1
    have hg : g x ≠ g a := hu x (Finset.mem_erase.mp hx').2 hxa hxb
    unfold invInd
    rw [← he]
    rcases lt_or_gt_of_ne hxa with h1 | h1 <;> rcases lt_or_gt_of_ne hxb with h2 | h2 <;>
      rcases lt_or_gt_of_ne hg with h3 | h3
    all_goals first
      | (exfalso; exact lt_irrefl _ (lt_trans (lt_trans h2 h1) hab))
      | (simp [h1, h2, h3, h1.not_lt, h2.not_lt, h3.not_lt, h1.le, h2.le, h3.le] <;> decide)
  obtain ⟨k, hk⟩ := hE
  unfold pullSign faceSign
  rw [← pow_add, ← pow_add]
  apply neg_one_pow_add_eq_zero_of_odd_add
  rw [h1, h2, hPa, hPb]
  simp only [Finset.sum_add_distrib] at hk ⊢
  exact ⟨inversions g ((T.erase a).erase b) + k, by omega⟩

end ImplicitAtlas.Full.SA
end
