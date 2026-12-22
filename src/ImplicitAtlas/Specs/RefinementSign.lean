import Mathlib

/-!
# Signs of standard refinement maps on ordered simplices

Pardon, arXiv:1309.2370, Remark A.4.1 and footnote 42 (p. 119), Definition A.4.10 with
(A.4.6) (p. 121).  A refinement of a finite compact cover `{K_i}` indexed by `Fin n` along a
function `f : Fin m → Fin n` induces a map of the Čech complexes: the cochain `x` with components
`x_R` for `R ⊆ Fin n` is sent to the cochain with component `refineSign f T * x_{f(T)}` at
`T ⊆ Fin m` when `f` is injective on `T`, and `0` otherwise.  The sign is the sign of the
permutation sorting `f(T)`, that is `(-1)` to the number of inversions of `f` on `T` (footnote 42:
the signs come from comparing the two orientations).

`refineSign_face` is the combinatorial identity behind the statement that this assignment is a
chain map.  Fixing the coarse face `R`, the coefficient of `x_R` in the Čech differential of
the refined cochain (faces of `T`, signed by the zero-based position of the deleted point of
`T`, as in D15) agrees with that in the refinement of the differential (faces of `f(T)`, signed
by the position of the deleted point of `f(T)`).  The identity holds for every function `f`: no
monotonicity or injectivity assumption is made.  When `f` is not injective on `T`, the nonzero
terms on the left come from the unique colliding pair, and they cancel.  Only this finite
combinatorial part of the refinement is established; the action on cochains is not defined here.
-/

namespace ImplicitAtlas

variable {n m : ℕ} (f : Fin m → Fin n)

/-- The sign `(-1)^(number of inversions of f on T)` of the standard refinement of the
ordered simplex `T`. -/
def refineSign (T : Finset (Fin m)) : ℚ :=
  (-1 : ℚ) ^ ((T ×ˢ T).filter (fun ab => ab.1 < ab.2 ∧ f ab.2 < f ab.1)).card

namespace RefineSignAux

/-- Indicator of an inversion of `f`. -/
def inv1 (x y : Fin m) : ℕ := if x < y ∧ f y < f x then 1 else 0

/-- The number of inversions of `f` on `T`, as a double sum. -/
def invSum (T : Finset (Fin m)) : ℕ := ∑ x ∈ T, ∑ y ∈ T, inv1 f x y

theorem card_inv_eq (T : Finset (Fin m)) :
    ((T ×ˢ T).filter (fun ab => ab.1 < ab.2 ∧ f ab.2 < f ab.1)).card = invSum f T := by
  rw [Finset.card_filter, Finset.sum_product]
  rfl

theorem refineSign_eq (T : Finset (Fin m)) : refineSign f T = (-1 : ℚ) ^ invSum f T := by
  unfold refineSign
  rw [card_inv_eq]

theorem neg_one_pow_congr {j k : ℕ} (h : j % 2 = k % 2) : (-1 : ℚ) ^ j = (-1) ^ k := by
  rw [neg_one_pow_eq_pow_mod_two (n := j), neg_one_pow_eq_pow_mod_two (n := k), h]

theorem invSum_insert {a : Fin m} {T : Finset (Fin m)} (ha : a ∉ T) :
    invSum f (insert a T) = invSum f T + ∑ y ∈ T, inv1 f a y + ∑ x ∈ T, inv1 f x a := by
  have h0 : inv1 f a a = 0 := by simp [inv1]
  simp only [invSum, Finset.sum_insert ha, Finset.sum_add_distrib, h0]
  ring

theorem invSum_erase {a : Fin m} {T : Finset (Fin m)} (ha : a ∈ T) :
    invSum f T = invSum f (T.erase a) + ∑ y ∈ T.erase a, inv1 f a y +
      ∑ x ∈ T.erase a, inv1 f x a := by
  have := invSum_insert f (Finset.not_mem_erase a T)
  rwa [Finset.insert_erase ha] at this

/-- Removing one point changes the sign by the position of the point and the position of its
image. -/
theorem sign_erase {a : Fin m} {T : Finset (Fin m)} (ha : a ∈ T)
    (hinj : ∀ x ∈ T, x ≠ a → f x ≠ f a) :
    (-1 : ℚ) ^ invSum f T =
      (-1) ^ invSum f (T.erase a) * (-1) ^ (T.filter (fun b => b < a)).card *
        (-1) ^ (T.filter (fun c => f c < f a)).card := by
  have hp : (T.filter (fun b => b < a)).card = ∑ x ∈ T.erase a, (if x < a then 1 else 0) := by
    rw [Finset.card_filter, ← Finset.add_sum_erase T _ ha]
    simp
  have hq : (T.filter (fun c => f c < f a)).card =
      ∑ x ∈ T.erase a, (if f x < f a then 1 else 0) := by
    rw [Finset.card_filter, ← Finset.add_sum_erase T _ ha]
    simp
  have heven : 2 ∣ ∑ x ∈ T.erase a,
      (inv1 f a x + inv1 f x a + (if x < a then 1 else 0) + (if f x < f a then 1 else 0)) := by
    refine Finset.dvd_sum fun x hx => ?_
    have hxa : x ≠ a := Finset.ne_of_mem_erase hx
    have hfx : f x ≠ f a := hinj x (Finset.mem_of_mem_erase hx) hxa
    simp only [inv1, Fin.lt_def]
    have hfx' : (f x).val ≠ (f a).val := fun h => hfx (Fin.ext h)
    split_ifs <;> omega
  simp only [Finset.sum_add_distrib] at heven
  rw [← pow_add, ← pow_add, hp, hq, invSum_erase f ha]
  refine neg_one_pow_congr ?_
  omega

/-- Two colliding points of `T` give opposite contributions when either is removed. -/
theorem sign_pair {a b : Fin m} {T : Finset (Fin m)} (ha : a ∈ T) (hb : b ∈ T) (hab : a < b)
    (hfab : f a = f b) (hinj : ∀ x ∈ T, x ≠ a → x ≠ b → f x ≠ f a) :
    (-1 : ℚ) ^ (T.filter (fun c => c < a)).card * refineSign f (T.erase a) +
      (-1 : ℚ) ^ (T.filter (fun c => c < b)).card * refineSign f (T.erase b) = 0 := by
  have hba : b ≠ a := ne_of_gt hab
  have hbT : b ∈ T.erase a := Finset.mem_erase.mpr ⟨hba, hb⟩
  have haT : a ∈ T.erase b := Finset.mem_erase.mpr ⟨ne_of_lt hab, ha⟩
  have hU : (T.erase b).erase a = (T.erase a).erase b := Finset.erase_right_comm
  set U := (T.erase a).erase b with hUdef
  have hIa : invSum f (T.erase a) =
      invSum f U + ∑ y ∈ U, inv1 f b y + ∑ x ∈ U, inv1 f x b := invSum_erase f hbT
  have hIb : invSum f (T.erase b) =
      invSum f U + ∑ y ∈ U, inv1 f a y + ∑ x ∈ U, inv1 f x a := by
    have := invSum_erase f haT
    rwa [hU] at this
  have hpa : (T.filter (fun c => c < a)).card = ∑ x ∈ U, (if x < a then 1 else 0) := by
    rw [Finset.card_filter, ← Finset.add_sum_erase T _ ha, ← Finset.add_sum_erase (T.erase a) _ hbT]
    simp [not_lt_of_gt hab]
    rfl
  have hpb : (T.filter (fun c => c < b)).card = 1 + ∑ x ∈ U, (if x < b then 1 else 0) := by
    rw [Finset.card_filter, ← Finset.add_sum_erase T _ hb, ← Finset.add_sum_erase (T.erase b) _ haT, hU]
    simp [hab]
  have heven : 2 ∣ ∑ x ∈ U, (inv1 f b x + inv1 f x b + inv1 f a x + inv1 f x a +
      (if x < a then 1 else 0) + (if x < b then 1 else 0)) := by
    refine Finset.dvd_sum fun x hx => ?_
    have hxb : x ≠ b := Finset.ne_of_mem_erase hx
    have hxa : x ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)
    have hxT : x ∈ T := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)
    have hfx : f x ≠ f a := hinj x hxT hxa hxb
    have hfx' : (f x).val ≠ (f a).val := fun h => hfx (Fin.ext h)
    have hfab' : (f a).val = (f b).val := by rw [hfab]
    have hab' : a.val < b.val := hab
    simp only [inv1, Fin.lt_def]
    split_ifs <;> omega
  simp only [Finset.sum_add_distrib] at heven
  have hodd : (invSum f (T.erase a) + (T.filter (fun c => c < a)).card +
      (invSum f (T.erase b) + (T.filter (fun c => c < b)).card)) % 2 = 1 := by
    rw [hIa, hIb, hpa, hpb]
    omega
  have hprod : ((-1 : ℚ) ^ (T.filter (fun c => c < a)).card * refineSign f (T.erase a)) *
      ((-1 : ℚ) ^ (T.filter (fun c => c < b)).card * refineSign f (T.erase b)) = -1 := by
    rw [refineSign_eq, refineSign_eq]
    have : (-1 : ℚ) ^ (T.filter (fun c => c < a)).card * (-1) ^ invSum f (T.erase a) *
        ((-1) ^ (T.filter (fun c => c < b)).card * (-1) ^ invSum f (T.erase b)) =
        (-1) ^ (invSum f (T.erase a) + (T.filter (fun c => c < a)).card +
          (invSum f (T.erase b) + (T.filter (fun c => c < b)).card)) := by
      simp only [pow_add]
      ring
    rw [this, neg_one_pow_congr (k := 1) (by omega)]
    norm_num
  have hsq : ((-1 : ℚ) ^ (T.filter (fun c => c < b)).card * refineSign f (T.erase b)) *
      ((-1 : ℚ) ^ (T.filter (fun c => c < b)).card * refineSign f (T.erase b)) = 1 := by
    rw [refineSign_eq]
    have : (-1 : ℚ) ^ (T.filter (fun c => c < b)).card * (-1) ^ invSum f (T.erase b) =
        (-1) ^ ((T.filter (fun c => c < b)).card + invSum f (T.erase b)) := by rw [pow_add]
    rw [this, ← mul_pow]
    norm_num
  set x := (-1 : ℚ) ^ (T.filter (fun c => c < a)).card * refineSign f (T.erase a)
  set y := (-1 : ℚ) ^ (T.filter (fun c => c < b)).card * refineSign f (T.erase b)
  have hx : x = -y := by
    calc x = x * (y * y) := by rw [hsq, mul_one]
      _ = (x * y) * y := by ring
      _ = -y := by rw [hprod]; ring
  rw [hx]
  ring

/-- The shared case: `f` injective on `T`. -/
theorem face_injective {T : Finset (Fin m)} (hinj : Set.InjOn f ↑T) (R : Finset (Fin n)) (a : Fin m)
    (ha : a ∈ T) :
    (if (T.erase a).image f = R then
      ((-1 : ℚ) ^ (T.filter (fun b => b < a)).card) * refineSign f (T.erase a) else 0) =
    if (T.image f).erase (f a) = R then
      refineSign f T * ((-1 : ℚ) ^ ((T.image f).filter (fun c => c < f a)).card) else 0 := by
  have herase : (T.erase a).image f = (T.image f).erase (f a) := by
    ext b
    simp only [Finset.mem_image, Finset.mem_erase]
    constructor
    · rintro ⟨x, ⟨hxa, hx⟩, rfl⟩
      exact ⟨fun h => hxa (hinj hx ha h), x, hx, rfl⟩
    · rintro ⟨hb, x, hx, rfl⟩
      exact ⟨x, ⟨fun h => hb (by rw [h]), hx⟩, rfl⟩
  rw [herase]
  by_cases hR : (T.image f).erase (f a) = R
  · rw [if_pos hR, if_pos hR]
    have hinjx : ∀ x ∈ T, x ≠ a → f x ≠ f a := fun x hx hxa h => hxa (hinj hx ha h)
    have key := sign_erase f ha hinjx
    have hq : ((T.image f).filter (fun c => c < f a)).card =
        (T.filter (fun c => f c < f a)).card := by
      rw [Finset.filter_image, Finset.card_image_of_injOn]
      exact hinj.mono (by intro x hx; exact (Finset.mem_filter.mp hx).1)
    rw [hq, refineSign_eq, refineSign_eq, key]
    have hsq : ((-1 : ℚ) ^ (T.filter (fun c => f c < f a)).card) *
        (-1) ^ (T.filter (fun c => f c < f a)).card = 1 := by
      rw [← mul_pow]
      norm_num
    calc (-1 : ℚ) ^ (T.filter (fun b => b < a)).card * (-1) ^ invSum f (T.erase a)
        = (-1) ^ invSum f (T.erase a) * (-1) ^ (T.filter (fun b => b < a)).card *
          ((-1) ^ (T.filter (fun c => f c < f a)).card *
            (-1) ^ (T.filter (fun c => f c < f a)).card) := by rw [hsq]; ring
      _ = _ := by ring
  · rw [if_neg hR, if_neg hR]

/-- Pardon, footnote 42 and (A.4.6): the signs of the standard refinement are compatible with
the Čech faces, for every function `f`. -/
theorem refineSign_face_aux (T : Finset (Fin m)) (R : Finset (Fin n)) (hr : R.card + 1 = T.card) :
    (∑ a ∈ T, if (T.erase a).image f = R then
      ((-1 : ℚ) ^ (T.filter (fun b => b < a)).card) * refineSign f (T.erase a) else 0) =
    if (T.image f).card = T.card then
      ∑ b ∈ T.image f, if (T.image f).erase b = R then
        refineSign f T * ((-1 : ℚ) ^ ((T.image f).filter (fun c => c < b)).card) else 0
    else 0 := by
  split_ifs with hc
  · have hinj : Set.InjOn f ↑T := Finset.card_image_iff.mp hc
    rw [Finset.sum_image hinj]
    exact Finset.sum_congr rfl fun a ha => face_injective f hinj R a ha
  · by_cases hex : ∃ a ∈ T, (T.erase a).image f = R
    · obtain ⟨a₀, ha₀, hR₀⟩ := hex
      have hcard : ((T.erase a₀).image f).card = (T.erase a₀).card := by
        rw [hR₀, Finset.card_erase_of_mem ha₀]
        omega
      have hinj0 : Set.InjOn f ↑(T.erase a₀) := Finset.card_image_iff.mp hcard
      have hninj : ¬ Set.InjOn f ↑T := fun h => hc (Finset.card_image_iff.mpr h)
      obtain ⟨a₁, ha₁, hne, hfeq⟩ : ∃ a₁ ∈ T, a₁ ≠ a₀ ∧ f a₁ = f a₀ := by
        by_contra hcon
        push_neg at hcon
        apply hninj
        intro x hx y hy hxy
        by_cases hx0 : x = a₀
        · by_cases hy0 : y = a₀
          · rw [hx0, hy0]
          · exact absurd (by rw [← hxy, hx0]) (hcon y hy hy0)
        · by_cases hy0 : y = a₀
          · exact absurd (by rw [hxy, hy0]) (hcon x hx hx0)
          · exact hinj0 (Finset.mem_erase.mpr ⟨hx0, hx⟩) (Finset.mem_erase.mpr ⟨hy0, hy⟩) hxy
      have hR₁ : (T.erase a₁).image f = R := by
        rw [← hR₀]
        ext b
        simp only [Finset.mem_image, Finset.mem_erase]
        constructor
        · rintro ⟨x, ⟨hx1, hx⟩, rfl⟩
          by_cases hx0 : x = a₀
          · exact ⟨a₁, ⟨hne, ha₁⟩, by rw [hx0, hfeq]⟩
          · exact ⟨x, ⟨hx0, hx⟩, rfl⟩
        · rintro ⟨x, ⟨hx0, hx⟩, rfl⟩
          by_cases hx1 : x = a₁
          · exact ⟨a₀, ⟨hne.symm, ha₀⟩, by rw [hx1, hfeq]⟩
          · exact ⟨x, ⟨hx1, hx⟩, rfl⟩
      have hinjx : ∀ x ∈ T, x ≠ a₀ → x ≠ a₁ → f x ≠ f a₀ := by
        intro x hx hx0 hx1 h
        exact hx1 (hinj0 (Finset.mem_erase.mpr ⟨hx0, hx⟩) (Finset.mem_erase.mpr ⟨hne, ha₁⟩)
          (h.trans hfeq.symm))
      rw [Finset.sum_eq_add_of_mem a₀ a₁ ha₀ ha₁ hne.symm]
      · rw [if_pos hR₀, if_pos hR₁]
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := sign_pair f ha₁ ha₀ hlt hfeq (fun x hx h1 h0 => by
            rw [hfeq]; exact hinjx x hx h0 h1)
          rw [add_comm]
          exact this
        · exact sign_pair f ha₀ ha₁ hgt hfeq.symm hinjx
      · intro c hc' hcc
        rw [if_neg]
        intro hcR
        have hcard' : ((T.erase c).image f).card = (T.erase c).card := by
          rw [hcR, Finset.card_erase_of_mem hc']
          omega
        have hinjc : Set.InjOn f ↑(T.erase c) := Finset.card_image_iff.mp hcard'
        exact hne (hinjc (Finset.mem_erase.mpr ⟨hcc.2.symm, ha₁⟩)
          (Finset.mem_erase.mpr ⟨hcc.1.symm, ha₀⟩) hfeq)
    · exact Finset.sum_eq_zero fun a ha => if_neg fun h => hex ⟨a, ha, h⟩

end RefineSignAux

/-- The signs of the standard refinement are compatible with the Čech faces (Pardon, Remark A.4.1,
footnote 42 and (A.4.6)).  For a fixed coarse face `R` of `f(T)`, with `R.card + 1 = T.card`, the
sum over the points `a` of `T` whose deletion has image `R` (sign `(-1)^(position of a in T)`
times the refinement sign of `T ∖ {a}`) equals the sum over the points `b` of `f(T)` whose
deletion gives `R` (refinement sign of `T` times `(-1)^(position of b in f(T))`) when `f` is
injective on `T`, and `0` otherwise.  No monotonicity or injectivity assumption on `f`. -/
theorem refineSign_face (T : Finset (Fin m)) (R : Finset (Fin n)) (hr : R.card + 1 = T.card) :
    (∑ a ∈ T, if (T.erase a).image f = R then
      ((-1 : ℚ) ^ (T.filter (fun b => b < a)).card) * refineSign f (T.erase a) else 0) =
    if (T.image f).card = T.card then
      ∑ b ∈ T.image f, if (T.image f).erase b = R then
        refineSign f T * ((-1 : ℚ) ^ ((T.image f).filter (fun c => c < b)).card) else 0
    else 0 :=
  RefineSignAux.refineSign_face_aux f T R hr

end ImplicitAtlas
