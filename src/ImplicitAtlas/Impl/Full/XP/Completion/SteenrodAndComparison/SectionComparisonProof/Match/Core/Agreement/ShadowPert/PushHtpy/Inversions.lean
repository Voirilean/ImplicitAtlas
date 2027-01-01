import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic

/-!
# Permutation sign via inversions and sorting permutations

Basic finite-combinatorics lemmas connecting `Equiv.Perm.sign`, inversion counts `finInversions`,
sorting permutations `sortPerm` of injective tuples `Fin m → Fin N`, and the sign relation when
deleting an index via `Fin.succAbove`.
-/

open scoped BigOperators

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowPert.PushHtpy

/-- Number of inversions of a map `f : Fin m → α` into a linear order. -/
def finInversions {m : ℕ} {α : Type*} [LinearOrder α] (f : Fin m → α) : ℕ :=
  ((Finset.univ ×ˢ Finset.univ).filter (fun ab : Fin m × Fin m => ab.1 < ab.2 ∧ f ab.2 < f ab.1)).card

private theorem neg_one_pow_congr_int {a b : ℕ} (h : a % 2 = b % 2) :
    (-1 : ℤ) ^ a = (-1 : ℤ) ^ b := by
  rw [neg_one_pow_eq_pow_mod_two (n := a), neg_one_pow_eq_pow_mod_two (n := b), h]

private theorem mod_two_sum_eq {α : Type*} (S : Finset α) (f g : α → ℕ)
    (hfg : ∀ z ∈ S, f z % 2 = g z % 2) :
    (∑ z ∈ S, f z) % 2 = (∑ z ∈ S, g z) % 2 := by
  classical
  revert hfg
  refine Finset.induction_on S (fun _ => by simp) ?_
  intro a s ha ih hfg'
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  have h1 := hfg' a (Finset.mem_insert_self a s)
  have h2 := ih (fun z hz => hfg' z (Finset.mem_insert_of_mem hz))
  omega

private theorem mod_two_add_swap {a a' b b' c : ℕ} (hb : b % 2 = b' % 2) (ha : a + a' = 1) :
    (a + b + c) % 2 = (a' + b' + c + 1) % 2 := by
  omega

private theorem finInversions_swap_lt {m : ℕ} (σ : Equiv.Perm (Fin m)) {x y : Fin m} (hxy : x < y) :
    finInversions (σ * Equiv.swap x y) % 2 = (finInversions σ + 1) % 2 := by
  let τ : Equiv.Perm (Fin m) := σ * Equiv.swap x y
  let ind : (Fin m → Fin m) → Fin m → Fin m → ℕ :=
    fun f a b => if a < b ∧ f b < f a then 1 else 0
  have hinv : ∀ f : Fin m → Fin m, finInversions f = ∑ a : Fin m, ∑ b : Fin m, ind f a b := by
    intro f
    simp only [finInversions, Finset.card_filter, Finset.sum_product, ind]
  have hτx : τ x = σ y := by simp [τ]
  have hτy : τ y = σ x := by simp [τ]
  have hτo : ∀ z, z ≠ x → z ≠ y → τ z = σ z := by
    intro z hzx hzy
    simp [τ, Equiv.swap_apply_of_ne_of_ne hzx hzy]
  have hsum : ∀ f : Fin m → Fin m,
      finInversions f = ind f x y +
        (∑ z ∈ (Finset.univ.erase x).erase y, (ind f z x + ind f z y + ind f x z + ind f y z)) +
        ∑ a ∈ (Finset.univ.erase x).erase y, ∑ b ∈ (Finset.univ.erase x).erase y, ind f a b := by
    intro f
    rw [hinv f]
    have hdiag : ∀ a, ind f a a = 0 := fun a => by simp [ind]
    have hyx : ind f y x = 0 := by simp [ind, not_lt.mpr hxy.le]
    have hx_mem : x ∈ Finset.univ := Finset.mem_univ x
    have hy_mem : y ∈ Finset.univ.erase x := Finset.mem_erase.mpr ⟨hxy.ne', Finset.mem_univ y⟩
    rw [← Finset.add_sum_erase _ _ hx_mem, ← Finset.add_sum_erase _ _ hy_mem]
    have hsplit : ∀ g : Fin m → ℕ,
        ∑ b : Fin m, g b = g x + g y + ∑ b ∈ (Finset.univ.erase x).erase y, g b := by
      intro g
      rw [← Finset.add_sum_erase _ _ hx_mem, ← Finset.add_sum_erase _ _ hy_mem]
      ring
    rw [hsplit (ind f x), hsplit (ind f y)]
    simp only [hdiag, hyx, zero_add, add_zero]
    have hinner : ∑ a ∈ (Finset.univ.erase x).erase y, ∑ b : Fin m, ind f a b =
        ∑ a ∈ (Finset.univ.erase x).erase y, (ind f a x + ind f a y) +
        ∑ a ∈ (Finset.univ.erase x).erase y, ∑ b ∈ (Finset.univ.erase x).erase y, ind f a b := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => hsplit (ind f a)
    rw [hinner]
    simp only [Finset.sum_add_distrib]
    ring
  rw [hsum τ, hsum σ]
  have hrest : ∑ a ∈ (Finset.univ.erase x).erase y, ∑ b ∈ (Finset.univ.erase x).erase y, ind τ a b =
      ∑ a ∈ (Finset.univ.erase x).erase y, ∑ b ∈ (Finset.univ.erase x).erase y, ind σ a b := by
    refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
    have hax : a ≠ x := (Finset.mem_erase.mp (Finset.mem_of_mem_erase ha)).1
    have hay : a ≠ y := (Finset.mem_erase.mp ha).1
    have hbx : b ≠ x := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hb)).1
    have hby : b ≠ y := (Finset.mem_erase.mp hb).1
    simp only [ind, hτo a hax hay, hτo b hbx hby]
  rw [hrest]
  have hmid : (∑ z ∈ (Finset.univ.erase x).erase y,
        (ind τ z x + ind τ z y + ind τ x z + ind τ y z)) % 2 =
      (∑ z ∈ (Finset.univ.erase x).erase y,
        (ind σ z x + ind σ z y + ind σ x z + ind σ y z)) % 2 := by
    refine mod_two_sum_eq _ _ _ fun z hz => ?_
    have hzx : z ≠ x := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hz)).1
    have hzy : z ≠ y := (Finset.mem_erase.mp hz).1
    have hne_xz : σ x ≠ σ z := fun h => hzx (σ.injective h).symm
    have hne_yz : σ y ≠ σ z := fun h => hzy (σ.injective h).symm
    simp only [ind, hτx, hτy, hτo z hzx hzy]
    rcases lt_or_gt_of_ne hzx with h1 | h1 <;> rcases lt_or_gt_of_ne hzy with h2 | h2
    · have h1' : ¬ x < z := not_lt.mpr h1.le
      have h2' : ¬ y < z := not_lt.mpr h2.le
      simp only [h1, h2, h1', h2', true_and, false_and, ite_false, add_zero]
      rw [add_comm]
    · exact absurd (h2.trans h1) (not_lt.mpr hxy.le)
    · have h1' : ¬ z < x := not_lt.mpr h1.le
      have h2' : ¬ y < z := not_lt.mpr h2.le
      simp only [h1, h2, h1', h2', true_and, false_and, ite_false, zero_add, add_zero]
      rcases lt_or_gt_of_ne hne_xz with h3 | h3 <;> rcases lt_or_gt_of_ne hne_yz with h4 | h4 <;>
        simp [h3, h4, not_lt.mpr h3.le, not_lt.mpr h4.le]
    · have h1' : ¬ z < x := not_lt.mpr h1.le
      have h2' : ¬ z < y := not_lt.mpr h2.le
      simp only [h1, h2, h1', h2', true_and, false_and, ite_false, zero_add]
      rw [add_comm]
  have hpair : ind τ x y + ind σ x y = 1 := by
    have hne : σ x ≠ σ y := fun h => hxy.ne (σ.injective h)
    simp only [ind, hxy, hτx, hτy, true_and]
    rcases lt_or_gt_of_ne hne with h | h <;> simp [h, not_lt.mpr h.le]
  exact mod_two_add_swap hmid hpair

theorem sign_eq_neg_one_pow_inversions {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    ((Equiv.Perm.sign σ : ℤˣ) : ℤ) = (-1 : ℤ) ^ finInversions σ := by
  refine Equiv.Perm.swap_induction_on' σ ?_ ?_
  · have h0 : finInversions (1 : Equiv.Perm (Fin m)) = 0 := by
      simp only [finInversions, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
        Equiv.Perm.coe_one, id_eq]
      intro ab _ h
      exact absurd (h.1.trans h.2) (lt_irrefl _)
    rw [h0]
    simp
  · intro τ x y hxy ih
    rw [map_mul, Equiv.Perm.sign_swap hxy, Units.val_mul, Units.val_neg, Units.val_one, ih]
    have hmod : finInversions (τ * Equiv.swap x y) % 2 = (finInversions τ + 1) % 2 := by
      rcases lt_or_gt_of_ne hxy with h | h
      · exact finInversions_swap_lt τ h
      · rw [Equiv.swap_comm]
        exact finInversions_swap_lt τ h
    rw [neg_one_pow_congr_int hmod, pow_succ]

/-! ## Sorting permutation of an injective tuple -/

private theorem orderEmbOfFin_eq_of_eq {m N : ℕ} {S T : Finset (Fin N)} (hST : S = T)
    (hS : S.card = m) (hT : T.card = m) (k : Fin m) :
    S.orderEmbOfFin hS k = T.orderEmbOfFin hT k := by
  subst hST
  rfl

/-- The unique permutation `σ` such that `t k = (univ.image t).orderEmbOfFin _ (σ k)`. -/
def sortPerm {m N : ℕ} (t : Fin m → Fin N) (ht : Function.Injective t) : Equiv.Perm (Fin m) :=
  let T : Finset (Fin N) := Finset.univ.image t
  let hT : T.card = m := (Finset.card_image_of_injective _ ht).trans (Fintype.card_fin m)
  let f : Fin m → Fin m := fun k =>
    (T.orderIsoOfFin hT).symm ⟨t k, Finset.mem_image_of_mem t (Finset.mem_univ k)⟩
  have hf : Function.Injective f := by
    intro a b hab
    have h1 := (T.orderIsoOfFin hT).symm.injective hab
    exact ht (congrArg Subtype.val h1)
  Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)

theorem orderEmb_sortPerm {m N : ℕ} (t : Fin m → Fin N) (ht : Function.Injective t) (k : Fin m) :
    (Finset.univ.image t).orderEmbOfFin ((Finset.card_image_of_injective _ ht).trans (Fintype.card_fin m))
      (sortPerm t ht k) = t k := by
  let T := Finset.univ.image t
  let hT : T.card = m := (Finset.card_image_of_injective _ ht).trans (Fintype.card_fin m)
  change ((T.orderIsoOfFin hT) ((T.orderIsoOfFin hT).symm ⟨t k, _⟩)).val = t k
  simp

theorem sortPerm_comp_perm {m N : ℕ} (t : Fin m → Fin N) (ht : Function.Injective t)
    (σ : Equiv.Perm (Fin m)) :
    sortPerm (t ∘ σ) (ht.comp σ.injective) = sortPerm t ht * σ := by
  apply Equiv.ext
  intro k
  have himg : Finset.univ.image (t ∘ σ) = Finset.univ.image t := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
    exact ⟨fun ⟨a, ha⟩ => ⟨σ a, ha⟩, fun ⟨a, ha⟩ => ⟨σ.symm a, by simpa using ha⟩⟩
  have h1 := orderEmb_sortPerm (t ∘ σ) (ht.comp σ.injective) k
  have h2 := orderEmb_sortPerm t ht (σ k)
  have h3 := orderEmbOfFin_eq_of_eq himg
    ((Finset.card_image_of_injective _ (ht.comp σ.injective)).trans (Fintype.card_fin m))
    ((Finset.card_image_of_injective _ ht).trans (Fintype.card_fin m))
    (sortPerm (t ∘ σ) (ht.comp σ.injective) k)
  have heq : (Finset.univ.image t).orderEmbOfFin
        ((Finset.card_image_of_injective _ ht).trans (Fintype.card_fin m))
        (sortPerm (t ∘ σ) (ht.comp σ.injective) k) =
      (Finset.univ.image t).orderEmbOfFin
        ((Finset.card_image_of_injective _ ht).trans (Fintype.card_fin m))
        ((sortPerm t ht * σ) k) := by
    rw [← h3, h1]
    exact h2.symm
  exact ((Finset.univ.image t).orderEmbOfFin _).injective heq

theorem sortPerm_orderEmb {m N : ℕ} (T : Finset (Fin N)) (hT : T.card = m) :
    sortPerm (T.orderEmbOfFin hT) (T.orderEmbOfFin hT).injective = 1 := by
  apply Equiv.ext
  intro k
  have himg : Finset.univ.image (T.orderEmbOfFin hT) = T := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨a, ha⟩ => ha ▸ Finset.orderEmbOfFin_mem T hT a, fun hx =>
      ⟨(T.orderIsoOfFin hT).symm ⟨x, hx⟩, by simp [Finset.orderEmbOfFin]⟩⟩
  have h1 := orderEmb_sortPerm (T.orderEmbOfFin hT) (T.orderEmbOfFin hT).injective k
  have h2 := orderEmbOfFin_eq_of_eq himg
    ((Finset.card_image_of_injective _ (T.orderEmbOfFin hT).injective).trans (Fintype.card_fin m))
    hT (sortPerm (T.orderEmbOfFin hT) (T.orderEmbOfFin hT).injective k)
  exact (T.orderEmbOfFin hT).injective (h2.symm.trans h1)

theorem finInversions_eq_sortPerm {m N : ℕ} (t : Fin m → Fin N) (ht : Function.Injective t) :
    finInversions t = finInversions (sortPerm t ht) := by
  let T := Finset.univ.image t
  let hT : T.card = m := (Finset.card_image_of_injective _ ht).trans (Fintype.card_fin m)
  apply congrArg Finset.card
  ext ⟨a, b⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
  have ha := orderEmb_sortPerm t ht a
  have hb := orderEmb_sortPerm t ht b
  rw [← ha, ← hb, (T.orderEmbOfFin hT).lt_iff_lt]

private theorem card_filter_lt_fin {n : ℕ} (i : Fin n) :
    (Finset.univ.filter (fun a : Fin n => a < i)).card = (i : ℕ) := by
  have h : Finset.univ.filter (fun a : Fin n => a < i) = Finset.Iio i := by
    ext a
    simp
  rw [h, Fin.card_Iio]

/-- Deleting `i` from a permutation `σ : Perm (Fin (d+2))` differs from `σ i`'s `succAbove` by a
permutation of sign `(-1)^(i + σ i) * sign σ`. -/
theorem succAbove_perm_sign {d : ℕ} (σ : Equiv.Perm (Fin (d + 2))) (i : Fin (d + 2)) :
    ∃ τ : Equiv.Perm (Fin (d + 1)),
      σ ∘ i.succAbove = (σ i).succAbove ∘ τ ∧
      ((Equiv.Perm.sign σ : ℤˣ) : ℤ) * ((-1 : ℤ) ^ (σ i : ℕ)) =
        ((-1 : ℤ) ^ (i : ℕ)) * ((Equiv.Perm.sign τ : ℤˣ) : ℤ) := by
  have hne : ∀ k : Fin (d + 1), σ (i.succAbove k) ≠ σ i := fun k h =>
    i.succAbove_ne k (σ.injective h)
  have hmem : ∀ k : Fin (d + 1), ∃ l : Fin (d + 1), (σ i).succAbove l = σ (i.succAbove k) :=
    fun k => Fin.exists_succAbove_eq (hne k)
  choose f hf using hmem
  have hfinj : Function.Injective f := by
    intro a b hab
    have h1 : (σ i).succAbove (f a) = (σ i).succAbove (f b) := congrArg _ hab
    rw [hf a, hf b] at h1
    exact i.succAbove_right_injective (σ.injective h1)
  let τ : Equiv.Perm (Fin (d + 1)) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
  have hcomp : σ ∘ i.succAbove = (σ i).succAbove ∘ τ := funext fun k => (hf k).symm
  refine ⟨τ, hcomp, ?_⟩
  rw [sign_eq_neg_one_pow_inversions σ, sign_eq_neg_one_pow_inversions τ, ← pow_add, ← pow_add]
  refine neg_one_pow_congr_int ?_
  let A1 := Finset.univ.filter (fun a : Fin (d + 2) => a < i ∧ σ a < σ i)
  let A2 := Finset.univ.filter (fun a : Fin (d + 2) => a < i ∧ σ i < σ a)
  let B1 := Finset.univ.filter (fun b : Fin (d + 2) => i < b ∧ σ b < σ i)
  have hinv_σ : finInversions σ = finInversions τ + A2.card + B1.card := by
    let P_all := (Finset.univ ×ˢ Finset.univ).filter
      (fun ab : Fin (d + 2) × Fin (d + 2) => ab.1 < ab.2 ∧ σ ab.2 < σ ab.1)
    let P_no := P_all.filter (fun ab => ab.1 ≠ i ∧ ab.2 ≠ i)
    let P_l := P_all.filter (fun ab => ab.2 = i)
    let P_r := P_all.filter (fun ab => ab.1 = i)
    have hpart : P_all = P_no ∪ (P_l ∪ P_r) := by
      ext ⟨a, b⟩
      simp only [P_no, P_l, P_r, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro h
        by_cases ha : a = i
        · exact Or.inr (Or.inr ⟨h, ha⟩)
        · by_cases hb : b = i
          · exact Or.inr (Or.inl ⟨h, hb⟩)
          · exact Or.inl ⟨h, ha, hb⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    have hd1 : Disjoint P_no (P_l ∪ P_r) := by
      rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ h1 h2
      simp only [P_no, P_l, P_r, Finset.mem_union, Finset.mem_filter] at h1 h2
      rcases h2 with ⟨_, hb⟩ | ⟨_, ha⟩
      · exact h1.2.2 hb
      · exact h1.2.1 ha
    have hd2 : Disjoint P_l P_r := by
      rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ h1 h2
      simp only [P_all, P_l, P_r, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        true_and] at h1 h2
      have ha : a = i := h2.2
      have hb : b = i := h1.2
      rw [ha, hb] at h1
      exact lt_irrefl i h1.1.1
    have hcard_no : P_no.card = finInversions τ := by
      refine Finset.card_bij (fun ab hab =>
        (Classical.choose (Fin.exists_succAbove_eq (Finset.mem_filter.mp hab).2.1),
         Classical.choose (Fin.exists_succAbove_eq (Finset.mem_filter.mp hab).2.2))) ?_ ?_ ?_
      · intro ab hab
        simp only [P_no, P_all, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
          true_and] at hab
        have h1 := Classical.choose_spec (Fin.exists_succAbove_eq hab.2.1)
        have h2 := Classical.choose_spec (Fin.exists_succAbove_eq hab.2.2)
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
        refine ⟨(Fin.succAbove_lt_succAbove_iff (p := i)).mp (by rw [h1, h2]; exact hab.1.1),
          (Fin.succAbove_lt_succAbove_iff (p := σ i)).mp ?_⟩
        set k1 := Classical.choose (Fin.exists_succAbove_eq hab.2.1)
        set k2 := Classical.choose (Fin.exists_succAbove_eq hab.2.2)
        have e1 : (σ i).succAbove (τ k1) = σ (i.succAbove k1) := (congrFun hcomp k1).symm
        have e2 : (σ i).succAbove (τ k2) = σ (i.succAbove k2) := (congrFun hcomp k2).symm
        rw [e1, e2, h1, h2]
        exact hab.1.2
      · intro ab₁ hab₁ ab₂ hab₂ heq
        dsimp only at heq
        rcases Prod.mk.inj heq with ⟨heq1, heq2⟩
        simp only [P_no, Finset.mem_filter] at hab₁ hab₂
        have h1a := Classical.choose_spec (Fin.exists_succAbove_eq hab₁.2.1)
        have h1b := Classical.choose_spec (Fin.exists_succAbove_eq hab₁.2.2)
        have h2a := Classical.choose_spec (Fin.exists_succAbove_eq hab₂.2.1)
        have h2b := Classical.choose_spec (Fin.exists_succAbove_eq hab₂.2.2)
        exact Prod.ext (by rw [← h1a, ← h2a, heq1]) (by rw [← h1b, ← h2b, heq2])
      · intro kl hkl
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hkl
        refine ⟨(i.succAbove kl.1, i.succAbove kl.2), ?_, ?_⟩
        · simp only [P_no, P_all, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
          refine ⟨⟨(Fin.succAbove_lt_succAbove_iff (p := i)).mpr hkl.1, ?_⟩,
            i.succAbove_ne kl.1, i.succAbove_ne kl.2⟩
          have e1 : σ (i.succAbove kl.1) = (σ i).succAbove (τ kl.1) := congrFun hcomp kl.1
          have e2 : σ (i.succAbove kl.2) = (σ i).succAbove (τ kl.2) := congrFun hcomp kl.2
          rw [e1, e2]
          exact (Fin.succAbove_lt_succAbove_iff (p := σ i)).mpr hkl.2
        · refine Prod.ext ?_ ?_
          · exact i.succAbove_right_injective
              (Classical.choose_spec (Fin.exists_succAbove_eq (i.succAbove_ne kl.1)))
          · exact i.succAbove_right_injective
              (Classical.choose_spec (Fin.exists_succAbove_eq (i.succAbove_ne kl.2)))
    have hcard_l : P_l.card = A2.card := by
      refine Finset.card_bij (fun ab _ => ab.1) ?_ ?_ ?_
      · intro ab hab
        simp only [P_l, P_all, A2, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
          true_and] at hab ⊢
        rw [hab.2] at hab
        exact hab.1
      · intro ab₁ hab₁ ab₂ hab₂ heq
        simp only [P_l, Finset.mem_filter] at hab₁ hab₂
        exact Prod.ext heq (hab₁.2.trans hab₂.2.symm)
      · intro a ha
        simp only [A2, Finset.mem_filter, Finset.mem_univ, true_and] at ha
        exact ⟨(a, i), by simp [P_l, P_all, ha], rfl⟩
    have hcard_r : P_r.card = B1.card := by
      refine Finset.card_bij (fun ab _ => ab.2) ?_ ?_ ?_
      · intro ab hab
        simp only [P_r, P_all, B1, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
          true_and] at hab ⊢
        rw [hab.2] at hab
        exact hab.1
      · intro ab₁ hab₁ ab₂ hab₂ heq
        simp only [P_r, Finset.mem_filter] at hab₁ hab₂
        exact Prod.ext (hab₁.2.trans hab₂.2.symm) heq
      · intro b hb
        simp only [B1, Finset.mem_filter, Finset.mem_univ, true_and] at hb
        exact ⟨(i, b), by simp [P_r, P_all, hb], rfl⟩
    change P_all.card = _
    rw [hpart, Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2,
      hcard_no, hcard_l, hcard_r]
    ring
  have hi_card : (i : ℕ) = A1.card + A2.card := by
    rw [← card_filter_lt_fin i]
    have hu : Finset.univ.filter (fun a : Fin (d + 2) => a < i) = A1 ∪ A2 := by
      ext a
      simp only [A1, A2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro ha
        rcases lt_or_gt_of_ne (fun h => ha.ne (σ.injective h)) with h | h
        · exact Or.inl ⟨ha, h⟩
        · exact Or.inr ⟨ha, h⟩
      · rintro (⟨ha, _⟩ | ⟨ha, _⟩) <;> exact ha
    have hd : Disjoint A1 A2 := by
      rw [Finset.disjoint_left]
      intro a h1 h2
      simp only [A1, A2, Finset.mem_filter] at h1 h2
      exact absurd (h1.2.2.trans h2.2.2) (lt_irrefl _)
    rw [hu, Finset.card_union_of_disjoint hd]
  have hσi_card : (σ i : ℕ) = A1.card + B1.card := by
    have h1 : (Finset.univ.filter (fun b : Fin (d + 2) => σ b < σ i)).card = (σ i : ℕ) := by
      rw [← card_filter_lt_fin (σ i)]
      refine Finset.card_bij (fun b _ => σ b) ?_ ?_ ?_
      · intro b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
        exact hb
      · intro b₁ _ b₂ _ heq
        exact σ.injective heq
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        exact ⟨σ.symm y, by simp [hy], by simp⟩
    rw [← h1]
    have hu : Finset.univ.filter (fun b : Fin (d + 2) => σ b < σ i) = A1 ∪ B1 := by
      ext b
      simp only [A1, B1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hb
        rcases lt_or_gt_of_ne (fun h => hb.ne (congrArg σ h)) with h | h
        · exact Or.inl ⟨h, hb⟩
        · exact Or.inr ⟨h, hb⟩
      · rintro (⟨_, hb⟩ | ⟨_, hb⟩) <;> exact hb
    have hd : Disjoint A1 B1 := by
      rw [Finset.disjoint_left]
      intro a h1 h2
      simp only [A1, B1, Finset.mem_filter] at h1 h2
      exact absurd (h1.2.1.trans h2.2.1) (lt_irrefl _)
    rw [hu, Finset.card_union_of_disjoint hd]
  omega

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowPert.PushHtpy
end
