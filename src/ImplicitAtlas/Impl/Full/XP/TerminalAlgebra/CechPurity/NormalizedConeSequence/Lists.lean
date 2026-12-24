import Mathlib

/-!
# Signs, alternating face sums and the prism operator on lists

`lsign` is the sign of the inversions of a list.  `bd` is the alternating sum over deleted
entries and `prism` is the prism operator between two vertex maps; `prism_bd` is the usual
simplicial homotopy identity, stated for arbitrary functions of lists.
-/

namespace ImplicitAtlas.Full.HA.CompactCech.NormConeSeq

section Sign
variable {R : Type} [CommRing R] {α β : Type} [LinearOrder α] [LinearOrder β]

def eps (a b : α) : R := if b < a then -1 else 1

def lsign : List α → R
  | [] => 1
  | a :: t => (t.map (fun b => (eps a b : R))).prod * lsign t

def kap (f : α → β) (a b : α) : R := eps a b * eps (f a) (f b)

def kprod (f : α → β) : List α → R
  | [] => 1
  | a :: t => (t.map (fun b => (kap f a b : R))).prod * kprod f t

theorem eps_mul_self (a b : α) : (eps a b : R) * eps a b = 1 := by
  unfold eps
  split_ifs <;> ring

theorem lsign_map (f : α → β) (l : List α) : (lsign (l.map f) : R) = lsign l * kprod f l := by
  induction l with
  | nil => simp [lsign, kprod]
  | cons a t ih =>
    have h : (t.map f).map (fun b => (eps (f a) b : R)) =
        t.map (fun b => (eps a b : R) * kap f a b) := by
      rw [List.map_map]
      refine List.map_congr_left fun b _ => ?_
      show (eps (f a) (f b) : R) = eps a b * (eps a b * eps (f a) (f b))
      rw [← mul_assoc, eps_mul_self, one_mul]
    simp only [List.map_cons, lsign, kprod, h, ih, List.prod_map_mul]
    ring

theorem kap_comm (f : α → β) {a b : α} (h : a ≠ b → f a ≠ f b) :
    (kap f a b : R) = kap f b a := by
  by_cases e : a = b
  · rw [e]
  · have e' := h e
    unfold kap eps
    rcases lt_or_gt_of_ne e with h1 | h1 <;> rcases lt_or_gt_of_ne e' with h2 | h2 <;>
      simp [h1, h2, not_lt_of_gt h1, not_lt_of_gt h2]

theorem kprod_perm (f : α → β) {l l' : List α} (h : l.Perm l')
    (inj : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) : (kprod f l : R) = kprod f l' := by
  induction h with
  | nil => rfl
  | cons x h ih =>
    simp only [kprod]
    rw [(h.map _).prod_eq, ih (fun a ha b hb => inj a (List.mem_cons_of_mem _ ha) b
      (List.mem_cons_of_mem _ hb))]
  | swap x y l =>
    simp only [kprod, List.map_cons, List.prod_cons]
    rw [kap_comm f (a := y) (b := x) (fun ne e => ne (inj y (by simp) x (by simp) e))]
    ring
  | trans h1 _ ih1 ih2 =>
    rw [ih1 inj, ih2 (fun a ha b hb => inj a (h1.mem_iff.2 ha) b (h1.mem_iff.2 hb))]

theorem lsign_sorted {l : List α} (h : l.Pairwise (· < ·)) : (lsign l : R) = 1 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [List.pairwise_cons] at h
    have : (t.map (fun b => (eps a b : R))).prod = 1 := by
      refine List.prod_eq_one fun x hx => ?_
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
      simp [eps, not_lt_of_gt (h.1 b hb)]
    simp only [lsign, this, ih h.2, one_mul]

theorem sort_toFinset_of_sorted [DecidableEq α] {l : List α} (h : l.Pairwise (· < ·)) :
    l.toFinset.sort (· ≤ ·) = l := by
  refine List.eq_of_perm_of_sorted (r := (· ≤ ·)) ?_ (Finset.sort_sorted _ _) (h.imp le_of_lt)
  exact (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) (h.imp ne_of_lt)).2 fun a => by simp

theorem nodup_of_card [DecidableEq α] {l : List α} (h : l.toFinset.card = l.length) : l.Nodup := by
  rw [List.card_toFinset] at h
  exact List.dedup_eq_self.1 (l.dedup_sublist.eq_of_length h)

end Sign

section Prism
variable {α β M N : Type*} [AddCommGroup M] [AddCommGroup N]

/-- The alternating sum of `φ` over the lists obtained by deleting one entry. -/
def bd : List α → (List α → M) → M
  | [], _ => 0
  | a :: l, φ => φ l - bd l (fun s => φ (a :: s))

/-- The prism operator between the vertex maps `u` and `v`. -/
def prism (u v : α → β) : List α → (List β → M) → M
  | [], _ => 0
  | a :: l, φ => φ (u a :: v a :: l.map v) - prism u v l (fun s => φ (u a :: s))

theorem bd_hom (g : M →+ N) (l : List α) (φ : List α → M) :
    g (bd l φ) = bd l (fun s => g (φ s)) := by
  induction l generalizing φ with
  | nil => exact map_zero g
  | cons a l ih => simp only [bd, map_sub, ih]

theorem bd_congr {l : List α} {φ ψ : List α → M} (h : ∀ s, s.Sublist l → φ s = ψ s) :
    bd l φ = bd l ψ := by
  induction l generalizing φ ψ with
  | nil => rfl
  | cons a l ih =>
    simp only [bd]
    rw [h l (List.sublist_cons_self a l),
      ih (φ := fun s => φ (a :: s)) (ψ := fun s => ψ (a :: s)) (fun s hs => h (a :: s) (hs.cons₂ a))]

theorem bd_map (g : α → β) (l : List α) (φ : List β → M) :
    bd (l.map g) φ = bd l (fun s => φ (s.map g)) := by
  induction l generalizing φ with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, bd, ih]

theorem bd_sub (l : List α) (φ ψ : List α → M) :
    bd l (fun s => φ s - ψ s) = bd l φ - bd l ψ := by
  induction l generalizing φ ψ with
  | nil => simp [bd]
  | cons a l ih =>
    simp only [bd]
    rw [ih (fun s => φ (a :: s)) (fun s => ψ (a :: s))]
    abel

theorem prism_hom (g : M →+ N) (u v : α → β) (l : List α) (φ : List β → M) :
    g (prism u v l φ) = prism u v l (fun s => g (φ s)) := by
  induction l generalizing φ with
  | nil => exact map_zero g
  | cons a l ih => simp only [prism, map_sub, ih]

theorem prism_add (u v : α → β) (l : List α) (φ ψ : List β → M) :
    prism u v l (fun s => φ s + ψ s) = prism u v l φ + prism u v l ψ := by
  induction l generalizing φ ψ with
  | nil => simp [prism]
  | cons a l ih =>
    simp only [prism]
    rw [ih (fun s => φ (u a :: s)) (fun s => ψ (u a :: s))]
    abel

theorem prism_sub (u v : α → β) (l : List α) (φ ψ : List β → M) :
    prism u v l (fun s => φ s - ψ s) = prism u v l φ - prism u v l ψ := by
  induction l generalizing φ ψ with
  | nil => simp [prism]
  | cons a l ih =>
    simp only [prism]
    rw [ih (fun s => φ (u a :: s)) (fun s => ψ (u a :: s))]
    abel

theorem prism_congr (u v : α → β) {l : List α} {φ ψ : List β → M}
    (h : ∀ s : List β, s.length = l.length + 1 → (∀ b ∈ s, ∃ a ∈ l, b = u a ∨ b = v a) →
      φ s = ψ s) : prism u v l φ = prism u v l ψ := by
  induction l generalizing φ ψ with
  | nil => rfl
  | cons a l ih =>
    have h1 : φ (u a :: v a :: l.map v) = ψ (u a :: v a :: l.map v) := by
      refine h _ (by simp) (fun b hb => ?_)
      simp only [List.mem_cons, List.mem_map] at hb
      rcases hb with rfl | rfl | ⟨c, hc, rfl⟩
      · exact ⟨a, by simp, Or.inl rfl⟩
      · exact ⟨a, by simp, Or.inr rfl⟩
      · exact ⟨c, List.mem_cons_of_mem _ hc, Or.inr rfl⟩
    have h2 : prism u v l (fun s => φ (u a :: s)) = prism u v l (fun s => ψ (u a :: s)) := by
      refine ih (φ := fun s => φ (u a :: s)) (ψ := fun s => ψ (u a :: s)) (fun s hs hm => ?_)
      refine h (u a :: s) (by simp [hs]) (fun b hb => ?_)
      rcases List.mem_cons.1 hb with rfl | hb
      · exact ⟨a, by simp, Or.inl rfl⟩
      · obtain ⟨c, hc, hc'⟩ := hm b hb
        exact ⟨c, List.mem_cons_of_mem _ hc, hc'⟩
    simp only [prism]
    rw [h1, h2]

theorem prism_bd (u v : α → β) (l : List α) (φ : List β → M) :
    prism u v l (fun s => bd s φ) + bd l (fun t => prism u v t φ) =
      φ (l.map v) - φ (l.map u) := by
  induction l generalizing φ with
  | nil => simp [prism, bd]
  | cons a l ih =>
    have h1 : prism u v l (fun s => bd (u a :: s) φ) =
        prism u v l φ - prism u v l (fun s => bd s (fun t => φ (u a :: t))) := by
      rw [← prism_sub]
      rfl
    have h2 : bd l (fun t => prism u v (a :: t) φ) =
        bd (l.map v) (fun s => φ (u a :: v a :: s)) -
          bd l (fun t => prism u v t (fun s => φ (u a :: s))) := by
      rw [bd_map, ← bd_sub]
      rfl
    have h3 := ih (fun t => φ (u a :: t))
    have h4 : prism u v l (fun s => bd s (fun t => φ (u a :: t))) =
        φ (u a :: l.map v) - φ (u a :: l.map u) -
          bd l (fun t => prism u v t (fun s => φ (u a :: s))) := by
      rw [← h3]
      abel
    rw [show prism u v (a :: l) (fun s => bd s φ) =
        bd (u a :: v a :: l.map v) φ - prism u v l (fun s => bd (u a :: s) φ) from rfl,
      show bd (a :: l) (fun t => prism u v t φ) =
        prism u v l φ - bd l (fun t => prism u v (a :: t) φ) from rfl,
      show bd (u a :: v a :: l.map v) φ = φ (v a :: l.map v) -
        (φ (u a :: l.map v) - bd (l.map v) (fun s => φ (u a :: v a :: s))) from rfl,
      h1, h2, h4, List.map_cons, List.map_cons]
    abel

theorem sum_sorted {α R M : Type*} [LinearOrder α] [DecidableEq α] [CommRing R] [AddCommGroup M] [Module R M]
    (l : List α) (hl : l.Pairwise (· < ·)) (φ : Finset α → M) :
    ∑ a ∈ l.toFinset, ((-1 : R) ^ (l.toFinset.filter (fun b => b < a)).card) •
      φ (l.toFinset.erase a) = bd l (fun t => φ t.toFinset) := by
  induction l generalizing φ with
  | nil => simp [bd]
  | cons b t ih =>
    rw [List.pairwise_cons] at hl
    have hb : b ∉ t.toFinset := fun h => lt_irrefl b (hl.1 b (List.mem_toFinset.1 h))
    rw [List.toFinset_cons, Finset.sum_insert hb]
    have h0 : (insert b t.toFinset).filter (fun c => c < b) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro c hc
      rcases Finset.mem_insert.1 hc with rfl | hc
      · exact lt_irrefl _
      · exact not_lt_of_gt (hl.1 c (List.mem_toFinset.1 hc))
    have h1 : ∀ a ∈ t.toFinset,
        ((-1 : R) ^ ((insert b t.toFinset).filter (fun c => c < a)).card) •
          φ ((insert b t.toFinset).erase a) =
        -(((-1 : R) ^ (t.toFinset.filter (fun c => c < a)).card) •
          φ (insert b (t.toFinset.erase a))) := by
      intro a ha
      have hba : b < a := hl.1 a (List.mem_toFinset.1 ha)
      rw [Finset.filter_insert, if_pos hba,
        Finset.card_insert_of_not_mem (fun h => hb (Finset.mem_filter.1 h).1),
        Finset.erase_insert_of_ne (ne_of_lt hba), pow_succ, mul_neg_one, neg_smul]
    rw [h0, Finset.card_empty, pow_zero, one_smul, Finset.erase_insert hb,
      Finset.sum_congr rfl h1, Finset.sum_neg_distrib, ih hl.2 (fun S => φ (insert b S)),
      ← sub_eq_add_neg]
    show _ = φ t.toFinset - bd t (fun s => φ (b :: s).toFinset)
    simp only [List.toFinset_cons]

end Prism
end ImplicitAtlas.Full.HA.CompactCech.NormConeSeq
