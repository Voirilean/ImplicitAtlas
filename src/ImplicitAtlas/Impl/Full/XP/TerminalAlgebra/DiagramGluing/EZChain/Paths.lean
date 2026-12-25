import ImplicitAtlas.Specs.Full.HA.HomotopyTensor

/-!
Combinatorics of lattice paths (shuffles) used in the chain-map identity of the
Eilenberg–Zilber map (Pardon, Appendix A.7, (A.7.2)).

A lattice path is determined by its first coordinate `sv π : ℕ → ℕ`.  A vertex of a path is
either a *corner* (the two adjacent steps differ; deleting it gives the same face as the path
with the two steps swapped), or it carries a unique first coordinate, or a unique second
coordinate (deleting it gives a lattice path of one dimension less).
-/

noncomputable section

namespace ImplicitAtlas.Full.XP.EZ

open ImplicitAtlas.Full.HA

open scoped Classical

variable {p q : ℕ}

theorem step_mono (s : ℕ → ℕ) {N : ℕ} (hs : ∀ k < N, s (k + 1) = s k ∨ s (k + 1) = s k + 1)
    {k l : ℕ} (hkl : k ≤ l) (hl : l ≤ N) : s k ≤ s l ∧ s l + k ≤ s k + l := by
  induction l, hkl using Nat.le_induction with
  | base => exact ⟨le_rfl, le_rfl⟩
  | succ l hkl ih =>
    have h1 := ih (by omega)
    have h2 := hs l (by omega)
    omega

/-- The first coordinate of the `k`-th vertex of a lattice path. -/
def sv (π : LatticePath p q) (k : ℕ) : ℕ :=
  if h : k < p + q + 1 then (π.pos ⟨k, h⟩).1.val else p

theorem sv_of_lt (π : LatticePath p q) {k : ℕ} (h : k < p + q + 1) :
    sv π k = (π.pos ⟨k, h⟩).1.val := dif_pos h

theorem sv_zero (π : LatticePath p q) : sv π 0 = 0 := by
  rw [sv_of_lt π (by omega : 0 < p + q + 1)]
  have : (⟨0, by omega⟩ : Fin (p + q + 1)) = 0 := rfl
  rw [this, π.start]
  rfl

theorem sv_last (π : LatticePath p q) : sv π (p + q) = p := by
  rw [sv_of_lt π (by omega : p + q < p + q + 1)]
  have : (⟨p + q, by omega⟩ : Fin (p + q + 1)) = Fin.last (p + q) := rfl
  rw [this, π.stop]
  rfl

theorem pos_step (π : LatticePath p q) {k : ℕ} (h : k < p + q) :
    (sv π (k + 1) = sv π k + 1 ∧
        (π.pos ⟨k + 1, by omega⟩).2.val = (π.pos ⟨k, by omega⟩).2.val) ∨
      (sv π (k + 1) = sv π k ∧
        (π.pos ⟨k + 1, by omega⟩).2.val = (π.pos ⟨k, by omega⟩).2.val + 1) := by
  rw [sv_of_lt π (by omega : k + 1 < p + q + 1), sv_of_lt π (by omega : k < p + q + 1)]
  exact π.step ⟨k, h⟩

theorem sv_step (π : LatticePath p q) :
    ∀ k < p + q, sv π (k + 1) = sv π k ∨ sv π (k + 1) = sv π k + 1 :=
  fun k h => by rcases pos_step π h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega

theorem sv_mono (π : LatticePath p q) {k l : ℕ} (hkl : k ≤ l) (hl : l ≤ p + q) :
    sv π k ≤ sv π l ∧ sv π l + k ≤ sv π k + l := step_mono _ (sv_step π) hkl hl

theorem sv_le (π : LatticePath p q) {k : ℕ} (hk : k ≤ p + q) :
    sv π k ≤ k ∧ sv π k ≤ p ∧ k ≤ sv π k + q := by
  have h1 := sv_mono π (Nat.zero_le k) hk
  have h2 := sv_mono π hk le_rfl
  rw [sv_zero] at h1
  rw [sv_last] at h2
  omega

theorem pos_snd (π : LatticePath p q) (k : ℕ) (h : k < p + q + 1) :
    (π.pos ⟨k, h⟩).2.val + sv π k = k := by
  induction k with
  | zero =>
    have : (⟨0, h⟩ : Fin (p + q + 1)) = 0 := rfl
    rw [this, π.start, sv_zero]
    rfl
  | succ k ih =>
    have hk : k < p + q := by omega
    have := ih (by omega)
    rcases pos_step π hk with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

theorem pos_fst_val (π : LatticePath p q) (j : Fin (p + q + 1)) :
    (π.pos j).1.val = sv π j.val := (sv_of_lt π j.isLt).symm

theorem pos_snd_val (π : LatticePath p q) (j : Fin (p + q + 1)) :
    (π.pos j).2.val = j.val - sv π j.val := by
  have := pos_snd π j.val j.isLt
  simp only [Fin.eta] at this
  omega

theorem path_ext {π π' : LatticePath p q} (h : ∀ k ≤ p + q, sv π k = sv π' k) : π = π' := by
  have hpos : π.pos = π'.pos := by
    funext j
    have hj := j.isLt
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · rw [pos_fst_val, pos_fst_val, h _ (by omega)]
    · rw [pos_snd_val, pos_snd_val, h _ (by omega)]
  cases π
  cases π'
  cases hpos
  rfl

/-- A lattice path from its first coordinate. -/
def ofS (s : ℕ → ℕ) (h0 : s 0 = 0) (hl : s (p + q) = p)
    (hs : ∀ k < p + q, s (k + 1) = s k ∨ s (k + 1) = s k + 1) : LatticePath p q where
  pos j := (⟨s j.val, by
      have hj := j.isLt
      have := step_mono s hs (show j.val ≤ p + q by omega) le_rfl
      omega⟩,
    ⟨j.val - s j.val, by
      have hj := j.isLt
      have := step_mono s hs (show j.val ≤ p + q by omega) le_rfl
      omega⟩)
  start := by
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · exact h0
    · show 0 - s 0 = 0
      omega
  stop := by
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · exact hl
    · show p + q - s (p + q) = q
      omega
  step k := by
    have hk := k.isLt
    have h1 := step_mono s hs (Nat.zero_le k.val) (show k.val ≤ p + q by omega)
    have h2 := hs k.val k.isLt
    show (s (k.val + 1) = s k.val + 1 ∧ k.val + 1 - s (k.val + 1) = k.val - s k.val) ∨
      (s (k.val + 1) = s k.val ∧ k.val + 1 - s (k.val + 1) = k.val - s k.val + 1)
    omega

theorem sv_ofS (s : ℕ → ℕ) (h0 : s 0 = 0) (hl : s (p + q) = p)
    (hs : ∀ k < p + q, s (k + 1) = s k ∨ s (k + 1) = s k + 1) {k : ℕ} (hk : k ≤ p + q) :
    sv (ofS s h0 hl hs) k = s k := by
  rw [sv_of_lt _ (show k < p + q + 1 by omega)]
  rfl

/-! ### The inversion count -/

theorem invCount_eq (π : LatticePath p q) :
    π.invCount = ∑ k ∈ Finset.range (p + q), if sv π (k + 1) = sv π k then sv π k else 0 := by
  unfold LatticePath.invCount
  rw [← Fin.sum_univ_eq_sum_range (fun k => if sv π (k + 1) = sv π k then sv π k else 0)]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk := k.isLt
  have h1 : (π.pos k.succ).2.val = k.val + 1 - sv π (k.val + 1) := pos_snd_val π k.succ
  have h2 : (π.pos k.castSucc).2.val = k.val - sv π k.val := pos_snd_val π k.castSucc
  have h3 : (π.pos k.castSucc).1.val = sv π k.val := pos_fst_val π k.castSucc
  have h4 := sv_step π k.val k.isLt
  have h5 := (sv_le π (show k.val ≤ p + q by omega)).1
  rw [h1, h2, h3]
  by_cases h : sv π (k.val + 1) = sv π k.val
  · rw [if_pos h, if_pos (by omega)]
  · rw [if_neg h, if_neg (by omega)]

theorem two_inv (π : LatticePath p q) :
    2 * π.invCount + p * (p + 1) = 2 * ∑ k ∈ Finset.range (p + q + 1), sv π k := by
  have key : ∀ N, N ≤ p + q →
      2 * (∑ k ∈ Finset.range N, if sv π (k + 1) = sv π k then sv π k else 0)
        + sv π N * (sv π N + 1) = 2 * ∑ k ∈ Finset.range (N + 1), sv π k := by
    intro N
    induction N with
    | zero => intro _; simp [sv_zero]
    | succ N ih =>
      intro hN
      have h1 := ih (by omega)
      rw [Finset.sum_range_succ (n := N + 1), Finset.sum_range_succ
        (f := fun k => if sv π (k + 1) = sv π k then sv π k else 0)]
      rcases sv_step π N (by omega) with h | h
      · rw [if_pos h, h]
        nlinarith
      · rw [if_neg (by omega), h]
        nlinarith
  have := key (p + q) le_rfl
  rw [sv_last] at this
  rw [invCount_eq]
  exact this

theorem neg_pow_eq_of (R : Type) [CommRing R] {a b : ℕ} (c d : ℕ) (h : a + 2 * c = b + 2 * d) :
    (-1 : R) ^ a = (-1) ^ b := by
  have := congrArg (fun n => (-1 : R) ^ n) h
  simpa only [pow_add, pow_mul, neg_one_sq, one_pow, mul_one] using this

/-! ### Vertex types -/

def Cn (π : LatticePath p q) (k : ℕ) : Prop :=
  0 < k ∧ k < p + q ∧ sv π (k - 1) + sv π (k + 1) ≠ 2 * sv π k

def SU (π : LatticePath p q) (k : ℕ) : Prop :=
  (k = 0 ∨ sv π k = sv π (k - 1) + 1) ∧ (k = p + q ∨ sv π (k + 1) = sv π k + 1)

def TU (π : LatticePath p q) (k : ℕ) : Prop :=
  (k = 0 ∨ sv π k = sv π (k - 1)) ∧ (k = p + q ∨ sv π (k + 1) = sv π k)

theorem trichotomy (π : LatticePath p q) {k : ℕ} (hN : p + q ≠ 0) (hk : k ≤ p + q) :
    (Cn π k ∧ ¬SU π k ∧ ¬TU π k) ∨ (¬Cn π k ∧ SU π k ∧ ¬TU π k) ∨
      (¬Cn π k ∧ ¬SU π k ∧ TU π k) := by
  unfold Cn SU TU
  have h1 : 0 < k → sv π k = sv π (k - 1) ∨ sv π k = sv π (k - 1) + 1 := fun h => by
    have := sv_step π (k - 1) (by omega)
    rwa [show k - 1 + 1 = k by omega] at this
  have h2 : k < p + q → sv π (k + 1) = sv π k ∨ sv π (k + 1) = sv π k + 1 := sv_step π k
  rcases Nat.eq_zero_or_pos k with h0 | h0
  · have := h2 (by omega)
    omega
  · rcases Nat.lt_or_ge k (p + q) with h | h
    · have := h2 h
      have := h1 h0
      omega
    · have := h1 h0
      omega

/-! ### Swapping a corner -/

def swapS (π : LatticePath p q) (k j : ℕ) : ℕ :=
  if j = k then sv π (k - 1) + sv π (k + 1) - sv π k else sv π j

theorem corner_facts {π : LatticePath p q} {k : ℕ} (h : Cn π k) :
    (sv π k = sv π (k - 1) ∧ sv π (k + 1) = sv π k + 1) ∨
      (sv π k = sv π (k - 1) + 1 ∧ sv π (k + 1) = sv π k) := by
  have h0 := h.1
  have h1 := h.2.1
  have h2 := h.2.2
  have a := sv_step π (k - 1) (by omega)
  rw [show k - 1 + 1 = k by omega] at a
  have b := sv_step π k h1
  omega

def swapP (π : LatticePath p q) (k : ℕ) (h : Cn π k) : LatticePath p q :=
  ofS (swapS π k)
    (by
      unfold swapS
      rw [if_neg (by have := h.1; omega)]
      exact sv_zero π)
    (by
      unfold swapS
      rw [if_neg (by have := h.2.1; omega)]
      exact sv_last π)
    (by
      intro j hj
      have h0 := h.1
      have h1 := h.2.1
      have c := corner_facts h
      unfold swapS
      by_cases e1 : j + 1 = k
      · rw [if_pos e1, if_neg (by omega : j ≠ k)]
        have : j = k - 1 := by omega
        rw [this]
        omega
      · rw [if_neg e1]
        by_cases e2 : j = k
        · rw [if_pos e2]
          have : j + 1 = k + 1 := by omega
          rw [this]
          omega
        · rw [if_neg e2]
          exact sv_step π j hj)

theorem sv_swap (π : LatticePath p q) (k : ℕ) (h : Cn π k) {j : ℕ} (hj : j ≤ p + q) :
    sv (swapP π k h) j = swapS π k j := sv_ofS _ _ _ _ hj

theorem swapS_self (π : LatticePath p q) (k : ℕ) (h : Cn π k) :
    swapS π k k = sv π k + 1 ∨ swapS π k k + 1 = sv π k := by
  unfold swapS
  rw [if_pos rfl]
  have c := corner_facts h
  omega

theorem swapS_ne (π : LatticePath p q) (k : ℕ) {j : ℕ} (h : j ≠ k) : swapS π k j = sv π j :=
  if_neg h

theorem cn_swap (π : LatticePath p q) (k : ℕ) (h : Cn π k) : Cn (swapP π k h) k := by
  have h0 := h.1
  have h1 := h.2.1
  refine ⟨h0, h1, ?_⟩
  rw [sv_swap π k h (by omega : k - 1 ≤ p + q), sv_swap π k h (by omega : k + 1 ≤ p + q),
    sv_swap π k h (by omega : k ≤ p + q), swapS_ne π k (by omega : k - 1 ≠ k),
    swapS_ne π k (by omega : k + 1 ≠ k)]
  have c := corner_facts h
  have d := swapS_self π k h
  omega

theorem swap_swap (π : LatticePath p q) (k : ℕ) (h : Cn π k) (h' : Cn (swapP π k h) k) :
    swapP (swapP π k h) k h' = π := by
  have h0 := h.1
  have h1 := h.2.1
  refine path_ext fun j hj => ?_
  rw [sv_swap _ k h' hj]
  unfold swapS
  by_cases e : j = k
  · rw [if_pos e, sv_swap π k h (by omega : k - 1 ≤ p + q),
      sv_swap π k h (by omega : k + 1 ≤ p + q), sv_swap π k h (by omega : k ≤ p + q),
      swapS_ne π k (by omega : k - 1 ≠ k), swapS_ne π k (by omega : k + 1 ≠ k), e]
    have c := corner_facts h
    unfold swapS
    rw [if_pos rfl]
    omega
  · rw [if_neg e, sv_swap π k h hj, swapS_ne π k e]

theorem swap_ne (π : LatticePath p q) (k : ℕ) (h : Cn π k) : swapP π k h ≠ π := by
  intro e
  have h1 := h.2.1
  have a := sv_swap π k h (by omega : k ≤ p + q)
  rw [e] at a
  have d := swapS_self π k h
  omega

theorem inv_swap (π : LatticePath p q) (k : ℕ) (h : Cn π k) :
    (swapP π k h).invCount = π.invCount + 1 ∨ (swapP π k h).invCount + 1 = π.invCount := by
  have h1 := h.2.1
  have hk : k ∈ Finset.range (p + q + 1) := Finset.mem_range.2 (by omega)
  have e1 : ∑ j ∈ Finset.range (p + q + 1), sv (swapP π k h) j
      = ∑ j ∈ Finset.range (p + q + 1), swapS π k j :=
    Finset.sum_congr rfl fun j hj => sv_swap π k h (by have := Finset.mem_range.1 hj; omega)
  have e2 := Finset.sum_erase_add _ (swapS π k) hk
  have e3 := Finset.sum_erase_add _ (sv π) hk
  have e4 : ∑ j ∈ (Finset.range (p + q + 1)).erase k, swapS π k j
      = ∑ j ∈ (Finset.range (p + q + 1)).erase k, sv π j :=
    Finset.sum_congr rfl fun j hj => swapS_ne π k (Finset.mem_erase.1 hj).1
  have a := two_inv (swapP π k h)
  have b := two_inv π
  have d := swapS_self π k h
  omega

/-! ### Deleting a vertex with a unique first coordinate -/

/-- The position at which a vertex with first coordinate `a` is inserted. -/
def insIdx (π : LatticePath p q) (a : ℕ) : ℕ :=
  Nat.find (p := fun j => j = p + q + 1 ∨ a ≤ sv π j) ⟨p + q + 1, Or.inl rfl⟩

theorem insIdx_le (π : LatticePath p q) (a : ℕ) : insIdx π a ≤ p + q + 1 :=
  Nat.find_min' _ (Or.inl rfl)

theorem sv_lt_of_lt_insIdx (π : LatticePath p q) (a : ℕ) {j : ℕ} (h : j < insIdx π a) :
    sv π j < a := by
  have h' := Nat.find_min _ h
  exact lt_of_not_ge fun c => h' (Or.inr c)

theorem le_sv_of_insIdx_le (π : LatticePath p q) (a : ℕ) {j : ℕ} (h : insIdx π a ≤ j)
    (hj : j ≤ p + q) : a ≤ sv π j := by
  have h1 : insIdx π a = p + q + 1 ∨ a ≤ sv π (insIdx π a) :=
    Nat.find_spec (p := fun j => j = p + q + 1 ∨ a ≤ sv π j) ⟨p + q + 1, Or.inl rfl⟩
  rcases h1 with h1 | h1
  · omega
  · exact h1.trans (sv_mono π h hj).1

theorem insIdx_prev (π : LatticePath p q) (a : ℕ) (ha : a ≤ p + 1) (h : 0 < insIdx π a) :
    sv π (insIdx π a - 1) + 1 = a := by
  have h1 := sv_lt_of_lt_insIdx π a (j := insIdx π a - 1) (by omega)
  have hk := insIdx_le π a
  by_cases c : insIdx π a ≤ p + q
  · have h2 := le_sv_of_insIdx_le π a le_rfl c
    have h3 := sv_step π (insIdx π a - 1) (by omega)
    rw [show insIdx π a - 1 + 1 = insIdx π a by omega] at h3
    omega
  · have e : insIdx π a - 1 = p + q := by omega
    rw [e, sv_last] at h1 ⊢
    omega

theorem insIdx_at (π : LatticePath p q) (a : ℕ) (ha : a ≤ p + 1) (h : insIdx π a ≤ p + q) :
    sv π (insIdx π a) = a := by
  have h2 := le_sv_of_insIdx_le π a le_rfl h
  rcases Nat.eq_zero_or_pos (insIdx π a) with c | c
  · rw [c, sv_zero] at h2 ⊢
    omega
  · have h3 := insIdx_prev π a ha c
    have h4 := sv_step π (insIdx π a - 1) (by omega)
    rw [show insIdx π a - 1 + 1 = insIdx π a by omega] at h4
    omega

def sInsS (π : LatticePath p q) (a j : ℕ) : ℕ :=
  if j < insIdx π a then sv π j else if j = insIdx π a then a else sv π (j - 1) + 1

theorem sInsS_lt (π : LatticePath p q) (a : ℕ) {j : ℕ} (h : j < insIdx π a) :
    sInsS π a j = sv π j := if_pos h

theorem sInsS_eq (π : LatticePath p q) (a : ℕ) {j : ℕ} (h : j = insIdx π a) :
    sInsS π a j = a := by
  unfold sInsS
  rw [if_neg (by omega), if_pos h]

theorem sInsS_gt (π : LatticePath p q) (a : ℕ) {j : ℕ} (h : insIdx π a < j) :
    sInsS π a j = sv π (j - 1) + 1 := by
  unfold sInsS
  rw [if_neg (by omega), if_neg (by omega)]

def sIns (π : LatticePath p q) (a : ℕ) (ha : a ≤ p + 1) : LatticePath (p + 1) q :=
  ofS (sInsS π a)
    (by
      rcases Nat.eq_zero_or_pos (insIdx π a) with c | c
      · have h := le_sv_of_insIdx_le π a (j := 0) (by omega) (by omega)
        rw [sv_zero] at h
        rw [sInsS_eq π a c.symm]
        omega
      · rw [sInsS_lt π a c, sv_zero])
    (by
      have hk := insIdx_le π a
      rcases lt_trichotomy (p + 1 + q) (insIdx π a) with c | c | c
      · omega
      · have h := sv_lt_of_lt_insIdx π a (j := p + q) (by omega)
        rw [sv_last] at h
        rw [sInsS_eq π a c]
        omega
      · rw [sInsS_gt π a c, show p + 1 + q - 1 = p + q by omega, sv_last])
    (by
      intro j hj
      have hk := insIdx_le π a
      rcases lt_trichotomy (j + 1) (insIdx π a) with c | c | c
      · rw [sInsS_lt π a c, sInsS_lt π a (show j < insIdx π a by omega)]
        exact sv_step π j (by omega)
      · have h := insIdx_prev π a ha (by omega)
        rw [show insIdx π a - 1 = j by omega] at h
        rw [sInsS_eq π a c, sInsS_lt π a (show j < insIdx π a by omega)]
        omega
      · rcases eq_or_lt_of_le (show insIdx π a ≤ j by omega) with e | e
        · have h := insIdx_at π a ha (by omega)
          rw [sInsS_gt π a c, sInsS_eq π a e.symm, show j + 1 - 1 = insIdx π a by omega, h]
          omega
        · rw [sInsS_gt π a c, sInsS_gt π a e, show j + 1 - 1 = j - 1 + 1 by omega]
          have := sv_step π (j - 1) (by omega)
          omega)

theorem sv_sIns (π : LatticePath p q) (a : ℕ) (ha : a ≤ p + 1) {j : ℕ} (hj : j ≤ p + 1 + q) :
    sv (sIns π a ha) j = sInsS π a j := sv_ofS _ _ _ _ hj

theorem su_sIns (π : LatticePath p q) (a : ℕ) (ha : a ≤ p + 1) :
    SU (sIns π a ha) (insIdx π a) := by
  have hk := insIdx_le π a
  refine ⟨?_, ?_⟩
  · rcases Nat.eq_zero_or_pos (insIdx π a) with c | c
    · exact Or.inl c
    · refine Or.inr ?_
      rw [sv_sIns π a ha (by omega), sv_sIns π a ha (by omega), sInsS_eq π a rfl,
        sInsS_lt π a (by omega), insIdx_prev π a ha c]
  · by_cases c : insIdx π a = p + 1 + q
    · exact Or.inl c
    · refine Or.inr ?_
      rw [sv_sIns π a ha (by omega), sv_sIns π a ha (by omega), sInsS_eq π a rfl,
        sInsS_gt π a (by omega), show insIdx π a + 1 - 1 = insIdx π a by omega,
        insIdx_at π a ha (by omega)]

theorem sDel_aux0 {π : LatticePath (p + 1) q} {k : ℕ} (h : SU π k) :
    (if 0 < k then sv π 0 else sv π (0 + 1) - 1) = 0 := by
  by_cases c : 0 < k
  · rw [if_pos c, sv_zero]
  · rw [if_neg c]
    have h2 := h.2
    have k0 : k = 0 := by omega
    subst k0
    rw [sv_zero] at h2
    omega

def sDel (π : LatticePath (p + 1) q) (k : ℕ) (hk : k ≤ p + 1 + q) (h : SU π k) :
    LatticePath p q :=
  ofS (fun j => if j < k then sv π j else sv π (j + 1) - 1)
    (sDel_aux0 h)
    (by
      have h1 := h.1
      show (if p + q < k then sv π (p + q) else sv π (p + q + 1) - 1) = p
      by_cases c : p + q < k
      · rw [if_pos c]
        have e : k = p + 1 + q := by omega
        have a := sv_last π
        rw [← e] at a
        rw [show k - 1 = p + q by omega] at h1
        omega
      · rw [if_neg c, show p + q + 1 = p + 1 + q by omega, sv_last]
        omega)
    (by
      intro j hj
      have h1 := h.1
      have h2 := h.2
      show (if j + 1 < k then sv π (j + 1) else sv π (j + 1 + 1) - 1)
          = (if j < k then sv π j else sv π (j + 1) - 1) ∨
        (if j + 1 < k then sv π (j + 1) else sv π (j + 1 + 1) - 1)
          = (if j < k then sv π j else sv π (j + 1) - 1) + 1
      rcases lt_trichotomy (j + 1) k with c | c | c
      · rw [if_pos c, if_pos (show j < k by omega)]
        exact sv_step π j (by omega)
      · rw [if_neg (show ¬ j + 1 < k by omega), if_pos (show j < k by omega)]
        rw [show k - 1 = j by omega] at h1
        rw [show j + 1 + 1 = k + 1 by omega]
        omega
      · rw [if_neg (show ¬ j + 1 < k by omega), if_neg (show ¬ j < k by omega)]
        have m := (sv_mono π (show k + 1 ≤ j + 1 by omega) (by omega)).1
        have s := sv_step π (j + 1) (by omega)
        omega)

theorem sv_sDel (π : LatticePath (p + 1) q) (k : ℕ) (hk : k ≤ p + 1 + q) (h : SU π k)
    {j : ℕ} (hj : j ≤ p + q) :
    sv (sDel π k hk h) j = if j < k then sv π j else sv π (j + 1) - 1 := sv_ofS _ _ _ _ hj

theorem insIdx_sDel (π : LatticePath (p + 1) q) (k : ℕ) (hk : k ≤ p + 1 + q) (h : SU π k) :
    insIdx (sDel π k hk h) (sv π k) = k := by
  unfold insIdx
  rw [Nat.find_eq_iff]
  refine ⟨?_, fun j hj => ?_⟩
  · by_cases c : k = p + q + 1
    · exact Or.inl c
    · refine Or.inr ?_
      have h2 := h.2
      rw [sv_sDel π k hk h (by omega), if_neg (lt_irrefl k)]
      omega
  · rintro (c | c)
    · omega
    · have h1 := h.1
      rw [sv_sDel π k hk h (by omega), if_pos hj] at c
      have m := (sv_mono π (show j ≤ k - 1 by omega) (by omega)).1
      omega

theorem sv_le_succ (π : LatticePath (p + 1) q) (k : ℕ) (hk : k ≤ p + 1 + q) :
    sv π k ≤ p + 1 := (sv_le π hk).2.1

theorem sIns_sDel (π : LatticePath (p + 1) q) (k : ℕ) (hk : k ≤ p + 1 + q) (h : SU π k)
    (ha : sv π k ≤ p + 1) : sIns (sDel π k hk h) (sv π k) ha = π := by
  have e := insIdx_sDel π k hk h
  refine path_ext fun j hj => ?_
  rw [sv_sIns _ _ _ hj]
  rcases lt_trichotomy j k with c | c | c
  · rw [sInsS_lt _ _ (by rw [e]; exact c), sv_sDel π k hk h (by omega), if_pos c]
  · rw [sInsS_eq _ _ (by rw [e]; exact c), c]
  · rw [sInsS_gt _ _ (by rw [e]; exact c), sv_sDel π k hk h (by omega),
      if_neg (show ¬ j - 1 < k by omega), show j - 1 + 1 = j by omega]
    have h2 := h.2
    have m := (sv_mono π (show k + 1 ≤ j by omega) hj).1
    omega

theorem sDel_sIns (π : LatticePath p q) (a : ℕ) (ha : a ≤ p + 1)
    (hk : insIdx π a ≤ p + 1 + q) (h : SU (sIns π a ha) (insIdx π a)) :
    sDel (sIns π a ha) (insIdx π a) hk h = π := by
  refine path_ext fun j hj => ?_
  rw [sv_sDel _ _ _ _ hj]
  by_cases c : j < insIdx π a
  · rw [if_pos c, sv_sIns π a ha (by omega), sInsS_lt π a c]
  · rw [if_neg c, sv_sIns π a ha (by omega), sInsS_gt π a (by omega),
      show j + 1 - 1 = j by omega]
    omega

theorem sv_sIns_self (π : LatticePath p q) (a : ℕ) (ha : a ≤ p + 1) :
    sv (sIns π a ha) (insIdx π a) = a := by
  have := insIdx_le π a
  rw [sv_sIns π a ha (by omega), sInsS_eq π a rfl]

theorem ins_sum (f : ℕ → ℕ) (a k : ℕ) : ∀ n, k ≤ n →
    ∑ j ∈ Finset.range (n + 1), (if j < k then f j else if j = k then a else f (j - 1) + 1)
      = (∑ j ∈ Finset.range n, f j) + a + (n - k) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    have e : ∑ j ∈ Finset.range k,
        (if j < k then f j else if j = k then a else f (j - 1) + 1)
        = ∑ j ∈ Finset.range k, f j :=
      Finset.sum_congr rfl fun j hj => if_pos (Finset.mem_range.1 hj)
    rw [Finset.sum_range_succ, e, if_neg (lt_irrefl k), if_pos rfl]
    omega
  | succ n hn ih =>
    rw [Finset.sum_range_succ, ih, if_neg (show ¬ n + 1 < k by omega),
      if_neg (show n + 1 ≠ k by omega), show n + 1 - 1 = n by omega,
      Finset.sum_range_succ f n]
    omega

theorem inv_sIns (π : LatticePath p q) (a : ℕ) (ha : a ≤ p + 1) :
    (sIns π a ha).invCount + insIdx π a = π.invCount + q + a := by
  have hk := insIdx_le π a
  have e1 : ∑ j ∈ Finset.range (p + 1 + q + 1), sv (sIns π a ha) j
      = ∑ j ∈ Finset.range (p + q + 1 + 1), sInsS π a j := by
    rw [show p + 1 + q + 1 = p + q + 1 + 1 by omega]
    exact Finset.sum_congr rfl fun j hj =>
      sv_sIns π a ha (by have := Finset.mem_range.1 hj; omega)
  have e2 : ∑ j ∈ Finset.range (p + q + 1 + 1), sInsS π a j
      = (∑ j ∈ Finset.range (p + q + 1), sv π j) + a + (p + q + 1 - insIdx π a) :=
    ins_sum (sv π) a (insIdx π a) (p + q + 1) hk
  have b := two_inv (sIns π a ha)
  have c := two_inv π
  have d : (p + 1) * (p + 1 + 1) = p * (p + 1) + 2 * (p + 1) := by ring
  omega

/-! ### Transposition -/

def tr (π : LatticePath p q) : LatticePath q p :=
  ofS (fun j => j - sv π j) (by simp [sv_zero])
    (by
      show q + p - sv π (q + p) = q
      rw [Nat.add_comm q p, sv_last]
      omega)
    (fun j hj => by
      have a := sv_step π j (by omega)
      have b := (sv_le π (show j ≤ p + q by omega)).1
      show j + 1 - sv π (j + 1) = j - sv π j ∨ j + 1 - sv π (j + 1) = j - sv π j + 1
      omega)

theorem sv_tr (π : LatticePath p q) {j : ℕ} (hj : j ≤ p + q) : sv (tr π) j = j - sv π j :=
  sv_ofS _ _ _ _ (by omega)

theorem tr_pos_fst (π : LatticePath p q) (j : ℕ) (h : j < q + p + 1) (h' : j < p + q + 1) :
    ((tr π).pos ⟨j, h⟩).1.val = (π.pos ⟨j, h'⟩).2.val := by
  rw [pos_fst_val, pos_snd_val, sv_tr π (by simp only; omega)]

theorem tr_pos_snd (π : LatticePath p q) (j : ℕ) (h : j < q + p + 1) (h' : j < p + q + 1) :
    ((tr π).pos ⟨j, h⟩).2.val = (π.pos ⟨j, h'⟩).1.val := by
  have a := (sv_le π (show j ≤ p + q by omega)).1
  rw [pos_snd_val, pos_fst_val]
  show j - sv (tr π) j = sv π j
  rw [sv_tr π (by omega)]
  omega

theorem tr_tr (π : LatticePath p q) : tr (tr π) = π := by
  refine path_ext fun j hj => ?_
  have a := (sv_le π hj).1
  rw [sv_tr _ (by omega), sv_tr _ hj]
  omega

theorem inv_tr (π : LatticePath p q) : (tr π).invCount + π.invCount = p * q := by
  have a := two_inv π
  have b := two_inv (tr π)
  have c : ∑ k ∈ Finset.range (q + p + 1), sv (tr π) k
      + ∑ k ∈ Finset.range (p + q + 1), sv π k = ∑ k ∈ Finset.range (p + q + 1), k := by
    rw [show q + p + 1 = p + q + 1 by omega, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ p + q := by have := Finset.mem_range.1 hj; omega
    have := (sv_le π hj').1
    rw [sv_tr π hj']
    omega
  have d := Finset.sum_range_id_mul_two (p + q + 1)
  have e : (p + q + 1) * (p + q + 1 - 1) = p * (p + 1) + q * (q + 1) + 2 * (p * q) := by
    rw [Nat.add_sub_cancel]
    ring
  omega

theorem tu_iff_su_tr (π : LatticePath p q) {k : ℕ} (hk : k ≤ p + q) : TU π k ↔ SU (tr π) k := by
  unfold TU SU
  have a := (sv_le π hk).1
  refine and_congr ?_ ?_
  · rcases Nat.eq_zero_or_pos k with c | c
    · simp [c]
    · have b := (sv_le π (show k - 1 ≤ p + q by omega)).1
      have s := sv_step π (k - 1) (by omega)
      rw [show k - 1 + 1 = k by omega] at s
      rw [sv_tr π hk, sv_tr π (show k - 1 ≤ p + q by omega)]
      omega
  · by_cases c : k = p + q
    · exact ⟨fun _ => Or.inl (by omega), fun _ => Or.inl c⟩
    · have b := (sv_le π (show k + 1 ≤ p + q by omega)).1
      have s := sv_step π k (by omega)
      rw [sv_tr π hk, sv_tr π (show k + 1 ≤ p + q by omega)]
      omega

/-! ### Deleting a vertex with a unique second coordinate -/

def tDel (π : LatticePath p (q + 1)) (k : ℕ) (hk : k ≤ p + (q + 1)) (h : TU π k) :
    LatticePath p q :=
  tr (sDel (tr π) k (by omega) ((tu_iff_su_tr π hk).1 h))

def tIns (π : LatticePath p q) (b : ℕ) (hb : b ≤ q + 1) : LatticePath p (q + 1) :=
  tr (sIns (tr π) b hb)

def tIdx (π : LatticePath p q) (b : ℕ) : ℕ := insIdx (tr π) b

theorem tIdx_le (π : LatticePath p q) (b : ℕ) : tIdx π b ≤ p + q + 1 := by
  have := insIdx_le (tr π) b
  unfold tIdx
  omega

theorem tu_tIns (π : LatticePath p q) (b : ℕ) (hb : b ≤ q + 1) :
    TU (tIns π b hb) (tIdx π b) := by
  have hk := tIdx_le π b
  rw [tu_iff_su_tr _ (by omega)]
  unfold tIns
  rw [tr_tr]
  exact su_sIns (tr π) b hb

theorem sv_tIns_self (π : LatticePath p q) (b : ℕ) (hb : b ≤ q + 1) :
    tIdx π b - sv (tIns π b hb) (tIdx π b) = b := by
  have hk : insIdx (tr π) b ≤ q + p + 1 := insIdx_le (tr π) b
  have a : sv (sIns (tr π) b hb) (insIdx (tr π) b) = b := sv_sIns_self (tr π) b hb
  have c := (sv_le (sIns (tr π) b hb) (k := insIdx (tr π) b) (by omega)).1
  unfold tIns tIdx
  rw [sv_tr _ (by omega), a]
  omega

theorem sDel_congr {π₁ π₂ : LatticePath (p + 1) q} {k₁ k₂ : ℕ} (e : π₁ = π₂) (f : k₁ = k₂)
    (hk₁ : k₁ ≤ p + 1 + q) (h₁ : SU π₁ k₁) (hk₂ : k₂ ≤ p + 1 + q) (h₂ : SU π₂ k₂) :
    sDel π₁ k₁ hk₁ h₁ = sDel π₂ k₂ hk₂ h₂ := by
  subst e
  subst f
  rfl

theorem tDel_tIns (π : LatticePath p q) (b : ℕ) (hb : b ≤ q + 1)
    (hk : tIdx π b ≤ p + (q + 1)) (h : TU (tIns π b hb) (tIdx π b)) :
    tDel (tIns π b hb) (tIdx π b) hk h = π := by
  have hk' : insIdx (tr π) b ≤ q + 1 + p := by
    have := insIdx_le (tr π) b
    omega
  have key : sDel (tr (tIns π b hb)) (tIdx π b) (by omega) ((tu_iff_su_tr _ hk).1 h) = tr π :=
    (sDel_congr (π₂ := sIns (tr π) b hb) (k₂ := insIdx (tr π) b)
      (tr_tr (sIns (tr π) b hb) : tr (tIns π b hb) = sIns (tr π) b hb) rfl _ _ hk'
      (su_sIns (tr π) b hb)).trans (sDel_sIns (tr π) b hb hk' _)
  unfold tDel
  rw [key, tr_tr]

theorem sIns_congr {π₁ π₂ : LatticePath p q} {a₁ a₂ : ℕ} (e : π₁ = π₂) (f : a₁ = a₂)
    (h₁ : a₁ ≤ p + 1) (h₂ : a₂ ≤ p + 1) : sIns π₁ a₁ h₁ = sIns π₂ a₂ h₂ := by
  subst e
  subst f
  rfl

theorem tIns_tDel (π : LatticePath p (q + 1)) (k : ℕ) (hk : k ≤ p + (q + 1)) (h : TU π k)
    (hb : k - sv π k ≤ q + 1) : tIns (tDel π k hk h) (k - sv π k) hb = π := by
  have hk' : k ≤ q + 1 + p := by omega
  have su := (tu_iff_su_tr π hk).1 h
  have e : sv (tr π) k = k - sv π k := sv_tr π hk
  have key : sIns (tr (tDel π k hk h)) (k - sv π k) hb = tr π :=
    (sIns_congr (π₂ := sDel (tr π) k hk' su) (a₂ := sv (tr π) k)
      (tr_tr (sDel (tr π) k hk' su) : tr (tDel π k hk h) = sDel (tr π) k hk' su) e.symm hb
      (by rw [e]; exact hb)).trans (sIns_sDel (tr π) k hk' su _)
  unfold tIns
  rw [key, tr_tr]

theorem tIdx_tDel (π : LatticePath p (q + 1)) (k : ℕ) (hk : k ≤ p + (q + 1)) (h : TU π k) :
    tIdx (tDel π k hk h) (k - sv π k) = k := by
  have hk' : k ≤ q + 1 + p := by omega
  have su := (tu_iff_su_tr π hk).1 h
  have e : sv (tr π) k = k - sv π k := sv_tr π hk
  unfold tIdx tDel
  rw [tr_tr, ← e]
  exact insIdx_sDel (tr π) k hk' su

theorem inv_tIns (π : LatticePath p q) (b : ℕ) (hb : b ≤ q + 1) :
    (tIns π b hb).invCount + b = π.invCount + tIdx π b := by
  have a := inv_tr (sIns (tr π) b hb)
  have c := inv_sIns (tr π) b hb
  have d := inv_tr π
  unfold tIns tIdx
  have e : (q + 1) * p = q * p + p := by ring
  have f : p * q = q * p := Nat.mul_comm p q
  omega

/-! ### Positions after insertion -/

theorem sIns_pos (π : LatticePath p q) (a : ℕ) (ha : a ≤ p + 1) {j i : ℕ} (hj : j ≤ p + q)
    (hi : i = if j < insIdx π a then j else j + 1) (h1 : i < p + 1 + q + 1)
    (h2 : j < p + q + 1) :
    (((sIns π a ha).pos ⟨i, h1⟩).1.val =
        if (π.pos ⟨j, h2⟩).1.val < a then (π.pos ⟨j, h2⟩).1.val
        else (π.pos ⟨j, h2⟩).1.val + 1) ∧
      ((sIns π a ha).pos ⟨i, h1⟩).2.val = (π.pos ⟨j, h2⟩).2.val := by
  have hb := (sv_le π hj).1
  rw [pos_fst_val, pos_fst_val, pos_snd_val, pos_snd_val]
  show sv (sIns π a ha) i = (if sv π j < a then sv π j else sv π j + 1) ∧
    i - sv (sIns π a ha) i = j - sv π j
  rw [sv_sIns π a ha (by omega)]
  by_cases c : j < insIdx π a
  · have e : i = j := by rw [hi, if_pos c]
    have l := sv_lt_of_lt_insIdx π a c
    rw [e, sInsS_lt π a c, if_pos l]
    exact ⟨rfl, rfl⟩
  · have e : i = j + 1 := by rw [hi, if_neg c]
    have l := le_sv_of_insIdx_le π a (j := j) (by omega) hj
    rw [e, sInsS_gt π a (by omega), show j + 1 - 1 = j by omega, if_neg (by omega)]
    exact ⟨rfl, by omega⟩

end ImplicitAtlas.Full.XP.EZ
