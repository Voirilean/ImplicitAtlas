import ImplicitAtlas.Specs.Full.HA.HomotopyTensor

/-!
# Pardon, Remark 4.2.2: outer faces with a missing first coordinate

Deleting a vertex of a `(p+1, q+1)` lattice path leaves the first projection non-surjective exactly
when the vertex is the only one in its column `j`.  Such pairs `(π, i)` are in bijection with pairs
`(j, ρ)`, `ρ` a `(p, q+1)` path: insert the column `j` into `ρ` at the index `cut ρ j` of the first
vertex of `ρ` whose first coordinate is at least `j` (at the end if there is none).  The parities
agree because `invCount π + i = invCount ρ + j + (q + 1)`, which follows from
`2 invCount π + a (a + 1) = 2 ∑ₖ xₖ(π)`.
-/

noncomputable section
namespace ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.HA

namespace HorizontalFaces

/-- The first coordinate of the `k`-th vertex (`a` beyond the end). -/
def X {a b : ℕ} (π : LatticePath a b) (k : ℕ) : ℕ :=
  if h : k < a + b + 1 then (π.pos ⟨k, h⟩).1.val else a

theorem X_of_lt {a b : ℕ} (π : LatticePath a b) {k : ℕ} (h : k < a + b + 1) :
    X π k = (π.pos ⟨k, h⟩).1.val := dif_pos h

theorem X_zero {a b : ℕ} (π : LatticePath a b) : X π 0 = 0 := by
  rw [X_of_lt π (Nat.succ_pos _)]
  exact congrArg (fun z => z.1.val) π.start

theorem X_last {a b : ℕ} (π : LatticePath a b) : X π (a+b) = a := by
  rw [X_of_lt π (Nat.lt_succ_self _)]
  exact congrArg (fun z => z.1.val) π.stop

theorem step_cases {a b : ℕ} (π : LatticePath a b) {k : ℕ} (h : k < a + b) :
    (X π (k+1) = X π k + 1 ∧ (π.pos ⟨k+1, by omega⟩).2.val = (π.pos ⟨k, by omega⟩).2.val) ∨
    (X π (k+1) = X π k ∧ (π.pos ⟨k+1, by omega⟩).2.val = (π.pos ⟨k, by omega⟩).2.val + 1) := by
  rw [X_of_lt π (show k+1 < a+b+1 by omega), X_of_lt π (show k < a+b+1 by omega)]
  exact π.step ⟨k, h⟩

theorem X_step {a b : ℕ} (π : LatticePath a b) (k : ℕ) (h : k < a + b) :
    X π (k+1) = X π k ∨ X π (k+1) = X π k + 1 :=
  (step_cases π h).elim (fun e => Or.inr e.1) (fun e => Or.inl e.1)

/-- The rank of the `k`-th vertex is `k`. -/
theorem rank {a b : ℕ} (π : LatticePath a b) :
    ∀ (k : ℕ) (h : k < a + b + 1), X π k + (π.pos ⟨k, h⟩).2.val = k := by
  intro k
  induction k with
  | zero =>
    intro h
    have e : (π.pos ⟨0, h⟩).2.val = 0 := congrArg (fun z => z.2.val) π.start
    rw [X_zero, e]
  | succ k ih =>
    intro h
    have ih' := ih (by omega)
    rcases step_cases π (show k < a+b by omega) with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> omega

/-- A function with unit increments is monotone and `1`-Lipschitz. -/
theorem unit_bounds {n : ℕ} (x : ℕ → ℕ)
    (hs : ∀ k < n, x (k+1) = x k ∨ x (k+1) = x k + 1) {k l : ℕ} (hkl : k ≤ l) (hl : l ≤ n) :
    x k ≤ x l ∧ x l + k ≤ x k + l := by
  induction l, hkl using Nat.le_induction with
  | base => exact ⟨le_refl _, le_refl _⟩
  | succ l _ ih =>
    have h := ih (by omega)
    rcases hs l (by omega) with e | e <;> omega

/-- The lattice path with prescribed first coordinates. -/
def ofX (a b : ℕ) (x : ℕ → ℕ) (h0 : x 0 = 0) (hn : x (a+b) = a)
    (hs : ∀ k < a+b, x (k+1) = x k ∨ x (k+1) = x k + 1) : LatticePath a b where
  pos k := (⟨x k.val, by
      have h := (unit_bounds x hs (Nat.le_of_lt_succ k.isLt) le_rfl).1
      omega⟩, ⟨k.val - x k.val, by
      have h := (unit_bounds x hs (Nat.le_of_lt_succ k.isLt) le_rfl).2
      have := k.isLt
      omega⟩)
  start := by
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · exact h0
    · exact Nat.zero_sub _
  stop := by
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · exact hn
    · show a + b - x (a+b) = b
      omega
  step k := by
    have h := (unit_bounds x hs (Nat.zero_le k.val) (Nat.le_of_lt k.isLt)).2
    show (x (k.val+1) = x k.val + 1 ∧ k.val + 1 - x (k.val+1) = k.val - x k.val) ∨
      (x (k.val+1) = x k.val ∧ k.val + 1 - x (k.val+1) = k.val - x k.val + 1)
    rcases hs k.val k.isLt with e | e
    · exact Or.inr ⟨e, by omega⟩
    · exact Or.inl ⟨e, by omega⟩

theorem X_ofX {a b : ℕ} (x : ℕ → ℕ) (h0 : x 0 = 0) (hn : x (a+b) = a)
    (hs : ∀ k < a+b, x (k+1) = x k ∨ x (k+1) = x k + 1) {k : ℕ} (h : k < a+b+1) :
    X (ofX a b x h0 hn hs) k = x k := X_of_lt _ h

theorem path_ext {a b : ℕ} {π ρ : LatticePath a b} (h : ∀ k, π.pos k = ρ.pos k) : π = ρ := by
  cases π
  cases ρ
  congr
  exact funext h

theorem path_ext_X {a b : ℕ} {π ρ : LatticePath a b} (h : ∀ k < a+b+1, X π k = X ρ k) :
    π = ρ := by
  refine path_ext fun k => ?_
  have h1 := h k.val k.isLt
  have r1 := rank π k.val k.isLt
  have r2 := rank ρ k.val k.isLt
  rw [X_of_lt π k.isLt, X_of_lt ρ k.isLt] at h1
  rw [X_of_lt π k.isLt] at r1
  rw [X_of_lt ρ k.isLt] at r2
  simp only [Fin.eta] at h1 r1 r2
  exact Prod.ext (Fin.ext h1) (Fin.ext (by omega))

/-- `invCount` through the first coordinates. -/
theorem two_invCount {a b : ℕ} (π : LatticePath a b) :
    2 * π.invCount + a * (a+1) = 2 * ∑ k ∈ Finset.range (a+b+1), X π k := by
  have hinv : π.invCount =
      ∑ m ∈ Finset.range (a+b), if X π (m+1) = X π m then X π m else 0 := by
    rw [← Fin.sum_univ_eq_sum_range (fun m => if X π (m+1) = X π m then X π m else 0)]
    unfold LatticePath.invCount
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk := k.isLt
    have e1 : X π (k.val+1) = (π.pos k.succ).1.val := X_of_lt π (by omega)
    have e2 : X π k.val = (π.pos k.castSucc).1.val := X_of_lt π (by omega)
    rcases π.step k with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [if_neg (by omega), if_neg (by omega)]
    · rw [if_pos h2, if_pos (by omega), e2]
  have main : ∀ m ≤ a+b,
      2 * (∑ l ∈ Finset.range m, if X π (l+1) = X π l then X π l else 0) +
        X π m * (X π m + 1) = 2 * ∑ l ∈ Finset.range (m+1), X π l := by
    intro m
    induction m with
    | zero =>
      intro _
      simp [X_zero]
    | succ m ih =>
      intro hm
      have h := ih (by omega)
      rw [Finset.sum_range_succ _ m, Finset.sum_range_succ (fun l => X π l) (m+1)]
      rcases X_step π m (by omega) with e | e
      · rw [if_pos e, e]
        nlinarith
      · rw [if_neg (by omega), e]
        nlinarith
  have := main (a+b) le_rfl
  rwa [← hinv, X_last] at this

section Insert

variable {p q : ℕ} (ρ : LatticePath p (q+1)) (j : ℕ)

theorem cut_exists : ∃ m, j ≤ X ρ m ∨ p + (q+1) < m :=
  ⟨p+(q+1)+1, Or.inr (Nat.lt_succ_self _)⟩

/-- The index of the first vertex of `ρ` with first coordinate at least `j`. -/
def cut : ℕ := Nat.find (cut_exists ρ j)

theorem cut_le : cut ρ j ≤ p+(q+1)+1 :=
  Nat.find_le (Or.inr (Nat.lt_succ_self _))

theorem lt_of_lt_cut {m : ℕ} (h : m < cut ρ j) : X ρ m < j ∧ m ≤ p+(q+1) := by
  have h' := Nat.find_min (cut_exists ρ j) h
  omega

theorem le_of_cut_le {m : ℕ} (h : cut ρ j ≤ m) (hm : m ≤ p+(q+1)) : j ≤ X ρ m := by
  have hs : j ≤ X ρ (cut ρ j) ∨ p+(q+1) < cut ρ j := Nat.find_spec (cut_exists ρ j)
  have hmono := (unit_bounds (X ρ) (X_step ρ) h hm).1
  omega

theorem X_cut (h : cut ρ j ≤ p+(q+1)) : X ρ (cut ρ j) = j := by
  have h1 := le_of_cut_le ρ j le_rfl h
  rcases Nat.eq_zero_or_pos (cut ρ j) with h0 | h0
  · rw [h0, X_zero] at h1 ⊢
    omega
  · have h2 := (lt_of_lt_cut ρ j (m := cut ρ j - 1) (by omega)).1
    have h3 := (unit_bounds (X ρ) (X_step ρ) (show cut ρ j - 1 ≤ cut ρ j by omega) h).2
    omega

theorem X_pred_cut (h : 0 < cut ρ j) (hj : j ≤ p+1) : X ρ (cut ρ j - 1) + 1 = j := by
  have h2 := lt_of_lt_cut ρ j (m := cut ρ j - 1) (by omega)
  by_cases hc : cut ρ j ≤ p+(q+1)
  · have h1 := X_cut ρ j hc
    have h3 := (unit_bounds (X ρ) (X_step ρ) (show cut ρ j - 1 ≤ cut ρ j by omega) hc).2
    omega
  · have hc' := cut_le ρ j
    have e : cut ρ j - 1 = p+(q+1) := by omega
    rw [e, X_last] at h2 ⊢
    omega

/-- First coordinates of the path with the column `j` inserted. -/
def insX (m : ℕ) : ℕ :=
  if m < cut ρ j then X ρ m else if m = cut ρ j then j else X ρ (m-1) + 1

theorem insX_lt {m : ℕ} (h : m < cut ρ j) : insX ρ j m = X ρ m := if_pos h

theorem insX_cut : insX ρ j (cut ρ j) = j := by
  unfold insX
  rw [if_neg (lt_irrefl _), if_pos rfl]

theorem insX_gt {m : ℕ} (h : cut ρ j < m) : insX ρ j m = X ρ (m-1) + 1 := by
  unfold insX
  rw [if_neg (by omega), if_neg (by omega)]

theorem insX_zero : insX ρ j 0 = 0 := by
  rcases Nat.eq_zero_or_pos (cut ρ j) with h | h
  · have h1 := le_of_cut_le ρ j (m := 0) (by omega) (Nat.zero_le _)
    have h2 := insX_cut ρ j
    rw [X_zero] at h1
    rw [h] at h2
    omega
  · rw [insX_lt ρ j h, X_zero]

theorem insX_last (hj : j ≤ p+1) : insX ρ j ((p+1)+(q+1)) = p+1 := by
  have hc := cut_le ρ j
  rcases Nat.lt_or_ge (cut ρ j) ((p+1)+(q+1)) with h | h
  · rw [insX_gt ρ j h, show (p+1)+(q+1)-1 = p+(q+1) by omega, X_last]
  · have e : (p+1)+(q+1) = cut ρ j := by omega
    rw [e, insX_cut]
    have h2 := (lt_of_lt_cut ρ j (m := p+(q+1)) (by omega)).1
    rw [X_last] at h2
    omega

theorem insX_step (hj : j ≤ p+1) (k : ℕ) (hk : k < (p+1)+(q+1)) :
    insX ρ j (k+1) = insX ρ j k ∨ insX ρ j (k+1) = insX ρ j k + 1 := by
  rcases Nat.lt_trichotomy (k+1) (cut ρ j) with h | h | h
  · rw [insX_lt ρ j h, insX_lt ρ j (show k < cut ρ j by omega)]
    have := (lt_of_lt_cut ρ j h).2
    exact X_step ρ k (by omega)
  · right
    have h1 := X_pred_cut ρ j (by omega) hj
    rw [insX_lt ρ j (show k < cut ρ j by omega), h, insX_cut]
    rw [show cut ρ j - 1 = k by omega] at h1
    exact h1.symm
  · rcases Nat.lt_or_ge (cut ρ j) k with h' | h'
    · rw [insX_gt ρ j h', insX_gt ρ j h, show k+1-1 = k-1+1 by omega]
      rcases X_step ρ (k-1) (by omega) with e | e
      · exact Or.inl (by rw [e])
      · exact Or.inr (by rw [e])
    · have e : k = cut ρ j := by omega
      right
      rw [insX_gt ρ j h, show k+1-1 = k by omega, e, insX_cut, X_cut ρ j (by omega)]

/-- The `(p+1, q+1)` path obtained by inserting the column `j`. -/
def ins (hj : j ≤ p+1) : LatticePath (p+1) (q+1) :=
  ofX (p+1) (q+1) (insX ρ j) (insX_zero ρ j) (insX_last ρ j hj) (insX_step ρ j hj)

theorem X_ins (hj : j ≤ p+1) {m : ℕ} (h : m < (p+1)+(q+1)+1) : X (ins ρ j hj) m = insX ρ j m :=
  X_ofX _ _ _ _ h

theorem sum_insX :
    ∑ m ∈ Finset.range ((p+1)+(q+1)+1), insX ρ j m =
      (∑ k ∈ Finset.range (p+(q+1)+1), X ρ k) + j + (p+(q+1)+1 - cut ρ j) := by
  have hc := cut_le ρ j
  rw [← Finset.sum_range_add_sum_Ico (insX ρ j)
      (show cut ρ j + 1 ≤ (p+1)+(q+1)+1 by omega),
    ← Finset.sum_range_add_sum_Ico (X ρ) hc, Finset.sum_range_succ, insX_cut,
    show (p+1)+(q+1)+1 = (p+(q+1)+1)+1 by omega, ← Finset.sum_Ico_add' (insX ρ j)]
  have h1 : ∑ m ∈ Finset.range (cut ρ j), insX ρ j m = ∑ m ∈ Finset.range (cut ρ j), X ρ m :=
    Finset.sum_congr rfl fun m hm => insX_lt ρ j (Finset.mem_range.1 hm)
  have h2 : ∑ m ∈ Finset.Ico (cut ρ j) (p+(q+1)+1), insX ρ j (m+1) =
      (∑ m ∈ Finset.Ico (cut ρ j) (p+(q+1)+1), X ρ m) + (p+(q+1)+1 - cut ρ j) := by
    rw [show (p+(q+1)+1 - cut ρ j) = ∑ _m ∈ Finset.Ico (cut ρ j) (p+(q+1)+1), 1 by simp,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm => ?_
    have := (Finset.mem_Ico.1 hm).1
    rw [insX_gt ρ j (show cut ρ j < m+1 by omega), show m+1-1 = m by omega]
  rw [h1, h2]
  omega

theorem invCount_ins (hj : j ≤ p+1) :
    (ins ρ j hj).invCount + cut ρ j = ρ.invCount + j + (q+1) := by
  have h1 := two_invCount (ins ρ j hj)
  have h2 := two_invCount ρ
  have hs : ∑ m ∈ Finset.range ((p+1)+(q+1)+1), X (ins ρ j hj) m =
      ∑ m ∈ Finset.range ((p+1)+(q+1)+1), insX ρ j m :=
    Finset.sum_congr rfl fun m hm => X_ins ρ j hj (Finset.mem_range.1 hm)
  rw [hs, sum_insX] at h1
  have hc := cut_le ρ j
  have e : (p+1) * (p+1+1) = p * (p+1) + 2 * (p+1) := by ring
  omega

end Insert

theorem val_succAbove {n : ℕ} (i : Fin (n+1)) (k : Fin n) :
    (i.succAbove k).val = if k.val < i.val then k.val else k.val + 1 := by
  split_ifs with h
  · rw [Fin.succAbove_of_castSucc_lt i k h]
    rfl
  · rw [Fin.succAbove_of_le_castSucc i k (Fin.le_def.2 (Nat.le_of_not_lt h))]
    rfl

/-- Deleting the inserted vertex gives back `ρ` with the column `j` skipped. -/
theorem ins_delete {p q : ℕ} (ρ : LatticePath p (q+1)) (j : Fin (p+2))
    (hj : j.val ≤ p+1) (i : Fin (p+1+q+2)) (hi : i.val = cut ρ j.val) (k : Fin (p+1+q+1)) :
    (ins ρ j.val hj).pos (i.succAbove k) =
      (j.succAbove (ρ.pos (Fin.cast (show p+1+q+1 = p+(q+1)+1 by omega) k)).1,
        (ρ.pos (Fin.cast (show p+1+q+1 = p+(q+1)+1 by omega) k)).2) := by
  have hk : k.val < p+(q+1)+1 := by omega
  have hX : X ρ k.val = (ρ.pos (Fin.cast (show p+1+q+1 = p+(q+1)+1 by omega) k)).1.val :=
    X_of_lt ρ hk
  have hr : X ρ k.val + (ρ.pos (Fin.cast (show p+1+q+1 = p+(q+1)+1 by omega) k)).2.val = k.val :=
    rank ρ k.val hk
  have hv := val_succAbove i k
  have key : insX ρ j.val (i.succAbove k).val =
        (if X ρ k.val < j.val then X ρ k.val else X ρ k.val + 1) ∧
      (i.succAbove k).val - insX ρ j.val (i.succAbove k).val = k.val - X ρ k.val := by
    by_cases h : k.val < cut ρ j.val
    · have h1 := (lt_of_lt_cut ρ j.val h).1
      rw [hv, hi, if_pos h, insX_lt ρ _ h, if_pos h1]
      exact ⟨rfl, rfl⟩
    · have h1 := le_of_cut_le ρ j.val (m := k.val) (by omega) (by omega)
      rw [hv, hi, if_neg h, insX_gt ρ _ (show cut ρ j.val < k.val+1 by omega),
        show k.val+1-1 = k.val by omega, if_neg (by omega)]
      exact ⟨rfl, by omega⟩
  refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
  · show insX ρ j.val (i.succAbove k).val = _
    rw [key.1, val_succAbove, ← hX]
  · show (i.succAbove k).val - insX ρ j.val (i.succAbove k).val = _
    rw [key.2]
    dsimp only
    omega

/-- Every face with a missing first coordinate is an insertion. -/
theorem exists_insert {p q : ℕ} (π : LatticePath (p+1) (q+1)) (i : Fin (p+1+q+2))
    (hns : ¬ Function.Surjective (fun k => (π.pos (i.succAbove k)).1)) :
    ∃ (j : Fin (p+2)) (ρ : LatticePath p (q+1)) (hj : j.val ≤ p+1),
      cut ρ j.val = i.val ∧ ins ρ j.val hj = π := by
  have hi : i.val ≤ (p+1)+(q+1) := by omega
  have hmono : ∀ {k l : ℕ}, k ≤ l → l ≤ (p+1)+(q+1) → X π k ≤ X π l ∧ X π l + k ≤ X π k + l :=
    fun h1 h2 => unit_bounds (X π) (X_step π) h1 h2
  have hiv : ∀ m ≤ (p+1)+(q+1), ∀ v ≤ X π m, ∃ l ≤ m, X π l = v := by
    intro m
    induction m with
    | zero =>
      intro _ v hv
      rw [X_zero] at hv
      exact ⟨0, le_rfl, by rw [X_zero]; omega⟩
    | succ m ih =>
      intro hm v hv
      by_cases h : v ≤ X π m
      · obtain ⟨l, hl, e⟩ := ih (by omega) v h
        exact ⟨l, by omega, e⟩
      · refine ⟨m+1, le_rfl, ?_⟩
        rcases X_step π m (by omega) with e | e <;> omega
  have hj2 : X π i.val < p+2 := by
    have h := (hmono hi le_rfl).1
    rw [X_last] at h
    omega
  have huniq : ∀ m ≤ (p+1)+(q+1), m ≠ i.val → X π m ≠ X π i.val := by
    intro m hm hne he
    apply hns
    intro v
    have key : ∀ l ≤ (p+1)+(q+1), l ≠ i.val → X π l = v.val →
        ∃ k, (π.pos (i.succAbove k)).1 = v := by
      intro l hl hli hlv
      have hll : l < p+1+q+2 := by omega
      obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq (x := (⟨l, hll⟩ : Fin (p+1+q+2))) (y := i)
        (fun h => hli (congrArg Fin.val h))
      refine ⟨k, ?_⟩
      rw [hk]
      apply Fin.ext
      exact (X_of_lt π (show l < (p+1)+(q+1)+1 by omega)).symm.trans hlv
    have hv : v.val ≤ X π ((p+1)+(q+1)) := by
      rw [X_last]
      omega
    obtain ⟨l, hl, hlv⟩ := hiv _ le_rfl v.val hv
    by_cases hli : l = i.val
    · exact key m hm hne (by rw [he, ← hli, hlv])
    · exact key l hl hli hlv
  have hlt : ∀ m < i.val, X π m < X π i.val := fun m hm => by
    have h1 := (hmono (le_of_lt hm) hi).1
    have h2 := huniq m (by omega) (by omega)
    omega
  have hgt : ∀ m ≤ (p+1)+(q+1), i.val < m → X π i.val < X π m := fun m hm h => by
    have h1 := (hmono (le_of_lt h) hm).1
    have h2 := huniq m hm (by omega)
    omega
  let x : ℕ → ℕ := fun k => if k < i.val then X π k else X π (k+1) - 1
  have xlt : ∀ k < i.val, x k = X π k := fun k h => if_pos h
  have xge : ∀ k, i.val ≤ k → x k = X π (k+1) - 1 := fun k h => if_neg (by omega)
  have h0 : x 0 = 0 := by
    rcases Nat.eq_zero_or_pos i.val with h | h
    · rw [xge 0 (by omega), Nat.zero_add]
      have h1 := hgt 1 (by omega) (by omega)
      have h2 := (hmono (Nat.zero_le 1) (show 1 ≤ (p+1)+(q+1) by omega)).2
      rw [h, X_zero] at h1
      rw [X_zero] at h2
      omega
    · rw [xlt 0 h, X_zero]
  have hn : x (p+(q+1)) = p := by
    by_cases h : p+(q+1) < i.val
    · have h1 := hlt (p+(q+1)) h
      have h2 := (hmono (show p+(q+1) ≤ (p+1)+(q+1) by omega) le_rfl).2
      have e : i.val = (p+1)+(q+1) := by omega
      rw [e, X_last] at h1
      rw [X_last] at h2
      rw [xlt _ h]
      omega
    · rw [xge _ (by omega), show p+(q+1)+1 = (p+1)+(q+1) by omega, X_last]
      omega
  have hs : ∀ k < p+(q+1), x (k+1) = x k ∨ x (k+1) = x k + 1 := by
    intro k hk
    rcases Nat.lt_trichotomy (k+1) i.val with h | h | h
    · rw [xlt (k+1) h, xlt k (by omega)]
      exact X_step π k (by omega)
    · right
      rw [xge (k+1) (by omega), xlt k (by omega)]
      have h1 := hlt k (by omega)
      have h2 := (hmono (show k ≤ i.val by omega) hi).2
      have h3 := hgt (k+1+1) (by omega) (by omega)
      have h4 := (hmono (show i.val ≤ k+1+1 by omega) (show k+1+1 ≤ (p+1)+(q+1) by omega)).2
      omega
    · rw [xge (k+1) (by omega), xge k (by omega)]
      have h1 := hgt (k+1) (by omega) h
      rcases X_step π (k+1) (by omega) with e | e <;> omega
  have hXρ : ∀ k ≤ p+(q+1), X (ofX p (q+1) x h0 hn hs) k = x k :=
    fun k hk => X_ofX _ _ _ _ (by omega)
  have hcut : cut (ofX p (q+1) x h0 hn hs) (X π i.val) = i.val := by
    refine (Nat.find_eq_iff _).2 ⟨?_, fun m hm => ?_⟩
    · by_cases h : i.val ≤ p+(q+1)
      · left
        rw [hXρ _ h, xge _ le_rfl]
        have := hgt (i.val+1) (by omega) (by omega)
        omega
      · right
        omega
    · have hm' : m ≤ p+(q+1) := by omega
      rw [hXρ m hm', xlt m hm]
      have := hlt m hm
      omega
  have hj : X π i.val ≤ p+1 := by omega
  refine ⟨⟨X π i.val, hj2⟩, ofX p (q+1) x h0 hn hs, hj, hcut, path_ext_X fun m hm => ?_⟩
  rw [X_ins _ _ _ hm]
  show insX (ofX p (q+1) x h0 hn hs) (X π i.val) m = X π m
  rcases Nat.lt_trichotomy m i.val with h | h | h
  · rw [insX_lt _ _ (by omega), hXρ m (by omega), xlt m h]
  · have e : m = cut (ofX p (q+1) x h0 hn hs) (X π i.val) := by omega
    rw [e, insX_cut, hcut]
  · rw [insX_gt _ _ (by omega), hXρ (m-1) (by omega), xge (m-1) (by omega),
      show m-1+1 = m by omega]
    have := hgt m (by omega) h
    omega

end HorizontalFaces

end ImplicitAtlas.Full.VA
end

open CategoryTheory AlgebraicTopology
open scoped Classical
noncomputable section
namespace ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.HA HorizontalFaces
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 1000000

/-- Pardon, Remark 4.2.2: the outer faces on which the first coordinate misses a value are, with
signs, the alternating boundary in the first factor. -/
theorem shuffle_horizontal_faces :
  ∀ (p q : ℕ) (M : Type) [AddCommGroup M] (F : (Fin (p + 1 + q + 1) → Fin (p+2) × Fin (q+2)) → M),
  (∑ π : HA.LatticePath (p+1) (q+1), ∑ i : Fin (p+1+q+2),
    if ¬ Function.Surjective (fun k => (π.pos (i.succAbove k)).1) then
      ((-1 : ℤ) ^ ((p+1)*(q+1) + π.invCount + i.val)) • F (fun k => π.pos (i.succAbove k))
    else 0) =
      ∑ j : Fin (p+2), ∑ ρ : HA.LatticePath p (q+1),
        ((-1 : ℤ) ^ (p*(q+1) + ρ.invCount + j.val)) • F (fun k =>
        let z := ρ.pos (Fin.cast (show p+1+q+1 = p+(q+1)+1 by omega) k)
        (j.succAbove z.1, z.2)) := by
  intro p q M _ F
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type', ← Finset.sum_filter]
  symm
  have hj : ∀ j : Fin (p+2), j.val ≤ p+1 := fun j => Nat.le_of_lt_succ j.isLt
  have hc : ∀ (ρ : LatticePath p (q+1)) (j : ℕ), cut ρ j < p+1+q+2 := fun ρ j => by
    have := cut_le ρ j
    omega
  have hdel : ∀ (ρ : LatticePath p (q+1)) (j : Fin (p+2)),
      (fun k => (ins ρ j.val (hj j)).pos ((⟨cut ρ j.val, hc ρ j.val⟩ : Fin (p+1+q+2)).succAbove k)) =
      (fun k => (j.succAbove (ρ.pos (Fin.cast (show p+1+q+1 = p+(q+1)+1 by omega) k)).1,
        (ρ.pos (Fin.cast (show p+1+q+1 = p+(q+1)+1 by omega) k)).2)) :=
    fun ρ j => funext fun k => ins_delete ρ j (hj j) _ rfl k
  refine Finset.sum_bij
    (fun y _ => (ins y.2 y.1.val (hj y.1), (⟨cut y.2 y.1.val, hc y.2 y.1.val⟩ : Fin (p+1+q+2))))
    ?_ ?_ ?_ ?_
  · intro y _
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun hsur => ?_⟩
    obtain ⟨k, hk⟩ := hsur y.1
    have e := congrFun (hdel y.2 y.1) k
    dsimp only at e hk
    rw [e] at hk
    exact Fin.succAbove_ne _ _ hk
  · rintro ⟨j, ρ⟩ _ ⟨j', ρ'⟩ _ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have h3 : cut ρ j.val = cut ρ' j'.val := congrArg Fin.val h2
    have hjj : j = j' := by
      apply Fin.ext
      have a1 : X (ins ρ j.val (hj j)) (cut ρ j.val) = j.val := by
        rw [X_ins _ _ _ (by have := cut_le ρ j.val; omega), insX_cut]
      have a2 : X (ins ρ' j'.val (hj j')) (cut ρ' j'.val) = j'.val := by
        rw [X_ins _ _ _ (by have := cut_le ρ' j'.val; omega), insX_cut]
      rw [← a1, ← a2, h1, h3]
    subst j'
    have hρ : ρ = ρ' := by
      refine path_ext fun m => ?_
      have hm : m.val < p+1+q+1 := by omega
      have e1 := congrFun (hdel ρ j) ⟨m.val, hm⟩
      have e2 := congrFun (hdel ρ' j) ⟨m.val, hm⟩
      have e3 : (ins ρ j.val (hj j)).pos
            ((⟨cut ρ j.val, hc ρ j.val⟩ : Fin (p+1+q+2)).succAbove ⟨m.val, hm⟩) =
          (ins ρ' j.val (hj j)).pos
            ((⟨cut ρ' j.val, hc ρ' j.val⟩ : Fin (p+1+q+2)).succAbove ⟨m.val, hm⟩) := by
        rw [h1, h2]
      dsimp only at e1 e2 e3
      rw [e1, e2] at e3
      obtain ⟨f1, f2⟩ := Prod.mk.inj e3
      exact Prod.ext (Fin.succAbove_right_injective f1) f2
    rw [hρ]
  · rintro ⟨π, i⟩ hmem
    obtain ⟨j, ρ, hj', h1, h2⟩ := exists_insert π i (Finset.mem_filter.1 hmem).2
    refine ⟨(j, ρ), Finset.mem_univ _, Prod.ext h2 (Fin.ext h1)⟩
  · rintro ⟨j, ρ⟩ _
    dsimp only
    rw [hdel ρ j]
    have hinv := invCount_ins ρ j.val (hj j)
    have hexp : (p+1)*(q+1) + (ins ρ j.val (hj j)).invCount + cut ρ j.val =
        (p*(q+1) + ρ.invCount + j.val) + 2*(q+1) := by
      have e : (p+1)*(q+1) = p*(q+1) + (q+1) := by ring
      omega
    rw [hexp, pow_add _ _ (2*(q+1)), pow_mul (-1 : ℤ) 2, neg_one_sq, one_pow, mul_one]

end ImplicitAtlas.Full.VA
end
