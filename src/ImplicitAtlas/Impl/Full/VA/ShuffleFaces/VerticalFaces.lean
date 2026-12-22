import Mathlib
import ImplicitAtlas.Specs.Full.HA.HomotopyTensor

/-!
# Pardon, Remark 4.2.2: outer faces of the product-simplex subdivision missing a second level
(card VA03ELV)

Pardon, arXiv:1309.2370v6, Remark 4.2.2 (p. 35), used in (4.2.13): the boundary of the standard
subdivision of `Δ^{p+1} × Δ^{q+1}`.  A face `π ∘ δᵢ` of a lattice-path simplex whose first
projection is still surjective and whose second projection is not misses exactly one level `j` of
the second coordinate.  It is `(ρ.1, δⱼ ρ.2)` for a unique lattice path `ρ` of `Δ^{p+1} × Δ^q`,
and `π` is recovered by inserting the vertex `(i - j, j)` at the unique place where `ρ` crosses the
level `j`.  Comparing the two counts of inversions gives the sign, including the factor
`(-1)^{p+1}` in front of the boundary of the second factor.
-/

open CategoryTheory AlgebraicTopology
open scoped Classical
noncomputable section
namespace ImplicitAtlas.Full.VA
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 1000000

namespace VerticalFaces

open ImplicitAtlas.Full.HA

/-- Along a lattice path the two coordinates add up to the position. -/
theorem rank {p q : ℕ} (π : LatticePath p q) (k : Fin (p+q+1)) :
    (π.pos k).1.val + (π.pos k).2.val = k.val := by
  induction k using Fin.induction with
  | zero => simp [π.start]
  | succ k ih =>
    rw [Fin.val_succ]
    rw [Fin.coe_castSucc] at ih
    rcases π.step k with h | h <;> omega

theorem monotone_fst {p q : ℕ} (π : LatticePath p q) : Monotone fun k => (π.pos k).1.val :=
  Fin.monotone_iff_le_succ.2 fun k => by
    rcases π.step k with h | h <;> omega

theorem monotone_snd {p q : ℕ} (π : LatticePath p q) : Monotone fun k => (π.pos k).2.val :=
  Fin.monotone_iff_le_succ.2 fun k => by
    rcases π.step k with h | h <;> omega

/-- A monotone sequence with the right ranks is a lattice path. -/
def ofRank {p q : ℕ} (f : Fin (p+q+1) → Fin (p+1) × Fin (q+1))
    (h1 : Monotone fun k => (f k).1.val) (h2 : Monotone fun k => (f k).2.val)
    (hr : ∀ k, (f k).1.val + (f k).2.val = k.val) : LatticePath p q where
  pos := f
  start := by
    have h := hr 0
    rw [Fin.val_zero] at h
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · show (f 0).1.val = 0
      omega
    · show (f 0).2.val = 0
      omega
  stop := by
    have h := hr (Fin.last (p+q))
    have a := (f (Fin.last (p+q))).1.isLt
    have b := (f (Fin.last (p+q))).2.isLt
    rw [Fin.val_last] at h
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · show (f (Fin.last (p+q))).1.val = p
      omega
    · show (f (Fin.last (p+q))).2.val = q
      omega
  step k := by
    have a := h1 (Fin.castSucc_lt_succ k).le
    have b := h2 (Fin.castSucc_lt_succ k).le
    have c := hr k.castSucc
    have d := hr k.succ
    dsimp only at a b
    rw [Fin.coe_castSucc] at c
    rw [Fin.val_succ] at d
    omega

theorem attains {n : ℕ} (f : Fin (n+1) → ℕ) (h0 : f 0 = 0)
    (hs : ∀ k : Fin n, f k.succ ≤ f k.castSucc + 1) (x : ℕ) (hx : x ≤ f (Fin.last n)) :
    ∃ k, f k = x := by
  by_contra h
  push_neg at h
  have key : ∀ k, f k < x := by
    intro k
    induction k using Fin.induction with
    | zero => have := h 0; omega
    | succ k ih => have := hs k; have := h k.succ; omega
  have := key (Fin.last n)
  omega

theorem surj_fst {p q : ℕ} (π : LatticePath p q) : Function.Surjective fun k => (π.pos k).1 := by
  intro x
  have hx := x.isLt
  obtain ⟨k, hk⟩ := attains (fun k => (π.pos k).1.val) (by simp [π.start])
    (fun k => by dsimp only; rcases π.step k with h | h <;> omega) x.val
    (by simp only [π.stop, Fin.val_last]; omega)
  exact ⟨k, Fin.ext hk⟩

theorem surj_snd {p q : ℕ} (π : LatticePath p q) : Function.Surjective fun k => (π.pos k).2 := by
  intro x
  have hx := x.isLt
  obtain ⟨k, hk⟩ := attains (fun k => (π.pos k).2.val) (by simp [π.start])
    (fun k => by dsimp only; rcases π.step k with h | h <;> omega) x.val
    (by simp only [π.stop, Fin.val_last]; omega)
  exact ⟨k, Fin.ext hk⟩

/-- The two counts of a lattice path: inversions and second coordinates. -/
theorem two_invCount_add {p q : ℕ} (π : LatticePath p q) :
    2 * π.invCount + 2 * ∑ k, (π.pos k).2.val = 2 * (p * q) + q * (q + 1) := by
  set f : Fin (p+q+1) → ℕ := fun k =>
    2 * ((π.pos k).1.val * (π.pos k).2.val) + (π.pos k).2.val * ((π.pos k).2.val + 1) with hf
  have hterm : ∀ k : Fin (p+q),
      2 * (if (π.pos k.succ).2.val = (π.pos k.castSucc).2.val + 1
        then (π.pos k.castSucc).1.val else 0)
      + 2 * (π.pos k.succ).2.val + f k.castSucc = f k.succ := by
    intro k
    rcases π.step k with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [if_neg (by omega)]
      simp only [hf, h1, h2]
      ring
    · rw [if_pos h2]
      simp only [hf, h1, h2]
      ring
  have hsum := Finset.sum_congr rfl fun k (_ : k ∈ Finset.univ) => hterm k
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hs := Fin.sum_univ_succ f
  have hc := Fin.sum_univ_castSucc f
  have hb := Fin.sum_univ_succ (fun k => (π.pos k).2.val)
  have h0 : f 0 = 0 := by simp [hf, π.start]
  have hl : f (Fin.last (p+q)) = 2 * (p * q) + q * (q + 1) := by simp [hf, π.stop]
  have hb0 : (π.pos 0).2.val = 0 := by simp [π.start]
  unfold LatticePath.invCount
  omega

theorem succAbove_val {n : ℕ} (j : Fin (n+1)) (x : Fin n) :
    (j.succAbove x).val = if x.val < j.val then x.val else x.val + 1 := by
  by_cases h : x.val < j.val
  · rw [if_pos h, Fin.succAbove_of_castSucc_lt j x (by rw [Fin.lt_def]; exact h), Fin.coe_castSucc]
  · rw [if_neg h, Fin.succAbove_of_le_castSucc j x
      (by rw [Fin.le_def, Fin.coe_castSucc]; omega), Fin.val_succ]

theorem monotone_insertNth {n : ℕ} {β : Type} [Preorder β] (i : Fin (n+1)) (x : β) (g : Fin n → β)
    (hg : Monotone g) (hl : ∀ k : Fin n, k.val < i.val → g k ≤ x)
    (hr : ∀ k : Fin n, i.val ≤ k.val → x ≤ g k) :
    Monotone (Fin.insertNth (α := fun _ => β) i x g) := by
  intro u v huv
  rcases Fin.eq_self_or_eq_succAbove i u with hu | ⟨a, hu⟩ <;>
    rcases Fin.eq_self_or_eq_succAbove i v with hv | ⟨b, hv⟩
  · rw [hu, hv]
  · rw [hu, hv] at huv ⊢
    rw [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    rw [Fin.le_def, succAbove_val] at huv
    split_ifs at huv with h
    · omega
    · exact hr b (by omega)
  · rw [hu, hv] at huv ⊢
    rw [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    rw [Fin.le_def, succAbove_val] at huv
    split_ifs at huv with h
    · exact hl a h
    · omega
  · rw [hu, hv] at huv ⊢
    rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
    exact hg (Fin.succAbove_le_succAbove_iff.1 huv)

section Insert

variable {p q : ℕ} (ρ : LatticePath (p+1) q) (j : Fin (q+2))

/-- Position of the inserted vertex: the number of points of `ρ` below the level `j`. -/
def idx : ℕ := (Finset.univ.filter fun k => (ρ.pos k).2.val < j.val).card

theorem lt_idx_iff (k : Fin (p+1+q+1)) : k.val < idx ρ j ↔ (ρ.pos k).2.val < j.val := by
  constructor
  · intro h
    by_contra hk
    have hsub : (Finset.univ.filter fun k => (ρ.pos k).2.val < j.val) ⊆ Finset.Iio k := by
      intro u hu
      rw [Finset.mem_filter] at hu
      rw [Finset.mem_Iio]
      by_contra hle
      have := monotone_snd ρ (not_lt.1 hle)
      dsimp only at this
      omega
    have := Finset.card_le_card hsub
    rw [Fin.card_Iio] at this
    unfold idx at h
    omega
  · intro h
    have hsub : Finset.Iic k ⊆ Finset.univ.filter fun k => (ρ.pos k).2.val < j.val := by
      intro u hu
      rw [Finset.mem_Iic] at hu
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have := monotone_snd ρ hu
      dsimp only at this
      omega
    have := Finset.card_le_card hsub
    rw [Fin.card_Iic] at this
    unfold idx
    omega

theorem idx_le : idx ρ j ≤ p+1+q+1 := by
  refine (Finset.card_le_univ _).trans ?_
  rw [Fintype.card_fin]

/-- The crossing of the level `j` by `ρ`. -/
theorem idx_spec : j.val ≤ idx ρ j ∧ idx ρ j - j.val ≤ p+1 ∧
    (∀ k : Fin (p+1+q+1), k.val < idx ρ j → (ρ.pos k).1.val + j.val ≤ idx ρ j) ∧
    (∀ k : Fin (p+1+q+1), idx ρ j ≤ k.val → idx ρ j ≤ (ρ.pos k).1.val + j.val) := by
  have hj := j.isLt
  have hle := idx_le ρ j
  have below : ∀ h : 0 < idx ρ j,
      (ρ.pos ⟨idx ρ j - 1, by omega⟩).2.val + 1 = j.val := by
    intro h
    have h1 := (lt_idx_iff ρ j ⟨idx ρ j - 1, by omega⟩).1 (by show idx ρ j - 1 < idx ρ j; omega)
    by_cases hn : idx ρ j < p+1+q+1
    · have h2 := lt_idx_iff ρ j ⟨idx ρ j, hn⟩
      have h3 := monotone_fst ρ (show (⟨idx ρ j - 1, by omega⟩ : Fin (p+1+q+1)) ≤ ⟨idx ρ j, hn⟩ by
        rw [Fin.le_def]; show idx ρ j - 1 ≤ idx ρ j; omega)
      have r1 := rank ρ ⟨idx ρ j - 1, by omega⟩
      have r2 := rank ρ ⟨idx ρ j, hn⟩
      dsimp only at h2 h3 r1 r2
      omega
    · have e : (⟨idx ρ j - 1, by omega⟩ : Fin (p+1+q+1)) = Fin.last (p+1+q) := by
        refine Fin.ext ?_
        show idx ρ j - 1 = p+1+q
        omega
      rw [e] at h1 ⊢
      rw [ρ.stop] at h1 ⊢
      simp only [Fin.val_last] at h1 ⊢
      omega
  have above : ∀ hn : idx ρ j < p+1+q+1, (ρ.pos ⟨idx ρ j, hn⟩).2.val = j.val := by
    intro hn
    have h2 := lt_idx_iff ρ j ⟨idx ρ j, hn⟩
    dsimp only at h2
    by_cases h0 : 0 < idx ρ j
    · have h1 := below h0
      have h3 := monotone_fst ρ (show (⟨idx ρ j - 1, by omega⟩ : Fin (p+1+q+1)) ≤ ⟨idx ρ j, hn⟩ by
        rw [Fin.le_def]; show idx ρ j - 1 ≤ idx ρ j; omega)
      have r1 := rank ρ ⟨idx ρ j - 1, by omega⟩
      have r2 := rank ρ ⟨idx ρ j, hn⟩
      dsimp only at h3 r1 r2
      omega
    · have r := rank ρ ⟨idx ρ j, hn⟩
      dsimp only at r
      omega
  have hji : j.val ≤ idx ρ j := by
    by_cases h0 : 0 < idx ρ j
    · have h1 := below h0
      have r := rank ρ ⟨idx ρ j - 1, by omega⟩
      dsimp only at r
      omega
    · have hn : idx ρ j < p+1+q+1 := by omega
      have h1 := above hn
      have r := rank ρ ⟨idx ρ j, hn⟩
      dsimp only at r
      omega
  refine ⟨hji, ?_, ?_, ?_⟩
  · by_cases h0 : 0 < idx ρ j
    · have h1 := below h0
      have r := rank ρ ⟨idx ρ j - 1, by omega⟩
      have a := (ρ.pos ⟨idx ρ j - 1, by omega⟩).1.isLt
      dsimp only at r
      omega
    · omega
  · intro k hk
    have h0 : 0 < idx ρ j := by omega
    have h1 := below h0
    have r := rank ρ ⟨idx ρ j - 1, by omega⟩
    have h3 := monotone_fst ρ (show k ≤ (⟨idx ρ j - 1, by omega⟩ : Fin (p+1+q+1)) by
      rw [Fin.le_def]; show k.val ≤ idx ρ j - 1; omega)
    dsimp only at r h3
    omega
  · intro k hk
    have hn : idx ρ j < p+1+q+1 := by have := k.isLt; omega
    have h1 := above hn
    have r := rank ρ ⟨idx ρ j, hn⟩
    have h3 := monotone_fst ρ (show (⟨idx ρ j, hn⟩ : Fin (p+1+q+1)) ≤ k by
      rw [Fin.le_def]; exact hk)
    dsimp only at r h3
    omega

/-- The position of the inserted vertex as an element of `Fin`. -/
def pivot : Fin (p+1+q+1+1) := ⟨idx ρ j, Nat.lt_succ_of_le (idx_le ρ j)⟩

/-- The inserted vertex `(i - j, j)`. -/
def vertex : Fin (p+2) × Fin (q+2) :=
  (⟨idx ρ j - j.val, by have := (idx_spec ρ j).2.1; omega⟩, j)

/-- The vertices of the face: `ρ` with the level `j` skipped. -/
def face (k : Fin (p+1+q+1)) : Fin (p+2) × Fin (q+2) := ((ρ.pos k).1, j.succAbove (ρ.pos k).2)

def insPos : Fin (p+1+q+1+1) → Fin (p+2) × Fin (q+2) :=
  Fin.insertNth (α := fun _ => Fin (p+2) × Fin (q+2)) (pivot ρ j) (vertex ρ j) (face ρ j)

theorem insPos_pivot : insPos ρ j (pivot ρ j) = vertex ρ j :=
  Fin.insertNth_apply_same (α := fun _ => Fin (p+2) × Fin (q+2)) _ _ _

theorem insPos_succAbove (k : Fin (p+1+q+1)) : insPos ρ j ((pivot ρ j).succAbove k) = face ρ j k :=
  Fin.insertNth_apply_succAbove (α := fun _ => Fin (p+2) × Fin (q+2)) _ _ _ _

theorem monotone_insPos : Monotone (insPos ρ j) := by
  refine monotone_insertNth _ _ _ ?_ ?_ ?_
  · intro a b h
    refine ⟨?_, (Fin.strictMono_succAbove j).monotone ?_⟩
    · exact monotone_fst ρ h
    · exact monotone_snd ρ h
  · intro k hk
    have h1 := (idx_spec ρ j).2.2.1 k hk
    have h2 := (lt_idx_iff ρ j k).1 hk
    refine ⟨?_, ?_⟩
    · show (ρ.pos k).1.val ≤ idx ρ j - j.val
      omega
    · show (j.succAbove (ρ.pos k).2).val ≤ j.val
      rw [succAbove_val, if_pos h2]
      omega
  · intro k hk
    have h1 := (idx_spec ρ j).2.2.2 k hk
    have h2 : ¬ (ρ.pos k).2.val < j.val := fun h => by
      have := (lt_idx_iff ρ j k).2 h
      change idx ρ j ≤ k.val at hk
      omega
    refine ⟨?_, ?_⟩
    · show idx ρ j - j.val ≤ (ρ.pos k).1.val
      omega
    · show j.val ≤ (j.succAbove (ρ.pos k).2).val
      rw [succAbove_val, if_neg h2]
      omega

theorem rank_insPos (u : Fin (p+1+q+1+1)) :
    (insPos ρ j u).1.val + (insPos ρ j u).2.val = u.val := by
  rcases Fin.eq_self_or_eq_succAbove (pivot ρ j) u with h | ⟨k, h⟩
  · rw [h, insPos_pivot]
    show idx ρ j - j.val + j.val = idx ρ j
    have := (idx_spec ρ j).1
    omega
  · rw [h, insPos_succAbove, succAbove_val]
    show (ρ.pos k).1.val + (j.succAbove (ρ.pos k).2).val = _
    rw [succAbove_val]
    have r := rank ρ k
    have e : k.val < (pivot ρ j).val ↔ (ρ.pos k).2.val < j.val := lt_idx_iff ρ j k
    by_cases hk : (ρ.pos k).2.val < j.val
    · rw [if_pos hk, if_pos (e.2 hk)]
      exact r
    · rw [if_neg hk, if_neg (fun c => hk (e.1 c))]
      omega

/-- The lattice path of `Δ^{p+1} × Δ^{q+1}` obtained by inserting the vertex at level `j`. -/
def ins : LatticePath (p+1) (q+1) :=
  ofRank (p := p+1) (q := q+1) (insPos ρ j)
    (fun _ _ h => (monotone_insPos ρ j h).1) (fun _ _ h => (monotone_insPos ρ j h).2)
    (rank_insPos ρ j)

theorem ins_pivot : (ins ρ j).pos (pivot ρ j) = vertex ρ j := insPos_pivot ρ j

theorem ins_succAbove (k : Fin (p+1+q+1)) :
    (ins ρ j).pos ((pivot ρ j).succAbove k) = face ρ j k := insPos_succAbove ρ j k

theorem sum_snd_ins : (∑ u, ((ins ρ j).pos u).2.val) + idx ρ j =
    (∑ k, (ρ.pos k).2.val) + j.val + (p+1+q+1) := by
  have h : (∑ u, ((ins ρ j).pos u).2.val) =
      j.val + ∑ k : Fin (p+1+q+1), (j.succAbove (ρ.pos k).2).val := by
    refine (Fin.sum_univ_succAbove (n := p+1+q+1) (fun u => (insPos ρ j u).2.val)
      (pivot ρ j)).trans ?_
    congr 1
    · rw [insPos_pivot]
      rfl
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [insPos_succAbove]
      rfl
  have h2 : ∀ k : Fin (p+1+q+1), (j.succAbove (ρ.pos k).2).val =
      (ρ.pos k).2.val + (if ¬ (ρ.pos k).2.val < j.val then 1 else 0) := by
    intro k
    rw [succAbove_val]
    split_ifs <;> omega
  have h3 : (∑ k : Fin (p+1+q+1), (if ¬ (ρ.pos k).2.val < j.val then 1 else 0)) + idx ρ j
      = p+1+q+1 := by
    rw [Finset.sum_boole, Nat.cast_id]
    unfold idx
    rw [add_comm, Finset.filter_card_add_filter_neg_card_eq_card, Finset.card_univ,
      Fintype.card_fin]
  rw [h]
  simp only [h2, Finset.sum_add_distrib]
  omega

/-- The sign comparison: the inserted path has `i - j` more inversions. -/
theorem sign_exponent :
    (p+1)*(q+1) + (ins ρ j).invCount + idx ρ j =
      (p+1)*q + ρ.invCount + j.val + (p+1) + 2 * (idx ρ j - j.val) := by
  have a := two_invCount_add (ins ρ j)
  have b := two_invCount_add ρ
  have c := sum_snd_ins ρ j
  have d := (idx_spec ρ j).1
  have e1 : (p+1)*(q+1) = (p+1)*q + (p+1) := by ring
  have e2 : (q+1)*(q+1+1) = q*(q+1) + 2*(q+1) := by ring
  rw [e1, e2] at a
  rw [e1]
  omega

end Insert

section Delete

variable {p q : ℕ} (π : LatticePath (p+1) (q+1)) (i : Fin (p+1+q+1+1)) (j : Fin (q+2))

theorem sides (hj : (π.pos i).2 = j) (hne : ∀ k : Fin (p+1+q+1), (π.pos (i.succAbove k)).2 ≠ j)
    (k : Fin (p+1+q+1)) :
    (k.val < i.val → (π.pos (i.succAbove k)).2.val < j.val) ∧
      (i.val ≤ k.val → j.val < (π.pos (i.succAbove k)).2.val) := by
  have hn : (π.pos (i.succAbove k)).2.val ≠ j.val := fun h => hne k (Fin.ext h)
  have hi : (π.pos i).2.val = j.val := congrArg Fin.val hj
  have hv := succAbove_val i k
  constructor
  · intro h
    rw [if_pos h] at hv
    have := monotone_snd π (show i.succAbove k ≤ i by rw [Fin.le_def]; omega)
    dsimp only at this
    exact lt_of_le_of_ne (le_of_le_of_eq this hi) hn
  · intro h
    rw [if_neg (by omega)] at hv
    have := monotone_snd π (show i ≤ i.succAbove k by rw [Fin.le_def]; omega)
    dsimp only at this
    exact lt_of_le_of_ne (le_of_eq_of_le hi.symm this) (Ne.symm hn)

/-- Forgetting the only vertex of `π` at the level `j`. -/
def del (hj : (π.pos i).2 = j) (hne : ∀ k : Fin (p+1+q+1), (π.pos (i.succAbove k)).2 ≠ j) :
    LatticePath (p+1) q :=
  ofRank (p := p+1) (q := q)
    (fun k => ((π.pos (i.succAbove k)).1,
      ⟨if (π.pos (i.succAbove k)).2.val < j.val then (π.pos (i.succAbove k)).2.val
        else (π.pos (i.succAbove k)).2.val - 1, by
          have a := (π.pos (i.succAbove k)).2.isLt
          have b := j.isLt
          have hn : (π.pos (i.succAbove k)).2.val ≠ j.val := fun h => hne k (Fin.ext h)
          split_ifs <;> omega⟩))
    (fun a b h => monotone_fst π ((Fin.strictMono_succAbove i).monotone h))
    (fun a b h => by
      have m := monotone_snd π ((Fin.strictMono_succAbove i).monotone h)
      have na : (π.pos (i.succAbove a)).2.val ≠ j.val := fun c => hne a (Fin.ext c)
      have nb : (π.pos (i.succAbove b)).2.val ≠ j.val := fun c => hne b (Fin.ext c)
      dsimp only at m ⊢
      split_ifs <;> omega)
    (fun k => by
      have r := rank π (i.succAbove k)
      have s := sides π i j hj hne k
      have hv := succAbove_val i k
      dsimp only
      by_cases h : k.val < i.val
      · rw [if_pos h] at hv
        rw [if_pos (s.1 h)]
        omega
      · rw [if_neg h] at hv
        have := s.2 (not_lt.1 h)
        rw [if_neg (by omega)]
        omega)

theorem idx_del (hj : (π.pos i).2 = j) (hne : ∀ k : Fin (p+1+q+1), (π.pos (i.succAbove k)).2 ≠ j) :
    idx (del π i j hj hne) j = i.val := by
  have key : ∀ k : Fin (p+1+q+1), k.val < idx (del π i j hj hne) j ↔ k.val < i.val := by
    intro k
    rw [lt_idx_iff]
    have s := sides π i j hj hne k
    show (if (π.pos (i.succAbove k)).2.val < j.val then (π.pos (i.succAbove k)).2.val
        else (π.pos (i.succAbove k)).2.val - 1) < j.val ↔ k.val < i.val
    by_cases h : k.val < i.val
    · rw [if_pos (s.1 h)]
      exact ⟨fun _ => h, fun _ => s.1 h⟩
    · have := s.2 (not_lt.1 h)
      rw [if_neg (by omega)]
      exact ⟨fun c => by omega, fun c => absurd c h⟩
  have hle := idx_le (del π i j hj hne) j
  have hi := i.isLt
  rcases lt_trichotomy (idx (del π i j hj hne) j) i.val with h | h | h
  · have := key ⟨idx (del π i j hj hne) j, by omega⟩
    dsimp only at this
    omega
  · exact h
  · have := key ⟨i.val, by omega⟩
    dsimp only at this
    omega

theorem pivot_del (hj : (π.pos i).2 = j)
    (hne : ∀ k : Fin (p+1+q+1), (π.pos (i.succAbove k)).2 ≠ j) :
    pivot (del π i j hj hne) j = i :=
  Fin.ext (idx_del π i j hj hne)

theorem path_ext {a b : ℕ} {π ρ : LatticePath a b} (h : ∀ k, π.pos k = ρ.pos k) : π = ρ := by
  cases π
  cases ρ
  congr
  exact funext h

theorem ins_del (hj : (π.pos i).2 = j)
    (hne : ∀ k : Fin (p+1+q+1), (π.pos (i.succAbove k)).2 ≠ j) :
    ins (del π i j hj hne) j = π := by
  refine path_ext fun u => ?_
  have hp := pivot_del π i j hj hne
  rcases Fin.eq_self_or_eq_succAbove (pivot (del π i j hj hne) j) u with h | ⟨k, h⟩
  · rw [h, ins_pivot, hp]
    refine Prod.ext (Fin.ext ?_) hj.symm
    show idx (del π i j hj hne) j - j.val = (π.pos i).1.val
    rw [idx_del]
    have r := rank π i
    have : (π.pos i).2.val = j.val := congrArg Fin.val hj
    change (π.pos i).1.val + (π.pos i).2.val = i.val at r
    omega
  · rw [h, ins_succAbove, hp]
    refine Prod.ext rfl (Fin.ext ?_)
    show (j.succAbove ((del π i j hj hne).pos k).2).val = (π.pos (i.succAbove k)).2.val
    rw [succAbove_val]
    have s := sides π i j hj hne k
    show (if (if (π.pos (i.succAbove k)).2.val < j.val then (π.pos (i.succAbove k)).2.val
        else (π.pos (i.succAbove k)).2.val - 1) < j.val then _ else _) = _
    have hn : (π.pos (i.succAbove k)).2.val ≠ j.val := fun c => hne k (Fin.ext c)
    by_cases hb : (π.pos (i.succAbove k)).2.val < j.val
    · rw [if_pos hb, if_pos hb]
      show (if (π.pos (i.succAbove k)).2.val < j.val then (π.pos (i.succAbove k)).2.val
        else (π.pos (i.succAbove k)).2.val - 1) = _
      rw [if_pos hb]
    · rw [if_neg hb, if_neg (by omega)]
      show (if (π.pos (i.succAbove k)).2.val < j.val then (π.pos (i.succAbove k)).2.val
        else (π.pos (i.succAbove k)).2.val - 1) + 1 = _
      rw [if_neg hb]
      omega

end Delete

end VerticalFaces

open VerticalFaces

/-- Pardon, Remark 4.2.2: the outer faces of the subdivision missing a level of the second
coordinate are, with the sign `(-1)^{p+1}`, the subdivisions for the faces of the second factor. -/
theorem shuffle_vertical_faces :
  ∀ (p q : ℕ) (M : Type) [AddCommGroup M] (F : (Fin (p + 1 + q + 1) → Fin (p+2) × Fin (q+2)) → M),
  (∑ π : HA.LatticePath (p+1) (q+1), ∑ i : Fin (p+1+q+2),
    if Function.Surjective (fun k => (π.pos (i.succAbove k)).1) ∧
       ¬ Function.Surjective (fun k => (π.pos (i.succAbove k)).2) then
      ((-1 : ℤ) ^ ((p+1)*(q+1) + π.invCount + i.val)) • F (fun k => π.pos (i.succAbove k))
    else 0) = 
      ∑ j : Fin (q+2), ∑ ρ : HA.LatticePath (p+1) q,
        ((-1 : ℤ) ^ ((p+1)*q + ρ.invCount + j.val + (p+1))) • F (fun k => ((ρ.pos k).1, j.succAbove (ρ.pos k).2)) := by
  intro p q M _ F
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type', ← Finset.sum_filter]
  symm
  refine Finset.sum_bij
    (fun (y : Fin (q+2) × HA.LatticePath (p+1) q) _ => (ins y.2 y.1, pivot y.2 y.1)) ?_ ?_ ?_ ?_
  · intro y _
    have hf : (fun k => (ins y.2 y.1).pos ((pivot y.2 y.1).succAbove k)) = face y.2 y.1 :=
      funext (ins_succAbove y.2 y.1)
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩
    · have h1 : (fun k => ((ins y.2 y.1).pos ((pivot y.2 y.1).succAbove k)).1) =
          fun k => (y.2.pos k).1 :=
        funext fun k => congrArg (fun z => z.1) (congrFun hf k)
      exact h1.symm ▸ surj_fst y.2
    · intro h
      obtain ⟨k, hk⟩ := h y.1
      have e := congrArg (fun z => z.2) (congrFun hf k)
      exact Fin.succAbove_ne y.1 (y.2.pos k).2 (e.symm.trans hk)
  · intro y₁ _ y₂ _ h
    obtain ⟨j₁, ρ₁⟩ := y₁
    obtain ⟨j₂, ρ₂⟩ := y₂
    have h1 : ins ρ₁ j₁ = ins ρ₂ j₂ := congrArg Prod.fst h
    have h2 : pivot ρ₁ j₁ = pivot ρ₂ j₂ := congrArg Prod.snd h
    have hj : j₁ = j₂ := by
      have a := congrArg (fun z => z.2) (ins_pivot ρ₁ j₁)
      have b := congrArg (fun z => z.2) (ins_pivot ρ₂ j₂)
      rw [h1, h2] at a
      exact a.symm.trans b
    subst hj
    have hρ : ρ₁ = ρ₂ := by
      refine path_ext fun k => ?_
      have a := ins_succAbove ρ₁ j₁ k
      have b := ins_succAbove ρ₂ j₁ k
      rw [h1, h2] at a
      have c := a.symm.trans b
      exact Prod.ext (congrArg (fun z => z.1) c)
        (Fin.succAbove_right_injective (congrArg (fun z => z.2) c))
    subst hρ
    rfl
  · intro x hx
    obtain ⟨π, i⟩ := x
    obtain ⟨-, -, hsnd⟩ := Finset.mem_filter.1 hx
    simp only [Function.Surjective, not_forall, not_exists] at hsnd
    obtain ⟨j, hne⟩ := hsnd
    have hj : (π.pos i).2 = j := by
      obtain ⟨u, hu⟩ := surj_snd π j
      rcases Fin.eq_self_or_eq_succAbove (n := p+1+q+1) i u with h | ⟨k, h⟩
      · rw [← h]
        exact hu
      · exact absurd (h ▸ hu) (hne k)
    refine ⟨(j, del π i j hj hne), Finset.mem_univ _, ?_⟩
    exact Prod.ext (ins_del π i j hj hne) (pivot_del π i j hj hne)
  · intro y _
    have hf : (fun k => (ins y.2 y.1).pos ((pivot y.2 y.1).succAbove k)) = face y.2 y.1 :=
      funext (ins_succAbove y.2 y.1)
    have hs : ((-1 : ℤ) ^ ((p+1)*(q+1) + (ins y.2 y.1).invCount + (pivot y.2 y.1).val)) =
        (-1 : ℤ) ^ ((p+1)*q + y.2.invCount + y.1.val + (p+1)) := by
      rw [show (pivot y.2 y.1).val = idx y.2 y.1 from rfl, sign_exponent, pow_add, pow_mul,
        neg_one_sq, one_pow, mul_one]
    exact (congrArg₂ (fun (a : ℤ) (b : M) => a • b) hs (congrArg F hf)).symm

end ImplicitAtlas.Full.VA
end
