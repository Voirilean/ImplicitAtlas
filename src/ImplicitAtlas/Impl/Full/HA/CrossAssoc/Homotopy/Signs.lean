import ImplicitAtlas.Impl.Full.HA.CrossAssoc.Homotopy.Paths
noncomputable section
open BigOperators
open ImplicitAtlas.Full.HA
namespace ImplicitAtlas.Impl.Full.HA.CrossAssoc.Homotopy

private def weight {a b : ℕ} (v : LatticePath a b) (k : Fin (a+b)) : ℕ :=
  if (v.pos k.succ).2.val = (v.pos k.castSucc).2.val + 1 then
    (v.pos k.castSucc).1.val else 0

private theorem weight_sum {a b : ℕ} (v : LatticePath a b) :
    (∑ k, weight v k) = v.invCount := rfl

private def extWeight {m : ℕ} (w : Fin m → ℕ) (i : ℕ) : ℕ :=
  if h : i < m then w ⟨i,h⟩ else 0

private theorem sum_telescope (n : ℕ) (F : Fin (n+1) → ℕ) (W : Fin n → ℕ)
    (h : ∀ k, W k + F k.castSucc = F k.succ) :
    (∑ k, W k) + F 0 = F (Fin.last n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have H := ih (fun i => F i.castSucc) (fun i => W i.castSucc) (by
      intro k
      have hk := h k.castSucc
      change W k.castSucc + F k.castSucc.castSucc = F k.succ.castSucc
      exact hk)
    rw [Fin.sum_univ_castSucc]
    have he := h (Fin.last n)
    change (∑ i : Fin n, W i.castSucc) + F 0 = F (Fin.last n).castSucc at H
    change W (Fin.last n) + F (Fin.last n).castSucc = F (Fin.last (n+1)) at he
    omega

private theorem pull_sum {n m : ℕ} (f : Fin (n+1) → Fin (m+1)) (w : Fin m → ℕ)
    (h0 : f 0 = 0) (hE : f (Fin.last n) = Fin.last m)
    (hstep : ∀ k : Fin n, (f k.succ).val = (f k.castSucc).val ∨
      (f k.succ).val = (f k.castSucc).val + 1) :
    (∑ k : Fin n, if (f k.succ).val = (f k.castSucc).val+1 then
       extWeight w (f k.castSucc).val else 0) = ∑ j : Fin m, w j := by
  let P := fun i => ∑ t ∈ Finset.range (f i).val, extWeight w t
  have hP (k : Fin n) :
      (if (f k.succ).val = (f k.castSucc).val+1 then extWeight w (f k.castSucc).val else 0) +
      P k.castSucc = P k.succ := by
    dsimp [P]
    rcases hstep k with he | he
    · rw [he]
      simp
    · rw [if_pos he, he, Finset.sum_range_succ, Nat.add_comm]
  have h := sum_telescope n P _ hP
  have hP0 : P 0=0 := by simp [P,h0]
  have hPE : P (Fin.last n) = ∑ j : Fin m, w j := by
    dsimp [P]
    rw [hE]
    change (∑ t ∈ Finset.range m, extWeight w t) = ∑ j : Fin m, w j
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun j _ => by simp [extWeight, j.isLt]
  rw [hP0, hPE, add_zero] at h
  exact h

private theorem pull_eval {a b : ℕ} (v : LatticePath a b) (i j : Fin (a+b+1))
    (hs : j.val = i.val ∨ j.val = i.val+1) :
    (if j.val = i.val+1 then extWeight (weight v) i.val else 0) =
      (if (v.pos j).2.val = (v.pos i).2.val+1 then (v.pos i).1.val else 0) := by
  rcases hs with h | h
  · have he : j=i := Fin.ext h
    subst j
    simp
  · have hi : i.val < a+b := by have hj := j.isLt; omega
    let k : Fin (a+b) := ⟨i.val,hi⟩
    have he : i = k.castSucc := Fin.ext rfl
    have he' : j = k.succ := Fin.ext h
    rw [if_pos h]
    rw [extWeight, dif_pos hi]
    change weight v k = _
    rw [he,he']
    rfl

private def tripleWeight {n p q r : ℕ}
    (v : Fin (n+1) → Fin (p+1) × (Fin (q+1) × Fin (r+1))) (k : Fin n) : ℕ :=
  (if (v k.succ).2.1.val = (v k.castSucc).2.1.val + 1 then (v k.castSucc).1.val else 0) +
  (if (v k.succ).2.2.val = (v k.castSucc).2.2.val + 1 then
      (v k.castSucc).1.val + (v k.castSucc).2.1.val else 0)

private theorem leftWeight_sum (p q r : ℕ) (l : LeftPaths p q r) :
    l.1.invCount + l.2.invCount = ∑ k, tripleWeight (leftVertex l) k := by
  have H := pull_sum (fun k => (l.2.pos k).1) (weight l.1)
    (by change (l.2.pos 0).1=0; rw [l.2.start])
    (by change (l.2.pos (Fin.last (p+q+r))).1 = Fin.last (p+q); rw [l.2.stop])
    (fun k => by
      change (l.2.pos k.succ).1.val = (l.2.pos k.castSucc).1.val ∨
        (l.2.pos k.succ).1.val = (l.2.pos k.castSucc).1.val+1
      rcases l.2.step k with ⟨h,_⟩ | ⟨h,_⟩
      · exact Or.inr h
      · exact Or.inl h)
  rw [weight_sum] at H
  rw [← H, ← weight_sum l.2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  dsimp only
  have hh : (l.2.pos k.succ).1.val = (l.2.pos k.castSucc).1.val ∨
        (l.2.pos k.succ).1.val = (l.2.pos k.castSucc).1.val+1 := by
    rcases l.2.step k with ⟨h,_⟩ | ⟨h,_⟩
    · exact Or.inr h
    · exact Or.inl h
  rw [pull_eval l.1 _ _ hh]
  unfold tripleWeight leftVertex weight
  rw [path_pos_sum]

private def rightNative {p q r : ℕ} (s : RightPaths p q r) (k : Fin (p+(q+r)+1)) :
    Fin (p+1) × (Fin (q+1) × Fin (r+1)) :=
  ((s.2.pos k).1, (s.1.pos (s.2.pos k).2).1, (s.1.pos (s.2.pos k).2).2)

private theorem rightWeight_native (p q r : ℕ) (s : RightPaths p q r) :
    s.1.invCount + s.2.invCount = ∑ k, tripleWeight (rightNative s) k := by
  have H := pull_sum (fun k => (s.2.pos k).2) (weight s.1)
    (by change (s.2.pos 0).2=0; rw [s.2.start])
    (by change (s.2.pos (Fin.last (p+(q+r)))).2 = Fin.last (q+r); rw [s.2.stop])
    (fun k => by
      change (s.2.pos k.succ).2.val = (s.2.pos k.castSucc).2.val ∨
        (s.2.pos k.succ).2.val = (s.2.pos k.castSucc).2.val+1
      rcases s.2.step k with ⟨_,h⟩ | ⟨_,h⟩
      · exact Or.inl h
      · exact Or.inr h)
  rw [weight_sum] at H
  rw [← H, ← weight_sum s.2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  dsimp only
  have hh : (s.2.pos k.succ).2.val = (s.2.pos k.castSucc).2.val ∨
        (s.2.pos k.succ).2.val = (s.2.pos k.castSucc).2.val+1 := by
    rcases s.2.step k with ⟨_,h⟩ | ⟨_,h⟩
    · exact Or.inl h
    · exact Or.inr h
  rw [pull_eval s.1 _ _ hh]
  unfold tripleWeight rightNative weight
  dsimp only
  have h1 := path_pos_sum s.1 (s.2.pos k.castSucc).2
  have h2 := path_pos_sum s.1 (s.2.pos k.succ).2
  have hlo := path_snd_mono s.2 (Fin.castSucc_lt_succ k).le
  have h3 := Fin.le_def.mp (path_fst_mono s.1 hlo)
  have h4 := Fin.le_def.mp (path_snd_mono s.1 hlo)
  change (s.1.pos (s.2.pos k.castSucc).2).1.val ≤ (s.1.pos (s.2.pos k.succ).2).1.val at h3
  change (s.1.pos (s.2.pos k.castSucc).2).2.val ≤ (s.1.pos (s.2.pos k.succ).2).2.val at h4
  change (s.2.pos k.castSucc).2 ≤ (s.2.pos k.succ).2 at hlo
  rcases hh with he | he <;> split_ifs <;> omega

private theorem rightWeight_sum (p q r : ℕ) (s : RightPaths p q r) :
    s.1.invCount + s.2.invCount = ∑ k, tripleWeight (rightVertex s) k := by
  rw [rightWeight_native]
  symm
  let e : Fin (p+q+r) ≃ Fin (p+(q+r)) :=
    (Fin.castOrderIso (by omega)).toEquiv
  refine (Finset.sum_congr rfl (fun k _ => ?_)).trans (Equiv.sum_comp e _)
  have h1 : Fin.cast (by omega) k.succ = (e k).succ := Fin.ext rfl
  have h2 : Fin.cast (by omega) k.castSucc = (e k).castSucc := Fin.ext rfl
  unfold tripleWeight rightVertex rightNative
  rw [h1,h2]

theorem invCount_assoc :
    ∀ (p q r : ℕ) (l : LeftPaths p q r) (s : RightPaths p q r),
      (∀ k, leftVertex l k = rightVertex s k) →
        l.1.invCount + l.2.invCount = s.1.invCount + s.2.invCount := by
  intro p q r l s h
  rw [leftWeight_sum,rightWeight_sum,funext h]

end ImplicitAtlas.Impl.Full.HA.CrossAssoc.Homotopy
