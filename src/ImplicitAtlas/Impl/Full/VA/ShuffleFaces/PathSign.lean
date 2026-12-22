/-
VA03ELS · Pardon Remark 4.2.2：格路的两种计数与 `(1,1)` 情形的方形符号。

`HA.LatticePath.invCount` 在每个纵步累计此前已走的横步数。沿格路对 `a_k * b_k` 做望远镜
求和可知：它与"每个横步累计此前已走的纵步数"之和恰为 `p * q`。
-/
import Mathlib
import ImplicitAtlas.Specs.Full.HA.HomotopyTensor

noncomputable section

namespace ImplicitAtlas.Full.VA

/-- 两种格路计数之和等于 `p * q`。横步指第一坐标加一，纵步指第二坐标加一。 -/
theorem latticePath_invCount_add_coinv {p q : ℕ} (π : HA.LatticePath p q) :
    π.invCount + (∑ k : Fin (p+q),
      if (π.pos k.succ).1.val = (π.pos k.castSucc).1.val + 1
      then (π.pos k.castSucc).2.val else 0) = p * q := by
  set f : Fin (p+q+1) → ℕ := fun k => (π.pos k).1.val * (π.pos k).2.val with hf
  have hterm : ∀ k : Fin (p+q),
      (if (π.pos k.succ).2.val = (π.pos k.castSucc).2.val + 1
        then (π.pos k.castSucc).1.val else 0)
      + (if (π.pos k.succ).1.val = (π.pos k.castSucc).1.val + 1
        then (π.pos k.castSucc).2.val else 0)
      + f k.castSucc = f k.succ := by
    intro k
    rcases π.step k with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [if_neg (by omega), if_pos h1]
      simp only [hf, h1, h2]
      ring
    · rw [if_pos h2, if_neg (by omega)]
      simp only [hf, h1, h2]
      ring
  have hsum := Finset.sum_congr rfl fun k (_ : k ∈ Finset.univ) => hterm k
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  have hs := Fin.sum_univ_succ f
  have hc := Fin.sum_univ_castSucc f
  have h0 : f 0 = 0 := by simp [hf, π.start]
  have hl : f (Fin.last (p+q)) = p * q := by simp [hf, π.stop]
  unfold HA.LatticePath.invCount
  omega

/-- `(1,1)` 格路只有一个纵步计数，它等于中间格点的第一坐标。 -/
theorem latticePath_invCount_one_one (π : HA.LatticePath 1 1) :
    π.invCount = (π.pos ⟨1, by decide⟩).1.val := by
  have h0 := π.step ⟨0, by decide⟩
  have h1 := π.step ⟨1, by decide⟩
  have e00 : (⟨0, by decide⟩ : Fin (1+1)).castSucc = (0 : Fin (1+1+1)) := rfl
  have e01 : (⟨0, by decide⟩ : Fin (1+1)).succ = (⟨1, by decide⟩ : Fin (1+1+1)) := rfl
  have e10 : (⟨1, by decide⟩ : Fin (1+1)).castSucc = (⟨1, by decide⟩ : Fin (1+1+1)) := rfl
  have e11 : (⟨1, by decide⟩ : Fin (1+1)).succ = Fin.last (1+1) := rfl
  rw [e00, e01, π.start] at h0
  rw [e10, e11, π.stop] at h1
  dsimp only at h0 h1
  simp only [Fin.val_zero, Fin.val_last] at h0 h1
  have hsum : π.invCount =
      (if (π.pos ⟨1, by decide⟩).2.val = (π.pos 0).2.val + 1 then (π.pos 0).1.val else 0)
      + (if (π.pos (Fin.last (1+1))).2.val = (π.pos ⟨1, by decide⟩).2.val + 1
          then (π.pos ⟨1, by decide⟩).1.val else 0) := by
    unfold HA.LatticePath.invCount
    exact Fin.sum_univ_two _
  rw [π.start, π.stop] at hsum
  dsimp only at hsum
  simp only [Fin.val_zero, Fin.val_last] at hsum
  rw [hsum]
  rcases h0 with ⟨a, b⟩ | ⟨a, b⟩
  · rw [if_neg (by omega), if_pos (by omega)]
    omega
  · rw [if_pos (by omega), if_neg (by omega)]
    omega

/-- Pardon Remark 4.2.2：两种格路计数之和为 `p * q`；`(1,1)` 时修正符号横纵为正、纵横为负。 -/
theorem shuffle_path_complement :
    (∀ (p q : ℕ) (π : HA.LatticePath p q),
      π.invCount + (∑ k : Fin (p+q),
        if (π.pos k.succ).1.val = (π.pos k.castSucc).1.val + 1
        then (π.pos k.castSucc).2.val else 0) = p * q)
    ∧ (∀ π : HA.LatticePath 1 1, (-1 : ℤ) ^ (1 + π.invCount) =
      if (π.pos ⟨1, by decide⟩).1.val = 1 then 1 else -1) := by
  refine ⟨fun p q π => latticePath_invCount_add_coinv π, fun π => ?_⟩
  rw [latticePath_invCount_one_one π]
  have hlt := (π.pos ⟨1, by decide⟩).1.isLt
  rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
  · have h0 : (π.pos ⟨1, by decide⟩).1.val = 0 := by omega
    rw [h0]
    norm_num
  · rw [h]
    norm_num

end ImplicitAtlas.Full.VA

end
