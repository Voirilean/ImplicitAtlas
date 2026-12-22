/-
VA03ELC · Pardon Remark 4.2.2：乘积单形细分的内部转角面反号抵消。

删去格路的一个顶点后两个投影仍满射，恰当该顶点是内部转角。把转角处的横纵两步交换
给出无不动点对合：删点后的序列不变，`invCount` 改变一。
-/
import Mathlib
import ImplicitAtlas.Specs.Full.HA.HomotopyTensor

noncomputable section

namespace ImplicitAtlas.Full.VA

open scoped Classical

section Corner

variable {p q : ℕ}

private theorem path_ext {π ρ : HA.LatticePath p q} (h : π.pos = ρ.pos) : π = ρ := by
  cases π
  cases ρ
  simp only at h
  subst h
  rfl

private theorem coord_add (π : HA.LatticePath p q) (v : Fin (p+q+1)) :
    (π.pos v).1.val + (π.pos v).2.val = v.val := by
  induction v using Fin.induction with
  | zero => simp [π.start]
  | succ k ih =>
    simp only [Fin.val_succ, Fin.coe_castSucc] at ih ⊢
    rcases π.step k with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

private theorem fst_mono (π : HA.LatticePath p q) : Monotone fun v => (π.pos v).1.val := by
  rw [Fin.monotone_iff_le_succ]
  intro k
  rcases π.step k with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega

private theorem snd_mono (π : HA.LatticePath p q) : Monotone fun v => (π.pos v).2.val := by
  rw [Fin.monotone_iff_le_succ]
  intro k
  rcases π.step k with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega

/-- 前一个顶点指标 (在 `0` 处取 `0`)。 -/
private def prv (i : Fin (p+q+1)) : Fin (p+q+1) := ⟨i.val - 1, by omega⟩

/-- 后一个顶点指标 (在末端取末端)。 -/
private def nxt (i : Fin (p+q+1)) : Fin (p+q+1) := ⟨min (i.val + 1) (p+q), by omega⟩

/-- 内部转角：前后两个顶点相差 `(1,1)`。 -/
private def IsCorner (π : HA.LatticePath p q) (i : Fin (p+q+1)) : Prop :=
  0 < i.val ∧ i.val < p+q ∧
    (π.pos (nxt i)).1.val = (π.pos (prv i)).1.val + 1 ∧
    (π.pos (nxt i)).2.val = (π.pos (prv i)).2.val + 1

private theorem prv_le (i : Fin (p+q+1)) : prv i ≤ i := by
  rw [Fin.le_def]
  show i.val - 1 ≤ i.val
  omega

private theorem le_nxt (i : Fin (p+q+1)) : i ≤ nxt i := by
  have := i.isLt
  rw [Fin.le_def]
  show i.val ≤ min (i.val + 1) (p+q)
  omega

private theorem prv_ne {i : Fin (p+q+1)} (h : 0 < i.val) : prv i ≠ i := by
  intro e
  have : i.val - 1 = i.val := congrArg Fin.val e
  omega

private theorem nxt_ne {i : Fin (p+q+1)} (h : i.val < p+q) : nxt i ≠ i := by
  intro e
  have : min (i.val + 1) (p+q) = i.val := congrArg Fin.val e
  omega

/-- 转角顶点的对角像 `prev + next - cur`。 -/
private def mirror (π : HA.LatticePath p q) (i : Fin (p+q+1)) : Fin (p+1) × Fin (q+1) :=
  (⟨(π.pos (prv i)).1.val + (π.pos (nxt i)).1.val - (π.pos i).1.val, by
      have h1 : (π.pos (prv i)).1.val ≤ (π.pos i).1.val := fst_mono π (prv_le i)
      have h2 := (π.pos (nxt i)).1.isLt
      omega⟩,
   ⟨(π.pos (prv i)).2.val + (π.pos (nxt i)).2.val - (π.pos i).2.val, by
      have h1 : (π.pos (prv i)).2.val ≤ (π.pos i).2.val := snd_mono π (prv_le i)
      have h2 := (π.pos (nxt i)).2.isLt
      omega⟩)

/-- 在内部转角处交换横纵两步。 -/
private def swapPath (π : HA.LatticePath p q) (i : Fin (p+q+1)) (h : IsCorner π i) :
    HA.LatticePath p q where
  pos := Function.update π.pos i (mirror π i)
  start := by
    have h0 := h.1
    rw [Function.update_apply, if_neg, π.start]
    intro e
    have : 0 = i.val := congrArg Fin.val e
    omega
  stop := by
    have h1 := h.2.1
    rw [Function.update_apply, if_neg, π.stop]
    intro e
    have : p+q = i.val := congrArg Fin.val e
    omega
  step := by
    intro k
    obtain ⟨h0, hlt, hc1, hc2⟩ := h
    by_cases hs : k.succ = i
    · have hval : k.val + 1 = i.val := congrArg Fin.val hs
      have hk : k.castSucc = prv i := by
        apply Fin.ext
        show k.val = i.val - 1
        omega
      have hne : k.castSucc ≠ i := hk ▸ prv_ne h0
      have hstep := π.step k
      rw [hs, hk] at hstep
      simp only [Function.update_apply, if_pos hs, if_neg hne]
      rw [hk]
      dsimp only [mirror]
      rcases hstep with ⟨a, b⟩ | ⟨a, b⟩
      · right; omega
      · left; omega
    · by_cases hc : k.castSucc = i
      · have hval : k.val = i.val := congrArg Fin.val hc
        have hk : k.succ = nxt i := by
          apply Fin.ext
          show k.val + 1 = min (i.val + 1) (p+q)
          omega
        have hstep := π.step ⟨i.val - 1, by omega⟩
        have e1 : (⟨i.val - 1, by omega⟩ : Fin (p+q)).succ = i := by
          apply Fin.ext
          show i.val - 1 + 1 = i.val
          omega
        have e2 : (⟨i.val - 1, by omega⟩ : Fin (p+q)).castSucc = prv i := rfl
        rw [e1, e2] at hstep
        simp only [Function.update_apply, if_neg hs, if_pos hc]
        rw [hk]
        dsimp only [mirror]
        rcases hstep with ⟨a, b⟩ | ⟨a, b⟩
        · left; omega
        · right; omega
      · simp only [Function.update_apply, if_neg hs, if_neg hc]
        exact π.step k

private theorem swapPath_pos_self (π : HA.LatticePath p q) (i : Fin (p+q+1))
    (h : IsCorner π i) : (swapPath π i h).pos i = mirror π i := by
  show Function.update π.pos i (mirror π i) i = _
  rw [Function.update_apply, if_pos rfl]

private theorem swapPath_pos_of_ne (π : HA.LatticePath p q) (i : Fin (p+q+1))
    (h : IsCorner π i) {v : Fin (p+q+1)} (hv : v ≠ i) : (swapPath π i h).pos v = π.pos v := by
  show Function.update π.pos i (mirror π i) v = _
  rw [Function.update_apply, if_neg hv]

private theorem isCorner_swapPath (π : HA.LatticePath p q) (i : Fin (p+q+1))
    (h : IsCorner π i) : IsCorner (swapPath π i h) i := by
  obtain ⟨h0, hlt, hc1, hc2⟩ := id h
  refine ⟨h0, hlt, ?_, ?_⟩
  · rw [swapPath_pos_of_ne π i h (nxt_ne hlt), swapPath_pos_of_ne π i h (prv_ne h0)]
    exact hc1
  · rw [swapPath_pos_of_ne π i h (nxt_ne hlt), swapPath_pos_of_ne π i h (prv_ne h0)]
    exact hc2

private theorem swapPath_swapPath (π : HA.LatticePath p q) (i : Fin (p+q+1))
    (h : IsCorner π i) (h' : IsCorner (swapPath π i h) i) :
    swapPath (swapPath π i h) i h' = π := by
  obtain ⟨h0, hlt, hc1, hc2⟩ := id h
  have hm : mirror (swapPath π i h) i = π.pos i := by
    have a1 : (π.pos i).1.val ≤ (π.pos (nxt i)).1.val := fst_mono π (le_nxt i)
    have a2 : (π.pos i).2.val ≤ (π.pos (nxt i)).2.val := snd_mono π (le_nxt i)
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · dsimp only [mirror]
      rw [swapPath_pos_self, swapPath_pos_of_ne π i h (nxt_ne hlt),
        swapPath_pos_of_ne π i h (prv_ne h0)]
      dsimp only [mirror]
      omega
    · dsimp only [mirror]
      rw [swapPath_pos_self, swapPath_pos_of_ne π i h (nxt_ne hlt),
        swapPath_pos_of_ne π i h (prv_ne h0)]
      dsimp only [mirror]
      omega
  apply path_ext
  funext v
  by_cases hv : v = i
  · subst hv
    rw [swapPath_pos_self, hm]
  · rw [swapPath_pos_of_ne _ _ _ hv, swapPath_pos_of_ne _ _ _ hv]

private theorem swapPath_ne (π : HA.LatticePath p q) (i : Fin (p+q+1))
    (h : IsCorner π i) : swapPath π i h ≠ π := by
  intro e
  have e' := congrArg (fun ρ : HA.LatticePath p q => (ρ.pos i).1.val) e
  dsimp only at e'
  rw [swapPath_pos_self] at e'
  dsimp only [mirror] at e'
  obtain ⟨_, _, hc1, _⟩ := h
  omega

/-- 第 `k` 步对 `invCount` 的贡献。 -/
private def stepWeight (ρ : HA.LatticePath p q) (k : Fin (p+q)) : ℕ :=
  if (ρ.pos k.succ).2.val = (ρ.pos k.castSucc).2.val + 1 then (ρ.pos k.castSucc).1.val else 0

private theorem invCount_swapPath (π : HA.LatticePath p q) (i : Fin (p+q+1))
    (h : IsCorner π i) :
    (swapPath π i h).invCount = π.invCount + 1 ∨
      π.invCount = (swapPath π i h).invCount + 1 := by
  obtain ⟨h0, hlt, hc1, hc2⟩ := id h
  obtain ⟨k1, hk1⟩ : ∃ k : Fin (p+q), k.val = i.val - 1 := ⟨⟨i.val - 1, by omega⟩, rfl⟩
  obtain ⟨k2, hk2⟩ : ∃ k : Fin (p+q), k.val = i.val := ⟨⟨i.val, hlt⟩, rfl⟩
  have e1 : k1.succ = i := by
    apply Fin.ext
    show k1.val + 1 = i.val
    omega
  have e2 : k1.castSucc = prv i := by
    apply Fin.ext
    show k1.val = i.val - 1
    omega
  have e3 : k2.castSucc = i := by
    apply Fin.ext
    show k2.val = i.val
    omega
  have e4 : k2.succ = nxt i := by
    apply Fin.ext
    show k2.val + 1 = min (i.val + 1) (p+q)
    omega
  have hne : k1 ≠ k2 := by
    intro e
    have := congrArg Fin.val e
    omega
  have hsplit : ∀ ρ : HA.LatticePath p q, ρ.invCount =
      (∑ k ∈ Finset.univ \ {k1, k2}, stepWeight ρ k) +
        (stepWeight ρ k1 + stepWeight ρ k2) := by
    intro ρ
    rw [← Finset.sum_pair hne (f := stepWeight ρ)]
    exact (Finset.sum_sdiff (Finset.subset_univ {k1, k2})).symm
  have hrest : (∑ k ∈ Finset.univ \ {k1, k2}, stepWeight (swapPath π i h) k) =
      ∑ k ∈ Finset.univ \ {k1, k2}, stepWeight π k := by
    apply Finset.sum_congr rfl
    intro k hk
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, not_or] at hk
    have hs : k.succ ≠ i := fun e => hk.1 (Fin.succ_injective _ (e.trans e1.symm))
    have hc : k.castSucc ≠ i := fun e => hk.2 (Fin.castSucc_injective _ (e.trans e3.symm))
    unfold stepWeight
    rw [swapPath_pos_of_ne π i h hs, swapPath_pos_of_ne π i h hc]
  rw [hsplit π, hsplit (swapPath π i h), hrest]
  have hstep := π.step k1
  rw [e1, e2] at hstep
  unfold stepWeight
  rw [e1, e2, e3, e4, swapPath_pos_self, swapPath_pos_of_ne π i h (nxt_ne hlt),
    swapPath_pos_of_ne π i h (prv_ne h0)]
  dsimp only [mirror]
  rcases hstep with ⟨a, b⟩ | ⟨a, b⟩
  · right
    split_ifs <;> omega
  · left
    split_ifs <;> omega

/-- 删点后两投影满射蕴含该点是内部转角。 -/
private theorem isCorner_of_surjective (π : HA.LatticePath p q) (i : Fin (p+q+1))
    (h1 : Function.Surjective fun k : Fin (p+q) => (π.pos (i.succAbove k)).1)
    (h2 : Function.Surjective fun k : Fin (p+q) => (π.pos (i.succAbove k)).2) :
    IsCorner π i := by
  have hsum := coord_add π
  have ha := fst_mono π
  have hb := snd_mono π
  obtain ⟨k, hk⟩ := h1 (π.pos i).1
  obtain ⟨l, hl⟩ := h2 (π.pos i).2
  have hk' : (π.pos (i.succAbove k)).1.val = (π.pos i).1.val := congrArg Fin.val hk
  have hl' : (π.pos (i.succAbove l)).2.val = (π.pos i).2.val := congrArg Fin.val hl
  have hv : (i.succAbove k).val ≠ i.val := fun e => Fin.succAbove_ne i k (Fin.ext e)
  have hw : (i.succAbove l).val ≠ i.val := fun e => Fin.succAbove_ne i l (Fin.ext e)
  generalize i.succAbove k = v at hv hk'
  generalize i.succAbove l = w at hw hl'
  have hvlt := v.isLt
  have hwlt := w.isLt
  have hi := i.isLt
  have h0 : 0 < i.val := by
    by_contra h
    obtain ⟨one, hone⟩ : ∃ u : Fin (p+q+1), u.val = 1 := ⟨⟨1, by omega⟩, rfl⟩
    have a1 : (π.pos one).1.val ≤ (π.pos v).1.val := ha (by rw [Fin.le_def]; omega)
    have a2 : (π.pos one).2.val ≤ (π.pos w).2.val := hb (by rw [Fin.le_def]; omega)
    have s1 := hsum one
    have s2 := hsum i
    omega
  have hn : i.val < p+q := by
    by_contra h
    obtain ⟨pen, hpen⟩ : ∃ u : Fin (p+q+1), u.val = p+q-1 := ⟨⟨p+q-1, by omega⟩, rfl⟩
    have a1 : (π.pos v).1.val ≤ (π.pos pen).1.val := ha (by rw [Fin.le_def]; omega)
    have a2 : (π.pos w).2.val ≤ (π.pos pen).2.val := hb (by rw [Fin.le_def]; omega)
    have s1 := hsum pen
    have s2 := hsum i
    omega
  have hp : (prv i).val = i.val - 1 := rfl
  have hnx : (nxt i).val = i.val + 1 := by
    show min (i.val + 1) (p+q) = i.val + 1
    omega
  have ap : (π.pos (prv i)).1.val ≤ (π.pos i).1.val := ha (prv_le i)
  have bp : (π.pos (prv i)).2.val ≤ (π.pos i).2.val := hb (prv_le i)
  have an : (π.pos i).1.val ≤ (π.pos (nxt i)).1.val := ha (le_nxt i)
  have bn : (π.pos i).2.val ≤ (π.pos (nxt i)).2.val := hb (le_nxt i)
  have ka : (π.pos (prv i)).1.val = (π.pos i).1.val ∨
      (π.pos (nxt i)).1.val = (π.pos i).1.val := by
    rcases lt_or_gt_of_ne hv with h | h
    · left
      have : (π.pos v).1.val ≤ (π.pos (prv i)).1.val := ha (by rw [Fin.le_def]; omega)
      omega
    · right
      have : (π.pos (nxt i)).1.val ≤ (π.pos v).1.val := ha (by rw [Fin.le_def]; omega)
      omega
  have kb : (π.pos (prv i)).2.val = (π.pos i).2.val ∨
      (π.pos (nxt i)).2.val = (π.pos i).2.val := by
    rcases lt_or_gt_of_ne hw with h | h
    · left
      have : (π.pos w).2.val ≤ (π.pos (prv i)).2.val := hb (by rw [Fin.le_def]; omega)
      omega
    · right
      have : (π.pos (nxt i)).2.val ≤ (π.pos w).2.val := hb (by rw [Fin.le_def]; omega)
      omega
  have s1 := hsum (prv i)
  have s2 := hsum i
  have s3 := hsum (nxt i)
  exact ⟨h0, hn, by omega, by omega⟩

end Corner

/-- Pardon Remark 4.2.2：内部转角面按有向细分的符号两两抵消 (任意加法群值测试函数)。 -/
theorem shuffle_inner_faces :
    ∀ (p q : ℕ) (M : Type) [AddCommGroup M]
      (F : (Fin (p + 1 + q + 1) → Fin (p+2) × Fin (q+2)) → M),
    (∑ π : HA.LatticePath (p+1) (q+1), ∑ i : Fin (p+1+q+2),
      if Function.Surjective (fun k => (π.pos (i.succAbove k)).1) ∧
         Function.Surjective (fun k => (π.pos (i.succAbove k)).2) then
        ((-1 : ℤ) ^ ((p+1)*(q+1) + π.invCount + i.val)) • F (fun k => π.pos (i.succAbove k))
      else 0) = 0 := by
  intro p q M _ F
  rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
  have corner : ∀ x : HA.LatticePath (p+1) (q+1) × Fin (p+1+q+2),
      x ∈ Finset.univ.filter (fun x : HA.LatticePath (p+1) (q+1) × Fin (p+1+q+2) =>
        Function.Surjective (fun k => (x.1.pos (x.2.succAbove k)).1) ∧
        Function.Surjective (fun k => (x.1.pos (x.2.succAbove k)).2)) →
      IsCorner (p := p+1) (q := q+1) x.1 x.2 := by
    intro x hx
    have hx' := (Finset.mem_filter.mp hx).2
    exact isCorner_of_surjective x.1 x.2 hx'.1 hx'.2
  have face : ∀ (π : HA.LatticePath (p+1) (q+1)) (i : Fin (p+1+q+2))
      (h : IsCorner (p := p+1) (q := q+1) π i) (k : Fin (p+1+q+1)),
      (swapPath π i h).pos (i.succAbove k) = π.pos (i.succAbove k) :=
    fun π i h k => swapPath_pos_of_ne π i h (Fin.succAbove_ne i k)
  refine Finset.sum_involution (fun x hx => (swapPath x.1 x.2 (corner x hx), x.2)) ?_ ?_ ?_ ?_
  · intro x hx
    dsimp only
    simp only [face x.1 x.2 (corner x hx)]
    rw [← add_smul]
    have hsign : (-1 : ℤ) ^ ((p+1)*(q+1) + (swapPath x.1 x.2 (corner x hx)).invCount + x.2.val)
        = - (-1 : ℤ) ^ ((p+1)*(q+1) + x.1.invCount + x.2.val) := by
      rcases invCount_swapPath x.1 x.2 (corner x hx) with h | h
      · rw [h, show (p+1)*(q+1) + (x.1.invCount + 1) + x.2.val
          = ((p+1)*(q+1) + x.1.invCount + x.2.val) + 1 by omega, pow_succ]
        ring
      · have h2 : (-1 : ℤ) ^ ((p+1)*(q+1) + x.1.invCount + x.2.val)
            = - (-1 : ℤ) ^ ((p+1)*(q+1) + (swapPath x.1 x.2 (corner x hx)).invCount
              + x.2.val) := by
          rw [h, show (p+1)*(q+1) + ((swapPath x.1 x.2 (corner x hx)).invCount + 1) + x.2.val
            = ((p+1)*(q+1) + (swapPath x.1 x.2 (corner x hx)).invCount + x.2.val) + 1 by omega,
            pow_succ]
          ring
        rw [h2, neg_neg]
    rw [hsign, add_neg_cancel, zero_smul]
  · intro x hx _ e
    exact swapPath_ne x.1 x.2 (corner x hx) (congrArg Prod.fst e)
  · intro x hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    dsimp only
    simp only [face x.1 x.2 (corner x hx)]
    exact (Finset.mem_filter.mp hx).2
  · intro x hx
    exact Prod.ext (swapPath_swapPath x.1 x.2 (corner x hx) (isCorner_swapPath _ _ _)) rfl

end ImplicitAtlas.Full.VA

end
