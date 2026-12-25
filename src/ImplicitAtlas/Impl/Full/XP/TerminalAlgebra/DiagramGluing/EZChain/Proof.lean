import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.DiagramGluing.EZChain.Paths

/-!
The Eilenberg–Zilber arrow `hocolim F ⊗ hocolim G ⟶ hocolim (F ⊗ G)` of Pardon,
Appendix A.7, (A.7.2), commutes with the total differentials (over any commutative ring).
-/

noncomputable section

namespace ImplicitAtlas.Full.XP.EZ

open CategoryTheory ImplicitAtlas.Full.HA
open scoped Classical DirectSum TensorProduct

variable {p q : ℕ}

theorem succAbove_val {n : ℕ} (a : Fin (n + 1)) (z : Fin n) :
    (a.succAbove z).val = if z.val < a.val then z.val else z.val + 1 := by
  unfold Fin.succAbove
  by_cases h : z.val < a.val
  · rw [if_pos (show z.castSucc < a from h), if_pos h]
    rfl
  · rw [if_neg (show ¬ z.castSucc < a from h), if_neg h]
    rfl

section Comb

variable {R : Type} [CommRing R] {M : Type} [AddCommGroup M] [Module R M]
variable {S T : Type} [PartialOrder S] [Fintype S] [PartialOrder T] [Fintype T]

/-- Delete the `k`-th vertex of a flag. -/
def delFlag {α : Type} [PartialOrder α] {N : ℕ} (h : N ≠ 0) (ρ : BarFlag α N) (k : ℕ) :
    BarFlag α (N - 1) :=
  OrderEmbedding.ofStrictMono
    (fun j => ρ ⟨if j.val < k then j.val else j.val + 1, by
      have := j.isLt
      split_ifs <;> omega⟩)
    (fun a b hab => ρ.strictMono (by
      have : a.val < b.val := hab
      show (if a.val < k then a.val else a.val + 1) < (if b.val < k then b.val else b.val + 1)
      split_ifs <;> omega))

theorem G_congr {α : Type} [PartialOrder α] (G : (m : ℕ) → BarFlag α m → M) {m m' : ℕ}
    (h : m = m') {ρ : BarFlag α m} {ρ' : BarFlag α m'}
    (hρ : ∀ j : Fin (m + 1), ρ j = ρ' (Fin.cast (by omega) j)) : G m ρ = G m' ρ' := by
  subst h
  have : ρ = ρ' := DFunLike.ext _ _ fun j => hρ j
  rw [this]

variable (R) in
def Hf (G : (m : ℕ) → BarFlag (S × T) m → M) (N : ℕ) (ρ : BarFlag (S × T) N) : M :=
  if h : N = 0 then 0
  else ∑ k ∈ Finset.range (N + 1), ((-1 : R) ^ k) • G (N - 1) (delFlag h ρ k)

variable (R) in
def SP (G : (m : ℕ) → BarFlag (S × T) m → M) :
    (p q : ℕ) → BarFlag S p → BarFlag T q → M
  | 0, _, _, _ => 0
  | p + 1, q, σ, τ => ∑ x : Fin (p + 2) × LatticePath p q,
      ((-1 : R) ^ (x.1.val + q + x.2.invCount)) • G (p + q) (x.2.flag (flagFace σ x.1) τ)

variable (R) in
def TP (G : (m : ℕ) → BarFlag (S × T) m → M) :
    (p q : ℕ) → BarFlag S p → BarFlag T q → M
  | _, 0, _, _ => 0
  | p, q + 1, σ, τ => ∑ x : Fin (q + 2) × LatticePath p q,
      ((-1 : R) ^ (x.1.val + x.2.invCount)) • G (p + q) (x.2.flag σ (flagFace τ x.1))

variable (R) in
def fF (G : (m : ℕ) → BarFlag (S × T) m → M) (hN : p + q ≠ 0) (σ : BarFlag S p)
    (τ : BarFlag T q) (x : LatticePath p q × ℕ) : M :=
  ((-1 : R) ^ (x.1.invCount + x.2)) • G (p + q - 1) (delFlag hN (x.1.flag σ τ) x.2)

omit [Fintype S] [Fintype T] in
theorem flag_congr_val (π π' : LatticePath p q) (σ : BarFlag S p) (τ : BarFlag T q)
    (i : Fin (p + q + 1)) (h : sv π i.val = sv π' i.val) :
    π.flag σ τ i = π'.flag σ τ i := by
  show (σ (π.pos i).1, τ (π.pos i).2) = (σ (π'.pos i).1, τ (π'.pos i).2)
  refine Prod.ext (congrArg σ (Fin.ext ?_)) (congrArg τ (Fin.ext ?_))
  · rw [pos_fst_val, pos_fst_val, h]
  · rw [pos_snd_val, pos_snd_val, h]

theorem sum_Cn (G : (m : ℕ) → BarFlag (S × T) m → M) (hN : p + q ≠ 0) (σ : BarFlag S p)
    (τ : BarFlag T q) :
    ∑ x ∈ (Finset.univ ×ˢ Finset.range (p + q + 1)).filter
        (fun x : LatticePath p q × ℕ => Cn x.1 x.2), fF R G hN σ τ x = 0 := by
  refine Finset.sum_involution
    (fun x hx => (swapP x.1 x.2 (Finset.mem_filter.1 hx).2, x.2)) ?_ ?_ ?_ ?_
  · intro x hx
    have h : Cn x.1 x.2 := (Finset.mem_filter.1 hx).2
    have face : delFlag hN ((swapP x.1 x.2 h).flag σ τ) x.2 = delFlag hN (x.1.flag σ τ) x.2 := by
      refine DFunLike.ext _ _ fun j => ?_
      have hj := j.isLt
      have hi : (if j.val < x.2 then j.val else j.val + 1) < p + q + 1 := by split_ifs <;> omega
      have hne : (if j.val < x.2 then j.val else j.val + 1) ≠ x.2 := by split_ifs <;> omega
      refine flag_congr_val (swapP x.1 x.2 h) x.1 σ τ ⟨_, hi⟩ ?_
      show sv (swapP x.1 x.2 h) (if j.val < x.2 then j.val else j.val + 1)
        = sv x.1 (if j.val < x.2 then j.val else j.val + 1)
      rw [sv_swap _ _ _ (by omega), swapS_ne _ _ hne]
    have sgn : (-1 : R) ^ ((swapP x.1 x.2 h).invCount + x.2)
        = - (-1 : R) ^ (x.1.invCount + x.2) := by
      rcases inv_swap x.1 x.2 h with c | c
      · rw [c, show x.1.invCount + 1 + x.2 = (x.1.invCount + x.2) + 1 by omega, pow_succ,
          mul_neg_one]
      · rw [← c, show (swapP x.1 x.2 h).invCount + 1 + x.2
            = (swapP x.1 x.2 h).invCount + x.2 + 1 by omega, pow_succ, mul_neg_one, neg_neg]
    show fF R G hN σ τ x + fF R G hN σ τ (swapP x.1 x.2 h, x.2) = 0
    unfold fF
    dsimp only
    rw [face, sgn, neg_smul, add_neg_cancel]
  · intro x hx _ e
    have h := (Finset.mem_filter.1 hx).2
    exact swap_ne x.1 x.2 h (congrArg Prod.fst e)
  · intro x hx
    have h := (Finset.mem_filter.1 hx).2
    refine Finset.mem_filter.2 ⟨?_, cn_swap x.1 x.2 h⟩
    exact Finset.mem_product.2
      ⟨Finset.mem_univ _, (Finset.mem_product.1 (Finset.mem_filter.1 hx).1).2⟩
  · intro x hx
    have h : Cn x.1 x.2 := (Finset.mem_filter.1 hx).2
    exact Prod.ext (swap_swap x.1 x.2 h (cn_swap x.1 x.2 h)) rfl

theorem sum_SU (G : (m : ℕ) → BarFlag (S × T) m → M) (hN : p + q ≠ 0) (σ : BarFlag S p)
    (τ : BarFlag T q) :
    ∑ x ∈ (Finset.univ ×ˢ Finset.range (p + q + 1)).filter
        (fun x : LatticePath p q × ℕ => SU x.1 x.2), fF R G hN σ τ x = SP R G p q σ τ := by
  cases p with
  | zero =>
    show _ = 0
    refine Finset.sum_eq_zero fun x hx => ?_
    exfalso
    obtain ⟨_, h⟩ := Finset.mem_filter.1 hx
    have z : ∀ k, sv x.1 k = 0 := fun k => by
      unfold sv
      split_ifs with c
      · have := (x.1.pos ⟨k, c⟩).1.isLt
        omega
      · rfl
    obtain ⟨h1, h2⟩ := h
    rcases h1 with h1 | h1
    · rcases h2 with h2 | h2
      · omega
      · have a := z (x.2 + 1)
        have b := z x.2
        omega
    · have a := z (x.2 - 1)
      have b := z x.2
      omega
  | succ p =>
    show _ = ∑ y : Fin (p + 2) × LatticePath p q,
      ((-1 : R) ^ (y.1.val + q + y.2.invCount)) • G (p + q) (y.2.flag (flagFace σ y.1) τ)
    have key : ∀ x ∈ (Finset.univ ×ˢ Finset.range (p + 1 + q + 1)).filter
        (fun x : LatticePath (p + 1) q × ℕ => SU x.1 x.2), x.2 ≤ p + 1 + q ∧ SU x.1 x.2 := by
      intro x hx
      obtain ⟨hm, h⟩ := Finset.mem_filter.1 hx
      have := Finset.mem_range.1 (Finset.mem_product.1 hm).2
      exact ⟨by omega, h⟩
    refine Finset.sum_bij'
      (fun x hx => (⟨sv x.1 x.2, by
          have := (sv_le x.1 (key x hx).1).2.1
          omega⟩, sDel x.1 x.2 (key x hx).1 (key x hx).2))
      (fun y _ => (sIns y.2 y.1.val (by have := y.1.isLt; omega), insIdx y.2 y.1.val))
      ?_ ?_ ?_ ?_ ?_
    · intro x _
      exact Finset.mem_univ _
    · intro y _
      refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _,
        Finset.mem_range.2 ?_⟩, su_sIns y.2 y.1.val (by have := y.1.isLt; omega)⟩
      show insIdx y.2 y.1.val < p + 1 + q + 1
      have := insIdx_le y.2 y.1.val
      omega
    · intro x hx
      exact Prod.ext (sIns_sDel x.1 x.2 (key x hx).1 (key x hx).2 (sv_le x.1 (key x hx).1).2.1)
        (insIdx_sDel x.1 x.2 (key x hx).1 (key x hx).2)
    · intro y _
      have ha : y.1.val ≤ p + 1 := by have := y.1.isLt; omega
      have hk : insIdx y.2 y.1.val ≤ p + 1 + q := by
        have := insIdx_le y.2 y.1.val
        omega
      refine Prod.ext (Fin.ext ?_) ?_
      · exact sv_sIns_self y.2 y.1.val ha
      · exact sDel_sIns y.2 y.1.val ha hk (su_sIns y.2 y.1.val ha)
    · intro x hx
      obtain ⟨hk, h⟩ := key x hx
      have ha : sv x.1 x.2 ≤ p + 1 := (sv_le x.1 hk).2.1
      have e1 : sIns (sDel x.1 x.2 hk h) (sv x.1 x.2) ha = x.1 := sIns_sDel _ _ _ _ _
      have e2 : insIdx (sDel x.1 x.2 hk h) (sv x.1 x.2) = x.2 := insIdx_sDel _ _ _ _
      have inv := inv_sIns (sDel x.1 x.2 hk h) (sv x.1 x.2) ha
      rw [e1, e2] at inv
      have face : G (p + 1 + q - 1) (delFlag hN (x.1.flag σ τ) x.2)
          = G (p + q) ((sDel x.1 x.2 hk h).flag
              (flagFace σ ⟨sv x.1 x.2, by omega⟩) τ) := by
        refine G_congr G (by omega) fun j => ?_
        have hj : j.val ≤ p + q := by have := j.isLt; omega
        have pos := sIns_pos (sDel x.1 x.2 hk h) (sv x.1 x.2) ha (j := j.val)
          (i := if j.val < x.2 then j.val else j.val + 1) hj (by rw [e2])
          (by split_ifs <;> omega) (by omega)
        rw [e1] at pos
        refine Prod.ext (congrArg σ (Fin.ext ?_)) (congrArg τ (Fin.ext pos.2))
        refine pos.1.trans ?_
        exact (succAbove_val (⟨sv x.1 x.2, by omega⟩ : Fin (p + 2))
          ((sDel x.1 x.2 hk h).pos ⟨j.val, by omega⟩).1).symm
      unfold fF
      dsimp only
      rw [face, show x.1.invCount + x.2
        = sv x.1 x.2 + q + (sDel x.1 x.2 hk h).invCount by omega]

theorem sum_TU (G : (m : ℕ) → BarFlag (S × T) m → M) (hN : p + q ≠ 0) (σ : BarFlag S p)
    (τ : BarFlag T q) :
    ∑ x ∈ (Finset.univ ×ˢ Finset.range (p + q + 1)).filter
        (fun x : LatticePath p q × ℕ => TU x.1 x.2), fF R G hN σ τ x = TP R G p q σ τ := by
  cases q with
  | zero =>
    have e0 : TP R G p 0 σ τ = 0 := by cases p <;> rfl
    rw [e0]
    refine Finset.sum_eq_zero fun x hx => ?_
    exfalso
    obtain ⟨hm, h⟩ := Finset.mem_filter.1 hx
    have hk : x.2 ≤ p + 0 := by
      have := Finset.mem_range.1 (Finset.mem_product.1 hm).2
      omega
    have z : ∀ k ≤ p + 0, sv x.1 k = k := fun k hk => by
      have := sv_le x.1 hk
      omega
    obtain ⟨h1, h2⟩ := h
    rcases Nat.eq_zero_or_pos x.2 with c | c
    · rcases h2 with h2 | h2
      · omega
      · rw [c] at h2
        have a := z 1 (by omega)
        have b := z 0 (by omega)
        rw [Nat.zero_add] at h2
        omega
    · rcases h1 with h1 | h1
      · omega
      · have a := z x.2 hk
        have b := z (x.2 - 1) (by omega)
        omega
  | succ q =>
    have e0 : TP R G p (q + 1) σ τ = ∑ y : Fin (q + 2) × LatticePath p q,
        ((-1 : R) ^ (y.1.val + y.2.invCount)) • G (p + q) (y.2.flag σ (flagFace τ y.1)) := by
      cases p <;> rfl
    rw [e0]
    have key : ∀ x ∈ (Finset.univ ×ˢ Finset.range (p + (q + 1) + 1)).filter
        (fun x : LatticePath p (q + 1) × ℕ => TU x.1 x.2),
        x.2 ≤ p + (q + 1) ∧ TU x.1 x.2 := by
      intro x hx
      obtain ⟨hm, h⟩ := Finset.mem_filter.1 hx
      have := Finset.mem_range.1 (Finset.mem_product.1 hm).2
      exact ⟨by omega, h⟩
    refine Finset.sum_bij'
      (fun x hx => (⟨x.2 - sv x.1 x.2, by
          have := (sv_le x.1 (key x hx).1).2.2
          omega⟩, tDel x.1 x.2 (key x hx).1 (key x hx).2))
      (fun y _ => (tIns y.2 y.1.val (by have := y.1.isLt; omega), tIdx y.2 y.1.val))
      ?_ ?_ ?_ ?_ ?_
    · intro x _
      exact Finset.mem_univ _
    · intro y _
      refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _,
        Finset.mem_range.2 ?_⟩, tu_tIns y.2 y.1.val (by have := y.1.isLt; omega)⟩
      show tIdx y.2 y.1.val < p + (q + 1) + 1
      have := tIdx_le y.2 y.1.val
      omega
    · intro x hx
      exact Prod.ext (tIns_tDel x.1 x.2 (key x hx).1 (key x hx).2
          (by have := (sv_le x.1 (key x hx).1).2.2; omega))
        (tIdx_tDel x.1 x.2 (key x hx).1 (key x hx).2)
    · intro y _
      refine Prod.ext (Fin.ext ?_) ?_
      · exact sv_tIns_self y.2 y.1.val _
      · refine tDel_tIns y.2 y.1.val _ ?_ ?_
        · have := tIdx_le y.2 y.1.val
          omega
        · exact tu_tIns y.2 y.1.val (by have := y.1.isLt; omega)
    · intro x hx
      obtain ⟨hk, h⟩ := key x hx
      have hb : x.2 - sv x.1 x.2 ≤ q + 1 := by
        have := (sv_le x.1 hk).2.2
        omega
      have e1 : tIns (tDel x.1 x.2 hk h) (x.2 - sv x.1 x.2) hb = x.1 := tIns_tDel _ _ _ _ _
      have e2 : tIdx (tDel x.1 x.2 hk h) (x.2 - sv x.1 x.2) = x.2 := tIdx_tDel _ _ _ _
      have inv := inv_tIns (tDel x.1 x.2 hk h) (x.2 - sv x.1 x.2) hb
      rw [e1, e2] at inv
      have face : G (p + (q + 1) - 1) (delFlag hN (x.1.flag σ τ) x.2)
          = G (p + q) ((tDel x.1 x.2 hk h).flag σ
              (flagFace τ ⟨x.2 - sv x.1 x.2, by omega⟩)) := by
        refine G_congr G (by omega) fun j => ?_
        have hj : j.val ≤ q + p := by have := j.isLt; omega
        have hi : (if j.val < x.2 then j.val else j.val + 1) < q + 1 + p + 1 := by
          split_ifs <;> omega
        have hi' : (if j.val < x.2 then j.val else j.val + 1) < p + (q + 1) + 1 := by
          omega
        have hj' : j.val < p + q + 1 := by omega
        have pos := sIns_pos (tr (tDel x.1 x.2 hk h)) (x.2 - sv x.1 x.2) hb (j := j.val)
          (i := if j.val < x.2 then j.val else j.val + 1) hj
          (by
            have e : insIdx (tr (tDel x.1 x.2 hk h)) (x.2 - sv x.1 x.2) = x.2 := e2
            rw [e]) hi (by omega)
        have f1 := tr_pos_fst (sIns (tr (tDel x.1 x.2 hk h)) (x.2 - sv x.1 x.2) hb)
          (if j.val < x.2 then j.val else j.val + 1) hi' hi
        have f2 := tr_pos_snd (sIns (tr (tDel x.1 x.2 hk h)) (x.2 - sv x.1 x.2) hb)
          (if j.val < x.2 then j.val else j.val + 1) hi' hi
        have g1 := tr_pos_fst (tDel x.1 x.2 hk h) j.val (by omega) hj'
        have g2 := tr_pos_snd (tDel x.1 x.2 hk h) j.val (by omega) hj'
        have e1' : tr (sIns (tr (tDel x.1 x.2 hk h)) (x.2 - sv x.1 x.2) hb) = x.1 := e1
        rw [e1'] at f1 f2
        refine Prod.ext (congrArg σ (Fin.ext ?_)) (congrArg τ (Fin.ext ?_))
        · exact f1.trans (pos.2.trans g2)
        · refine f2.trans (pos.1.trans ?_)
          rw [g1]
          exact (succAbove_val (⟨x.2 - sv x.1 x.2, by omega⟩ : Fin (q + 2))
            ((tDel x.1 x.2 hk h).pos ⟨j.val, hj'⟩).2).symm
      unfold fF
      dsimp only
      rw [face, neg_pow_eq_of R (a := x.1.invCount + x.2)
        (b := x.2 - sv x.1 x.2 + (tDel x.1 x.2 hk h).invCount)
        (x.2 - sv x.1 x.2) x.2 (by omega)]

theorem comb (G : (m : ℕ) → BarFlag (S × T) m → M) (σ : BarFlag S p) (τ : BarFlag T q) :
    ∑ π : LatticePath p q, ((-1 : R) ^ π.invCount) • Hf R G (p + q) (π.flag σ τ)
      = SP R G p q σ τ + TP R G p q σ τ := by
  by_cases hN : p + q = 0
  · have hp : p = 0 := by omega
    have hq : q = 0 := by omega
    subst hp hq
    simp [Hf, SP, TP]
  · have h1 : ∑ π : LatticePath p q, ((-1 : R) ^ π.invCount) • Hf R G (p + q) (π.flag σ τ)
        = ∑ x ∈ Finset.univ ×ˢ Finset.range (p + q + 1), fF R G hN σ τ x := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun π _ => ?_
      unfold Hf
      rw [dif_neg hN, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      unfold fF
      rw [smul_smul, ← pow_add]
    have h2 : ∑ x ∈ Finset.univ ×ˢ Finset.range (p + q + 1), fF R G hN σ τ x
        = ∑ x ∈ (Finset.univ ×ˢ Finset.range (p + q + 1)).filter
              (fun x : LatticePath p q × ℕ => Cn x.1 x.2), fF R G hN σ τ x
          + ∑ x ∈ (Finset.univ ×ˢ Finset.range (p + q + 1)).filter
              (fun x : LatticePath p q × ℕ => SU x.1 x.2), fF R G hN σ τ x
          + ∑ x ∈ (Finset.univ ×ˢ Finset.range (p + q + 1)).filter
              (fun x : LatticePath p q × ℕ => TU x.1 x.2), fF R G hN σ τ x := by
      rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hk : x.2 ≤ p + q := by
        have := Finset.mem_range.1 (Finset.mem_product.1 hx).2
        omega
      rcases trichotomy x.1 hN hk with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;>
        simp [a, b, c]
    rw [h1, h2, sum_Cn, sum_SU, sum_TU, zero_add]

end Comb

/-! ## The algebra -/

section Alg

variable {R : Type} [CommRing R]

theorem exch_eq (i : ℤ) (q : ℕ) :
    exchangeSign R (parityOf i) (parityOf (q : ℤ)) = shiftSign R i ^ q := by
  have e : parityOf (q : ℤ) = (q : ZMod 2) := by simp [parityOf]
  rw [e]
  unfold exchangeSign shiftSign
  rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (parityOf i) with h | h
  · rw [if_neg (fun c => zero_ne_one (h.symm.trans c.1)), if_pos h, one_pow]
  · rw [if_neg (show parityOf i ≠ 0 by rw [h]; decide)]
    have two : (2 : ZMod 2) = 0 := by decide
    rcases Nat.even_or_odd q with ⟨k, hk⟩ | ⟨k, hk⟩
    · have a : (q : ZMod 2) = 0 := by
        rw [hk, Nat.cast_add, ← two_mul, two, zero_mul]
      rw [if_neg (fun c => zero_ne_one (a.symm.trans c.2)), hk, ← two_mul, pow_mul, neg_one_sq,
        one_pow]
    · have a : (q : ZMod 2) = 1 := by
        rw [hk, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, two, zero_mul, zero_add, Nat.cast_one]
      rw [if_pos ⟨h, a⟩, hk, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]

theorem shiftSign_add_nat (i : ℤ) (p : ℕ) :
    shiftSign R (i + (p : ℤ)) = shiftSign R i * (-1) ^ p := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc, shiftSign_succ, ih, pow_succ]
    ring

theorem shiftSign_mul_self (i : ℤ) : shiftSign R i * shiftSign R i = 1 := by
  unfold shiftSign
  split_ifs <;> ring

theorem castX_self (C : ComplexOf R) {a : ℤ} (h : a = a) (x : C.X a) : castX C h x = x := by
  simp [castX]

theorem castX_hom {C D : ComplexOf R} (f : C ⟶ D) {a b : ℤ} (h : a = b) (x : C.X a) :
    castX D h (f.f a x) = f.f b (castX C h x) := by
  subst h
  rw [castX_self, castX_self]

theorem castX_tensorIn (A B : ComplexOf R) {a b : ℤ} (h : a = b) (u v : ℤ) (h1 : u + v = a)
    (h2 : u + v = b) (w : TensorProduct R ↥(A.X u) ↥(B.X v)) :
    castX (tensorCx A B) h (tensorIn A B a u v h1 w) = tensorIn A B b u v h2 w := by
  subst h
  exact castX_self (tensorCx A B) _ _

theorem tensorCx_d_in (A B : ComplexOf R) (a b u u' v v' : ℤ) (hab : b = a + 1) (hu : u' = u + 1)
    (hv : v' = v + 1) (h : u + v = a) (x : A.X u) (y : B.X v) :
    (tensorCx A B).d a b (tensorIn A B a u v h (x ⊗ₜ[R] y)) =
      tensorIn A B b u' v (by omega) (A.d u u' x ⊗ₜ[R] y) +
        shiftSign R u • tensorIn A B b u v' (by omega) (x ⊗ₜ[R] B.d v v' y) := by
  subst hab hu hv
  rw [tensorCx_d]
  exact tensorD_in A B a u v h x y

variable {P : Type} [PartialOrder P] [Fintype P]

theorem biDirectSum_lof {ι ι' : Type} [DecidableEq ι] [DecidableEq ι'] {M : ι → Type}
    {N : ι' → Type} {Q : Type} [∀ i, AddCommMonoid (M i)] [∀ j, AddCommMonoid (N j)]
    [AddCommMonoid Q] [∀ i, Module R (M i)] [∀ j, Module R (N j)] [Module R Q]
    (φ : ∀ i j, M i →ₗ[R] N j →ₗ[R] Q) (i : ι) (j : ι') (x : M i) (y : N j) :
    biDirectSum φ (DirectSum.lof R ι M i x) (DirectSum.lof R ι' N j y) = φ i j x y := by
  unfold biDirectSum
  rw [DirectSum.toModule_lof, LinearMap.flip_apply, DirectSum.toModule_lof, LinearMap.flip_apply]

theorem map_map (F : Diagram R P) {a b c d e f : P} (h : a ≤ b) (i : c ≤ d) (j : e ≤ f)
    (l : a ≤ c) (r : d ≤ b) (l' : c ≤ e) (r' : f ≤ d) (n : ℤ) (z : (F.obj a b h).X n) :
    (F.map i j l' r').f n ((F.map h i l r).f n z)
      = (F.map h j (l.trans l') (r'.trans r)).f n z :=
  congrArg (fun φ : F.obj a b h ⟶ F.obj e f j => φ.f n z) (F.map_comp h i j l r l' r')

theorem flagHStep_in (F : Diagram R P) (m : ℕ) {a b : ℤ} (e : a = b) (ρ : BarFlag P (m + 1))
    (z : (flagValue F ρ).X a) :
    flagHStep F m e (flagIn F (m + 1) a ρ z) =
      ∑ k : Fin (m + 2), ((-1 : R) ^ k.val) •
        flagIn F m b (flagFace ρ k)
          (castX (flagValue F (flagFace ρ k)) e ((flagFaceMap F ρ k).f a z)) := by
  subst e
  simp only [castX_self]
  exact flagHorizontal_in F m a ρ z

variable {S T : Type} [PartialOrder S] [Fintype S] [PartialOrder T] [Fintype T]
variable (F : Diagram R S) (G : Diagram R T)

/-- The summand of the tensor diagram at the flag `ρ`, obtained from `x ⊗ y`. -/
def term (c d : S × T) (hcd : c ≤ d) (u v : ℤ)
    (x : (F.obj c.1 d.1 hcd.1).X u) (y : (G.obj c.2 d.2 hcd.2).X v)
    (m : ℕ) (ρ : BarFlag (S × T) m) (hl : c ≤ ρ 0) (hr : ρ (Fin.last m) ≤ d)
    (n : ℤ) (h : u + v = n + (m : ℤ)) : flagSum (F.tensor G) n :=
  flagSumIn (F.tensor G) m n (flagIn (F.tensor G) m (n + (m : ℤ)) ρ
    (((F.tensor G).map hcd (ρ.monotone (Fin.zero_le _)) hl hr).f (n + (m : ℤ))
      (tensorIn (F.obj c.1 d.1 hcd.1) (G.obj c.2 d.2 hcd.2) (n + (m : ℤ)) u v h (x ⊗ₜ[R] y))))

def Gt (c d : S × T) (hcd : c ≤ d) (u v : ℤ)
    (x : (F.obj c.1 d.1 hcd.1).X u) (y : (G.obj c.2 d.2 hcd.2).X v) (n : ℤ)
    (m : ℕ) (ρ : BarFlag (S × T) m) : flagSum (F.tensor G) n :=
  if h : c ≤ ρ 0 ∧ ρ (Fin.last m) ≤ d ∧ u + v = n + (m : ℤ) then
    term F G c d hcd u v x y m ρ h.1 h.2.1 n h.2.2
  else 0

theorem Gt_eq (c d : S × T) (hcd : c ≤ d) (u v : ℤ)
    (x : (F.obj c.1 d.1 hcd.1).X u) (y : (G.obj c.2 d.2 hcd.2).X v) (n : ℤ)
    (m : ℕ) (ρ : BarFlag (S × T) m) (hl : c ≤ ρ 0) (hr : ρ (Fin.last m) ≤ d)
    (h : u + v = n + (m : ℤ)) :
    Gt F G c d hcd u v x y n m ρ = term F G c d hcd u v x y m ρ hl hr n h :=
  dif_pos ⟨hl, hr, h⟩

theorem tmap_in (c d c' d' : S × T) (hcd : c ≤ d) (hcd' : c' ≤ d') (hl : c ≤ c') (hr : d' ≤ d)
    (r u v : ℤ) (h : u + v = r)
    (x : (F.obj c.1 d.1 hcd.1).X u) (y : (G.obj c.2 d.2 hcd.2).X v) :
    ((F.tensor G).map hcd hcd' hl hr).f r
        (tensorIn (F.obj c.1 d.1 hcd.1) (G.obj c.2 d.2 hcd.2) r u v h (x ⊗ₜ[R] y)) =
      tensorIn (F.obj c'.1 d'.1 hcd'.1) (G.obj c'.2 d'.2 hcd'.2) r u v h
        ((F.map hcd.1 hcd'.1 hl.1 hr.1).f u x ⊗ₜ[R] (G.map hcd.2 hcd'.2 hl.2 hr.2).f v y) :=
  tensorMapAux_in (F.map hcd.1 hcd'.1 hl.1 hr.1) (G.map hcd.2 hcd'.2 hl.2 hr.2) r u v h x y

theorem term_restrict (c d c' d' : S × T) (hcd : c ≤ d) (hcd' : c' ≤ d') (hl1 : c ≤ c')
    (hr1 : d' ≤ d) (u u' v : ℤ) (hu : u = u')
    (x : (F.obj c.1 d.1 hcd.1).X u) (y : (G.obj c.2 d.2 hcd.2).X v)
    (m : ℕ) (ρ : BarFlag (S × T) m) (hl : c' ≤ ρ 0) (hr : ρ (Fin.last m) ≤ d')
    (n : ℤ) (h : u + v = n + (m : ℤ)) :
    term F G c d hcd u v x y m ρ (hl1.trans hl) (hr.trans hr1) n h =
      term F G c' d' hcd' u' v
        (castX _ hu ((F.map hcd.1 hcd'.1 hl1.1 hr1.1).f u x))
        ((G.map hcd.2 hcd'.2 hl1.2 hr1.2).f v y) m ρ hl hr n (by omega) := by
  subst hu
  rw [castX_self]
  unfold term
  rw [← tmap_in F G c d c' d' hcd hcd' hl1 hr1, map_map]

theorem term_restrict' (c d c' d' : S × T) (hcd : c ≤ d) (hcd' : c' ≤ d') (hl1 : c ≤ c')
    (hr1 : d' ≤ d) (u v v' : ℤ) (hv : v = v')
    (x : (F.obj c.1 d.1 hcd.1).X u) (y : (G.obj c.2 d.2 hcd.2).X v)
    (m : ℕ) (ρ : BarFlag (S × T) m) (hl : c' ≤ ρ 0) (hr : ρ (Fin.last m) ≤ d')
    (n : ℤ) (h : u + v = n + (m : ℤ)) :
    term F G c d hcd u v x y m ρ (hl1.trans hl) (hr.trans hr1) n h =
      term F G c' d' hcd' u v'
        ((F.map hcd.1 hcd'.1 hl1.1 hr1.1).f u x)
        (castX _ hv ((G.map hcd.2 hcd'.2 hl1.2 hr1.2).f v y)) m ρ hl hr n (by omega) := by
  subst hv
  rw [castX_self]
  unfold term
  rw [← tmap_in F G c d c' d' hcd hcd' hl1 hr1, map_map]

theorem term_D (c d : S × T) (hcd : c ≤ d) (u u' v v' : ℤ) (hu : u' = u + 1) (hv : v' = v + 1)
    (x : (F.obj c.1 d.1 hcd.1).X u) (y : (G.obj c.2 d.2 hcd.2).X v)
    (m : ℕ) (ρ : BarFlag (S × T) m) (hl : c ≤ ρ 0) (hr : ρ (Fin.last m) ≤ d)
    (n : ℤ) (h : u + v = n + (m : ℤ)) :
    flagD (F.tensor G) n (term F G c d hcd u v x y m ρ hl hr n h) =
      Hf R (Gt F G c d hcd u v x y (n + 1)) m ρ +
        (-1 : R) ^ m •
          (term F G c d hcd u' v ((F.obj c.1 d.1 hcd.1).d u u' x) y m ρ hl hr (n + 1)
              (by omega) +
            shiftSign R u •
              term F G c d hcd u v' x ((G.obj c.2 d.2 hcd.2).d v v' y) m ρ hl hr (n + 1)
                (by omega)) := by
  have ver : flagVer (F.tensor G) n (term F G c d hcd u v x y m ρ hl hr n h) =
      (-1 : R) ^ m •
        (term F G c d hcd u' v ((F.obj c.1 d.1 hcd.1).d u u' x) y m ρ hl hr (n + 1)
            (by omega) +
          shiftSign R u •
            term F G c d hcd u v' x ((G.obj c.2 d.2 hcd.2).d v v' y) m ρ hl hr (n + 1)
              (by omega)) := by
    unfold term
    rw [flagVer_in, flagInternal_in]
    congr 1
    have hc : ∀ z, (flagValue (F.tensor G) ρ).d (n + (m : ℤ)) (n + 1 + (m : ℤ))
          (((F.tensor G).map hcd (ρ.monotone (Fin.zero_le _)) hl hr).f (n + (m : ℤ)) z)
        = ((F.tensor G).map hcd (ρ.monotone (Fin.zero_le _)) hl hr).f (n + 1 + (m : ℤ))
            (((F.tensor G).obj c d hcd).d (n + (m : ℤ)) (n + 1 + (m : ℤ)) z) := fun z =>
      congrArg (fun φ : ((F.tensor G).obj c d hcd).X (n + (m : ℤ)) ⟶
            (flagValue (F.tensor G) ρ).X (n + 1 + (m : ℤ)) => φ z)
        (((F.tensor G).map hcd (ρ.monotone (Fin.zero_le _)) hl hr).comm (n + (m : ℤ))
          (n + 1 + (m : ℤ)))
    have hd := tensorCx_d_in (F.obj c.1 d.1 hcd.1) (G.obj c.2 d.2 hcd.2) (n + (m : ℤ))
      (n + 1 + (m : ℤ)) u u' v v' (by omega) hu hv h x y
    refine (congrArg (fun w => flagSumIn (F.tensor G) m (n + 1)
      (flagIn (F.tensor G) m (n + 1 + (m : ℤ)) ρ w)) (hc _)).trans ?_
    refine (congrArg (fun w => flagSumIn (F.tensor G) m (n + 1)
      (flagIn (F.tensor G) m (n + 1 + (m : ℤ)) ρ
        (((F.tensor G).map hcd (ρ.monotone (Fin.zero_le _)) hl hr).f (n + 1 + (m : ℤ)) w)))
      hd).trans ?_
    erw [map_add, map_smul]
    rw [map_add, map_smul, map_add, map_smul]
  have hor : flagHor (F.tensor G) n (term F G c d hcd u v x y m ρ hl hr n h) =
      Hf R (Gt F G c d hcd u v x y (n + 1)) m ρ := by
    cases m with
    | zero =>
      unfold term
      rw [flagHor_in_zero]
      rfl
    | succ m =>
      unfold term
      rw [flagHor_in_succ, flagHStep_in, map_sum]
      unfold Hf
      rw [dif_neg (Nat.succ_ne_zero m), ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul]
      congr 1
      have e : Gt F G c d hcd u v x y (n + 1) (m + 1 - 1) (delFlag (Nat.succ_ne_zero m) ρ k.val)
          = Gt F G c d hcd u v x y (n + 1) m (flagFace ρ k) :=
        G_congr (M := flagSum (F.tensor G) (n + 1)) _ rfl
          fun j => congrArg ρ (Fin.ext (succAbove_val k j).symm)
      have l' : c ≤ flagFace ρ k 0 := hl.trans (ρ.monotone (Fin.zero_le _))
      have r' : flagFace ρ k (Fin.last m) ≤ d := (ρ.monotone (Fin.le_last _)).trans hr
      have h' : u + v = n + 1 + (m : ℤ) := by
        rw [h, Nat.cast_add, Nat.cast_one]
        ring
      rw [e, Gt_eq F G c d hcd u v x y (n + 1) m (flagFace ρ k) l' r' h']
      unfold term
      congr 2
      unfold flagFaceMap
      refine (congrArg _ (map_map (F.tensor G) _ _ _ _ _ _ _ _ _)).trans ?_
      refine (castX_hom _ _ _).trans ?_
      exact congrArg _ (castX_tensorIn _ _ _ u v h h' _)
  rw [flagD, LinearMap.add_apply, hor, ver]

theorem flag_lo (π : LatticePath p q) (σ : BarFlag S p) (τ : BarFlag T q) :
    (σ 0, τ 0) ≤ π.flag σ τ 0 :=
  ⟨σ.monotone (Fin.zero_le _), τ.monotone (Fin.zero_le _)⟩

theorem flag_hi (π : LatticePath p q) (σ : BarFlag S p) (τ : BarFlag T q) :
    π.flag σ τ (Fin.last (p + q)) ≤ (σ (Fin.last p), τ (Fin.last q)) :=
  ⟨σ.monotone (Fin.le_last _), τ.monotone (Fin.le_last _)⟩

theorem ends_le (σ : BarFlag S p) (τ : BarFlag T q) :
    ((σ 0, τ 0) : S × T) ≤ (σ (Fin.last p), τ (Fin.last q)) :=
  ⟨σ.monotone (Fin.zero_le _), τ.monotone (Fin.zero_le _)⟩

theorem ez_term (n i j : ℤ) (h : i + j = n) (σ : BarFlag S p) (τ : BarFlag T q)
    (x : (flagValue F σ).X (i + (p : ℤ))) (y : (flagValue G τ).X (j + (q : ℤ)))
    (h' : i + (p : ℤ) + (j + (q : ℤ)) = n + ((p + q : ℕ) : ℤ)) :
    flagSumIn (F.tensor G) (p + q) n (ezTerm F G n i j h σ τ (x ⊗ₜ[R] y)) =
      ∑ π : LatticePath p q,
        (exchangeSign R (parityOf i) (parityOf (q : ℤ)) * (-1 : R) ^ π.invCount) •
          term F G (σ 0, τ 0) (σ (Fin.last p), τ (Fin.last q)) (ends_le σ τ)
            (i + (p : ℤ)) (j + (q : ℤ)) x y (p + q) (π.flag σ τ) (flag_lo π σ τ)
            (flag_hi π σ τ) n h' := by
  simp only [ezTerm, LinearMap.coeFn_sum, Finset.sum_apply, LinearMap.smul_apply, map_sum,
    map_smul]
  refine Finset.sum_congr rfl fun π _ => ?_
  rfl

theorem ez_bil (n i j : ℤ) (h : i + j = n) (a : flagSum F i) (b : flagSum G j) :
    ezMap F G n (tensorIn (totalDiagram F) (totalDiagram G) n i j h (a ⊗ₜ[R] b)) =
      ezBilin F G n i j h a b := by
  unfold ezMap tensorIn
  erw [DirectSum.toModule_lof]
  exact TensorProduct.lift.tmul _ _

set_option maxHeartbeats 1000000 in
theorem ez_gen (n i j : ℤ) (h : i + j = n) (σ : BarFlag S p) (τ : BarFlag T q)
    (x : (flagValue F σ).X (i + (p : ℤ))) (y : (flagValue G τ).X (j + (q : ℤ))) :
    ezBilin F G n i j h (flagSumIn F p i (flagIn F p (i + (p : ℤ)) σ x))
        (flagSumIn G q j (flagIn G q (j + (q : ℤ)) τ y)) =
      flagSumIn (F.tensor G) (p + q) n (ezTerm F G n i j h σ τ (x ⊗ₜ[R] y)) := by
  have h2 : ∀ (u : flagColumn F p (i + (p : ℤ))) (v : flagColumn G q (j + (q : ℤ))),
      ezBilin F G n i j h (flagSumIn F p i u) (flagSumIn G q j v) =
        flagSumIn (F.tensor G) (p + q) n (ezColumn F G n i j h p q u v) := fun u v => by
    unfold ezBilin
    conv_lhs => unfold flagSumIn
    rw [biDirectSum_lof, LinearMap.compr₂_apply]
    rfl
  refine (h2 _ _).trans (congrArg (flagSumIn (F.tensor G) (p + q) n) ?_)
  unfold ezColumn
  conv_lhs => unfold flagIn
  rw [biDirectSum_lof, TensorProduct.curry_apply]

theorem ez_rhs (n i j : ℤ) (h : i + j = n) (hix : i + 1 + j = n + 1) (hjy : i + (j + 1) = n + 1)
    (a : flagSum F i) (b : flagSum G j) :
    ezMap F G (n + 1) (tensorD (totalDiagram F) (totalDiagram G) n
        (tensorIn (totalDiagram F) (totalDiagram G) n i j h (a ⊗ₜ[R] b))) =
      ezBilin F G (n + 1) (i + 1) j hix (flagD F i a) b +
        shiftSign R i • ezBilin F G (n + 1) i (j + 1) hjy a (flagD G j b) := by
  refine (congrArg (ezMap F G (n + 1))
    (tensorD_in (totalDiagram F) (totalDiagram G) n i j h a b)).trans ?_
  rw [map_add, map_smul]
  have dF : (totalDiagram F).d i (i + 1) a = flagD F i a := by
    rw [totalDiagram_d]
    rfl
  have dG : (totalDiagram G).d j (j + 1) b = flagD G j b := by
    rw [totalDiagram_d]
    rfl
  refine congrArg₂ (· + ·) ?_ (congrArg (fun w => shiftSign R i • w) ?_)
  · refine (ez_bil F G (n + 1) (i + 1) j hix _ _).trans ?_
    exact congrArg (fun w => ezBilin F G (n + 1) (i + 1) j hix w b) dF
  · refine (ez_bil F G (n + 1) i (j + 1) hjy _ _).trans ?_
    exact congrArg (fun w => ezBilin F G (n + 1) i (j + 1) hjy a w) dG

/-- The horizontal part of the differential on a generator. -/
def dHor (i : ℤ) : (p : ℕ) → (σ : BarFlag S p) → (flagValue F σ).X (i + (p : ℤ)) →
    flagSum F (i + 1)
  | 0, _, _ => 0
  | p + 1, σ, x => ∑ a : Fin (p + 2), ((-1 : R) ^ a.val) •
      flagSumIn F p (i + 1) (flagIn F p (i + 1 + (p : ℤ)) (flagFace σ a)
        (castX (flagValue F (flagFace σ a)) (flag_succ_eq i p)
          ((flagFaceMap F σ a).f (i + ((p + 1 : ℕ) : ℤ)) x)))

theorem D_gen (i : ℤ) (p : ℕ) (σ : BarFlag S p) (x : (flagValue F σ).X (i + (p : ℤ))) :
    flagD F i (flagSumIn F p i (flagIn F p (i + (p : ℤ)) σ x)) =
      dHor F i p σ x + (-1 : R) ^ p •
        flagSumIn F p (i + 1) (flagIn F p (i + 1 + (p : ℤ)) σ
          ((flagValue F σ).d (i + (p : ℤ)) (i + 1 + (p : ℤ)) x)) := by
  rw [flagD, LinearMap.add_apply, flagVer_in, flagInternal_in]
  congr 1
  cases p with
  | zero => exact flagHor_in_zero F i _
  | succ p =>
    rw [flagHor_in_succ, flagHStep_in, map_sum]
    simp only [map_smul]
    rfl

set_option maxHeartbeats 1000000 in
theorem ez_chain_gen (n i j : ℤ) (h : i + j = n) (p q : ℕ) (σ : BarFlag S p) (τ : BarFlag T q)
    (x : (flagValue F σ).X (i + (p : ℤ))) (y : (flagValue G τ).X (j + (q : ℤ))) :
    flagD (F.tensor G) n (ezBilin F G n i j h
        (flagSumIn F p i (flagIn F p (i + (p : ℤ)) σ x))
        (flagSumIn G q j (flagIn G q (j + (q : ℤ)) τ y))) =
      ezMap F G (n + 1) (tensorD (totalDiagram F) (totalDiagram G) n
        (tensorIn (totalDiagram F) (totalDiagram G) n i j h
          (flagSumIn F p i (flagIn F p (i + (p : ℤ)) σ x) ⊗ₜ[R]
            flagSumIn G q j (flagIn G q (j + (q : ℤ)) τ y)))) := by
  have h0 : i + (p : ℤ) + (j + (q : ℤ)) = n + ((p + q : ℕ) : ℤ) := by
    rw [Nat.cast_add]
    omega
  have hx : i + 1 + (p : ℤ) + (j + (q : ℤ)) = n + 1 + ((p + q : ℕ) : ℤ) := by
    rw [Nat.cast_add]
    omega
  have hy : i + (p : ℤ) + (j + 1 + (q : ℤ)) = n + 1 + ((p + q : ℕ) : ℤ) := by
    rw [Nat.cast_add]
    omega
  have hix : i + 1 + j = n + 1 := by omega
  have hjy : i + (j + 1) = n + 1 := by omega
  set c : S × T := (σ 0, τ 0) with hc
  set d : S × T := (σ (Fin.last p), τ (Fin.last q)) with hd
  have hcd : c ≤ d := ends_le σ τ
  set Gm := Gt F G c d hcd (i + (p : ℤ)) (j + (q : ℤ)) x y (n + 1) with hGm
  set dx := (flagValue F σ).d (i + (p : ℤ)) (i + 1 + (p : ℤ)) x with hdx
  set dy := (flagValue G τ).d (j + (q : ℤ)) (j + 1 + (q : ℤ)) y with hdy
  set ε := shiftSign R i with hε
  set T1 : LatticePath p q → flagSum (F.tensor G) (n + 1) := fun π =>
    term F G c d hcd (i + 1 + (p : ℤ)) (j + (q : ℤ)) dx y (p + q) (π.flag σ τ)
      (flag_lo π σ τ) (flag_hi π σ τ) (n + 1) hx with hT1
  set T2 : LatticePath p q → flagSum (F.tensor G) (n + 1) := fun π =>
    term F G c d hcd (i + (p : ℤ)) (j + 1 + (q : ℤ)) x dy (p + q) (π.flag σ τ)
      (flag_lo π σ τ) (flag_hi π σ τ) (n + 1) hy with hT2
  have L : flagD (F.tensor G) n (ezBilin F G n i j h
        (flagSumIn F p i (flagIn F p (i + (p : ℤ)) σ x))
        (flagSumIn G q j (flagIn G q (j + (q : ℤ)) τ y))) =
      ∑ π : LatticePath p q, (ε ^ q * (-1 : R) ^ π.invCount) •
        (Hf R Gm (p + q) (π.flag σ τ) +
          (-1 : R) ^ (p + q) • (T1 π + shiftSign R (i + (p : ℤ)) • T2 π)) := by
    rw [ez_gen, ez_term F G n i j h σ τ x y h0, map_sum]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [map_smul, exch_eq]
    congr 1
    exact term_D F G c d hcd (i + (p : ℤ)) (i + 1 + (p : ℤ)) (j + (q : ℤ)) (j + 1 + (q : ℤ))
      (by ring) (by ring) x y (p + q) (π.flag σ τ) (flag_lo π σ τ) (flag_hi π σ τ) n h0
  have Ix : ezBilin F G (n + 1) (i + 1) j hix
        (flagSumIn F p (i + 1) (flagIn F p (i + 1 + (p : ℤ)) σ dx))
        (flagSumIn G q j (flagIn G q (j + (q : ℤ)) τ y)) =
      ∑ π : LatticePath p q, ((-1 : R) ^ q * ε ^ q * (-1 : R) ^ π.invCount) • T1 π := by
    rw [ez_gen F G (n + 1) (i + 1) j hix σ τ dx y, ez_term F G (n + 1) (i + 1) j hix σ τ dx y hx]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [exch_eq, shiftSign_succ, neg_pow (shiftSign R i)]
  have Iy : ezBilin F G (n + 1) i (j + 1) hjy
        (flagSumIn F p i (flagIn F p (i + (p : ℤ)) σ x))
        (flagSumIn G q (j + 1) (flagIn G q (j + 1 + (q : ℤ)) τ dy)) =
      ∑ π : LatticePath p q, (ε ^ q * (-1 : R) ^ π.invCount) • T2 π := by
    rw [ez_gen F G (n + 1) i (j + 1) hjy σ τ x dy, ez_term F G (n + 1) i (j + 1) hjy σ τ x dy hy]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [exch_eq]
  have Hx : ezBilin F G (n + 1) (i + 1) j hix (dHor F i p σ x)
        (flagSumIn G q j (flagIn G q (j + (q : ℤ)) τ y)) =
      ε ^ q • SP R Gm p q σ τ := by
    clear L Ix Iy hT1 hT2 T1 T2
    cases p with
    | zero =>
      rw [show dHor F i 0 σ x = 0 from rfl, show SP R Gm 0 q σ τ = 0 from rfl, map_zero,
        LinearMap.zero_apply, smul_zero]
    | succ p =>
      rw [show dHor F i (p + 1) σ x = ∑ a : Fin (p + 2), ((-1 : R) ^ a.val) •
          flagSumIn F p (i + 1) (flagIn F p (i + 1 + (p : ℤ)) (flagFace σ a)
            (castX (flagValue F (flagFace σ a)) (flag_succ_eq i p)
              ((flagFaceMap F σ a).f (i + ((p + 1 : ℕ) : ℤ)) x))) from rfl,
        show SP R Gm (p + 1) q σ τ = ∑ z : Fin (p + 2) × LatticePath p q,
          ((-1 : R) ^ (z.1.val + q + z.2.invCount)) • Gm (p + q) (z.2.flag (flagFace σ z.1) τ)
          from rfl]
      rw [map_sum, LinearMap.sum_apply, Fintype.sum_prod_type, Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_smul, LinearMap.smul_apply]
      have hxa : i + 1 + (p : ℤ) + (j + (q : ℤ)) = n + 1 + ((p + q : ℕ) : ℤ) := by
        rw [Nat.cast_add]
        omega
      rw [ez_gen F G (n + 1) (i + 1) j hix (flagFace σ a) τ _ y,
        ez_term F G (n + 1) (i + 1) j hix (flagFace σ a) τ _ y hxa]
      rw [Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun π _ => ?_
      rw [smul_smul, smul_smul]
      congr 1
      · rw [exch_eq, shiftSign_succ, neg_pow (shiftSign R i), ← hε, pow_add, pow_add]
        ring
      · have hl1 : c ≤ (flagFace σ a 0, τ 0) := ⟨σ.monotone (Fin.zero_le _), le_rfl⟩
        have hr1 : ((flagFace σ a (Fin.last p), τ (Fin.last q)) : S × T) ≤ d :=
          ⟨σ.monotone (Fin.le_last _), le_rfl⟩
        have hu : i + ((p + 1 : ℕ) : ℤ) = i + 1 + (p : ℤ) := flag_succ_eq i p
        have h1 : i + ((p + 1 : ℕ) : ℤ) + (j + (q : ℤ)) = n + 1 + ((p + q : ℕ) : ℤ) := by
          rw [hu]
          exact hxa
        have l' : c ≤ π.flag (flagFace σ a) τ 0 := hl1.trans (flag_lo π (flagFace σ a) τ)
        have r' : π.flag (flagFace σ a) τ (Fin.last (p + q)) ≤ d :=
          (flag_hi π (flagFace σ a) τ).trans hr1
        rw [hGm, Gt_eq F G c d hcd _ _ x y (n + 1) _ _ l' r' h1]
        rw [term_restrict F G c d (flagFace σ a 0, τ 0)
          (flagFace σ a (Fin.last p), τ (Fin.last q)) hcd (ends_le (flagFace σ a) τ) hl1 hr1
          _ _ _ hu x y (p + q) _ (flag_lo π (flagFace σ a) τ) (flag_hi π (flagFace σ a) τ)]
        congr 1
        exact (congrArg (fun φ => φ.f (j + (q : ℤ)) y) (G.map_id _)).symm
  have Hy : ε • ezBilin F G (n + 1) i (j + 1) hjy
        (flagSumIn F p i (flagIn F p (i + (p : ℤ)) σ x)) (dHor G j q τ y) =
      ε ^ q • TP R Gm p q σ τ := by
    clear L Ix Iy Hx hT1 hT2 T1 T2
    cases q with
    | zero =>
      have e0 : TP R Gm p 0 σ τ = 0 := by cases p <;> rfl
      rw [e0, show dHor G j 0 τ y = 0 from rfl, map_zero, smul_zero, smul_zero]
    | succ q =>
      have e0 : TP R Gm p (q + 1) σ τ = ∑ z : Fin (q + 2) × LatticePath p q,
          ((-1 : R) ^ (z.1.val + z.2.invCount)) • Gm (p + q) (z.2.flag σ (flagFace τ z.1)) := by
        cases p <;> rfl
      rw [e0, show dHor G j (q + 1) τ y = ∑ b : Fin (q + 2), ((-1 : R) ^ b.val) •
          flagSumIn G q (j + 1) (flagIn G q (j + 1 + (q : ℤ)) (flagFace τ b)
            (castX (flagValue G (flagFace τ b)) (flag_succ_eq j q)
              ((flagFaceMap G τ b).f (j + ((q + 1 : ℕ) : ℤ)) y))) from rfl]
      rw [map_sum, Fintype.sum_prod_type, Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_smul]
      have hyb : i + (p : ℤ) + (j + 1 + (q : ℤ)) = n + 1 + ((p + q : ℕ) : ℤ) := by
        rw [Nat.cast_add]
        omega
      rw [ez_gen F G (n + 1) i (j + 1) hjy σ (flagFace τ b) x _,
        ez_term F G (n + 1) i (j + 1) hjy σ (flagFace τ b) x _ hyb]
      rw [Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun π _ => ?_
      rw [smul_smul, smul_smul, smul_smul]
      congr 1
      · rw [exch_eq, ← hε, pow_succ, pow_add]
        ring
      · have hl1 : c ≤ (σ 0, flagFace τ b 0) := ⟨le_rfl, τ.monotone (Fin.zero_le _)⟩
        have hr1 : ((σ (Fin.last p), flagFace τ b (Fin.last q)) : S × T) ≤ d :=
          ⟨le_rfl, τ.monotone (Fin.le_last _)⟩
        have hv : j + ((q + 1 : ℕ) : ℤ) = j + 1 + (q : ℤ) := flag_succ_eq j q
        have h1 : i + (p : ℤ) + (j + ((q + 1 : ℕ) : ℤ)) = n + 1 + ((p + q : ℕ) : ℤ) := by
          rw [hv]
          exact hyb
        have l' : c ≤ π.flag σ (flagFace τ b) 0 := hl1.trans (flag_lo π σ (flagFace τ b))
        have r' : π.flag σ (flagFace τ b) (Fin.last (p + q)) ≤ d :=
          (flag_hi π σ (flagFace τ b)).trans hr1
        rw [hGm, Gt_eq F G c d hcd _ _ x y (n + 1) _ _ l' r' h1]
        rw [term_restrict' F G c d (σ 0, flagFace τ b 0)
          (σ (Fin.last p), flagFace τ b (Fin.last q)) hcd (ends_le σ (flagFace τ b)) hl1 hr1
          _ _ _ hv x y (p + q) _ (flag_lo π σ (flagFace τ b)) (flag_hi π σ (flagFace τ b))]
        congr 1
        exact (congrArg (fun φ => φ.f (i + (p : ℤ)) x) (F.map_id _)).symm
  have Rhs : ezMap F G (n + 1) (tensorD (totalDiagram F) (totalDiagram G) n
        (tensorIn (totalDiagram F) (totalDiagram G) n i j h
          (flagSumIn F p i (flagIn F p (i + (p : ℤ)) σ x) ⊗ₜ[R]
            flagSumIn G q j (flagIn G q (j + (q : ℤ)) τ y)))) =
      ε ^ q • SP R Gm p q σ τ +
        (-1 : R) ^ p • (∑ π : LatticePath p q,
          ((-1 : R) ^ q * ε ^ q * (-1 : R) ^ π.invCount) • T1 π) +
        (ε ^ q • TP R Gm p q σ τ +
          (ε * (-1 : R) ^ q) • ∑ π : LatticePath p q, (ε ^ q * (-1 : R) ^ π.invCount) • T2 π) := by
    rw [ez_rhs F G n i j h hix hjy, D_gen F i p σ x, D_gen G j q τ y, ← hdx, ← hdy, ← hε]
    rw [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, map_add, map_smul,
      Hx, Ix, smul_add, Hy, Iy, smul_smul]
  rw [L, Rhs]
  have S1 : ∑ π : LatticePath p q, (ε ^ q * (-1 : R) ^ π.invCount) • Hf R Gm (p + q) (π.flag σ τ)
      = ε ^ q • SP R Gm p q σ τ + ε ^ q • TP R Gm p q σ τ := by
    rw [← smul_add, ← comb Gm σ τ, Finset.smul_sum]
    exact Finset.sum_congr rfl fun π _ => (smul_smul _ _ _).symm
  have S2 : ∑ π : LatticePath p q, (ε ^ q * (-1 : R) ^ π.invCount) •
        ((-1 : R) ^ (p + q) • (T1 π + shiftSign R (i + (p : ℤ)) • T2 π))
      = (-1 : R) ^ p • (∑ π : LatticePath p q,
          ((-1 : R) ^ q * ε ^ q * (-1 : R) ^ π.invCount) • T1 π) +
        (ε * (-1 : R) ^ q) • ∑ π : LatticePath p q, (ε ^ q * (-1 : R) ^ π.invCount) • T2 π := by
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun π _ => ?_
    have sq : (-1 : R) ^ p * (-1) ^ p = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    have s1 : ε ^ q * (-1 : R) ^ π.invCount * (-1) ^ (p + q)
        = (-1) ^ p * ((-1) ^ q * ε ^ q * (-1) ^ π.invCount) := by
      rw [pow_add]
      ring
    have s2 : ε ^ q * (-1 : R) ^ π.invCount * (-1) ^ (p + q) * (ε * (-1) ^ p)
        = ε * (-1) ^ q * (ε ^ q * (-1) ^ π.invCount) := by
      calc ε ^ q * (-1 : R) ^ π.invCount * (-1) ^ (p + q) * (ε * (-1) ^ p)
          = ε * (-1) ^ q * (ε ^ q * (-1) ^ π.invCount) * ((-1) ^ p * (-1) ^ p) := by
            rw [pow_add]
            ring
        _ = _ := by rw [sq, mul_one]
    rw [shiftSign_add_nat, ← hε, smul_smul, smul_add, smul_smul, s2, s1]
    simp only [smul_smul]
  simp only [smul_add (M := R), Finset.sum_add_distrib]
  simp only [smul_add (M := R), Finset.sum_add_distrib] at S2
  rw [S1, S2]
  abel

end Alg

end ImplicitAtlas.Full.XP.EZ

namespace ImplicitAtlas.Full.XP

open ImplicitAtlas.Full.HA
open scoped Classical DirectSum TensorProduct

/-- (A.7.2) is a chain map, for all homotopy diagrams over finite posets and every
commutative coefficient ring. -/
theorem diagram_ez_commutes_proved :
    ∀ (R : Type) [CommRing R] (S T : Type) [PartialOrder S] [Fintype S] [PartialOrder T]
      [Fintype T], EZCommutesStatement R S T := by
  intro R _ S T _ _ _ _ F G n z
  have all : (flagD (F.tensor G) n).comp (ezMap F G n) =
      (ezMap F G (n + 1)).comp (tensorD (totalDiagram F) (totalDiagram G) n) := by
    refine DirectSum.linearMap_ext R fun ij => ?_
    obtain ⟨⟨i, j⟩, h⟩ := ij
    refine TensorProduct.ext' fun a b => ?_
    let B₁ : flagSum F i →ₗ[R] flagSum G j →ₗ[R] flagSum (F.tensor G) (n + 1) :=
      (TensorProduct.mk R (flagSum F i) (flagSum G j)).compr₂
        (((flagD (F.tensor G) n).comp (ezMap F G n)).comp
          (tensorIn (totalDiagram F) (totalDiagram G) n i j h))
    let B₂ : flagSum F i →ₗ[R] flagSum G j →ₗ[R] flagSum (F.tensor G) (n + 1) :=
      (TensorProduct.mk R (flagSum F i) (flagSum G j)).compr₂
        (((ezMap F G (n + 1)).comp (tensorD (totalDiagram F) (totalDiagram G) n)).comp
          (tensorIn (totalDiagram F) (totalDiagram G) n i j h))
    have key : B₁ = B₂ := by
      refine DirectSum.linearMap_ext R fun p =>
        DirectSum.linearMap_ext R fun σ => LinearMap.ext fun x => ?_
      refine DirectSum.linearMap_ext R fun q =>
        DirectSum.linearMap_ext R fun τ => LinearMap.ext fun y => ?_
      refine (congrArg (flagD (F.tensor G) n) (EZ.ez_bil F G n i j h _ _)).trans ?_
      exact EZ.ez_chain_gen F G n i j h p q σ τ x y
    exact LinearMap.congr_fun (LinearMap.congr_fun key a) b
  exact LinearMap.congr_fun all z

end ImplicitAtlas.Full.XP
