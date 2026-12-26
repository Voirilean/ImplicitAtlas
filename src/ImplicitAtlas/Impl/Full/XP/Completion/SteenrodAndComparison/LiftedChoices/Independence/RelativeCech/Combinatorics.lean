import Mathlib

/-!
Orientation signs of tuples and the prism operator, the combinatorial input of the relative
rigid Čech sequence (Pardon, arXiv:1309.2370v6, (4.4.2) and Appendix A.9).
-/

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.LiftedChoices.Independence.RelativeCech

/-! ## Signs -/

section Sign
variable {J : Type*} [LinearOrder J]

def eps (a b : J) : ℤ := if a < b then 1 else if b < a then -1 else 0

theorem eps_swap (a b : J) : eps b a = -eps a b := by
  unfold eps
  rcases lt_trichotomy a b with h | h | h
  · simp [h, h.asymm]
  · simp [h]
  · simp [h, h.asymm]

theorem eps_self (a : J) : eps a a = 0 := by simp [eps]

theorem isUnit_eps {a b : J} (h : a ≠ b) : IsUnit (eps a b) := by
  unfold eps
  rcases lt_or_gt_of_ne h with k | k
  · simp [k]
  · simp [k, k.asymm]

/-- The sign of a tuple: `(-1)` to the number of inversions, and `0` on repeated entries. -/
def sgn {n : ℕ} (t : Fin n → J) : ℤ := ∏ i, ∏ j, if i < j then eps (t i) (t j) else 1

theorem sgn_of_eq {n : ℕ} (t : Fin n → J) {a b : Fin n} (hab : a ≠ b) (h : t a = t b) :
    sgn t = 0 := by
  obtain k | k := lt_or_gt_of_ne hab
  · refine Finset.prod_eq_zero (Finset.mem_univ a) (Finset.prod_eq_zero (Finset.mem_univ b) ?_)
    rw [if_pos k, h, eps_self]
  · refine Finset.prod_eq_zero (Finset.mem_univ b) (Finset.prod_eq_zero (Finset.mem_univ a) ?_)
    rw [if_pos k, h, eps_self]

theorem sgn_mul_self {n : ℕ} {t : Fin n → J} (ht : Function.Injective t) :
    sgn t * sgn t = 1 := by
  refine Int.isUnit_mul_self ?_
  unfold sgn
  refine Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one fun i _ => ?_
  refine Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one fun j _ => ?_
  split_ifs with h
  · exact isUnit_eps fun e => (ne_of_lt h) (ht e)
  · exact isUnit_one

theorem sgn_strictMono {n : ℕ} {t : Fin n → J} (ht : StrictMono t) : sgn t = 1 := by
  refine Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun j _ => ?_
  split_ifs with h
  · simp [eps, ht h]
  · rfl

/-- Deleting the entry at position `j`. -/
theorem sgn_succ {n : ℕ} (t : Fin (n + 1) → J) (j : Fin (n + 1)) :
    sgn t = (-1) ^ (j : ℕ) * sgn (t ∘ j.succAbove) *
      ∏ m : Fin n, eps (t j) (t (j.succAbove m)) := by
  have hsign : (∏ m : Fin n, if j.succAbove m < j then (-1 : ℤ) else 1) = (-1) ^ (j : ℕ) := by
    have h1 : ∀ m : Fin n, (j.succAbove m < j) ↔ (m : ℕ) < (j : ℕ) := fun m => by
      rw [Fin.succAbove_lt_iff_castSucc_lt]
      simp [Fin.lt_def]
    simp_rw [h1]
    rw [Fin.prod_univ_eq_prod_range (fun k => if k < (j : ℕ) then (-1 : ℤ) else 1) n,
      Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    have hf : (Finset.range n).filter (fun k => k < (j : ℕ)) = Finset.range j := by
      ext k
      have := j.is_le
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hf, Finset.card_range]
  have hpair : ∀ m : Fin n,
      (if j < j.succAbove m then eps (t j) (t (j.succAbove m)) else 1) *
        (if j.succAbove m < j then eps (t (j.succAbove m)) (t j) else 1) =
      eps (t j) (t (j.succAbove m)) * (if j.succAbove m < j then (-1 : ℤ) else 1) := by
    intro m
    rcases lt_or_gt_of_ne (Fin.succAbove_ne j m) with h | h
    · rw [if_neg h.asymm, if_pos h, if_pos h, one_mul, eps_swap, mul_neg_one]
    · rw [if_pos h, if_neg h.asymm, if_neg h.asymm, mul_one]
  have hall : sgn t = (∏ m : Fin n,
        (if j < j.succAbove m then eps (t j) (t (j.succAbove m)) else 1) *
          (if j.succAbove m < j then eps (t (j.succAbove m)) (t j) else 1)) *
      sgn (t ∘ j.succAbove) := by
    unfold sgn
    rw [Fin.prod_univ_succAbove _ j]
    simp_rw [Fin.prod_univ_succAbove _ j]
    rw [if_neg (lt_irrefl j), one_mul, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      mul_assoc]
    simp only [Function.comp, Fin.succAbove_lt_succAbove_iff]
  rw [hall]
  simp_rw [hpair]
  rw [Finset.prod_mul_distrib, hsign]
  ring

theorem sgn_repeat {n : ℕ} (t : Fin (n + 2) → J) {a b : Fin (n + 2)} (hab : a < b)
    (h : t a = t b) :
    (-1 : ℤ) ^ (a : ℕ) * sgn (t ∘ a.succAbove) +
      (-1 : ℤ) ^ (b : ℕ) * sgn (t ∘ b.succAbove) = 0 := by
  have ha : (a : ℕ) < n + 1 := lt_of_lt_of_le hab b.is_le
  have hb : (b : ℕ) - 1 < n + 1 := by
    have := b.is_lt
    omega
  have hab' : (a : ℕ) < (b : ℕ) := hab
  let k : Fin (n + 1) := ⟨(b : ℕ) - 1, hb⟩
  let k' : Fin (n + 1) := ⟨(a : ℕ), ha⟩
  have hk : a.succAbove k = b := by
    apply Fin.ext
    simp only [Fin.succAbove, Fin.lt_def, Fin.coe_castSucc, k]
    split_ifs <;> simp only [Fin.coe_castSucc, Fin.val_succ] <;> omega
  have hk' : b.succAbove k' = a := by
    apply Fin.ext
    simp only [Fin.succAbove, Fin.lt_def, Fin.coe_castSucc, k']
    split_ifs <;> simp only [Fin.coe_castSucc, Fin.val_succ] <;> omega
  have hw : (t ∘ a.succAbove) ∘ k.succAbove = (t ∘ b.succAbove) ∘ k'.succAbove := by
    funext m
    refine congrArg t (Fin.ext ?_)
    simp only [Fin.succAbove, Fin.lt_def, Fin.coe_castSucc, k, k']
    split_ifs <;> simp only [Fin.coe_castSucc, Fin.val_succ] at * <;> omega
  have hv : (t ∘ a.succAbove) k = (t ∘ b.succAbove) k' := by
    simp only [Function.comp, hk, hk', h]
  have hP : (∏ m : Fin n, eps ((t ∘ a.succAbove) k) ((t ∘ a.succAbove) (k.succAbove m))) =
      ∏ m : Fin n, eps ((t ∘ b.succAbove) k') ((t ∘ b.succAbove) (k'.succAbove m)) :=
    Finset.prod_congr rfl fun m _ => by
      rw [hv]
      exact congrArg _ (congrFun hw m)
  rw [sgn_succ (t ∘ a.succAbove) k, sgn_succ (t ∘ b.succAbove) k', hw, hP]
  obtain ⟨c, hc⟩ : ∃ c, (b : ℕ) = c + 1 := ⟨(b : ℕ) - 1, by omega⟩
  have e1 : (k : ℕ) = c := by
    change (b : ℕ) - 1 = c
    omega
  have e2 : (k' : ℕ) = (a : ℕ) := rfl
  rw [e1, e2, hc, pow_succ]
  ring

/-- Two orders on the same labels differ by a sign depending only on the set of labels. -/
theorem sgn_comp_perm {n : ℕ} {K : Type*} [LinearOrder K] (t : Fin n → J) (s : Fin n → K)
    (hts : ∀ i j, t i = t j ↔ s i = s j) (ht : Function.Injective t)
    (σ : Equiv.Perm (Fin n)) :
    sgn (t ∘ σ) * sgn (s ∘ σ) = sgn t * sgn s := by
  have hs : Function.Injective s := fun i j h => ht ((hts i j).mpr h)
  let δ : Fin n → Fin n → ℤ := fun i j => eps (t i) (t j) * eps (s i) (s j)
  have hsym : ∀ i j, δ i j = δ j i := fun i j => by
    simp only [δ, eps_swap (t i) (t j), eps_swap (s i) (s j), neg_mul_neg]
  have key : ∀ τ : Equiv.Perm (Fin n), sgn (t ∘ τ) * sgn (s ∘ τ) =
      ∏ z ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun z => z.1 < z.2),
        δ (τ z.1) (τ z.2) := by
    intro τ
    rw [Finset.prod_filter, Fintype.prod_prod_type]
    unfold sgn
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases h : i < j
    · simp only [if_pos h, δ, Function.comp]
    · simp only [if_neg h, mul_one]
  have h1 := key 1
  simp only [Equiv.Perm.coe_one, Function.comp_id, id_eq] at h1
  rw [key σ, h1]
  refine Finset.prod_bij (fun z _ => if σ z.1 < σ z.2 then (σ z.1, σ z.2) else (σ z.2, σ z.1))
    ?_ ?_ ?_ ?_
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    split_ifs with k
    · exact k
    · exact lt_of_le_of_ne (not_lt.mp k) fun e => (ne_of_lt hz) (σ.injective e).symm
  · intro z hz w hw e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz hw
    dsimp only at e
    split_ifs at e with k k' k'
    · simp only [Prod.mk.injEq] at e
      exact Prod.ext (σ.injective e.1) (σ.injective e.2)
    · simp only [Prod.mk.injEq] at e
      have e1 := σ.injective e.1
      have e2 := σ.injective e.2
      exact absurd hz (by rw [e1, e2]; exact hw.asymm)
    · simp only [Prod.mk.injEq] at e
      have e1 := σ.injective e.1
      have e2 := σ.injective e.2
      exact absurd hz (by rw [e1, e2]; exact hw.asymm)
    · simp only [Prod.mk.injEq] at e
      exact Prod.ext (σ.injective e.2) (σ.injective e.1)
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    by_cases k : σ.symm w.1 < σ.symm w.2
    · refine ⟨(σ.symm w.1, σ.symm w.2), by simpa using k, ?_⟩
      simp only [Equiv.apply_symm_apply, if_pos hw, Prod.mk.eta]
    · have k' : σ.symm w.2 < σ.symm w.1 :=
        lt_of_le_of_ne (not_lt.mp k) fun e => (ne_of_lt hw) (σ.symm.injective e).symm
      refine ⟨(σ.symm w.2, σ.symm w.1), by simpa using k', ?_⟩
      simp only [Equiv.apply_symm_apply, if_neg hw.asymm, Prod.mk.eta]
  · intro z _
    dsimp only
    split_ifs
    · rfl
    · exact hsym _ _

end Sign

/-! ## The prism operator -/

section Prism
variable {L M : Type*} [AddCommGroup M] (g : L → L)

/-- The prism operator from cochains on `(p+1)`-tuples to cochains on `p`-tuples, for the label
map `g`. -/
def prism : (p : ℕ) → ((Fin (p + 1) → L) → M) → (Fin p → L) → M
  | 0, _, _ => 0
  | p + 1, F, s => F (Fin.cons (s 0) (g ∘ s)) -
      prism p (fun v => F (Fin.cons (s 0) v)) (Fin.tail s)

/-- The coboundary on cochains on tuples. -/
def cob {p : ℕ} (F : (Fin p → L) → M) (t : Fin (p + 1) → L) : M :=
  ∑ j : Fin (p + 1), (-1 : ℤ) ^ (j : ℕ) • F (t ∘ j.succAbove)

theorem cob_cons {p : ℕ} (F : (Fin (p + 1) → L) → M) (a : L) (t : Fin (p + 1) → L) :
    cob F (Fin.cons a t) = F t - cob (fun v => F (Fin.cons a v)) t := by
  unfold cob
  rw [Fin.sum_univ_succ]
  have h0 : (Fin.cons a t : Fin (p + 2) → L) ∘ (0 : Fin (p + 2)).succAbove = t := by
    funext i
    simp
  have h1 : ∀ m : Fin (p + 1), (Fin.cons a t : Fin (p + 2) → L) ∘ m.succ.succAbove =
      Fin.cons a (t ∘ m.succAbove) := by
    intro m
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [Fin.succ_succAbove_zero]
    · simp [Fin.succ_succAbove_succ]
  simp only [h0, h1, Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ, mul_neg_one,
    neg_smul, Finset.sum_neg_distrib, ← sub_eq_add_neg]

theorem prism_sub (p : ℕ) : ∀ (F G : (Fin (p + 1) → L) → M) (s : Fin p → L),
    prism g p (fun v => F v - G v) s = prism g p F s - prism g p G s := by
  induction p with
  | zero => intro F G s; simp [prism]
  | succ p ih =>
    intro F G s
    simp only [prism]
    rw [ih]
    abel

theorem prism_identity (p : ℕ) : ∀ (F : (Fin (p + 1) → L) → M) (s : Fin (p + 1) → L),
    cob (prism g p F) s + prism g (p + 1) (cob F) s = F (g ∘ s) - F s := by
  induction p with
  | zero =>
    intro F s
    have h0 : cob (prism g 0 F) s = 0 := by simp [cob, prism]
    rw [h0, zero_add]
    have h1 : prism g 1 (cob F) s = cob F (Fin.cons (s 0) (g ∘ s)) := by
      simp [prism]
    rw [h1, cob_cons]
    have h2 : cob (fun v => F (Fin.cons (s 0) v)) (g ∘ s) = F s := by
      unfold cob
      rw [Fin.sum_univ_one]
      simp only [Fin.val_zero, pow_zero, one_smul]
      congr 1
      funext i
      obtain rfl : i = 0 := Fin.fin_one_eq_zero i
      rfl
    rw [h2]
  | succ p ih =>
    intro F s
    obtain ⟨a, u, rfl⟩ : ∃ a u, s = Fin.cons a u := ⟨s 0, Fin.tail s, (Fin.cons_self_tail s).symm⟩
    set Fa : (Fin (p + 1) → L) → M := fun v => F (Fin.cons a v) with hFa
    set Fab : (Fin p → L) → M := fun w => Fa (Fin.cons (g a) w) with hFab
    have hg : g ∘ (Fin.cons a u : Fin (p + 2) → L) = Fin.cons (g a) (g ∘ u) :=
      Fin.comp_cons g a u
    have T1 : cob (prism g (p + 1) F) (Fin.cons a u) =
        prism g (p + 1) F u - cob Fab (g ∘ u) + cob (prism g p Fa) u := by
      rw [cob_cons]
      have e : (fun v : Fin p → L => prism g (p + 1) F (Fin.cons a v)) =
          fun v => Fab (g ∘ v) - prism g p Fa v := by
        funext v
        simp only [prism, Fin.cons_zero, Fin.tail_cons]
        rw [Fin.comp_cons]
      have e' : cob (fun v : Fin p → L => Fab (g ∘ v) - prism g p Fa v) u =
          cob Fab (g ∘ u) - cob (prism g p Fa) u := by
        unfold cob
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_sub]
        rfl
      rw [e, e']
      abel
    have T2 : prism g (p + 2) (cob F) (Fin.cons a u) =
        F (g ∘ (Fin.cons a u : Fin (p + 2) → L)) - Fa (g ∘ u) + cob Fab (g ∘ u) -
          prism g (p + 1) F u + prism g (p + 1) (cob Fa) u := by
      have e : prism g (p + 2) (cob F) (Fin.cons a u) =
          cob F (Fin.cons a (g ∘ (Fin.cons a u : Fin (p + 2) → L))) -
            prism g (p + 1) (fun v => cob F (Fin.cons a v)) u := by
        simp only [prism, Fin.cons_zero, Fin.tail_cons]
      have e1 : (fun v : Fin (p + 2) → L => cob F (Fin.cons a v)) =
          fun v => F v - cob Fa v := by
        funext v
        exact cob_cons F a v
      have e2 : cob Fa (g ∘ (Fin.cons a u : Fin (p + 2) → L)) = Fa (g ∘ u) - cob Fab (g ∘ u) := by
        rw [hg]
        exact cob_cons Fa (g a) (g ∘ u)
      rw [e, e1, prism_sub, cob_cons, ← hFa, e2]
      abel
    have I := ih Fa u
    rw [T1, T2]
    have hF : F (Fin.cons a u) = Fa u := rfl
    rw [hF]
    have : cob (prism g p Fa) u + prism g (p + 1) (cob Fa) u = Fa (g ∘ u) - Fa u := I
    rw [eq_sub_of_add_eq' this]
    abel

theorem prism_congr (p : ℕ) : ∀ (F G : (Fin (p + 1) → L) → M) (s : Fin p → L),
    (∀ v : Fin (p + 1) → L, (∀ i, (∃ m, v i = s m) ∨ ∃ m, v i = g (s m)) → F v = G v) →
    prism g p F s = prism g p G s := by
  induction p with
  | zero => intro F G s _; simp [prism]
  | succ p ih =>
    intro F G s h
    simp only [prism]
    congr 1
    · refine h _ fun i => ?_
      refine Fin.cases ?_ (fun i => ?_) i
      · exact Or.inl ⟨0, rfl⟩
      · exact Or.inr ⟨i, rfl⟩
    · refine ih _ _ _ fun v hv => h _ fun i => ?_
      refine Fin.cases ?_ (fun i => ?_) i
      · exact Or.inl ⟨0, rfl⟩
      · rcases hv i with ⟨m, hm⟩ | ⟨m, hm⟩
        · exact Or.inl ⟨m.succ, hm⟩
        · exact Or.inr ⟨m.succ, hm⟩

theorem prism_map {N : Type*} [AddCommGroup N] (φ : M →+ N) (p : ℕ) :
    ∀ (F : (Fin (p + 1) → L) → M) (s : Fin p → L),
      φ (prism g p F s) = prism g p (fun v => φ (F v)) s := by
  induction p with
  | zero => intro F s; simp [prism]
  | succ p ih =>
    intro F s
    simp only [prism]
    rw [map_sub, ih]

theorem prism_reindex {L' : Type*} (g' : L' → L') (e : L' → L) (he : ∀ l, e (g' l) = g (e l))
    (p : ℕ) : ∀ (F : (Fin (p + 1) → L) → M) (s : Fin p → L'),
      prism g' p (fun v => F (e ∘ v)) s = prism g p F (e ∘ s) := by
  induction p with
  | zero => intro F s; simp [prism]
  | succ p ih =>
    intro F s
    simp only [prism]
    have h1 : e ∘ (Fin.cons (s 0) (g' ∘ s) : Fin (p + 2) → L') =
        Fin.cons ((e ∘ s) 0) (g ∘ (e ∘ s)) := by
      rw [Fin.comp_cons]
      exact congrArg (Fin.cons (α := fun _ => L) (e (s 0))) (funext fun i => he (s i))
    have h2 : (fun v : Fin (p + 1) → L' => F (e ∘ (Fin.cons (s 0) v : Fin (p + 2) → L'))) =
        fun v => (fun w => F (Fin.cons ((e ∘ s) 0) w)) (e ∘ v) := by
      funext v
      rw [Fin.comp_cons]
      rfl
    rw [h1, h2]
    exact congrArg (F (Fin.cons ((e ∘ s) 0) (g ∘ (e ∘ s))) - ·)
      (ih (fun w => F (Fin.cons ((e ∘ s) 0) w)) (Fin.tail s))

end Prism

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.LiftedChoices.Independence.RelativeCech
