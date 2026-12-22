import ImplicitAtlas.Specs.Full.FA.FlowFactorsCore

/-! Pardon §7.1, (7.1.1) and Definition 7.1.7. Splitting off one product. -/

noncomputable section
namespace ImplicitAtlas.Full.FA.FlowFactors

variable {Z : SemiBase} {P : Generators Z} {t : FlowTriple P}

/-- A subsequence preserves admissibility. On a constant block of the
breakpoint map, strict action inequalities compose. -/
private theorem interval_allowed (u : FlowFactors t) (j : Fin (u.m + 1)) :
    ∀ i : Fin (u.m + 1), i < j →
      u.a i < u.a j ∨ P.action _ (u.label i) < P.action _ (u.label j) := by
  induction j using Fin.induction with
  | zero => intro i hi; exact False.elim (not_lt_of_ge (Fin.zero_le i) hi)
  | succ j ih =>
    intro i hi
    rcases (show i ≤ j.castSucc by exact Nat.le_of_lt_succ hi).eq_or_lt with rfl | hij
    · exact u.admissible j
    rcases ih i hij with ha | hp
    · exact Or.inl (ha.trans_le (u.a_mono (Fin.castSucc_le_succ j)))
    rcases u.admissible j with ha | hq
    · exact Or.inl ((u.a_mono hij.le).trans_lt ha)
    · exact Or.inr (hp.trans hq)

/-- Delete one interior position outside the image of the final breakpoints.
The original embedding factors through the order embedding that skips it. -/
private theorem omit_one {m l : ℕ} (f : Fin (l + 1) → Fin (m + 1))
    (hf : StrictMono f) (h0 : f 0 = 0) (h1 : f (Fin.last l) = Fin.last m)
    (hlt : l < m) :
    ∃ (n : ℕ) (e : Fin (n + 1) → Fin (m + 1)) (g : Fin (l + 1) → Fin (n + 1)),
      n + 1 = m ∧ StrictMono e ∧ e 0 = 0 ∧ e (Fin.last n) = Fin.last m ∧
      StrictMono g ∧ g 0 = 0 ∧ g (Fin.last l) = Fin.last n ∧ ∀ i, e (g i) = f i := by
  have hn : ¬Function.Surjective f := by
    intro hs
    have := Fintype.card_le_of_surjective f hs
    simp only [Fintype.card_fin] at this
    omega
  unfold Function.Surjective at hn
  push_neg at hn
  obtain ⟨k, hk⟩ := hn
  have hk0 : k ≠ 0 := fun h => hk 0 (h0.trans h.symm)
  have hk1 : k ≠ Fin.last m := fun h => hk _ (h1.trans h.symm)
  have hk0' : k.val ≠ 0 := fun h => hk0 (Fin.ext h)
  have hk1' : k.val ≠ m := fun h => hk1 (Fin.ext h)
  let n := m - 1
  have hnm : n + 1 = m := by unfold n; omega
  let e : Fin (n + 1) → Fin (m + 1) := fun i =>
    ⟨if i.val < k.val then i.val else i.val + 1, by split <;> omega⟩
  have he : StrictMono e := by
    intro i j hij
    simp only [Fin.lt_def, e]
    split_ifs <;> omega
  have he0 : e 0 = 0 := by
    apply Fin.ext
    simp only [e, Fin.val_zero]
    split <;> omega
  have he1 : e (Fin.last n) = Fin.last m := by
    apply Fin.ext
    simp only [e, Fin.val_last]
    split <;> omega
  have lift_f : ∀ i, ∃ j, e j = f i := by
    intro i
    have hi := hk i
    by_cases h : (f i).val < k.val
    · refine ⟨⟨(f i).val, by omega⟩, Fin.ext ?_⟩
      simp only [e, if_pos h]
    · refine ⟨⟨(f i).val - 1, by omega⟩, Fin.ext ?_⟩
      simp only [e]
      split <;> omega
  choose g hg using lift_f
  refine ⟨n, e, g, hnm, he, he0, he1, ?_, he.injective ?_, he.injective ?_, hg⟩
  · intro i j hij
    apply he.lt_iff_lt.mp
    rw [hg, hg]
    exact hf hij
  · rw [hg, h0, he0]
  · rw [hg, h1, he1]

/-- Pardon (7.1.1). If a coarsening deletes breakpoints, first apply just
one product, keeping the entire chain of vertices and all other labels. -/
theorem Coarsens.product_step {u v : FlowFactors t} (c : Coarsens u v) (h : v.m < u.m) :
    ∃ w : FlowFactors t, Nonempty (Coarsens u w) ∧ w.m + 1 = u.m ∧ w.ell = u.ell ∧ Le w v := by
  obtain ⟨n, e, g, hn, he, he0, he1, hg, hg0, hg1, hcomp⟩ :=
    omit_one c.ιa c.ιa_mono c.ιa_first c.ιa_last h
  let w : FlowFactors t := {
    m := n
    ell := u.ell
    j := u.j
    j_mono := u.j_mono
    j_first := u.j_first
    j_last := u.j_last
    a := fun i => u.a (e i)
    a_mono := u.a_mono.comp he.monotone
    a_first := by dsimp only; rw [he0, u.a_first]
    a_last := by dsimp only; rw [he1, u.a_last]
    label := fun i => u.label (e i)
    label_first := by dsimp only; rw [he0]; exact u.label_first
    label_last := by dsimp only; rw [he1]; exact u.label_last
    admissible := fun i => interval_allowed u _ _ (he (Fin.castSucc_lt_succ i)) }
  refine ⟨w, ⟨⟨e, he, he0, he1, id, strictMono_id, fun _ => rfl,
    fun _ => rfl, fun _ => rfl⟩⟩, hn, rfl, ⟨⟨g, hg, hg0, hg1, c.ιj,
    c.ιj_mono, c.j_comp, ?_, ?_⟩⟩⟩
  · intro i
    change v.a i = c.ιj (u.a (e (g i)))
    rw [hcomp, c.a_comp]
  · intro i
    change (⟨_, v.label i⟩ : P.total) = ⟨_, u.label (e (g i))⟩
    rw [hcomp, c.label_comp]

end ImplicitAtlas.Full.FA.FlowFactors
end
