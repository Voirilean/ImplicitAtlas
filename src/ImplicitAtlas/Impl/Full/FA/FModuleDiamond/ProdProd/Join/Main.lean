import ImplicitAtlas.Specs.Full.FA.FModuleStep

/-! Two products in the compatibility condition of Pardon §7.1, (7.1.1)–(7.1.6).
The slots are indices, even when the breakpoint values coincide. -/
namespace ImplicitAtlas.Full.FA.FlowFactors.Coarsens

variable {Z : SemiBase} {P : Generators Z} {t : FlowTriple P}

-- The endpoint condition for any block follows by propagating the action
-- inequalities as long as the breakpoint value stays constant.
private theorem block_allowed (u : FlowFactors t) (j : Fin (u.m + 1)) :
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

/-- Construct a product at any prescribed slot k by omitting index k+1. -/
private theorem at_slot (u : FlowFactors t) (k : ℕ) (hk : k + 1 < u.m) :
    ∃ (w : FlowFactors t) (d : Coarsens u w) (h : d.IsProd),
      (d.productPosition h).slot.val = k := by
  let n := u.m - 1
  have hn : n + 1 = u.m := by unfold n; omega
  let f : Fin (n + 1) → Fin (u.m + 1) := fun i =>
    ⟨if i.val ≤ k then i.val else i.val + 1, by split <;> omega⟩
  have hf : StrictMono f := by
    intro i j hij
    simp only [Fin.lt_def, f]
    split_ifs <;> omega
  have f0 : f 0 = 0 := by
    apply Fin.ext
    simp [f]
  have fn : f (Fin.last n) = Fin.last u.m := by
    apply Fin.ext
    simp only [f, Fin.val_last]
    split <;> omega
  let w : FlowFactors t := {
    m := n
    ell := u.ell
    j := u.j
    j_mono := u.j_mono
    j_first := u.j_first
    j_last := u.j_last
    a := fun i => u.a (f i)
    a_mono := u.a_mono.comp hf.monotone
    a_first := by dsimp only; rw [f0, u.a_first]
    a_last := by dsimp only; rw [fn, u.a_last]
    label := fun i => u.label (f i)
    label_first := by dsimp only; rw [f0]; exact u.label_first
    label_last := by dsimp only; rw [fn]; exact u.label_last
    admissible := fun i => block_allowed u _ _ (hf (Fin.castSucc_lt_succ i)) }
  let d : Coarsens u w := ⟨f, hf, f0, fn, id, strictMono_id,
    fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  have h : d.IsProd := ⟨hn, rfl⟩
  refine ⟨w, d, h, ?_⟩
  have skip (i : Fin (w.m + 1)) :
      (if i.val ≤ k then i.val else i.val + 1) =
        if i.val ≤ (d.productPosition h).slot.val then i.val else i.val + 1 :=
    (d.productPosition h).skip i
  have hk' : k < w.m := by change k < n; omega
  have lo := skip ⟨k, by omega⟩
  have hi := skip ⟨k+1, by omega⟩
  dsimp only at lo hi
  split_ifs at lo hi <;> omega

-- Products keep the whole vertex chain. A subsequence of the original
-- indices therefore determines all the target data, including the labels.
private theorem same_subsequence {a b₁ b₂ : FlowFactors t}
    (c₁ : Coarsens a b₁) (c₂ : Coarsens a b₂)
    (hm : b₁.m = b₂.m) (he₁ : b₁.ell = a.ell) (he₂ : b₂.ell = a.ell)
    (same : ∀ (i : Fin (b₁.m + 1)) (j : Fin (b₂.m + 1)), i.val = j.val → c₁.ιa i = c₂.ιa j) : b₁ = b₂ := by
  rcases a with ⟨m, l, j, _, _, _, a, _, _, _, p, _, _, _⟩
  rcases b₁ with ⟨m₁, l₁, j₁, _, _, _, a₁, _, _, _, p₁, _, _, _⟩
  rcases b₂ with ⟨m₂, l₂, j₂, _, _, _, a₂, _, _, _, p₂, _, _, _⟩
  change m₁ = m₂ at hm
  change l₁ = l at he₁
  change l₂ = l at he₂
  subst m₂ l₁ l₂
  have ea : c₁.ιa = c₂.ιa := funext (fun i => same i i rfl)
  have e₁ : c₁.ιj = id := le_antisymm c₁.ιj_mono.le_id c₁.ιj_mono.id_le
  have e₂ : c₂.ιj = id := le_antisymm c₂.ιj_mono.le_id c₂.ιj_mono.id_le
  have hj : j₁ = j₂ := by
    funext k
    have h := (c₁.j_comp k).trans (c₂.j_comp k).symm
    rw [e₁, e₂] at h
    exact h
  subst j₂
  have ha : a₁ = a₂ := by
    funext i
    have h := c₁.a_comp i
    rw [ea, e₁] at h
    have g := c₂.a_comp i
    rw [e₂] at g
    exact h.trans g.symm
  subst a₂
  have hp : p₁ = p₂ := by
    funext i
    have h := c₁.label_comp i
    rw [ea] at h
    exact eq_of_heq (Sigma.mk.inj_iff.mp (h.trans (c₂.label_comp i).symm)).2
  subst p₂
  rfl

/-- The two possible orders of deleting breakpoint indices i+1 and j+1
give the same decomposition; the second slot is j-1 or i, respectively. -/
theorem prod_ordered_join {a b₁ b₂ : FlowFactors t}
    (c₁ : Coarsens a b₁) (h₁ : c₁.IsProd)
    (c₂ : Coarsens a b₂) (h₂ : c₂.IsProd)
    (ord : (c₁.productPosition h₁).slot.val < (c₂.productPosition h₂).slot.val) :
    ∃ (w : FlowFactors t) (d₁ : Coarsens b₁ w) (e₁ : d₁.IsProd)
      (d₂ : Coarsens b₂ w) (e₂ : d₂.IsProd),
      (d₁.productPosition e₁).slot.val + 1 = (c₂.productPosition h₂).slot.val ∧
      (d₂.productPosition e₂).slot.val = (c₁.productPosition h₁).slot.val := by
  have hm := Nat.succ.inj (h₁.1.trans h₂.1.symm)
  have bound := (c₂.productPosition h₂).slot.isLt
  obtain ⟨w₁,d₁,e₁,s₁⟩ := at_slot b₁ ((c₂.productPosition h₂).slot.val - 1) (by omega)
  obtain ⟨w₂,d₂,e₂,s₂⟩ := at_slot b₂ (c₁.productPosition h₁).slot.val (by omega)
  have eq : w₁ = w₂ := by
    apply same_subsequence (c₁.trans d₁) (c₂.trans d₂)
      (Nat.succ.inj (e₁.1.trans (hm.trans e₂.1.symm))) (e₁.2.trans h₁.2) (e₂.2.trans h₂.2)
    intro i j hij
    apply Fin.ext
    change (c₁.ιa (d₁.ιa i)).val = (c₂.ιa (d₂.ιa j)).val
    rw [(c₁.productPosition h₁).skip, (c₂.productPosition h₂).skip,
        (d₁.productPosition e₁).skip, (d₂.productPosition e₂).skip, s₁, s₂, hij]
    split_ifs <;> omega
  subst w₂
  exact ⟨w₁, d₁, e₁, d₂, e₂, by omega, s₂⟩

end ImplicitAtlas.Full.FA.FlowFactors.Coarsens
