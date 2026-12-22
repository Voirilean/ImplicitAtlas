import ImplicitAtlas.Specs.Full.FA.DecompositionOrder
import ImplicitAtlas.Specs.Full.FA.FModuleDef

/-! Pardon §7.1, (7.1.2), Definitions 7.1.6–7.
Keep the actual omitted position in the comparison of FaceStepFactors.lean.
The simplex alone need not determine which face map was applied. -/

noncomputable section
namespace ImplicitAtlas.Full.FA.FlowFactors.Coarsens

variable {Z : SemiBase} {P : Generators Z} {t : FlowTriple P} {a b : FlowFactors t}

private theorem index_val {m n : ℕ} (h : m = n) (f : Fin m → Fin n)
    (hf : StrictMono f) (i : Fin m) : (f i).val = i.val := by
  subst n
  have e : f = id := le_antisymm hf.le_id hf.id_le
  rw [e]
  rfl

private theorem same_face {r m n : ℕ} (σ : Z.cell r)
    {f : Fin (m + 1) → Fin (r + 1)} {g : Fin (n + 1) → Fin (r + 1)}
    {hf : StrictMono f} {hg : StrictMono g}
    (hm : m = n) (he : ∀ (x : Fin (m + 1)) (y : Fin (n + 1)), x.val = y.val → f x = g y) :
    (⟨m, Z.face σ f hf⟩ : Σ d, Z.cell d) = ⟨n, Z.face σ g hg⟩ := by
  subst n
  have e : f = g := funext fun x => he x x rfl
  subst g
  rfl

/-- A chain embedding of corank one omits a single position. -/
private theorem missing {m n : ℕ} (h : n = m + 1) (f : Fin m → Fin n)
    (hf : StrictMono f) :
    ∃ r : ℕ, ∀ x, (f x).val = if x.val < r then x.val else x.val + 1 := by
  subst n
  have hn : ¬ Function.Surjective f := by
    intro hs
    have := Fintype.card_le_of_surjective f hs
    simp at this
  unfold Function.Surjective at hn
  push_neg at hn
  obtain ⟨r, hr⟩ := hn
  choose g hg using fun i => Fin.exists_succAbove_eq (hr i)
  have gm : StrictMono g := by
    intro i j hij
    apply (Fin.strictMono_succAbove r).lt_iff_lt.mp
    rw [hg, hg]
    exact hf hij
  have e : g = id := le_antisymm gm.le_id gm.id_le
  refine ⟨r.val, fun x => ?_⟩
  rw [← hg x, e]
  exact succAbove_val r x

/-- Record both branches of the factor comparison with a fixed global gap. -/
private theorem slot_compare (c : Coarsens a b) (h : c.IsFace) (r : ℕ)
    (hr : ∀ x, (c.ιj x).val = if x.val < r then x.val else x.val + 1)
    (i : Fin b.m) :
    if (b.a i.castSucc).val < r ∧ r < (b.a i.succ).val then
      ∃ d : FaceDatum (b.factor i) (a.factor (i.cast h.1)),
        d.k.val = r - (b.a i.castSucc).val
    else b.factor i = a.factor (i.cast h.1) := by
  let hm := h.1
  let j : Fin a.m := i.cast hm
  have el : c.ιa i.castSucc = j.castSucc :=
    Fin.ext (index_val (congrArg Nat.succ hm) c.ιa c.ιa_mono i.castSucc)
  have er : c.ιa i.succ = j.succ :=
    Fin.ext (index_val (congrArg Nat.succ hm) c.ιa c.ιa_mono i.succ)
  have hp : (⟨_, (b.factor i).p⟩ : P.total) = ⟨_, (a.factor j).p⟩ := by
    rw [factor_p_total, factor_p_total, c.label_comp, el]
  have hq : (⟨_, (b.factor i).q⟩ : P.total) = ⟨_, (a.factor j).q⟩ := by
    rw [factor_q_total, factor_q_total, c.label_comp, er]
  let L := (a.a j.castSucc).val
  let R := (a.a j.succ).val
  let B := (b.a i.castSucc).val
  have hl : B = if L < r then L else L + 1 := by
    unfold B
    rw [c.a_comp, el, hr]
  have hu : (b.a i.succ).val = if R < r then R else R + 1 := by
    rw [c.a_comp, er, hr]
  have lr : L ≤ R := Fin.le_def.mp (a.a_mono (Fin.castSucc_le_succ j))
  have ma : (a.pos j).m = R - L := rfl
  have mb : (b.pos i).m = (if R < r then R else R + 1) - B := by
    rw [← hu]; rfl
  have compare : ∀ (x : Fin ((b.pos i).m + 1)) (y : Fin ((a.pos j).m + 1)),
      B + x.val = (if L + y.val < r then L + y.val else L + y.val + 1) →
      (b.pos i).emb x = (a.pos j).emb y := by
    intro x y hxy
    unfold pos
    dsimp only
    rw [← c.j_comp]
    apply congrArg b.j
    apply Fin.ext
    rw [hr]
    exact hxy
  have test : ((b.a i.castSucc).val < r ∧ r < (b.a i.succ).val) ↔ L < r ∧ r ≤ R := by
    change (B < r ∧ r < (b.a i.succ).val) ↔ _
    rw [hl, hu]
    split_ifs <;> omega
  by_cases inside : L < r ∧ r ≤ R
  · rw [if_pos (test.mpr inside)]
    have hdim : (b.pos i).m = (a.pos j).m + 1 := by
      rw [mb, if_neg (not_lt.mpr inside.2), hl, if_pos inside.1, ma]
      omega
    let k : Fin ((b.pos i).m + 1) := ⟨r - L, by omega⟩
    have hk : k.val = r - L := rfl
    have h0 : 0 < k.val := by omega
    have hn : k.val < (b.pos i).m := by omega
    have hloc : k.val = r - B := by rw [hl, if_pos inside.1, hk]
    refine ⟨⟨k, h0, hn, FlowTriple.ext_total ?_ ?_ ?_⟩, hloc⟩
    · change (⟨(omitPos k h0 hn).m, (omitPos k h0 hn).face ((b.pos i).face t.σ)⟩ :
          Σ n, Z.cell n) = ⟨(a.pos j).m, (a.pos j).face t.σ⟩
      unfold FactorPos.face
      rw [Z.face_comp]
      apply same_face
      · change (b.pos i).m - 1 = (a.pos j).m
        omega
      · intro x y hxy
        apply compare
        rw [hl, if_pos inside.1]
        simp only [omitPos, succAbove_val]
        split_ifs <;> omega
    · exact (FlowTriple.omit_p_total _ _ _ _).trans hp
    · exact (FlowTriple.omit_q_total _ _ _ _).trans hq
  · rw [if_neg (mt test.mp inside)]
    refine FlowTriple.ext_total ?_ hp hq
    change (⟨(b.pos i).m, (b.pos i).face t.σ⟩ : Σ n, Z.cell n) =
      ⟨(a.pos j).m, (a.pos j).face t.σ⟩
    unfold FactorPos.face
    apply same_face
    · rw [mb, hl, ma]
      split_ifs <;> omega
    · intro x y hxy
      apply compare
      rw [hl]
      have hy : y.val < R - L + 1 := y.isLt
      split_ifs <;> omega

/-- An interior position missed by every breakpoint lies in a unique open gap.
In particular, zero-dimensional factors do not compete for the gap. -/
private theorem gap_slot (r : ℕ) (hr : 0 < r) (hr' : r < b.ell)
    (avoid : ∀ k, (b.a k).val ≠ r) :
    ∃! i : Fin b.m, (b.a i.castSucc).val < r ∧ r < (b.a i.succ).val := by
  have ex : ∃ i : Fin b.m, (b.a i.castSucc).val < r ∧ r < (b.a i.succ).val := by
    by_contra h
    have low (k : Fin (b.m + 1)) : (b.a k).val < r := by
      induction k using Fin.induction with
      | zero => rw [b.a_first]; exact hr
      | succ i ih =>
        have hn : ¬ r < (b.a i.succ).val := fun gt => h ⟨i, ih, gt⟩
        exact lt_of_le_of_ne (le_of_not_gt hn) (avoid i.succ)
    have last := low (Fin.last b.m)
    rw [b.a_last, Fin.val_last] at last
    exact (not_lt.mpr hr'.le) last
  obtain ⟨i, hi⟩ := ex
  refine ⟨i, hi, ?_⟩
  intro k hk
  rcases lt_trichotomy k i with h | h | h
  · have e : k.succ ≤ i.castSucc := h
    exact (not_lt.mpr (Fin.le_def.mp (b.a_mono e)) (hi.1.trans hk.2)).elim
  · exact h
  · have e : i.succ ≤ k.castSucc := h
    exact (not_lt.mpr (Fin.le_def.mp (b.a_mono e)) (hk.1.trans hi.2)).elim

/-- Pardon (7.1.2) in the decomposition (7.1.6). The omitted position of the
chain embedding selects the factor and its local inner-face index. -/
theorem inner_face_slot (c : Coarsens a b) (h : c.IsFace) :
    ∃ (r : ℕ) (i : Fin b.m),
      0 < r ∧ r < b.ell ∧
      (∀ x : Fin (a.ell + 1), (c.ιj x).val = if x.val < r then x.val else x.val + 1) ∧
      (b.a i.castSucc).val < r ∧ r < (b.a i.succ).val ∧
      (∀ j : Fin b.m, j ≠ i → b.factor j = a.factor (j.cast h.1)) ∧
      ∃ d : FaceDatum (b.factor i) (a.factor (i.cast h.1)),
        d.k.val = r - (b.a i.castSucc).val := by
  obtain ⟨r, hr⟩ := missing (congrArg Nat.succ h.2) c.ιj c.ιj_mono
  have avoid (k : Fin (b.m + 1)) : (b.a k).val ≠ r := by
    rw [c.a_comp, hr]
    split <;> omega
  have h0 : 0 < r := by
    have e := avoid 0
    rw [b.a_first, Fin.val_zero] at e
    omega
  have hn : r < b.ell := by
    have e := c.a_comp (Fin.last b.m)
    rw [b.a_last, c.ιa_last, a.a_last] at e
    have eq := hr (Fin.last a.ell)
    rw [← e, Fin.val_last, Fin.val_last] at eq
    have len := h.2
    split at eq <;> omega
  obtain ⟨i, hi, uniq⟩ := gap_slot r h0 hn avoid
  refine ⟨r, i, h0, hn, hr, hi.1, hi.2, ?_, ?_⟩
  · intro j hj
    have comp := slot_compare c h r hr j
    rw [if_neg (mt (uniq j) hj)] at comp
    exact comp
  · have comp := slot_compare c h r hr i
    rw [if_pos hi] at comp
    exact comp

end ImplicitAtlas.Full.FA.FlowFactors.Coarsens
end
