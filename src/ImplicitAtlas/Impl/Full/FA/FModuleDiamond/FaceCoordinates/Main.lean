import ImplicitAtlas.Specs.Full.FA.FModuleStep

/-! Pardon, §7.1, (7.1.2)–(7.1.6). Two insertions are compared in the
final ordered chain, independently of the values of the simplex faces. -/

noncomputable section
namespace ImplicitAtlas.Full.FA.FlowFactors.Coarsens
variable {Z : SemiBase} {P : Generators Z} {t : FlowTriple P}
variable {x y z w : FlowFactors t}

private theorem hit_except {c : Coarsens x y} {h : c.IsFace}
    (p : c.FacePosition h) (r : ℕ) (hr : r ≤ y.ell) (hne : r ≠ p.gap) :
    ∃ i, (c.ιj i).val = r := by
  have m := h.2
  have bound := p.bound
  rcases lt_or_gt_of_ne hne with l | g
  · refine ⟨⟨r, by omega⟩, ?_⟩
    rw [p.skip, if_pos l]
  · refine ⟨⟨r - 1, by omega⟩, ?_⟩
    rw [p.skip]
    dsimp only
    split <;> omega

private theorem fixed_val {m n : ℕ} (h : m = n) (f : Fin m → Fin n)
    (hf : StrictMono f) (i : Fin m) : (f i).val = i.val := by
  subst n
  have e : f = id := le_antisymm hf.le_id hf.id_le
  rw [e]
  rfl

/-- Pull a position and the left end of its factor back across a deletion. -/
private theorem coordinate_arith {r s L g l : ℕ}
    (rg : r = if g < s then g else g + 1)
    (Ll : L = if l < s then l else l + 1)
    (Lr : L < r) :
    g - l = if L < s ∧ s < r then (r - L) - 1 else r - L := by
  split_ifs at * <;> omega

/-- The gap on the first leg of one path is precisely the gap on the
second leg of the other path, expressed in the shorter chain. -/
private theorem cross {c : Coarsens x y} {h : c.IsFace}
    {d : Coarsens y w} {e : d.IsFace}
    {f : Coarsens x z} {g : Coarsens z w} {u : g.IsFace}
    (q : c.FacePosition h) (b : d.FacePosition e) (a : g.FacePosition u)
    (hne : a.gap ≠ b.gap) :
    a.slot.val = q.slot.val ∧
    q.datum.k.val = if a.slot = b.slot ∧ b.gap < a.gap
      then a.datum.k.val - 1 else a.datum.k.val := by
  obtain ⟨i, hi⟩ := hit_except b _ a.bound.le hne
  have ig : i.val = q.gap := by
    by_contra bad
    obtain ⟨j, hj⟩ := hit_except q _ (Nat.le_of_lt_succ i.isLt) bad
    have eq : d.ιj (c.ιj j) = g.ιj (f.ιj j) := by
      apply w.j_mono.injective
      rw [d.j_comp, c.j_comp, g.j_comp, f.j_comp]
    rw [← (Fin.ext hj : c.ιj j = i), eq, a.skip] at hi
    split at hi <;> omega
  have ra : a.gap = if q.gap < b.gap then q.gap else q.gap + 1 := by
    rw [← hi, b.skip, ig]
  let j : Fin w.m := q.slot.cast e.1.symm
  have jl : d.ιa j.castSucc = q.slot.castSucc :=
    Fin.ext (fixed_val (congrArg Nat.succ e.1) d.ιa d.ιa_mono j.castSucc)
  have jr : d.ιa j.succ = q.slot.succ :=
    Fin.ext (fixed_val (congrArg Nat.succ e.1) d.ιa d.ιa_mono j.succ)
  have lo : (w.a j.castSucc).val < a.gap := by
    rw [d.a_comp, jl, ← hi]
    apply Fin.lt_def.mp
    apply d.ιj_mono
    exact Fin.lt_def.mpr (ig.symm ▸ q.lo)
  have hi' : a.gap < (w.a j.succ).val := by
    rw [d.a_comp, jr, ← hi]
    apply Fin.lt_def.mp
    apply d.ιj_mono
    exact Fin.lt_def.mpr (ig.symm ▸ q.hi)
  have slot : a.slot = j := by
    rcases lt_trichotomy a.slot j with l | eq | r
    · exact False.elim ((not_lt.mpr (Fin.le_def.mp
        (w.a_mono (show a.slot.succ ≤ j.castSucc from l)))) (lo.trans a.hi))
    · exact eq
    · exact False.elim ((not_lt.mpr (Fin.le_def.mp
        (w.a_mono (show j.succ ≤ a.slot.castSucc from r)))) (a.lo.trans hi'))
  refine ⟨congrArg Fin.val slot, ?_⟩
  have left : (w.a a.slot.castSucc).val = if (y.a q.slot.castSucc).val < b.gap
      then (y.a q.slot.castSucc).val else (y.a q.slot.castSucc).val + 1 := by
    rw [slot, d.a_comp, jl, b.skip]
  have same : ((w.a a.slot.castSucc).val < b.gap ∧ b.gap < a.gap) ↔
      (a.slot = b.slot ∧ b.gap < a.gap) := by
    constructor
    · rintro ⟨l, r⟩
      refine ⟨?_, r⟩
      rcases lt_trichotomy a.slot b.slot with lt | eq | gt
      · exact False.elim ((not_lt.mpr (Fin.le_def.mp
          (w.a_mono (show a.slot.succ ≤ b.slot.castSucc from lt)))) (b.lo.trans (r.trans a.hi)))
      · exact eq
      · exact False.elim ((not_lt.mpr (Fin.le_def.mp
          (w.a_mono (show b.slot.succ ≤ a.slot.castSucc from gt)))) (l.trans b.hi))
    · rintro ⟨eq,r⟩
      exact ⟨by rw [eq]; exact b.lo, r⟩
  simp only [q.index, a.index, ← same]
  exact coordinate_arith ra left a.lo

theorem face_square_indices {x y₁ y₂ : FlowFactors t}
    (c₁ : Coarsens x y₁) (h₁ : c₁.IsFace)
    (c₂ : Coarsens x y₂) (h₂ : c₂.IsFace)
    {w : FlowFactors t}
    (d₁ : Coarsens y₁ w) (e₁ : d₁.IsFace)
    (d₂ : Coarsens y₂ w) (e₂ : d₂.IsFace)
    (hne : (d₁.facePosition e₁).gap ≠ (d₂.facePosition e₂).gap) :
    let p := c₁.facePosition h₁
    let q := c₂.facePosition h₂
    let a := d₁.facePosition e₁
    let b := d₂.facePosition e₂
    a.slot.val = q.slot.val ∧ b.slot.val = p.slot.val ∧
    ((p.slot.val ≠ q.slot.val ∧ a.datum.k.val = q.datum.k.val ∧
       b.datum.k.val = p.datum.k.val) ∨
     (p.slot.val = q.slot.val ∧
       ((a.datum.k.val < b.datum.k.val ∧ p.datum.k.val = b.datum.k.val - 1 ∧
         q.datum.k.val = a.datum.k.val) ∨
        (b.datum.k.val < a.datum.k.val ∧ q.datum.k.val = a.datum.k.val - 1 ∧
         p.datum.k.val = b.datum.k.val)))) := by
  let p := c₁.facePosition h₁
  let q := c₂.facePosition h₂
  let a := d₁.facePosition e₁
  let b := d₂.facePosition e₂
  have ha := cross (f := c₁) q b a hne
  have hb := cross (f := c₂) p a b hne.symm
  refine ⟨ha.1, hb.1, ?_⟩
  by_cases eq : a.slot = b.slot
  · right
    have ij := congrArg Fin.val eq
    refine ⟨hb.1.symm.trans (ij.symm.trans ha.1), ?_⟩
    have rel : (w.a a.slot.castSucc).val = (w.a b.slot.castSucc).val := by rw [eq]
    rcases lt_or_gt_of_ne (show a.gap ≠ b.gap from hne) with l | g
    · left
      refine ⟨?_, hb.2.trans (if_pos ⟨eq.symm, l⟩), ha.2.trans (if_neg (fun h => lt_asymm l h.2))⟩
      rw [a.index, b.index, ← rel]
      exact Nat.sub_lt_sub_right a.lo.le l
    · right
      refine ⟨?_, ha.2.trans (if_pos ⟨eq, g⟩), hb.2.trans (if_neg (fun h => lt_asymm g h.2))⟩
      rw [a.index, b.index, rel]
      exact Nat.sub_lt_sub_right b.lo.le g
  · left
    refine ⟨fun h => eq (Fin.ext (ha.1.trans (h.symm.trans hb.1.symm))), ?_, ?_⟩
    · exact (ha.2.trans (if_neg (fun h => eq h.1))).symm
    · exact (hb.2.trans (if_neg (fun h => eq h.1.symm))).symm

end ImplicitAtlas.Full.FA.FlowFactors.Coarsens
end
