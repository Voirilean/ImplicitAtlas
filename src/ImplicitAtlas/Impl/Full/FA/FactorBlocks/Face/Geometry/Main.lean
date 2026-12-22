import ImplicitAtlas.Specs.Full.FA.FModuleBlocks

/-! Pardon §7.1, (7.1.2) and (7.1.6). Restricting an inner face to a block
uses the embedding of vertex positions, not just the resulting simplex. -/
noncomputable section
namespace ImplicitAtlas.Full.FA.FlowFactors.Coarsens

variable {Z : SemiBase} {P : Generators Z} {t : FlowTriple P}
variable {a b d : FlowFactors t}

private theorem same_index {m n : ℕ} (h : m = n) (f : Fin m → Fin n)
    (hf : StrictMono f) (k : Fin m) : (f k).val = k.val := by
  subst n
  have e : f = id := le_antisymm hf.le_id hf.id_le
  rw [e]
  rfl

private theorem cut_preserved (e : Coarsens a b) (he : e.IsFace) (c : Coarsens b d)
    (k : Fin (d.m+1)) : (e.trans c).cut k.val = c.cut k.val := by
  rw [cut_at, cut_at]
  exact same_index (congrArg Nat.succ he.1) e.ιa e.ιa_mono (c.ιa k)

private theorem local_width (e : Coarsens a b) (he : e.IsFace) (c : Coarsens b d)
    (i : Fin d.m) (B : c.Block i) (A : (e.trans c).Block i) :
    B.word.m = A.word.m := by
  rw [B.size, A.size]
  exact congrArg₂ Nat.sub (cut_preserved e he c i.succ).symm
    (cut_preserved e he c i.castSucc).symm

/-- Translate a strictly increasing map between closed intervals. -/
private theorem translated {m n l r : ℕ} {u v : Fin (m+1)}
    (f : Fin (m+1) → Fin (n+1)) (hf : StrictMono f) (hu : u ≤ v)
    (hl : l = v.val - u.val) (hr : r = (f v).val - (f u).val) :
    ∃ g : Fin (l+1) → Fin (r+1), StrictMono g ∧
      ∀ k (j : Fin (m+1)), j.val = u.val + k.val →
        (f u).val + (g k).val = (f j).val := by
  let idx : Fin (l+1) → Fin (m+1) := fun k => ⟨u.val + k.val, by omega⟩
  have bounds (k) : (f u).val ≤ (f (idx k)).val ∧ (f (idx k)).val ≤ (f v).val := by
    constructor <;> apply Fin.le_def.mp <;> apply hf.monotone <;>
      simp only [Fin.le_def, idx] <;> omega
  let g : Fin (l+1) → Fin (r+1) :=
    fun k => ⟨(f (idx k)).val - (f u).val, by have := bounds k; omega⟩
  have eq (k) : (f u).val + (g k).val = (f (idx k)).val := Nat.add_sub_of_le (bounds k).1
  refine ⟨g, ?_, fun k j hj => ?_⟩
  · intro i j h
    have lt : (f (idx i)).val < (f (idx j)).val :=
      hf (by simp only [Fin.lt_def, idx]; omega)
    have := eq i
    have := eq j
    omega
  · rw [eq, show j = idx k from Fin.ext hj]

private theorem restrict_step (e : Coarsens a b) (he : e.IsFace) (c : Coarsens b d)
    (i : Fin d.m) (B : c.Block i) (A : (e.trans c).Block i) :
    ∃ x : Coarsens A.word B.word, ∀ k (j : Fin (a.ell+1)),
      j.val = (a.a ((e.trans c).ιa i.castSucc)).val + k.val →
      (b.a (c.ιa i.castSucc)).val + (x.ιj k).val = (e.ιj j).val := by
  let L := a.a ((e.trans c).ιa i.castSucc)
  let R := a.a ((e.trans c).ιa i.succ)
  have le : L ≤ R := a.a_mono ((e.trans c).ιa_mono.monotone (Fin.castSucc_le_succ i))
  have el : b.a (c.ιa i.castSucc) = e.ιj L := e.a_comp _
  have er : b.a (c.ιa i.succ) = e.ιj R := e.a_comp _
  have len : B.word.ell = (e.ιj R).val - (e.ιj L).val := by rw [← el, ← er, B.length]
  obtain ⟨g, hg, hv⟩ := translated e.ιj e.ιj_mono le A.length len
  rw [← el] at hv
  have hm := local_width e he c i B A
  let s : Fin (B.word.m+1) → Fin (A.word.m+1) := Fin.cast (congrArg Nat.succ hm)
  have br (k : Fin (B.word.m+1)) :
      ∃ r : Fin (b.m+1), r.val = c.cut i.val + k.val ∧
        (e.ιa r).val = (e.trans c).cut i.val + (s k).val := by
    have h : B.word.m = c.cut (i.val+1) - c.cut i.val := B.size
    have h' : c.cut (i.val+1) = (c.ιa i.succ).val := c.cut_at i.succ
    have := c.cut_lt i
    let r : Fin (b.m+1) := ⟨c.cut i.val + k.val, by omega⟩
    refine ⟨r, rfl, ?_⟩
    have left : (e.trans c).cut i.val = c.cut i.val := cut_preserved e he c i.castSucc
    rw [same_index (congrArg Nat.succ he.1) e.ιa e.ιa_mono r, left]
    rfl
  refine ⟨⟨s, fun _ _ h => h, rfl, Fin.ext hm, g, hg, ?_, ?_, ?_⟩, hv⟩
  · intro k
    let r : Fin (a.ell+1) := ⟨L.val + k.val, by
      have hh : A.word.ell = R.val - L.val := A.length
      omega⟩
    apply Fin.ext
    exact Nat.add_left_cancel ((B.vertices _ (e.ιj r) (hv k r rfl).symm).trans
      (A.vertices k r rfl).symm)
  · intro k
    obtain ⟨r, hr, hs⟩ := br k
    apply Fin.ext
    have H := B.breaks k r hr
    rw [e.a_comp r] at H
    exact Nat.add_left_cancel (H.trans (hv _ _ (A.breaks _ _ hs).symm).symm)
  · intro k
    obtain ⟨r, hr, hs⟩ := br k
    exact (B.labels _ _ hr).trans ((e.label_comp r).trans (A.labels _ _ hs).symm)

/-- A position omitted by the local embedding is translated by exactly the
left endpoint shift. Read both neighboring images to locate the gap. -/
private theorem local_gap (e : Coarsens a b) (he : e.IsFace) (c : Coarsens b d)
    (i : Fin d.m) (B : c.Block i) (A : (e.trans c).Block i)
    (x : Coarsens A.word B.word) (hx : x.IsFace)
    (hv : ∀ k (j : Fin (a.ell+1)),
      j.val = (a.a ((e.trans c).ιa i.castSucc)).val + k.val →
      (b.a (c.ιa i.castSucc)).val + (x.ιj k).val = (e.ιj j).val)
    (shift : (b.a (c.ιa i.castSucc)).val = (a.a ((e.trans c).ιa i.castSucc)).val) :
    (b.a (c.ιa i.castSucc)).val + (x.facePosition hx).gap = (e.facePosition he).gap := by
  let q := x.facePosition hx
  let p := e.facePosition he
  let L := (a.a ((e.trans c).ιa i.castSucc)).val
  have step (k : Fin (A.word.ell+1)) :
      L + (if k.val < q.gap then k.val else k.val + 1) =
        (if L + k.val < p.gap then L + k.val else L + k.val + 1) := by
    let j : Fin (a.ell+1) := ⟨L + k.val, by
      have hh : A.word.ell = (a.a ((e.trans c).ιa i.succ)).val - L := A.length
      have hL : L < a.ell + 1 := (a.a ((e.trans c).ιa i.castSucc)).isLt
      omega⟩
    have h := hv k j rfl
    rw [shift, q.skip, p.skip] at h
    exact h
  have hq := q.pos
  have hh := q.bound
  have heq := hx.2
  have left := step ⟨q.gap-1, by omega⟩
  have right := step ⟨q.gap, by omega⟩
  dsimp only at left right
  rw [shift]
  change L + q.gap = p.gap
  split_ifs at left right <;> omega

/-- Among all the intervals of a weakly increasing sequence, at most one
can contain the given point strictly in its interior. -/
private theorem gap_unique (p : ℕ) (u v : Fin b.m)
    (lu : (b.a u.castSucc).val < p) (ru : p < (b.a u.succ).val)
    (lv : (b.a v.castSucc).val < p) (rv : p < (b.a v.succ).val) : u = v := by
  rcases lt_trichotomy u v with h | h | h
  · have := Fin.le_def.mp (b.a_mono (show u.succ ≤ v.castSucc from h))
    omega
  · exact h
  · have := Fin.le_def.mp (b.a_mono (show v.succ ≤ u.castSucc from h))
    omega

/-- Pardon (7.1.2) restricted to one of the words in (7.1.6). -/
theorem face_block_cases (e : Coarsens a b) (he : e.IsFace) (c : Coarsens b d)
    (i : Fin d.m) (B : c.Block i) (A : (e.trans c).Block i) :
    (A.word = B.word ∧ ∀ j : Fin (c.width i),
      (c.sourceIndex i j) ≠ (e.facePosition he).slot) ∨
    ∃ (x : Coarsens A.word B.word) (hx : x.IsFace),
      c.cut i.val + (x.facePosition hx).slot.val = (e.facePosition he).slot.val ∧
      (x.facePosition hx).datum.k.val = (e.facePosition he).datum.k.val := by
  obtain ⟨x, hv⟩ := restrict_step e he c i B A
  have hm := local_width e he c i B A
  let L := a.a ((e.trans c).ιa i.castSucc)
  let R := a.a ((e.trans c).ιa i.succ)
  let p := e.facePosition he
  have le : L ≤ R := a.a_mono ((e.trans c).ιa_mono.monotone (Fin.castSucc_le_succ i))
  have hl : (b.a (c.ιa i.castSucc)).val = if L.val < p.gap then L.val else L.val+1 :=
    (congrArg Fin.val (e.a_comp _)).trans (p.skip L)
  have hr : (b.a (c.ιa i.succ)).val = if R.val < p.gap then R.val else R.val+1 :=
    (congrArg Fin.val (e.a_comp _)).trans (p.skip R)
  have al : A.word.ell = R.val - L.val := A.length
  have bl := B.length
  by_cases inside : L.val < p.gap ∧ p.gap ≤ R.val
  · right
    rw [if_pos inside.1] at hl
    rw [if_neg (not_lt.mpr inside.2)] at hr
    have hx : x.IsFace := ⟨hm, by omega⟩
    refine ⟨x, hx, ?_⟩
    let q := x.facePosition hx
    let j := c.sourceIndex i (q.slot.cast B.size)
    have hg : (b.a (c.ιa i.castSucc)).val + q.gap = p.gap :=
      local_gap e he c i B A x hx hv hl
    have h₀ := B.breaks q.slot.castSucc j.castSucc rfl
    have h₁ := B.breaks q.slot.succ j.succ (Nat.add_assoc _ _ _)
    have hlo := q.lo
    have hhi := q.hi
    have eq : j = p.slot := gap_unique (b := b) p.gap j p.slot
      (by omega) (by omega) p.lo p.hi
    refine ⟨congrArg Fin.val eq, ?_⟩
    change q.datum.k.val = p.datum.k.val
    rw [q.index, p.index, ← eq]
    omega
  · left
    refine ⟨x.eq_of_lengths hm.symm (by split_ifs at hl hr <;> omega), ?_⟩
    intro j hj
    have e₀ : c.cut i.val = (c.ιa i.castSucc).val := c.cut_at i.castSucc
    have e₁ : c.cut (i.val+1) = (c.ιa i.succ).val := c.cut_at i.succ
    have hj' : c.cut i.val + j.val = p.slot.val := congrArg Fin.val hj
    have w : j.val < c.cut (i.val+1) - c.cut i.val := j.isLt
    have h₀ := Fin.le_def.mp (b.a_mono (show c.ιa i.castSucc ≤ p.slot.castSucc by
      change (c.ιa i.castSucc).val ≤ p.slot.val; omega))
    have h₁ := Fin.le_def.mp (b.a_mono (show p.slot.succ ≤ c.ιa i.succ by
      simp only [Fin.le_def, Fin.val_succ]; omega))
    have := p.lo
    have := p.hi
    split_ifs at hl hr <;> omega

end ImplicitAtlas.Full.FA.FlowFactors.Coarsens
end
