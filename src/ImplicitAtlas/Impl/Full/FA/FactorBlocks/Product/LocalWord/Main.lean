import ImplicitAtlas.Specs.Full.FA.FModuleBlocks

/-! Pardon §7.1 (7.1.1), (7.1.3)–(7.1.7). Restrict a product to a retained block. -/
noncomputable section
namespace ImplicitAtlas.Full.FA.FlowFactors.Coarsens
variable {Z : SemiBase} {P : Generators Z} {t : FlowTriple P}
variable {a b d : FlowFactors t}

private theorem interval_embedding {m n r s : ℕ}
    (f : Fin m → Fin n) (hf : StrictMono f) (x y : Fin m) (xy : x ≤ y)
    (hr : r = y.val - x.val) (hs : s = (f y).val - (f x).val) :
    ∃ g : Fin (r+1) → Fin (s+1), StrictMono g ∧ g 0 = 0 ∧
      g (Fin.last _) = Fin.last _ ∧
      ∀ (k : Fin (r+1)) (j : Fin m), j.val = x.val + k.val →
        (f j).val = (f x).val + (g k).val := by
  have le := Fin.le_def.mp xy
  let idx (k : Fin (r+1)) : Fin m := ⟨x.val + k.val, by omega⟩
  have l (k) : (f x).val ≤ (f (idx k)).val :=
    hf.monotone (by simp [Fin.le_def, idx])
  have u (k) : (f (idx k)).val ≤ (f y).val :=
    hf.monotone (by simp only [Fin.le_def, idx]; omega)
  let g (k : Fin (r+1)) : Fin (s+1) :=
    ⟨(f (idx k)).val - (f x).val, by have := u k; omega⟩
  have key (k) : (f (idx k)).val = (f x).val + (g k).val :=
    (Nat.add_sub_of_le (l k)).symm
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    have h : (f (idx i)).val < (f (idx j)).val :=
      hf (show idx i < idx j from Nat.add_lt_add_left hij _)
    rw [key, key] at h
    exact Nat.lt_of_add_lt_add_left h
  · have h : idx 0 = x := Fin.ext (Nat.add_zero _)
    exact Fin.ext (show (f (idx 0)).val - (f x).val = 0 by rw [h, Nat.sub_self])
  · have h : idx (Fin.last _) = y := Fin.ext (show x.val + r = y.val by omega)
    exact Fin.ext (show (f (idx (Fin.last _))).val - (f x).val = s by rw [h, hs])
  · intro k j hj
    rw [show j = idx k from Fin.ext hj]
    exact key k

private theorem chain_id_val (e : Coarsens a b) (he : e.IsProd)
    (j : Fin (a.ell + 1)) : (e.ιj j).val = j.val := by
  have aux {m n : ℕ} (f : Fin m → Fin n) (hf : StrictMono f)
      (h : n = m) (k : Fin m) : (f k).val = k.val := by
    subst n
    rw [show f = id from le_antisymm hf.le_id hf.id_le]
    rfl
  exact aux e.ιj e.ιj_mono (congrArg Nat.succ he.2) j

private theorem prod_coord (e : Coarsens a b) (he : e.IsProd)
    (j : Fin (b.m + 1)) : (b.a j).val = (a.a (e.ιa j)).val := by
  rw [e.a_comp]
  exact chain_id_val e he _

private theorem block_size (c : Coarsens b d) {i : Fin d.m} (B : c.Block i) :
    B.word.m = (c.ιa i.succ).val - (c.ιa i.castSucc).val := by
  rw [B.size, width, ← c.cut_at i.succ, ← c.cut_at i.castSucc]
  rfl

/-- Restrict the breakpoint embedding. The vertex embedding of the product
has equal source and target length, hence is the identity in coordinates. -/
private theorem restrict_prod (e : Coarsens a b) (he : e.IsProd) (c : Coarsens b d)
    (i : Fin d.m) (B : c.Block i) (A : (e.trans c).Block i) :
    ∃ q : Coarsens A.word B.word, B.word.ell = A.word.ell ∧
      ∀ (k : Fin (B.word.m+1)) (j : Fin (b.m+1)),
        j.val = (c.ιa i.castSucc).val + k.val →
        (e.ιa j).val = (e.ιa (c.ιa i.castSucc)).val + (q.ιa k).val := by
  have hl : B.word.ell = A.word.ell := by
    rw [B.length, A.length, prod_coord e he, prod_coord e he]
    rfl
  obtain ⟨g, hg, h₀, h₁, hgval⟩ := interval_embedding e.ιa e.ιa_mono
    (c.ιa i.castSucc) (c.ιa i.succ) (c.ιa_mono.monotone (Fin.castSucc_le_succ i))
    (block_size c B) (block_size (e.trans c) A)
  let f : Fin (A.word.ell+1) → Fin (B.word.ell+1) :=
    fun k => k.cast (congrArg Nat.succ hl.symm)
  have hf : StrictMono f := fun _ _ h => h
  have align (k : Fin (B.word.m+1)) :
      ∃ j : Fin (b.m+1), j.val = c.cut i.val + k.val ∧
        (e.ιa j).val = (e.trans c).cut i.val + (g k).val := by
    have hm := block_size c B
    have lt := Fin.lt_def.mp (c.ιa_mono (Fin.castSucc_lt_succ i))
    let j : Fin (b.m+1) := ⟨(c.ιa i.castSucc).val + k.val, by omega⟩
    have h₀' : c.cut i.val = (c.ιa i.castSucc).val := c.cut_at i.castSucc
    have h₁' : (e.trans c).cut i.val = (e.ιa (c.ιa i.castSucc)).val :=
      (e.trans c).cut_at i.castSucc
    refine ⟨j, ?_, ?_⟩
    · rw [h₀']
    · rw [h₁']
      exact hgval k j rfl
  refine ⟨⟨g, hg, h₀, h₁, f, hf, ?_, ?_, ?_⟩, hl, hgval⟩
  · intro k
    have hlen := A.length
    have le := Fin.le_def.mp (a.a_mono ((e.trans c).ιa_mono.monotone
      (Fin.castSucc_le_succ i)))
    let j : Fin (a.ell+1) :=
      ⟨(a.a ((e.trans c).ιa i.castSucc)).val + k.val, by omega⟩
    have ha := A.vertices k j rfl
    have hb := B.vertices (f k) (e.ιj j) (by
      rw [chain_id_val e he, prod_coord e he]
      rfl)
    exact Fin.ext (Nat.add_left_cancel (hb.trans ha.symm))
  · intro k
    obtain ⟨j, hb, ha⟩ := align k
    have h := B.breaks k j hb
    rw [prod_coord e he, prod_coord e he] at h
    exact Fin.ext (Nat.add_left_cancel (h.trans (A.breaks (g k) (e.ιa j) ha).symm))
  · intro k
    obtain ⟨j, hb, ha⟩ := align k
    exact (B.labels k j hb).trans ((e.label_comp j).trans (A.labels (g k) (e.ιa j) ha).symm)

/-- Pardon (7.1.1) inside the ordered blocks of (7.1.6).
An outside product leaves the entire local decomposition unchanged.
Inside the block the multiplication is translated by the left cut. -/
theorem product_block_word (e : Coarsens a b) (he : e.IsProd) (c : Coarsens b d)
    (B : ∀ i, c.Block i) (A : ∀ i, (e.trans c).Block i) (i : Fin d.m) :
    (((e.productPosition he).slot.val < c.cut i.val ∨ c.cut (i.val + 1) ≤ (e.productPosition he).slot.val) ∧
      (A i).word = (B i).word) ∨
    (∃ q : Coarsens (A i).word (B i).word, ∃ hq : q.IsProd,
      c.cut i.val + (q.productPosition hq).slot.val = (e.productPosition he).slot.val) := by
  obtain ⟨q, hl, hv⟩ := restrict_prod e he c i (B i) (A i)
  let x := c.ιa i.castSucc
  let y := c.ιa i.succ
  let p := e.productPosition he
  have hx : c.cut i.val = x.val := c.cut_at i.castSucc
  have hy : c.cut (i.val + 1) = y.val := c.cut_at i.succ
  have hm : (B i).word.m = y.val - x.val := block_size c _
  have hn : (A i).word.m = (e.ιa y).val - (e.ιa x).val := block_size (e.trans c) _
  have xy : x.val < y.val := c.ιa_mono (Fin.castSucc_lt_succ i)
  rw [hx, hy]
  by_cases outside : p.slot.val < x.val ∨ y.val ≤ p.slot.val
  · refine Or.inl ⟨outside, q.eq_of_lengths ?_ hl.symm⟩
    rw [hn, hm, p.skip, p.skip]
    split_ifs <;> omega
  have lo : x.val ≤ p.slot.val := by omega
  have hi : p.slot.val < y.val := by omega
  have hq : q.IsProd := by
    refine ⟨?_, hl⟩
    rw [hm, hn, p.skip, p.skip, if_neg (not_le.mpr hi), if_pos lo]
    omega
  refine Or.inr ⟨q, hq, ?_⟩
  -- The two adjacent retained indices of the local product straddle the
  -- very same missing breakpoint as the two global indices.
  let s := (q.productPosition hq).slot
  let j : Fin (b.m+1) := ⟨x.val + s.val, by omega⟩
  let k : Fin (b.m+1) := ⟨x.val + (s.val+1), by omega⟩
  have left := hv s.castSucc j rfl
  have right := hv s.succ k rfl
  change (e.ιa j).val = (e.ιa x).val + (q.ιa s.castSucc).val at left
  change (e.ιa k).val = (e.ιa x).val + (q.ιa s.succ).val at right
  rw [p.skip, (q.productPosition hq).skip] at left right
  change x.val + s.val = p.slot.val
  simp only [Fin.coe_castSucc, Fin.val_succ, j, k, s] at left right
  split_ifs at left right <;> omega

end ImplicitAtlas.Full.FA.FlowFactors.Coarsens
end
