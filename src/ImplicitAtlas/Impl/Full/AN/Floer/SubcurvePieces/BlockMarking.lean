import ImplicitAtlas.Specs.Full.AN.Floer.SubcurvePieces

/-! Pardon, Def. 10.3.2 (iii)–(v), Appendix C.1.3–C.1.4. The two ends of a block of
components give two different classes of the glued source, and a smooth extra mark
never meets a block end. Only these separation lemmas are proved: no general position,
no distinctness of marks with different `β`, no shrinking, stability or gluing
existence is used or asserted. -/

noncomputable section
namespace ImplicitAtlas.Full.AN
open FloerMorse GluingParams CylinderVariation

namespace FloerMorseDeformation
variable {n k : ℕ} {T : FloerCylinderTree k} {p : FloerMorsePath n k}
  (D : FloerCylinderDeformation T p) (α : GluingParams T.nBubble k)
  {Orbit : Fin (n+1) → Type} {γ : ∀ i : Fin (k+1), Orbit (p.vertex i)}
  {st : FloerStratum n Orbit} (F : FloerMorseDeformation Orbit p γ st)

/-! ### Marked ends of a piece -/

/-- `D.away`: a marked end of a main branch lies in no bubble disk. -/
theorem negPoint_not_mem_bubbleDisk (i : Fin k) (e : Fin T.nBubble × Fin 2) :
    T.negPoint i ∉ bubbleDisk T D.bubbleEnd e := by
  apply D.away e i
  simp [mainEnd]

theorem posPoint_not_mem_bubbleDisk (i : Fin k) (e : Fin T.nBubble × Fin 2) :
    T.posPoint i ∉ bubbleDisk T D.bubbleEnd e := by
  apply D.away e i
  simp [mainEnd]

/-- The retained domain of the main branch is punctured at both marked ends. -/
theorem negPoint_not_retained (i : Fin k) :
    ¬ (T.negPoint i).2 ∈ T.retainedDomain D.bubbleEnd D.N α (T.negPoint i).1 := by
  intro h
  have h1 : T.negEnd i ∈
      cylinderDomain T.main T.negEnd T.posEnd (T.pieceOf (T.main i)) (T.main i) := h.1.2
  rw [T.main_piece] at h1
  exact ((T.mem_cylinderDomain_iff i (T.main i) (T.main_piece i) (T.negEnd i)).mp h1).2
    (Set.mem_insert _ _)

theorem posPoint_not_retained (i : Fin k) :
    ¬ (T.posPoint i).2 ∈ T.retainedDomain D.bubbleEnd D.N α (T.posPoint i).1 := by
  intro h
  have h1 : T.posEnd i ∈
      cylinderDomain T.main T.negEnd T.posEnd (T.pieceOf (T.main i)) (T.main i) := h.1.2
  rw [T.main_piece] at h1
  exact ((T.mem_cylinderDomain_iff i (T.main i) (T.main_piece i) (T.posEnd i)).mp h1).2
    (Set.mem_insert_of_mem _ (Set.mem_singleton _))

/-- The negative end of a piece is never the positive end of a piece. -/
theorem negPoint_ne_posPoint (i j : Fin k) : T.negPoint i ≠ T.posPoint j := by
  intro he
  have hfst : T.main i = T.main j := congrArg Prod.fst he
  have hij : i = j := T.main_injective hfst
  rw [← hij] at he
  exact T.negEnd_ne_posEnd i (congrArg Prod.snd he)

/-- A smooth point is not a marked end (`IsSmoothPoint` removes the two ends). -/
theorem smooth_ne_negPoint {q : T.Preimage} (hq : T.IsSmoothPoint q) (i : Fin k) :
    q ≠ T.negPoint i := by
  intro he
  obtain ⟨h1, _⟩ := hq
  have hp : T.pieceOf (T.negPoint i).1 = i := T.main_piece i
  rw [he, hp] at h1
  exact h1.2 (Set.mem_insert _ _)

theorem smooth_ne_posPoint {q : T.Preimage} (hq : T.IsSmoothPoint q) (i : Fin k) :
    q ≠ T.posPoint i := by
  intro he
  obtain ⟨h1, _⟩ := hq
  have hp : T.pieceOf (T.posPoint i).1 = i := T.main_piece i
  rw [he, hp] at h1
  exact h1.2 (Set.mem_insert_of_mem _ (Set.mem_singleton _))

/-! ### The two ends of a block -/

theorem blockEnd_zero (r : Fin st.blocks) : F.blockEnd T r 0 = T.negPoint (F.firstPiece r) := by
  unfold blockEnd
  exact if_pos rfl

theorem blockEnd_one (r : Fin st.blocks) : F.blockEnd T r 1 = T.posPoint (F.lastPiece r) := by
  unfold blockEnd
  exact if_neg (by decide)

theorem firstPiece_le_lastPiece (r : Fin st.blocks) : F.firstPiece r ≤ F.lastPiece r := by
  have h := F.cut_lt r
  show (F.fit.cut r.castSucc).val ≤ (F.fit.cut r.succ).val - 1
  omega

theorem leftCopy_lt_rightCopy (j : Fin (k - 1)) : leftCopy j < rightCopy j := by
  show (j.val : ℕ) < j.val + 1
  omega

/-- A block end lies in no bubble disk and is not retained. -/
theorem blockEnd_not_mem_bubbleDisk (r : Fin st.blocks) (s : Fin 2)
    (e : Fin T.nBubble × Fin 2) : F.blockEnd T r s ∉ bubbleDisk T D.bubbleEnd e := by
  unfold blockEnd
  split
  · exact negPoint_not_mem_bubbleDisk D _ e
  · exact posPoint_not_mem_bubbleDisk D _ e

theorem blockEnd_not_retained (r : Fin st.blocks) (s : Fin 2) :
    ¬ (F.blockEnd T r s).2 ∈ T.retainedDomain D.bubbleEnd D.N α (F.blockEnd T r s).1 := by
  unfold blockEnd
  split
  · exact negPoint_not_retained D α _
  · exact posPoint_not_retained D α _

theorem blockEnd_eq (r : Fin st.blocks) (s : Fin 2) :
    ∃ i, F.blockEnd T r s = T.negPoint i ∨ F.blockEnd T r s = T.posPoint i := by
  unfold blockEnd
  split
  · exact ⟨_, Or.inl rfl⟩
  · exact ⟨_, Or.inr rfl⟩

/-- A smooth point is not a block end. -/
theorem blockEnd_ne_smooth (r : Fin st.blocks) (s : Fin 2) {q : T.Preimage}
    (hq : T.IsSmoothPoint q) : q ≠ F.blockEnd T r s := by
  intro he
  obtain ⟨i, hi⟩ := blockEnd_eq F r s
  rcases hi with hi | hi
  · exact smooth_ne_negPoint hq i (he.trans hi)
  · exact smooth_ne_posPoint hq i (he.trans hi)

/-! ### Pairings avoid the block ends -/

/-- A bubble pairing with one end of a block would put that end in a bubble disk
(`hb.inside`), which `D.away` forbids. -/
theorem bubblePartner_not_end (hb : D.BubbleMatching α) {x y : T.Preimage} (i : Fin k)
    (hx : x = T.negPoint i ∨ x = T.posPoint i) : ¬ D.BubblePartner α x y := by
  intro hp
  obtain ⟨e, he⟩ := hb.inside hp
  rcases hx with hx | hx <;> rw [hx] at he
  · exact negPoint_not_mem_bubbleDisk D i e he
  · exact posPoint_not_mem_bubbleDisk D i e he

/-- No main pairing joins a smooth point to a block end: at zero the smooth point would
be a marked end of a piece; at nonzero the block end would be retained. -/
theorem mainPartner_not_end {q x : T.Preimage} (hq : T.IsSmoothPoint q) (i : Fin k)
    (hx : x = T.negPoint i ∨ x = T.posPoint i) : ¬ D.MainPartner α q x := by
  intro hp
  rcases hp with hp | hp
  · rcases hp with ⟨j, h0, hqj, hxj⟩ | ⟨j, h1, h2, hqr, hxr, hp', hg⟩
    · exact smooth_ne_posPoint hq _ hqj
    · rcases hx with hx | hx <;> rw [hx] at hxr
      · exact negPoint_not_retained D α i hxr
      · exact posPoint_not_retained D α i hxr
  · rcases hp with ⟨j, h0, hxj, hqj⟩ | ⟨j, h1, h2, hxr, hqr, hp', hg⟩
    · exact smooth_ne_negPoint hq _ hqj
    · rcases hx with hx | hx <;> rw [hx] at hxr
      · exact negPoint_not_retained D α i hxr
      · exact posPoint_not_retained D α i hxr

/-- The two ends of a block never form a main pair: at zero the left end would be the
positive end of a piece, or the neck would run backwards across the block (the block
satisfies `firstPiece ≤ lastPiece` while `leftCopy j < rightCopy j`); at nonzero the
ends would be retained. -/
theorem mainPartner_not_blockEnds (r : Fin st.blocks) :
    ¬ D.MainPartner α (F.blockEnd T r 0) (F.blockEnd T r 1) := by
  intro hp
  rw [F.blockEnd_zero, F.blockEnd_one] at hp
  rcases hp with hp | hp
  · rcases hp with ⟨j, h0, hx, hz⟩ | ⟨j, h1, h2, hxr, hzr, hp', hg⟩
    · exact negPoint_ne_posPoint (F.firstPiece r) _ hx
    · exact negPoint_not_retained D α (F.firstPiece r) hxr
  · rcases hp with ⟨j, h0, hx, hz⟩ | ⟨j, h1, h2, hxr, _, hp', hg⟩
    · have hb : F.lastPiece r = leftCopy j :=
        T.main_injective (congrArg Prod.fst hx : T.main (F.lastPiece r) = T.main (leftCopy j))
      have ha : F.firstPiece r = rightCopy j :=
        T.main_injective (congrArg Prod.fst hz : T.main (F.firstPiece r) = T.main (rightCopy j))
      have hval := firstPiece_le_lastPiece F r
      rw [ha, hb] at hval
      exact (not_le_of_gt (leftCopy_lt_rightCopy j)) hval
    · exact posPoint_not_retained D α (F.lastPiece r) hxr

/-- The two ends of a block are different classes of the glued source (C.1.3). -/
theorem blockEndClass_zero_ne_one (ha : α.main ∈ F.breakParams) (hb : D.BubbleMatching α)
    (hf : D.GluingFibres α) (r : Fin st.blocks) :
    F.blockEndClass D α ha r 0 ≠ F.blockEndClass D α ha r 1 := by
  intro h
  unfold blockEndClass at h
  obtain he | hp := (hf.eq_iff _ _).mp h
  · have he' : F.blockEnd T r 0 = F.blockEnd T r 1 := he
    rw [F.blockEnd_zero, F.blockEnd_one] at he'
    rcases lt_or_ge (F.firstPiece r) (F.lastPiece r) with hlt | hge
    · have hfst : T.main (F.firstPiece r) = T.main (F.lastPiece r) := congrArg Prod.fst he'
      exact (ne_of_lt hlt) (T.main_injective hfst)
    · have heq : F.firstPiece r = F.lastPiece r :=
        le_antisymm (firstPiece_le_lastPiece F r) hge
      have hsnd : T.negEnd (F.firstPiece r) = T.posEnd (F.lastPiece r) := congrArg Prod.snd he'
      have hne := T.negEnd_ne_posEnd (F.firstPiece r)
      rw [heq] at hne hsnd
      exact hne hsnd
  · obtain hb' | hm' := (D.partner_iff α _ _).mp hp
    · have hb'' : D.BubblePartner α (F.blockEnd T r 0) (F.blockEnd T r 1) := hb'
      rw [F.blockEnd_zero, F.blockEnd_one] at hb''
      exact bubblePartner_not_end D α hb (F.firstPiece r) (Or.inl rfl) hb''
    · exact mainPartner_not_blockEnds D α F r hm'

/-- Def. 10.3.2 (iii): the block end classes are indexed by `Fin 2`. -/
theorem blockEndClass_injective (ha : α.main ∈ F.breakParams) (hb : D.BubbleMatching α)
    (hf : D.GluingFibres α) (r : Fin st.blocks) :
    Function.Injective (F.blockEndClass D α ha r) := by
  intro s s' h
  fin_cases s <;> fin_cases s'
  · rfl
  · exact (blockEndClass_zero_ne_one D α F ha hb hf r h).elim
  · exact (blockEndClass_zero_ne_one D α F ha hb hf r h.symm).elim
  · rfl

/-- Def. 10.3.2 (iv)–(v), C.1.4: a smooth extra mark avoids every block end. -/
theorem smooth_ne_blockEndClass (ha : α.main ∈ F.breakParams) (hb : D.BubbleMatching α)
    (hf : D.GluingFibres α) (r : Fin st.blocks) (s : Fin 2) (q : T.Preimage)
    (hk : D.Kept α q) (hq : T.IsSmoothPoint q) :
    Quotient.mk (D.sourceSetoid α) ⟨q, hk⟩ ≠ F.blockEndClass D α ha r s := by
  intro h
  unfold blockEndClass at h
  obtain he | hp := (hf.eq_iff _ _).mp h
  · exact blockEnd_ne_smooth F r s hq he
  · obtain hb' | hm' := (D.partner_iff α _ _).mp hp
    · have hb'' : D.BubblePartner α (F.blockEnd T r s) q := Or.symm hb'
      obtain ⟨e, he⟩ := hb.inside hb''
      exact blockEnd_not_mem_bubbleDisk D F r s e he
    · obtain ⟨i, hi⟩ := blockEnd_eq F r s
      exact mainPartner_not_end D α hq i hi hm'

end FloerMorseDeformation
end ImplicitAtlas.Full.AN
