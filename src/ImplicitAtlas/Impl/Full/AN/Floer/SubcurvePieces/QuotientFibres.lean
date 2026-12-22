import ImplicitAtlas.Impl.Full.AN.Floer.SubcurvePieces.BubbleMatching
import ImplicitAtlas.Impl.Full.AN.Floer.SubcurvePieces.MainMatching

/-! Pardon, Appendix C.1.3–4. Fibres of the map from retained representatives
to the glued source. Two representatives on a nonzero neck need not be a node. -/

namespace ImplicitAtlas.Full.AN.FloerCylinderDeformation
open FloerMorse GluingParams CylinderVariation

variable {n k : ℕ} {T : FloerCylinderTree k} {p : FloerMorsePath n k}
    (D : FloerCylinderDeformation T p) (α : GluingParams T.nBubble k)

/-- The closure of a partial matching adds only the diagonal. -/
theorem glued_eq_iff (hs : D.Small α) (x y : {q // D.Kept α q}) :
    Quotient.mk (D.sourceSetoid α) x = Quotient.mk (D.sourceSetoid α) y ↔
    x.val = y.val ∨ D.Partner α x.val y.val := by
  constructor
  · intro h
    have hrel : Relation.EqvGen
        (fun a b : {q // D.Kept α q} => D.Identification α a.val b.val) x y :=
      Quotient.exact h
    clear h
    induction hrel with
    | rel _ _ edge => exact Or.inr (Or.inl edge)
    | refl => exact Or.inl rfl
    | symm _ _ _ ih => exact ih.imp Eq.symm Or.symm
    | trans a b c _ _ hab hbc =>
      rcases hab with e | ab
      · rw [e]
        exact hbc
      rcases hbc with e | bc
      · rw [← e]
        exact Or.inr ab
      exact Or.inl (D.partner_unique α (D.bubbleMatching α hs) (D.mainMatching α hs)
        (Or.symm ab) bc)
  · rintro (e | h | h)
    · rw [Subtype.ext e]
    · apply Quotient.sound
      exact Relation.EqvGen.rel x y h
    · symm
      apply Quotient.sound
      exact Relation.EqvGen.rel y x h

theorem gluedFibre_of_partner (hs : D.Small α) (x y : {q // D.Kept α q})
    (h : D.Partner α x.val y.val) :
    gluedFibre D α (Quotient.mk (D.sourceSetoid α) x) = {x, y} := by
  ext z
  change Quotient.mk (D.sourceSetoid α) z = Quotient.mk (D.sourceSetoid α) x ↔ _
  rw [eq_comm, D.glued_eq_iff α hs, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (e | edge)
    · exact Or.inl (Subtype.ext e.symm)
    · exact Or.inr (Subtype.ext
        (D.partner_unique α (D.bubbleMatching α hs) (D.mainMatching α hs) edge h))
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr h

theorem gluedFibre_le_two (hs : D.Small α) (u : D.GluedCurve α) :
    (gluedFibre D α u).Finite ∧ (gluedFibre D α u).ncard ≤ 2 := by
  induction u using Quotient.inductionOn with
  | _ x =>
    by_cases h : ∃ y : {q // D.Kept α q}, D.Partner α x.val y.val
    · obtain ⟨y, hy⟩ := h
      rw [D.gluedFibre_of_partner α hs x y hy]
      refine ⟨(Set.finite_singleton y).insert x, ?_⟩
      simpa using (Set.ncard_insert_le x ({y} : Set {q // D.Kept α q}))
    · have he : gluedFibre D α (Quotient.mk (D.sourceSetoid α) x) = {x} := by
        ext y
        change Quotient.mk (D.sourceSetoid α) y = Quotient.mk (D.sourceSetoid α) x ↔ _
        rw [eq_comm, D.glued_eq_iff α hs, Set.mem_singleton_iff]
        exact ⟨fun h' => h'.elim (fun e => Subtype.ext e.symm)
          (fun e => (h ⟨y, e⟩).elim), fun e => Or.inl (congrArg Subtype.val e.symm)⟩
      rw [he]
      exact ⟨Set.finite_singleton x, by simp⟩

/-- A bubble preimage on a main component lies in the central strip. -/
private theorem central_node (r : Fin T.nBubble) (s : Fin 2) (i : Fin k)
    (hc : (T.bubbleNode r s).1 = T.main i) :
    |(T.cylinder i (T.bubbleNode r s).1 (T.bubbleNode r s).2).2| < D.N := by
  rw [hc]
  by_contra! h
  apply D.away (r, s) i _ (Or.inr (Or.inr h))
  rw [← hc]
  exact Set.mem_insert _ _

/-- Zero preserves the node in its own disk. Disjointness excludes all other
bubble cutoffs and the small-parameter bound excludes both main cutoffs. -/
theorem kept_bubbleNode (hs : D.Small α) (r : Fin T.nBubble)
    (hr : α.bubble r = 0) (s : Fin 2) : D.Kept α (T.bubbleNode r s) := by
  refine Or.inl ⟨⟨?_, ?_⟩, ?_⟩
  · intro e he hrem
    change (T.bubbleNode e.1 e.2).1 = (T.bubbleNode r s).1 at he
    have hne : (r, s) ≠ e := by
      rintro rfl
      exact hrem.1 hr
    apply Set.disjoint_left.mp (D.disjoint hne) (Set.mem_insert _ _)
    rcases hrem.2 with eq | ⟨q, hq, _, hq'⟩
    · exact Set.mem_insert_iff.mpr (Or.inl (Prod.ext he.symm eq))
    · exact Set.mem_insert_of_mem _ ⟨q, hq, Prod.ext he hq'⟩
  · apply (T.mem_cylinderDomain_iff _ _ rfl _).mpr
    refine ⟨rfl, ?_⟩
    rintro (h | h)
    · exact (T.ends_ne_bubbleNode _ r s).1 h.symm
    · exact (T.ends_ne_bubbleNode _ r s).2 (Eq.symm h)
  · intro i hi
    have hl := hs.2 i hi
    constructor
    · intro he
      have h := (abs_lt.mp (D.central_node r s _ he)).2
      linarith only [hl, h]
    · intro he
      have h := (abs_lt.mp (D.central_node r s _ he)).1
      linarith only [hl, h]

/-- C.1.3, including the persistent main and bubble nodes. -/
theorem gluingFibres (hs : D.Small α) : D.GluingFibres α := by
  refine ⟨D.glued_eq_iff α hs, D.gluedFibre_le_two α hs, ?_, ?_⟩
  · intro r hr
    refine ⟨D.kept_bubbleNode α hs r hr 0, D.kept_bubbleNode α hs r hr 1, ?_⟩
    apply D.gluedFibre_of_partner α hs
    exact Or.inl (Or.inl ⟨r, hr, rfl, rfl⟩)
  · intro j hj
    have hp : D.Kept α (T.posPoint (leftCopy j)) := by
      refine Or.inr (Or.inr ⟨_, rfl, ?_⟩)
      intro i hi
      have hv := congrArg Fin.val hi
      have e : i = j := Fin.ext hv
      exact e.symm ▸ hj
    have hn : D.Kept α (T.negPoint (rightCopy j)) := by
      refine Or.inr (Or.inl ⟨_, rfl, ?_⟩)
      intro i hi
      have e : i = j := Fin.ext (Nat.succ.inj (congrArg Fin.val hi))
      exact e.symm ▸ hj
    refine ⟨hp, hn, ?_⟩
    apply D.gluedFibre_of_partner α hs
    exact Or.inl (Or.inr (Or.inl ⟨j, hj, rfl, rfl⟩))

/-- Both endpoints really are distinct retained lifts of the persistent node. -/
theorem bubbleNode_fibre_ncard (hs : D.Small α) (r : Fin T.nBubble) (hr : α.bubble r = 0)
    (h : D.Kept α (T.bubbleNode r 0)) :
    (gluedFibre D α (Quotient.mk (D.sourceSetoid α) ⟨T.bubbleNode r 0, h⟩)).ncard = 2 := by
  obtain ⟨_, _, he⟩ := (D.gluingFibres α hs).node r hr
  rw [he, Set.ncard_pair]
  intro hxy
  have eq : (r, (0 : Fin 2)) = (r, (1 : Fin 2)) :=
    T.bubbleNode_injective (congrArg Subtype.val hxy)
  exact zero_ne_one (congrArg Prod.snd eq)

theorem mainNode_fibre_ncard (hs : D.Small α) (j : Fin (k - 1)) (hj : α.main j = 0)
    (h : D.Kept α (T.posPoint (leftCopy j))) :
    (gluedFibre D α (Quotient.mk (D.sourceSetoid α) ⟨T.posPoint (leftCopy j), h⟩)).ncard = 2 := by
  obtain ⟨_, _, he⟩ := (D.gluingFibres α hs).mainNode j hj
  rw [he, Set.ncard_pair]
  intro hxy
  have eq : T.main (leftCopy j) = T.main (rightCopy j) :=
    congrArg Prod.fst (congrArg Subtype.val hxy)
  exact Nat.ne_of_lt (Nat.lt_succ_self j.val) (congrArg Fin.val (T.main_injective eq))

end ImplicitAtlas.Full.AN.FloerCylinderDeformation
