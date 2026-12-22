import ImplicitAtlas.Specs.Full.AN.Floer.SubcurvePieces

/-! Pardon C.1.3, (C.1.2). A bubble neck pairs two disjoint half-cylinder
charts. At a zero parameter only the two original node lifts are paired. -/

namespace ImplicitAtlas.Full.AN.FloerCylinderDeformation
open GluingParams CylinderVariation

variable {n k : ℕ} {T : FloerCylinderTree k} {p : FloerMorsePath n k}
    (D : FloerCylinderDeformation T p) (α : GluingParams T.nBubble k)

private theorem invCoord_mem_disk {q : Cylinder} (h : 0 ≤ q.2) :
    q.coord⁻¹ ∈ Metric.closedBall (0 : ℂ) 1 := by
  rw [Metric.mem_closedBall, dist_zero_right, norm_inv, Cylinder.norm_coord,
    ← Real.exp_neg, Real.exp_le_one_iff]
  exact neg_nonpos.mpr h

/-- The extension away from the half-cylinder has no injectivity requirement. -/
theorem bubbleEnd_injOn (r : Fin T.nBubble) (i : Fin 2) :
    Set.InjOn (D.bubbleEnd r i) {q : Cylinder | 0 ≤ q.2} := by
  obtain ⟨f, hf, _, _, _, h⟩ := D.disk r i
  intro q hq u hu he
  rw [h q hq, h u hu] at he
  exact Cylinder.coord_injective (inv_injective
    (f.injOn (hf (invCoord_mem_disk hq)) (hf (invCoord_mem_disk hu)) he))

private def oppositeSide (i : Fin 2) : Fin 2 := if i = 0 then 1 else 0

/-- Use the coordinate of the first entry, regardless of which side it is on. -/
private def fromBubbleSide (e : Fin T.nBubble × Fin 2) (x y : T.Preimage) : Prop :=
  (α.bubble e.1 = 0 ∧ x = T.bubbleNode e.1 e.2 ∧
    y = T.bubbleNode e.1 (oppositeSide e.2)) ∨
  (∃ q ∈ bubbleTruncated (α.bubble e.1),
    x = ((T.bubbleNode e.1 e.2).1, D.bubbleEnd e.1 e.2 q) ∧
    y = ((T.bubbleNode e.1 (oppositeSide e.2)).1,
      D.bubbleEnd e.1 (oppositeSide e.2) (bubbleGlue (α.bubble e.1) q)))

private theorem bubblePartner_side {x y : T.Preimage} (h : D.BubblePartner α x y) :
    ∃ e, D.fromBubbleSide α e x y := by
  rcases h with (⟨r, h0, hx, hy⟩ | ⟨r, q, hq, hx, hy⟩) |
      (⟨r, h0, hy, hx⟩ | ⟨r, q, hq, hy, hx⟩)
  · exact ⟨(r, 0), Or.inl ⟨h0, hx, hy⟩⟩
  · exact ⟨(r, 0), Or.inr ⟨q, hq, hx, hy⟩⟩
  · exact ⟨(r, 1), Or.inl ⟨h0, hx, hy⟩⟩
  · refine ⟨(r, 1), Or.inr ⟨_, bubbleGlue_mem_bubbleTruncated hq, hx, ?_⟩⟩
    change y = ((T.bubbleNode r 0).1,
      D.bubbleEnd r 0 (bubbleGlue (α.bubble r) (bubbleGlue (α.bubble r) q)))
    rw [bubbleGlue_involutive (α.bubble r) q]
    exact hy

private theorem side_mem_disk {e : Fin T.nBubble × Fin 2} {x y : T.Preimage}
    (h : D.fromBubbleSide α e x y) : x ∈ bubbleDisk T D.bubbleEnd e := by
  rcases h with ⟨_, rfl, _⟩ | ⟨q, hq, rfl, _⟩
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ ⟨q, hq.2.1, rfl⟩

private theorem side_unique {e : Fin T.nBubble × Fin 2} {x y z : T.Preimage}
    (h : D.fromBubbleSide α e x y) (g : D.fromBubbleSide α e x z) : y = z := by
  rcases h with ⟨ha, _, hy⟩ | ⟨q, hq, hx, hy⟩ <;>
    rcases g with ⟨hb, _, hz⟩ | ⟨u, hu, hx', hz⟩
  · exact hy.trans hz.symm
  · exact (hu.1 ha).elim
  · exact (hq.1 hb).elim
  · have eq : q = u := D.bubbleEnd_injOn e.1 e.2 hq.2.1 hu.2.1
      (congrArg Prod.snd (hx.symm.trans hx'))
    subst u
    exact hy.trans hz.symm

/-- In the small-parameter regime of C.1.3, the oriented and reversed
bubble identifications form a partial matching. The interval bounds needed
here are already part of membership in the truncated end. -/
theorem bubbleMatching (_hs : D.Small α) : D.BubbleMatching α := by
  constructor
  · intro x y h
    obtain ⟨e, he⟩ := D.bubblePartner_side α h
    exact ⟨e, D.side_mem_disk α he⟩
  · intro x y z h g
    obtain ⟨e, he⟩ := D.bubblePartner_side α h
    obtain ⟨f, hf⟩ := D.bubblePartner_side α g
    have eq : e = f := by
      by_contra hne
      exact Set.disjoint_left.mp (D.disjoint hne)
        (D.side_mem_disk α he) (D.side_mem_disk α hf)
    subst f
    exact D.side_unique α he hf

end ImplicitAtlas.Full.AN.FloerCylinderDeformation
