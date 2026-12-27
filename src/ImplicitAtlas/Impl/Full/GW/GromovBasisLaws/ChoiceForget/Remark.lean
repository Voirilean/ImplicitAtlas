import ImplicitAtlas.Impl.Full.DM.UniversalProjection.Surjectivity.SmoothPoint

/-!
# Index bookkeeping for adding, forgetting and replacing marks (Pardon §§9.1–9.2)

Every identity here is an equality of marked curves on one and the same nodal curve, so it
comes down to a computation of the marking as a function on `Fin`.
-/

noncomputable section
open scoped Manifold ContDiff Topology

open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.DM.Impl.UniversalProjection.SmoothPoint

namespace ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.ChoiceForget.Remark

variable {g n r : ℕ}

/-- Permute the first `r` of the last `r + 1` labels by `σ`, keeping the very last one. -/
def permSnoc (r : ℕ) (σ : Equiv.Perm (Fin r)) : Equiv.Perm (Fin (r+1)) :=
  finSumFinEquiv.permCongr (Equiv.sumCongr σ (Equiv.refl (Fin 1)))

@[simp] theorem permSnoc_castSucc (σ : Equiv.Perm (Fin r)) (j : Fin r) :
    permSnoc r σ j.castSucc = (σ j).castSucc := by
  change finSumFinEquiv (Equiv.sumCongr σ (Equiv.refl (Fin 1))
    (finSumFinEquiv.symm (Fin.castAdd 1 j))) = Fin.castAdd 1 (σ j)
  rw [finSumFinEquiv_symm_apply_castAdd]
  rfl

@[simp] theorem permSnoc_last (σ : Equiv.Perm (Fin r)) :
    permSnoc r σ (Fin.last r) = Fin.last r := by
  change finSumFinEquiv (Equiv.sumCongr σ (Equiv.refl (Fin 1))
    (finSumFinEquiv.symm (Fin.natAdd r (0 : Fin 1)))) = Fin.natAdd r (0 : Fin 1)
  rw [finSumFinEquiv_symm_apply_natAdd]
  rfl

theorem permSnoc_symm_castSucc (σ : Equiv.Perm (Fin r)) (j : Fin r) :
    (permSnoc r σ).symm j.castSucc = (σ.symm j).castSucc := by
  rw [Equiv.symm_apply_eq, permSnoc_castSucc, Equiv.apply_symm_apply]

theorem permSnoc_symm_last (σ : Equiv.Perm (Fin r)) :
    (permSnoc r σ).symm (Fin.last r) = Fin.last r := by
  rw [Equiv.symm_apply_eq, permSnoc_last]

/-- Two marked curves on the same nodal curve with the same marking are equal. -/
theorem markedCurve_ext {A B : MarkedCurve g n} (hc : A.curve = B.curve)
    (hm : HEq A.mark B.mark) : A = B := by
  cases A
  cases B
  cases hc
  cases hm
  rfl

/-- Replacing the last label by `w` amounts to appending `w` to the remaining labels. -/
theorem newLabels_one (B : MarkedCurve g (n+1)) (w : B.curve.C) :
    newLabels (n := n) (ℓ := 1) (r := 1) B ![w] =
      Fin.snoc (α := fun _ => B.curve.C) (dropAux (n := n) (r := 1) B).mark w := by
  funext i
  induction i using Fin.lastCases with
  | last =>
    rw [Fin.snoc_last]
    change Sum.elim (dropAux (n := n) (r := 1) B).mark ![w]
      (finSumFinEquiv.symm (Fin.natAdd n (0 : Fin 1))) = w
    rw [finSumFinEquiv_symm_apply_natAdd]
    rfl
  | cast a =>
    rw [Fin.snoc_castSucc]
    change Sum.elim (dropAux (n := n) (r := 1) B).mark ![w]
      (finSumFinEquiv.symm (Fin.castAdd 1 a)) = (dropAux (n := n) (r := 1) B).mark a
    rw [finSumFinEquiv_symm_apply_castAdd]
    rfl

/-- The replacement is legal as soon as the new point is smooth and differs from the marks
which are kept; it may be the point which carried the replaced label. -/
theorem remarkLegal_of_not_mem_dropAux (B : MarkedCurve g (n+1)) (w : B.curve.C)
    (hw : w ∉ B.curve.nodes) (hm : w ∉ Set.range (dropAux (n := n) (r := 1) B).mark) :
    legalMarks B.curve.ν (newLabels (n := n) (ℓ := 1) (r := 1) B ![w]) := by
  rw [newLabels_one]
  refine ⟨snoc_injective_of_not_mem (dropAux (n := n) (r := 1) B).legal.1 hm, fun i => ?_⟩
  induction i using Fin.lastCases with
  | last =>
    rw [Fin.snoc_last]
    exact hw
  | cast a =>
    rw [Fin.snoc_castSucc]
    exact (dropAux (n := n) (r := 1) B).legal.2 a

/-- Replacing the last mark by a smooth unmarked point is legal. -/
theorem remarkLegal (B : MarkedCurve g (n+1)) (w : B.curve.C) (hw : w ∉ B.curve.nodes)
    (hm : w ∉ Set.range B.mark) :
    legalMarks B.curve.ν (newLabels (n := n) (ℓ := 1) (r := 1) B ![w]) :=
  remarkLegal_of_not_mem_dropAux B w hw (fun ⟨a, ha⟩ => hm ⟨Fin.castAdd 1 a, ha⟩)

theorem dropAux_addMark (Γ : StableMarked g n) (x : Γ.val.curve.C) (hx : x ∉ Γ.val.curve.nodes)
    (hxm : x ∉ Set.range Γ.val.mark) :
    dropAux (n := n) (r := 1) (addMark Γ x hx hxm) = Γ.val := by
  refine markedCurve_ext rfl (heq_of_eq (funext fun i => ?_))
  change Fin.snoc (α := fun _ => Γ.val.curve.C) Γ.val.mark x i.castSucc = Γ.val.mark i
  rw [Fin.snoc_castSucc]

theorem addMark_mark_last (Γ : StableMarked g n) (x : Γ.val.curve.C) (hx : x ∉ Γ.val.curve.nodes)
    (hxm : x ∉ Set.range Γ.val.mark) :
    (addMark Γ x hx hxm).mark (Fin.last n) = x :=
  Fin.snoc_last (α := fun _ => Γ.val.curve.C) x Γ.val.mark

/-- Swapping the last two marks of `addMark B w` and forgetting the last one replaces the
last mark of `B` by `w`. -/
theorem dropAux_reindex_swap_addMark (B : StableMarked g (n+1)) (w : B.val.curve.C)
    (hw : w ∉ B.val.curve.nodes) (hwm : w ∉ Set.range B.val.mark) :
    dropAux (n := n+1) (r := 1)
        (reindex (n := n) (r := 2) (addMark B w hw hwm) (Equiv.swap 0 1)) =
      remarkCurve (n := n) (ℓ := 1) (r := 1) B.val ![w] (remarkLegal B.val w hw hwm) := by
  refine markedCurve_ext rfl (heq_of_eq (funext fun i => ?_))
  change Fin.snoc (α := fun _ => B.val.curve.C) B.val.mark w
      (auxIndex n (Equiv.swap (0 : Fin 2) 1) (Fin.castAdd 1 i)) =
    newLabels (n := n) (ℓ := 1) (r := 1) B.val ![w] i
  rw [newLabels_one]
  induction i using Fin.lastCases with
  | last =>
    have h : auxIndex n (Equiv.swap (0 : Fin 2) 1) (Fin.castAdd 1 (Fin.last n)) =
        Fin.last (n+1) := by
      change auxIndex n (Equiv.swap (0 : Fin 2) 1)
        (finSumFinEquiv (Sum.inr (0 : Fin 2) : Fin n ⊕ Fin 2)) = _
      rw [auxIndex_apply]
      rfl
    rw [h, Fin.snoc_last, Fin.snoc_last]
  | cast a =>
    have h : auxIndex n (Equiv.swap (0 : Fin 2) 1) (Fin.castAdd 1 a.castSucc) =
        a.castSucc.castSucc := by
      change auxIndex n (Equiv.swap (0 : Fin 2) 1)
        (finSumFinEquiv (Sum.inl a : Fin n ⊕ Fin 2)) = _
      rw [auxIndex_apply]
      rfl
    rw [h, Fin.snoc_castSucc, Fin.snoc_castSucc]
    rfl

theorem dropAux_remarkCurve (B : MarkedCurve g (n+1)) (w : B.curve.C)
    (hy : legalMarks B.curve.ν (newLabels (n := n) (ℓ := 1) (r := 1) B ![w])) :
    dropAux (n := n) (r := 1) (remarkCurve (n := n) (ℓ := 1) (r := 1) B ![w] hy) =
      dropAux (n := n) (r := 1) B := by
  refine markedCurve_ext rfl (heq_of_eq (funext fun i => ?_))
  change newLabels (n := n) (ℓ := 1) (r := 1) B ![w] i.castSucc =
    (dropAux (n := n) (r := 1) B).mark i
  rw [newLabels_one, Fin.snoc_castSucc]

theorem remarkCurve_mark_last (B : MarkedCurve g (n+1)) (w : B.curve.C)
    (hy : legalMarks B.curve.ν (newLabels (n := n) (ℓ := 1) (r := 1) B ![w])) :
    (remarkCurve (n := n) (ℓ := 1) (r := 1) B ![w] hy).mark (Fin.last n) = w := by
  change newLabels (n := n) (ℓ := 1) (r := 1) B ![w] (Fin.last n) = w
  rw [newLabels_one, Fin.snoc_last]

theorem remarkCurve_eq_addMark (B : MarkedCurve g (n+1))
    (hs : IsStable (markedRelation g n) (dropAux (n := n) (r := 1) B))
    (x : B.curve.C) (hx : x ∉ B.curve.nodes)
    (hxm : x ∉ Set.range (dropAux (n := n) (r := 1) B).mark)
    (hy : legalMarks B.curve.ν (newLabels (n := n) (ℓ := 1) (r := 1) B ![x])) :
    remarkCurve (n := n) (ℓ := 1) (r := 1) B ![x] hy =
      addMark ⟨dropAux (n := n) (r := 1) B, hs⟩ x hx hxm :=
  markedCurve_ext rfl (heq_of_eq (newLabels_one B x))

/-- The relabelling `permSnoc r σ` restricts to `σ` on all labels but the last one. -/
theorem auxIndex_permSnoc_castSucc (σ : Equiv.Perm (Fin r)) (k : Fin (n+r)) :
    auxIndex n (permSnoc r σ) k.castSucc = (auxIndex n σ k).castSucc := by
  obtain ⟨z, rfl⟩ := (finSumFinEquiv (m := n) (n := r)).surjective k
  rw [auxIndex_apply]
  cases z with
  | inl a =>
    change auxIndex n (permSnoc r σ)
      (finSumFinEquiv (Sum.inl a : Fin n ⊕ Fin (r+1))) = _
    rw [auxIndex_apply]
    rfl
  | inr b =>
    change auxIndex n (permSnoc r σ)
      (finSumFinEquiv (Sum.inr b.castSucc : Fin n ⊕ Fin (r+1))) =
        (finSumFinEquiv (Sum.inr (σ.symm b) : Fin n ⊕ Fin r)).castSucc
    rw [auxIndex_apply]
    change finSumFinEquiv (Sum.inr ((permSnoc r σ).symm b.castSucc) : Fin n ⊕ Fin (r+1)) = _
    rw [permSnoc_symm_castSucc]
    rfl

theorem auxIndex_permSnoc_last (σ : Equiv.Perm (Fin r)) :
    auxIndex n (permSnoc r σ) (Fin.last (n+r)) = Fin.last (n+r) := by
  change auxIndex n (permSnoc r σ)
    (finSumFinEquiv (Sum.inr (Fin.last r) : Fin n ⊕ Fin (r+1))) =
      finSumFinEquiv (Sum.inr (Fin.last r) : Fin n ⊕ Fin (r+1))
  rw [auxIndex_apply]
  change finSumFinEquiv (Sum.inr ((permSnoc r σ).symm (Fin.last r)) : Fin n ⊕ Fin (r+1)) = _
  rw [permSnoc_symm_last]

theorem dropAux_reindex_permSnoc_addMark (q : StableMarked g (n+r)) (w : q.val.curve.C)
    (hw : w ∉ q.val.curve.nodes) (hwm : w ∉ Set.range q.val.mark) (σ : Equiv.Perm (Fin r)) :
    dropAux (n := n+r) (r := 1)
        (reindexStable (n := n) (r := r+1)
          ⟨addMark q w hw hwm, stable_addMark q w hw hwm⟩ (permSnoc r σ)).val =
      (reindexStable (n := n) (r := r) q σ).val := by
  refine markedCurve_ext rfl (heq_of_eq (funext fun k => ?_))
  change Fin.snoc (α := fun _ => q.val.curve.C) q.val.mark w
      (auxIndex n (permSnoc r σ) k.castSucc) = q.val.mark (auxIndex n σ k)
  rw [auxIndex_permSnoc_castSucc]
  exact Fin.snoc_castSucc (α := fun _ => q.val.curve.C) w q.val.mark _

theorem reindex_permSnoc_addMark_mark_last (q : StableMarked g (n+r)) (w : q.val.curve.C)
    (hw : w ∉ q.val.curve.nodes) (hwm : w ∉ Set.range q.val.mark) (σ : Equiv.Perm (Fin r)) :
    (reindexStable (n := n) (r := r+1)
        ⟨addMark q w hw hwm, stable_addMark q w hw hwm⟩ (permSnoc r σ)).val.mark
      (Fin.last (n+r)) = w := by
  change Fin.snoc (α := fun _ => q.val.curve.C) q.val.mark w
    (auxIndex n (permSnoc r σ) (Fin.last (n+r))) = w
  rw [auxIndex_permSnoc_last]
  exact Fin.snoc_last (α := fun _ => q.val.curve.C) w q.val.mark

/-- The bookkeeping identities used for forgetting the last mark on the universal curve. -/
def Statement : Prop :=
  -- adding a mark and forgetting it again
  (∀ (g n : ℕ) (Γ : StableMarked g n) (x : Γ.val.curve.C) (hx : x ∉ Γ.val.curve.nodes)
      (hxm : x ∉ Set.range Γ.val.mark),
    dropAux (n := n) (r := 1) (addMark Γ x hx hxm) = Γ.val ∧
      (addMark Γ x hx hxm).mark (Fin.last n) = x) ∧
  -- swapping the last two marks before forgetting replaces the old last mark
  (∀ (g n : ℕ) (B : StableMarked g (n+1)) (w : B.val.curve.C) (hw : w ∉ B.val.curve.nodes)
      (hwm : w ∉ Set.range B.val.mark),
    dropAux (n := n+1) (r := 1)
        (reindex (n := n) (r := 2) (addMark B w hw hwm) (Equiv.swap 0 1)) =
      remarkCurve (n := n) (ℓ := 1) (r := 1) B.val ![w] (remarkLegal B.val w hw hwm)) ∧
  -- the replaced mark is the last one
  (∀ (g n : ℕ) (B : MarkedCurve g (n+1)) (w : B.curve.C)
      (hy : legalMarks B.curve.ν (newLabels (n := n) (ℓ := 1) (r := 1) B ![w])),
    dropAux (n := n) (r := 1) (remarkCurve (n := n) (ℓ := 1) (r := 1) B ![w] hy) =
        dropAux (n := n) (r := 1) B ∧
      (remarkCurve (n := n) (ℓ := 1) (r := 1) B ![w] hy).mark (Fin.last n) = w) ∧
  -- if the curve stays stable without its last mark, replacing that mark is adding one
  (∀ (g n : ℕ) (B : MarkedCurve g (n+1))
      (hs : IsStable (markedRelation g n) (dropAux (n := n) (r := 1) B))
      (x : B.curve.C) (hx : x ∉ B.curve.nodes)
      (hxm : x ∉ Set.range (dropAux (n := n) (r := 1) B).mark)
      (hy : legalMarks B.curve.ν (newLabels (n := n) (ℓ := 1) (r := 1) B ![x])),
    remarkCurve (n := n) (ℓ := 1) (r := 1) B ![x] hy =
      addMark ⟨dropAux (n := n) (r := 1) B, hs⟩ x hx hxm) ∧
  -- reordering the auxiliary labels commutes with adding and forgetting a mark
  (∀ (g n r : ℕ) (q : StableMarked g (n+r)) (w : q.val.curve.C) (hw : w ∉ q.val.curve.nodes)
      (hwm : w ∉ Set.range q.val.mark) (σ : Equiv.Perm (Fin r)),
    dropAux (n := n+r) (r := 1)
        (reindexStable (n := n) (r := r+1)
          ⟨addMark q w hw hwm, stable_addMark q w hw hwm⟩ (permSnoc r σ)).val =
        (reindexStable (n := n) (r := r) q σ).val ∧
      (reindexStable (n := n) (r := r+1)
          ⟨addMark q w hw hwm, stable_addMark q w hw hwm⟩ (permSnoc r σ)).val.mark
        (Fin.last (n+r)) = w)

theorem proved : Statement :=
  ⟨fun _ _ Γ x hx hxm => ⟨dropAux_addMark Γ x hx hxm, addMark_mark_last Γ x hx hxm⟩,
    fun _ _ B w hw hwm => dropAux_reindex_swap_addMark B w hw hwm,
    fun _ _ B w hy => ⟨dropAux_remarkCurve B w hy, remarkCurve_mark_last B w hy⟩,
    fun _ _ B hs x hx hxm hy => remarkCurve_eq_addMark B hs x hx hxm hy,
    fun _ _ _ q w hw hwm σ => ⟨dropAux_reindex_permSnoc_addMark q w hw hwm σ,
      reindex_permSnoc_addMark_mark_last q w hw hwm σ⟩⟩

end ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.ChoiceForget.Remark
