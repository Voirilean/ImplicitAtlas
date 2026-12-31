import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajBasisT2.Present.Drop

/-!
# All rigid auxiliary marks of one centre give the same neighbourhoods

Two sets of rigid auxiliary marks of the same Floer domain are enlarged point by point until they
carry the same points of the glued curve. Adding and forgetting a point dominate in both
directions, and the two enlarged sets differ by a reordering, which acts continuously on the
universal curve.
-/

set_option linter.all false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

noncomputable section

open scoped Classical Manifold ContDiff Topology
open Filter Set
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM ImplicitAtlas.Full.HF
open ImplicitAtlas.Full.HF.TrajectoriesSplit
open ImplicitAtlas.Full.DM.Impl.UniversalProjection.SmoothPoint
open ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.ChoiceForget

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajBasisT2.Present.Ext

open Graph Marks Dom Drop

/-- The points of the glued curve carried by the added marks. -/
def marksSet {l r : ℕ} {T : AN.FloerCylinderTree l} (L : FloerAuxMarks T r) : Set T.Curve :=
  Set.range fun j => L.presentation.curve (L.y j)

theorem marksSet_transport {l r : ℕ} {T : AN.FloerCylinderTree l} (L : FloerAuxMarks T r)
    (P : FloerCurvePresentation T) : marksSet (transport L P) = marksSet L := by
  unfold marksSet
  refine congrArg Set.range (funext fun j => ?_)
  change P.curve ((presentationIso L.presentation P).hom (L.y j)) = L.presentation.curve (L.y j)
  have h := presentationIso_point L.presentation P (L.presentation.curve (L.y j))
  rw [L.presentation.curve.symm_apply_apply] at h
  rw [h, P.curve.apply_symm_apply]

theorem marksSet_addOne {l r : ℕ} {T : AN.FloerCylinderTree l} (L : FloerAuxMarks T r)
    (z : L.presentation.marked.curve.C) (hz : z ∉ L.presentation.marked.curve.nodes)
    (hzm : z ∉ Set.range L.markedCurve.val.mark) :
    marksSet (addOne L z hz hzm) = insert (L.presentation.curve z) (marksSet L) := by
  have hold : ∀ i : Fin r, (addOne L z hz hzm).presentation.curve
      ((addOne L z hz hzm).y i.castSucc) = L.presentation.curve (L.y i) := fun i => by
    change L.presentation.curve
      (Fin.snoc (α := fun _ => L.presentation.marked.curve.C) L.y z i.castSucc) = _
    rw [Fin.snoc_castSucc]
  have hnew : (addOne L z hz hzm).presentation.curve
      ((addOne L z hz hzm).y (Fin.last r)) = L.presentation.curve z := by
    change L.presentation.curve
      (Fin.snoc (α := fun _ => L.presentation.marked.curve.C) L.y z (Fin.last r)) = _
    rw [Fin.snoc_last]
  unfold marksSet
  ext a
  constructor
  · rintro ⟨j, rfl⟩
    induction j using Fin.lastCases with
    | last => exact Or.inl hnew
    | cast i => exact Or.inr ⟨i, (hold i).symm⟩
  · rintro (rfl | ⟨i, rfl⟩)
    · exact ⟨Fin.last r, hnew⟩
    · exact ⟨i.castSucc, hold i⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {n : ℕ}
  {σ : AN.FloerHamiltonianSimplex M.symp n} {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}

/-- Enlarge rigid marks by the first `m` points of a second set of marks. -/
theorem dom_extend (D : GraphMetric (GraphSpace X n)) (A : DM.CurveCharts)
    (h : Genus0DMData D.curves A) (hfib : GW.ContinuousFibres D.curves) {l r s : ℕ}
    (c : FloerTrajectory σ γm γp l) (L : FloerAuxMarks c.tree r) (hL : L.Rigid)
    (K : FloerAuxMarks c.tree s) (m : ℕ) (hm : m ≤ s) :
    ∃ (r' : ℕ) (L' : FloerAuxMarks c.tree r'), L'.Rigid ∧ Dom D c L L' ∧ Dom D c L' L ∧
      marksSet L' = marksSet L ∪ {a | ∃ j : Fin s, j.val < m ∧
        K.presentation.curve (K.y j) = a} := by
  induction m with
  | zero =>
    refine ⟨r, L, hL, Dom.refl D c L, Dom.refl D c L, ?_⟩
    have he : {a | ∃ j : Fin s, j.val < 0 ∧ K.presentation.curve (K.y j) = a} = ∅ :=
      Set.eq_empty_of_forall_not_mem fun a ⟨j, hj, _⟩ => Nat.not_lt_zero _ hj
    rw [he, Set.union_empty]
  | succ m ih =>
    obtain ⟨r', L', hL', h1, h2, hset⟩ := ih (by omega)
    have hms : m < s := by omega
    obtain ⟨a, ha⟩ : ∃ a, K.presentation.curve (K.y ⟨m, hms⟩) = a := ⟨_, rfl⟩
    have hstep : {a' | ∃ j : Fin s, j.val < m + 1 ∧ K.presentation.curve (K.y j) = a'} =
        insert a {a' | ∃ j : Fin s, j.val < m ∧ K.presentation.curve (K.y j) = a'} := by
      ext a'
      constructor
      · rintro ⟨j, hj, rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj' | hj'
        · exact Or.inr ⟨j, hj', rfl⟩
        · left
          have he : j = ⟨m, hms⟩ := Fin.ext hj'
          rw [he]
          exact ha
      · rintro (rfl | ⟨j, hj, rfl⟩)
        · exact ⟨⟨m, hms⟩, Nat.lt_succ_self m, ha⟩
        · exact ⟨j, Nat.lt_succ_of_lt hj, rfl⟩
    rcases Classical.em (a ∈ marksSet L') with ha' | ha'
    · refine ⟨r', L', hL', h1, h2, ?_⟩
      rw [hstep, Set.union_insert, ← hset, Set.insert_eq_of_mem ha']
    · obtain ⟨w, hw⟩ : ∃ w, L'.presentation.curve.symm a = w := ⟨_, rfl⟩
      have hcw : L'.presentation.curve w = a := by
        rw [← hw, L'.presentation.curve.apply_symm_apply]
      have hwK : (transport K L'.presentation).y ⟨m, hms⟩ = w := by
        change (presentationIso K.presentation L'.presentation).hom (K.y ⟨m, hms⟩) = w
        have h3 := presentationIso_point K.presentation L'.presentation a
        rw [← ha, K.presentation.curve.symm_apply_apply, ha] at h3
        rw [h3, hw]
      have hz : w ∉ L'.presentation.marked.curve.nodes := by
        rw [← hwK]
        exact marks_not_node (transport K L'.presentation) ⟨m, hms⟩
      have h0 : ∀ i : Fin 2, w ≠ L'.presentation.marked.mark i := fun i => by
        rw [← hwK]
        exact marks_ne_end (transport K L'.presentation) ⟨m, hms⟩ i
      have h4 : ∀ j, w ≠ L'.y j := fun j hj =>
        ha' ⟨j, by
          change L'.presentation.curve (L'.y j) = a
          rw [← hj, hcw]⟩
      have hzm := snoc_not_range L' w h0 h4
      refine ⟨r' + 1, addOne L' w hz hzm, addOne_rigid L' w hz hzm hL',
        h1.trans (dom_add D A h hfib c L' hL' w hz hzm),
        (dom_forget D A h hfib c L' hL' w hz hzm).trans h2, ?_⟩
      rw [marksSet_addOne, hstep, Set.union_insert, ← hset, hcw]

/-- Any two sets of rigid auxiliary marks of one centre dominate each other. -/
theorem dom_any (D : GraphMetric (GraphSpace X n)) (A : DM.CurveCharts)
    (h : Genus0DMData D.curves A) (hfib : GW.ContinuousFibres D.curves) {l r s : ℕ}
    (c : FloerTrajectory σ γm γp l) (L : FloerAuxMarks c.tree r) (hL : L.Rigid)
    (K : FloerAuxMarks c.tree s) (hK : K.Rigid) : Dom D c L K := by
  obtain ⟨r1, L1, _, hLL1, _, hsetL⟩ := dom_extend D A h hfib c L hL K s le_rfl
  obtain ⟨s1, K1, _, _, hK1K, hsetK⟩ := dom_extend D A h hfib c K hK L r le_rfl
  have hfullK : {a | ∃ j : Fin s, j.val < s ∧ K.presentation.curve (K.y j) = a} = marksSet K := by
    ext a
    exact ⟨fun ⟨j, _, e⟩ => ⟨j, e⟩, fun ⟨j, e⟩ => ⟨j, j.isLt, e⟩⟩
  have hfullL : {a | ∃ j : Fin r, j.val < r ∧ L.presentation.curve (L.y j) = a} = marksSet L := by
    ext a
    exact ⟨fun ⟨j, _, e⟩ => ⟨j, e⟩, fun ⟨j, e⟩ => ⟨j, j.isLt, e⟩⟩
  have hset : marksSet L1 = marksSet K1 := by
    rw [hsetL, hsetK, hfullK, hfullL, Set.union_comm]
  have hset2 : marksSet (transport K1 L1.presentation) = marksSet L1 := by
    rw [marksSet_transport, hset]
  have hrange : Set.range (transport K1 L1.presentation).y = Set.range L1.y := by
    apply L1.presentation.curve.injective.image_injective
    rw [← Set.range_comp, ← Set.range_comp]
    exact hset2
  obtain ⟨hrs, τ, hτ⟩ := exists_perm_of_range_eq (injective_marks L1)
    (injective_marks (transport K1 L1.presentation)) hrange.symm
  subst hrs
  have hKp : transport K1 L1.presentation = permute L1 τ :=
    ext_marks rfl (heq_of_eq (funext fun i => hτ i))
  have hm : DM.stableRange 0 (2 + r1) := by
    have := L1.positive
    unfold DM.stableRange
    omega
  obtain ⟨P, hPc, hP⟩ := Forget.reorder_universal D.curves 0 2 r1 hm τ (h.lastSection r1 hm) hfib
    (h.reorder 0 (r1 + 1) (Remark.permSnoc r1 τ) (by unfold DM.stableRange; omega))
  have hcomp : letI := D.curves.points 0 (2 + r1); CompactSpace (DM.PointedClasses 0 (2 + r1)) :=
    (h.atlas r1 hm).2.2.1
  have d1 : Dom D c L1 (permute L1 τ) := by
    intro η hη
    obtain ⟨θ, hθ, hc⟩ := close_of_map (σ := σ) (γm := γm) (γp := γp) D hfib hcomp P hPc hη
    exact ⟨θ, hθ, fun b N hN => ⟨permute N τ, hc b.1.2 N (permute N τ) c L1 (permute L1 τ)
      (fun q => permute_point N τ P hP q) (fun q => permute_point L1 τ P hP q) hN⟩⟩
  have d2 : Dom D c (permute L1 τ) K1 := by
    rw [← hKp]
    intro η hη
    have hid : letI := D.curves.points 0 (2 + r1)
        Continuous (id : DM.PointedClasses 0 (2 + r1) → DM.PointedClasses 0 (2 + r1)) := by
      letI := D.curves.points 0 (2 + r1)
      exact continuous_id
    obtain ⟨θ, hθ, hc⟩ := close_of_map (σ := σ) (γm := γm) (γp := γp) D hfib hcomp id hid hη
    exact ⟨θ, hθ, fun b N hN => ⟨N, hc b.1.2 N N c (transport K1 L1.presentation) K1
      (fun _ => rfl) (fun q => (transport_point K1 L1.presentation q).symm) hN⟩⟩
  exact hLL1.trans (d1.trans (d2.trans hK1K))

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajBasisT2.Present.Ext
