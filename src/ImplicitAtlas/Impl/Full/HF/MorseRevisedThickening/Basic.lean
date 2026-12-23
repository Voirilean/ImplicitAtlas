import ImplicitAtlas.Specs.Full.HF.MorseRevisedThickening

noncomputable section
open Set
open scoped Classical Manifold ContDiff Topology
namespace ImplicitAtlas.Full.HF

/-- A main sphere with even one actual extra marked point has at least
three special points. It is not contracted, even if it is Morse. -/
theorem main_with_extra_not_unstable {k r : ℕ} (T : AN.FloerCylinderTree k)
    (S : Set T.Branch) (pts : Fin r → T.Preimage) (c : T.Branch)
    (hm : T.IsMainBranch c) (i : Fin r) (hi : (pts i).1 = c) :
    c ∉ markedUnstableBranches T S pts := by
  intro h
  have hb : ¬ T.IsBubbleBranch c := fun hb => hb hm
  have hcard : 0 < (Finset.univ.filter fun j : Fin r => (pts j).1 = c).card :=
    Finset.card_pos.mpr ⟨i,by simp [hi]⟩
  have hs := h.2
  unfold markedSpecialCount at hs
  rw [if_neg hb] at hs
  omega

/-- Without any unstable component, the generated quotient relation
adds no collapsing pairs to the actual original nodal gluing. -/
theorem no_collapse_rel {k r : ℕ} (T : AN.FloerCylinderTree k)
    (S : Set T.Branch) (pts : Fin r → T.Preimage)
    (h : markedUnstableBranches T S pts = ∅) (x y : MarkedBlockPoint T S) :
    markedCollapseRel T S pts x y ↔ T.GlueRel x.val y.val := by
  simp [markedCollapseRel,h]

/-- Concrete central model: a main cylinder with a single marked point
at 1 has two ends and one extra mark and cannot be collapsed. -/
example : AN.standardCylinderTree.main 0 ∉
    markedUnstableBranches AN.standardCylinderTree Set.univ
      (fun _ : Fin 1 => (AN.standardCylinderTree.main 0,OnePoint.some (1 : ℂ))) :=
  main_with_extra_not_unstable _ _ _ _ ⟨0,rfl⟩ 0 rfl


/-- Without an extra mark, the standard main cylinder has two special
points; the marked component is unstable (although an actual contraction
still requires it to be Morse and the marked block to have a valid fibre). -/
example : AN.standardCylinderTree.main 0 ∈
    markedUnstableBranches AN.standardCylinderTree Set.univ
      (fun i : Fin 0 => i.elim0) := by
  have hb : ¬ AN.standardCylinderTree.IsBubbleBranch (AN.standardCylinderTree.main 0) :=
    fun h => h ⟨0,rfl⟩
  refine ⟨Set.mem_univ _, ?_⟩
  unfold markedSpecialCount
  rw [if_neg hb]
  simp [AN.FloerCylinderTree.nodeSides, AN.standardCylinderTree]

/-- The t-independent condition used in AN matches the raw HF06-A
Morse main-cylinder predicate exactly. -/
theorem morse_main_data_iff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type} [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X}
    {n k : ℕ} {σ : AN.FloerHamiltonianSimplex M.symp n}
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    (a : FloerTrajectoryData σ γm γp k) (c : a.tree.Branch) :
    a.building.IsMorseMain c ↔ ∃ i : Fin k, c = a.tree.main i ∧ MorseMainComponentData a i := by
  constructor
  · rintro ⟨i,hi,h⟩
    exact ⟨i,hi,fun t s => h t 0 s⟩
  · rintro ⟨i,hi,h⟩
    exact ⟨i,hi,fun t t' s => (h t s).trans (h t' s).symm⟩

end ImplicitAtlas.Full.HF
end

