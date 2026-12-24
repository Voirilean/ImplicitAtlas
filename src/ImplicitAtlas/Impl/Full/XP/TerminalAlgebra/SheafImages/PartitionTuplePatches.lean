import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SheafImages.FiniteFiberCover

open TopologicalSpace
open ImplicitAtlas.Full.HA

namespace ImplicitAtlas.Full.XP.SheafImages

variable {X : Type} [TopologicalSpace X]

/-- For a finite disjoint refinement, an intersection of members of the coarse cover is the
disjoint union of the intersections of all lifted tuples (some of them may be empty). -/
theorem finiteFiber_tuple_patches {V W : OpenCechCover X} (r : CoverRefinement V W)
    (hr : IsFiniteCechPartition r) {n : ℕ} (t : Fin n → V.ι) :
    (⨆ u : {u : Fin n → W.ι // r.toFun ∘ u = t}, cechPatch W u.val) = cechPatch V t ∧
      ∀ (u v : {u : Fin n → W.ι // r.toFun ∘ u = t}), u ≠ v →
        cechPatch W u.val ⊓ cechPatch W v.val = ⊥ := by
  refine ⟨le_antisymm ?_ ?_, ?_⟩
  · refine iSup_le fun u => ?_
    have h := cechPatch_refine r u.val
    rwa [u.property] at h
  · intro x hx
    have hcov : ∀ i, ∃ b, r.toFun b = t i ∧ x ∈ W.set b := fun i => hr.covers (t i) x (hx i)
    choose b hb hxb using hcov
    exact Opens.mem_iSup.mpr ⟨⟨b, funext hb⟩, hxb⟩
  · intro u v huv
    have hne : ∃ i, u.val i ≠ v.val i :=
      Function.ne_iff.mp fun h => huv (Subtype.ext h)
    obtain ⟨i, hi⟩ := hne
    have hfib : r.toFun (u.val i) = r.toFun (v.val i) :=
      (congrFun u.property i).trans (congrFun v.property i).symm
    refine le_antisymm (fun x hx => ?_) bot_le
    exact (Set.disjoint_left.mp (hr.disjoint hi hfib) (hx.1 i) (hx.2 i)).elim

end ImplicitAtlas.Full.XP.SheafImages
