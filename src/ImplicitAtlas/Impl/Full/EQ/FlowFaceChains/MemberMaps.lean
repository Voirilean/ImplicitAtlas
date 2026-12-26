import ImplicitAtlas.Specs.Full.EQ.FlowFaceChains

/-!
# Consequences of the MF-set structure maps (8.7.14)

In an F-module of MF-sets the face maps carry every member bijectively onto a whole member.  In
particular a constant map, which satisfies the earlier requirement "members into members,
continuously", is not admitted as a face map on a member with two distinct points.
-/

noncomputable section
namespace ImplicitAtlas.Full.EQ

variable {Z : FA.SemiBase.{0}} {P : FA.Generators.{0,0} Z} {D : FA.FlowCategoryDiagram Z P}

/-- (8.7.14): a face map is injective on every member. -/
theorem MFFModule.face_injective_on_member (Y : MFFModule D) (t : FA.FlowTriple P)
    (k : Fin (t.n + 1)) (h0 : 0 < k.val) (hn : k.val < t.n) (j : Y.Idx (t.omit k h0 hn)) :
    Function.Injective (fun x : (Y.mf (t.omit k h0 hn)).toFaceIndex.cell j =>
      Y.toFModuleData.face t k h0 hn ((Y.point (t.omit k h0 hn)).symm ⟨j, x⟩)) := by
  obtain ⟨φ, _, hφ⟩ := Y.faceMem t k h0 hn
  intro x y h
  have h' := congrArg (Y.point t) h
  rw [hφ, hφ] at h'
  exact (φ.cellMap j).injective (eq_of_heq (Sigma.mk.inj_iff.mp h').2)

/-- (8.7.14): the image of a member under a face map is a whole member. -/
theorem MFFModule.face_image_is_member (Y : MFFModule D) (t : FA.FlowTriple P)
    (k : Fin (t.n + 1)) (h0 : 0 < k.val) (hn : k.val < t.n) (j : Y.Idx (t.omit k h0 hn)) :
    ∃ j' : Y.Idx t, ∀ y : (Y.mf t).toFaceIndex.cell j',
      ∃ x : (Y.mf (t.omit k h0 hn)).toFaceIndex.cell j,
        Y.point t (Y.toFModuleData.face t k h0 hn
          ((Y.point (t.omit k h0 hn)).symm ⟨j, x⟩)) = ⟨j', y⟩ := by
  obtain ⟨φ, _, hφ⟩ := Y.faceMem t k h0 hn
  refine ⟨φ.toFun j, fun y => ⟨(φ.cellMap j).symm y, ?_⟩⟩
  rw [hφ, Equiv.apply_symm_apply]

end ImplicitAtlas.Full.EQ
end
