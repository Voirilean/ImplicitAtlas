import ImplicitAtlas.Specs.Full.SA.RigidCover

/-! Universal property of the common refinement, Pardon A.9.1 and A.9.4. -/
noncomputable section
namespace ImplicitAtlas.Full.SA

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem RigidCover.whole_le (V : RigidCover X) : RigidCover.whole ≤ V :=
  fun _ => Set.subset_univ _

theorem RigidCover.common_le_iff {V W Z : RigidCover X} :
    V.common W ≤ Z ↔ V ≤ Z ∧ W ≤ Z := by
  constructor
  · intro h
    exact ⟨(V.le_common_left W).trans h, (V.le_common_right W).trans h⟩
  · rintro ⟨h, k⟩ i x hx
    exact ⟨h i hx, k i hx⟩

theorem rigidPull_whole (f : C(X,Y)) :
    rigidPull f RigidCover.whole = RigidCover.whole := rfl

theorem rigidPull_common (f : C(X,Y)) (V W : RigidCover Y) :
    rigidPull f (V.common W) = (rigidPull f V).common (rigidPull f W) := rfl

end ImplicitAtlas.Full.SA
end
