import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.SA.RigidCover

noncomputable section
namespace ImplicitAtlas.Full.SA

open TopologicalSpace
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

example (V : RigidCover X) (W : Set X) : closure {x | V.U x = W} ⊆ W := V.closedFiber W
example (V : RigidCover X) (x : X) : IsOpen (V.U x) := V.isOpen x
example (V : RigidCover X) : (Set.range V.U).Finite := V.finite_values
example (V : RigidCover X) (x : X) : x ∈ V.U x := V.mem_U x
example (V W : RigidCover X) : V ≤ W ↔ ∀ x, W.U x ⊆ V.U x := RigidCover.le_def
example (V W : RigidCover X) (x : X) : (V.common W).U x = V.U x ∩ W.U x := rfl
example (V W : RigidCover X) : V ≤ V.common W ∧ W ≤ V.common W :=
  ⟨V.le_common_left W, V.le_common_right W⟩
example (V W : RigidCover X) : ∃ Z, V ≤ Z ∧ W ≤ Z := IsDirected.directed V W
example (x : X) : (RigidCover.whole : RigidCover X).U x = Set.univ := rfl
example (f : C(X,Y)) (V : RigidCover Y) (x : X) :
    (rigidPull f V).U x = f ⁻¹' (V.U (f x)) := rfl
example (f : C(X,Y)) {V W : RigidCover Y} (h : V ≤ W) : rigidPull f V ≤ rigidPull f W :=
  rigidPull_mono f h
example (V : RigidCover X) : rigidPull (ContinuousMap.id X) V = V := rigidPull_id V
example (f : C(X,Y)) (g : C(Y,Z)) (V : RigidCover Z) :
    rigidPull (g.comp f) V = rigidPull f (rigidPull g V) := rigidPull_comp f g V
example (V : RigidCover X) (T : Finset X) (x : X) :
    x ∈ rigidCompactFace V T ↔ ∀ i ∈ T, x ∈ closure (V.U i) := Iff.rfl
example (V : RigidCover X) (T : Finset X) (x : X) :
    x ∈ rigidOpenFace V T ↔ ∀ i ∈ T, x ∈ V.U i := mem_rigidOpenFace V T x
example [CompactSpace X] (V : RigidCover X) (T : Finset X) :
    (rigidFace V T).1 = rigidCompactFace V T := rfl
example (V : RigidCover X) (T : Finset X) :
    (rigidOpenFace V T : Set X) ⊆ rigidCompactFace V T := rigidOpenFace_subset_compactFace V T
example [DecidableEq Y] (f : C(X,Y)) (V : RigidCover Y) (S : Finset X) :
    (rigidOpenFace (rigidPull f V) S : Set X) = f ⁻¹' (rigidOpenFace V (S.image f) : Set Y) :=
  rigidOpenFace_pull f V S
example [DecidableEq Y] (f : C(X,Y)) (V : RigidCover Y) (S : Finset X) :
    rigidCompactFace (rigidPull f V) S ⊆ f ⁻¹' rigidCompactFace V (S.image f) :=
  rigidCompactFace_pull_subset f V S

end ImplicitAtlas.Full.SA
end
