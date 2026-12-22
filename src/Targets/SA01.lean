import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.SA.RigidCech

noncomputable section
namespace ImplicitAtlas.Full.SA

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
example (V : RigidCover X) (W : Set X) : closure {x | V.U x = W} ⊆ W := V.closedFiber W
example (f : C(X,Y)) (V : RigidCover Y) (x : X) :
    (rigidPull f V).U x = f ⁻¹' (V.U (f x)) := rfl
example (V : RigidCover X) (T : Finset X) (x : X) :
    x ∈ rigidCompactFace V T ↔ ∀ i ∈ T, x ∈ closure (V.U i) := Iff.rfl

end ImplicitAtlas.Full.SA
end
