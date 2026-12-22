import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.SA.RigidCech
import ImplicitAtlas.Specs.Full.VA.VirtualFunctional
import ImplicitAtlas.Specs.Full.SA.SectionEuler

noncomputable section
namespace ImplicitAtlas.Full.SA

variable {B Y : Type} [TopologicalSpace B] [TopologicalSpace Y]
example (Z : Set Y) (s : C(B,Y)) : sectionSupport Z s = s ⁻¹' Z := rfl
example (Z : Set Y) (s : C(B,Y)) (x : ↥((sectionSupport Z s)ᶜ : Set B)) :
    (relativeSection Z s x).val = s x.val := rfl
example (Z : Set Y) (H : C(B × ℝ,Y)) : compactZeroTrack Z H ↔
    IsCompact {y : B × ℝ | y.2 ∈ Set.Icc (0 : ℝ) 1 ∧ H y ∈ Z} := Iff.rfl

end ImplicitAtlas.Full.SA
end
