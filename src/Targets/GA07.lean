import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.GA.StabilizerOrientation
import ImplicitAtlas.Specs.Full.GA.VirtualOrientation

noncomputable section
namespace ImplicitAtlas.Full.GA

variable {X : Type} [TopologicalSpace X] {R : Type} [CommRing R]
example (O : OrientationSystem X R) (B K : Set X) (s : ∀ x : ↥K, O.fiber x.val) :
    IsRelativeSection O B K s ↔ IsSection O K s ∧ ∀ x : ↥K, x.val ∈ B → s x = 0 := Iff.rfl
example {ι : Type} [DecidableEq ι] [CompactSpace X] [T2Space X] {d : ℤ}
    (A : Atlas X ι d) (O : OrientationSystem X R) : IsOrientation A R O ↔
      ∃ e : (∀ (I : Finset ι) (x : X) (y : ↥(A.charts.reg I)),
          Foot A.transitions ∅ I y.val (A.base x) →
            (O.fiber x ≃ₗ[R] (ObsLine A.lab I R →ₗ[R] chartLine A I y R))),
        CompatibleIdentification A R O e := Iff.rfl
example {ι : Type} [DecidableEq ι] [CompactSpace X] [T2Space X] {d : ℤ}
    (A : Atlas X ι d) : OrientationExists A R ↔
      (UnitsAt A.lab R → LocallyOrientable A → ∃ O : OrientationSystem X R, IsOrientation A R O) :=
  Iff.rfl

end ImplicitAtlas.Full.GA
end
