import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.VA.OrientedComparison
import ImplicitAtlas.Specs.Full.VA.VirtualFunctional

noncomputable section
namespace ImplicitAtlas.Full.VA

example {R U V W : Type} [CommRing R] [AddCommGroup U] [Module R U]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (c : U ≃ₗ[R] V) (push : U →ₗ[R] W) (traceE : W →ₗ[R] R) (x : V) :
    evaluateCycle c push traceE x = traceE (push (c.symm x)) := rfl
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] {d : ℤ} (A : GA.Atlas X ι d)
  (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R) (O : GA.OrientationSystem X R)
example (e : GA.ChartIdentification A R O)
    (v : HA.compactCechH (orientationComplex O A.boundary) d →ₗ[R] R) :
    IsVFCWith A R h O e v ↔ GA.CompatibleIdentification A R O e ∧ GA.FiniteSubatlasExists A ∧
      ∀ (S : Finset ι) (hS : GA.CoversBy A (↑S : Set ι)), finiteFormula A R h O e S hS v := Iff.rfl
example (v : HA.compactCechH (orientationComplex O A.boundary) d →ₗ[R] R) :
    IsVFC A R h O v ↔ ∃ e : GA.ChartIdentification A R O, IsVFCWith A R h O e v := Iff.rfl
example : functionalExistence A R h O ↔ (GA.LocallyOrientable A →
    ∀ e : GA.ChartIdentification A R O, GA.CompatibleIdentification A R O e →
      ∃! v, IsVFCWith A R h O e v) := Iff.rfl

end ImplicitAtlas.Full.VA
end
