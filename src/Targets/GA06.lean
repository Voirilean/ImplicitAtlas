import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.GA.Restriction
import ImplicitAtlas.Specs.Full.HA.RelativeDuality
import ImplicitAtlas.Specs.Full.GA.StabilizerOrientation

noncomputable section
namespace ImplicitAtlas.Full.GA

open CategoryTheory
variable {ι : Type} [DecidableEq ι] {X : Type}
  [TopologicalSpace X] [CompactSpace X] [T2Space X] {d : ℤ}
example (L : Labels ι) (I : Finset ι) (R : Type) [CommRing R] :
    ObsLine L I R = (HA.singularPair R ({0}ᶜ : Set (E L I))).homology (dimE L I) := rfl
example (A : Atlas X ι d) : LocallyOrientable A ↔
    ∀ (I : Finset ι) (x : ↥(A.charts.reg I)), x.val ∈ extraZero A.charts ∅ I →
    ∀ (g : Gamma A.lab I) (h : A.charts.act I g x.val = x.val)
      (f : ObsLine A.lab I ℤ ⟶ chartLine A I x ℤ),
      obsLineAction A.lab I g ≫ f = f ≫ chartLineAction A I x g h := Iff.rfl

end ImplicitAtlas.Full.GA
end
