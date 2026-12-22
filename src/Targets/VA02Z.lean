import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.GA.StabilizerOrientation
import ImplicitAtlas.Specs.Full.VA.EquivariantDeformation
import ImplicitAtlas.Specs.Full.HA.PureDiagramGluing
import ImplicitAtlas.Specs.Full.HA.RelativeShuffle
import ImplicitAtlas.Specs.Full.VA.ShuffleComparison

open CategoryTheory
open scoped TensorProduct
noncomputable section
namespace ImplicitAtlas.Full.VA
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 1000000
variable (R : Type) [CommRing R]
example {S : Type} [CommRing S] (f : R →+* S) {X : Type} [TopologicalSpace X]
    (A : Set X) (p : ℕ) (z : HA.singularChain R X p) :
    ezCoeff R f A p (((HA.singularPairProj R A).f p).hom z) =
      ((HA.singularPairProj S A).f p).hom (Finsupp.mapRange f (map_zero f) z) := ezCoeff_proj R f A p z
example : ShuffleAssociativity R ↔ (∀ {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (A : Set X) (B : Set Y) (D : Set Z) (p q r : ℕ) (a : (HA.singularPair R A).X p)
    (b : (HA.singularPair R B).X q) (c : (HA.singularPair R D).X r),
    HA.relativeChainMap R _ _ ezAssocMap (ezAssocMapsTo A B D) (p+q+r)
      (HA.relativeShuffle R (HA.relativeShuffleSet A B) D (p+q) r
        (HA.relativeShuffle R A B p q a b) c) =
    HA.relCast R (congrArg (HA.singularPair R (HA.relativeShuffleSet A (HA.relativeShuffleSet B D))).X
      (Nat.add_assoc p q r).symm)
      (HA.relativeShuffle R A (HA.relativeShuffleSet B D) p (q+r) a
        (HA.relativeShuffle R B D q r b c))) := Iff.rfl
example : ShuffleCoefficients R ↔ (∀ {S : Type} [CommRing S] (f : R →+* S) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (A : Set X) (B : Set Y) (p q : ℕ) (a : (HA.singularPair R A).X p) (b : (HA.singularPair R B).X q),
    ezCoeff R f (HA.relativeShuffleSet A B) (p+q) (HA.relativeShuffle R A B p q a b) =
    HA.relativeShuffle S A B p q (ezCoeff R f A p a) (ezCoeff R f B q b)) := Iff.rfl
example : ShuffleLaws R ↔ (HA.RelativeShuffleLeibniz R ∧ HA.RelativeShuffleNaturality R ∧ HA.RelativeShuffleSymmetry R ∧
    ShuffleAssociativity R ∧ ShuffleCoefficients R) := Iff.rfl

end ImplicitAtlas.Full.VA
end
