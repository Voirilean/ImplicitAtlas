import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.FA.FlowFactors
import ImplicitAtlas.Specs.Full.FA.FlowCofibration
noncomputable section
namespace ImplicitAtlas.Full.FA
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

example {R M N : Type} [CommRing R] [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N] (f : M →ₗ[R] N) :
    flowCofibration f ↔ Function.Injective f ∧ Module.Projective R (N ⧸ LinearMap.range f) := Iff.rfl
example (R : Type) [CommRing R] (K : SuperComplex R) :
    Cofibrant R K ↔ ∀ i : ℤ, Module.Projective R ↥(K.X i) := Iff.rfl
example (R : Type) [CommRing R] {K L : SuperComplex R} (f : K ⟶ L) :
    IsCofibration R f ↔ ∀ i : ℤ, flowCofibration (lmap (f.f i)) := Iff.rfl
example (R : Type) [CommRing R] {K L M : SuperComplex R} (f : K ⟶ L) (g : L ⟶ M) :
    IsCofibration.comp_stmt f g ↔
      (IsCofibration R f → IsCofibration R g → IsCofibration R (f ≫ g)) := Iff.rfl
example (Z : SemiBase) (P : Generators Z) (R : Type) [CommRing R] (W : FModule (SuperComplex R) P)
    (hW : W.IsCofibrant) (t : FlowTriple P) : Cofibrant R (W.obj t) := hW.obj t
example (Z : SemiBase) (P : Generators Z) (R : Type) [CommRing R] (W : FModule (SuperComplex R) P)
    (hW : W.IsCofibrant) (t : FlowTriple P) (h : W.Supp t) [HasColimit (W.boundaryDiagram t h)] :
    IsCofibration R (W.boundaryMap t h) := hW.boundary t h
example (Z : SemiBase) (P : Generators Z) (R : Type) [CommRing R] (W : FModule (SuperComplex R) P)
    (t : FlowTriple P) (S : Set (FModule.Strata W t)) (hS : S.Finite) : HasColimit (W.setDiagram t S) :=
  W.hasColimit_setDiagram_of_finite t S hS
example (Z : SemiBase) (P : Generators Z) (R : Type) [CommRing R] (W : FModule (SuperComplex R) P)
    (t : FlowTriple P) (s₀ : FModule.Strata W t) [HasColimit (W.setDiagram t {s | s < s₀})] :
    W.cofibration_lowerMap_stmt t s₀ ↔ (W.IsCofibrant → IsCofibration R (W.lowerMap t s₀)) := Iff.rfl
example (Z : SemiBase) (P : Generators Z) (R : Type) [CommRing R] (W : FModule (SuperComplex R) P)
    (t : FlowTriple P) (S T : Set (FModule.Strata W t))
    [HasColimit (W.setDiagram t S)] [HasColimit (W.setDiagram t T)] :
    W.cofibration_setMap_stmt t S T ↔
      (W.IsCofibrant → W.IsDownwardClosed t S → W.IsDownwardClosed t T → S.Finite → T.Finite →
        ∀ h : S ⊆ T, IsCofibration R (W.setMap t S T h)) := Iff.rfl
example (Z : SemiBase) (P : Generators Z) (R : Type) [CommRing R] (W : FModule (SuperComplex R) P)
    (t : FlowTriple P) (T : Set (FModule.Strata W t)) [HasColimit (W.setDiagram t T)] :
    W.cofibrant_colimit_setDiagram_stmt t T ↔
      (W.IsCofibrant → W.IsDownwardClosed t T → T.Finite → Cofibrant R (colimit (W.setDiagram t T))) := Iff.rfl
example (Z : SemiBase) (P : Generators Z) (R : Type) [CommRing R] (W : FModule (SuperComplex R) P)
    (t : FlowTriple P) (S : Set (FModule.Strata W t)) :
    W.IsDownwardClosed t S ↔ (∀ s ∈ S, ∀ s' : FModule.Strata W t, s' ≤ s → s' ∈ S) := Iff.rfl
end ImplicitAtlas.Full.FA
end
