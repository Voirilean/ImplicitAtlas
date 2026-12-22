import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.FA.FlowFactors
import ImplicitAtlas.Specs.Full.FA.FlowCofibration
import ImplicitAtlas.Specs.Full.FA.MappingCylinderTerm
noncomputable section
namespace ImplicitAtlas.Full.FA
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

example (A B : ℤ → Type) (i : ℤ) : cylinderTerm A B i = (A i × A (i-1) × B i) := rfl
example (R : Type) [CommRing R] (K L : SuperComplex R) (g : K ⟶ L) (i : ℤ) :
    (mappingCylinder g).X i = cylTerm K L i := mappingCylinder_X g i
example (K L : SuperComplex ℤ) (g : K ⟶ L) (i : ℤ) :
    ↥((mappingCylinder g).X i) =
      cylinderTerm (fun j => ↥(K.X (j + 1))) (fun j => ↥(L.X j)) i := mappingCylinder_term g i
example (R : Type) [CommRing R] (K L : SuperComplex R) (g : K ⟶ L) : cylIncl g ≫ cylProj g = g :=
  cylProj_cylIncl g
example (R : Type) [CommRing R] (K L : SuperComplex R) (g : K ⟶ L) : cylBase g ≫ cylProj g = 𝟙 L :=
  cylProj_cylBase g
example (R : Type) [CommRing R] (K L : SuperComplex R) (g : K ⟶ L) (i : ℤ) :
    Function.Surjective (lmap ((cylProj g).f i)) := cylProj_surjective g i
example (R : Type) [CommRing R] (K L : SuperComplex R) (g : K ⟶ L) :
    cylProj_qis_stmt g ↔ (∀ i : ℤ, IsIso ((Hf R i).map (cylProj g))) := Iff.rfl
example (R : Type) [CommRing R] (K L : SuperComplex R) (g : K ⟶ L) :
    cofibrant_cylIncl_stmt g ↔ (Cofibrant R K → IsCofibration R (cylIncl g)) := Iff.rfl
example (R : Type) [CommRing R] (K L : SuperComplex R) (g : K ⟶ L) :
    cofibrant_mappingCylinder_stmt g ↔
      (Cofibrant R K → Cofibrant R L → Cofibrant R (mappingCylinder g)) := Iff.rfl
example (R : Type) [CommRing R] (A B : SuperComplex R) (f : A ⟶ B) (i : ℤ) :
    (coneShift f).X i = coneTerm A B i := coneShift_X f i
example (R : Type) [CommRing R] (A B : SuperComplex R) (f : A ⟶ B) (i : ℤ) :
    Function.Surjective (lmap ((coneProj f).f i)) := coneProj_surjective f i
example (Z : SemiBase) (P : Generators Z) (R : Type) [CommRing R] (W : FModule (SuperComplex R) P)
    (t' t : FlowTriple P) :
    W.factorPrec t' t ↔
      (t' ≠ t ∧ ∃ d : Decomposition t, (∃ s : FModule.Strata W t, s.1.toDecomposition = d) ∧ d.HasFactor t') := Iff.rfl
example (Z : SemiBase) (P : Generators Z) (W : FModule (SuperComplex ℤ) P) :
    W.factorPrec_wellFounded_stmt ↔
      ((∀ t : FlowTriple P, Finite (FModule.Strata W t)) → WellFounded W.factorPrec) := Iff.rfl
example (Z : SemiBase) (P : Generators Z) (W : FModule (SuperComplex ℤ) P) :
    cofibrant_replacement_exists_stmt W ↔
      (W.IsCofibrant → (∀ t : FlowTriple P, Finite (FModule.Strata W t)) → Nonempty W.CofibrantReplacement) := Iff.rfl
example (Z : SemiBase) (P : Generators Z) (R : Type) [CommRing R] {W W' : FModule (SuperComplex R) P}
    (rW : W.CofibrantReplacement) (rW' : W'.CofibrantReplacement) (φ : FModule.Hom W W') :
    rW.lift_stmt rW' φ ↔
      (∃ Φ : FModule.Hom rW.Q rW'.Q,
        ∀ t : FlowTriple P, (Φ.app t) ≫ (rW'.π.app t) = (rW.π.app t) ≫ (φ.app t)) := Iff.rfl
end ImplicitAtlas.Full.FA
end
