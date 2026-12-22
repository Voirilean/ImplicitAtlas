import ImplicitAtlas.Specs.Full.FA.FModuleModels

/-!
# Koszul signs in the super tensor product of complexes (Pardon §7.1, F-module complexes)

The monoidal structure on `SuperComplex R` is the one of Mathlib on complexes indexed by
`ULift ℤ` (the shape `up (ULift ℤ)`, with the `TensorSigns` instance `n ↦ (-1)^n` of
`FModuleModels`), transported along the reindexing equivalence `SuperComplex.reindexEquiv`.
This file records the explicit Koszul rule: in the total complex of `K ⊗ L`, the component of
the differential on the `(i₁, i₂)`-summand `K^{i₁} ⊗ L^{i₂}` is
`d (x ⊗ y) = d x ⊗ y + (-1)^{i₁} x ⊗ d y`.
-/

open CategoryTheory MonoidalCategory Limits

noncomputable section
namespace ImplicitAtlas.Full.FA

universe u

namespace SuperComplex

/-- The sign `ε'` for the shape `up (ULift ℤ)` is `n ↦ (-1)^n`. -/
theorem tensorSigns_ε' (n : ULift.{u} ℤ) :
    ComplexShape.TensorSigns.ε' (ComplexShape.up (ULift.{u} ℤ)) (Multiplicative.ofAdd n) =
      Int.negOnePow n.down := rfl

/-- In the total complex, the first differential `d₁` carries no sign. -/
theorem ε₁_eq (i₁ i₂ : ULift.{u} ℤ) :
    (ComplexShape.up (ULift.{u} ℤ)).ε₁ (ComplexShape.up (ULift.{u} ℤ))
      (ComplexShape.up (ULift.{u} ℤ)) (i₁, i₂) = 1 := rfl

/-- In the total complex, the second differential `d₂` carries the Koszul sign `(-1)^{i₁}`. -/
theorem ε₂_eq (i₁ i₂ : ULift.{u} ℤ) :
    (ComplexShape.up (ULift.{u} ℤ)).ε₂ (ComplexShape.up (ULift.{u} ℤ))
      (ComplexShape.up (ULift.{u} ℤ)) (i₁, i₂) = Int.negOnePow i₁.down := rfl


section Differential
variable (R : Type u) [CommRing R]

local instance : (curriedTensor (ModuleCat.{u} R)).Additive := ⟨by
  intro X Y f g
  ext Z
  simp [MonoidalPreadditive.add_whiskerRight]⟩

local instance (X : ModuleCat.{u} R) :
    PreservesColimitsOfSize.{u, u} ((curriedTensor (ModuleCat.{u} R)).obj X) :=
  have : PreservesColimitsOfSize.{u, u} (tensorLeft X) := inferInstance
  ⟨fun {J} _ => preservesColimitsOfShape_of_natIso (J := J)
    (NatIso.ofComponents (fun Y => Iso.refl _) (by intros; simp [tensorLeft]) :
      tensorLeft X ≅ (curriedTensor (ModuleCat.{u} R)).obj X)⟩

/-- The Koszul rule, in the complexes indexed by `ULift ℤ`: the second part of the differential of
`K ⊗ L` on the summand `K^{i₁} ⊗ L^{i₂}` is `(-1)^{i₁}` times `id ⊗ d`. -/
theorem Lift.d₂_eq (K L : SuperComplex.Lift R) (i₁ : ULift.{u} ℤ) {i₂ i₂' : ULift.{u} ℤ}
    (hi : i₂ + 1 = i₂') (j : ULift.{u} ℤ) (h : i₁ + i₂' = j) :
    HomologicalComplex.mapBifunctor.d₂ K L (curriedTensor (ModuleCat.{u} R))
        (ComplexShape.up (ULift.{u} ℤ)) i₁ i₂ j =
      (Int.negOnePow i₁.down : ℤˣ) •
        ((K.X i₁ ◁ L.d i₂ i₂') ≫ HomologicalComplex.ιTensorObj K L i₁ i₂' j h) := by
  exact HomologicalComplex.mapBifunctor.d₂_eq K L (curriedTensor (ModuleCat.{u} R))
    (ComplexShape.up (ULift.{u} ℤ)) i₁ hi j h

end Differential

end SuperComplex

end ImplicitAtlas.Full.FA
end
