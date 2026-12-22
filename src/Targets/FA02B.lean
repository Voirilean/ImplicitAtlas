import Mathlib
import ImplicitAtlas.Specs.Full.FA.FlowFactorsCore
import ImplicitAtlas.Specs.Full.FA.FModuleModels

noncomputable section
namespace ImplicitAtlas.Full.FA
open CategoryTheory MonoidalCategory Limits

universe u

example : MonoidalCategory TopCat.{u} := inferInstance
example : AbsorbingInitial TopCat.{u} := inferInstance
example (X Y : TopCat.{u}) : ↥(X ⊗ Y) ≃ₜ (↥X × ↥Y) := TopCat.tensorHomeo X Y
example (X : TopCat.{u}) : IsInitialObj X ↔ IsEmpty X := TopCat.isInitialObj_iff X

example : MonoidalCategory PartOrd.{u} := inferInstance
example : AbsorbingInitial PartOrd.{u} := inferInstance
example (X Y : PartOrd.{u}) : ↥(X ⊗ Y) ≃o (↥X × ↥Y) := PartOrd.tensorEquiv X Y
example (X : PartOrd.{u}) : IsInitialObj X ↔ IsEmpty X := PartOrd.isInitialObj_iff X

example (R : Type u) [CommRing R] : MonoidalCategory (SuperComplex R) := inferInstance
example (R : Type u) [CommRing R] : AbsorbingInitial (SuperComplex R) := inferInstance
example (R : Type u) [CommRing R] (K : SuperComplex R) :
    IsInitialObj K ↔ ∀ n : ℤ, Subsingleton (K.X n) := SuperComplex.isInitialObj_iff R K

end ImplicitAtlas.Full.FA
end
