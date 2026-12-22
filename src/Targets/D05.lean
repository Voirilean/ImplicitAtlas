import ImplicitAtlas.Specs.RelativeChains

open CategoryTheory CategoryTheory.Limits
noncomputable section

namespace ImplicitAtlas

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem verify_d05_inclusion (A : Set X) :
    relativeInclusion A =
      VFC.chainsQ.map (X := TopCat.of ↥A) (Y := TopCat.of X)
        (⟨Subtype.val, continuous_subtype_val⟩ : C(↥A, X)) := rfl

theorem verify_d05_complex (A : Set X) :
    (relativeChains A : ChainComplex (ModuleCat.{0} ℚ) ℕ) = cokernel (relativeInclusion A) := rfl

theorem verify_d05_projection (A : Set X) :
    relativeπ A = cokernel.π (relativeInclusion A) := rfl

theorem verify_d05_naturality (A : Set X) (B : Set Y) (f : C(X,Y)) (hf : Set.MapsTo f A B) :
    relativeπ A ≫ relativeMap A B f hf =
      VFC.chainsQ.map (X := TopCat.of X) (Y := TopCat.of Y) f ≫ relativeπ B :=
  relativeMap_comm A B f hf

end ImplicitAtlas

end
