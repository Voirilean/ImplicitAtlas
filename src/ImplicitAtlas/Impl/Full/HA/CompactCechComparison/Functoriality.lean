import Mathlib
import ImplicitAtlas.Specs.Full.HA.CompactCechComparison

/-!
# Functoriality of the compact Čech cohomology in the coefficients

For a commutative ring `R` and a compact Hausdorff space `X`, the maps `coefficient u q` induced
on `Ȟ^q(X; -)` (Pardon, (A.4.6) and (A.5.3)) by morphisms `u` of complexes of K-presheaves are
compatible with identities and composition.  This is what makes the three arrows of (A.5.3) an
honest action of `Ȟ^q` on the morphisms `F → τ_{≥0} F ← H^0 F`.
-/

open CategoryTheory
open scoped Classical DirectSum

namespace ImplicitAtlas.Full.HA.CompactCech

section Functoriality
variable {R X : Type} [CommRing R] [TopologicalSpace X] [CompactSpace X] [T2Space X]

/-- The Čech chain map of the identity is the identity. -/
theorem cechCoeffMap_id {n : ℕ} (C : CompactCover X n) (F : KComplex R X) :
    cechCoeffMap C (KArrow.id F) = 𝟙 (compactTotal C F) := by
  apply HomologicalComplex.hom_ext
  intro q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  refine funext fun p => funext fun T => ?_
  show (cechCoeffMap C (KArrow.id F)).f q x p T = x p T
  rw [cechCoeffMap_apply]
  rfl

/-- The Čech chain map of a composite is the composite of the Čech chain maps. -/
theorem cechCoeffMap_comp {n : ℕ} (C : CompactCover X n) {F G H : KComplex R X}
    (u : KArrow F G) (v : KArrow G H) :
    cechCoeffMap C (KArrow.comp u v) = cechCoeffMap C u ≫ cechCoeffMap C v := by
  apply HomologicalComplex.hom_ext
  intro q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  refine funext fun p => funext fun T => ?_
  show (cechCoeffMap C (KArrow.comp u v)).f q x p T =
    (cechCoeffMap C v).f q ((cechCoeffMap C u).f q x) p T
  rw [cechCoeffMap_apply, cechCoeffMap_apply, cechCoeffMap_apply]
  rfl

/-- `Ȟ^q(X; -)` sends the identity to the identity. -/
theorem coefficient_id (F : KComplex R X) (q : ℤ) :
    coefficient (KArrow.id F) q = LinearMap.id := by
  apply Submodule.linearMap_qext
  apply DirectSum.linearMap_ext
  rintro ⟨n, C⟩
  apply LinearMap.ext
  intro x
  change coefficient (KArrow.id F) q ((refinementRelations F q).mkQ (coverIn F q C x)) =
    (refinementRelations F q).mkQ (coverIn F q C x)
  rw [cechHMap_in (KArrow.id F) C q x, cechCoeffMap_id, HomologicalComplex.homologyMap_id]
  rfl

/-- `Ȟ^q(X; -)` is compatible with composition. -/
theorem coefficient_comp {F G H : KComplex R X} (u : KArrow F G) (v : KArrow G H) (q : ℤ) :
    coefficient (KArrow.comp u v) q = coefficient v q ∘ₗ coefficient u q := by
  apply Submodule.linearMap_qext
  apply DirectSum.linearMap_ext
  rintro ⟨n, C⟩
  apply LinearMap.ext
  intro x
  change coefficient (KArrow.comp u v) q ((refinementRelations F q).mkQ (coverIn F q C x)) =
    coefficient v q (coefficient u q ((refinementRelations F q).mkQ (coverIn F q C x)))
  rw [cechHMap_in (KArrow.comp u v) C q x, cechHMap_in u C q x, cechHMap_in v C q,
    cechCoeffMap_comp, HomologicalComplex.homologyMap_comp]
  rfl

/-- A morphism with a two-sided inverse induces a bijection on `Ȟ^q`. -/
theorem coefficient_bijective_of_inverse {F G : KComplex R X} (u : KArrow F G) (v : KArrow G F)
    (h₁ : KArrow.comp u v = KArrow.id F) (h₂ : KArrow.comp v u = KArrow.id G) (q : ℤ) :
    Function.Bijective (coefficient u q) := by
  have e₁ : coefficient v q ∘ₗ coefficient u q = LinearMap.id := by
    rw [← coefficient_comp, h₁, coefficient_id]
  have e₂ : coefficient u q ∘ₗ coefficient v q = LinearMap.id := by
    rw [← coefficient_comp, h₂, coefficient_id]
  exact ⟨fun a b hab => by
      have := congrArg (coefficient v q) hab
      simpa [← LinearMap.comp_apply, e₁] using this,
    fun y => ⟨coefficient v q y, by
      simpa [← LinearMap.comp_apply, e₂] using LinearMap.congr_fun e₂ y⟩⟩

end Functoriality

end ImplicitAtlas.Full.HA.CompactCech
