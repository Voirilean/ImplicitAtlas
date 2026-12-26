import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.LocalModels.DerivedQuasiIso
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.LocalModels.ConstantModel
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.LocalModels.RestrictedModel

/-!
# Pardon Def. A.9.11 · the local models of the Steenrod theory

Pardon, arXiv:1309.2370v6, Def. A.9.11 and A.9.6–A.9.9, pp. 131–133.

* `baseChange` — the change-of-trivialization roof of (A.9.6) induces a unique comparison on local
  Steenrod cohomology, an isomorphism under cofinality on both sides.
* `constantModel` — for the constant sheaf the local system is the constant-coefficient nerve
  system (file `ConstantModel`).
* `restrictedModel` — restriction of the coefficients to a subspace, with the lift of the inclusion
  (file `RestrictedModel`).

The only analytic input, (A.9.7) "derived limits preserve levelwise quasi-isomorphisms", is proved
in `DerivedQuasiIso`.
-/

open CategoryTheory

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.LocalModels

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

/-- Pardon Def. A.9.11 and (A.9.6): change of trivialization. -/
theorem baseChange (R : Type) [CommRing R] (X : Type) [TopologicalSpace X] :
    BaseChangeStatement R X := by
  intro A B c d hB hC hr hcof
  have h1 : QuasiIso (limitRestriction (localNerveSystem R B)
      (AdaptedPartition.toRight R A B)) := hcof hB hC _ hr _
  set g := HomologicalComplex.homologyMap
    (limitRestriction (localNerveSystem R B) (AdaptedPartition.toRight R A B)) (-d) with hg
  have hgi : IsIso g := by
    rw [hg]
    infer_instance
  refine ⟨HomologicalComplex.homologyMap (c.roof R) (-d) ≫ inv g,
    ⟨(Category.assoc _ _ _).trans (by rw [IsIso.inv_hom_id, Category.comp_id]), ?_⟩, ?_⟩
  · intro hA hl hcofA hq
    have h2 : QuasiIso (limitRestriction (localNerveSystem R A)
        (AdaptedPartition.toLeft R A B)) := hcofA hA hC _ hl _
    have h3 : QuasiIso (derivedLimitMap (c.comparison R)) := by
      refine derivedLimitMap_quasiIso (c.comparison R) fun T => ⟨fun n => ?_⟩
      rw [quasiIsoAt_iff_isIso_homologyMap]
      exact hq T n
    have e : c.roof R =
        limitRestriction (localNerveSystem R A) (AdaptedPartition.toLeft R A B) ≫
          derivedLimitMap (c.comparison R) := by
      apply HomologicalComplex.hom_ext
      intro n
      exact ModuleCat.hom_ext (LinearMap.ext fun x => rfl)
    have h4 : QuasiIso (c.roof R) := by
      rw [e]
      exact quasiIso_comp _ _
    have h5 : IsIso (HomologicalComplex.homologyMap (c.roof R) (-d)) :=
      inferInstanceAs (IsIso (HomologicalComplex.homologyMap (c.roof R) (-d)))
    exact IsIso.comp_isIso
  · rintro ψ ⟨hψ, -⟩
    rw [← hψ]
    exact ((Category.assoc _ _ _).trans (by rw [IsIso.hom_inv_id, Category.comp_id])).symm

theorem proved :
    (∀ (X : Type) [TopologicalSpace X], BaseChangeStatement ℚ X) ∧
      (∀ (X : Type) [TopologicalSpace X], ConstantModelStatement ℚ X) ∧
      RestrictedModelStatement ℚ :=
  ⟨fun X _ => baseChange ℚ X, fun X _ => constantModel (X := X) ℚ,
    fun A Z h => restrictedModel A Z h⟩

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.LocalModels
end
