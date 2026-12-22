import ImplicitAtlas.Specs.Full.DR.ExtensionOfScalars

/-! # Invariants and normalization under change of coefficients (DR04) -/

open CategoryTheory
open scoped TensorProduct
noncomputable section
namespace ImplicitAtlas.Full.DR

variable {R : Type} [CommRing R] (S : Type) [CommRing S] [Algebra R S]

section Invariants
variable {G M : Type} [Group G] [Fintype G] [AddCommGroup M] [Module R M]
  (ρ : G →* Module.End R M) (h : IsUnit (Fintype.card G : R))

theorem tensorAverage_leftInverse :
    Function.LeftInverse ((averageToFixed ρ h).baseChange S) (fixedInclusionTensor S ρ) := by
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul s x =>
    have e : averageToFixed ρ h ((fixedTerms ρ).subtype x) = x :=
      Subtype.ext (averageProjector_of_fixed ρ h x.val x.property)
    rw [fixedInclusionTensor, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, e]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

theorem tensorAverage_composite (z : S ⊗[R] M) :
    fixedInclusionTensor S ρ ((averageToFixed ρ h).baseChange S z) =
      averageProjector (extendAction S ρ) (orderUnit_map S h) z := by
  rw [← averageProjector_baseChange]
  exact DFunLike.congr_fun (LinearMap.baseChange_comp (A := S)
    (averageToFixed ρ h) (fixedTerms ρ).subtype).symm z

include h in
/-- No flatness is needed: the split inclusion tensors to a split inclusion whose
image is exactly the fixed submodule for the extended action. -/
theorem fixedInclusionTensor_spec :
    Function.Injective (fixedInclusionTensor S ρ) ∧
    LinearMap.range (fixedInclusionTensor S ρ) = fixedTerms (extendAction S ρ) := by
  refine ⟨(tensorAverage_leftInverse S ρ h).injective, ?_⟩
  ext z
  constructor
  · rintro ⟨y, rfl⟩
    have e := tensorAverage_composite S ρ h (fixedInclusionTensor S ρ y)
    rw [tensorAverage_leftInverse S ρ h y] at e
    intro g
    have hg := averageProjector_fixed (extendAction S ρ) (orderUnit_map S h)
      (fixedInclusionTensor S ρ y) g
    rw [← e] at hg
    exact hg
  · intro hz
    exact ⟨(averageToFixed ρ h).baseChange S z, (tensorAverage_composite S ρ h z).trans
      (averageProjector_of_fixed _ _ z hz)⟩
end Invariants

theorem extendNormalizes {E : Cochains R} {e : E.X 0} {u : E.X 0 →ₗ[R] R}
    (hu : Normalizes E e u) :
    Normalizes (extendComplex S E) (coefficientMap S E 0 e) (extendFunctional S u) := by
  obtain ⟨he, hb, hone⟩ := hu
  refine ⟨?_, ?_, ?_⟩
  · rw [coefficientMap_d, he, map_zero]
  · intro y
    change S ⊗[R] E.X (-1) at y
    induction y using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | tmul s x =>
      rw [extendComplex_d_tmul]
      exact (extendFunctional_tmul S u s (E.d (-1) 0 x)).trans (by rw [hb, map_zero, mul_zero])
    | add x y hx hy => rw [map_add, map_add, hx, hy, zero_add]
  · change extendFunctional S u (1 ⊗ₜ[R] e) = 1
    rw [extendFunctional_tmul, hone, map_one, mul_one]

theorem pushforwardExtension : PushforwardExtensionStatement R S := by
  intro V E _ p
  refine ⟨coefficientMap_natural S p, ?_, ?_⟩
  · intro P
    simp only [KHom.comp_mk, tensorComparison, extendMap, Functor.map_comp]
  · intro e u hu
    refine ⟨extendNormalizes S hu, ?_⟩
    intro z
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero, map_zero]
    | tmul s x => rw [extendMap_tmul, extendFunctional_tmul, extendFunctional_tmul]; rfl
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

end ImplicitAtlas.Full.DR
end
