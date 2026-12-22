import Mathlib
import ImplicitAtlas.Specs.Full.DR.ProjectiveModels

/-!
# Change of coefficients (Pardon, Definitions 4.2.7 and 5.4.2)

The algebra structure represents the given ring homomorphism. All constructions
before the derived comparison are on complexes themselves, without flatness.
-/

open CategoryTheory
open scoped TensorProduct
noncomputable section
namespace ImplicitAtlas.Full.DR

variable {R : Type} [CommRing R] (S : Type) [CommRing S] [Algebra R S]

/-- Scalar extension of a single term. -/
def extendTerm (M : ModuleCat.{0} R) : ModuleCat.{0} S := ModuleCat.of S (S ⊗[R] M)

/-- Tensor an arrow with the identity of the coefficient algebra. -/
def extendArrow {M N : ModuleCat.{0} R} (f : M ⟶ N) : extendTerm S M ⟶ extendTerm S N :=
  ModuleCat.ofHom (f.hom.baseChange S)

@[simp] theorem extendArrow_tmul {M N : ModuleCat.{0} R} (f : M ⟶ N) (s : S) (x : M) :
    extendArrow S f (s ⊗ₜ[R] x) = s ⊗ₜ[R] f x :=
  LinearMap.baseChange_tmul f.hom s x

/-- Coefficient extension as a functor, using the supplied algebra instance throughout. -/
def extendTerms : ModuleCat.{0} R ⥤ ModuleCat.{0} S where
  obj := extendTerm S
  map := extendArrow S
  map_id M := by
    apply ModuleCat.hom_ext
    apply TensorProduct.AlgebraTensorModule.ext (P := S ⊗[R] M)
    intro s x
    exact extendArrow_tmul S (𝟙 M) s x
  map_comp f g := by
    apply ModuleCat.hom_ext
    exact LinearMap.baseChange_comp f.hom g.hom

instance : (extendTerms (R := R) S).PreservesZeroMorphisms where
  map_zero M N := by
    apply ModuleCat.hom_ext
    apply TensorProduct.AlgebraTensorModule.ext (P := S ⊗[R] N)
    intro s x
    change extendArrow S (0 : M ⟶ N) (s ⊗ₜ[R] x) = 0
    rw [extendArrow_tmul]
    exact TensorProduct.tmul_zero _ _

/-- Apply the tensor functor to all terms and differentials. -/
def extendCochains : Cochains R ⥤ Cochains S :=
  (extendTerms S).mapHomologicalComplex (ComplexShape.up ℤ)

abbrev extendComplex (C : Cochains R) : Cochains S := (extendCochains S).obj C

abbrev extendMap {C D : Cochains R} (f : C ⟶ D) : extendComplex S C ⟶ extendComplex S D :=
  (extendCochains S).map f

@[simp] theorem extendComplex_d_tmul (C : Cochains R) (i j : ℤ) (s : S) (x : C.X i) :
    (extendComplex S C).d i j (s ⊗ₜ[R] x) = s ⊗ₜ[R] C.d i j x :=
  extendArrow_tmul S (C.d i j) s x

@[simp] theorem extendMap_tmul {C D : Cochains R} (f : C ⟶ D) (i : ℤ) (s : S) (x : C.X i) :
    (extendMap S f).f i (s ⊗ₜ[R] x) = s ⊗ₜ[R] f.f i x :=
  extendArrow_tmul S (f.f i) s x

/-- The coefficient map is R-linear, with scalars on the target restricted along R → S. -/
def coefficientMap (C : Cochains R) (i : ℤ) : C.X i →ₗ[R] S ⊗[R] C.X i :=
  TensorProduct.mk R S (C.X i) 1

theorem coefficientMap_d (C : Cochains R) (i j : ℤ) (x : C.X i) :
    (extendComplex S C).d i j (coefficientMap S C i x) = coefficientMap S C j (C.d i j x) :=
  extendComplex_d_tmul S C i j 1 x

theorem coefficientMap_natural {C D : Cochains R} (f : C ⟶ D) (i : ℤ) (x : C.X i) :
    (extendMap S f).f i (coefficientMap S C i x) = coefficientMap S D i (f.f i x) :=
  extendMap_tmul S f i 1 x

/-- Extension of a functional using the canonical identification S ⊗ R ≃ S. -/
def extendFunctional {M : ModuleCat.{0} R} (u : M →ₗ[R] R) : S ⊗[R] M →ₗ[S] S :=
  LinearMap.liftBaseChange S ((Algebra.linearMap R S).comp u)

@[simp] theorem extendFunctional_tmul {M : ModuleCat.{0} R} (u : M →ₗ[R] R) (s : S) (x : M) :
    extendFunctional S u (s ⊗ₜ[R] x) = s * algebraMap R S (u x) :=
  LinearMap.liftBaseChange_tmul S ((Algebra.linearMap R S).comp u) s x

/-! ## Finite equivariant coefficients (Definitions 4.2.4–4.2.7) -/

section Invariants
variable {G M : Type} [Group G] [Fintype G] [AddCommGroup M] [Module R M]
  (ρ : G →* Module.End R M) (h : IsUnit (Fintype.card G : R))

/-- The inverse order is used only for a finite group whose order is a unit. -/
def averageProjector : Module.End R M :=
  (↑h.unit⁻¹ : R) • ∑ g : G, ρ g

theorem averageProjector_apply (x : M) :
    averageProjector ρ h x = (↑h.unit⁻¹ : R) • ∑ g : G, ρ g x := by
  simp [averageProjector, LinearMap.sum_apply]

theorem averageProjector_fixed (x : M) (g : G) :
    ρ g (averageProjector ρ h x) = averageProjector ρ h x := by
  rw [averageProjector_apply, map_smul, map_sum]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun a => by
    change ρ g (ρ a x) = ρ (g * a) x
    rw [map_mul]
    rfl

theorem averageProjector_of_fixed (x : M) (hx : ∀ g : G, ρ g x = x) :
    averageProjector ρ h x = x := by
  rw [averageProjector_apply]
  simp only [hx, Finset.sum_const, Finset.card_univ]
  have inv : (↑h.unit⁻¹ : R) * (Fintype.card G : R) = 1 := by
    simpa only [h.unit_spec] using Units.inv_mul h.unit
  rw [← Nat.cast_smul_eq_nsmul R, smul_smul, inv, one_smul]

theorem averageProjector_idempotent (x : M) :
    averageProjector ρ h (averageProjector ρ h x) = averageProjector ρ h x :=
  averageProjector_of_fixed ρ h _ (averageProjector_fixed ρ h x)

/-- Action obtained by extending each action map. -/
def extendAction : G →* Module.End S (S ⊗[R] M) where
  toFun g := (ρ g).baseChange S
  map_one' := by
    change (ρ 1).baseChange S = 1
    rw [map_one]
    apply TensorProduct.AlgebraTensorModule.ext
    intro s x
    exact LinearMap.baseChange_tmul (1 : Module.End R M) s x
  map_mul' g k := by
    change (ρ (g * k)).baseChange S = (ρ g).baseChange S * (ρ k).baseChange S
    rw [map_mul]
    exact LinearMap.baseChange_comp (ρ k) (ρ g)

omit [Group G] in
include h in
/-- Invertibility is preserved by every coefficient homomorphism. -/
theorem orderUnit_map : IsUnit (Fintype.card G : S) := by
  simpa using h.map (algebraMap R S)

/-- The scalar-extended projector is the averaging projector for the extended action.
This identity uses no exactness assumption on tensor product. -/
theorem averageProjector_baseChange :
    (averageProjector ρ h).baseChange S =
      averageProjector (extendAction S ρ) (orderUnit_map S h) := by
  let k := orderUnit_map S h
  have inv : algebraMap R S (↑h.unit⁻¹ : R) = (↑k.unit⁻¹ : S) := by
    have e : algebraMap R S (↑h.unit⁻¹ : R) * (↑k.unit : S) = 1 := by
      simpa only [map_mul, h.unit_spec, map_natCast, map_one, k.unit_spec] using
        congrArg (algebraMap R S) (Units.inv_mul h.unit)
    calc
      _ = algebraMap R S (↑h.unit⁻¹ : R) * (↑k.unit * (↑k.unit⁻¹ : S)) := by
        rw [Units.mul_inv, mul_one]
      _ = _ := by rw [← mul_assoc, e, one_mul]
  apply TensorProduct.AlgebraTensorModule.ext
  intro s x
  rw [LinearMap.baseChange_tmul, averageProjector_apply, averageProjector_apply,
    TensorProduct.tmul_smul, TensorProduct.tmul_sum, ← algebraMap_smul S (↑h.unit⁻¹ : R), inv]
  congr 1

/-- Degreewise invariants of a (possibly twisted) coefficient module. -/
def fixedTerms : Submodule R M where
  carrier := {x | ∀ g : G, ρ g x = x}
  zero_mem' g := map_zero (ρ g)
  add_mem' hx hy g := by rw [map_add, hx g, hy g]
  smul_mem' r x hx g := by rw [map_smul, hx g]

/-- Retraction onto the invariant submodule. -/
def averageToFixed : M →ₗ[R] fixedTerms ρ :=
  (averageProjector ρ h).codRestrict _ (averageProjector_fixed ρ h)

/-- The canonical map from the tensor of the fixed submodule to the ambient tensor. -/
def fixedInclusionTensor : S ⊗[R] ↥(fixedTerms ρ) →ₗ[S] S ⊗[R] M :=
  (fixedTerms ρ).subtype.baseChange S

end Invariants

/-! ## Derived comparison and the relative virtual pushforward (Pardon (5.4.1–2)) -/

/-- There is no finite-rank restriction, nor a lower bound on cochain degrees. -/
def BoundedAboveFree (C : Cochains R) : Prop :=
  (∃ N : ℤ, ∀ i > N, Subsingleton ↥(C.X i)) ∧ ∀ i : ℤ, Module.Free R ↥(C.X i)

/-- The derived tensor representative computed from a DR01 model. -/
def derivedTensorModel {C : Cochains R} (P : Model C) : Cochains S := extendComplex S P.source

/-- The canonical comparison with the ordinary tensor complex. -/
def tensorComparison {C : Cochains R} (P : Model C) :
    derivedTensorModel S P ⟶ extendComplex S C := extendMap S P.toComplex

/-- Only for bounded-above termwise free C do we assert this comparison here.
The extended model should again be K-projective, and base change must descend
through homotopies of representatives. -/
def DerivedTensorComparisonStatement (R S : Type) [CommRing R] [CommRing S] [Algebra R S] : Prop :=
  (∀ (C : Cochains R), BoundedAboveFree C →
    isKProjective C ∧ BoundedAboveFree (extendComplex S C) ∧
    ∀ P : Model C, isKProjective (derivedTensorModel S P) ∧ HA.isQuasiIso (tensorComparison S P)) ∧
  (∀ {C D : Cochains R} (f g : C ⟶ D), Homotopic f g → Homotopic (extendMap S f) (extendMap S g))

/-- A degree-zero functional representing the normalization on the marked cycle:
the condition on boundaries makes its value independent of the representative. -/
def Normalizes (E : Cochains R) (e : E.X 0) (u : E.X 0 →ₗ[R] R) : Prop :=
  E.d 0 1 e = 0 ∧ (∀ y : E.X (-1), u (E.d (-1) 0 y) = 0) ∧ u e = 1

/-- Scalar compatibility for a chain-level realization of (4.2.12).
Here V is the already shifted relative complex on the whole space and E is the
obstruction complex. The formula at the level of homotopy classes compares the
representatives in (5.4.2), before the geometric identifications of VA and SA.
The last formula is equality on the entire tensor, not just on the marked cycle. -/
def PushforwardExtensionStatement (R S : Type) [CommRing R] [CommRing S] [Algebra R S] : Prop :=
  ∀ (V E : Cochains R), BoundedAboveFree V → ∀ (p : V ⟶ E),
    (∀ (i : ℤ) (x : V.X i),
      (extendMap S p).f i (coefficientMap S V i x) = coefficientMap S E i (p.f i x)) ∧
    (∀ P : Model V,
      KHom.comp (KHom.mk (tensorComparison S P)) (KHom.mk (extendMap S p)) =
        KHom.mk (extendMap S (P.toComplex ≫ p))) ∧
    (∀ (e : E.X 0) (u : E.X 0 →ₗ[R] R), Normalizes E e u →
      Normalizes (extendComplex S E) (coefficientMap S E 0 e) (extendFunctional S u) ∧
      ∀ z : S ⊗[R] V.X 0,
        extendFunctional S u ((extendMap S p).f 0 z) =
          extendFunctional S (u.comp (p.f 0).hom) z)

/-- Joint algebraic obligations for DR05. No identification between general
cohomology after base change and base change of cohomology is asserted. -/
def ExtensionOfScalarsStatement (R S : Type) [CommRing R] [CommRing S] [Algebra R S] : Prop :=
  DerivedTensorComparisonStatement R S ∧ PushforwardExtensionStatement R S

end ImplicitAtlas.Full.DR
end
