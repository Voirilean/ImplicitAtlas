import ImplicitAtlas.Impl.Full.FA.TwistedRelations.Coefficients
import ImplicitAtlas.Impl.Full.FA.FModuleModels.Koszul

/-!
# Elements of tensor products of supercomplexes: Leibniz rule and associativity

`d (x ⊗ y) = d x ⊗ y + (-1)^i x ⊗ d y` for `x` of degree `i`, and the associator of the super
tensor product sends `(x ⊗ y) ⊗ z` to `x ⊗ (y ⊗ z)`.
-/

noncomputable section
namespace ImplicitAtlas.Full.FA.SystemLift

open CategoryTheory MonoidalCategory FreeResolution

variable {R : Type} [CommRing R]

local instance : (curriedTensor (ModuleCat.{0} R)).Additive := ⟨by
  intro X Y f g
  ext Z
  simp [MonoidalPreadditive.add_whiskerRight]⟩

local instance (X : ModuleCat.{0} R) :
    Limits.PreservesColimitsOfSize.{0, 0} ((curriedTensor (ModuleCat.{0} R)).obj X) :=
  have : Limits.PreservesColimitsOfSize.{0, 0} (tensorLeft X) := inferInstance
  ⟨fun {J} _ => Limits.preservesColimitsOfShape_of_natIso (J := J)
    (NatIso.ofComponents (fun Y => Iso.refl _) (by intros; simp [tensorLeft]) :
      tensorLeft X ≅ (curriedTensor (ModuleCat.{0} R)).obj X)⟩

/-- The reindexed complex. -/
abbrev toL (K : SuperComplex R) : SuperComplex.Lift.{0} R := SuperComplex.toLift K

/-- The reindexed degree. -/
abbrev up0 (i : ℤ) : ULift.{0} ℤ := ULift.up i

theorem d_tensorElem (K L : SuperComplex R) (i j n : ℤ) (h : i + j = n) (x : K.X i) (y : L.X j)
    (h1 : (i + 1) + j = n + 1) (h2 : i + (j + 1) = n + 1) :
    ((K ⊗ L).d n (n + 1)).hom (tensorElem K L i j n h x y) =
      tensorElem K L (i + 1) j (n + 1) h1 ((K.d i (i + 1)).hom x) y +
        ((Int.negOnePow i : ℤˣ) : ℤ) •
          tensorElem K L i (j + 1) (n + 1) h2 x ((L.d j (j + 1)).hom y) := by
  have hmor : HomologicalComplex.ιTensorObj (toL K) (toL L) (up0 i) (up0 j) (up0 n)
        (ULift.ext _ _ h) ≫ (toL K ⊗ toL L).d (up0 n) (up0 (n + 1)) =
      (toL K).d (up0 i) (up0 (i + 1)) ▷ (toL L).X (up0 j) ≫
        HomologicalComplex.ιTensorObj (toL K) (toL L) (up0 (i + 1)) (up0 j) (up0 (n + 1))
          (ULift.ext _ _ h1) +
      (Int.negOnePow i : ℤˣ) • ((toL K).X (up0 i) ◁ (toL L).d (up0 j) (up0 (j + 1)) ≫
        HomologicalComplex.ιTensorObj (toL K) (toL L) (up0 i) (up0 (j + 1)) (up0 (n + 1))
          (ULift.ext _ _ h2)) := by
    change _ ≫ (HomologicalComplex.mapBifunctor (toL K) (toL L)
      (curriedTensor (ModuleCat.{0} R)) (ComplexShape.up (ULift.{0} ℤ))).d _ _ = _
    rw [HomologicalComplex.mapBifunctor.d_eq, Preadditive.comp_add]
    erw [HomologicalComplex.mapBifunctor.ι_D₁, HomologicalComplex.mapBifunctor.ι_D₂]
    rw [HomologicalComplex.mapBifunctor.d₁_eq _ _ _ _
        (show (ComplexShape.up (ULift.{0} ℤ)).Rel (up0 i) (up0 (i + 1)) from rfl)
        (up0 j) (up0 (n + 1)) (ULift.ext _ _ h1),
      SuperComplex.Lift.d₂_eq R (toL K) (toL L) (up0 i)
        (show up0 j + 1 = up0 (j + 1) from rfl) (up0 (n + 1)) (ULift.ext _ _ h2)]
    rw [SuperComplex.ε₁_eq, one_smul]
    rfl
  have e := congrArg (fun φ => φ.hom (x ⊗ₜ[R] y)) hmor
  simp only [ModuleCat.hom_comp, ModuleCat.hom_add, LinearMap.comp_apply,
    LinearMap.add_apply, Units.smul_def, ModuleCat.hom_zsmul, LinearMap.smul_apply] at e
  exact e

section LiftAssoc

local instance (X : ModuleCat.{0} R) :
    Limits.PreservesColimitsOfSize.{0, 0} ((curriedTensor (ModuleCat.{0} R)).flip.obj X) :=
  have : Limits.PreservesColimitsOfSize.{0, 0} (tensorLeft X) := inferInstance
  ⟨fun {J} _ => Limits.preservesColimitsOfShape_of_natIso (J := J)
    (NatIso.ofComponents (fun Y => β_ X Y)
      (by intros; simp [BraidedCategory.braiding_naturality_right]) :
      tensorLeft X ≅ (curriedTensor (ModuleCat.{0} R)).flip.obj X)⟩

theorem lift_assoc_tmul (K L M : SuperComplex.Lift.{0} R) (i j k ij jk n : ULift.{0} ℤ)
    (hij : i + j = ij) (hjk : j + k = jk) (h : ij + k = n) (h' : i + jk = n)
    (x : K.X i) (y : L.X j) (z : M.X k) :
    ((α_ K L M).hom.f n).hom
        ((HomologicalComplex.ιTensorObj (K ⊗ L) M ij k n h).hom
          ((HomologicalComplex.ιTensorObj K L i j ij hij).hom (x ⊗ₜ[R] y) ⊗ₜ[R] z)) =
      (HomologicalComplex.ιTensorObj K (L ⊗ M) i jk n h').hom
        (x ⊗ₜ[R] (HomologicalComplex.ιTensorObj L M j k jk hjk).hom (y ⊗ₜ[R] z)) := by
  subst hij hjk
  have key := GradedObject.Monoidal.ιTensorObj₃'_associator_hom K.X L.X M.X i j k n h
  rw [GradedObject.Monoidal.ιTensorObj₃'_eq _ _ _ _ _ _ _ _ (i + j) rfl,
    GradedObject.Monoidal.ιTensorObj₃_eq _ _ _ _ _ _ _ _ (j + k) rfl] at key
  exact congrArg (fun φ => φ.hom ((x ⊗ₜ[R] y) ⊗ₜ[R] z)) key

end LiftAssoc

theorem assoc_hom_f (K L M : SuperComplex R) (n : ℤ) :
    (α_ K L M).hom.f n = (α_ (toL K) (toL L) (toL M)).hom.f (up0 n) := by
  change (((𝟙 (toL K ⊗ toL L) ▷ toL M) ≫ (α_ (toL K) (toL L) (toL M)).hom ≫
    (toL K ◁ 𝟙 (toL L ⊗ toL M))).f (up0 n)) = _
  rw [MonoidalCategory.id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp,
    Category.comp_id]

theorem assoc_tensorElem (K L M : SuperComplex R) (i j k ij jk n : ℤ) (hij : i + j = ij)
    (hjk : j + k = jk) (h : ij + k = n) (h' : i + jk = n) (x : K.X i) (y : L.X j) (z : M.X k) :
    ((α_ K L M).hom.f n).hom
        (tensorElem (K ⊗ L) M ij k n h (tensorElem K L i j ij hij x y) z) =
      tensorElem K (L ⊗ M) i jk n h' x (tensorElem L M j k jk hjk y z) := by
  rw [assoc_hom_f]
  exact lift_assoc_tmul (toL K) (toL L) (toL M) (up0 i) (up0 j) (up0 k) (up0 ij) (up0 jk)
    (up0 n) (ULift.ext _ _ hij) (ULift.ext _ _ hjk) (ULift.ext _ _ h) (ULift.ext _ _ h')
    x y z

end ImplicitAtlas.Full.FA.SystemLift
