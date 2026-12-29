import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.FModule.Tensor
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.FModule.EZAssoc
noncomputable section

open CategoryTheory MonoidalCategory
namespace ImplicitAtlas.Full.FA.AugmentedCoherence.FM
open AugmentedFlow ResolutionPinning

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {D : FlowCategoryDiagram Z P}
  {A : CornerAtlas D} [∀ t, Finite (A.index t)] {R : Type} [CommRing R]
  {data : AugmentationData A R}

open FreeResolution
open scoped TensorProduct
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Associator
set_option maxHeartbeats 2000000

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

theorem triple_ext_at {K L M : SuperComplex R} {n : ℤ} {B : ModuleCat.{0} R}
    {f g : ((K ⊗ L) ⊗ M).X n ⟶ B}
    (h : ∀ i j k (e : i+j+k=n) (x : K.X i) (y : L.X j) (z : M.X k),
      f.hom (tensorElem (K ⊗ L) M (i+j) k n e (tensorElem K L i j (i+j) rfl x y) z) =
      g.hom (tensorElem (K ⊗ L) M (i+j) k n e (tensorElem K L i j (i+j) rfl x y) z)) :
    f = g := by
  refine tensor_ext_at fun ij k e w z => ?_
  let φ : (K ⊗ L).X ij ⟶ ((K ⊗ L) ⊗ M).X n := ModuleCat.ofHom
    (((SuperComplex.toLift (K ⊗ L)).ιTensorObj (SuperComplex.toLift M)
      (ULift.up ij) (ULift.up k) (ULift.up n) (ULift.ext _ _ e)).hom.comp
        ((TensorProduct.mk R ((K ⊗ L).X ij) (M.X k)).flip z))
  have hh : φ ≫ f = φ ≫ g := by
    refine tensor_ext_at fun i j hij x y => ?_
    subst ij
    exact h i j k e x y z
  exact congrArg (fun a => a.hom w) hh

theorem compareAssoc (K L M : SuperComplex R) :
    compareTensor (K ⊗ L) M ≫ HA.tensorMap (compareTensor K L) (𝟙 M) ≫
        (assocIso K L M).hom =
      (α_ K L M).hom ≫ compareTensor K (L ⊗ M) ≫ HA.tensorMap (𝟙 K) (compareTensor L M) := by
  refine HomologicalComplex.hom_ext _ _ fun n => triple_ext_at fun i j k h x y z => ?_
  have h' : i+(j+k)=n := by omega
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
    SystemLift.assoc_tensorElem K L M i j k (i+j) (j+k) n rfl rfl h h', compareTensor,
    compareAt_apply]
  change fwdAux K L M n (HA.tensorMapAux (compareTensor K L) (𝟙 M) n
      (HA.tensorIn _ _ n (i+j) k h (tensorElem K L i j (i+j) rfl x y ⊗ₜ[R] z))) =
    HA.tensorMapAux (𝟙 K) (compareTensor L M) n
      (HA.tensorIn _ _ n i (j+k) h' (x ⊗ₜ[R] tensorElem L M j k (j+k) rfl y z))
  rw [HA.tensorMapAux_in, HA.tensorMapAux_in]
  simp only [compareTensor, compareAt_apply, HomologicalComplex.id_f, ModuleCat.hom_id,
    LinearMap.id_apply]
  exact fwdAux_gen K L M n _ i j k _ rfl h rfl h' x y z

theorem compareAssociative {K L M U V W : SuperComplex R}
    (a : HA.tensorCx K L ⟶ U) (b : HA.tensorCx U M ⟶ W)
    (c : HA.tensorCx L M ⟶ V) (d : HA.tensorCx K V ⟶ W)
    (h : HA.tensorMap a (𝟙 M) ≫ b = (assocIso K L M).hom ≫ HA.tensorMap (𝟙 K) c ≫ d) :
    ((compareTensor K L ≫ a) ▷ M) ≫ compareTensor U M ≫ b =
      (α_ K L M).hom ≫ (K ◁ (compareTensor L M ≫ c)) ≫ compareTensor K V ≫ d := by
  rw [← tensorHom_id, ← id_tensorHom, ← Category.assoc _ (compareTensor U M),
    ← Category.assoc _ (compareTensor K V), compareTensor_natural, compareTensor_natural,
    ezComposeLeft, ezComposeRight]
  simp only [Category.assoc, h]
  rw [← Category.assoc _ (HA.tensorMap (compareTensor K L) (𝟙 M)),
    ← Category.assoc _ (assocIso K L M).hom, Category.assoc _ _ (assocIso K L M).hom,
    compareAssoc]
  simp only [Category.assoc]

end ImplicitAtlas.Full.FA.AugmentedCoherence.FM
end
