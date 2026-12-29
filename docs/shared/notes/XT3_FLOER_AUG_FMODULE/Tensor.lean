import ImplicitAtlas.Specs.Full.FA.ResolutionPinning
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.SStar.ProdComp
import ImplicitAtlas.Impl.Full.FA.CofibrantExists.Props.Algebra
import ImplicitAtlas.Impl.Full.FA.SystemLift.Tensor

/-! Compare the transported super tensor product with the direct sum model of §A.7. -/
noncomputable section

open CategoryTheory MonoidalCategory
open scoped TensorProduct
namespace ImplicitAtlas.Full.FA.AugmentedCoherence.FM

open FreeResolution CofibrantExists
variable {R : Type} [CommRing R] (K L : SuperComplex R)

/-- Include each bidegree summand in the direct sum model without a sign. -/
def compareAt (n : ℤ) : (K ⊗ L).X n ⟶ (HA.tensorCx K L).X n :=
  tdesc (fun i j h => ModuleCat.ofHom (HA.tensorIn K L n i j h))

theorem compareAt_apply (i j n : ℤ) (h : i + j = n) (x : K.X i) (y : L.X j) :
    (compareAt K L n).hom (tensorElem K L i j n h x y) =
      HA.tensorIn K L n i j h (x ⊗ₜ[R] y) :=
  congrArg (fun u => u.hom (x ⊗ₜ[R] y))
    (tι_tdesc (X := K) (Y := L) (A := (HA.tensorCx K L).X n)
      (fun a b e => ModuleCat.ofHom (HA.tensorIn K L n a b e)) i j h)

theorem tensor_ext_at {K L : SuperComplex R} {n : ℤ} {B : ModuleCat.{0} R}
    {f g : (K ⊗ L).X n ⟶ B}
    (h : ∀ i j (e : i + j = n) (x : K.X i) (y : L.X j),
      f.hom (tensorElem K L i j n e x y) = g.hom (tensorElem K L i j n e x y)) :
    f = g := by
  refine t_ext fun i j e => ModuleCat.hom_ext ?_
  exact TensorProduct.ext' (h i j e)

/-- Both models have the same Koszul differential, including in negative degrees. -/
def compareTensor : K ⊗ L ⟶ HA.tensorCx K L where
  f := compareAt K L
  comm' n m h := by
    rw [ComplexShape.up_Rel] at h
    subst m
    rw [HA.tensorCx_d]
    refine tensor_ext_at fun i j e x y => ?_
    change HA.tensorD K L n ((compareAt K L n).hom (tensorElem K L i j n e x y)) =
      (compareAt K L (n+1)).hom (((K ⊗ L).d n (n+1)).hom (tensorElem K L i j n e x y))
    rw [compareAt_apply, HA.tensorD_in, SystemLift.d_tensorElem K L i j n e x y
      (by omega) (by omega), map_add, map_zsmul, compareAt_apply, compareAt_apply,
      ProdSStar.shiftSign_eq_negOnePow, Int.cast_smul_eq_zsmul]
    rfl

variable {K L} {K' L' : SuperComplex R}

theorem compareTensor_natural (f : K ⟶ K') (g : L ⟶ L') :
    (f ⊗ g) ≫ compareTensor K' L' = compareTensor K L ≫ HA.tensorMap f g := by
  refine HomologicalComplex.hom_ext _ _ fun n => tensor_ext_at fun i j h x y => ?_
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
    TwistedRelations.tensorElem_map, compareTensor, compareAt_apply]
  exact (HA.tensorMapAux_in f g n i j h x y).symm

end ImplicitAtlas.Full.FA.AugmentedCoherence.FM
end
