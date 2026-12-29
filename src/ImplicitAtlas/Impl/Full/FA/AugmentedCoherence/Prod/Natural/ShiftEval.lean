import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.Natural.Vertex
open CategoryTheory
open scoped TensorProduct DirectSum Classical
noncomputable section
namespace ImplicitAtlas.Full.FA.AugmentedCoherence.ProdNatural
open ImplicitAtlas.Full ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.VA.ExteriorDual ImplicitAtlas.Full.FA.CycleProduct
open ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.FA.AugmentedCoherence Enlarge FaceObs

set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 1000000
variable (R : Type) [CommRing R]
variable {R}
/- Evaluation under the integral sign, as in Prod.SStar.Main. -/
theorem zsmul_hom_apply
    {C D : HA.ComplexOf R} (z : ℤ) (f : C ⟶ D) (n : ℤ) (x : C.X n) :
    (((z • f).f n).hom x) = z • ((f.f n).hom x) := by
  have h1 : (z • f).f n = z • f.f n :=
    (HomologicalComplex.eval (ModuleCat.{0} R) (ComplexShape.up ℤ) n).map_zsmul
  rw [h1]; clear h1
  induction z using Int.induction_on with
  | hz => simp
  | hp k hk =>
    rw [add_zsmul, one_zsmul, add_zsmul, one_zsmul, ModuleCat.hom_add, LinearMap.add_apply, hk]
  | hn k hk =>
    rw [sub_zsmul, one_zsmul, sub_zsmul, one_zsmul,
      ModuleCat.hom_add, ModuleCat.hom_neg, LinearMap.add_apply, LinearMap.neg_apply, hk]

theorem shifted_apply {B C U : HA.ComplexOf R} (a b c : ℤ) (hc : a+b = -1+c)
    (f : HA.tensorCx B C ⟶ U) (i j n : ℤ) (h : i+j=n)
    (x : B.X (i-a)) (y : C.X (j-b)) :
    ((shiftTensor a b B C ≫ shiftMap f (a+b) ≫ shiftCast (-1) c (a+b) hc U).f n).hom
        (HA.tensorIn (shiftCx a B) (shiftCx b C) n i j h (x ⊗ₜ[R] y)) =
      HA.shiftSign R (a * (j-b)) •
        (U.XIsoOfEq (show n-(a+b)=n-(-1)-c by omega)).hom.hom
        ((f.f (n-(a+b))).hom
          (HA.tensorIn B C (n-(a+b)) (i-a) (j-b) (by omega) (x ⊗ₜ[R] y))) := by
  change (U.XIsoOfEq (show n-(a+b)=n-(-1)-c by omega)).hom.hom
    ((f.f (n-(a+b))).hom (shiftTensorAux a b B C n
      (HA.tensorIn (shiftCx a B) (shiftCx b C) n i j h (x ⊗ₜ[R] y)))) = _
  rw [shiftTensorAux_in,map_smul,map_smul]

theorem sign_shuffle (s t u v : R) : s * (t * (u * v)) = v * (s * t * u) := by
  rw [mul_comm v, mul_assoc (s*t), mul_assoc s]
end ImplicitAtlas.Full.FA.AugmentedCoherence.ProdNatural
end
