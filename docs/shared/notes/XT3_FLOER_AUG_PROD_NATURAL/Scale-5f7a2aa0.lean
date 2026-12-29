import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.Natural.Factor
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

theorem factor_at {B C U : HA.ComplexOf R} (f : B ⟶ U) (g : B ⟶ C)
    (k : C ⟶ U) (w : ℤ) (hf : f = w • (g ≫ k)) (n : ℤ) (x : B.X n) :
    (U.XIsoOfEq (rfl : n=n)).hom.hom ((f.f n).hom x) =
      (w:R) • ((k.f n).hom ((g.f n).hom x)) := by
  rw [hf, zsmul_hom_apply, Int.cast_smul_eq_zsmul]
  rfl

theorem scale_flags {J V W : Type} [Fintype J] [AddCommMonoid V] [AddCommMonoid W]
    [Module R V] [Module R W] (s t u : R) (v : J → R)
    (F : J → V → W) (hF : ∀ j r x, r • F j x = F j ((r:R) • x)) (x : V)
    {y : W} (hy : y = ∑ j, (u * v j) • F j x) :
    s • t • y = ∑ j, v j • F j ((s * t * u) • x) := by
  rw [hy,Finset.smul_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← hF]
  simp only [smul_smul]
  rw [sign_shuffle]
end ImplicitAtlas.Full.FA.AugmentedCoherence.ProdNatural
end
