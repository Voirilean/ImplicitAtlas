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

end ImplicitAtlas.Full.FA.AugmentedCoherence.ProdNatural
end
