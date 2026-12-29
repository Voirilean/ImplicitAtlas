import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.Natural.Flag
open CategoryTheory
open scoped TensorProduct DirectSum Classical
noncomputable section
namespace ImplicitAtlas.Full.FA.AugmentedCoherence.ProdNatural
open ImplicitAtlas.Full ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.VA.ExteriorDual ImplicitAtlas.Full.FA.CycleProduct
open ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.FA.AugmentedCoherence Enlarge FaceObs

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000
variable (R : Type) [CommRing R]
variable {R}
theorem total_hom_ext {S T : Type} [PartialOrder S] [Fintype S] [PartialOrder T] [Fintype T]
    (F : HA.Diagram R S) (G : HA.Diagram R T) (a b : ℤ)
    {U : HA.ComplexOf R}
    (u v : HA.tensorCx (shiftCx a (HA.totalDiagram F)) (shiftCx b (HA.totalDiagram G)) ⟶ U)
    (H : ∀ (n m k : ℤ) (hmk : m+k=n) (p q : ℕ) (σ : HA.BarFlag S p) (τ : HA.BarFlag T q)
      (x : (HA.flagValue F σ).X (m-a+p)) (y : (HA.flagValue G τ).X (k-b+q)),
      (u.f n).hom (HA.tensorIn (shiftCx a (HA.totalDiagram F)) (shiftCx b (HA.totalDiagram G)) n m k hmk
        (HA.flagSumIn F p (m-a) (HA.flagIn F p (m-a+p) σ x) ⊗ₜ[R]
          HA.flagSumIn G q (k-b) (HA.flagIn G q (k-b+q) τ y))) =
      (v.f n).hom (HA.tensorIn (shiftCx a (HA.totalDiagram F)) (shiftCx b (HA.totalDiagram G)) n m k hmk
        (HA.flagSumIn F p (m-a) (HA.flagIn F p (m-a+p) σ x) ⊗ₜ[R]
          HA.flagSumIn G q (k-b) (HA.flagIn G q (k-b+q) τ y)))) : u = v := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  refine DirectSum.linearMap_ext R fun ⟨⟨m,k⟩,hmk⟩ => ?_
  refine TensorProduct.ext' fun x y => ?_
  change (u.f n).hom (HA.tensorIn (shiftCx a (HA.totalDiagram F)) (shiftCx b (HA.totalDiagram G)) n m k hmk
    (x ⊗ₜ[R] y)) = (v.f n).hom (HA.tensorIn (shiftCx a (HA.totalDiagram F)) (shiftCx b (HA.totalDiagram G)) n m k hmk
    (x ⊗ₜ[R] y))
  induction x using DirectSum.induction_on with
  | H_zero => simp only [map_zero,TensorProduct.zero_tmul]
  | H_plus u v hu hv => simp only [map_add,TensorProduct.add_tmul,hu,hv]
  | H_basic p u =>
    induction u using DirectSum.induction_on with
    | H_zero => simp only [map_zero,TensorProduct.zero_tmul]
    | H_plus u v hu hv => simp only [map_add,TensorProduct.add_tmul,hu,hv]
    | H_basic σ x =>
      induction y using DirectSum.induction_on with
      | H_zero => simp only [map_zero,TensorProduct.tmul_zero]
      | H_plus u v hu hv => simp only [map_add,TensorProduct.tmul_add,hu,hv]
      | H_basic q v =>
        induction v using DirectSum.induction_on with
        | H_zero => simp only [map_zero,TensorProduct.tmul_zero]
        | H_plus u v hu hv => simp only [map_add,TensorProduct.tmul_add,hu,hv]
        | H_basic τ y =>
          exact H n m k hmk p q σ τ x y
end ImplicitAtlas.Full.FA.AugmentedCoherence.ProdNatural
end
