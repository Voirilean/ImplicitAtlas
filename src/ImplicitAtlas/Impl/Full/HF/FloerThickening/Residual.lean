import ImplicitAtlas.Specs.Full.HF.FloerThickening
import ImplicitAtlas.Impl.Full.AN.LocalEquations.Basic

/-!
# Comparison of the thickened `∂̄`-operator (10.2.1) with `AN.floerResidual` (card HF04)

Pardon (10.2.1), (10.3.1), (C.1.1): at a point where the cylinder coordinate is holomorphic, the `M`-component
of `∂̄u = ½ (du + J ∘ du ∘ j)` for the upper triangular `J` of (10.2.1) equals the residual
`floerResidual` of the local equation (C.1.1) with `L = 0`, `dt = -(1/4π) dt` and `Xh` the Hamiltonian
vector field, as stated in `ResidualMatchesAN`.
-/

noncomputable section
open scoped Manifold ContDiff
namespace ImplicitAtlas.Full.HF

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {B : Type} [TopologicalSpace B] {I : ModelWithCorners ℝ E B}
  {M : Type} [TopologicalSpace M] [ChartedSpace B M]
  {symp : AN.SymplecticStructure I M} {n : ℕ} {σ : AN.FloerHamiltonianSimplex symp n}
  {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}

theorem rawResidualMatchesAN {k : ℕ} (a : FloerTrajectoryData σ γm γp k) : RawResidualMatchesAN a := by
  intro x hhol
  rw [ImplicitAtlas.Impl.Full.AN.LocalEquations.floerResidual_apply']
  have h1 := hhol x.2
  unfold FloerTrajectoryData.dbar AN.antilinearPart
  simp only [floerJ, cylinderJ, cylinderA, cylinderTangentJ, h1, Prod.smul_fst, Prod.fst_add,
    AN.FloerSmoothBuilding.value, map_add, map_smul, map_sub, map_neg, map_zero, add_zero]
  module

/-- The solved-trajectory version follows by restricting the raw operator. -/
theorem residualMatchesAN {k : ℕ} (a : FloerTrajectory σ γm γp k) : ResidualMatchesAN a :=
  rawResidualMatchesAN a.toData

end ImplicitAtlas.Full.HF
end
