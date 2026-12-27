import ImplicitAtlas.Specs.ChartData
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Atlas.IFT

open scoped Manifold ContDiff Topology
open ImplicitAtlas

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000

/-- 半空间上的隐函数定理：横截零点集的带边局部坐标 -/
theorem verify_XT3_STEENROD_EULER_DATA_HOMOTOPY_ATLAS_IFT :
  ∀ (V Q R : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    [NormedAddCommGroup R] [NormedSpace ℝ R] [FiniteDimensional ℝ R]
    (U : Set (V × ℝ)), IsOpen U → ∀ (G : V × ℝ → R),
    ContDiffOn ℝ ∞ G (U ∩ {z | 0 ≤ z.2}) →
    ∀ (v₀ : V) (hU : (v₀, (0 : ℝ)) ∈ U) (h₀ : G (v₀, 0) = 0) (q : V →L[ℝ] Q),
    Function.Surjective q →
    (∀ w : R, ∃ v : V, q v = 0 ∧
      fderivWithin ℝ G (U ∩ {z | 0 ≤ z.2}) (v₀, 0) (v, 0) = w) →
    ∀ (m : ℕ), (m : ℤ) = (Module.finrank ℝ V : ℤ) - Module.finrank ℝ R - Module.finrank ℝ Q →
    ∃ e : PartialHomeomorph {z : V × ℝ // z ∈ U ∧ 0 ≤ z.2 ∧ G z = 0}
        ((Set.Ici (0 : ℝ) × VFC.Rn m) × Q),
      (⟨(v₀, 0), hU, le_refl _, h₀⟩ : {z : V × ℝ // z ∈ U ∧ 0 ≤ z.2 ∧ G z = 0}) ∈ e.source ∧
      ∀ z ∈ e.source, (e z).2 = q z.val.1 ∧ (e z).1.1.val = z.val.2 :=
  @ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Atlas.IFT.proved
