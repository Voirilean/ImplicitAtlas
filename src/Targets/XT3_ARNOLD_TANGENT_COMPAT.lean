import ImplicitAtlas.Specs.Full.AT.HamiltonEquation
import ImplicitAtlas.Impl.Full.AT.ArnoldTangentCompat.Main

open scoped Manifold
open ImplicitAtlas.Full ImplicitAtlas.Full.AT

theorem verify_XT3_ARNOLD_TANGENT_COMPAT :
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : Type) [TopologicalSpace X] [ChartedSpace E X]
    (σ : AN.SymplecticStructure 𝓘(ℝ, E) X)
    (form : LocalTwoForm E X) (H : ℝ → X → ℝ),
    hamiltonFlowTangentBundleCompat E σ form H :=
  @ImplicitAtlas.Full.AT.ArnoldTangentCompat.proved
