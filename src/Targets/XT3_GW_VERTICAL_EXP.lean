import ImplicitAtlas.Impl.Full.GW.VerticalRegularity.Charts
import ImplicitAtlas.Impl.Full.GW.VerticalExp.Main

open ImplicitAtlas.Full ImplicitAtlas.Full.GW
open scoped Manifold ContDiff

theorem verify_XT3_GW_VERTICAL_EXP
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {X : Type} [TopologicalSpace X] [ChartedSpace V X] [IsManifold 𝓘(ℝ, V) ∞ X]
    [CompactSpace X] [T2Space X] :
    ∃ exp : ∀ x : X, TangentSpace 𝓘(ℝ, V) x → X,
      (∀ x, exp x 0 = x) ∧
      (∃ O : Set (TangentBundle 𝓘(ℝ, V) X), IsOpen O ∧
        (∀ x : X, (⟨x, 0⟩ : TangentBundle 𝓘(ℝ, V) X) ∈ O) ∧
        ContMDiffOn 𝓘(ℝ, V).tangent 𝓘(ℝ, V) ∞
          (fun t : TangentBundle 𝓘(ℝ, V) X => exp t.1 t.2) O) ∧
      ∀ x v, mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (fun w : V => exp x w) 0 v = (v : V) :=
  ImplicitAtlas.Full.GW.Vertical.exists_localAddition
