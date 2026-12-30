import ImplicitAtlas.Impl.Full.GW.VerticalRegularity.Charts
import ImplicitAtlas.Impl.Full.GW.VerticalCoords.Main

open ImplicitAtlas.Full ImplicitAtlas.Full.GW
open scoped Manifold ContDiff

theorem verify_XT3_GW_VERTICAL_COORDS
    {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
    {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X} {ι : Type} [Fintype ι]
    {α : ι → ThickeningDatum g n atlas J} {a : ThickenedMap J β α}
    {k : ℕ} {p : ℝ} (M : Vertical.Model a k p) :
    letI := J.ac.manifold
    ∃ c : Vertical.Coordinates M, ∃ O : Set (TangentBundle 𝓘(ℝ, V) X), IsOpen O ∧
      (∀ x : X, (⟨x, 0⟩ : TangentBundle 𝓘(ℝ, V) X) ∈ O) ∧
      ContMDiffOn 𝓘(ℝ, V).tangent 𝓘(ℝ, V) ∞
        (fun t : TangentBundle 𝓘(ℝ, V) X => c.exp t.1 t.2) O :=
  ImplicitAtlas.Full.GW.Vertical.exists_coordinates M
