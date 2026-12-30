import ImplicitAtlas.Impl.Full.GW.VerticalRegularity.Charts
import ImplicitAtlas.Impl.Full.GW.VerticalModel.Main

open ImplicitAtlas.Full ImplicitAtlas.Full.GW
open scoped Manifold ContDiff

theorem verify_XT3_GW_VERTICAL_MODEL
    {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
    {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X} {ι : Type} [Fintype ι]
    {α : ι → ThickeningDatum g n atlas J} (a : ThickenedMap J β α)
    (H : Vertical.Cover a) (k : ℕ) (p : ℝ) (h : EL.evaluationOrder k 1 p) :
    ∃ M : Vertical.Model a k p, M.H = H :=
  ImplicitAtlas.Full.GW.Vertical.exists_model a H k p h
