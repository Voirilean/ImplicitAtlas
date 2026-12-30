import ImplicitAtlas.Impl.Full.GW.VerticalRegularity.Charts
import ImplicitAtlas.Impl.Full.GW.VerticalCover.Main

open ImplicitAtlas.Full ImplicitAtlas.Full.GW
open scoped Manifold ContDiff

theorem verify_XT3_GW_VERTICAL_COVER
    {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
    {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X} {ι : Type} [Fintype ι]
    {α : ι → ThickeningDatum g n atlas J} (a : ThickenedMap J β α) :
    ∃ H : Vertical.Cover a,
      (∀ i, ∃ z : a.domain.curve.N,
        (H.coord i).source ⊆ (chartAt ℂ z).source ∧
        Set.EqOn (H.coord i) (fun x => Complex.orthonormalBasisOneI.repr (chartAt ℂ z x))
          (H.coord i).source ∧
        H.center i = a.u (a.domain.curve.ν z)) ∧
      ∀ i, ∃ (c : EL.PlaneCoord) (r R : ℝ), 0 < r ∧ r < R ∧ H.core i = Metric.ball c r ∧
        Metric.closedBall c R ⊆ (H.coord i).target ∧
        ∀ y ∈ Metric.closedBall c R,
          a.u (a.domain.curve.ν ((H.coord i).symm y)) ∈ (chartAt V (H.center i)).source :=
  ImplicitAtlas.Full.GW.Vertical.exists_cover a
