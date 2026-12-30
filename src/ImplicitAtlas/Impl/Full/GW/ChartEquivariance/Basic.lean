import ImplicitAtlas.Impl.Full.GW.ChartEquivariance.Topology
import ImplicitAtlas.Impl.Full.GW.ChartEquivariance.Regular

/-!
# Pardon Def. 9.2.4 · Group action, coordinate continuity, and invariance of regular locus

Combines `Topology` (`act_continuous`, `coord_continuous`) and `Regular` (`reg_act`)
to satisfy `XT3_GW_CHART_EQUIVARIANCE`.
-/

noncomputable section

open scoped Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.GW

namespace ImplicitAtlas.Impl.Full.GW.ChartEquivariance.Basic

theorem proved :
    ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {X : Type} [TopologicalSpace X]
      [ChartedSpace V X] (W : ClosedSymplectic V X) (D : GraphMetrics X) (atlas : ThickeningAtlas)
      (J : TameJ W) (β : H₂ X) (g n : ℕ) (Idx : Type) [DecidableEq Idx]
      (data : Idx → ThickeningDatum g n atlas J)
      (hs : ∀ I : Finset Idx, Small.{0} (GWSpace data β I))
      (τ : ∀ I : Finset Idx, TopologicalSpace (GWSpace data β I)),
      (∀ I, Vertical.TopologyFor D (τ I)) →
      (∀ (I : Finset Idx) (γ : GA.Gamma (gwLabels data) I),
        @Continuous _ _ (chartTop data β hs τ I) (chartTop data β hs τ I)
          (chartAct data β hs I γ)) ∧
      (∀ (I : Finset Idx) (a : ↥I), @Continuous _ _ (chartTop data β hs τ I)
        (inferInstanceAs (TopologicalSpace
          (EuclideanSpace ℝ (Fin (Module.finrank ℝ (data a.val).obstruction.E)))))
        (chartCoord data β hs I a)) ∧
      (∀ (I : Finset Idx) (γ : GA.Gamma (gwLabels data) I)
        (y : ChartSpace data β hs I), y ∈ chartReg data β hs I →
          chartAct data β hs I γ y ∈ chartReg data β hs I) :=
  fun _W _D _atlas _J _β _g _n _Idx _ _data _hs _τ hτ =>
    ⟨act_continuous hτ, coord_continuous hτ, reg_act⟩

end ImplicitAtlas.Impl.Full.GW.ChartEquivariance.Basic
