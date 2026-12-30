import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverFibre

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.DM.Impl.Deformation
open ImplicitAtlas.Full.DM.Impl.Deformation.SchifferPoints
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ,ℂ) ω M] [CompactSpace M] [ConnectedSpace M]

open RiemannRoch

def localFunc (f : M → ℂ) (x : M) (z : ℂ) := f ((chartAt ℂ x).symm z)
def df (f : M → ℂ) (x : M) := deriv (localFunc f x) (chartAt ℂ x x)

variable {p : M} {f : M → ℂ} {d : ℕ}

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] in
theorem Pole.coeff_df (hf : Pole f p d) {x : M} {z : ℂ}
    (hz : z ∈ (chartAt ℂ x).target) (hne : (chartAt ℂ x).symm z ≠ p) :
    coeff 1 (df f) x z = deriv (localFunc f x) z := by
  obtain ⟨u,hu⟩ : ∃ u, (chartAt ℂ x).symm z = u := ⟨_,rfl⟩
  have hzu : z ∈ chartDom x u := ⟨hz,by rw [Set.mem_preimage,hu];exact mem_chart_source ℂ u⟩
  have hτ : chartTrans x u z = chartAt ℂ u u := by rw [chartTrans,hu]
  have hd : DifferentiableAt ℂ (localFunc f u) (chartTrans x u z) := by
    rw [hτ]
    exact (hf.2.2 u (hu ▸ hne)).differentiableAt
  have he : localFunc f u ∘ chartTrans x u =ᶠ[𝓝 z] localFunc f x := by
    filter_upwards [(isOpen_chartDom x u).mem_nhds hzu] with w hw
    exact congrArg f ((chartAt ℂ u).left_inv hw.2)
  rw [← he.deriv_eq,deriv_comp z hd (differentiableAt_chartTrans hzu),coeff,
    factor_trans hzu,hτ,chartFactor_center,one_mul,zpow_one,hu]
  rfl

theorem analytic_derivative {u : ℂ → ℂ} {c : ℂ} (hu : AnalyticAt ℂ u c) :
    AnalyticAt ℂ (deriv u) c := by
  obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff_ball.mp hu.eventually_analyticAt
  have h : AnalyticOnNhd ℂ u (Metric.ball c r) := hb
  exact h.deriv _ (Metric.mem_ball_self hr)

omit [CompactSpace M] [ConnectedSpace M] in
theorem Pole.df_regular (hf : Pole f p d) (x : M) (hx : x ≠ p) :
    AnalyticAt ℂ (coeff 1 (df f) x) (chartAt ℂ x x) := by
  have ha : AnalyticAt ℂ (localFunc f x) (chartAt ℂ x x) := hf.2.2 x hx
  have htx := mem_chart_target ℂ x
  have hn := ((chartAt ℂ x).continuousAt_symm htx).eventually_ne
    (show (chartAt ℂ x).symm (chartAt ℂ x x) ≠ p by
      rw [(chartAt ℂ x).left_inv (mem_chart_source ℂ x)]
      exact hx)
  refine (analytic_derivative ha).congr ?_
  filter_upwards [(chartAt ℂ x).open_target.mem_nhds htx,hn] with z hz h
  exact (hf.coeff_df hz h).symm

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
