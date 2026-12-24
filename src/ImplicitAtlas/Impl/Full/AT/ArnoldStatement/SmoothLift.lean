import ImplicitAtlas.Impl.Full.AT.ArnoldStatement.Coordinates

noncomputable section
open scoped Classical Manifold ContDiff Topology
namespace ImplicitAtlas.Full.AT
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace E X]
  [IsManifold 𝓘(ℝ, E) ∞ X]

/-- Chartwise smoothness of the raw real-time Hamiltonian gives
actual joint manifold smoothness on real time times the manifold. -/
theorem at_realHamiltonian_smooth (H : ℝ → X → ℝ) (h : periodicHamiltonian E H) :
    ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,E)) 𝓘(ℝ,ℝ) ∞ (fun z : ℝ × X => H z.1 z.2) := by
  rintro ⟨t,x⟩
  have hx := mem_chart_source E x
  have hy := (chartAt E x).map_source hx
  have hs := h.2 x t (chartAt E x x) hy
  rw [contMDiffAt_iff]
  refine ⟨?_,?_⟩
  · have hc : ContinuousAt (fun z : ℝ × X => (z.1,chartAt E x z.2)) (t,x) :=
      continuousAt_fst.prod (ContinuousAt.comp ((chartAt E x).continuousAt hx) continuousAt_snd)
    have hcomp : ContinuousAt (fun z : ℝ × X => H z.1 ((chartAt E x).symm (chartAt E x z.2))) (t,x) :=
      ContinuousAt.comp (f := fun z : ℝ × X => (z.1,chartAt E x z.2))
        (g := fun z : ℝ × E => H z.1 ((chartAt E x).symm z.2)) (x := (t,x)) hs.continuousAt hc
    apply hcomp.congr_of_eventuallyEq
    have hn : ∀ᶠ z : ℝ × X in 𝓝 (t,x), z.2 ∈ (chartAt E x).source :=
      continuousAt_snd ((chartAt E x).open_source.mem_nhds hx)
    filter_upwards [hn] with z hz
    simp only [Function.comp_def, (chartAt E x).left_inv hz]
  · simpa [extChartAt,Function.comp_def] using hs.contDiffWithinAt

/-- Actual HF Hamiltonian obtained by sign-converting and
descending the raw smooth periodic real-time Hamiltonian. -/
def at_toHF (M : GW.ClosedSymplectic E X) (H : ℝ → X → ℝ)
    (h : periodicHamiltonian E H) : HF.Hamiltonian M where
  value := at_circleHamiltonian H
  smooth := by
    have hs : ContMDiff (𝓘(ℝ,E).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞
        (fun z : X × ℝ => -H z.2 z.1) :=
      ((at_realHamiltonian_smooth H h).comp (contMDiff_snd.prod_mk contMDiff_fst)).neg
    convert hs using 1
    funext z
    exact at_circleHamiltonian_lift H h.1 z.2 z.1

theorem at_toHF_matches (M : GW.ClosedSymplectic E X) (H : ℝ → X → ℝ)
    (h : periodicHamiltonian E H) : ArnoldHamiltonianMatch E H (at_toHF M H h) :=
  fun t x => at_circleHamiltonian_lift H h.1 t x

end ImplicitAtlas.Full.AT
end
