import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.BlowAtlas
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Gluing.Assembly.Real

/-! Complex manifold structure and a criterion for holomorphic maps into the modification. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.AN ImplicitAtlas.Full.AN.RiemannSphere
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Blowup

variable {E X H : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup H] [NormedSpace ℂ H] [TopologicalSpace X]
  [ChartedSpace H X] [IsManifold 𝓘(ℂ,H) ω X] {A : Window X}

variable {D M : Type} [NormedAddCommGroup D] [NormedSpace ℂ D] [TopologicalSpace M]
  [ChartedSpace D M] {x : M}

namespace AnalyticFrame
variable (B : AnalyticFrame A E H)

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly

instance : IsManifold 𝓘(ℂ,H) ω B.Space := by
  refine manifold_of_transition ?_
  intro e he e' he' z hz hy
  exact contMDiffAt_iff_contDiffAt.mp (B.into_chart (B.from_chart he hz) he' hy)

instance : IsManifold 𝓘(ℝ,H) ∞ B.Space := isManifold_real H B.Space

theorem hol {u : M → B.Space} (h : good (D := D) A H u x) :
    ContMDiffAt 𝓘(ℂ,D) 𝓘(ℂ,H) ω u x := by
  let e := chartAt H (u x)
  have he : e ∈ B.charts := chart_mem_atlas H (u x)
  have hu : u x ∈ e.source := mem_chart_source H (u x)
  have hh := B.into_chart h he hu
  have hi : ContMDiffAt 𝓘(ℂ,H) 𝓘(ℂ,H) ω e.symm (e (u x)) :=
    (contMDiffOn_chart_symm (I := 𝓘(ℂ,H)) (x := u x)).contMDiffAt
      (e.open_target.mem_nhds (e.map_source hu))
  have hv : ∀ᶠ y in 𝓝 x, u y ∈ e.source := by
    rcases he with ⟨c,hc,hce⟩|⟨j,hje⟩
    · rw [hce] at hu ⊢
      have h₁ : ∀ᶠ y in 𝓝 x, A.down (u y) ∈ A.centreᶜ :=
        h.1.continuousAt (A.free_open.mem_nhds hu.1)
      have h₂ : ∀ᶠ y in 𝓝 x, A.down (u y) ∈ c.source :=
        h.1.continuousAt (c.open_source.mem_nhds hu.2)
      exact h₁.and h₂
    rw [hje] at hu ⊢
    have h₁ : ∀ᶠ y in 𝓝 x, A.down (u y) ∈ A.inner :=
      h.1.continuousAt (A.inner_open.mem_nhds hu.1)
    have h₂ : ∀ᶠ y in 𝓝 x, A.line (u y) ∈ (sphere j).source :=
      (h.2 hu.1).continuousAt ((sphere j).open_source.mem_nhds hu.2)
    exact h₁.and h₂
  refine (hi.comp x hh).congr_of_eventuallyEq ?_
  filter_upwards [hv] with y hy
  exact (e.left_inv hy).symm

theorem hol_down : ContMDiff 𝓘(ℂ,H) 𝓘(ℂ,H) ω (fun p : B.Space => A.down p) := by
  intro p
  let e := chartAt H p
  have he : e ∈ B.charts := chart_mem_atlas H p
  have hp : p ∈ e.source := mem_chart_source H p
  have hu := (B.from_chart he (e.map_source hp)).1
  have hc : ContMDiffAt 𝓘(ℂ,H) 𝓘(ℂ,H) ω e p :=
    (contMDiffOn_chart (I := 𝓘(ℂ,H)) (x := p)).contMDiffAt (e.open_source.mem_nhds hp)
  refine (hu.comp p hc).congr_of_eventuallyEq ?_
  filter_upwards [e.open_source.mem_nhds hp] with y hy
  exact congrArg A.down (e.left_inv hy).symm

end AnalyticFrame
end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Blowup
