import ImplicitAtlas.Specs.Full.EL.AsymptoticAnalysis
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay.Maximum
noncomputable section
open MeasureTheory ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open scoped ContDiff Manifold RealInnerProductSpace
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay
theorem verify_PR_ANALYSIS_EL2_ASY_DECAY_MAX  (r : CylinderRegion) (hr : ∀ a b, r = .finite a b → a < b)
    (g : ℝ → ℝ) (μ gap : ℝ) (hg : 0 < gap)
    (hn : ∀ s, 0 ≤ g s)
    (hc : ContinuousOn (fun s => (g s)^2) ({s : ℝ | !₂[0,s] ∈ cylinderDomain r}))
    (hs : ContDiffOn ℝ 2 (fun s => (g s)^2) (interior ({s : ℝ | !₂[0,s] ∈ cylinderDomain r})))
    (hb : ∃ B : ℝ, ∀ s ∈ ({s : ℝ | !₂[0,s] ∈ cylinderDomain r}), g s ≤ B)
    (hd : ∀ s ∈ interior ({s : ℝ | !₂[0,s] ∈ cylinderDomain r}),
      (2 * max μ (1/2) * gap)^2 * (g s)^2 ≤ deriv (deriv (fun s => (g s)^2)) s) :
    ∀ s ∈ ({s : ℝ | !₂[0,s] ∈ cylinderDomain r}), g s ≤
      r.decayBound μ gap s
        (match r with | .positive a => g a | .negative _ => 0 | .finite a _ => g a)
        (match r with | .positive _ => 0 | .negative b => g b | .finite _ b => g b) :=
  scalarDecay r hr g μ gap hg hn hc hs hb hd
end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay
