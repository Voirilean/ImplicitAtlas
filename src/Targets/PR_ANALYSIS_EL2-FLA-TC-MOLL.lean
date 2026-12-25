import Mathlib
import ImplicitAtlas.Specs.Full.EL.NormalizedSobolev
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp.Mollify
noncomputable section
open ImplicitAtlas.Full.EL MeasureTheory Filter
open scoped ContDiff ENNReal Topology
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp
theorem verify_FLA_TC_MOLL (n k : ℕ) (U V : Set PlaneCoord) (hU : IsOpen U) (hV : IsOpen V) (hVU : IsChartRelCompact V U)
    (R : ℝ≥0∞) (hR : R ≠ ⊤) (f : PlaneCoord → Fin n → ℝ) (hf : ContinuousOn f U)
    (hnorm : (∑ i, chartSobolevENorm U k 2 (fun y => f y i)) ≤ R) :
    ∃ fs : ℕ → PlaneCoord → Fin n → ℝ,
      (∀ a, ContDiff ℝ ∞ (fs a)) ∧
      (∀ a, (∑ i, chartSobolevENorm V k 2 (fun y => fs a y i)) ≤ R) ∧
      (∀ i, Tendsto (fun a => eLpNorm (fun y => fs a y i - f y i) 2 (volume.restrict V)) atTop (𝓝 0)) :=
  compositionMollify n k U V hU hV hVU R hR f hf hnorm

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp
