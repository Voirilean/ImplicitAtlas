import Mathlib
import ImplicitAtlas.Specs.Full.EL.NormalizedSobolev
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp.Closed
noncomputable section
open ImplicitAtlas.Full.EL MeasureTheory Filter
open scoped ContDiff ENNReal Topology
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp
theorem verify_FLA_TC_CLOSED (V : Set PlaneCoord) (hV : IsOpen V) (k : ℕ) (C : ℝ≥0∞) (hC : C ≠ ⊤)
    (f : PlaneCoord → ℝ) (fs : ℕ → PlaneCoord → ℝ)
    (hf : Memℒp f 2 (volume.restrict V))
    (hs : ∀ a, IsChartSobolev V k 2 (fs a))
    (hb : ∀ a, chartSobolevENorm V k 2 (fs a) ≤ C)
    (ht : Tendsto (fun a => eLpNorm (fun y => fs a y - f y) 2 (volume.restrict V)) atTop (𝓝 0)) :
    IsChartSobolev V k 2 f ∧ chartSobolevENorm V k 2 f ≤ C :=
  compositionWeakClosed V hV k C hC f fs hf hs hb ht

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp
