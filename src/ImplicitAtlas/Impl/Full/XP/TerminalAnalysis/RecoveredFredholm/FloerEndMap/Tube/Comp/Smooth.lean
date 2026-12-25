import Mathlib
import ImplicitAtlas.Specs.Full.EL.NormalizedSobolev
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp.Smooth.Input
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp.Smooth.Chain
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp.Smooth.Output

noncomputable section
open ImplicitAtlas.Full.EL MeasureTheory Filter
open scoped ContDiff ENNReal Topology
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp
theorem smoothCompositionBound :
  ∀ (n m k : ℕ) (hk : 4 ≤ k) (U V : Set PlaneCoord) (hU : IsOpen U) (hV : IsOpen V)
    (hVU : IsChartRelCompact V U) (Φ : ℝ × (Fin n → ℝ) → Fin m → ℝ)
    (hΦ : ContDiff ℝ ∞ Φ) (hcs : HasCompactSupport Φ) (R : ℝ≥0∞) (hR : R ≠ ⊤),
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : PlaneCoord → Fin n → ℝ, ContDiff ℝ ∞ f →
      (∑ i, chartSobolevENorm U k 2 (fun y => f y i)) ≤ R →
      (∀ j, IsChartSobolev V k 2 (fun y => Φ (y 0, f y) j)) ∧
      (∑ j, chartSobolevENorm V k 2 (fun y => Φ (y 0, f y) j)) ≤ C := by
  intro n m k hk U V hU hV hVU Φ hΦ hcs R hR
  obtain ⟨L,hL,B,hB,hInput⟩ := smoothInputBounds n k hk U V hU hV hVU R hR
  obtain ⟨A,hA,hChain⟩ := smoothChainPointwise n m k hk Φ hΦ hcs L hL
  have hVfin : volume V ≠ ⊤ :=
    ((measure_mono subset_closure).trans_lt hVU.1.measure_lt_top).ne
  obtain ⟨C,hC,hOutput⟩ := smoothOutputBounds n m k V hV hVfin A B hA hB
  refine ⟨C,hC,?_⟩
  intro f hf hN
  obtain ⟨hg,hlo,hhi⟩ := hInput f hf hN
  let g : PlaneCoord → ℝ × (Fin n → ℝ) := fun y => (y 0, f y)
  have hgs : ContDiff ℝ ∞ g := hg
  have hus : ContDiff ℝ ∞ (Φ ∘ g) := hΦ.comp hgs
  exact hOutput g (Φ ∘ g) hgs hus hhi (fun x hx r hr =>
    hChain g hgs x (hlo x hx) r hr)

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp
end
