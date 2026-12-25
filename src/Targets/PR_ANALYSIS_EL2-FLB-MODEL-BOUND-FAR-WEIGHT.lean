import Mathlib
import ImplicitAtlas.Specs.Full.EL.FloerSectionModels
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Bound.FarWeight

noncomputable section
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL MeasureTheory Filter Set
open scoped Manifold ContDiff ENNReal Topology
theorem verify_weight :
  ∀ (n a l m : ℕ), 4 ≤ m → ∀ (δ N R : ℝ), 0 ≤ δ → 0 ≤ N → N ≤ R →
  ∀ (h : PlaneCoord → Fin n → ℝ) (W K : Set (ℝ × (Fin n → ℝ))),
    IsOpen W → IsCompact K → K ⊆ W →
  ∀ (Φ : ℝ × (Fin n → ℝ) → (Fin a → ℝ) →L[ℝ] (Fin l → ℝ)),
    ContDiffOn ℝ ∞ Φ W → IsFloerTail m δ N h → ContinuousOn h (endStrip R) →
    (∀ y ∈ endStrip R, -1 ≤ y 0 → y 0 ≤ 2 → (y 0, h y) ∈ K) →
    Function.Periodic (fun y => Φ (y 0, h y)) (planeDir 0) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : PlaneCoord → Fin a → ℝ) (q : PlaneCoord → Fin l → ℝ),
      IsFloerTail m δ N g →
      (∀ y ∈ endStrip R, q y = Φ (y 0, h y) (g y)) →
      IsFloerTail m δ (R + 1) q ∧
      floerTailNorm m δ (R + 1) q ≤ C * floerTailNorm m δ N g :=
  ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Bound.farWeightedMultiplier
