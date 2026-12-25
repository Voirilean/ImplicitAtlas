import Mathlib
import ImplicitAtlas.Specs.Full.EL.FloerSectionModels
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Bound.FarGeometry

noncomputable section
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL MeasureTheory Filter Set
open scoped Manifold ContDiff ENNReal Topology
theorem verify_geo :
  ∀ (x : FloerOperatorDatum) (c c' : FloerNormChoice x.raw) (m : ℕ), 4 ≤ m → m ≤ x.raw.k →
  ∀ b : Bool, ∃ (R : ℝ) (W K : Set (ℝ × (Fin (c.tube b).n → ℝ)))
    (Φ : ℝ × (Fin (c.tube b).n → ℝ) → (Fin (c.tube b).n → ℝ) →L[ℝ] (Fin (c'.tube b).n → ℝ)),
    c.cut ≤ R ∧ c'.cut ≤ R ∧ IsOpen W ∧ IsCompact K ∧ K ⊆ W ∧
    ContDiffOn ℝ ∞ Φ W ∧
    IsFloerTail m x.raw.δ c.cut (x.raw.map.logAt b (c.tube b)) ∧
    ContinuousOn (x.raw.map.logAt b (c.tube b)) (endStrip R) ∧
    (∀ y ∈ endStrip R, -1 ≤ y 0 → y 0 ≤ 2 →
      (y 0, x.raw.map.logAt b (c.tube b) y) ∈ K) ∧
    Function.Periodic (fun y => Φ (y 0, x.raw.map.logAt b (c.tube b) y)) (planeDir 0) ∧
    (∀ f : FloerAlong x.raw, ∀ y ∈ endStrip R,
      x.raw.tubeExpr b (c'.tube b) f y =
        Φ (y 0, x.raw.map.logAt b (c.tube b) y) (x.raw.tubeExpr b (c.tube b) f y)) :=
  ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Bound.farGeometry
