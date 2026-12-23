import ImplicitAtlas.Specs.Full.HF.MorseRevisedRegularity
noncomputable section
namespace ImplicitAtlas.Full.HF
example {T W : Type} [TopologicalSpace T] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {s : T → W} {x : T} {d : ℤ} {eI eDiff corners : ℕ}
    (C : MorseRevisedProjectionChart s x d eI eDiff corners) :
    ((corners + C.euclidean : ℕ) : ℤ) = d + (eI : ℤ) ∧
    Module.finrank ℝ W = eDiff ∧
    C.chart.IsOpenChart ∧ (∀ y : ↥C.chart.source, (C.chart.coord y).val.2 = s y.val) :=
  ⟨C.fiberDim, C.targetDim, C.openChart, C.chart.projects⟩
example {T W : Type} [TopologicalSpace T] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {s : T → W} {x : T} {d : ℤ} {eI eDiff : ℕ}
    (C : MorseRevisedProjectionChart s x d eI eDiff 0) :
    (C.euclidean : ℤ) = d + (eI : ℤ) := by simpa using C.fiberDim
end ImplicitAtlas.Full.HF
end
