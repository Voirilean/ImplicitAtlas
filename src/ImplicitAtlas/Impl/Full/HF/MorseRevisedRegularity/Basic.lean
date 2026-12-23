import ImplicitAtlas.Specs.Full.HF.MorseRevisedRegularity

noncomputable section
open scoped Topology
namespace ImplicitAtlas.Full.HF

/-- A genuine corner model, fibre dimension 1 and complement rank 1,
while the virtual dimension is -1 and the old coefficient rank is 2.
The ambient two-dimensional projection chart is not a chart on its
zero fibre. -/
def negativeVirtualCornerChart :
    MorseRevisedProjectionChart
      (T := ((Fin 1 → NNReal) × EuclideanSpace ℝ (Fin 0)) × ℝ)
      Prod.snd 0 (-1) 2 1 1 where
  euclidean := 0
  chart :=
    { source := Set.univ
      target := Set.univ
      srcOpen := isOpen_univ
      tgtOpen := isOpen_univ
      atPoint := Set.mem_univ _
      coord := fun y => ⟨y.val⟩
      projects := fun _ => rfl }
  fiberDim := by norm_num
  targetDim := Module.finrank_self ℝ
  openChart := by
    constructor
    · intro y; exact Set.mem_univ _
    · refine ⟨Set.univ,isOpen_univ,Homeomorph.refl _,?_⟩
      intro y; rfl

example : (negativeVirtualCornerChart.euclidean : ℤ) + 1 = 1 := rfl

/-- If the shifted dimension is negative then the locked chart
cannot exist, before any conversion to Nat. -/
theorem no_revised_projection_negative_shift {T W : Type} [TopologicalSpace T]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {s : T → W} {x : T} {d : ℤ} {eI eDiff corners : ℕ}
    (h : d + (eI : ℤ) < 0) :
    ¬ Nonempty (MorseRevisedProjectionChart s x d eI eDiff corners) := by
  rintro ⟨C⟩
  exact (not_lt_of_ge C.shifted_nonneg) h

/-- The top stratum has no orthant factor. The one old obstruction
rank is counted once in the Euclidean factor. -/
def topRevisedProjectionChart :
    MorseRevisedProjectionChart
      (T := ((Fin 0 → NNReal) × EuclideanSpace ℝ (Fin 2)) × ℝ)
      Prod.snd 0 1 1 1 0 where
  euclidean := 2
  chart :=
    { source := Set.univ
      target := Set.univ
      srcOpen := isOpen_univ
      tgtOpen := isOpen_univ
      atPoint := Set.mem_univ _
      coord := fun y => ⟨y.val⟩
      projects := fun _ => rfl }
  fiberDim := by norm_num
  targetDim := Module.finrank_self ℝ
  openChart := by
    constructor
    · intro y; exact Set.mem_univ _
    · refine ⟨Set.univ,isOpen_univ,Homeomorph.refl _,?_⟩
      intro y; rfl

example : (topRevisedProjectionChart.euclidean : ℤ) = 1 + 1 := by
  simpa using topRevisedProjectionChart.fiberDim

/-- Identical derivative and complementary projection imply the
joint regularity criterion of AN, so no formal flag can create
surjectivity. A zero derivative is not onto a nontrivial target. -/
example : ¬ AN.LinearizationRegular
    (0 : ℝ →L[ℝ] ℝ) (0 : ℝ →L[ℝ] ℝ) := by
  intro h
  obtain ⟨x,hx⟩ := h.1 1
  norm_num at hx

end ImplicitAtlas.Full.HF
end
