import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Gluing.Euler.Disj

noncomputable section
open scoped Manifold ContDiff Topology

theorem verify_PR_ANALYSIS_DM2_CHARTS_NODE_KSFAM_PLUMB_EULER_DISJ :
(∀ (Z : Type) [TopologicalSpace Z] (ι : Type) [Fintype ι] (a b : ι → ℝ) (V : ι → Set Z),
    (∀ i, 0 < a i ∧ a i < b i) → (∀ i, IsOpen (V i)) →
    Pairwise (fun i j => Disjoint (V i) (V j)) →
    (∀ i, Homeomorph ↥{x : ℂ | a i < ‖x‖ ∧ ‖x‖ < b i} ↥(V i)) →
    FiniteDimensional ℚ (VFC.HQ 0 ↥(⋃ i, V i)) ∧ FiniteDimensional ℚ (VFC.HQ 1 ↥(⋃ i, V i)) ∧
      FiniteDimensional ℚ (VFC.HQ 2 ↥(⋃ i, V i)) ∧
      Module.finrank ℚ (VFC.HQ 0 ↥(⋃ i, V i)) = Fintype.card ι ∧
      Module.finrank ℚ (VFC.HQ 1 ↥(⋃ i, V i)) = Fintype.card ι ∧
      Module.finrank ℚ (VFC.HQ 2 ↥(⋃ i, V i)) = 0)
  ∧
  (∀ (Z : Type) [TopologicalSpace Z] (ι : Type) [Fintype ι] (r : ι → ℝ) (V : ι → Set Z),
    (∀ i, 0 < r i) → (∀ i, IsOpen (V i)) →
    Pairwise (fun i j => Disjoint (V i) (V j)) →
    (∀ i, Homeomorph ↥(Metric.ball (0 : ℂ) (r i)) ↥(V i)) →
    FiniteDimensional ℚ (VFC.HQ 0 ↥(⋃ i, V i)) ∧ FiniteDimensional ℚ (VFC.HQ 1 ↥(⋃ i, V i)) ∧
      FiniteDimensional ℚ (VFC.HQ 2 ↥(⋃ i, V i)) ∧
      Module.finrank ℚ (VFC.HQ 0 ↥(⋃ i, V i)) = Fintype.card ι ∧
      Module.finrank ℚ (VFC.HQ 1 ↥(⋃ i, V i)) = 0 ∧
      Module.finrank ℚ (VFC.HQ 2 ↥(⋃ i, V i)) = 0) :=
  ⟨ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Gluing.Euler.Disj.annuli_ranks, ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Gluing.Euler.Disj.disks_ranks⟩
