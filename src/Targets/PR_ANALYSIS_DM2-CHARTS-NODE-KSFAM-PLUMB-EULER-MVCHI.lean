import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Gluing.Euler.MVRank

noncomputable section
open scoped Manifold ContDiff Topology

theorem verify_PR_ANALYSIS_DM2_CHARTS_NODE_KSFAM_PLUMB_EULER_MVCHI :
(∀ (X : Type) [TopologicalSpace X] (U V : Set X), IsOpen U → IsOpen V → U ∪ V = Set.univ →
    ∀ (n : ℕ), FiniteDimensional ℚ (VFC.HQ n ↥(U ∩ V)) → FiniteDimensional ℚ (VFC.HQ n X) →
      FiniteDimensional ℚ (VFC.HQ n V) → FiniteDimensional ℚ (VFC.HQ n U))
  ∧
  (∀ (X : Type) [TopologicalSpace X] (U V : Set X), IsOpen U → IsOpen V → U ∪ V = Set.univ →
    Subsingleton (VFC.HQ 2 V) →
    (∀ n : ℕ, n ≤ 2 → FiniteDimensional ℚ (VFC.HQ n ↥(U ∩ V)) ∧
      FiniteDimensional ℚ (VFC.HQ n U) ∧ FiniteDimensional ℚ (VFC.HQ n V)) →
    (∀ n : ℕ, n ≤ 2 → FiniteDimensional ℚ (VFC.HQ n X)) →
    Module.finrank ℚ (VFC.HQ 1 X) + Module.finrank ℚ (VFC.HQ 1 ↥(U ∩ V)) +
      (Module.finrank ℚ (VFC.HQ 0 U) + Module.finrank ℚ (VFC.HQ 0 V)) +
      Module.finrank ℚ (Submodule.span ℚ (Set.range (VFC.push 2 (⟨Subtype.val, continuous_subtype_val⟩ : ContinuousMap ↥U X)))) =
    Module.finrank ℚ (VFC.HQ 1 U) + Module.finrank ℚ (VFC.HQ 1 V) +
      Module.finrank ℚ (VFC.HQ 0 ↥(U ∩ V)) + Module.finrank ℚ (VFC.HQ 0 X) +
      Module.finrank ℚ (VFC.HQ 2 X)) :=
  ⟨ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Gluing.Euler.MVRank.finiteDimensional_of_cover, ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Gluing.Euler.MVRank.mv_finrank⟩
