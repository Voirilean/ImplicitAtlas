import Mathlib
import VirtualFundamentalClass.Specs.SingularHomology
import ImplicitAtlas.Impl.Homology.AnnulusDisc.Basic

noncomputable section
open scoped Manifold ContDiff Topology

theorem verify_PR_ANALYSIS_DM2_CHARTS_NODE_KSFAM_PLUMB_EULER_ANN :
  (∀ a b : ℝ, 0 < a → a < b →
    FiniteDimensional ℚ (VFC.HQ 1 {x : ℂ | a < ‖x‖ ∧ ‖x‖ < b}) ∧
    Module.finrank ℚ (VFC.HQ 1 {x : ℂ | a < ‖x‖ ∧ ‖x‖ < b}) = 1 ∧
    Subsingleton (VFC.HQ 2 {x : ℂ | a < ‖x‖ ∧ ‖x‖ < b})) ∧
  (∀ r : ℝ, 0 < r →
    Subsingleton (VFC.HQ 1 (Metric.ball (0:ℂ) r)) ∧
    Subsingleton (VFC.HQ 2 (Metric.ball (0:ℂ) r))) :=
  ImplicitAtlas.Impl.Homology.AnnulusDisc.annulus_disc
