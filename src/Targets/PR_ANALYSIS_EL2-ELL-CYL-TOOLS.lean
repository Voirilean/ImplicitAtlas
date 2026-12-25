import Mathlib
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.FredholmTools.Basic

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.FredholmTools
open ImplicitAtlas.Full.EL
open scoped ENNReal
variable {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Formal target `fredholmCondition_of_parametrix` of the sub-card. -/
theorem verify_TOOLS_fredholmCondition_of_parametrix : ∀ (D : W →L[ℝ] Y) (QL QR : Y →L[ℝ] W) (hL : IsCompactOperator (fun x : W => QL (D x) - x)) (hR : IsCompactOperator (fun y : Y => D (QR y) - y)), fredholmCondition D := FredholmTools.fredholmCondition_of_parametrix

/-- Formal target `exists_parametrix` of the sub-card. -/
theorem verify_TOOLS_exists_parametrix : ∀ (D : W →L[ℝ] Y) [CompleteSpace W] [CompleteSpace Y] (hD : fredholmCondition D), ∃ QL QR : Y →L[ℝ] W, IsCompactOperator (fun x : W => QL (D x) - x) ∧ IsCompactOperator (fun y : Y => D (QR y) - y) := FredholmTools.exists_parametrix

/-- Formal target `fredholmCondition_add_compact` of the sub-card. -/
theorem verify_TOOLS_fredholmCondition_add_compact : ∀ (D K : W →L[ℝ] Y) [CompleteSpace W] [CompleteSpace Y] (hD : fredholmCondition D) (hK : IsCompactOperator (fun x => K x)), fredholmCondition (D + K) := FredholmTools.fredholmCondition_add_compact

/-- Formal target `fredholmCondition_add_small` of the sub-card. -/
theorem verify_TOOLS_fredholmCondition_add_small : ∀ (D : W →L[ℝ] Y) [CompleteSpace W] [CompleteSpace Y] (hD : fredholmCondition D), ∃ ε : ℝ, 0 < ε ∧ ∀ E : W →L[ℝ] Y, ‖E‖ < ε → fredholmCondition (D + E) := FredholmTools.fredholmCondition_add_small

/-- Formal target `fredholmCondition_comp_continuousLinearEquiv` of the sub-card. -/
theorem verify_TOOLS_fredholmCondition_comp_continuousLinearEquiv : ∀ {W' Y' : Type} [NormedAddCommGroup W'] [NormedSpace ℝ W'] [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] (D : W →L[ℝ] Y) (hD : fredholmCondition D) (S : W' ≃L[ℝ] W) (T : Y ≃L[ℝ] Y'), fredholmCondition ((T : Y →L[ℝ] Y').comp (D.comp (S : W' →L[ℝ] W))) := FredholmTools.fredholmCondition_comp_continuousLinearEquiv

