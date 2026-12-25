import Mathlib
import ImplicitAtlas.Specs.Full.EL.FloerSectionModels
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Bound.Compact.Core.Shift
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Bound.Compact.Core.Overlap

/-!
# Local bound of a periodic section near a point of the compact part (C.4.1–C.4.2)

A point `y` with `|y 1| ≤ cut` is moved by an integer translation into the fundamental domain
covered by the patches of the norm choice; the translated patch contains `y`, has the same norm on
almost periodic sections, and controls the given patch near `y` by the overlap estimate.
-/

noncomputable section
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL MeasureTheory Filter
open scoped Manifold ContDiff ENNReal Topology

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Bound.Compact.Core.Assemble

theorem coreLocalBoundAssemble :
    ∀ (x : FloerOperatorDatum) (c : FloerNormChoice x.raw) (m : ℕ), 4 ≤ m → m ≤ x.raw.k →
    ∀ (P : FloerPatch x.raw) (y : PlaneCoord), y ∈ closure P.region → |y 1| ≤ c.cut →
      ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ f : FloerAlong x.raw, IsPeriodicAE f → x.raw.IsLocalSobolev m f →
      (∀ b, IsFloerTail m x.raw.δ c.cut (x.raw.tubeExpr b (c.tube b) f)) →
      chartSobolevNormVec (P.region ∩ Metric.ball y r) m 2 (P.expr f) ≤
        C * c.alongNorm m x.raw.δ f := by
  intro x c m hm hmk P y hyP hyc
  obtain ⟨n, hn⟩ : ∃ n : ℤ, n = -⌊y 0⌋ := ⟨_, rfl⟩
  have h0 : (y + n • planeDir 0) 0 = Int.fract (y 0) := by
    simp [planeDir, hn, Int.fract, sub_eq_add_neg]
  have h1 : (y + n • planeDir 0) 1 = y 1 := by
    simp [planeDir]
  have hmem : y + n • planeDir 0 ∈ ⋃ j, (c.patch j).region := by
    refine c.covers ⟨?_, ?_, ?_⟩
    · rw [h0]
      exact Int.fract_nonneg _
    · rw [h0]
      exact (Int.fract_lt_one _).le
    · rw [h1]
      exact hyc
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hmem
  obtain ⟨Q', hQ', hnorm⟩ := Shift.shiftPatchNorm x.raw (c.patch j) n
  have hyQ : y ∈ Q'.region := by
    rw [hQ']
    exact hj
  obtain ⟨r, C, hr, hC, h⟩ := Overlap.overlapBound x m hm hmk P Q' y hyP hyQ
  refine ⟨r, C, hr, hC, fun f hper hf _ => (h f hf).trans ?_⟩
  refine mul_le_mul_of_nonneg_left ?_ hC
  rw [hnorm m f hper hf]
  have hnn : ∀ i, 0 ≤ chartSobolevNormVec (c.patch i).region m 2 ((c.patch i).expr f) :=
    fun i => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  refine le_trans ?_ (le_add_of_nonneg_right
    (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg))
  exact Finset.single_le_sum
    (f := fun i => chartSobolevNormVec (c.patch i).region m 2 ((c.patch i).expr f))
    (fun i _ => hnn i) (Finset.mem_univ j)

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Bound.Compact.Core.Assemble

end
