import Mathlib
import ImplicitAtlas.Specs.Full.EL.FloerSectionModels
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Bound.Compact.Core
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Bound.Compact.Tail
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Bound.Compact.Cover

/-!
# The patch bound from the local bounds (C.4.1–C.4.2)

Every point of the closure of a patch has a ball on which the patch norm of a periodic section is
bounded by its norm along the cylinder (compact part or tail).  Compactness of the closure gives a
finite subcover, and the covering inequality for chart norms adds up the constants.
-/

noncomputable section
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL MeasureTheory Filter
open scoped Manifold ContDiff ENNReal Topology

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Bound.Compact.Assemble

theorem patchBoundLocal :
    ∀ (x : FloerOperatorDatum) (c : FloerNormChoice x.raw) (m : ℕ), 4 ≤ m → m ≤ x.raw.k →
    ∀ (P : FloerPatch x.raw), ∃ C : ℝ, 0 ≤ C ∧ ∀ f : FloerAlong x.raw, IsPeriodicAE f →
      x.raw.IsLocalSobolev m f →
      (∀ b, IsFloerTail m x.raw.δ c.cut (x.raw.tubeExpr b (c.tube b) f)) →
      chartSobolevNormVec P.region m 2 (P.expr f) ≤ C * c.alongNorm m x.raw.δ f := by
  intro x c m hm hmk P
  have loc : ∀ y : PlaneCoord, ∃ r C : ℝ, y ∈ closure P.region → 0 < r ∧ 0 ≤ C ∧
      ∀ f : FloerAlong x.raw, IsPeriodicAE f → x.raw.IsLocalSobolev m f →
      (∀ b, IsFloerTail m x.raw.δ c.cut (x.raw.tubeExpr b (c.tube b) f)) →
      chartSobolevNormVec (P.region ∩ Metric.ball y r) m 2 (P.expr f) ≤
        C * c.alongNorm m x.raw.δ f := by
    intro y
    by_cases hy : y ∈ closure P.region
    · by_cases hc : |y 1| ≤ c.cut
      · obtain ⟨r, C, h⟩ := Core.coreLocalBound x c m hm hmk P y hy hc
        exact ⟨r, C, fun _ => h⟩
      · obtain ⟨r, C, h⟩ := Tail.tailLocalBound x c m hm hmk P y hy (not_le.mp hc)
        exact ⟨r, C, fun _ => h⟩
    · exact ⟨0, 0, fun h => absurd h hy⟩
  choose r C h using loc
  obtain ⟨t, ht, hcov⟩ := P.isCompact_closure.elim_nhds_subcover
    (fun y => Metric.ball y (r y)) (fun y hy => Metric.ball_mem_nhds y (h y hy).1)
  refine ⟨∑ y ∈ t, C y, Finset.sum_nonneg fun y hy => (h y (ht y hy)).2.1, fun f hper hf htail => ?_⟩
  let y : Fin t.card → PlaneCoord := fun j => (t.equivFin.symm j).1
  let V : Fin t.card → Set PlaneCoord := fun j => P.region ∩ Metric.ball (y j) (r (y j))
  have hcover : P.region ⊆ ⋃ j, V j := by
    intro z hz
    obtain ⟨w, hw, hzw⟩ := Set.mem_iUnion₂.mp (hcov (subset_closure hz))
    refine Set.mem_iUnion.mpr ⟨t.equivFin ⟨w, hw⟩, hz, ?_⟩
    simpa [y] using hzw
  have key := Cover.finiteCoverNorm P.dim m t.card P.region V P.isOpen_region
    (fun _ => P.isOpen_region.inter Metric.isOpen_ball) (fun _ => Set.inter_subset_left)
    hcover (P.expr f) (hf P)
  refine key.trans ?_
  have hj : ∀ j, chartSobolevNormVec (V j) m 2 (P.expr f) ≤
      C (y j) * c.alongNorm m x.raw.δ f := fun j =>
    (h (y j) (ht _ (t.equivFin.symm j).2)).2.2 f hper hf htail
  refine (Finset.sum_le_sum fun j _ => hj j).trans (le_of_eq ?_)
  rw [Finset.sum_mul, ← Finset.sum_coe_sort t (fun w => C w * c.alongNorm m x.raw.δ f)]
  exact Equiv.sum_comp t.equivFin.symm (fun w : t => C w * c.alongNorm m x.raw.δ f)

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Bound.Compact.Assemble

end
