import Mathlib

/-!
# Measurability of iterated derivatives along curves

Stated for abstract finite dimensional spaces, so that instance search does not run on
concrete product types.
-/

noncomputable section
set_option maxHeartbeats 800000

open MeasureTheory Set
open scoped ContDiff BigOperators

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Core.Compose.Meas

/-- Iterated derivatives of positive order, applied to fixed vectors, are measurable
for an arbitrary function. -/
theorem measurable_iteratedFDeriv_apply {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] [OpensMeasurableSpace F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] [MeasurableSpace G] [BorelSpace G] (A : F → G) (m : ℕ)
    (w : Fin (m + 1) → F) : Measurable (fun x => iteratedFDeriv ℝ (m + 1) A x w) := by
  letI : MeasurableSpace (ContinuousMultilinearMap ℝ (fun _ : Fin m => F) G) := borel _
  haveI : BorelSpace (ContinuousMultilinearMap ℝ (fun _ : Fin m => F) G) := ⟨rfl⟩
  have h := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => F) G
    (Fin.tail w)).continuous.measurable).comp
    (measurable_fderiv_apply_const ℝ (iteratedFDeriv ℝ m A) (w 0))
  have heq : (fun x => iteratedFDeriv ℝ (m + 1) A x w) =
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => F) G (Fin.tail w)) ∘
        fun x => fderiv ℝ (iteratedFDeriv ℝ m A) x (w 0) := by
    funext x
    exact iteratedFDeriv_succ_apply_left _
  rw [heq]
  exact h

/-- Measurability of iterated derivatives of every order along a continuous curve. -/
theorem aesm_iteratedFDeriv_curve {α F G : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {μ : Measure α} {s : Set α} (hs : MeasurableSet s)
    (A : F → G) (U : Set F) (hA : ContinuousOn A U) (m : ℕ)
    (g : α → F) (hg : ContinuousOn g s) (hgU : ∀ z ∈ s, g z ∈ U)
    (v : Fin m → α → F) (hv : ∀ r, AEStronglyMeasurable (v r) (μ.restrict s)) :
    AEStronglyMeasurable (fun z => iteratedFDeriv ℝ m A (g z) (fun r => v r z))
      (μ.restrict s) := by
  haveI : ProperSpace G := FiniteDimensional.proper_real G
  haveI : CompleteSpace G := FiniteDimensional.complete ℝ G
  cases m with
  | zero =>
    have heq : (fun z => iteratedFDeriv ℝ 0 A (g z) (fun r => v r z)) = fun z => A (g z) := by
      funext z
      exact iteratedFDeriv_zero_apply _
    rw [heq]
    exact (hA.comp hg hgU).aestronglyMeasurable hs
  | succ m =>
    letI : MeasurableSpace F := borel _
    haveI : BorelSpace F := ⟨rfl⟩
    letI : MeasurableSpace G := borel _
    haveI : BorelSpace G := ⟨rfl⟩
    let b := Module.finBasis ℝ F
    have hgm : AEMeasurable g (μ.restrict s) := hg.aemeasurable hs
    have hexp : (fun z => iteratedFDeriv ℝ (m + 1) A (g z) (fun r => v r z)) = fun z =>
        ∑ f : Fin (m + 1) → Fin (Module.finrank ℝ F),
          (∏ r, b.coord (f r) (v r z)) •
            iteratedFDeriv ℝ (m + 1) A (g z) (fun r => b (f r)) := by
      funext z
      have hv' : (fun r => v r z) = fun r => ∑ j, b.coord j (v r z) • b j := by
        funext r
        simp only [Basis.coord_apply]
        exact (b.sum_repr (v r z)).symm
      conv_lhs => rw [hv']
      rw [ContinuousMultilinearMap.map_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      exact (iteratedFDeriv ℝ (m + 1) A (g z)).map_smul_univ _ _
    rw [hexp]
    refine Finset.aestronglyMeasurable_sum _ fun f _ => AEStronglyMeasurable.smul ?_ ?_
    · exact Finset.aestronglyMeasurable_prod _ fun r _ =>
        ((b.coord (f r)).continuous_of_finiteDimensional).comp_aestronglyMeasurable (hv r)
    · exact ((measurable_iteratedFDeriv_apply A m
        (fun r => b (f r))).stronglyMeasurable.aestronglyMeasurable).comp_aemeasurable hgm

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Core.Compose.Meas
