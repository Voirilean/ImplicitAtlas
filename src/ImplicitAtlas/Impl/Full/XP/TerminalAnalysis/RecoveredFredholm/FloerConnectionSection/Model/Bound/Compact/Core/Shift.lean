import Mathlib
import ImplicitAtlas.Specs.Full.EL.FloerSectionModels
import ImplicitAtlas.Specs.Full.EL.SectionBanach
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Glue

/-!
# Integer translation of a patch of the lifted cylinder (C.4.2)

The cylinder map is `1`-periodic in `t`, so the preimage of a patch under the translation by
`n • e₀` is again a patch, and for a section which is periodic almost everywhere the local
Sobolev norms of the two patches are equal.
-/

noncomputable section
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL MeasureTheory Filter
open scoped Manifold ContDiff ENNReal Topology

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Bound.Compact.Core.Shift

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube
  (word_translate outward_periodic)

/-- Translating a jet of weak derivatives gives a jet of the translated function with the same
integrals. -/
theorem normPow_translate_le {U : Set PlaneCoord} (hU : IsOpen U) (c : PlaneCoord) (k : ℕ)
    (p : ℝ≥0∞) (g : PlaneCoord → ℝ) :
    chartSobolevNormPow ((fun y => y + c) ⁻¹' U) k p (fun y => g (y + c)) ≤
      chartSobolevNormPow U k p g := by
  unfold chartSobolevNormPow
  refine le_iInf fun G => le_iInf fun hG => ?_
  have hmp : MeasurePreserving (fun y : PlaneCoord => y + c)
      (volume.restrict ((fun y => y + c) ⁻¹' U)) (volume.restrict U) :=
    (measurePreserving_add_right volume c).restrict_preimage hU.measurableSet
  refine iInf_le_of_le (fun ab y => G ab (y + c))
    (iInf_le_of_le (fun ab hab => ?_) (le_of_eq ?_))
  · exact ⟨word_translate hU c _ _ _ (hG ab hab).1, (hG ab hab).2.comp_measurePreserving hmp⟩
  · unfold chartJetNormPow
    refine Finset.sum_congr rfl fun ab _ => ?_
    exact hmp.lintegral_comp_emb (measurableEmbedding_addRight c)
      (fun x => (‖G ab x‖₊ : ℝ≥0∞) ^ p.toReal)

/-- The chart norm is invariant under translation of the domain and of the function. -/
theorem norm_translate {U : Set PlaneCoord} (hU : IsOpen U) (c : PlaneCoord) (k : ℕ) (p : ℝ≥0∞)
    (g : PlaneCoord → ℝ) :
    chartSobolevNorm ((fun y => y + c) ⁻¹' U) k p (fun y => g (y + c)) =
      chartSobolevNorm U k p g := by
  have hpow : chartSobolevNormPow ((fun y => y + c) ⁻¹' U) k p (fun y => g (y + c)) =
      chartSobolevNormPow U k p g := by
    refine le_antisymm (normPow_translate_le hU c k p g) ?_
    have h := normPow_translate_le (hU.preimage (continuous_add_right c)) (-c) k p
      (fun y => g (y + c))
    have es : (fun y : PlaneCoord => y + -c) ⁻¹' ((fun y => y + c) ⁻¹' U) = U := by
      ext y
      simp
    have eg : (fun y : PlaneCoord => g (y + -c + c)) = g := by
      funext y
      simp
    rw [es, eg] at h
    exact h
  unfold chartSobolevNorm chartSobolevENorm
  rw [hpow]

/-- One-step periodicity almost everywhere gives periodicity under every integer translation. -/
theorem periodicAE_zsmul {α : Type*} {f : PlaneCoord → α} (hf : IsPeriodicAE f) (n : ℤ) :
    ∀ᵐ y : PlaneCoord, f (y + n • planeDir 0) = f y := by
  have nat : ∀ m : ℕ, ∀ᵐ y : PlaneCoord, f (y + m • planeDir 0) = f y := by
    intro m
    induction m with
    | zero => exact Eventually.of_forall fun y => by simp
    | succ m ih =>
      have h1 : ∀ᵐ y : PlaneCoord,
          f (y + m • planeDir 0 + planeDir 0) = f (y + m • planeDir 0) :=
        (measurePreserving_add_right volume (m • planeDir 0)).quasiMeasurePreserving.ae hf
      filter_upwards [h1, ih] with y a b
      rw [succ_nsmul, ← add_assoc, a, b]
  cases n with
  | ofNat m => simpa using nat m
  | negSucc m =>
    have h := (measurePreserving_add_right volume
      (Int.negSucc m • planeDir 0)).quasiMeasurePreserving.ae (nat (m + 1))
    filter_upwards [h] with y hy
    have e : y + Int.negSucc m • planeDir 0 + (m + 1) • planeDir 0 = y := by
      rw [negSucc_zsmul, neg_add_cancel_right]
    rw [e] at hy
    exact hy.symm

theorem shiftPatchNorm : ∀ (X : FloerCylinderInput) (Q : FloerPatch X) (n : ℤ),
    ∃ Q' : FloerPatch X,
      Q'.region = (fun y : PlaneCoord => y + n • planeDir 0) ⁻¹' Q.region ∧
      ∀ (m : ℕ) (f : FloerAlong X), IsPeriodicAE f → X.IsLocalSobolev m f →
        chartSobolevNormVec Q'.region m 2 (Q'.expr f) =
          chartSobolevNormVec Q.region m 2 (Q.expr f) := by
  intro X Q n
  obtain ⟨c, hc⟩ : ∃ c : PlaneCoord, c = n • planeDir 0 := ⟨_, rfl⟩
  rw [← hc]
  have hper : ∀ y, X.liftMap (y + c) = X.liftMap y := fun y => by
    rw [hc]
    exact (outward_periodic X.map true).zsmul n y
  have hcl : closure ((fun y : PlaneCoord => y + c) ⁻¹' Q.region) =
      (fun y => y + c) ⁻¹' closure Q.region :=
    ((Homeomorph.addRight c).preimage_closure Q.region).symm
  refine ⟨{ base := Q.base, dim := Q.dim, frame := Q.frame,
            region := (fun y => y + c) ⁻¹' Q.region,
            isOpen_region := Q.isOpen_region.preimage (continuous_add_right c),
            isCompact_closure := ?_, inPatch := ?_ }, rfl, ?_⟩
  · rw [hcl]
    exact (Homeomorph.addRight c).isCompact_preimage.mpr Q.isCompact_closure
  · intro y hy
    rw [hcl] at hy
    have h := Q.inPatch hy
    change X.liftMap (y + c) ∈ _ at h
    rw [hper] at h
    exact h
  · intro m f hf _
    unfold chartSobolevNormVec
    refine Finset.sum_congr rfl fun i _ => ?_
    have hfae : ∀ᵐ y : PlaneCoord, f (y + c) = f y := by
      rw [hc]
      exact periodicAE_zsmul hf n
    have hae : ∀ᵐ y : PlaneCoord,
        Q.frame (mfderiv X.target.I 𝓘(ℝ, X.target.E) (extChartAt X.target.I Q.base)
          (X.liftMap y) (f y)) i = Q.expr f (y + c) i := by
      filter_upwards [hfae] with y hy
      unfold FloerPatch.expr
      rw [hy]
      exact congrArg (fun z : X.target.M => Q.frame (mfderiv X.target.I 𝓘(ℝ, X.target.E)
        (extChartAt X.target.I Q.base) z (f y)) i) (hper y).symm
    refine (chartSobolevNorm_congr_ae (ae_restrict_of_ae hae)).trans ?_
    exact norm_translate Q.isOpen_region c m 2 (fun y => Q.expr f y i)

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Bound.Compact.Core.Shift

end
