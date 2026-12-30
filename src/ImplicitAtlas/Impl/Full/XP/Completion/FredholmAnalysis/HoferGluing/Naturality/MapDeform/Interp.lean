import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform.Frame

noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform

open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet

variable {V Y K : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup K] [NormedSpace ℝ K]
  [FiniteDimensional ℝ K]

def interp (U W : K →L[ℝ] K) (t : unitInterval) : K →L[ℝ] K :=
  (1 - (t : ℝ)) • U + (t : ℝ) • W

theorem interp_bijective (U W : K →L[ℝ] K)
    (hu : ∀ x, ‖U x - x‖ ≤ 1 / 2 * ‖x‖)
    (hw : ∀ x, ‖W x - x‖ ≤ 1 / 2 * ‖x‖) (t : unitInterval) :
    Function.Bijective (interp U W t) := by
  suffices hi : Function.Injective (interp U W t).toLinearMap from
    ⟨hi, (LinearMap.injective_iff_surjective (f := (interp U W t).toLinearMap)).mp hi⟩
  rw [injective_iff_map_eq_zero]
  intro x hx
  change (1 - (t : ℝ)) • U x + (t : ℝ) • W x = 0 at hx
  have he : (1 - (t : ℝ)) • (U x - x) + (t : ℝ) • (W x - x) = -x := by
    rw [smul_sub, smul_sub, sub_add_sub_comm, hx, ← add_smul, sub_add_cancel, one_smul, zero_sub]
  have h := norm_add_le ((1 - (t : ℝ)) • (U x - x)) ((t : ℝ) • (W x - x))
  have ht := sub_nonneg.mpr t.2.2
  rw [he, norm_neg, norm_smul, norm_smul, Real.norm_of_nonneg ht, Real.norm_of_nonneg t.2.1] at h
  exact norm_le_zero_iff.mp (by
    linarith only [h, mul_le_mul_of_nonneg_left (hu x) ht,
      mul_le_mul_of_nonneg_left (hw x) t.2.1])

/-- Linear interpolation in the reference frame followed by projection onto the moving
kernel. The projection is always taken along the same closed complement. -/
theorem interpolate_in_frame [CompleteSpace Y] {A : unitInterval → V →L[ℝ] Y}
    {Q : Y →L[ℝ] V} (hA : Continuous A) (h : ∀ t, CanCorrect (A t) Q)
    (g : K →ₗ[ℝ] V) (κ₀ : K ≃ₗ[ℝ] operatorKernel (A 0)) (κ₁ : K ≃ₗ[ℝ] operatorKernel (A 1))
    (h₀ : ∃ R : K →L[ℝ] K, (∀ x, ‖R x - x‖ ≤ 1 / 2 * ‖x‖) ∧
      (∀ x, proj (A 0) Q (g (R x)) = (κ₀ x).1) ∧
      Function.Bijective (fun x : K => (⟨proj (A 0) Q (g x), proj_mem (h 0) _⟩ : operatorKernel (A 0))))
    (h₁ : ∃ R : K →L[ℝ] K, (∀ x, ‖R x - x‖ ≤ 1 / 2 * ‖x‖) ∧
      (∀ x, proj (A 1) Q (g (R x)) = (κ₁ x).1) ∧
      Function.Bijective (fun x : K => (⟨proj (A 1) Q (g x), proj_mem (h 1) _⟩ : operatorKernel (A 1)))) :
    ∃ G : unitInterval → K →L[ℝ] V, Continuous G ∧
      ∀ t, ∃ e : K ≃ₗ[ℝ] operatorKernel (A t), (∀ x, G t x = (e x).1) ∧
        (∀ x, G 0 x = (κ₀ x).1) ∧ (∀ x, G 1 x = (κ₁ x).1) := by
  obtain ⟨U, hu, hu₀, hb⟩ := h₀
  obtain ⟨W, hw, hw₁, _⟩ := h₁
  let Z : K →ₗ[ℝ] operatorKernel (A 0) :=
    ((proj (A 0) Q).toLinearMap.comp g).codRestrict _ (fun x => proj_mem (h 0) _)
  let f := LinearEquiv.ofBijective Z hb
  letI : T2Space K := metricT2 K
  let G (t : unitInterval) := (proj (A t) Q).comp (g.toContinuousLinearMap.comp (interp U W t))
  have hi : Continuous (interp U W) :=
    ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
      (continuous_subtype_val.smul continuous_const)
  refine ⟨G, (proj_continuous hA h).clm_comp (continuous_const.clm_comp hi), fun t => ?_⟩
  let j := LinearEquiv.ofBijective (interp U W t).toLinearMap (interp_bijective U W hu hw t)
  refine ⟨(j.trans f).trans (changeKernel (h 0) (h t)), fun x => ?_, fun x => ?_, fun x => ?_⟩
  · exact (proj_absorb (h t) (A 0) (g (interp U W t x))).symm
  · change proj (A 0) Q (g (interp U W 0 x)) = _
    simpa only [interp, show ((0 : unitInterval) : ℝ) = 0 from rfl, sub_zero, one_smul, zero_smul, add_zero] using
      (show proj (A 0) Q (g (U x)) = _ from hu₀ x)
  · change proj (A 1) Q (g (interp U W 1 x)) = _
    simpa only [interp, show ((1 : unitInterval) : ℝ) = 1 from rfl, sub_self, zero_smul, one_smul, zero_add] using
      (show proj (A 1) Q (g (W x)) = _ from hw₁ x)

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform
end
