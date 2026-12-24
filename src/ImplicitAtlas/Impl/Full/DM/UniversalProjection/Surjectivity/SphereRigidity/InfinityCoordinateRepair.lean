import ImplicitAtlas.Impl.Full.DM.UniversalProjection.Surjectivity.SphereRigidity.NormalizeInfinity.TranslateDiffeo

/-! Repair of the infinity-coordinate expression in PRC05S-RIGID-COORD.
The chart inverse must take the zero coordinate to the point at infinity, not to
the finite point zero, just as in the usual proof of rigidity of the Riemann sphere. -/

open scoped Manifold ContDiff Topology
open Filter
open ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.AN.RiemannSphere

noncomputable section

namespace ImplicitAtlas.Full.DM.Impl.UniversalProjection.SphereRigidity

open Chartwise

abbrev SphereAuto := RiemannSphere ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ RiemannSphere

theorem infinity_chart_zero :
    chartInf.symm (0 : ℂ) = (OnePoint.infty : RiemannSphere) := by
  rw [chartInf_symm_apply, inv_coe, if_pos rfl]

theorem infinity_chart_inverse_all (w : ℂ) : chartInf (chartInf.symm w) = w := by
  rw [chartInf_symm_apply, chartInf_apply, inv_inv, toC_coe]

theorem infinity_coordinate_at_zero (φ : SphereAuto)
    (h : φ OnePoint.infty = OnePoint.infty) :
    chartInf (φ (chartInf.symm 0)) = 0 := by
  rw [infinity_chart_zero, h]
  rfl

theorem infinity_coordinate_off_zero (φ : SphereAuto) {w : ℂ} (hw : w ≠ 0) :
    chartInf (φ (chartInf.symm w)) =
      (toC (φ (OnePoint.some w⁻¹)))⁻¹ := by
  rw [chartInf_symm_apply, inv_coe, if_neg hw, chartInf_apply, toC_inv]

theorem corrected_infinity_coordinates (φ : SphereAuto)
    (h : φ OnePoint.infty = OnePoint.infty) :
    Differentiable ℂ (fun z : ℂ => toC (φ (OnePoint.some z))) ∧
      ∃ d : ℂ, d ≠ 0 ∧ HasDerivAt (fun w : ℂ => chartInf (φ (chartInf.symm w))) d 0 := by
  have hc := (contMDiff_sphere_iff (n := ω)).1 φ.contMDiff
  have hg : φ.symm OnePoint.infty = OnePoint.infty := by
    apply φ.injective
    change φ (φ.symm OnePoint.infty) = φ OnePoint.infty
    rw [φ.apply_symm_apply, h]
  have hc' := (contMDiff_sphere_iff (n := ω)).1 φ.symm.contMDiff
  constructor
  · intro z
    have hz : φ (OnePoint.some z) ≠ OnePoint.infty := by
      intro hz
      exact OnePoint.coe_ne_infty z (φ.injective (hz.trans h.symm))
    exact (hc.2.1 z hz).differentiableAt (by simp)
  · let f : ℂ → ℂ := fun w => chartInf (φ (chartInf.symm w))
    let g : ℂ → ℂ := fun w => chartInf (φ.symm (chartInf.symm w))
    have hf0 : f 0 = 0 := infinity_coordinate_at_zero φ h
    have hinv0 : inv (OnePoint.some (0 : ℂ)) = (OnePoint.infty : RiemannSphere) := by
      rw [inv_coe, if_pos rfl]
    have hdf : DifferentiableAt ℂ f 0 := by
      have aux := hc.2.2.2.2 0 (by rw [hinv0, h]; exact OnePoint.infty_ne_coe 0)
      exact aux.differentiableAt (by simp)
    have hdg : DifferentiableAt ℂ g 0 := by
      have aux := hc'.2.2.2.2 0 (by rw [hinv0, hg]; exact OnePoint.infty_ne_coe 0)
      exact aux.differentiableAt (by simp)
    have hsrc : ∀ᶠ w : ℂ in 𝓝 0, φ (chartInf.symm w) ∈ chartInf.source := by
      have hcont : Continuous (fun w : ℂ => φ (chartInf.symm w)) :=
        φ.continuous.comp (continuous_inv.comp OnePoint.continuous_coe)
      have hmem : φ (chartInf.symm 0) ∈ chartInf.source := by
        rw [infinity_chart_zero, h, mem_chartInf_source]
        exact OnePoint.infty_ne_coe 0
      exact hcont.continuousAt (chartInf.open_source.mem_nhds hmem)
    have he : (g ∘ f) =ᶠ[𝓝 (0 : ℂ)] id := by
      filter_upwards [hsrc] with w hw
      change chartInf (φ.symm (chartInf.symm (chartInf (φ (chartInf.symm w))))) = w
      rw [chartInf.left_inv hw, φ.symm_apply_apply, infinity_chart_inverse_all]
    have hf : HasDerivAt f (deriv f 0) 0 := hdf.hasDerivAt
    have hg' : HasDerivAt g (deriv g 0) (f 0) := by rw [hf0]; exact hdg.hasDerivAt
    have hh := hg'.comp 0 hf
    have hi : HasDerivAt (id : ℂ → ℂ) (deriv g 0 * deriv f 0) 0 :=
      hh.congr_of_eventuallyEq he.symm
    have hm : deriv g 0 * deriv f 0 = 1 := hi.unique (hasDerivAt_id 0)
    refine ⟨deriv f 0, ?_, hf⟩
    intro hz
    rw [hz, mul_zero] at hm
    exact zero_ne_one hm

/-- The actual analytic translation by +1 disproves differentiability of the old formula. -/
theorem old_translation_coordinate_not_continuous :
    ¬ ContinuousAt (fun w : ℂ => (toC (translateDiffeo (-1) (OnePoint.some w⁻¹)))⁻¹) 0 := by
  let φ := translateDiffeo (-1)
  let old : ℂ → ℂ := fun w => (toC (φ (OnePoint.some w⁻¹)))⁻¹
  let new : ℂ → ℂ := fun w => chartInf (φ (chartInf.symm w))
  have hz : new 0 = 0 := infinity_coordinate_at_zero φ (translateDiffeo_infty (-1))
  have he : new =ᶠ[𝓝[≠] (0 : ℂ)] old := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact infinity_coordinate_off_zero φ (show w ≠ 0 from hw)
  obtain ⟨d, _, hd⟩ := (corrected_infinity_coordinates φ (translateDiffeo_infty (-1))).2
  have hn : ContinuousAt new 0 := hd.continuousAt
  have hn' : Tendsto new (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    have hnn : Tendsto new (𝓝[≠] (0 : ℂ)) (𝓝 (new 0)) := hn.continuousWithinAt
    simpa only [hz] using hnn
  have ho' : Tendsto old (𝓝[≠] (0 : ℂ)) (𝓝 0) := hn'.congr' he
  intro ho
  have ho'' : Tendsto old (𝓝[≠] (0 : ℂ)) (𝓝 (old 0)) := ho.continuousWithinAt
  have hv : old 0 = 0 := tendsto_nhds_unique ho'' ho'
  have hbad : old 0 = 1 := by simp [old, φ, translateDiffeo_coe]
  exact one_ne_zero (hbad.symm.trans hv)

/-- Positive regression: the true infinity chart makes the same translation analytic at zero
with nonzero derivative. -/
theorem translated_infinity_coordinate_correct :
    chartInf (translateDiffeo (-1) (chartInf.symm 0)) = 0 ∧
      ∃ d : ℂ, d ≠ 0 ∧ HasDerivAt
        (fun w : ℂ => chartInf (translateDiffeo (-1) (chartInf.symm w))) d 0 :=
  ⟨infinity_coordinate_at_zero _ (translateDiffeo_infty _),
    (corrected_infinity_coordinates _ (translateDiffeo_infty _)).2⟩

end ImplicitAtlas.Full.DM.Impl.UniversalProjection.SphereRigidity
