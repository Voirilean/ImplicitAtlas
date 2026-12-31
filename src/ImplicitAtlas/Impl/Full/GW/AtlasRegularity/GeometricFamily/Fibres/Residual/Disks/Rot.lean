import ImplicitAtlas.Specs.Full.GW.AtlasFamily

/-!
# Multiplication by `i` read in a real chart of a Riemann surface

For a smooth local diffeomorphism `φ` from a plane domain into a normalizing surface, the vector
`(dφ)⁻¹ (i · dφ v₀)` depends smoothly on the point: the coordinate changes of the surface are
holomorphic, so it can be computed in one fixed chart.
-/

noncomputable section
namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Disks

open Set Topology Filter Metric
open scoped Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN

theorem exists_rot (S : NormalizingSurface) {φ : PlaneCoord → S.carrier} {U : Set PlaneCoord}
    (hU : IsOpen U) (hφ : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ φ U)
    (hbij : ∀ z ∈ U, Function.Bijective (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) φ z))
    (v₀ : PlaneCoord) :
    ∃ w : PlaneCoord → PlaneCoord, ContDiffOn ℝ ∞ w U ∧
      ∀ z ∈ U, (show ℂ from mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) φ z (w z)) =
        Complex.I * (show ℂ from mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) φ z v₀) := by
  let L : PlaneCoord → PlaneCoord →L[ℝ] ℂ := fun z => mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) φ z
  have hex : ∀ z, ∃ u : PlaneCoord, z ∈ U → L z u = Complex.I * L z v₀ := by
    intro z
    by_cases hz : z ∈ U
    · obtain ⟨u, hu⟩ := (hbij z hz).2 (Complex.I * L z v₀)
      exact ⟨u, fun _ => hu⟩
    · exact ⟨0, fun h => (hz h).elim⟩
  choose w hw using hex
  refine ⟨w, ?_, hw⟩
  intro z₀ hz₀
  apply ContDiffAt.contDiffWithinAt
  let e := chartAt ℂ (φ z₀)
  let f : PlaneCoord → ℂ := fun z => e (φ z)
  let V := U ∩ φ ⁻¹' e.source
  have hV : IsOpen V := hφ.continuousOn.isOpen_inter_preimage hU e.open_source
  have hz₀V : z₀ ∈ V := ⟨hz₀, mem_chart_source ℂ (φ z₀)⟩
  have hf : ContDiffOn ℝ ∞ f V := by
    have he : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e e.source := contMDiffOn_chart
    exact (he.comp (hφ.mono inter_subset_left) fun z hz => hz.2).contDiffOn
  have key : ∀ z ∈ V, ∃ T : ℂ →L[ℂ] ℂ,
      L z = (T.restrictScalars ℝ).comp (fderiv ℝ f z) := by
    intro z hz
    let e₁ := chartAt ℂ (φ z)
    have h1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e.symm (e (φ z)) :=
      (contMDiffOn_chart_symm (I := 𝓘(ℂ, ℂ)) (n := ω) (x := φ z₀)).contMDiffAt
        (e.open_target.mem_nhds (e.map_source hz.2))
    have h2 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e₁ (e.symm (e (φ z))) := by
      refine (contMDiffOn_chart (I := 𝓘(ℂ, ℂ)) (n := ω) (x := φ z)).contMDiffAt
        (e₁.open_source.mem_nhds ?_)
      rw [e.left_inv hz.2]
      exact mem_chart_source ℂ (φ z)
    have hτ : DifferentiableAt ℂ (fun x => e₁ (e.symm x)) (f z) :=
      ((h2.comp (e (φ z)) h1).contDiffAt).differentiableAt le_top
    refine ⟨fderiv ℂ (fun x => e₁ (e.symm x)) (f z), ?_⟩
    have hmd : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) φ z :=
      (hφ.contMDiffAt (hU.mem_nhds hz.1)).mdifferentiableAt (by simp)
    have hmf : L z = fderiv ℝ (fun x => e₁ (φ x)) z := by
      show mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) φ z = _
      rw [mfderiv, if_pos hmd]
      simp [writtenInExtChartAt, extChartAt, e₁, Function.comp_def]
    have hfd : HasFDerivAt f (fderiv ℝ f z) z :=
      ((hf.contDiffAt (hV.mem_nhds hz)).differentiableAt (by exact_mod_cast le_top)).hasFDerivAt
    have hτr := (hτ.hasFDerivAt).restrictScalars ℝ
    have hcomp := hτr.comp z hfd
    have heq : (fun x => e₁ (φ x)) =ᶠ[𝓝 z] ((fun x => e₁ (e.symm x)) ∘ f) := by
      filter_upwards [hV.mem_nhds hz] with x hx
      simp only [Function.comp_apply, f]
      rw [e.left_inv hx.2]
    rw [hmf]
    exact (hcomp.congr_of_eventuallyEq heq).fderiv
  have hinv : ∀ z ∈ V, ∃ E : PlaneCoord ≃L[ℝ] ℂ, fderiv ℝ f z = (E : PlaneCoord →L[ℝ] ℂ) := by
    intro z hz
    obtain ⟨T, hT⟩ := key z hz
    have hinj : Function.Injective (fderiv ℝ f z) := by
      intro a b hab
      apply (hbij z hz.1).1
      show L z a = L z b
      rw [hT]
      simp only [ContinuousLinearMap.comp_apply, hab]
    have hdim : Module.finrank ℝ PlaneCoord = Module.finrank ℝ ℂ := by
      rw [Complex.finrank_real_complex]
      exact finrank_euclideanSpace_fin
    have hsur : Function.Surjective (fderiv ℝ f z) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
        (f := (fderiv ℝ f z).toLinearMap)).1 hinj
    refine ⟨(LinearEquiv.ofBijective (fderiv ℝ f z).toLinearMap
      ⟨hinj, hsur⟩).toContinuousLinearEquiv, ?_⟩
    ext x
    rfl
  let g : PlaneCoord → PlaneCoord := fun z =>
    ContinuousLinearMap.inverse (fderiv ℝ f z) (Complex.I * fderiv ℝ f z v₀)
  have hwg : ∀ z ∈ V, w z = g z := by
    intro z hz
    obtain ⟨T, hT⟩ := key z hz
    obtain ⟨E, hE⟩ := hinv z hz
    apply (hbij z hz.1).1
    show L z (w z) = L z (g z)
    rw [hw z hz.1]
    have hg : fderiv ℝ f z (g z) = Complex.I * fderiv ℝ f z v₀ := by
      simp only [g, hE, ContinuousLinearMap.inverse_equiv, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.apply_symm_apply]
    rw [hT]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars']
    rw [hg]
    have := T.map_smul Complex.I (fderiv ℝ f z v₀)
    simpa [smul_eq_mul] using this.symm
  have hDf : ContDiffAt ℝ ∞ (fderiv ℝ f) z₀ :=
    (hf.contDiffAt (hV.mem_nhds hz₀V)).fderiv_right (by exact_mod_cast le_rfl)
  have hg : ContDiffAt ℝ ∞ g z₀ := by
    obtain ⟨E, hE⟩ := hinv z₀ hz₀V
    have h1 : ContDiffAt ℝ ∞ (fun z => ContinuousLinearMap.inverse (fderiv ℝ f z)) z₀ := by
      have h2 : ContDiffAt ℝ ∞ (ContinuousLinearMap.inverse : (PlaneCoord →L[ℝ] ℂ) → _)
          (fderiv ℝ f z₀) := by
        rw [hE]
        exact contDiffAt_map_inverse E
      exact h2.comp z₀ hDf
    exact h1.clm_apply (contDiffAt_const.mul (hDf.clm_apply contDiffAt_const))
  exact hg.congr_of_eventuallyEq
    (by filter_upwards [hV.mem_nhds hz₀V] with z hz using hwg z hz)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Disks
end
