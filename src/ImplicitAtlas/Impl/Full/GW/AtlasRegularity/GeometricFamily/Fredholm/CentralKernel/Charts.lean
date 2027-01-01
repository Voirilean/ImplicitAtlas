/- DRAFT, not yet type-checked. Gaps G1 and G3: smooth local inverses of the cover charts,
and complex linearity of the derivative of a holomorphic coordinate. -/
import ImplicitAtlas.Specs.Full.GW.AtlasFamily

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.CentralKernel

open ImplicitAtlas.Full ImplicitAtlas.Full.EL

/-- A holomorphic map between complex curves has a complex linear real derivative. -/
lemma mfderiv_real_I {M N : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [TopologicalSpace N] [ChartedSpace ℂ N] {f : M → N} {x : M}
    (h : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f x) :
    (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x) Complex.I =
      Complex.I * (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x) 1 := by
  have h' := h.hasMFDerivAt
  let L : ℂ →L[ℂ] ℂ := mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f x
  have hr : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x (L.restrictScalars ℝ) :=
    ⟨h'.1, h'.2.restrictScalars ℝ⟩
  rw [hr.mfderiv]
  show L Complex.I = Complex.I * L 1
  have := L.map_smul Complex.I 1
  simpa [smul_eq_mul] using this

/-- The inverse of a chart of a complex curve is a holomorphic coordinate. -/
lemma chart_symm_I {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ, ℂ) ω M] (x : M) {ζ : ℂ} (hζ : ζ ∈ (chartAt ℂ x).target) :
    (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ x).symm ζ) Complex.I =
      Complex.I *
        (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ x).symm ζ) 1 :=
  mfderiv_real_I (((contMDiffOn_chart_symm (I := 𝓘(ℂ, ℂ)) (n := ω) (x := x)).contMDiffAt
    ((chartAt ℂ x).open_target.mem_nhds hζ)).mdifferentiableAt le_top)

/-- A smooth map from the plane to a surface with bijective derivative has a smooth local
inverse in the chart at the image point. -/
lemma exists_local_inverse {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℝ, ℂ) ∞ M] {f : PlaneCoord → M} {U : Set PlaneCoord} (hU : IsOpen U)
    (hf : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ f U)
    (hb : ∀ y ∈ U, Function.Bijective (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) f y))
    {y₀ : PlaneCoord} (h0 : y₀ ∈ U) :
    ∃ (Ω : Set ℂ) (h : ℂ → PlaneCoord), IsOpen Ω ∧ chartAt ℂ (f y₀) (f y₀) ∈ Ω ∧
      Ω ⊆ (chartAt ℂ (f y₀)).target ∧ h (chartAt ℂ (f y₀) (f y₀)) = y₀ ∧
      ContDiffOn ℝ ∞ h Ω ∧ MapsTo h Ω U ∧ ∀ ζ ∈ Ω, f (h ζ) = (chartAt ℂ (f y₀)).symm ζ := by
  let χ : PartialHomeomorph M ℂ := chartAt ℂ (f y₀)
  let U' : Set PlaneCoord := U ∩ f ⁻¹' χ.source
  have hU' : IsOpen U' := hf.continuousOn.isOpen_inter_preimage hU χ.open_source
  have h0' : y₀ ∈ U' := ⟨h0, mem_chart_source ℂ (f y₀)⟩
  let F : PlaneCoord → ℂ := fun y => χ (f y)
  have hF : ∀ y ∈ U', ContDiffAt ℝ ∞ F y := fun y hy => by
    have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ χ (f y) :=
      (contMDiffOn_chart (I := 𝓘(ℝ, ℂ)) (x := f y₀)).contMDiffAt (χ.open_source.mem_nhds hy.2)
    exact (h1.comp y (hf.contMDiffAt (hU.mem_nhds hy.1))).contDiffAt
  have hL : ∀ y ∈ U', ∃ L : PlaneCoord ≃L[ℝ] ℂ, HasFDerivAt F (L : PlaneCoord →L[ℝ] ℂ) y := by
    intro y hy
    have hfd : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) f y :=
      (hf.contMDiffAt (hU.mem_nhds hy.1)).mdifferentiableAt (by simp)
    have hχd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) χ (f y) :=
      mdifferentiableAt_atlas (I := 𝓘(ℝ, ℂ)) (chart_mem_atlas ℂ (f y₀)) hy.2
    have hbij : Function.Bijective (fderiv ℝ F y) := by
      have e : mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) F y =
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) χ (f y)).comp
            (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) f y) := mfderiv_comp y hχd hfd
      rw [mfderiv_eq_fderiv] at e
      rw [e]
      exact ((mdifferentiable_chart (I := 𝓘(ℝ, ℂ)) (f y₀)).mfderiv_bijective hy.2).comp
        (hb y hy.1)
    let L₀ := LinearEquiv.ofBijective (fderiv ℝ F y).toLinearMap hbij
    refine ⟨L₀.toContinuousLinearEquiv, ?_⟩
    have e : (L₀.toContinuousLinearEquiv : PlaneCoord →L[ℝ] ℂ) = fderiv ℝ F y :=
      ContinuousLinearMap.ext fun _ => rfl
    rw [e]
    exact ((hF y hy).differentiableAt (by exact_mod_cast le_top)).hasFDerivAt
  obtain ⟨L, hL0⟩ := hL y₀ h0'
  have hn : (1 : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  let e := (hF y₀ h0').toPartialHomeomorph F hL0 hn
  have hsrc : y₀ ∈ e.source := (hF y₀ h0').mem_toPartialHomeomorph_source hL0 hn
  have hright : ∀ ζ ∈ e.target, F (e.symm ζ) = ζ := fun ζ hζ => e.right_inv hζ
  refine ⟨e.target ∩ e.symm ⁻¹' U', e.symm, e.isOpen_inter_preimage_symm hU',
    ⟨e.map_source hsrc, ?_⟩, ?_, e.left_inv hsrc, ?_, fun ζ hζ => hζ.2.1, ?_⟩
  · show e.symm (e y₀) ∈ U'
    rw [e.left_inv hsrc]
    exact h0'
  · intro ζ hζ
    rw [← hright ζ hζ.1]
    exact χ.map_source hζ.2.2
  · intro ζ hζ
    obtain ⟨L', hL'⟩ := hL _ hζ.2
    exact (e.contDiffAt_symm hζ.1 hL' (hF _ hζ.2)).contDiffWithinAt
  · intro ζ hζ
    conv_rhs => rw [← hright ζ hζ.1]
    exact (χ.left_inv hζ.2.2).symm

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.CentralKernel
