import ImplicitAtlas.Specs.Full.GW.SmoothOrientReadouts

/-! Testing surjectivity of a derivative after parametrising a fibre by
its normalization. No inverse regularity for the parametrisation is needed. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientReadouts

theorem bijective_on_disc {N : Type} [TopologicalSpace N] [ChartedSpace ℂ N]
    {z : N} {f : ℂ → ℝ × ℝ} {d : N → ℂ} {K : N → ℝ × ℝ}
    (hd : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 d z)
    (h0 : d z = 0) (hf : ContDiffAt ℝ 1 f 0)
    (he : K =ᶠ[𝓝 z] f ∘ d)
    (hs : Function.Surjective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) K z)) :
    Function.Bijective (fderiv ℝ f 0) := by
  have hfg : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) f (d z) := by
    rw [h0]; exact hf.contMDiffAt.mdifferentiableAt le_rfl
  have he' := he.mfderiv_eq (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℝ × ℝ))
  rw [he',mfderiv_comp z hfg (hd.mdifferentiableAt le_rfl)] at hs
  have hsur : Function.Surjective (fderiv ℝ f 0) := by
    rw [← h0,← mfderiv_eq_fderiv]
    intro w
    obtain ⟨t,ht⟩ := hs w
    exact ⟨_,ht⟩
  have hfin : Module.finrank ℝ ℂ = Module.finrank ℝ (ℝ × ℝ) := by
    simp [Complex.finrank_real_complex]
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mpr hsur,hsur⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientReadouts
