import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientReadouts.Disc

/-! Recovering the invertibility of the disc derivative from the immersion
of the target normalization. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientReadouts

theorem inverse_test {N T V : Type} [TopologicalSpace N] [ChartedSpace ℂ N]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace T] [ChartedSpace V T]
    {z : N} {r : N → T} {f : ℂ → ℂ} {e : N → ℂ} {ψ : ℂ → T}
    (hr : Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) r z))
    (he : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 e z)
    (he0 : e z = 0) (hf : ContDiffAt ℝ 1 f 0) (hf0 : f 0 = 0)
    (hψ : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, V) 1 ψ 0)
    (h : r =ᶠ[𝓝 z] ψ ∘ (f ∘ e)) :
    Function.Bijective (fderiv ℝ f 0) := by
  have hf' : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 f (e z) := by rw [he0]; exact hf.contMDiffAt
  have hψ' : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, V) 1 ψ ((f ∘ e) z) := by
    rw [Function.comp_apply,he0,hf0]; exact hψ
  have heq := h.mfderiv_eq (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, V))
  rw [heq,mfderiv_comp z (hψ'.mdifferentiableAt le_rfl)
    ((hf'.comp z he).mdifferentiableAt le_rfl)] at hr
  have hi : Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (f ∘ e) z) := by
    intro v w h
    exact hr (congrArg (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) ψ ((f ∘ e) z)) h)
  letI : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, ℂ) z) := inferInstanceAs (FiniteDimensional ℝ ℂ)
  letI : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, ℂ) ((f ∘ e) z)) := inferInstanceAs (FiniteDimensional ℝ ℂ)
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (show Module.finrank ℝ (TangentSpace 𝓘(ℝ, ℂ) z) =
      Module.finrank ℝ (TangentSpace 𝓘(ℝ, ℂ) ((f ∘ e) z)) from rfl)).mp hi
  rw [mfderiv_comp z (hf'.mdifferentiableAt le_rfl) (he.mdifferentiableAt le_rfl)] at hs
  have hsur : Function.Surjective (fderiv ℝ f 0) := by
    rw [← he0,← mfderiv_eq_fderiv]
    intro y
    obtain ⟨v,hv⟩ := hs y
    exact ⟨_,hv⟩
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (rfl : Module.finrank ℝ ℂ = Module.finrank ℝ ℂ)).mpr hsur,hsur⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientReadouts
