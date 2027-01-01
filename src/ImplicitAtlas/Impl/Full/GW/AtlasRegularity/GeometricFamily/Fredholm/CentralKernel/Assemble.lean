import Mathlib

/-!
# Assembling a smooth vector field from its coordinates

`deriv_chart_exp` identifies the derivative of `s ↦ χ (e (s • v))`, for a map `e` with
identity derivative at `0`, with the fibre coordinate of the tangent vector `⟨e 0, v⟩`.
`contMDiffAt_tangent_of_coord` then turns a smooth coordinate expression into a smooth map
into the tangent bundle.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.CentralKernel

variable {V X : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace X] [ChartedSpace V X] [IsManifold 𝓘(ℝ, V) ∞ X]

lemma deriv_chart_exp {e : V → X} {x x₀ : X} {v : V}
    (he : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) e 0) (h0 : e 0 = x)
    (hd : ∀ y : V, mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e 0 y = y)
    (hx : x ∈ (chartAt V x₀).source) :
    HasDerivAt (fun s : ℝ => extChartAt 𝓘(ℝ, V) x₀ (e (s • v)))
      (trivializationAt V (TangentSpace 𝓘(ℝ, V)) x₀ (⟨x, v⟩ : TangentBundle 𝓘(ℝ, V) X)).2 0 := by
  subst h0
  have hχ : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (extChartAt 𝓘(ℝ, V) x₀) (e 0) :=
    mdifferentiableAt_extChartAt (I := 𝓘(ℝ, V)) hx
  have hcomp : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (extChartAt 𝓘(ℝ, V) x₀ ∘ e) 0 :=
    hχ.comp (0 : V) he
  have hg : DifferentiableAt ℝ (extChartAt 𝓘(ℝ, V) x₀ ∘ e) 0 :=
    mdifferentiableAt_iff_differentiableAt.1 hcomp
  have hm : fderiv ℝ (extChartAt 𝓘(ℝ, V) x₀ ∘ e) 0 v =
      (trivializationAt V (TangentSpace 𝓘(ℝ, V)) x₀
        (⟨e 0, v⟩ : TangentBundle 𝓘(ℝ, V) X)).2 := by
    rw [← mfderiv_eq_fderiv, mfderiv_comp (0 : V) hχ he]
    change mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (extChartAt 𝓘(ℝ, V) x₀) (e 0)
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e 0 v) = _
    rw [hd, TangentBundle.trivializationAt_apply, hχ.mfderiv]
    rfl
  have hline : HasDerivAt (fun s : ℝ => s • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
  have hf : HasFDerivAt (extChartAt 𝓘(ℝ, V) x₀ ∘ e)
      (fderiv ℝ (extChartAt 𝓘(ℝ, V) x₀ ∘ e) 0) ((0 : ℝ) • v) := by
    rw [zero_smul]; exact hg.hasFDerivAt
  rw [← hm]
  exact hf.comp_hasDerivAt (0 : ℝ) hline

/-- If the fibre coordinate of `v` is, in the surface chart at `z₀`, a smooth function `w`,
then `z ↦ ⟨f z, v z⟩` is smooth at `z₀`. -/
lemma contMDiffAt_tangent_of_coord {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℝ, ℂ) ∞ S] {f : S → X} {v : S → V} {z₀ : S} {w : ℂ → V}
    (hf : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, V) ∞ f z₀)
    (hw : ContDiffAt ℝ ∞ w (extChartAt 𝓘(ℝ, ℂ) z₀ z₀))
    (he : ∀ᶠ z in 𝓝 z₀,
      (trivializationAt V (TangentSpace 𝓘(ℝ, V)) (f z₀)
        (⟨f z, v z⟩ : TangentBundle 𝓘(ℝ, V) X)).2 = w (extChartAt 𝓘(ℝ, ℂ) z₀ z)) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, V).tangent ∞
      (fun z => (⟨f z, v z⟩ : TangentBundle 𝓘(ℝ, V) X)) z₀ :=
  (Bundle.contMDiffAt_totalSpace _ _).2
    ⟨hf, (hw.contMDiffAt.comp z₀ contMDiffAt_extChartAt).congr_of_eventuallyEq he⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.CentralKernel
