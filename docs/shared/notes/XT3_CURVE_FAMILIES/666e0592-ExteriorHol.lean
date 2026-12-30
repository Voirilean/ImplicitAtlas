import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.AnalyticFrame

/-! Outside the centre the slope is holomorphic in the original coordinates. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.AN ImplicitAtlas.Full.AN.RiemannSphere
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Blowup

variable {E X H : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup H] [NormedSpace ℂ H] [TopologicalSpace X]
  [ChartedSpace H X] {A : Window X}

variable {D M : Type} [NormedAddCommGroup D] [NormedSpace ℂ D] [TopologicalSpace M]
  [ChartedSpace D M] {x : M}

theorem slope {f g : M → ℂ} {s : M → RiemannSphere}
    (hf : ContMDiffAt 𝓘(ℂ,D) 𝓘(ℂ,ℂ) ω f x)
    (hg : ContMDiffAt 𝓘(ℂ,D) 𝓘(ℂ,ℂ) ω g x) (h : f x ≠ 0 ∨ g x ≠ 0)
    (he : ∀ᶠ y in 𝓝 x, inc (f y) (g y) (s y)) :
    ContMDiffAt 𝓘(ℂ,D) 𝓘(ℂ,ℂ) ω s x := by
  rcases h with h|h
  · refine ((sphere_inv true _).comp x (divide_at hg hf h)).congr_of_eventuallyEq ?_
    filter_upwards [he,hf.continuousAt.eventually_ne h] with y hy hn
    have hu := (inc_at_ne hn).mp ((inc_reverse _ _ _).mp hy)
    exact ((inv_inv (s y)).symm.trans (congrArg inv hu))
  · refine ((sphere_inv false _).comp x (divide_at hf hg h)).congr_of_eventuallyEq ?_
    filter_upwards [he,hg.continuousAt.eventually_ne h] with y hy hn
    exact (inc_at_ne hn).mp hy

namespace AnalyticFrame
variable (B : AnalyticFrame A E H)

theorem coordinates {u : M → X} (hu : ContMDiffAt 𝓘(ℂ,D) 𝓘(ℂ,H) ω u x)
    (hx : u x ∈ A.inner) : ContMDiffAt 𝓘(ℂ,D) 𝓘(ℂ,Plane E) ω (B.φ ∘ u) x :=
  (B.chart.contMDiffAt (B.φ.open_source.mem_nhds (B.domain hx.1))).comp x hu

include B in
theorem outside {u : M → A.T} (hu : ContMDiffAt 𝓘(ℂ,D) 𝓘(ℂ,H) ω (A.down ∘ u) x)
    (hx : A.down (u x) ∉ A.centre) : good (D := D) A H u x := by
  refine ⟨hu,?_⟩
  intro hi
  let F := B.φ ∘ (A.down ∘ u)
  have hc : ContMDiffAt 𝓘(ℂ,D) 𝓘(ℂ,Plane E) ω F x := B.coordinates hu hi
  have hv : ContMDiffAt 𝓘(ℂ,D) 𝓘(ℂ,ℂ × ℂ) ω (fun y => (F y).2) x :=
    contDiff_snd.contMDiff.contMDiffAt.comp x hc
  apply slope (f := fun y => (F y).2.1) (g := fun y => (F y).2.2)
    (contDiff_fst.contMDiff.contMDiffAt.comp x hv) (contDiff_snd.contMDiff.contMDiffAt.comp x hv)
  · by_cases he : (F x).2.1 = 0
    · exact Or.inr fun h => hx ⟨hi.1,(B.first _ hi.1).symm.trans he,(B.second _ hi.1).symm.trans h⟩
    exact Or.inl he
  filter_upwards [hu.continuousAt (A.inner_open.mem_nhds hi)] with y hy
  exact B.inc_at hy

theorem read_hol {u : M → A.T} (h : good (D := D) A H u x) (j : Bool)
    (hx : u x ∈ Frame.near A j) :
    ContMDiffAt 𝓘(ℂ,D) 𝓘(ℂ,Plane E) ω (B.read j ∘ u) x := by
  let F := B.φ ∘ (A.down ∘ u)
  have hc : ContMDiffAt 𝓘(ℂ,D) 𝓘(ℂ,Plane E) ω F x := B.coordinates h.1 hx.1
  have hb : ContMDiffAt 𝓘(ℂ,D) 𝓘(ℂ,E) ω (fun y => (F y).1) x :=
    contDiff_fst.contMDiff.contMDiffAt.comp x hc
  have hv : ContMDiffAt 𝓘(ℂ,D) 𝓘(ℂ,ℂ × ℂ) ω (fun y => (F y).2) x :=
    contDiff_snd.contMDiff.contMDiffAt.comp x hc
  have hs := (sphere_hol j hx.2).comp x (h.2 hx.1)
  cases j
  · exact pair_at hb (pair_at (contDiff_snd.contMDiff.contMDiffAt.comp x hv) hs)
  · exact pair_at hb (pair_at (contDiff_fst.contMDiff.contMDiffAt.comp x hv) hs)

end AnalyticFrame
end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Blowup
