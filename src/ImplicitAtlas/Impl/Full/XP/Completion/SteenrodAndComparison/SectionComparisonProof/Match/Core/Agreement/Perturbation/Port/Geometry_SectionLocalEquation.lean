import VirtualFundamentalClass.Specs.VirtualFundamentalClass

open VFC
open CategoryTheory TopCat Bundle AlgebraicTopology
open scoped Manifold ContDiff Topology
noncomputable section
namespace XT3PertGen

/-- The fixed fibre coordinate near a zero, as in Okonek–Teleman §3.1, footnote 2. -/
theorem section_local_equation :
    ∀ {B : Type} [TopologicalSpace B] [T2Space B] 
    {n r : ℕ} [ChartedSpace (Rn n) B] [IsManifold 𝓘(ℝ, Rn n) ∞ B]
    {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (Rn r) E] [VectorBundle ℝ (Rn r) E]
    [ContMDiffVectorBundle ∞ (Rn r) E 𝓘(ℝ, Rn n)]
    (s : Sec n r E) (x : ↥(zeros s)),
    let c := chartAt (Rn n) x.val
    let u₀ := c x.val
    ∃ F : Rn n → Rn r, F u₀ = 0 ∧ fderiv ℝ F u₀ = vertical s x.val ∧
      ∀ᶠ u in 𝓝 u₀, ContDiffAt ℝ ∞ F u ∧ (F u = 0 ↔ c.symm u ∈ zeros s) := by
  intro B _ _ n r _ _ E _ _ _ _ _ _ _ s x c u₀
  let e := trivializationAt (Rn r) E x.val
  let σ : B → TotalSpace (Rn r) E := fun y => TotalSpace.mk' (Rn r) y (s y)
  let F : Rn n → Rn r := fun u => (e (σ (c.symm u))).2
  have hx : x.val ∈ c.source := mem_chart_source _ _
  have hu : u₀ ∈ c.target := c.map_source hx
  have he : x.val ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  have hzero (y : B) (hy : y ∈ e.baseSet) :
      (e (σ y)).2 = 0 ↔ y ∈ zeros s := by
    exact (e.continuousLinearEquivAt ℝ y hy).map_eq_zero_iff
  refine ⟨F, ?_, rfl, ?_⟩
  · unfold F u₀
    rw [c.left_inv hx]
    exact (hzero x.val he).mpr x.property
  · have hs : ContMDiff 𝓘(ℝ, Rn n) (𝓘(ℝ, Rn n).prod 𝓘(ℝ, Rn r)) ∞ σ :=
      s.contMDiff_toFun
    have hc : Filter.Tendsto c.symm (𝓝 u₀) (𝓝 x.val) := by
      simpa only [u₀, c.left_inv hx] using (c.continuousAt_symm hu).tendsto
    filter_upwards [c.open_target.mem_nhds hu, hc (e.open_baseSet.mem_nhds he)] with u hu' he'
    refine ⟨?_, hzero _ he'⟩
    have h1 : ContMDiffAt 𝓘(ℝ, Rn n) 𝓘(ℝ, Rn n) ∞ c.symm u :=
      contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds hu')
    have hmem : σ (c.symm u) ∈ e.source := e.mem_source.mpr he'
    have h2 : ContMDiffAt (𝓘(ℝ, Rn n).prod 𝓘(ℝ, Rn r)) (𝓘(ℝ, Rn n).prod 𝓘(ℝ, Rn r)) ∞ e
        (σ (c.symm u)) :=
      e.contMDiffOn.contMDiffAt (e.open_source.mem_nhds hmem)
    exact ((h2.comp (f := σ ∘ c.symm) u ((hs _).comp (f := c.symm) u h1)).snd).contDiffAt

end XT3PertGen
end
