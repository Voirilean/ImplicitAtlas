import VirtualFundamentalClass.Specs.VirtualFundamentalClass
import VirtualFundamentalClass.Specs.ZeroChartLocalEquation


open VFC
open CategoryTheory TopCat Bundle AlgebraicTopology
open scoped Manifold ContDiff Topology
noncomputable section
namespace XT3PertGen

open Filter

theorem zeroChart_base_derivative_change :
    ∀ {B : Type} [TopologicalSpace B] [T2Space B] 
    {n r : ℕ} [ChartedSpace (Rn n) B] [IsManifold 𝓘(ℝ, Rn n) ∞ B]
    {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (Rn r) E] [VectorBundle ℝ (Rn r) E]
    [ContMDiffVectorBundle ∞ (Rn r) E 𝓘(ℝ, Rn n)]
    (s : Sec n r E) (x w : B), w ∈ (chartAt (Rn n) x).source →
    ∀ (J : Rn n ≃L[ℝ] Rn n), J.toContinuousLinearMap = fderiv ℝ
          (fun u => chartAt (Rn n) x ((chartAt (Rn n) w).symm u)) (chartAt (Rn n) w w) →
    ∀ (d : ℕ) (ψ : PartialHomeomorph (Rn d) ↥(zeros s)), 0 ∈ ψ.source → (ψ 0).val = w →
      ContMDiffOn 𝓘(ℝ, Rn d) 𝓘(ℝ, Rn n) ∞ (fun y => (ψ y).val) ψ.source →
      ∀ v : Rn d, fderiv ℝ (fun y => chartAt (Rn n) x (ψ y).val) 0 v =
        J (fderiv ℝ (fun y => chartAt (Rn n) w (ψ y).val) 0 v) := by
  intro B _ _ n r _ _ E _ _ _ _ _ _ _ s x w hw J hJ d ψ h0 hw0 hψ v
  let c := chartAt (Rn n) w
  let b := chartAt (Rn n) x
  let g := fun y => (ψ y).val
  let F := c ∘ g
  let T := b ∘ c.symm
  have hg : ContMDiffAt 𝓘(ℝ, Rn d) 𝓘(ℝ, Rn n) ∞ g 0 :=
    hψ.contMDiffAt (ψ.open_source.mem_nhds h0)
  have hg0 : g 0 = w := hw0
  have hc : w ∈ c.source := mem_chart_source _ _
  have hc0 : g 0 ∈ c.source := hg0.symm ▸ hc
  have hF : ContDiffAt ℝ ∞ F 0 := by
    have h : ContMDiffAt 𝓘(ℝ, Rn n) 𝓘(ℝ, Rn n) ∞ c (g 0) :=
      contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds hc0)
    exact (h.comp 0 hg).contDiffAt
  have hT : ContDiffAt ℝ ∞ T (c w) := by
    have hi : ContMDiffAt 𝓘(ℝ, Rn n) 𝓘(ℝ, Rn n) ∞ c.symm (c w) :=
      contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds (c.map_source hc))
    have hb : ContMDiffAt 𝓘(ℝ, Rn n) 𝓘(ℝ, Rn n) ∞ b (c.symm (c w)) := by
      rw [c.left_inv hc]
      exact contMDiffOn_chart.contMDiffAt (b.open_source.mem_nhds hw)
    exact (hb.comp (c w) hi).contDiffAt
  have he : b ∘ g =ᶠ[𝓝 0] T ∘ F := by
    filter_upwards [hg.continuousAt.eventually (c.open_source.eventually_mem hc0)] with y hy
    exact congrArg b (c.left_inv hy).symm
  have hF0 : F 0 = c w := congrArg c hg0
  have hT0 : ContDiffAt ℝ ∞ T (F 0) := hF0.symm ▸ hT
  change J.toContinuousLinearMap = fderiv ℝ T (c w) at hJ
  change fderiv ℝ (b ∘ g) 0 v = J (fderiv ℝ F 0 v)
  rw [he.fderiv_eq (𝕜 := ℝ), fderiv_comp 0 (hT0.differentiableAt (by simp))
    (hF.differentiableAt (by simp)), hF0, ← hJ]
  rfl

end XT3PertGen
end
