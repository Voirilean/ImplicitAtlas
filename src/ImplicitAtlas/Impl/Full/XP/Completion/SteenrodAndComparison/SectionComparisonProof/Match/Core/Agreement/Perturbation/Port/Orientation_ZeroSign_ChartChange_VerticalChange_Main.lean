import VirtualFundamentalClass.Specs.VirtualFundamentalClass
import VirtualFundamentalClass.Specs.ZeroChartLocalEquation

open VFC
open CategoryTheory TopCat Bundle AlgebraicTopology
open scoped Manifold ContDiff Topology
noncomputable section
namespace XT3PertGen

set_option maxHeartbeats 1000000 in
theorem localEq_change_at_zero :
    ∀ {B : Type} [TopologicalSpace B] [T2Space B] 
    {n r : ℕ} [ChartedSpace (Rn n) B] [IsManifold 𝓘(ℝ, Rn n) ∞ B]
    {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (Rn r) E] [VectorBundle ℝ (Rn r) E]
    [ContMDiffVectorBundle ∞ (Rn r) E 𝓘(ℝ, Rn n)]
    (s : Sec n r E) (x w : B), w ∈ zeros s → w ∈ (chartAt (Rn n) x).source →
    ∀ (he : w ∈ (trivializationAt (Rn r) E x).baseSet)
      (J : Rn n ≃L[ℝ] Rn n) (K : Rn r ≃L[ℝ] Rn r),
      J.toContinuousLinearMap = fderiv ℝ
          (fun u => chartAt (Rn n) x ((chartAt (Rn n) w).symm u)) (chartAt (Rn n) w w) →
      (∀ v : E w, K (((trivializationAt (Rn r) E w).continuousLinearEquivAt ℝ w
          (FiberBundle.mem_baseSet_trivializationAt (Rn r) E w)) v) =
          ((trivializationAt (Rn r) E x).continuousLinearEquivAt ℝ w he) v) →
      ∀ u : Rn n, fderiv ℝ (localEq s x) (chartAt (Rn n) x w) (J u) = K (vertical s w u) :=
  by
  intro B _ _ n r _ _ E _ _ _ _ _ _ _ s x w hz hcw he J K hJ hK u
  let c := chartAt (Rn n) w
  let d := chartAt (Rn n) x
  let e := trivializationAt (Rn r) E w
  let f := trivializationAt (Rn r) E x
  let a := c w
  let T := fun y : Rn n => d (c.symm y)
  let G := fun y : Rn n => (e.coordChangeL ℝ f (c.symm y) : Rn r →L[ℝ] Rn r)
  have hc : w ∈ c.source := mem_chart_source _ _
  have ha : c.symm a = w := c.left_inv hc
  have hw : w ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  have h1 : (1 : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have hci : ContMDiffAt 𝓘(ℝ, Rn n) 𝓘(ℝ, Rn n) ∞ c.symm a :=
    contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds (c.map_source hc))
  -- Smoothness of the transition in base and fibre coordinates.
  have hT : HasFDerivAt T J.toContinuousLinearMap a := by
    have hd : ContMDiffAt 𝓘(ℝ, Rn n) 𝓘(ℝ, Rn n) ∞ d w :=
      contMDiffOn_chart.contMDiffAt (d.open_source.mem_nhds hcw)
    have h : ContMDiffAt 𝓘(ℝ, Rn n) 𝓘(ℝ, Rn n) ∞ T a := hd.comp_of_eq hci ha
    rw [hJ]
    exact (h.contDiffAt.differentiableAt h1).hasFDerivAt
  have hG : ContMDiffAt 𝓘(ℝ, Rn n) 𝓘(ℝ, Rn r →L[ℝ] Rn r) ∞ G a := by
    refine ContMDiffAt.coordChangeL (IB := 𝓘(ℝ, Rn n)) hci ?_ ?_
    · rw [ha]; exact hw
    · rw [ha]; exact he
  have hGa (z : Rn r) : G a z = K z := by
    obtain ⟨v, rfl⟩ := (e.continuousLinearEquivAt ℝ w hw).surjective z
    unfold G
    rw [ha, ContinuousLinearEquiv.coe_coe, Trivialization.coordChangeL_apply _ _ ⟨hw, he⟩]
    change (f (TotalSpace.mk' (Rn r) w (e.symm w
      (e (TotalSpace.mk' (Rn r) w v)).2))).2 = _
    rw [Trivialization.symm_apply_apply_mk _ hw]
    exact (hK v).symm
  -- Both expressions describe the same section near a.
  have hrel : localEq s x ∘ T =ᶠ[𝓝 a] fun y => G y (localEq s w y) := by
    have hm : d.source ∩ e.baseSet ∩ f.baseSet ∈ 𝓝 (c.symm a) := by
      rw [ha]
      exact ((d.open_source.inter e.open_baseSet).inter f.open_baseSet).mem_nhds
        ⟨⟨hcw, hw⟩, he⟩
    filter_upwards [hci.continuousAt.eventually_mem hm] with y hy
    obtain ⟨⟨hyc, hye⟩, hyf⟩ := hy
    dsimp only [Function.comp_apply, localEq, T, G]
    rw [d.left_inv hyc, ContinuousLinearEquiv.coe_coe,
      Trivialization.coordChangeL_apply _ _ ⟨hye, hyf⟩,
      Trivialization.symm_apply_apply_mk _ hye]
  have hx : ContDiffAt ℝ ∞ (localEq s x) (d w) := by
    let σ : B → TotalSpace (Rn r) E := fun y => TotalSpace.mk' (Rn r) y (s y)
    have hs : ContMDiff 𝓘(ℝ, Rn n) (𝓘(ℝ, Rn n).prod 𝓘(ℝ, Rn r)) ∞ σ :=
      s.contMDiff_toFun
    have hi : ContMDiffAt 𝓘(ℝ, Rn n) 𝓘(ℝ, Rn n) ∞ d.symm (d w) :=
      contMDiffOn_chart_symm.contMDiffAt (d.open_target.mem_nhds (d.map_source hcw))
    have hm : σ (d.symm (d w)) ∈ f.source := by
      rw [d.left_inv hcw]
      exact f.mem_source.mpr he
    have hf : ContMDiffAt (𝓘(ℝ, Rn n).prod 𝓘(ℝ, Rn r)) (𝓘(ℝ, Rn n).prod 𝓘(ℝ, Rn r)) ∞ f
        (σ (d.symm (d w))) := f.contMDiffOn.contMDiffAt (f.open_source.mem_nhds hm)
    exact ((hf.comp (f := σ ∘ d.symm) _ ((hs _).comp (f := d.symm) _ hi)).snd).contDiffAt
  have hFx : HasFDerivAt (localEq s x) (fderiv ℝ (localEq s x) (d w)) (T a) := by
    unfold T
    rw [ha]
    exact (hx.differentiableAt h1).hasFDerivAt
  have hz0 : localEq s w a = 0 := localEq_base s ⟨w, hz⟩
  have hFw : ContDiffAt ℝ ∞ (localEq s w) a :=
    (localEq_eventually s ⟨w, hz⟩).self_of_nhds.1
  have hp := (hG.contDiffAt.differentiableAt h1).hasFDerivAt.clm_apply
    (hFw.differentiableAt h1).hasFDerivAt
  have hp' := (hp.congr_of_eventuallyEq hrel).congr_fderiv
    (g' := (G a).comp (fderiv ℝ (localEq s w) a)) (by simp only [hz0, map_zero, add_zero])
  have h := (hFx.comp a hT).unique hp'
  exact (DFunLike.congr_fun h u).trans (hGa _)

end XT3PertGen
end
