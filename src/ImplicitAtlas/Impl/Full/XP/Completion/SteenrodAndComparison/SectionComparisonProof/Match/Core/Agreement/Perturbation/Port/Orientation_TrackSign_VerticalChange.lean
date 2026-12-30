import VirtualFundamentalClass.Specs.VirtualFundamentalClass
import VirtualFundamentalClass.Impl.Perturbation.CylChartChange

open VFC
open CategoryTheory TopCat Bundle AlgebraicTopology
open scoped Manifold ContDiff Topology
noncomputable section
namespace XT3PertGen

set_option maxHeartbeats 1000000 in
theorem track_vertical_change :
    ∀ {B : Type} [TopologicalSpace B] [T2Space B] 
    {n r : ℕ} [ChartedSpace (Rn n) B] [IsManifold 𝓘(ℝ, Rn n) ∞ B]
    {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (Rn r) E] [VectorBundle ℝ (Rn r) E]
    [ContMDiffVectorBundle ∞ (Rn r) E 𝓘(ℝ, Rn n)]
    (s : Sec n r E) (P : ℝ → Sec n r E),
    ContMDiff ((𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Rn n)) ((𝓘(ℝ, Rn n)).prod 𝓘(ℝ, Rn r)) ∞
      (fun z : ℝ × B => TotalSpace.mk' (Rn r) z.2 (P z.1 z.2)) →
    ∀ (x w : B) (t : ℝ), w ∈ zeros (s + P t) → w ∈ (chartAt (Rn n) x).source →
    ∀ (he : w ∈ (trivializationAt (Rn r) E x).baseSet)
      (J : Rn n ≃L[ℝ] Rn n) (K : Rn r ≃L[ℝ] Rn r),
      J.toContinuousLinearMap = fderiv ℝ
          (fun u => chartAt (Rn n) x ((chartAt (Rn n) w).symm u)) (chartAt (Rn n) w w) →
      (∀ v : E w, K (((trivializationAt (Rn r) E w).continuousLinearEquivAt ℝ w
          (FiberBundle.mem_baseSet_trivializationAt (Rn r) E w)) v) =
          ((trivializationAt (Rn r) E x).continuousLinearEquivAt ℝ w he) v) →
      ∀ (τ : ℝ) (u : Rn n),
        fderiv ℝ (fun u : ℝ × Rn n => (trivializationAt (Rn r) E x (TotalSpace.mk' (Rn r) ((chartAt (Rn n) x).symm u.2) ((s + P u.1) ((chartAt (Rn n) x).symm u.2)))).2) (t, chartAt (Rn n) x w) (τ, J u) =
          K (familyD s P t w (τ, u)) := by
  intro B _ _ n r _ _ E _ _ _ _ _ _ _ s P hP x w t hz hcw he J K hJ hK τ u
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
  -- Time is unchanged by the transition of base charts.
  let z := (t, a)
  let S := fun y : ℝ × Rn n => (y.1, T y.2)
  let H := fun y : ℝ × Rn n => G y.2
  have hsnd : HasFDerivAt (fun y : ℝ × Rn n => y.2) (ContinuousLinearMap.snd ℝ ℝ (Rn n)) z :=
    hasFDerivAt_snd
  have hS : HasFDerivAt S ((ContinuousLinearMap.fst ℝ ℝ (Rn n)).prod
      (J.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ ℝ (Rn n)))) z :=
    hasFDerivAt_fst.prod (HasFDerivAt.comp (g := T) z hT hsnd)
  have hH := (hG.contDiffAt.differentiableAt h1).hasFDerivAt.comp z hsnd
  have hrel : fibB s P x ∘ S =ᶠ[𝓝 z] fun y => H y (fibB s P w y) := by
    have hm : d.source ∩ e.baseSet ∩ f.baseSet ∈ 𝓝 (c.symm a) := by
      rw [ha]
      exact ((d.open_source.inter e.open_baseSet).inter f.open_baseSet).mem_nhds
        ⟨⟨hcw, hw⟩, he⟩
    have hcont : ContinuousAt (fun y : ℝ × Rn n => c.symm y.2) z :=
      hci.continuousAt.comp (f := Prod.snd) continuousAt_snd
    filter_upwards [hcont.eventually_mem hm] with y hy
    obtain ⟨⟨hyc, hye⟩, hyf⟩ := hy
    dsimp only [Function.comp_apply, fibB, S, T, H, G]
    rw [d.left_inv hyc, ContinuousLinearEquiv.coe_coe,
      Trivialization.coordChangeL_apply _ _ ⟨hye, hyf⟩,
      Trivialization.symm_apply_apply_mk _ hye]
  have hFx : HasFDerivAt (fibB s P x) (fderiv ℝ (fibB s P x) (t, d w)) (S z) := by
    change HasFDerivAt _ _ (t, d (c.symm a))
    rw [ha]
    exact ((fibB_contDiffAt s P hP x w t hcw he).differentiableAt h1).hasFDerivAt
  have hFw := ((fibB_contDiffAt s P hP w w t hc hw).differentiableAt h1).hasFDerivAt
  -- At this zero, the derivative of the frame change multiplies the zero vector.
  have hz0 : fibB s P w z = 0 := by
    have hz' : (s + P t) w = 0 := hz
    dsimp only [fibB, z]
    rw [ha, hz']
    exact (e.linear ℝ hw).map_zero
  have hp := hH.clm_apply hFw
  have hp' := (hp.congr_of_eventuallyEq hrel).congr_fderiv
    (g' := (G a).comp (fderiv ℝ (fibB s P w) z)) (by simp only [hz0, map_zero, add_zero]; rfl)
  have h := (hFx.comp z hS).unique hp'
  exact (DFunLike.congr_fun h (τ, u)).trans (hGa _)

end XT3PertGen
end
