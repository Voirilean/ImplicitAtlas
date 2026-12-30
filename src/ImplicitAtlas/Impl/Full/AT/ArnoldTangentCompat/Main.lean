import ImplicitAtlas.Impl.Full.AT.HamiltonEquation.Basic

/-!
# Chart independence of the Hamilton equation

Pardon, Definition 10.1.2. We use the sign of the chartwise equation in AT02,
so its velocity is the negative of the positive-contraction field of AN.
-/

open scoped Manifold ContDiff Topology

namespace ImplicitAtlas.Full.AT.ArnoldTangentCompat

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]

section Change
variable [IsManifold 𝓘(ℝ, E) ∞ X]

/-- Write a smooth germ in the coordinates of any chart containing its base point. -/
private theorem inChart {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p z : X} (hp : z ∈ (chartAt E p).source) {f : X → F}
    (hf : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f z) :
    DifferentiableAt ℝ (fun y => f ((chartAt E p).symm y)) (chartAt E p z) := by
  have hy : chartAt E p z ∈ (extChartAt 𝓘(ℝ, E) p).target := by
    simpa [extChartAt] using (chartAt E p).map_source hp
  have hψ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (chartAt E p).symm (chartAt E p z) := by
    simpa [extChartAt] using
      (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) p).contMDiffAt
        ((isOpen_extChartAt_target p).mem_nhds hy)
  have hf' : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f ((chartAt E p).symm (chartAt E p z)) := by
    rwa [(chartAt E p).left_inv hp]
  exact mdifferentiableAt_iff_differentiableAt.mp
    ((hf'.comp _ hψ).mdifferentiableAt (by simp))

private theorem transition {p q z : X} (hp : z ∈ (chartAt E p).source)
    (hq : z ∈ (chartAt E q).source) :
    DifferentiableAt ℝ (fun y => chartAt E q ((chartAt E p).symm y)) (chartAt E p z) := by
  apply inChart hp (f := chartAt E q)
  simpa [extChartAt] using contMDiffAt_extChartAt' (I := 𝓘(ℝ, E)) (n := ∞) hq

/-- Continuity keeps the curve in the source of the chart being inverted. -/
private theorem moveVelocity {γ : ℝ → X} {t : ℝ} {p q : X} {v : E}
    (hc : Continuous γ) (hp : γ t ∈ (chartAt E p).source) (hq : γ t ∈ (chartAt E q).source)
    (hv : HasDerivAt (fun s => chartAt E p (γ s)) v t) :
    HasDerivAt (fun s => chartAt E q (γ s))
      (fderiv ℝ (fun y => chartAt E q ((chartAt E p).symm y)) (chartAt E p (γ t)) v) t := by
  have h := (transition hp hq).hasFDerivAt.comp_hasDerivAt t hv
  apply h.congr_of_eventuallyEq
  filter_upwards [hc.continuousAt.preimage_mem_nhds ((chartAt E p).open_source.mem_nhds hp)]
    with s hs
  exact congrArg (chartAt E q) ((chartAt E p).left_inv hs).symm

/-- The differential of the Hamiltonian pulls back by the same transition. -/
private theorem moveDifferential {p q z : X} (hp : z ∈ (chartAt E p).source)
    (hq : z ∈ (chartAt E q).source) {f : X → ℝ}
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f) (w : E) :
    fderiv ℝ (fun y => f ((chartAt E p).symm y)) (chartAt E p z) w =
      fderiv ℝ (fun y => f ((chartAt E q).symm y)) (chartAt E q z)
        (fderiv ℝ (fun y => chartAt E q ((chartAt E p).symm y)) (chartAt E p z) w) := by
  let T := fun y => chartAt E q ((chartAt E p).symm y)
  let g := fun y => f ((chartAt E q).symm y)
  have ht : T (chartAt E p z) = chartAt E q z := by
    simp only [T, (chartAt E p).left_inv hp]
  have hd : DifferentiableAt ℝ g (T (chartAt E p z)) := by
    rw [ht]
    exact inChart hq (hf z)
  have hc := (chartAt E p).continuousAt_symm ((chartAt E p).map_source hp)
  have hq' : (chartAt E p).symm (chartAt E p z) ∈ (chartAt E q).source := by
    rwa [(chartAt E p).left_inv hp]
  have he : (fun y => f ((chartAt E p).symm y)) =ᶠ[𝓝 (chartAt E p z)] g ∘ T := by
    filter_upwards [hc.preimage_mem_nhds ((chartAt E q).open_source.mem_nhds hq')] with y hy
    exact congrArg f ((chartAt E q).left_inv hy).symm
  have hT : DifferentiableAt ℝ T (chartAt E p z) := transition hp hq
  rw [he.fderiv_eq, fderiv_comp _ hd hT, ht]
  rfl

end Change

/-- Equivalence for the same Hamiltonian and flow, with no time periodicity required. -/
theorem proved (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : Type) [TopologicalSpace X] [ChartedSpace E X]
    (σ : AN.SymplecticStructure 𝓘(ℝ, E) X)
    (form : LocalTwoForm E X) (H : ℝ → X → ℝ) :
    hamiltonFlowTangentBundleCompat E σ form H := by
  intro hmatch hform hH flow h0 hcont
  letI := σ.manifold
  have hs : ∀ t, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (H t) := by
    intro t
    exact hH.comp ((contMDiff_const (c := t)).prod_mk contMDiff_id)
  have hneg (t : ℝ) (z : X) (w : E) :
      form z (chartAt E z z) (-(AN.hamiltonianField σ (H t) z) : E) w =
        -(fderiv ℝ (fun y => H t ((chartAt E z).symm y)) (chartAt E z z) w) := by
    have hd := (hs t z).mdifferentiableAt (by simp)
    rw [← hmatch z, map_neg, LinearMap.neg_apply, AN.hamiltonianField_spec]
    simp [mfderiv, hd, writtenInExtChartAt, extChartAt, Function.comp_def]
    rfl
  constructor
  · intro h t x
    have hz := mem_chart_source E (flow t x)
    obtain ⟨v, hv, hvform⟩ := h.2.2 t x (flow t x) hz
    have he := hamiltonVectorUnique E (H := H) hform t (flow t x)
      ((chartAt E (flow t x)).map_source hz) hvform (hneg t (flow t x))
    exact he ▸ hv
  · intro h
    refine ⟨h0, hcont, ?_⟩
    intro t x p hp
    have hc : Continuous (fun s => flow s x) :=
      hcont.comp (continuous_id.prod_mk (continuous_const (y := x)))
    have hz := mem_chart_source E (flow t x)
    have hv := moveVelocity hc hz hp (h t x)
    refine ⟨_, hv, ?_⟩
    intro w
    -- Returning along the inverse change recovers the original derivative.
    have hback := (moveVelocity hc hp hz hv).unique (h t x)
    rw [hform.2 p (flow t x) (flow t x) hp hz, hback, hneg,
      moveDifferential hp hz (hs t) w]

end ImplicitAtlas.Full.AT.ArnoldTangentCompat
