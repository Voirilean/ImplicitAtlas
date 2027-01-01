import ImplicitAtlas.Impl.Full.GW.VerticalRegularity.Charts

/-! Derivative of the fibre transport of a model along a vertical ray, applied to a section
which vanishes at the base point. -/

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.Stabilization.ModelTransport

open Set Filter Topology Bundle
open scoped Manifold ContDiff
open ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical

set_option maxHeartbeats 1000000

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  {a : ThickenedMap J β α} {k : ℕ} {p : ℝ} {M : Model a k p}

theorem deriv_model_transport (c : Coordinates M) (x : X) (u : V) (R : ℝ → V) (r' w : V)
    (hR0 : R 0 = 0)
    (hr : HasDerivAt
      (fun t : ℝ => (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x) (c.exp x (t • u : V)) (R t) : V))
      r' 0)
    (hw : (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x) x w : V) = r') :
    HasDerivAt (fun t : ℝ => (c.transport x (t • u : V) (R t) : V)) w 0 := by
  letI := J.ac.manifold
  letI := J.ac.finite
  haveI : IsManifold 𝓘(ℝ, V) 1 X := IsManifold.of_le (n := ∞) (mod_cast le_top)
  set φ := chartAt V x with hφ
  -- inverse of the differential of the chart
  let D : X → V → V := fun z v => (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) φ.symm (φ z) v : V)
  have hDinv : ∀ z ∈ φ.source, ∀ v : V, D z (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) φ z v) = v := by
    intro z hz v
    have h := (mdifferentiable_chart (I := 𝓘(ℝ, V)) (H := V) x).symm_comp_deriv hz
    exact DFunLike.congr_fun h v
  -- the section along the ray
  have hsec : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, V).tangent ∞
      (fun t : ℝ => (⟨x, (t • u : V)⟩ : TangentBundle 𝓘(ℝ, V) X)) 0 := by
    rw [contMDiffAt_totalSpace]
    refine ⟨contMDiffAt_const, ?_⟩
    have h : (fun t : ℝ => (trivializationAt V (TangentSpace 𝓘(ℝ, V)) x
        (⟨x, (t • u : V)⟩ : TangentBundle 𝓘(ℝ, V) X)).2) = fun t : ℝ => t • u := by
      funext t
      exact tangentCoordChange_self (I := 𝓘(ℝ, V)) (mem_extChartAt_source x)
    show ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, V) ∞ (fun t : ℝ => (trivializationAt V (TangentSpace 𝓘(ℝ, V)) x
        (⟨x, (t • u : V)⟩ : TangentBundle 𝓘(ℝ, V) X)).2) 0
    rw [h]
    exact (contDiff_id.smul contDiff_const).contMDiff.contMDiffAt
  have hsec0 : (⟨x, ((0:ℝ) • u : V)⟩ : TangentBundle 𝓘(ℝ, V) X) = ⟨x, 0⟩ := by
    rw [zero_smul]
  -- continuity of the exponential along the ray
  have hexp : ContinuousAt (fun t : ℝ => c.exp x (t • u : V)) 0 := by
    have h1 := c.smooth x
    rw [← hsec0] at h1
    exact (h1.comp (0 : ℝ) hsec).continuousAt
  have hexp0 : c.exp x ((0 : ℝ) • u : V) = x := by
    rw [zero_smul]
    exact c.based x
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), c.exp x (t • u : V) ∈ φ.source :=
    hexp.preimage_mem_nhds (φ.open_source.mem_nhds (by rw [hexp0]; exact mem_chart_source V x))
  -- the transported constant vectors
  let T : ℝ → V → V := fun t v =>
    (c.transport x (t • u : V) (D (c.exp x (t • u : V)) v) : V)
  have hT : ∀ e : V, DifferentiableAt ℝ (fun t => T t e) 0 := by
    intro e
    have h1 := c.smoothTransport x e
    have hpair : ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, V).tangent.prod 𝓘(ℝ, V)) ∞
        (fun t : ℝ => ((⟨x, (t • u : V)⟩ : TangentBundle 𝓘(ℝ, V) X), e)) 0 :=
      hsec.prod_mk contMDiffAt_const
    rw [← hsec0] at h1
    have h2 := h1.comp (0 : ℝ) hpair
    have h3 := ((contMDiffAt_totalSpace _ _).1 h2).2
    have h4 : (fun t : ℝ => (trivializationAt V (TangentSpace 𝓘(ℝ, V)) x
        (⟨x, T t e⟩ : TangentBundle 𝓘(ℝ, V) X)).2) = fun t => T t e := by
      funext t
      exact tangentCoordChange_self (I := 𝓘(ℝ, V)) (mem_extChartAt_source x)
    change ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, V) ∞ (fun t : ℝ => (trivializationAt V (TangentSpace 𝓘(ℝ, V)) x
        (⟨x, T t e⟩ : TangentBundle 𝓘(ℝ, V) X)).2) 0 at h3
    rw [h4] at h3
    exact (contMDiffAt_iff_contDiffAt.1 h3).differentiableAt (by simp)
  let b := Module.finBasis ℝ V
  set r : ℝ → V := fun t =>
    (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) φ (c.exp x (t • u : V)) (R t) : V) with hrdef
  have hr0 : r 0 = 0 := by
    show (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) φ (c.exp x ((0:ℝ) • u : V)) (R 0) : V) = 0
    rw [hR0]
    exact map_zero (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) φ (c.exp x ((0:ℝ) • u : V)))
  have hlin : ∀ (t : ℝ) (v : V), T t v = ∑ i, b.repr v i • T t (b i) := by
    intro t v
    let L : V →ₗ[ℝ] V := (c.transport x (t • u : V)).toLinearMap ∘ₗ
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) φ.symm (φ (c.exp x (t • u : V))) : V →L[ℝ] V).toLinearMap
    have hL : ∀ z : V, L z = T t z := fun _ => rfl
    rw [← hL]
    conv_lhs => rw [← b.sum_repr v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [_root_.map_smul, hL]
  have heq : (fun t : ℝ => (c.transport x (t • u : V) (R t) : V)) =ᶠ[𝓝 0]
      (fun t => ∑ i, b.repr (r t) i • T t (b i)) := by
    filter_upwards [hnear] with t ht
    have h1 : D (c.exp x (t • u : V)) (r t) = R t := hDinv _ ht (R t)
    rw [← hlin]
    show _ = (c.transport x (t • u : V) (D (c.exp x (t • u : V)) (r t)) : V)
    rw [h1]
  have hco : ∀ i, HasDerivAt (fun t => b.repr (r t) i) (b.repr r' i) 0 := by
    intro i
    exact ((LinearMap.toContinuousLinearMap (b.coord i)).hasFDerivAt
      (x := r 0)).comp_hasDerivAt (0:ℝ) hr
  have hsum : HasDerivAt (fun t => ∑ i, b.repr (r t) i • T t (b i))
      (∑ i, (b.repr (r 0) i • deriv (fun t => T t (b i)) 0 + b.repr r' i • T 0 (b i))) 0 :=
    HasDerivAt.sum fun i _ => (hco i).smul (hT (b i)).hasDerivAt
  have hval : (∑ i, (b.repr (r 0) i • deriv (fun t => T t (b i)) 0 + b.repr r' i • T 0 (b i)))
      = w := by
    have h1 : ∀ i, b.repr (r 0) i = 0 := fun i => by rw [hr0, map_zero]; rfl
    simp only [h1, zero_smul, zero_add]
    rw [← hlin]
    have hgen : ∀ ξ : V, ξ = 0 → (c.transport x ξ (D (c.exp x ξ) r') : V) = w := by
      rintro ξ rfl
      refine (c.identity x _).trans ?_
      have h2 : D (c.exp x (0 : V)) r' = D x r' := congrArg (fun z => D z r') (c.based x)
      refine h2.trans ?_
      rw [← hw]
      exact hDinv x (mem_chart_source V x) w
    exact hgen _ (zero_smul ℝ u)
  rw [hval] at hsum
  exact hsum.congr_of_eventuallyEq heq

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.Stabilization.ModelTransport
