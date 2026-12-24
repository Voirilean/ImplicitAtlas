import ImplicitAtlas.Impl.Full.DM.HolomorphicFlowOrbit.OrbitOpen.Complex
import ImplicitAtlas.Impl.Full.DM.HolomorphicFlowOrbit.OrbitOpen.Chart

/-!
The coordinate derivative of the orbit map of a non-fixed point of a holomorphic `ℂ`-flow on a
compact Riemann surface never vanishes.
-/

open scoped Manifold ContDiff Topology
open Filter

namespace ImplicitAtlas.Full.DM.Impl.HolomorphicFlowOrbit.OrbitOpen.Deriv

open ImplicitAtlas.Full.DM.Impl.HolomorphicFlowOrbit.OrbitOpen.Chart

theorem deriv_chartCoord_ne_zero (K : Type) [TopologicalSpace K] [T2Space K] [CompactSpace K]
    [ConnectedSpace K] [ChartedSpace ℂ K] [IsManifold 𝓘(ℂ, ℂ) ω K]
    (Φ : ℂ → K → K) (_hc : Continuous (fun p : ℂ × K => Φ p.1 p.2))
    (hx : ∀ t, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (Φ t))
    (ht : ∀ x, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun t => Φ t x))
    (h0 : ∀ x, Φ 0 x = x) (hadd : ∀ a b x, Φ (a + b) x = Φ a (Φ b x))
    (x : K) (hx' : ∃ t, Φ t x ≠ x) :
    ∀ t : ℂ, deriv (chartCoord (fun s => Φ s x) (Φ t x)) t ≠ 0 := by
  set α : ℂ → K := fun s => Φ s x with hαdef
  have hα : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω α := ht x
  have hα0 : α 0 = x := h0 x
  have hinv : ∀ t y, Φ (-t) (Φ t y) = y := fun t y => by rw [← hadd, neg_add_cancel, h0]
  -- the chain rule along the flow
  have hchain : ∀ t : ℂ, ∃ c : ℂ, c ≠ 0 ∧
      deriv (chartCoord α (Φ t x)) t = c * deriv (chartCoord α x) 0 := by
    intro t
    set F : ℂ → ℂ := fun z => chartAt ℂ (Φ t x) (Φ t ((chartAt ℂ x).symm z)) with hFdef
    set G : ℂ → ℂ := fun z => chartAt ℂ x (Φ (-t) ((chartAt ℂ (Φ t x)).symm z)) with hGdef
    have ht₁ : α 0 ∈ (chartAt ℂ x).source := by rw [hα0]; exact mem_chart_source ℂ x
    have ht₂ : Φ t (α 0) ∈ (chartAt ℂ (Φ t x)).source := by
      rw [hα0]; exact mem_chart_source ℂ _
    have hg0 : chartCoord α x 0 = chartAt ℂ x x := by
      show chartAt ℂ x (α 0) = chartAt ℂ x x
      rw [hα0]
    have hF : DifferentiableAt ℂ F (chartAt ℂ x x) := by
      have h := differentiableAt_chart_comp hα (hx t) x ht₁ ht₂
      rwa [hg0] at h
    have hkey : deriv (chartCoord α (Φ t x)) t = deriv F (chartAt ℂ x x) *
        deriv (chartCoord α x) 0 := by
      have h := deriv_chart_comp hα (hx t) x ht₁ ht₂
      rw [hg0] at h
      have e : chartCoord (Φ t ∘ α) (Φ t x) = fun s => chartCoord α (Φ t x) (t + s) := by
        funext s
        show chartAt ℂ (Φ t x) (Φ t (Φ s x)) = chartAt ℂ (Φ t x) (Φ (t + s) x)
        rw [hadd]
      rw [e, deriv_comp_const_add, add_zero] at h
      exact h
    have hFx : F (chartAt ℂ x x) = chartAt ℂ (Φ t x) (Φ t x) := by
      simp only [hFdef, (chartAt ℂ x).left_inv (mem_chart_source ℂ x)]
    have hG : DifferentiableAt ℂ G (F (chartAt ℂ x x)) := by
      have hs₁ : α t ∈ (chartAt ℂ (Φ t x)).source := mem_chart_source ℂ _
      have hs₂ : Φ (-t) (α t) ∈ (chartAt ℂ (Φ (-t) (Φ t x))).source := mem_chart_source ℂ _
      have h := differentiableAt_chart_comp hα (hx (-t)) (Φ t x) hs₁ hs₂
      rw [hinv] at h
      rw [hFx]
      exact h
    have hcont : ContinuousAt (fun z => Φ t ((chartAt ℂ x).symm z)) (chartAt ℂ x x) :=
      (hx t).continuous.continuousAt.comp
        ((chartAt ℂ x).continuousAt_symm (mem_chart_target ℂ x))
    have hmem : ∀ᶠ z in 𝓝 (chartAt ℂ x x),
        Φ t ((chartAt ℂ x).symm z) ∈ (chartAt ℂ (Φ t x)).source := by
      refine hcont.preimage_mem_nhds ((chartAt ℂ (Φ t x)).open_source.mem_nhds ?_)
      rw [(chartAt ℂ x).left_inv (mem_chart_source ℂ x)]
      exact mem_chart_source ℂ (Φ t x)
    have htg : ∀ᶠ z in 𝓝 (chartAt ℂ x x), z ∈ (chartAt ℂ x).target :=
      (chartAt ℂ x).open_target.mem_nhds (mem_chart_target ℂ x)
    have hGF : (G ∘ F) =ᶠ[𝓝 (chartAt ℂ x x)] id := by
      filter_upwards [hmem, htg] with z hz hz'
      simp only [Function.comp_apply, hFdef, hGdef, id]
      rw [(chartAt ℂ (Φ t x)).left_inv hz, hinv, (chartAt ℂ x).right_inv hz']
    have h1 := hGF.deriv_eq
    rw [deriv_id, deriv_comp _ hG hF] at h1
    refine ⟨deriv F (chartAt ℂ x x), fun h => ?_, hkey⟩
    rw [h, mul_zero] at h1
    exact zero_ne_one h1
  -- the derivative at the origin does not vanish
  have h00 : deriv (chartCoord α x) 0 ≠ 0 := by
    intro hzero
    have hall : ∀ t, deriv (chartCoord α (α t)) t = 0 := fun t => by
      obtain ⟨c, -, h⟩ := hchain t
      rw [hzero, mul_zero] at h
      exact h
    have hloc : IsLocallyConstant α := by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro t
      have hΩ := isOpen_preimage_source hα (α t)
      obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.1 hΩ t (mem_chart_source ℂ (α t))
      have hg : DifferentiableOn ℂ (chartCoord α (α t)) (Metric.ball t ρ) :=
        (differentiableOn_chartCoord hα (α t)).mono hsub
      have hz : ∀ s ∈ Metric.ball t ρ, deriv (chartCoord α (α t)) s = 0 := fun s hs => by
        rw [deriv_coordChange hα (α t) (α s) (hsub hs) (mem_chart_source ℂ (α s)), hall s,
          mul_zero]
      filter_upwards [Metric.ball_mem_nhds t hρ] with s hs
      have h := Complex.eq_const_of_deriv_eq_zero_on_ball hg hz hs
      have h' := congrArg (chartAt ℂ (α t)).symm h
      change (chartAt ℂ (α t)).symm (chartAt ℂ (α t) (α s)) =
        (chartAt ℂ (α t)).symm (chartAt ℂ (α t) (α t)) at h'
      rwa [(chartAt ℂ (α t)).left_inv (hsub hs),
        (chartAt ℂ (α t)).left_inv (mem_chart_source ℂ (α t))] at h'
    obtain ⟨t, htx⟩ := hx'
    exact htx ((hloc.apply_eq_of_preconnectedSpace t 0).trans hα0)
  intro t
  obtain ⟨c, hc, h⟩ := hchain t
  rw [h]
  exact mul_ne_zero hc h00

end ImplicitAtlas.Full.DM.Impl.HolomorphicFlowOrbit.OrbitOpen.Deriv
