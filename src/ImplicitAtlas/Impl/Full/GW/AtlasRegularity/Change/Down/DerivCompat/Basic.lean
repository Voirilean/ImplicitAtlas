import ImplicitAtlas.Specs.Full.GW.AtlasRegularityChangeDown
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.DerivCompat.PointEval
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.DerivCompat.PertDeriv

/-!
# Derivative compatibility for downward regularity change (`XT3_GW_REG_CHANGE_DOWN_DERIV`)

Combines `PointEval`, `Transport`, `DbarDeriv`, `BumpSpan`, `LocalZeroData`, `LiftDeriv`, and
`PertDeriv` to prove `ImplicitAtlas.Full.GW.AtlasRegularityChangeDown.DerivCompat`.
-/

noncomputable section

open scoped Manifold ContDiff ENNReal Topology BigOperators
open Filter Set
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.DerivCompat.Basic

theorem proved : ImplicitAtlas.Full.GW.AtlasRegularityChangeDown.DerivCompat := by
  intro V X _ _ _ _ W atlas J β _ g n _ _ Idx _ data hCons A a k p k₀ hk₀ M M₀ f f₀ u e v e₀ hξ hce
  letI := J.ac.manifold
  let α := FinFam data A
  obtain ⟨k', M₁, b₁, _, hφ₁⟩ := exists_smooth_chart data hCons A a M₀.H
  have hmatch_all : ∀ i : A,
      ∃ (γ γ₀ : ℝ → M₁.U) (w' : M₁.U),
        γ 0 = 0 ∧ γ₀ 0 = 0 ∧ HasDerivAt γ w' 0 ∧ HasDerivAt γ₀ w' 0 ∧
        (∀ᶠ t in 𝓝 (0 : ℝ), f.φ (t • u) i = b₁.φ (γ t) i) ∧
        (∀ᶠ t in 𝓝 (0 : ℝ), f₀.φ (t • v) i = b₁.φ (γ₀ t) i) :=
    fun i => exists_matching_lift_curves i b₁ f u f₀ v hξ
  funext z w
  let x₀ := a.val.u (a.val.domain.curve.ν z)
  -- Pointwise raw derivatives from PointEval
  have hraw_f : HasDerivAt (fun t : ℝ => (raw f.toCoordinates f.φ (t • u, f.center.2 + t • e) z w : V))
      (M.η (fderiv ℝ f.F f.center (u, e)) z w : V) 0 := hasDerivAt_raw_of_chart f u e z w
  have hraw_f₀ : HasDerivAt (fun t : ℝ => (raw f₀.toCoordinates f₀.φ (t • v, f₀.center.2 + t • e₀) z w : V))
      (M₀.η (fderiv ℝ f₀.F f₀.center (v, e₀)) z w : V) 0 := hasDerivAt_raw_of_chart f₀ v e₀ z w
  -- Chart-evaluated dbar derivatives from DbarDeriv
  have hdbar_f := hasDerivAt_dbar_chart f.toCoordinates u z w
  have hdbar_f₀ := hasDerivAt_dbar_chart f₀.toCoordinates v z w
  -- Chart-evaluated perturbation derivatives for each i : A from PertDeriv
  have hpert_all : ∀ i : A, ∃ dP : V,
      HasDerivAt (fun t : ℝ =>
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀) (vary f.toCoordinates (t • u) (a.val.domain.curve.ν z))
          ((α i).pulled a.val.domain (vary f.toCoordinates (t • u)) (f.φ (t • u) i)
            (M.coeff (f.center.2 + t • e) i) z w) : V)) dP 0 ∧
      HasDerivAt (fun t : ℝ =>
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀) (vary f₀.toCoordinates (t • v) (a.val.domain.curve.ν z))
          ((α i).pulled a.val.domain (vary f₀.toCoordinates (t • v)) (f₀.φ (t • v) i)
            (M₀.coeff (f₀.center.2 + t • e₀) i) z w) : V)) dP 0 := by
    intro i
    obtain ⟨γ, γ₀, w', hγ0, hγ₀0, hγ_d, hγ₀_d, hm, hm₀⟩ := hmatch_all i
    exact exists_common_pert_deriv i b₁ (hφ₁ i) f u e f₀ v e₀ hξ hce
      hγ0 hγ₀0 hγ_d hγ₀_d hm hm₀ z w
  let dP : A → V := fun i => (hpert_all i).choose
  have hdP_f : ∀ i : A, HasDerivAt (fun t : ℝ =>
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀) (vary f.toCoordinates (t • u) (a.val.domain.curve.ν z))
        ((α i).pulled a.val.domain (vary f.toCoordinates (t • u)) (f.φ (t • u) i)
          (M.coeff (f.center.2 + t • e) i) z w) : V)) (dP i) 0 :=
    fun i => (hpert_all i).choose_spec.1
  have hdP_f₀ : ∀ i : A, HasDerivAt (fun t : ℝ =>
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀) (vary f₀.toCoordinates (t • v) (a.val.domain.curve.ν z))
        ((α i).pulled a.val.domain (vary f₀.toCoordinates (t • v)) (f₀.φ (t • v) i)
          (M₀.coeff (f₀.center.2 + t • e₀) i) z w) : V)) (dP i) 0 :=
    fun i => (hpert_all i).choose_spec.2
  -- Common derivative of the chart-evaluated residual R_t
  let dR : V := dbarChartDeriv a.val z w (M.ξ u) + ∑ i : A, dP i
  have hR_deriv : ∀ {k₁ : ℕ} {p₁ : ℝ} {M' : Model a.val k₁ p₁} (f' : Chart M') (u' : M'.U) (e' : M'.E),
      M'.ξ u' = M.ξ u →
      HasDerivAt (fun t : ℝ =>
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀) (vary f'.toCoordinates (t • u') (a.val.domain.curve.ν z))
          (normalizedDbar J a.val.domain.curve.surface a.val.domain.curve.ν (vary f'.toCoordinates (t • u')) z w) : V))
        (dbarChartDeriv a.val z w (M.ξ u)) 0 →
      (∀ i : A, HasDerivAt (fun t : ℝ =>
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀) (vary f'.toCoordinates (t • u') (a.val.domain.curve.ν z))
          ((α i).pulled a.val.domain (vary f'.toCoordinates (t • u')) (f'.φ (t • u') i)
            (M'.coeff (f'.center.2 + t • e') i) z w) : V)) (dP i) 0) →
      HasDerivAt (fun t : ℝ => (raw f'.toCoordinates f'.φ (t • u', f'.center.2 + t • e') z w : V)) dR 0 := by
    intro k₁ p₁ M' f' u' e' hξ' hdbar' hpert'
    let R_chart : ℝ → V := fun t =>
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀) (vary f'.toCoordinates (t • u') (a.val.domain.curve.ν z))
        (residual (normalizedDbar J a.val.domain.curve.surface a.val.domain.curve.ν (vary f'.toCoordinates (t • u')))
          (fun i => (α i).pulled a.val.domain (vary f'.toCoordinates (t • u')) (f'.φ (t • u') i))
          (M'.coeff (f'.center.2 + t • e')) z w) : V)
    have hR_sum : HasDerivAt R_chart dR 0 := by
      have h1 := hdbar'.add (HasDerivAt.sum (u := (Finset.univ : Finset A)) fun i _ => hpert' i)
      have heq : R_chart = fun t =>
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀) (vary f'.toCoordinates (t • u') (a.val.domain.curve.ν z))
            (normalizedDbar J a.val.domain.curve.surface a.val.domain.curve.ν (vary f'.toCoordinates (t • u')) z w) : V) +
          ∑ i : A,
            (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀) (vary f'.toCoordinates (t • u') (a.val.domain.curve.ν z))
              ((α i).pulled a.val.domain (vary f'.toCoordinates (t • u')) (f'.φ (t • u') i)
                (M'.coeff (f'.center.2 + t • e') i) z w) : V) := by
        funext t
        dsimp only [R_chart, GW.residual]
        generalize M'.coeff (f'.center.2 + t • e') = c
        generalize vary f'.toCoordinates (t • u') = u_t
        generalize f'.φ (t • u') = φ_t
        simp [map_add, map_sum]
      rw [heq]
      exact h1
    have hR0 : R_chart 0 = 0 := by
      have hres0 : GW.residual (normalizedDbar J a.val.domain.curve.surface a.val.domain.curve.ν (vary f'.toCoordinates ((0 : ℝ) • u')))
          (fun i => (α i).pulled a.val.domain (vary f'.toCoordinates ((0 : ℝ) • u')) (f'.φ ((0 : ℝ) • u') i))
          (M'.coeff (f'.center.2 + (0 : ℝ) • e')) = 0 := by
        have aux : ∀ u_c : a.val.domain.curve.C → X, u_c = a.val.u →
            GW.residual (normalizedDbar J a.val.domain.curve.surface a.val.domain.curve.ν u_c)
              (fun i => (α i).pulled a.val.domain u_c (a.val.φ i)) a.val.param = 0 := by
          rintro _ rfl; exact a.val.equation
        simp only [zero_smul, add_zero, f'.extendsMap.1, Chart.center, LinearEquiv.apply_symm_apply]
        exact aux _ (by rw [zero_smul]; exact vary_zero f'.toCoordinates)
      simp only [R_chart, hres0, Pi.zero_apply, map_zero]
    have htr := hasDerivAt_transport_of_zero f'.toCoordinates x₀ (M'.ξ u' (a.val.domain.curve.ν z))
      hR0 hR_sum
    refine HasDerivAt.congr_of_eventuallyEq (F := V) htr ?_
    have hsrc : ∀ᶠ t in 𝓝 (0 : ℝ), vary f'.toCoordinates (t • u') (a.val.domain.curve.ν z) ∈ (chartAt V x₀).source := by
      have hcont : ContinuousAt (fun t : ℝ => vary f'.toCoordinates (t • u') (a.val.domain.curve.ν z)) 0 := by
        simpa [vary, map_smul, x₀] using continuousAt_exp_ray f'.toCoordinates x₀ (M'.ξ u' (a.val.domain.curve.ν z))
      exact hcont.eventually ((chartAt V x₀).open_source.mem_nhds (by simp [vary, f'.toCoordinates.based, x₀, mem_chart_source]))
    filter_upwards [hsrc] with t htsrc
    change (f'.toCoordinates.transport x₀ (M'.ξ (t • u') (a.val.domain.curve.ν z)) _ : V) =
      (f'.toCoordinates.transport x₀ (t • M'.ξ u' (a.val.domain.curve.ν z)) _ : V)
    rw [map_smul, Pi.smul_apply]
    congr 1
    have hpt : vary f'.toCoordinates (t • u') (a.val.domain.curve.ν z) =
        f'.exp x₀ (t • M'.ξ u' (a.val.domain.curve.ν z)) := by
      simp [vary, map_smul, x₀]
    rw [← hpt]
    exact (mfderiv_chartAt_symm_comp x₀ (vary f'.toCoordinates (t • u') (a.val.domain.curve.ν z)) htsrc _).symm
  have hd_f := hR_deriv f u e rfl hdbar_f hdP_f
  have hd_f₀ := hR_deriv f₀ v e₀ hξ.symm (by rwa [← hξ] at hdbar_f₀) hdP_f₀
  have h1 : (M.η (fderiv ℝ f.F f.center (u, e)) z w : V) = dR :=
    (HasDerivAt.unique (F := V) hd_f hraw_f).symm
  have h2 : (M₀.η (fderiv ℝ f₀.F f₀.center (v, e₀)) z w : V) = dR :=
    (HasDerivAt.unique (F := V) hd_f₀ hraw_f₀).symm
  exact h1.trans h2.symm

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.DerivCompat.Basic
