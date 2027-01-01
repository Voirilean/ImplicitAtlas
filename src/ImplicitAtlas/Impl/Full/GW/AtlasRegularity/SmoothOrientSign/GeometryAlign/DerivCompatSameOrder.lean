import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.DerivCompat.PointEval
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.DerivCompat.PertDeriv

/-!
# Derivative compatibility at the same Sobolev order `(k, p)` and `(k₀, 2)` from `ChartObligations`
-/

noncomputable section

open scoped Manifold ContDiff ENNReal Topology BigOperators
open Filter Set
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.DerivCompat

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientSign.GeometryAlign.DerivCompatSameOrder
set_option maxHeartbeats 800000

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}

theorem fderiv_eta_eq_of_chartObligations
    (hCO : ChartObligations J β α) (a : StableThickened J β α)
    {k : ℕ} {p : ℝ} {k₀ : ℕ}
    (M : Model a.val k p) (M₀ : Model a.val k₀ 2)
    (f : Chart M) (f₀ : Chart M₀)
    (u : M.U) (e : M.E) (v : M₀.U) (e₀ : M₀.E)
    (hξ : M.ξ u = M₀.ξ v) (hce : M.coeff e = M₀.coeff e₀) :
    M.η (fderiv ℝ f.F f.center (u, e)) = M₀.η (fderiv ℝ f₀.F f₀.center (v, e₀)) := by
  letI := J.ac.manifold
  obtain ⟨k', hk'⟩ := hCO.1 a 2 (by norm_num) 2
  obtain ⟨M₁, b₁, _, _, hφ₁⟩ := hk' k' le_rfl
  have hmatch_all : ∀ i : ι,
      ∃ (γ γ₀ : ℝ → M₁.U) (w' : M₁.U),
        γ 0 = 0 ∧ γ₀ 0 = 0 ∧ HasDerivAt γ w' 0 ∧ HasDerivAt γ₀ w' 0 ∧
        (∀ᶠ t in 𝓝 (0 : ℝ), f.φ (t • u) i = b₁.φ (γ t) i) ∧
        (∀ᶠ t in 𝓝 (0 : ℝ), f₀.φ (t • v) i = b₁.φ (γ₀ t) i) :=
    fun i => exists_matching_lift_curves i b₁ f u f₀ v hξ
  funext z w
  let x₀ := a.val.u (a.val.domain.curve.ν z)
  have hraw_f : HasDerivAt
      (fun t : ℝ => (raw f.toCoordinates f.φ (t • u, f.center.2 + t • e) z w : V))
      (M.η (fderiv ℝ f.F f.center (u, e)) z w : V) 0 :=
    hasDerivAt_raw_of_chart f u e z w
  have hraw_f₀ : HasDerivAt
      (fun t : ℝ => (raw f₀.toCoordinates f₀.φ (t • v, f₀.center.2 + t • e₀) z w : V))
      (M₀.η (fderiv ℝ f₀.F f₀.center (v, e₀)) z w : V) 0 :=
    hasDerivAt_raw_of_chart f₀ v e₀ z w
  have hdbar_f := hasDerivAt_dbar_chart f.toCoordinates u z w
  have hdbar_f₀ := hasDerivAt_dbar_chart f₀.toCoordinates v z w
  have hpert_all : ∀ i : ι, ∃ dP : V,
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
  let dP : ι → V := fun i => (hpert_all i).choose
  have hdP_f : ∀ i : ι, HasDerivAt (fun t : ℝ =>
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀) (vary f.toCoordinates (t • u) (a.val.domain.curve.ν z))
        ((α i).pulled a.val.domain (vary f.toCoordinates (t • u)) (f.φ (t • u) i)
          (M.coeff (f.center.2 + t • e) i) z w) : V)) (dP i) 0 :=
    fun i => (hpert_all i).choose_spec.1
  have hdP_f₀ : ∀ i : ι, HasDerivAt (fun t : ℝ =>
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀) (vary f₀.toCoordinates (t • v) (a.val.domain.curve.ν z))
        ((α i).pulled a.val.domain (vary f₀.toCoordinates (t • v)) (f₀.φ (t • v) i)
          (M₀.coeff (f₀.center.2 + t • e₀) i) z w) : V)) (dP i) 0 :=
    fun i => (hpert_all i).choose_spec.2
  let dR : V := dbarChartDeriv a.val z w (M.ξ u) + ∑ i : ι, dP i
  have hR_deriv : ∀ {k₁ : ℕ} {p₁ : ℝ} {M' : Model a.val k₁ p₁} (f' : Chart M') (u' : M'.U) (e' : M'.E),
      M'.ξ u' = M.ξ u →
      HasDerivAt (fun t : ℝ =>
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀) (vary f'.toCoordinates (t • u') (a.val.domain.curve.ν z))
          (normalizedDbar J a.val.domain.curve.surface a.val.domain.curve.ν (vary f'.toCoordinates (t • u')) z w) : V))
        (dbarChartDeriv a.val z w (M.ξ u)) 0 →
      (∀ i : ι, HasDerivAt (fun t : ℝ =>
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
      have h1 := hdbar'.add (HasDerivAt.sum (u := (Finset.univ : Finset ι)) fun i _ => hpert' i)
      have heq : R_chart = fun t =>
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀) (vary f'.toCoordinates (t • u') (a.val.domain.curve.ν z))
            (normalizedDbar J a.val.domain.curve.surface a.val.domain.curve.ν (vary f'.toCoordinates (t • u')) z w) : V) +
          ∑ i : ι,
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

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientSign.GeometryAlign.DerivCompatSameOrder
