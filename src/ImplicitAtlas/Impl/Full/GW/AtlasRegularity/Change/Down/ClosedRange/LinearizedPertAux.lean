import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange.LinearizedPertEval

/-!
`W^{k-1,p}` bound on the derivative at `t = 0` of a `C^1` moving intersection branch
`x : M.U → a.domain.curve.N`.
-/

noncomputable section

open scoped Manifold ContDiff ENNReal Topology BigOperators
open Set Filter Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Lift
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Pert.LocalPert

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange

section LinearizedPertAux

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  {a : ThickenedMap J β α} {k : ℕ} {p : ℝ}

set_option maxHeartbeats 800000 in
/-- Derivative at `t = 0` of a `C^1` moving intersection branch is bounded by the `W^{k-1,p}` norm. -/
theorem deriv_moving_intersection_bound
    (M : Model a k p) (c : Coordinates M) (d : ThickeningDatum g n atlas J)
    (hinc : d.incident a.domain a.u)
    {z₀ : a.domain.curve.N} (hz₀_car : a.u (a.domain.curve.ν z₀) ∈ d.D.carrier)
    {R₁ : Set M.U} (hR₁_open : IsOpen R₁) (h0R₁ : (0 : M.U) ∈ R₁)
    (hvary : letI := J.ac.manifold
      ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, M.U)) 𝓘(ℝ, V) (1 : ℕ)
        (fun q : a.domain.curve.N × M.U => vary c q.2 (a.domain.curve.ν q.1))
        (Set.univ ×ˢ R₁))
    {R₂ : Set M.U} (hR₂_open : IsOpen R₂) (h0R₂ : (0 : M.U) ∈ R₂) (_hR₂_sub : R₂ ⊆ R₁)
    {x : M.U → a.domain.curve.N} (hx0 : x 0 = z₀)
    (hx_sm : ContMDiffOn 𝓘(ℝ, M.U) 𝓘(ℝ, ℂ) (1 : ℕ) x R₂)
    (hx_car : ∀ t ∈ R₂, vary c t (a.domain.curve.ν (x t)) ∈ d.D.carrier) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : M.U,
      ‖fderiv ℝ (fun t : M.U => chartAt ℂ z₀ (x t)) 0 u‖ ≤
        C * M.H.norm (k - 1) p (M.H.source (M.ξ u)) := by
  letI : IsManifold 𝓘(ℝ, V) ∞ X := J.ac.manifold
  letI : IsManifold 𝓘(ℝ, V) 1 X := IsManifold.of_le (n := ∞) (by simp)
  letI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  letI : IsManifold 𝓘(ℝ, ℂ) 1 a.domain.curve.N := IsManifold.of_le (n := ∞) (by simp)
  have hz₀_nbdry : a.u (a.domain.curve.ν z₀) ∉ d.D.bdry := fun hb => by
    have hmem : a.domain.curve.ν z₀ ∈ a.u ⁻¹' d.D.bdry := hb
    rw [hinc.2.1] at hmem; exact hmem
  have hz₀_nspec : a.domain.curve.ν z₀ ∉ specialPoints a.domain := (hinc.2.2.1 _ hz₀_car).1
  have hz₀_surj : Function.Surjective (normalDerivative d.D a.domain a.u (a.domain.curve.ν z₀)) :=
    (hinc.2.2.1 _ hz₀_car).2
  obtain ⟨c_D, hc_D, hx₀_src, p_D, _, hnorm_surj, htang₀, hcases₀⟩ :=
    d.D.localModel (a.u (a.domain.curve.ν z₀)) hz₀_car
  have hcar : ∀ y ∈ c_D.source, (y ∈ d.D.carrier ↔ p_D (c_D y) = 0) ∧ y ∉ d.D.bdry := by
    rcases hcases₀ with ⟨_, h⟩ | ⟨hb, _⟩
    · exact h
    · exact (hz₀_nbdry hb).elim
  set ψ := chartAt ℂ z₀
  set w₀ : ℂ := ψ z₀
  have hψ0 : ψ.symm w₀ = z₀ := ψ.left_inv (mem_chart_source ℂ z₀)
  set G : M.U × ℂ → ℝ × ℝ := fun q => p_D (c_D (vary c q.1 (a.domain.curve.ν (ψ.symm q.2))))
  have hG_smooth : ContDiffAt ℝ (1 : ℕ) G (0, w₀) := by
    have hψs : ContMDiffAt 𝓘(ℝ, M.U × ℂ) 𝓘(ℝ, ℂ) (1 : ℕ)
        (fun q : M.U × ℂ => ψ.symm q.2) (0, w₀) :=
      ((contMDiffOn_chart_symm (n := ∞).of_le (mod_cast le_top)).contMDiffAt
        (ψ.open_target.mem_nhds (mem_chart_target ℂ z₀))).comp (0, w₀) contDiffAt_snd.contMDiffAt
    have hv_at : ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, M.U)) 𝓘(ℝ, V) (1 : ℕ)
        (fun q : a.domain.curve.N × M.U => vary c q.2 (a.domain.curve.ν q.1)) (ψ.symm w₀, 0) := by
      rw [hψ0]; exact hvary.contMDiffAt ((isOpen_univ.prod hR₁_open).mem_nhds ⟨mem_univ _, h0R₁⟩)
    have hvu := hv_at.comp (0, w₀) (hψs.prod_mk contDiffAt_fst.contMDiffAt)
    have hcD_at : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V) (1 : ℕ) c_D
        (vary c 0 (a.domain.curve.ν (ψ.symm w₀))) := by
      rw [vary_zero, hψ0]
      exact ((contMDiffOn_of_mem_maximalAtlas hc_D).of_le (mod_cast le_top)).contMDiffAt
        (c_D.open_source.mem_nhds hx₀_src)
    exact contMDiffAt_iff_contDiffAt.1
      ((p_D.contDiff.contMDiff.contMDiffAt.of_le (mod_cast le_top)).comp (0, w₀)
        (hcD_at.comp (0, w₀) hvu))
  set Lw : ℂ →L[ℝ] ℝ × ℝ := fderiv ℝ (fun w : ℂ => G (0, w)) w₀
  have hLw_surj : Function.Surjective Lw := by
    have hψ_surj := surjective_mfderiv_chart_symm z₀ (mem_chart_target ℂ z₀)
    have hc_D_at : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) c_D (a.u (a.domain.curve.ν z₀)) :=
      ((contMDiffOn_of_mem_maximalAtlas hc_D).mdifferentiableOn (by simp)).mdifferentiableAt
        (c_D.open_source.mem_nhds hx₀_src)
    have hu_at : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (a.u ∘ a.domain.curve.ν) z₀ :=
      (a.smooth.mdifferentiable (by simp)) z₀
    have hψ_at : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ.symm w₀ :=
      (contMDiffOn_chart_symm (n := ∞).mdifferentiableOn (by simp)).mdifferentiableAt
        (ψ.open_target.mem_nhds (mem_chart_target ℂ z₀))
    have hLw_eq : Lw = p_D.comp ((mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c_D (a.u (a.domain.curve.ν z₀))).comp
        ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (a.u ∘ a.domain.curve.ν) z₀).comp
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ.symm w₀))) := by
      have h1 := p_D.hasFDerivAt.hasMFDerivAt.comp (a.u (a.domain.curve.ν z₀)) hc_D_at.hasMFDerivAt
      have h2 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) ((⇑p_D ∘ ↑c_D) ∘ (a.u ∘ a.domain.curve.ν))
          (ψ.symm w₀)
          ((p_D.comp (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c_D (a.u (a.domain.curve.ν z₀)))).comp
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (a.u ∘ a.domain.curve.ν) z₀)) := by
        rw [hψ0]; exact h1.comp z₀ hu_at.hasMFDerivAt
      simpa only [Lw, G, vary_zero, Function.comp_def] using
        (h2.comp w₀ hψ_at.hasMFDerivAt).hasFDerivAt.fderiv
    rw [hLw_eq]
    intro y
    obtain ⟨v, hv⟩ := hnorm_surj y
    have hsup := (normalDerivative_surjective_iff d.D a.domain a.u (a.domain.curve.ν z₀)).1 hz₀_surj
    obtain ⟨u1, ⟨dz, hdz⟩, u2, hu2, hsum⟩ := Submodule.mem_sup.1
      (show v ∈ LinearMap.range (curveDerivative a.domain a.u (a.domain.curve.ν z₀)) ⊔
        d.D.tangent (a.domain.curve.ν z₀ |> a.u) from hsup.symm ▸ Submodule.mem_top)
    have hb : branchAt a.domain (a.domain.curve.ν z₀) = z₀ :=
      branchAt_unique a.domain (a.domain.curve.ν z₀) hz₀_nspec z₀ rfl
    have hu1_eq : u1 = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (a.u ∘ a.domain.curve.ν) z₀ (dz : ℂ) := by
      rw [← hdz]; unfold curveDerivative
      generalize branchAt a.domain (a.domain.curve.ν z₀) = b at hb dz ⊢
      subst hb; rfl
    obtain ⟨dw, hdw⟩ := hψ_surj (show TangentSpace 𝓘(ℝ, ℂ) (ψ.symm w₀) from (dz : ℂ))
    have hu2_ker : p_D (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c_D (a.u (a.domain.curve.ν z₀)) u2) = 0 := by
      rw [htang₀] at hu2; exact hu2
    refine ⟨dw, ?_⟩
    rw [← hv, ← hsum, map_add]
    change p_D (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c_D (a.u (a.domain.curve.ν z₀))
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (a.u ∘ a.domain.curve.ν) z₀
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ.symm w₀ dw))) =
      p_D (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c_D (a.u (a.domain.curve.ν z₀)) u1) +
      p_D (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c_D (a.u (a.domain.curve.ν z₀)) u2)
    rw [show (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ.symm w₀ dw : ℂ) = (dz : ℂ) from hdw,
      ← hu1_eq, hu2_ker, add_zero]
  have hLw_bij : Function.Bijective Lw := by
    have hfin : Module.finrank ℝ ℂ = Module.finrank ℝ (ℝ × ℝ) := by
      simp [Complex.finrank_real_complex]
    exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).2 hLw_surj, hLw_surj⟩
  let B : ℂ ≃L[ℝ] ℝ × ℝ := ContinuousLinearEquiv.ofBijective Lw
    (LinearMap.ker_eq_bot.2 hLw_bij.1) (LinearMap.range_eq_top.2 hLw_bij.2)
  have hψx_diff : DifferentiableAt ℝ (fun t : M.U => ψ (x t)) 0 := by
    have hx_at : ContMDiffAt 𝓘(ℝ, M.U) 𝓘(ℝ, ℂ) (1 : ℕ) x 0 :=
      hx_sm.contMDiffAt (hR₂_open.mem_nhds h0R₂)
    have hψ_at : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (1 : ℕ) ψ (x 0) := by
      rw [hx0]
      exact ((contMDiffOn_chart (I := 𝓘(ℝ, ℂ)) (n := ∞)).of_le (mod_cast le_top)).contMDiffAt
        (ψ.open_source.mem_nhds (mem_chart_source ℂ z₀))
    exact (contMDiffAt_iff_contDiffAt.1 (hψ_at.comp 0 hx_at)).differentiableAt le_rfl
  have hG_zero_ev : (fun t : M.U => G (t, ψ (x t))) =ᶠ[𝓝 (0 : M.U)] 0 := by
    have hx_c : ContinuousAt x 0 := (hx_sm.contMDiffAt (hR₂_open.mem_nhds h0R₂)).continuousAt
    have hψ_mem : ∀ᶠ t in 𝓝 (0 : M.U), x t ∈ ψ.source :=
      hx_c.preimage_mem_nhds (by rw [hx0]; exact ψ.open_source.mem_nhds (mem_chart_source ℂ z₀))
    have hv_c : ContinuousAt (fun t : M.U => vary c t (a.domain.curve.ν (x t))) 0 := by
      have hv_at : ContinuousAt (fun q : a.domain.curve.N × M.U => vary c q.2 (a.domain.curve.ν q.1)) (x 0, 0) := by
        have h := (hvary.contMDiffAt (x := (z₀, (0 : M.U)))
          ((isOpen_univ.prod hR₁_open).mem_nhds ⟨mem_univ z₀, h0R₁⟩)).continuousAt
        simpa [hx0] using h
      have harg : ContinuousAt (fun t : M.U => (x t, t)) 0 :=
        (hx_sm.continuousOn.continuousAt (hR₂_open.mem_nhds h0R₂)).prod continuousAt_id
      exact ContinuousAt.comp (f := fun t : M.U => (x t, t)) hv_at harg
    have hcD_mem : ∀ᶠ t in 𝓝 (0 : M.U), vary c t (a.domain.curve.ν (x t)) ∈ c_D.source :=
      hv_c.preimage_mem_nhds (by
        rw [hx0, vary_zero]; exact c_D.open_source.mem_nhds hx₀_src)
    filter_upwards [hR₂_open.mem_nhds h0R₂, hψ_mem, hcD_mem] with t ht2 hxt hcDt
    change p_D (c_D (vary c t (a.domain.curve.ν (ψ.symm (ψ (x t)))))) = 0
    rw [ψ.left_inv hxt]
    exact (hcar _ hcDt).1.1 (hx_car t ht2)
  have hG_diff : DifferentiableAt ℝ G (0, w₀) := hG_smooth.differentiableAt le_rfl
  have hchain0 : ∀ u : M.U,
      fderiv ℝ (fun t : M.U => G (t, w₀)) 0 u +
        Lw (fderiv ℝ (fun t : M.U => ψ (x t)) 0 u) = 0 := by
    intro u
    have hG_at : HasFDerivAt G (fderiv ℝ G (0, w₀)) (0, ψ (x 0)) := by
      rw [hx0]; exact hG_diff.hasFDerivAt
    have hcomp := (hG_at.comp (0 : M.U)
      ((hasFDerivAt_id (𝕜 := ℝ) (0 : M.U)).prod hψx_diff.hasFDerivAt)).fderiv
    have h0 : fderiv ℝ (fun t : M.U => G (t, ψ (x t))) 0 = 0 := by
      rw [hG_zero_ev.fderiv_eq]; exact fderiv_const_apply (0 : ℝ × ℝ)
    have happ : fderiv ℝ G (0, w₀) (u, fderiv ℝ (fun t : M.U => ψ (x t)) 0 u) = 0 := by
      have h := DFunLike.congr_fun (h0.symm.trans hcomp) u
      exact h.symm
    have hsplit : (u, fderiv ℝ (fun t : M.U => ψ (x t)) 0 u) =
        (u, (0 : ℂ)) + ((0 : M.U), fderiv ℝ (fun t : M.U => ψ (x t)) 0 u) :=
      Prod.ext (by simp) (by simp)
    rw [hsplit, map_add] at happ
    have h1 : fderiv ℝ G (0, w₀) (u, (0 : ℂ)) = fderiv ℝ (fun t : M.U => G (t, w₀)) 0 u := by
      have := (hG_diff.hasFDerivAt.comp (0 : M.U)
        ((hasFDerivAt_id (𝕜 := ℝ) (0 : M.U)).prod (hasFDerivAt_const (𝕜 := ℝ) w₀ (0 : M.U)))).fderiv
      have h := DFunLike.congr_fun this u
      simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply] using h.symm
    have h2 : fderiv ℝ G (0, w₀) ((0 : M.U), fderiv ℝ (fun t : M.U => ψ (x t)) 0 u) =
        Lw (fderiv ℝ (fun t : M.U => ψ (x t)) 0 u) := by
      have := (hG_diff.hasFDerivAt.comp w₀
        ((hasFDerivAt_const (𝕜 := ℝ) (0 : M.U) w₀).prod (hasFDerivAt_id (𝕜 := ℝ) w₀))).fderiv
      have h := DFunLike.congr_fun this (fderiv ℝ (fun t : M.U => ψ (x t)) 0 u)
      simpa [Lw, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply] using h.symm
    rw [← h1, ← h2]; exact happ
  obtain ⟨C_pt, hC_pt, hpt⟩ := pointwise_eval_bound M z₀
  let L_cD : V →L[ℝ] V := mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c_D (a.u (a.domain.curve.ν z₀))
  have hGt : ∀ u : M.U, fderiv ℝ (fun t : M.U => G (t, w₀)) 0 u =
      p_D (L_cD (id (α := V) (M.ξ u (a.domain.curve.ν z₀)))) := by
    intro u
    let ev : M.U →L[ℝ] V :=
      { toFun := fun t => id (α := V) (M.ξ t (a.domain.curve.ν z₀))
        map_add' := fun t₁ t₂ => by simp
        map_smul' := fun r t => by simp
        cont := by
          have hbdd : ∀ t : M.U, ‖id (α := V) (M.ξ t (a.domain.curve.ν z₀))‖ ≤ C_pt * ‖t‖ := by
            intro t
            refine (hpt t).trans (mul_le_mul_of_nonneg_left ?_ hC_pt)
            rw [M.snorm]; unfold Cover.norm
            exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
              (isChartSobolev_pred (M.H.isOpen i) (Coords.sobolevExponent M)
                ((M.source (M.ξ t)).1 ⟨t, rfl⟩ i j).1).2
          exact AddMonoidHomClass.continuous_of_bound
            ({ toFun := fun t => id (α := V) (M.ξ t (a.domain.curve.ν z₀))
               map_add' := fun t₁ t₂ => by simp
               map_smul' := fun r t => by simp } : M.U →ₗ[ℝ] V) C_pt hbdd }
    have hexp_at : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞
        (fun w : V => c.exp (a.u (a.domain.curve.ν z₀)) w) 0 := by
      obtain ⟨ic, hz₀_src, hy₀_core⟩ := M.H.covers z₀
      set y₀ : PlaneCoord := M.H.coord ic z₀
      let L_ch : V →L[ℝ] (Fin M.H.dim → ℝ) :=
        M.H.frame.toContinuousLinearMap.comp
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center ic)) (a.u (a.domain.curve.ν z₀)))
      have hsec_sm : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V).tangent ∞
          (fun w : V => Coords.liftPoint M ic (y₀, L_ch w)) 0 := by
        have h1 : ContMDiffAt 𝓘(ℝ, PlaneCoord × (Fin M.H.dim → ℝ)) 𝓘(ℝ, V).tangent ∞
            (Coords.liftPoint M ic) (y₀, L_ch 0) :=
          (Coords.contMDiffOn_liftPoint M ic).contMDiffAt
            (((M.H.isOpen ic).prod isOpen_univ).mem_nhds ⟨hy₀_core, mem_univ _⟩)
        have h2 : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, PlaneCoord × (Fin M.H.dim → ℝ)) ∞
            (fun w : V => (y₀, L_ch w)) 0 :=
          contMDiffAt_const.prod_mk_space L_ch.contDiff.contMDiff.contMDiffAt
        exact ContMDiffAt.comp (I := 𝓘(ℝ, V)) (I' := 𝓘(ℝ, PlaneCoord × (Fin M.H.dim → ℝ)))
          (I'' := 𝓘(ℝ, V).tangent) (f := fun w : V => (y₀, L_ch w))
          (g := Coords.liftPoint M ic) (0 : V) h1 h2
      have hlift_eq : ∀ w : V, Coords.liftPoint M ic (y₀, L_ch w) =
          ⟨a.u (a.domain.curve.ν z₀), w⟩ := fun w => by
        have h := Coords.liftPoint_eq M ic (fun _ => w) hz₀_src hy₀_core
        simp only [Cover.components] at h
        rw [(M.H.coord ic).left_inv hz₀_src] at h
        exact h
      have hsec_mk : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V).tangent ∞
          (fun w : V => (⟨a.u (a.domain.curve.ν z₀), w⟩ : TangentBundle 𝓘(ℝ, V) X)) 0 :=
        hsec_sm.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => (hlift_eq w).symm)
      exact (c.smooth (a.u (a.domain.curve.ν z₀))).comp (0 : V) hsec_mk
    have hcD_at : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) c_D (a.u (a.domain.curve.ν z₀)) :=
      ((contMDiffOn_of_mem_maximalAtlas hc_D).mdifferentiableOn (by simp)).mdifferentiableAt
        (c_D.open_source.mem_nhds hx₀_src)
    have hcomp_exp : HasMFDerivAt 𝓘(ℝ, V) 𝓘(ℝ, ℝ × ℝ)
        (fun w : V => p_D (c_D (c.exp (a.u (a.domain.curve.ν z₀)) w))) 0
        ((p_D.comp L_cD).comp
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (fun w : V => c.exp (a.u (a.domain.curve.ν z₀)) w) 0)) := by
      have h1 : HasMFDerivAt 𝓘(ℝ, V) 𝓘(ℝ, ℝ × ℝ) (p_D ∘ c_D) (a.u (a.domain.curve.ν z₀))
          (p_D.comp L_cD) :=
        p_D.hasFDerivAt.hasMFDerivAt.comp (a.u (a.domain.curve.ν z₀)) hcD_at.hasMFDerivAt
      have h2 : HasMFDerivAt 𝓘(ℝ, V) 𝓘(ℝ, V) (fun w : V => c.exp (a.u (a.domain.curve.ν z₀)) w) 0
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (fun w : V => c.exp (a.u (a.domain.curve.ν z₀)) w) 0) :=
        (hexp_at.mdifferentiableAt (by simp)).hasMFDerivAt
      have hbased : c.exp (a.u (a.domain.curve.ν z₀)) (0 : V) = a.u (a.domain.curve.ν z₀) :=
        c.based (a.u (a.domain.curve.ν z₀))
      rw [← hbased] at h1
      exact h1.comp 0 h2
    have hev0 : ev 0 = (0 : V) := by simp [ev]
    have hcomp_exp' : HasFDerivAt
        (fun w : V => p_D (c_D (c.exp (a.u (a.domain.curve.ν z₀)) w)))
        ((p_D.comp L_cD).comp
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (fun w : V => c.exp (a.u (a.domain.curve.ν z₀)) w) 0)) (ev 0) := by
      rw [hev0]; exact hcomp_exp.hasFDerivAt
    have hfull := (hcomp_exp'.comp (0 : M.U) (ev.hasFDerivAt (x := (0 : M.U)))).fderiv
    have hEq : (fun t : M.U => G (t, w₀)) =
        (fun w : V => p_D (c_D (c.exp (a.u (a.domain.curve.ν z₀)) w))) ∘ ev := by
      funext t
      exact congrArg (fun z' => p_D (c_D (c.exp (a.u (a.domain.curve.ν z'))
        (M.ξ t (a.domain.curve.ν z'))))) hψ0
    rw [hEq, hfull]
    simp only [ContinuousLinearMap.comp_apply, ev, ContinuousLinearMap.coe_mk',
      LinearMap.coe_mk, AddHom.coe_mk]
    exact congrArg (fun v => p_D (L_cD v))
      (c.linearization (a.u (a.domain.curve.ν z₀)) (id (α := V) (M.ξ u (a.domain.curve.ν z₀))))
  refine ⟨‖B.symm.toContinuousLinearMap‖ * ‖p_D‖ * ‖L_cD‖ * C_pt,
    by positivity, fun u => ?_⟩
  have hsol : fderiv ℝ (fun t : M.U => ψ (x t)) 0 u =
      - B.symm (fderiv ℝ (fun t : M.U => G (t, w₀)) 0 u) := by
    apply B.injective
    change Lw (fderiv ℝ (fun t : M.U => ψ (x t)) 0 u) =
      Lw (- B.symm (fderiv ℝ (fun t : M.U => G (t, w₀)) 0 u))
    rw [map_neg, show Lw (B.symm _) = _ from B.apply_symm_apply _]
    exact eq_neg_of_add_eq_zero_right (hchain0 u)
  rw [hsol, norm_neg, hGt u]
  calc ‖B.symm (p_D (L_cD (id (α := V) (M.ξ u (a.domain.curve.ν z₀)))))‖
      ≤ ‖B.symm.toContinuousLinearMap‖ *
          ‖p_D (L_cD (id (α := V) (M.ξ u (a.domain.curve.ν z₀))))‖ :=
        B.symm.toContinuousLinearMap.le_opNorm _
    _ ≤ ‖B.symm.toContinuousLinearMap‖ *
          (‖p_D‖ * ‖L_cD (id (α := V) (M.ξ u (a.domain.curve.ν z₀)))‖) :=
        mul_le_mul_of_nonneg_left (p_D.le_opNorm _) (norm_nonneg _)
    _ ≤ ‖B.symm.toContinuousLinearMap‖ *
          (‖p_D‖ * (‖L_cD‖ * ‖id (α := V) (M.ξ u (a.domain.curve.ν z₀))‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (L_cD.le_opNorm _) (norm_nonneg _)) (norm_nonneg _)
    _ ≤ ‖B.symm.toContinuousLinearMap‖ *
          (‖p_D‖ * (‖L_cD‖ * (C_pt * M.H.norm (k - 1) p (M.H.source (M.ξ u))))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hpt u) (norm_nonneg _)) (norm_nonneg _)) (norm_nonneg _)
    _ = (‖B.symm.toContinuousLinearMap‖ * ‖p_D‖ * ‖L_cD‖ * C_pt) *
          M.H.norm (k - 1) p (M.H.source (M.ξ u)) := by ring

end LinearizedPertAux

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange
