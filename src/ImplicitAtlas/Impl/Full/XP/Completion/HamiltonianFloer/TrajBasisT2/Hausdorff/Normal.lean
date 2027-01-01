import ImplicitAtlas.Specs.Full.AN.Floer.CylinderTree
import ImplicitAtlas.Impl.Full.DM.StableComponents.Basic

/-! Normal form of the holomorphic cylinder coordinate on the main branch of a Floer cylinder tree
(Pardon, arXiv:1309.2370v6, Def. 10.2.2 (iii)), and the Möbius reparametrizations which it
produces.  These drive the stability arguments for Gromov separatedness. -/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Metric Bornology

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajBasisT2.Hausdorff

open ImplicitAtlas.Full ImplicitAtlas.Full.AN ImplicitAtlas.Full.AN.RiemannSphere
open ImplicitAtlas.Full.DM.Impl.StableComponents (scaleDiffeo exists_normalize exists_pair)

/-- Self-diffeomorphisms of the Riemann sphere. -/
abbrev SphereAut : Type := RiemannSphere ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ RiemannSphere

theorem deriv_ne_zero_of_injOn {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (hinj : InjOn f U) {z0 : ℂ} (hz0 : z0 ∈ U) :
    deriv f z0 ≠ 0 := by
  intro hd
  have han : AnalyticAt ℂ f z0 := hf.analyticAt (hU.mem_nhds hz0)
  have hg : AnalyticAt ℂ (fun z => f z - f z0) z0 := han.sub analyticAt_const
  have hne : ¬ ∀ᶠ z in 𝓝 z0, f z - f z0 = 0 := by
    intro h
    have h1 : ∀ᶠ z in 𝓝[≠] z0, (z ∈ U ∧ f z - f z0 = 0) ∧ z ≠ z0 :=
      (((hU.eventually_mem hz0).and h).filter_mono nhdsWithin_le_nhds).and
        (eventually_mem_nhdsWithin.mono fun _ h => h)
    obtain ⟨z, ⟨hzU, hz⟩, hzne⟩ := h1.exists
    exact hzne (hinj hzU hz0 (sub_eq_zero.1 hz))
  obtain ⟨k, h, hh, hh0, heq⟩ := hg.exists_eventuallyEq_pow_smul_nonzero_iff.2 hne
  have hk0 : k ≠ 0 := by
    intro hk
    have := heq.self_of_nhds
    simp only [hk, pow_zero, one_smul, sub_self] at this
    exact hh0 this.symm
  have hk1 : k ≠ 1 := by
    intro hk
    have h1 : HasDerivAt (fun z => (z - z0) * h z) (h z0) z0 := by
      have := ((hasDerivAt_id z0).sub_const z0).mul hh.differentiableAt.hasDerivAt
      simpa using this
    have h2 : (fun z => f z - f z0) =ᶠ[𝓝 z0] fun z => (z - z0) * h z := by
      filter_upwards [heq] with z hz
      rw [hz, hk, pow_one, smul_eq_mul]
    have h3 := (h1.congr_of_eventuallyEq h2).deriv
    rw [deriv_sub_const, hd] at h3
    exact hh0 h3.symm
  have hk2 : 1 < k := by omega
  set c : ℂ := h z0 ^ ((k : ℂ)⁻¹) with hc
  have hck : c ^ k = h z0 := Complex.cpow_nat_inv_pow _ hk0
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0, zero_pow hk0] at hck
    exact hh0 hck.symm
  set q : ℂ → ℂ := fun z => c * (h z / h z0) ^ ((k : ℂ)⁻¹) with hq
  have hsl : h z0 / h z0 ∈ Complex.slitPlane := by
    rw [div_self hh0]
    exact Complex.one_mem_slitPlane
  have hhs : HasStrictDerivAt h (deriv h z0) z0 := hh.hasStrictFDerivAt.hasStrictDerivAt
  have hqs : HasStrictDerivAt q
      (c * ((k : ℂ)⁻¹ * (h z0 / h z0) ^ ((k : ℂ)⁻¹ - 1) * (deriv h z0 / h z0))) z0 :=
    ((hhs.div_const (h z0)).cpow_const (c := (k : ℂ)⁻¹) hsl).const_mul c
  have hlin : HasStrictDerivAt (fun z : ℂ => z - z0) 1 z0 := by
    simpa using (hasStrictDerivAt_id z0).sub (hasStrictDerivAt_const z0 z0)
  have hq0 : q z0 = c := by
    simp only [hq, div_self hh0, Complex.one_cpow, mul_one]
  have hmap : Filter.map (fun z => (z - z0) * q z) (𝓝 z0) = 𝓝 0 := by
    have h1 : HasStrictDerivAt (fun z => (z - z0) * q z) c z0 := by
      have h0 := hlin.mul hqs
      rw [sub_self, zero_mul, add_zero, one_mul, hq0] at h0
      exact h0
    have h2 := h1.map_nhds_eq hc0
    simpa only [sub_self, zero_mul] using h2
  have hpow : ∀ z, ((z - z0) * q z) ^ k = (z - z0) ^ k * h z := by
    intro z
    rw [mul_pow, hq]
    simp only [mul_pow]
    rw [hck, Complex.cpow_nat_inv_pow _ hk0, mul_div_cancel₀ _ hh0]
  have hS : {z | z ∈ U ∧ f z - f z0 = (z - z0) ^ k • h z} ∈ 𝓝 z0 :=
    (hU.eventually_mem hz0).and heq
  have himg : (fun z => (z - z0) * q z) '' {z | z ∈ U ∧ f z - f z0 = (z - z0) ^ k • h z} ∈
      𝓝 (0 : ℂ) := by
    rw [← hmap]
    exact Filter.image_mem_map hS
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 himg
  have hζ := Complex.isPrimitiveRoot_exp k hk0
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / k)
  have hζn : ‖ζ‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hζ.pow_eq_one hk0
  set w : ℂ := ((ε / 2 : ℝ) : ℂ) with hw
  have hwn : ‖w‖ = ε / 2 := by
    rw [hw, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hw0 : w ≠ 0 := by
    rw [← norm_pos_iff, hwn]
    positivity
  have hw1 : w ∈ Metric.ball (0 : ℂ) ε := by
    rw [mem_ball_zero_iff, hwn]
    linarith
  have hw2 : ζ * w ∈ Metric.ball (0 : ℂ) ε := by
    rw [mem_ball_zero_iff, norm_mul, hζn, one_mul, hwn]
    linarith
  obtain ⟨z1, ⟨hz1U, hz1⟩, e1⟩ := hball hw1
  obtain ⟨z2, ⟨hz2U, hz2⟩, e2⟩ := hball hw2
  have e1' : (z1 - z0) * q z1 = w := e1
  have e2' : (z2 - z0) * q z2 = ζ * w := e2
  have hf12 : f z1 = f z2 := by
    have h1 : f z1 - f z0 = w ^ k := by rw [hz1, smul_eq_mul, ← hpow, e1']
    have h2 : f z2 - f z0 = w ^ k := by
      rw [hz2, smul_eq_mul, ← hpow, e2', mul_pow, hζ.pow_eq_one, one_mul]
    exact sub_left_inj.1 (h1.trans h2.symm)
  have h12 := hinj hz1U hz2U hf12
  have hww : w = ζ * w := by
    have h3 : (z1 - z0) * q z1 = (z2 - z0) * q z2 := by rw [h12]
    rwa [e1', e2'] at h3
  have : (ζ - 1) * w = 0 := by rw [sub_mul, one_mul, ← hww, sub_self]
  rcases mul_eq_zero.1 this with h | h
  · exact hζ.ne_one hk2 (sub_eq_zero.1 h)
  · exact hw0 h

theorem contMDiff_some :
    ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun z : ℂ => (OnePoint.some z : RiemannSphere)) := by
  have h := contMDiffOn_chart_symm (I := 𝓘(ℂ, ℂ)) (n := ω)
    (x := (OnePoint.some (0 : ℂ) : RiemannSphere))
  have hc : chartAt ℂ (OnePoint.some (0 : ℂ) : RiemannSphere) = chart0 := by
    classical
    show (if (OnePoint.some (0 : ℂ) : RiemannSphere) = OnePoint.infty then chartInf
      else chart0) = _
    rw [if_neg (OnePoint.coe_ne_infty 0)]
  rw [hc] at h
  exact contMDiffOn_univ.mp h

/-- An injective entire function fixing `0` and proper is linear. -/
theorem linear_of_injective (F : ℂ → ℂ) (hF : Differentiable ℂ F) (hinj : Function.Injective F)
    (h0 : F 0 = 0) (htop : Tendsto F (cocompact ℂ) (cocompact ℂ)) :
    ∃ a : ℂ, a ≠ 0 ∧ ∀ z, F z = a * z := by
  have hFne : ∀ z, z ≠ 0 → F z ≠ 0 := fun z hz h => hz (hinj (h.trans h0.symm))
  set G : ℂ → ℂ := fun w => if w = 0 then 0 else (F w⁻¹)⁻¹ with hG
  have hG0 : G 0 = 0 := by simp [hG]
  have hGne : ∀ w, w ≠ 0 → G w = (F w⁻¹)⁻¹ := fun w hw => by simp [hG, hw]
  have hinv0 : Tendsto (Inv.inv : ℂ → ℂ) (𝓝[≠] 0) (cocompact ℂ) := by
    rw [← Metric.cobounded_eq_cocompact]; exact tendsto_inv₀_nhdsWithin_ne_zero
  have hinvT : Tendsto (Inv.inv : ℂ → ℂ) (cocompact ℂ) (𝓝 0) := by
    rw [← Metric.cobounded_eq_cocompact]; exact tendsto_inv₀_cobounded
  have hGd : DifferentiableOn ℂ G (univ \ {0}) := by
    intro w hw
    have hw' : w ≠ 0 := by simpa using hw.2
    have h1 : DifferentiableAt ℂ (fun w => (F w⁻¹)⁻¹) w :=
      ((hF _).comp w (differentiableAt_inv hw')).inv (hFne _ (inv_ne_zero hw'))
    refine (h1.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [isOpen_compl_singleton.mem_nhds hw'] with z hz
    exact hGne z hz
  have hGc : ContinuousAt G 0 := by
    refine continuousWithinAt_compl_self.mp ?_
    show Tendsto G (𝓝[≠] 0) (𝓝 (G 0))
    rw [hG0]
    refine (hinvT.comp (htop.comp hinv0)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact (hGne w hw).symm
  have hGdiff : DifferentiableOn ℂ G univ :=
    (Complex.differentiableOn_compl_singleton_and_continuousAt_iff (s := univ) (c := 0)
      univ_mem).mp ⟨hGd, hGc⟩
  have hGinj : Function.Injective G := by
    intro v w h
    by_cases hv : v = 0
    · by_cases hw : w = 0
      · rw [hv, hw]
      · rw [hv, hG0, hGne w hw] at h
        exact absurd h.symm (inv_ne_zero (hFne _ (inv_ne_zero hw)))
    · by_cases hw : w = 0
      · rw [hw, hG0, hGne v hv] at h
        exact absurd h (inv_ne_zero (hFne _ (inv_ne_zero hv)))
      · rw [hGne v hv, hGne w hw] at h
        exact inv_injective (hinj (inv_injective h))
  have hd : deriv G 0 ≠ 0 :=
    deriv_ne_zero_of_injOn isOpen_univ hGdiff hGinj.injOn (mem_univ 0)
  have hGat : HasDerivAt G (deriv G 0) 0 :=
    (hGdiff.differentiableAt univ_mem).hasDerivAt
  have hdpos : 0 < ‖deriv G 0‖ := norm_pos_iff.mpr hd
  have hslope : ∀ᶠ w in 𝓝[≠] (0 : ℂ), ‖deriv G 0‖ / 2 < ‖slope G 0 w‖ :=
    (hasDerivAt_iff_tendsto_slope.mp hGat).norm.eventually_const_lt (half_lt_self hdpos)
  have hinv1 : Tendsto (Inv.inv : ℂ → ℂ) (cocompact ℂ) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hinvT, ?_⟩
    filter_upwards [(isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact] with z hz
    exact inv_ne_zero (by simpa using hz)
  set h : ℂ → ℂ := dslope F 0 with hh
  have hhd : Differentiable ℂ h := by
    have := (Complex.differentiableOn_dslope (s := univ) (c := (0 : ℂ)) univ_mem).mpr
      hF.differentiableOn
    exact differentiableOn_univ.mp this
  have hbound : ∀ᶠ z in cocompact ℂ, ‖h z‖ ≤ 2 / ‖deriv G 0‖ := by
    filter_upwards [hinv1.eventually hslope,
      (isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact] with z hz hz0
    have hz' : z ≠ 0 := by simpa using hz0
    have hFz := hFne z hz'
    have e1 : slope G 0 z⁻¹ = z * (F z)⁻¹ := by
      rw [slope_def_field, hG0, sub_zero, sub_zero, hGne _ (inv_ne_zero hz'), _root_.inv_inv,
        div_inv_eq_mul, mul_comm]
    have e2 : h z = F z / z := by
      rw [hh, dslope_of_ne _ hz', slope_def_field, h0, sub_zero, sub_zero]
    rw [e1, norm_mul, norm_inv] at hz
    rw [e2, norm_div]
    have hF0 : 0 < ‖F z‖ := norm_pos_iff.mpr hFz
    have hz0' : 0 < ‖z‖ := norm_pos_iff.mpr hz'
    rw [div_le_div_iff₀ hz0' hdpos]
    have := mul_lt_mul_of_pos_right hz hF0
    rw [mul_assoc, inv_mul_cancel₀ hF0.ne', mul_one] at this
    nlinarith
  have hbdd : IsBounded (range h) := by
    obtain ⟨K, hK, hsub⟩ := mem_cocompact.mp hbound
    refine ((hK.image hhd.continuous).isBounded.union
      (isBounded_closedBall (x := (0 : ℂ)) (r := 2 / ‖deriv G 0‖))).subset ?_
    rintro _ ⟨z, rfl⟩
    by_cases hz : z ∈ K
    · exact Or.inl ⟨z, hz, rfl⟩
    · exact Or.inr (mem_closedBall_zero_iff.mpr (hsub hz))
  have hlin : ∀ z, F z = h 0 * z := by
    intro z
    have e := sub_smul_dslope F 0 z
    rw [← hh, sub_zero, h0, sub_zero, smul_eq_mul] at e
    rw [← e, hhd.apply_eq_apply_of_bounded hbdd z 0, mul_comm]
  refine ⟨h 0, fun ha => ?_, hlin⟩
  exact hFne 1 one_ne_zero (by rw [hlin 1, ha, zero_mul])

variable {k : ℕ} (T : FloerCylinderTree k)

/-- On the main branch the cylinder coordinate is, after a Möbius change of coordinates, the
standard one. -/
theorem exists_main_normal (i : Fin k) :
    ∃ ψ : SphereAut, ψ (T.negEnd i) = OnePoint.some 0 ∧ ψ (T.posEnd i) = OnePoint.infty ∧
      ∀ x, x ≠ T.negEnd i → x ≠ T.posEnd i →
        ψ x = OnePoint.some (T.cylinder i (T.main i) x).coord := by
  obtain ⟨ψ₀, hpos, hneg⟩ :=
    exists_normalize (T.posEnd i) (T.negEnd i) (T.negEnd_ne_posEnd i).symm
  set σ : ℂ → RiemannSphere := fun z => ψ₀.symm (OnePoint.some z) with hσ
  have hσc : Continuous σ := ψ₀.symm.continuous.comp OnePoint.continuous_coe
  have hσ0 : σ 0 = T.negEnd i := by
    show ψ₀.symm (OnePoint.some 0) = _
    rw [← hneg, ψ₀.symm_apply_apply]
  have hσinf : ψ₀.symm OnePoint.infty = T.posEnd i := by rw [← hpos, ψ₀.symm_apply_apply]
  have hσinj : Function.Injective σ := fun z w h =>
    OnePoint.coe_injective (ψ₀.symm.injective h)
  have hσneg : ∀ z, z ≠ 0 → σ z ≠ T.negEnd i := fun z hz h => hz (hσinj (h.trans hσ0.symm))
  have hσpos : ∀ z, σ z ≠ T.posEnd i := fun z h =>
    OnePoint.coe_ne_infty z (ψ₀.symm.injective (h.trans hσinf.symm))
  set F : ℂ → ℂ := fun z => if z = 0 then 0 else (T.cylinder i (T.main i) (σ z)).coord with hFdef
  have hF0 : F 0 = 0 := by simp [hFdef]
  have hFne : ∀ z, z ≠ 0 → F z = (T.cylinder i (T.main i) (σ z)).coord := fun z hz => by
    simp [hFdef, hz]
  have hopen : IsOpen ({T.negEnd i, T.posEnd i}ᶜ : Set RiemannSphere) :=
    (Set.toFinite _).isClosed.isOpen_compl
  have hmem : ∀ z, z ≠ 0 → σ z ∈ ({T.negEnd i, T.posEnd i}ᶜ : Set RiemannSphere) := by
    intro z hz h
    rcases h with h | h
    · exact hσneg z hz h
    · exact hσpos z h
  have hcyl : MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ)
      (fun x => (T.cylinder i (T.main i) x).coord) ({T.negEnd i, T.posEnd i}ᶜ) := by
    have := T.cylinder_holomorphic i (T.main i) (T.main_piece i)
    rwa [cylinderDomain, if_pos rfl] at this
  have hFd : DifferentiableOn ℂ F (univ \ {0}) := by
    intro z hz
    have hz' : z ≠ 0 := by simpa using hz.2
    have h1 := (hcyl (σ z) (hmem z hz')).mdifferentiableAt (hopen.mem_nhds (hmem z hz'))
    have h2 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) σ z :=
      (ψ₀.symm.contMDiff.comp contMDiff_some).mdifferentiableAt le_top
    have h3 := mdifferentiableAt_iff_differentiableAt.mp (h1.comp z h2)
    refine (h3.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [isOpen_compl_singleton.mem_nhds hz'] with w hw
    exact hFne w hw
  have hσt0 : Tendsto σ (𝓝[≠] 0) (𝓝[≠] T.negEnd i) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · rw [← hσ0]; exact (hσc.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact hσneg z hz
  have hσtinf : Tendsto σ (cocompact ℂ) (𝓝[≠] T.posEnd i) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall hσpos⟩
    rw [← hσinf]
    have h1 := OnePoint.tendsto_coe_infty (X := ℂ)
    rw [coclosedCompact_eq_cocompact] at h1
    exact (ψ₀.symm.continuous.tendsto _).comp h1
  have hFc : ContinuousAt F 0 := by
    refine continuousWithinAt_compl_self.mp ?_
    show Tendsto F (𝓝[≠] 0) (𝓝 (F 0))
    rw [hF0, tendsto_zero_iff_norm_tendsto_zero]
    have h1 := Real.tendsto_exp_atBot.comp ((T.cylinder_tendsto_neg i).comp hσt0)
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [hFne z hz, Cylinder.norm_coord]
    rfl
  have hFdiff : Differentiable ℂ F := differentiableOn_univ.mp
    ((Complex.differentiableOn_compl_singleton_and_continuousAt_iff (s := univ) (c := 0)
      univ_mem).mp ⟨hFd, hFc⟩)
  have hFinj : Function.Injective F := by
    intro z w h
    by_cases hz : z = 0
    · by_cases hw : w = 0
      · rw [hz, hw]
      · rw [hz, hF0, hFne w hw] at h
        exact absurd h.symm (Cylinder.coord_ne_zero _)
    · by_cases hw : w = 0
      · rw [hw, hF0, hFne z hz] at h
        exact absurd h (Cylinder.coord_ne_zero _)
      · rw [hFne z hz, hFne w hw] at h
        have e := Cylinder.coord_injective h
        have mz : σ z ≠ T.negEnd i ∧ σ z ≠ T.posEnd i := ⟨hσneg z hz, hσpos z⟩
        have mw : σ w ≠ T.negEnd i ∧ σ w ≠ T.posEnd i := ⟨hσneg w hw, hσpos w⟩
        have := (T.cylinder_main_bijective i).injective (a₁ := ⟨σ z, mz⟩) (a₂ := ⟨σ w, mw⟩) e
        exact hσinj (congrArg Subtype.val this)
  have hFtop : Tendsto F (cocompact ℂ) (cocompact ℂ) := by
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded,
      Metric.cobounded_eq_cocompact]
    have h1 := Real.tendsto_exp_atTop.comp ((T.cylinder_tendsto_pos i).comp hσtinf)
    refine h1.congr' ?_
    filter_upwards [(isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact] with z hz
    rw [hFne z (by simpa using hz), Cylinder.norm_coord]
    rfl
  obtain ⟨a, ha, hlin⟩ := linear_of_injective F hFdiff hFinj hF0 hFtop
  refine ⟨ψ₀.trans (scaleDiffeo a ha), ?_, ?_, ?_⟩
  · show scaleDiffeo a ha (ψ₀ (T.negEnd i)) = _
    rw [hneg]
    show OnePoint.some (a * 0) = _
    rw [mul_zero]
  · show scaleDiffeo a ha (ψ₀ (T.posEnd i)) = _
    rw [hpos]
    rfl
  · intro x hxn hxp
    show scaleDiffeo a ha (ψ₀ x) = _
    have hinf : ψ₀ x ≠ OnePoint.infty := fun h => hxp (ψ₀.injective (h.trans hpos.symm))
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.mp hinf
    have hz0 : z ≠ 0 := by
      intro h
      apply hxn
      apply ψ₀.injective
      show ψ₀ x = ψ₀ (T.negEnd i)
      rw [← hz, h, hneg]
    have hσz : σ z = x := by
      show ψ₀.symm (OnePoint.some z) = x
      rw [hz, ψ₀.symm_apply_apply]
    rw [← hz]
    show OnePoint.some (a * z) = _
    rw [← hlin, hFne z hz0, hσz]

/-- A one-parameter family of pairwise distinct Möbius maps fixing at most two given points. -/
theorem exists_flow (S : Set RiemannSphere) (hS : S.Finite) (h2 : S.ncard ≤ 2) :
    ∃ α : ℝ → SphereAut, Function.Injective (fun τ => (α τ : RiemannSphere → RiemannSphere)) ∧
      ∀ τ, ∀ x ∈ S, α τ x = x := by
  obtain ⟨p, q, hpq, hsub⟩ := exists_pair S hS h2
  obtain ⟨ψ, hp, hq⟩ := exists_normalize p q hpq
  have he : ∀ τ : ℝ, (Real.exp τ : ℂ) ≠ 0 := fun τ => by
    exact_mod_cast (Real.exp_pos τ).ne'
  refine ⟨fun τ => (ψ.trans (scaleDiffeo _ (he τ))).trans ψ.symm, ?_, ?_⟩
  · intro a b hab
    have h := congrFun hab (ψ.symm (OnePoint.some 1))
    change ψ.symm (scaleDiffeo _ (he a) (ψ (ψ.symm (OnePoint.some 1)))) =
      ψ.symm (scaleDiffeo _ (he b) (ψ (ψ.symm (OnePoint.some 1)))) at h
    rw [ψ.apply_symm_apply] at h
    have h' := ψ.symm.injective h
    change OnePoint.some ((Real.exp a : ℂ) * 1) = OnePoint.some ((Real.exp b : ℂ) * 1) at h'
    rw [mul_one, mul_one] at h'
    exact Real.exp_injective (Complex.ofReal_injective (OnePoint.coe_injective h'))
  · intro τ x hx
    show ψ.symm (scaleDiffeo _ (he τ) (ψ x)) = x
    rcases hsub hx with rfl | h
    · rw [hp]
      show ψ.symm OnePoint.infty = x
      rw [← hp, ψ.symm_apply_apply]
    · rw [mem_singleton_iff] at h
      subst h
      rw [hq]
      show ψ.symm (OnePoint.some ((Real.exp τ : ℂ) * 0)) = x
      rw [mul_zero, ← hq, ψ.symm_apply_apply]

/-- Translating the `s` coordinate multiplies the complex coordinate. -/
theorem coord_translate (p : Cylinder) (θ : AngleCircle) (σ : ℝ) :
    Cylinder.coord (p.1 + θ, p.2 + σ) =
      ((Real.exp σ : ℂ) * (AddCircle.toCircle θ : ℂ)) * p.coord := by
  simp only [Cylinder.coord, AddCircle.toCircle_add, Circle.coe_mul, Real.exp_add,
    Complex.ofReal_mul]
  ring

/-- The translations of the main cylinder, extended over both ends. -/
theorem exists_main_flow (i : Fin k) :
    ∃ α : ℝ → SphereAut, Function.Injective (fun τ => (α τ : RiemannSphere → RiemannSphere)) ∧
      ∀ τ, α τ (T.negEnd i) = T.negEnd i ∧ α τ (T.posEnd i) = T.posEnd i ∧
        ∀ x, x ≠ T.negEnd i → x ≠ T.posEnd i →
          α τ x ≠ T.negEnd i ∧ α τ x ≠ T.posEnd i ∧
            T.cylinder i (T.main i) (α τ x) =
              ((T.cylinder i (T.main i) x).1, (T.cylinder i (T.main i) x).2 + τ) := by
  obtain ⟨ψ, hn, hp, hx⟩ := exists_main_normal T i
  have he : ∀ τ : ℝ, (Real.exp τ : ℂ) ≠ 0 := fun τ => by
    exact_mod_cast (Real.exp_pos τ).ne'
  set α : ℝ → SphereAut := fun τ => (ψ.trans (scaleDiffeo _ (he τ))).trans ψ.symm with hα
  have happ : ∀ τ x, ψ (α τ x) = scaleDiffeo _ (he τ) (ψ x) := fun τ x => by
    show ψ (ψ.symm (scaleDiffeo _ (he τ) (ψ x))) = _
    rw [ψ.apply_symm_apply]
  have hfn : ∀ τ, α τ (T.negEnd i) = T.negEnd i := by
    intro τ
    apply ψ.injective
    show ψ (α τ (T.negEnd i)) = ψ (T.negEnd i)
    rw [happ, hn]
    show OnePoint.some ((Real.exp τ : ℂ) * 0) = _
    rw [mul_zero]
  have hfp : ∀ τ, α τ (T.posEnd i) = T.posEnd i := by
    intro τ
    apply ψ.injective
    show ψ (α τ (T.posEnd i)) = ψ (T.posEnd i)
    rw [happ, hp]
    rfl
  have hne : ∀ τ x, x ≠ T.negEnd i → x ≠ T.posEnd i →
      α τ x ≠ T.negEnd i ∧ α τ x ≠ T.posEnd i := by
    intro τ x h1 h2
    refine ⟨fun h => h1 ((α τ).injective (h.trans (hfn τ).symm)),
      fun h => h2 ((α τ).injective (h.trans (hfp τ).symm))⟩
  have hcyl : ∀ τ x, x ≠ T.negEnd i → x ≠ T.posEnd i →
      T.cylinder i (T.main i) (α τ x) =
        ((T.cylinder i (T.main i) x).1, (T.cylinder i (T.main i) x).2 + τ) := by
    intro τ x h1 h2
    apply Cylinder.coord_injective
    have h3 := happ τ x
    rw [hx _ (hne τ x h1 h2).1 (hne τ x h1 h2).2, hx x h1 h2] at h3
    change _ = OnePoint.some ((Real.exp τ : ℂ) * (T.cylinder i (T.main i) x).coord) at h3
    rw [OnePoint.coe_injective h3]
    have := coord_translate (T.cylinder i (T.main i) x) 0 τ
    rw [add_zero, AddCircle.toCircle_zero] at this
    rw [this, Circle.coe_one, mul_one]
  refine ⟨α, ?_, fun τ => ⟨hfn τ, hfp τ, fun x h1 h2 =>
    ⟨(hne τ x h1 h2).1, (hne τ x h1 h2).2, hcyl τ x h1 h2⟩⟩⟩
  intro a b hab
  obtain ⟨⟨x, h1, h2⟩, -⟩ := (T.cylinder_main_bijective i).surjective (0, 0)
  have h := congrFun hab x
  change α a x = α b x at h
  have e := hcyl a x h1 h2
  rw [h, hcyl b x h1 h2] at e
  have := congrArg Prod.snd e
  simpa using this.symm

/-- On a bubble branch the cylinder coordinate is constant. -/
theorem cylinder_bubble_const (i : Fin k) (c : T.Branch) (hc : T.pieceOf c = i)
    (hm : c ≠ T.main i) : ∃ p : Cylinder, ∀ x, T.cylinder i c x = p := by
  have h := T.cylinder_holomorphic i c hc
  rw [cylinderDomain, if_neg hm] at h
  obtain ⟨v, hv⟩ := (mdifferentiableOn_univ.mp h).exists_eq_const_of_compactSpace
  refine ⟨T.cylinder i c OnePoint.infty, fun x => Cylinder.coord_injective ?_⟩
  exact (congrFun hv x).trans (congrFun hv OnePoint.infty).symm

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajBasisT2.Hausdorff
