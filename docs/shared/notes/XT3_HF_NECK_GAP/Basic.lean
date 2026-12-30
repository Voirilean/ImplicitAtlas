import ImplicitAtlas.Specs.Full.HF.NeckDecaySplit
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckGap.FundamentalMatrix

/-!
# Positive spectral gap for non-degenerate periodic asymptotic operators

Proves `ImplicitAtlas.Full.HF.NeckDecaySplit.AsymptoticGapStep` (i.e., `AN.AsymptoticGapPositive`,
Pardon arXiv:1309.2370v6 Proposition C.11.1, p. 188) on a nontrivial finite-dimensional real inner
product space `V`.

Given `1`-periodic real-analytic `J, Γ : ℝ → (V →L[ℝ] V)` with `J(t)² = -1` and `NonDegenerate J Γ`:
1. Construct the global real-analytic fundamental matrix pair `(Φ, Ψ)` of `Φ' = -Γ ∘ Φ`,
   `Ψ' = Ψ ∘ Γ` with `Φ(0) = Ψ(0) = 1` and `Ψ(t) ∘ Φ(t) = Φ(t) ∘ Ψ(t) = 1`.
2. Non-degeneracy forces `Ψ(1) - 1 : V →L[ℝ] V` to be injective, hence continuously invertible
   on finite-dimensional `V`.
3. Variation of constants `(Ψ ξ)' = Ψ (ξ' + Γ ξ)` on `[0, 1]` yields an explicit uniform constant
   `K ≥ 0` with `cylinderL2Norm ξ ≤ K * cylinderL2Norm (asymptoticOperator J Γ ξ)` for all
   `PeriodicSmooth ξ`, giving `0 < (K + 1)⁻¹ ≤ asymptoticGap J Γ`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckGap.Basic

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace
open ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckGap

section L2Bounds

variable {V : Type} [NormedAddCommGroup V]

/-- Cauchy–Schwarz on `[0, 1]`: `∫_{Icc 0 1} ‖f t‖ ≤ cylinderL2Norm f` for continuous `f`. -/
private theorem integral_norm_le_cylinderL2Norm {f : ℝ → V} (hf : Continuous f) :
    ∫ t in Icc (0 : ℝ) 1, ‖f t‖ ≤ cylinderL2Norm f := by
  let g : ℝ → ℝ := fun t => ‖f t‖
  have hg : Continuous g := hf.norm
  let c : ℝ := ∫ t in Icc (0 : ℝ) 1, g t
  have hvol : (volume (Icc (0 : ℝ) 1)).toReal = 1 := by
    rw [Real.volume_Icc]
    norm_num
  have hint_g : IntegrableOn g (Icc (0 : ℝ) 1) := hg.continuousOn.integrableOn_Icc
  have hint_g2 : IntegrableOn (fun t => g t ^ 2) (Icc (0 : ℝ) 1) :=
    (hg.pow 2).continuousOn.integrableOn_Icc
  have hint_lin : IntegrableOn (fun t => (2 * c) * g t) (Icc (0 : ℝ) 1) :=
    hint_g.const_mul (2 * c)
  have hint_sub : IntegrableOn (fun t => g t ^ 2 - (2 * c) * g t) (Icc (0 : ℝ) 1) :=
    hint_g2.sub hint_lin
  have hint_c2 : IntegrableOn (fun _ : ℝ => c ^ 2) (Icc (0 : ℝ) 1) :=
    continuousOn_const.integrableOn_Icc
  have hnonneg : 0 ≤ ∫ t in Icc (0 : ℝ) 1, (g t - c) ^ 2 :=
    setIntegral_nonneg measurableSet_Icc fun t _ => sq_nonneg _
  have hmul : ∫ t in Icc (0 : ℝ) 1, (2 * c) * g t = (2 * c) * c := by
    simpa only [smul_eq_mul] using MeasureTheory.integral_smul (2 * c) g (μ := volume.restrict (Icc (0 : ℝ) 1))
  have hexpand :
      (∫ t in Icc (0 : ℝ) 1, (g t - c) ^ 2) = (∫ t in Icc (0 : ℝ) 1, g t ^ 2) - c ^ 2 := by
    have hfun : (fun t => (g t - c) ^ 2) = fun t => (g t ^ 2 - (2 * c) * g t) + c ^ 2 := by
      funext t; ring
    rw [hfun, integral_add hint_sub hint_c2, integral_sub hint_g2 hint_lin, hmul,
      setIntegral_const, smul_eq_mul, hvol, one_mul]
    ring
  have hcsq : c ^ 2 ≤ ∫ t in Icc (0 : ℝ) 1, g t ^ 2 := by
    linarith only [hnonneg, hexpand]
  exact Real.le_sqrt_of_sq_le hcsq

/-- Pointwise bound on `[0, 1]` implies the same bound on `cylinderL2Norm`. -/
private theorem cylinderL2Norm_le_of_pointwise {ξ : ℝ → V} {C : ℝ} (hC : 0 ≤ C)
    (hξ : Continuous ξ) (hb : ∀ t ∈ Icc (0 : ℝ) 1, ‖ξ t‖ ≤ C) :
    cylinderL2Norm ξ ≤ C := by
  have hint : IntegrableOn (fun t => ‖ξ t‖ ^ 2) (Icc (0 : ℝ) 1) :=
    (hξ.norm.pow 2).continuousOn.integrableOn_Icc
  have hintC : IntegrableOn (fun _ : ℝ => C ^ 2) (Icc (0 : ℝ) 1) :=
    continuousOn_const.integrableOn_Icc
  have hle : ∫ t in Icc (0 : ℝ) 1, ‖ξ t‖ ^ 2 ≤ ∫ _ in Icc (0 : ℝ) 1, C ^ 2 := by
    refine setIntegral_mono_on hint hintC measurableSet_Icc fun t ht => ?_
    exact pow_le_pow_left₀ (norm_nonneg _) (hb t ht) 2
  have hconst : ∫ _ in Icc (0 : ℝ) 1, C ^ 2 = C ^ 2 := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_Icc]
    norm_num
  rw [hconst] at hle
  calc
    cylinderL2Norm ξ = Real.sqrt (∫ t in Icc (0 : ℝ) 1, ‖ξ t‖ ^ 2) := rfl
    _ ≤ Real.sqrt (C ^ 2) := Real.sqrt_le_sqrt hle
    _ = C := Real.sqrt_sq hC

/-- Pointwise scaling `‖f t‖ ≤ M * ‖g t‖` on `[0, 1]` yields `‖f‖_{L²} ≤ M * ‖g‖_{L²}`. -/
private theorem cylinderL2Norm_mono_mul {f g : ℝ → V} {M : ℝ} (hM : 0 ≤ M)
    (hf : Continuous f) (hg : Continuous g) (hb : ∀ t ∈ Icc (0 : ℝ) 1, ‖f t‖ ≤ M * ‖g t‖) :
    cylinderL2Norm f ≤ M * cylinderL2Norm g := by
  have hintf : IntegrableOn (fun t => ‖f t‖ ^ 2) (Icc (0 : ℝ) 1) :=
    (hf.norm.pow 2).continuousOn.integrableOn_Icc
  have hintg : IntegrableOn (fun t => ‖g t‖ ^ 2) (Icc (0 : ℝ) 1) :=
    (hg.norm.pow 2).continuousOn.integrableOn_Icc
  have hle : ∫ t in Icc (0 : ℝ) 1, ‖f t‖ ^ 2 ≤ M ^ 2 * ∫ t in Icc (0 : ℝ) 1, ‖g t‖ ^ 2 := by
    have hmul : ∫ t in Icc (0 : ℝ) 1, M ^ 2 * ‖g t‖ ^ 2 =
        M ^ 2 * ∫ t in Icc (0 : ℝ) 1, ‖g t‖ ^ 2 := by
      simpa only [smul_eq_mul] using
        MeasureTheory.integral_smul (M ^ 2) (fun t => ‖g t‖ ^ 2) (μ := volume.restrict (Icc (0 : ℝ) 1))
    rw [← hmul]
    refine setIntegral_mono_on hintf (hintg.const_mul (M ^ 2)) measurableSet_Icc fun t ht => ?_
    calc
      ‖f t‖ ^ 2 ≤ (M * ‖g t‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hb t ht) 2
      _ = M ^ 2 * ‖g t‖ ^ 2 := by ring
  calc
    cylinderL2Norm f = Real.sqrt (∫ t in Icc (0 : ℝ) 1, ‖f t‖ ^ 2) := rfl
    _ ≤ Real.sqrt (M ^ 2 * ∫ t in Icc (0 : ℝ) 1, ‖g t‖ ^ 2) := Real.sqrt_le_sqrt hle
    _ = Real.sqrt (M ^ 2) * Real.sqrt (∫ t in Icc (0 : ℝ) 1, ‖g t‖ ^ 2) :=
          Real.sqrt_mul (sq_nonneg M) _
    _ = M * cylinderL2Norm g := by rw [Real.sqrt_sq hM]; rfl

/-- On any nontrivial real normed space, there is a `PeriodicSmooth` section of unit `L²` norm. -/
private theorem exists_periodicSmooth_unitL2_local [NormedSpace ℝ V] [Nontrivial V] :
    ∃ ξ : ℝ → V, PeriodicSmooth ξ ∧ cylinderL2Norm ξ = 1 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let ξ : ℝ → V := fun _ => (‖v‖⁻¹ : ℝ) • v
  have hnorm : ∀ t : ℝ, ‖ξ t‖ = 1 := fun _ => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hvpos), inv_mul_cancel₀ hvpos.ne']
  refine ⟨ξ, ⟨contDiff_const, fun _ => rfl⟩, ?_⟩
  simp only [cylinderL2Norm, hnorm, one_pow, setIntegral_const, smul_eq_mul, Real.volume_Icc]
  norm_num

end L2Bounds

section MainProof

/-- An injective continuous linear endomorphism of a finite-dimensional real normed space admits
a uniform lower bound `‖v‖ ≤ C₀ * ‖T v‖`. -/
private theorem lower_bound_of_injective_endo {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {T : V →L[ℝ] V} (hinj : Function.Injective T) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ v : V, ‖v‖ ≤ C₀ * ‖T v‖ := by
  let e : V ≃L[ℝ] V := (LinearEquiv.ofInjectiveEndo T.toLinearMap hinj).toContinuousLinearEquiv
  refine ⟨‖(e.symm : V →L[ℝ] V)‖, norm_nonneg _, fun v => ?_⟩
  have hev : e v = T v := rfl
  have hinv : e.symm (T v) = v := by
    rw [← hev, ContinuousLinearEquiv.symm_apply_apply]
  calc
    ‖v‖ = ‖(e.symm : V →L[ℝ] V) (T v)‖ := congrArg norm hinv.symm
    _ ≤ ‖(e.symm : V →L[ℝ] V)‖ * ‖T v‖ := (e.symm : V →L[ℝ] V).le_opNorm (T v)

/-- Variation-of-constants estimate: for every `PeriodicSmooth` section `ξ`,
`cylinderL2Norm ξ ≤ K * cylinderL2Norm (asymptoticOperator J Γ ξ)` for a uniform `K ≥ 0`. -/
private theorem uniform_coercivity {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V]
    {J Γ : ℝ → (V →L[ℝ] V)} (hJsq : ∀ t v, J t (J t v) = -v)
    (hJ_cd : ContDiff ℝ ⊤ J) (hΓ_cd : ContDiff ℝ ⊤ Γ) (hΓ_per : ∀ t, Γ (t + 1) = Γ t)
    (hND : NonDegenerate J Γ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ξ : ℝ → V, PeriodicSmooth ξ →
      cylinderL2Norm ξ ≤ K * cylinderL2Norm (asymptoticOperator J Γ ξ) := by
  obtain ⟨Φ, Ψ, hΦ_cd, hΨ_cd, hΦ0, hΨ0, hΦ_deriv, hΨ_deriv, hΨΦ, hΦΨ⟩ :=
    exists_global_fundamental_pair hΓ_cd
  -- Monodromy operator `Ψ 1 - 1` is injective by `NonDegenerate J Γ`.
  have hT_inj : Function.Injective (Ψ 1 - 1 : V →L[ℝ] V) := by
    intro x y hxy
    set v : V := x - y with hv_def
    have hv : (Ψ 1 - 1) v = 0 := by
      rw [hv_def, map_sub, hxy, sub_self]
    have hΨ1v : Ψ 1 v = v := by
      have hsub : Ψ 1 v - v = 0 := by
        simpa only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply] using hv
      exact sub_eq_zero.mp hsub
    have hΦ1v : Φ 1 v = v := by
      calc
        Φ 1 v = Φ 1 (Ψ 1 v) := by rw [hΨ1v]
        _ = ((Φ 1).comp (Ψ 1)) v := rfl
        _ = v := by rw [hΦΨ 1, ContinuousLinearMap.one_apply]
    obtain ⟨hper, hker⟩ :=
      fundamental_periodic_kernel (J := J) hΓ_per hΓ_cd.continuous hΦ_cd hΦ0 hΦ_deriv hΦ1v
    have hzero : (fun t => Φ t v) = 0 := hND (fun t => Φ t v) hper hker
    have h0 : v = 0 := by
      have := congr_fun hzero 0
      simpa only [hΦ0, ContinuousLinearMap.one_apply, Pi.zero_apply] using this
    exact sub_eq_zero.mp (hv_def.symm.trans h0)
  obtain ⟨C₀, hC₀_nonneg, hC₀⟩ := lower_bound_of_injective_endo hT_inj
  -- Uniform sup bounds on `[0, 1]` for `Φ`, `Ψ`, `J`.
  obtain ⟨MΦ0, hMΦ0⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hΦ_cd.continuous.continuousOn (s := Icc (0 : ℝ) 1))
  obtain ⟨MΨ0, hMΨ0⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hΨ_cd.continuous.continuousOn (s := Icc (0 : ℝ) 1))
  obtain ⟨MJ0, hMJ0⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hJ_cd.continuous.continuousOn (s := Icc (0 : ℝ) 1))
  set MΦ : ℝ := max MΦ0 0
  set MΨ : ℝ := max MΨ0 0
  set MJ : ℝ := max MJ0 0
  have hMΦ_nn : 0 ≤ MΦ := le_max_right _ _
  have hMΨ_nn : 0 ≤ MΨ := le_max_right _ _
  have hMJ_nn : 0 ≤ MJ := le_max_right _ _
  have hΦ_le : ∀ t ∈ Icc (0 : ℝ) 1, ‖Φ t‖ ≤ MΦ := fun t ht => (hMΦ0 t ht).trans (le_max_left _ _)
  have hΨ_le : ∀ t ∈ Icc (0 : ℝ) 1, ‖Ψ t‖ ≤ MΨ := fun t ht => (hMΨ0 t ht).trans (le_max_left _ _)
  have hJ_le : ∀ t ∈ Icc (0 : ℝ) 1, ‖J t‖ ≤ MJ := fun t ht => (hMJ0 t ht).trans (le_max_left _ _)
  refine ⟨MΦ * ((C₀ + 1) * MΨ) * MJ, by positivity, fun ξ hξ => ?_⟩
  let f : ℝ → V := fun t => deriv ξ t + Γ t (ξ t)
  have hξ_cont : Continuous ξ := hξ.1.continuous
  have hf_cont : Continuous f := by
    have hd : Continuous (deriv ξ) := hξ.1.continuous_deriv (by simp)
    have hΓξ : Continuous (fun t => Γ t (ξ t)) := hΓ_cd.continuous.clm_apply hξ_cont
    exact hd.add hΓξ
  have hΨf_cont : Continuous (fun s => Ψ s (f s)) := hΨ_cd.continuous.clm_apply hf_cont
  -- Duhamel / variation of constants: `∫ s in 0..t, Ψ s (f s) = Ψ t (ξ t) - ξ 0`.
  have hduhamel : ∀ t ∈ Icc (0 : ℝ) 1,
      ∫ s in (0 : ℝ)..t, Ψ s (f s) = Ψ t (ξ t) - ξ 0 := by
    intro t _
    have hderiv : ∀ s ∈ uIcc (0 : ℝ) t, HasDerivAt (fun x => Ψ x (ξ x)) (Ψ s (f s)) s := by
      intro s _
      have hξd : HasDerivAt ξ (deriv ξ s) s := (hξ.1.differentiable (by simp) s).hasDerivAt
      have hc := (hΨ_deriv s).clm_apply hξd
      have heq : ((Ψ s).comp (Γ s)) (ξ s) + Ψ s (deriv ξ s) = Ψ s (f s) := by
        simp only [f, ContinuousLinearMap.comp_apply, map_add, add_comm]
      rwa [heq] at hc
    have hint : IntervalIntegrable (fun s => Ψ s (f s)) volume 0 t :=
      hΨf_cont.intervalIntegrable 0 t
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    simpa only [hΨ0, ContinuousLinearMap.one_apply] using hftc
  -- Uniform bound on `‖∫ s in 0..t, Ψ s (f s)‖` for `t ∈ [0, 1]`.
  have hint_bound : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖∫ s in (0 : ℝ)..t, Ψ s (f s)‖ ≤ MΨ * cylinderL2Norm f := by
    intro t ht
    have h1 : ‖∫ s in (0 : ℝ)..t, Ψ s (f s)‖ ≤ ∫ s in (0 : ℝ)..t, ‖Ψ s (f s)‖ :=
      intervalIntegral.norm_integral_le_integral_norm ht.1
    have h2 : ∫ s in (0 : ℝ)..t, ‖Ψ s (f s)‖ = ∫ s in Ioc (0 : ℝ) t, ‖Ψ s (f s)‖ :=
      intervalIntegral.integral_of_le ht.1
    have h3 : ∫ s in Ioc (0 : ℝ) t, ‖Ψ s (f s)‖ ≤ ∫ s in Icc (0 : ℝ) 1, ‖Ψ s (f s)‖ := by
      refine setIntegral_mono_set
        (hΨf_cont.norm.continuousOn.integrableOn_Icc)
        (ae_of_all _ fun s => norm_nonneg _)
        (Eventually.of_forall fun s hs => ⟨hs.1.le, hs.2.trans ht.2⟩)
    have h4 : ∫ s in Icc (0 : ℝ) 1, ‖Ψ s (f s)‖ ≤ ∫ s in Icc (0 : ℝ) 1, MΨ * ‖f s‖ := by
      refine setIntegral_mono_on (hΨf_cont.norm.continuousOn.integrableOn_Icc)
        ((hf_cont.norm.continuousOn.integrableOn_Icc).const_mul MΨ) measurableSet_Icc fun s hs => ?_
      calc
        ‖Ψ s (f s)‖ ≤ ‖Ψ s‖ * ‖f s‖ := (Ψ s).le_opNorm (f s)
        _ ≤ MΨ * ‖f s‖ := by gcongr; exact hΨ_le s hs
    have h5 : ∫ s in Icc (0 : ℝ) 1, MΨ * ‖f s‖ = MΨ * ∫ s in Icc (0 : ℝ) 1, ‖f s‖ := by
      simpa only [smul_eq_mul] using
        MeasureTheory.integral_smul MΨ (fun s => ‖f s‖) (μ := volume.restrict (Icc (0 : ℝ) 1))
    have h6 : MΨ * ∫ s in Icc (0 : ℝ) 1, ‖f s‖ ≤ MΨ * cylinderL2Norm f :=
      mul_le_mul_of_nonneg_left (integral_norm_le_cylinderL2Norm hf_cont) hMΨ_nn
    linarith only [h1, h2, h3, h4, h5, h6]
  -- Bound `‖ξ 0‖` from `t = 1` and periodicity `ξ 1 = ξ 0`.
  have hξ0_bound : ‖ξ 0‖ ≤ C₀ * (MΨ * cylinderL2Norm f) := by
    have h1 := hduhamel 1 ⟨zero_le_one, le_rfl⟩
    have hper0 : ξ 1 = ξ 0 := by
      have := hξ.2 0
      rwa [zero_add] at this
    rw [hper0] at h1
    have hTξ0 : (Ψ 1 - 1) (ξ 0) = ∫ s in (0 : ℝ)..1, Ψ s (f s) := by
      simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, h1]
    calc
      ‖ξ 0‖ ≤ C₀ * ‖(Ψ 1 - 1) (ξ 0)‖ := hC₀ (ξ 0)
      _ = C₀ * ‖∫ s in (0 : ℝ)..1, Ψ s (f s)‖ := by rw [hTξ0]
      _ ≤ C₀ * (MΨ * cylinderL2Norm f) :=
            mul_le_mul_of_nonneg_left (hint_bound 1 ⟨zero_le_one, le_rfl⟩) hC₀_nonneg
  -- Pointwise bound on `‖ξ t‖` for `t ∈ [0, 1]`.
  have hξ_pt : ∀ t ∈ Icc (0 : ℝ) 1, ‖ξ t‖ ≤ MΦ * ((C₀ + 1) * MΨ) * cylinderL2Norm f := by
    intro t ht
    have hΨt : Ψ t (ξ t) = ξ 0 + ∫ s in (0 : ℝ)..t, Ψ s (f s) := by
      have := hduhamel t ht
      exact eq_add_of_sub_eq' this.symm
    have hξt_eq : ξ t = Φ t (ξ 0 + ∫ s in (0 : ℝ)..t, Ψ s (f s)) := by
      rw [← hΨt]
      change ξ t = ((Φ t).comp (Ψ t)) (ξ t)
      rw [hΦΨ t, ContinuousLinearMap.one_apply]
    have hnorm_sum : ‖ξ 0 + ∫ s in (0 : ℝ)..t, Ψ s (f s)‖ ≤ (C₀ + 1) * MΨ * cylinderL2Norm f := by
      have htri := norm_add_le (ξ 0) (∫ s in (0 : ℝ)..t, Ψ s (f s))
      have hb := hint_bound t ht
      linarith only [htri, hξ0_bound, hb]
    calc
      ‖ξ t‖ = ‖Φ t (ξ 0 + ∫ s in (0 : ℝ)..t, Ψ s (f s))‖ := by rw [hξt_eq]
      _ ≤ ‖Φ t‖ * ‖ξ 0 + ∫ s in (0 : ℝ)..t, Ψ s (f s)‖ := (Φ t).le_opNorm _
      _ ≤ MΦ * ((C₀ + 1) * MΨ * cylinderL2Norm f) := by
            exact mul_le_mul (hΦ_le t ht) hnorm_sum (norm_nonneg _) hMΦ_nn
      _ = MΦ * ((C₀ + 1) * MΨ) * cylinderL2Norm f := by ring
  have hL2_ξ_f : cylinderL2Norm ξ ≤ MΦ * ((C₀ + 1) * MΨ) * cylinderL2Norm f :=
    cylinderL2Norm_le_of_pointwise
      (mul_nonneg (mul_nonneg hMΦ_nn (mul_nonneg (by linarith only [hC₀_nonneg]) hMΨ_nn))
        (Real.sqrt_nonneg _))
      hξ_cont hξ_pt
  -- Compare `cylinderL2Norm f` with `cylinderL2Norm (asymptoticOperator J Γ ξ)` using `J² = -1`.
  have hA_cont : Continuous (asymptoticOperator J Γ ξ) := hJ_cd.continuous.clm_apply hf_cont
  have hL2_f_A : cylinderL2Norm f ≤ MJ * cylinderL2Norm (asymptoticOperator J Γ ξ) := by
    refine cylinderL2Norm_mono_mul hMJ_nn hf_cont hA_cont fun t ht => ?_
    have hinv : J t (asymptoticOperator J Γ ξ t) = -f t := hJsq t (f t)
    calc
      ‖f t‖ = ‖-f t‖ := (norm_neg _).symm
      _ = ‖J t (asymptoticOperator J Γ ξ t)‖ := by rw [hinv]
      _ ≤ ‖J t‖ * ‖asymptoticOperator J Γ ξ t‖ := (J t).le_opNorm _
      _ ≤ MJ * ‖asymptoticOperator J Γ ξ t‖ :=
            mul_le_mul_of_nonneg_right (hJ_le t ht) (norm_nonneg _)
  calc
    cylinderL2Norm ξ ≤ MΦ * ((C₀ + 1) * MΨ) * cylinderL2Norm f := hL2_ξ_f
    _ ≤ MΦ * ((C₀ + 1) * MΨ) * (MJ * cylinderL2Norm (asymptoticOperator J Γ ξ)) :=
          mul_le_mul_of_nonneg_left hL2_f_A (by positivity)
    _ = MΦ * ((C₀ + 1) * MΨ) * MJ * cylinderL2Norm (asymptoticOperator J Γ ξ) := by ring

/-- Main theorem for `XT3_HF_NECK_GAP`: `AsymptoticGapStep` (`AN.AsymptoticGapPositive`). -/
theorem proved : ImplicitAtlas.Full.HF.NeckDecaySplit.AsymptoticGapStep := by
  intro V _ _ _ _ _ J Γ hJsq hJ_cd hΓ_cd _hJ_per hΓ_per _hsym hND
  obtain ⟨K, hK_nn, hcoerc⟩ := uniform_coercivity hJsq hJ_cd hΓ_cd hΓ_per hND
  obtain ⟨ξ₀, hξ₀_per, hξ₀_unit⟩ := exists_periodicSmooth_unitL2_local (V := V)
  have hnonempty :
      {c : ℝ | ∃ ξ : ℝ → V, PeriodicSmooth ξ ∧ cylinderL2Norm ξ = 1 ∧
        c = cylinderL2Norm (asymptoticOperator J Γ ξ)}.Nonempty :=
    ⟨cylinderL2Norm (asymptoticOperator J Γ ξ₀), ξ₀, hξ₀_per, hξ₀_unit, rfl⟩
  have hK1_pos : 0 < K + 1 := by linarith only [hK_nn]
  have hlower : (K + 1)⁻¹ ≤ asymptoticGap J Γ := by
    refine le_csInf hnonempty ?_
    rintro c ⟨ξ, hper, hunit, rfl⟩
    have hc_nn : 0 ≤ cylinderL2Norm (asymptoticOperator J Γ ξ) := Real.sqrt_nonneg _
    have h1 : 1 ≤ K * cylinderL2Norm (asymptoticOperator J Γ ξ) := by
      have h := hcoerc ξ hper
      rwa [hunit] at h
    have h2 : 1 ≤ (K + 1) * cylinderL2Norm (asymptoticOperator J Γ ξ) := by
      nlinarith only [h1, hc_nn]
    exact (inv_le_iff_one_le_mul₀' hK1_pos).mpr h2
  exact lt_of_lt_of_le (inv_pos.mpr hK1_pos) hlower

end MainProof

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckGap.Basic
