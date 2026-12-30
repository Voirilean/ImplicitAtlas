import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckCylL2.SymmetryAndGap
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckCylL2.NonlinearityBounds

/-!
# Second-Order Energy Convexity `f''(s) ≥ 4 μ'² δ² f(s)`

For a smooth `1`-periodic small solution `ξ : ℝ × ℝ → V` of `AN.ConnectingCylinderEquation J Γ A Q ξ`
in a general real inner product space `V`, defines the slice `L²` energy
`f(s) = ∫ t in Set.Icc 0 1, ‖ξ (t, s)‖ ^ 2`, computes `f'(s)` and `f''(s)` via differentiation
under the integral sign, differentiates the PDE in `s`, integrates the `A(ξ) ∂_t ∂_s ξ` term by parts
in `t` (without adjoints or completeness of `V`), and proves `f''(s) ≥ 4 (μ' δ)² f(s)` whenever
`‖ξ(t, s)‖ < ε` for all `t`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckCylL2

open MeasureTheory Filter Topology Set
open ImplicitAtlas.Full
open scoped InnerProductSpace

section EnergyConvexity

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Differentiation under the integral sign on `Set.Icc (0 : ℝ) 1` for jointly continuous
`F, F' : ℝ × ℝ → ℝ` with `HasDerivAt (fun u => F (t, u)) (F' (t, s)) s`. -/
lemma hasDerivAt_integral_Icc_slice {F F' : ℝ × ℝ → ℝ}
    (hF : Continuous F) (hF' : Continuous F')
    (hd : ∀ t s, HasDerivAt (fun u => F (t, u)) (F' (t, s)) s) (s : ℝ) :
    HasDerivAt (fun u => ∫ t in Icc (0 : ℝ) 1, F (t, u))
      (∫ t in Icc (0 : ℝ) 1, F' (t, s)) s := by
  have heq : (fun u => ∫ t in Icc (0 : ℝ) 1, F (t, u)) = fun u => ∫ t in (0 : ℝ)..1, F (t, u) :=
    funext fun u => integral_Icc_zero_one_eq _
  rw [heq, integral_Icc_zero_one_eq]
  let K : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Metric.closedBall s 1
  have hKc : IsCompact K := isCompact_Icc.prod (isCompact_closedBall s 1)
  obtain ⟨B, hB⟩ := hKc.exists_bound_of_continuousOn hF'.continuousOn
  have hres := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (F := fun u t => F (t, u)) (F' := fun u t => F' (t, u))
    (x₀ := s) (a := (0 : ℝ)) (b := 1) (bound := fun _ => max B 0) zero_lt_one
    (Eventually.of_forall fun u =>
      (hF.comp (continuous_id.prod_mk continuous_const)).aestronglyMeasurable)
    ((hF.comp (continuous_id.prod_mk continuous_const)).intervalIntegrable 0 1)
    ((hF'.comp (continuous_id.prod_mk continuous_const)).aestronglyMeasurable)
    (ae_of_all _ fun t ht u hu => by
      have ht' : t ∈ Icc (0 : ℝ) 1 := by
        rw [uIoc_of_le zero_le_one] at ht
        exact ⟨ht.1.le, ht.2⟩
      exact (hB (t, u) ⟨ht', Metric.ball_subset_closedBall hu⟩).trans (le_max_left _ _))
    intervalIntegrable_const
    (ae_of_all _ fun t _ u _ => hd t u)
  exact hres.2

/-! ### Partial derivatives of `ξ : ℝ × ℝ → V` -/

lemma hasDerivAt_xi_t {ξ : ℝ × ℝ → V} (hξ : ContDiff ℝ ⊤ ξ) (t s : ℝ) :
    HasDerivAt (fun τ => ξ (τ, s)) (fderiv ℝ ξ (t, s) (1, 0)) t :=
  ((hξ.differentiable le_top (t, s)).hasFDerivAt).comp_hasDerivAt t
    ((hasDerivAt_id t).prod (hasDerivAt_const t s))

lemma hasDerivAt_xi_s {ξ : ℝ × ℝ → V} (hξ : ContDiff ℝ ⊤ ξ) (t s : ℝ) :
    HasDerivAt (fun u => ξ (t, u)) (fderiv ℝ ξ (t, s) (0, 1)) s :=
  ((hξ.differentiable le_top (t, s)).hasFDerivAt).comp_hasDerivAt s
    ((hasDerivAt_const s t).prod (hasDerivAt_id s))

lemma hasDerivAt_fderiv_xi_dir_s {ξ : ℝ × ℝ → V} (hξ : ContDiff ℝ ⊤ ξ) (v : ℝ × ℝ) (t s : ℝ) :
    HasDerivAt (fun u => fderiv ℝ ξ (t, u) v) (fderiv ℝ (fderiv ℝ ξ) (t, s) (0, 1) v) s := by
  have hfd : ContDiff ℝ ⊤ (fderiv ℝ ξ) := hξ.fderiv_right (m := ⊤) le_top
  have h1 : HasFDerivAt (fun p => fderiv ℝ ξ p v)
      ((ContinuousLinearMap.apply ℝ V v).comp (fderiv ℝ (fderiv ℝ ξ) (t, s))) (t, s) :=
    (ContinuousLinearMap.apply ℝ V v).hasFDerivAt.comp (t, s)
      (hfd.differentiable le_top (t, s)).hasFDerivAt
  exact h1.comp_hasDerivAt s ((hasDerivAt_const s t).prod (hasDerivAt_id s))

lemma hasDerivAt_fderiv_xi_dir_t {ξ : ℝ × ℝ → V} (hξ : ContDiff ℝ ⊤ ξ) (v : ℝ × ℝ) (t s : ℝ) :
    HasDerivAt (fun τ => fderiv ℝ ξ (τ, s) v) (fderiv ℝ (fderiv ℝ ξ) (t, s) (1, 0) v) t := by
  have hfd : ContDiff ℝ ⊤ (fderiv ℝ ξ) := hξ.fderiv_right (m := ⊤) le_top
  have h1 : HasFDerivAt (fun p => fderiv ℝ ξ p v)
      ((ContinuousLinearMap.apply ℝ V v).comp (fderiv ℝ (fderiv ℝ ξ) (t, s))) (t, s) :=
    (ContinuousLinearMap.apply ℝ V v).hasFDerivAt.comp (t, s)
      (hfd.differentiable le_top (t, s)).hasFDerivAt
  exact h1.comp_hasDerivAt t ((hasDerivAt_id t).prod (hasDerivAt_const t s))

lemma mixed_partial_symm_xi {ξ : ℝ × ℝ → V} (hξ : ContDiff ℝ ⊤ ξ) (t s : ℝ) :
    fderiv ℝ (fderiv ℝ ξ) (t, s) (0, 1) (1, 0) =
    fderiv ℝ (fderiv ℝ ξ) (t, s) (1, 0) (0, 1) := by
  have h2 : ContDiffAt ℝ 2 ξ (t, s) := (hξ.of_le le_top).contDiffAt
  exact h2.isSymmSndFDerivAt (by norm_num) (0, 1) (1, 0)

lemma fderiv_xi_periodic_t {ξ : ℝ × ℝ → V} (hper : ∀ t s, ξ (t + 1, s) = ξ (t, s)) (t s : ℝ) :
    fderiv ℝ ξ (t + 1, s) = fderiv ℝ ξ (t, s) := by
  have heq : (fun p : ℝ × ℝ => ξ (p + (1, 0))) = ξ := by
    funext ⟨t', s'⟩
    simpa [Prod.mk_add_mk] using hper t' s'
  have h1 := fderiv_comp_add_right (𝕜 := ℝ) (f := ξ) (1, (0 : ℝ)) (x := (t, s))
  rw [heq] at h1
  simpa [Prod.mk_add_mk] using h1.symm

/-! ### First and second derivatives of the slice `L²` energy -/

lemma energy_hasDerivAt_first {ξ : ℝ × ℝ → V} (hξ : ContDiff ℝ ⊤ ξ) (s : ℝ) :
    HasDerivAt (fun u => ∫ t in Icc (0 : ℝ) 1, ‖ξ (t, u)‖ ^ 2)
      (∫ t in Icc (0 : ℝ) 1, 2 * ⟪fderiv ℝ ξ (t, s) (0, 1), ξ (t, s)⟫_ℝ) s := by
  have hF_cont : Continuous fun p : ℝ × ℝ => ‖ξ p‖ ^ 2 := (hξ.continuous.norm).pow 2
  have hfd_cont : Continuous (fderiv ℝ ξ) := (hξ.fderiv_right (m := 0) le_top).continuous
  have hξs_cont : Continuous fun p : ℝ × ℝ => fderiv ℝ ξ p (0, 1) :=
    (ContinuousLinearMap.apply ℝ V (0, 1)).continuous.comp hfd_cont
  have hF'_cont : Continuous fun p : ℝ × ℝ => 2 * ⟪fderiv ℝ ξ p (0, 1), ξ p⟫_ℝ :=
    continuous_const.mul (hξs_cont.inner hξ.continuous)
  apply hasDerivAt_integral_Icc_slice hF_cont hF'_cont
  intro t u
  have hd := hasDerivAt_xi_s hξ t u
  have hin := hd.inner ℝ hd
  have heq : (fun y => ‖ξ (t, y)‖ ^ 2) = fun y => ⟪ξ (t, y), ξ (t, y)⟫_ℝ :=
    funext fun y => (real_inner_self_eq_norm_sq _).symm
  rw [heq]
  convert hin using 1
  rw [real_inner_comm (ξ (t, u))]
  ring

lemma energy_hasDerivAt_second {ξ : ℝ × ℝ → V} (hξ : ContDiff ℝ ⊤ ξ) (s : ℝ) :
    HasDerivAt (fun u => ∫ t in Icc (0 : ℝ) 1, 2 * ⟪fderiv ℝ ξ (t, u) (0, 1), ξ (t, u)⟫_ℝ)
      (∫ t in Icc (0 : ℝ) 1,
        (2 * ‖fderiv ℝ ξ (t, s) (0, 1)‖ ^ 2 +
         2 * ⟪fderiv ℝ (fderiv ℝ ξ) (t, s) (0, 1) (0, 1), ξ (t, s)⟫_ℝ)) s := by
  have hfd : ContDiff ℝ ⊤ (fderiv ℝ ξ) := hξ.fderiv_right (m := ⊤) le_top
  have hfd2_cont : Continuous (fderiv ℝ (fderiv ℝ ξ)) :=
    (hfd.fderiv_right (m := 0) le_top).continuous
  have hξs_cont : Continuous fun p : ℝ × ℝ => fderiv ℝ ξ p (0, 1) :=
    (ContinuousLinearMap.apply ℝ V (0, 1)).continuous.comp hfd.continuous
  have hξss_cont : Continuous fun p : ℝ × ℝ => fderiv ℝ (fderiv ℝ ξ) p (0, 1) (0, 1) :=
    (ContinuousLinearMap.apply ℝ V (0, 1)).continuous.comp
      ((ContinuousLinearMap.apply ℝ (ℝ × ℝ →L[ℝ] V) (0, 1)).continuous.comp hfd2_cont)
  have hF_cont : Continuous fun p : ℝ × ℝ => 2 * ⟪fderiv ℝ ξ p (0, 1), ξ p⟫_ℝ :=
    continuous_const.mul (hξs_cont.inner hξ.continuous)
  have hF'_cont : Continuous fun p : ℝ × ℝ =>
      2 * ‖fderiv ℝ ξ p (0, 1)‖ ^ 2 +
        2 * ⟪fderiv ℝ (fderiv ℝ ξ) p (0, 1) (0, 1), ξ p⟫_ℝ :=
    (continuous_const.mul (hξs_cont.norm.pow 2)).add
      (continuous_const.mul (hξss_cont.inner hξ.continuous))
  apply hasDerivAt_integral_Icc_slice hF_cont hF'_cont
  intro t u
  have hd1 := hasDerivAt_fderiv_xi_dir_s hξ (0, 1) t u
  have hd2 := hasDerivAt_xi_s hξ t u
  have hin := (hd1.inner ℝ hd2).const_mul (2 : ℝ)
  convert hin using 1
  rw [real_inner_self_eq_norm_sq]
  ring

/-! ### Differentiating the PDE in `s` -/

lemma pde_diff_s
    {J Γ : ℝ → (V →L[ℝ] V)} {A : ℝ → ℝ → V → (V →L[ℝ] V)} {Q : ℝ → ℝ → V → V}
    (hAQ : AN.ConnectingCylinderData A Q)
    {ξ : ℝ × ℝ → V} (hξ : ContDiff ℝ ⊤ ξ)
    (heq : AN.ConnectingCylinderEquation J Γ A Q ξ) (t s : ℝ) :
    fderiv ℝ (fderiv ℝ ξ) (t, s) (0, 1) (0, 1) +
      J t (fderiv ℝ (fderiv ℝ ξ) (t, s) (0, 1) (1, 0) + Γ t (fderiv ℝ ξ (t, s) (0, 1))) +
      (fderiv ℝ (fun p : ℝ × V => A p.1 0 p.2) (t, ξ (t, s)) (0, fderiv ℝ ξ (t, s) (0, 1)))
        (AN.covariantDerivative Γ ξ t s) +
      A t 0 (ξ (t, s)) (fderiv ℝ (fderiv ℝ ξ) (t, s) (0, 1) (1, 0) + Γ t (fderiv ℝ ξ (t, s) (0, 1))) +
      fderiv ℝ (fun p : ℝ × V => Q p.1 0 p.2) (t, ξ (t, s)) (0, fderiv ℝ ξ (t, s) (0, 1)) = 0 := by
  rcases hAQ with ⟨hA_cd, hQ_cd, _, _, _, _, _, hA_s, hQ_s⟩
  let A₀ : ℝ × V → (V →L[ℝ] V) := fun p => A p.1 0 p.2
  let Q₀ : ℝ × V → V := fun p => Q p.1 0 p.2
  have hA₀_cd : ContDiff ℝ ⊤ A₀ :=
    hA_cd.comp ((contDiff_fst.prod contDiff_const).prod contDiff_snd)
  have hQ₀_cd : ContDiff ℝ ⊤ Q₀ :=
    hQ_cd.comp ((contDiff_fst.prod contDiff_const).prod contDiff_snd)
  have hD_d : HasDerivAt (fun u => AN.covariantDerivative Γ ξ t u)
      (fderiv ℝ (fderiv ℝ ξ) (t, s) (0, 1) (1, 0) + Γ t (fderiv ℝ ξ (t, s) (0, 1))) s := by
    dsimp only [AN.covariantDerivative]
    exact (hasDerivAt_fderiv_xi_dir_s hξ (1, 0) t s).add
      ((Γ t).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_xi_s hξ t s))
  have h1 : HasDerivAt (fun u => fderiv ℝ ξ (t, u) (0, 1))
      (fderiv ℝ (fderiv ℝ ξ) (t, s) (0, 1) (0, 1)) s :=
    hasDerivAt_fderiv_xi_dir_s hξ (0, 1) t s
  have h2 : HasDerivAt (fun u => J t (AN.covariantDerivative Γ ξ t u))
      (J t (fderiv ℝ (fderiv ℝ ξ) (t, s) (0, 1) (1, 0) + Γ t (fderiv ℝ ξ (t, s) (0, 1)))) s :=
    (J t).hasFDerivAt.comp_hasDerivAt s hD_d
  have hpair_d : HasDerivAt (fun u => (t, ξ (t, u))) (0, fderiv ℝ ξ (t, s) (0, 1)) s :=
    (hasDerivAt_const s t).prod (hasDerivAt_xi_s hξ t s)
  have hA_d : HasDerivAt (fun u => A₀ (t, ξ (t, u)))
      (fderiv ℝ A₀ (t, ξ (t, s)) (0, fderiv ℝ ξ (t, s) (0, 1))) s := by
    have h := ((hA₀_cd.differentiable le_top (t, ξ (t, s))).hasFDerivAt).comp_hasDerivAt s hpair_d
    exact h
  have h3 : HasDerivAt (fun u => A₀ (t, ξ (t, u)) (AN.covariantDerivative Γ ξ t u))
      ((fderiv ℝ A₀ (t, ξ (t, s)) (0, fderiv ℝ ξ (t, s) (0, 1))) (AN.covariantDerivative Γ ξ t s) +
       A₀ (t, ξ (t, s)) (fderiv ℝ (fderiv ℝ ξ) (t, s) (0, 1) (1, 0) + Γ t (fderiv ℝ ξ (t, s) (0, 1)))) s :=
    hA_d.clm_apply hD_d
  have h4 : HasDerivAt (fun u => Q₀ (t, ξ (t, u)))
      (fderiv ℝ Q₀ (t, ξ (t, s)) (0, fderiv ℝ ξ (t, s) (0, 1))) s := by
    have h := ((hQ₀_cd.differentiable le_top (t, ξ (t, s))).hasFDerivAt).comp_hasDerivAt s hpair_d
    exact h
  have hsum : HasDerivAt
      (fun u => fderiv ℝ ξ (t, u) (0, 1) + J t (AN.covariantDerivative Γ ξ t u) +
        A₀ (t, ξ (t, u)) (AN.covariantDerivative Γ ξ t u) + Q₀ (t, ξ (t, u)))
      (fderiv ℝ (fderiv ℝ ξ) (t, s) (0, 1) (0, 1) +
        J t (fderiv ℝ (fderiv ℝ ξ) (t, s) (0, 1) (1, 0) + Γ t (fderiv ℝ ξ (t, s) (0, 1))) +
        ((fderiv ℝ A₀ (t, ξ (t, s)) (0, fderiv ℝ ξ (t, s) (0, 1))) (AN.covariantDerivative Γ ξ t s) +
         A₀ (t, ξ (t, s)) (fderiv ℝ (fderiv ℝ ξ) (t, s) (0, 1) (1, 0) + Γ t (fderiv ℝ ξ (t, s) (0, 1)))) +
        fderiv ℝ Q₀ (t, ξ (t, s)) (0, fderiv ℝ ξ (t, s) (0, 1))) s :=
    ((h1.add h2).add h3).add h4
  have hzero_fun : (fun u => fderiv ℝ ξ (t, u) (0, 1) + J t (AN.covariantDerivative Γ ξ t u) +
      A₀ (t, ξ (t, u)) (AN.covariantDerivative Γ ξ t u) + Q₀ (t, ξ (t, u))) = fun _ => 0 := by
    funext u
    have h := heq t u
    rw [hA_s t u, hQ_s t u] at h
    exact h
  have hzero_d : HasDerivAt
      (fun u => fderiv ℝ ξ (t, u) (0, 1) + J t (AN.covariantDerivative Γ ξ t u) +
        A₀ (t, ξ (t, u)) (AN.covariantDerivative Γ ξ t u) + Q₀ (t, ξ (t, u))) 0 s := by
    rw [hzero_fun]
    exact hasDerivAt_const s 0
  have huniq := hsum.unique hzero_d
  simpa only [add_assoc] using huniq

/-! ### Pointwise algebraic lower bound for the energy second derivative -/

/-- Purely algebraic pointwise lower bound for the combined second-derivative integrand
(after adding the zero-integral symmetry and integration-by-parts terms). -/
lemma energy_pointwise_lower_bound
    {m M_Γ K ε : ℝ} (hm_pos : 0 < m) (hM_Γ : 0 ≤ M_Γ) (hK0 : 0 ≤ K)
    (hε_pos : 0 < ε) (hε_le1 : ε ≤ 1)
    {x xt xs xss xst D Lx Lxs q : V}
    {B Bt Gt : V →L[ℝ] V} {Bv : V → (V →L[ℝ] V)} {Qv : V → V}
    (hx_lt : ‖x‖ < ε)
    (hm_D : m * ‖D‖ ≤ ‖Lx‖)
    (hxt_eq : xt = D - Gt x)
    (hGt_bd : ‖Gt‖ ≤ M_Γ)
    (hAb : ‖B‖ ≤ K * ‖x‖) (hAt : ‖Bt‖ ≤ K * ‖x‖)
    (hAv : ∀ w : V, ‖Bv w‖ ≤ K * ‖w‖)
    (hQb : ‖q‖ ≤ K * ‖x‖ ^ 2) (hQv : ∀ w : V, ‖Qv w‖ ≤ K * ‖x‖ * ‖w‖)
    (hpde : xs = -(Lx + (B D + q)))
    (hpde_s : xss = -(Lxs + (Bv xs) D + B (xst + Gt xs) + Qv xs)) :
    let R_E : ℝ := K * (m⁻¹ + 1)
    let R_s : ℝ := 1 + R_E
    let R_t : ℝ := m⁻¹ + M_Γ
    let C_pt : ℝ :=
      6 * R_E + 2 * K * m⁻¹ * R_s + 2 * K * R_s +
      2 * K * R_t * R_s + 2 * K * R_s + 2 * K * R_t * R_s + 2 * K * M_Γ * R_s
    4 * ‖Lx‖ ^ 2 - ε * (2 * C_pt) * (‖Lx‖ ^ 2 + ‖x‖ ^ 2) ≤
      (2 * ‖xs‖ ^ 2 + 2 * ⟪xss, x⟫_ℝ) +
      2 * (⟪Lxs, x⟫_ℝ - ⟪xs, Lx⟫_ℝ) +
      2 * (⟪xt, B xs⟫_ℝ + ⟪x, Bt xs⟫_ℝ + ⟪x, (Bv xt) xs⟫_ℝ + ⟪x, B xst⟫_ℝ) := by
  intro R_E R_s R_t C_pt
  have hm_inv_nn : 0 ≤ m⁻¹ := inv_nonneg.mpr hm_pos.le
  have hR_E : 0 ≤ R_E := mul_nonneg hK0 (add_nonneg hm_inv_nn zero_le_one)
  have hR_s : 0 ≤ R_s := add_nonneg zero_le_one hR_E
  have hR_t : 0 ≤ R_t := add_nonneg hm_inv_nn hM_Γ
  have hC_pt : 0 ≤ C_pt := by positivity
  let E : V := B D + q
  let S : ℝ := ‖Lx‖ + ‖x‖
  have hS0 : 0 ≤ S := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hS_sq : S ^ 2 ≤ 2 * (‖Lx‖ ^ 2 + ‖x‖ ^ 2) := by
    dsimp only [S]; nlinarith only [sq_nonneg (‖Lx‖ - ‖x‖)]
  have hLx_le : ‖Lx‖ ≤ S := le_add_of_nonneg_right (norm_nonneg _)
  have hx_le : ‖x‖ ≤ S := le_add_of_nonneg_left (norm_nonneg _)
  have hD_le : ‖D‖ ≤ m⁻¹ * S := by
    have h1 : ‖D‖ ≤ m⁻¹ * ‖Lx‖ := by
      have := mul_le_mul_of_nonneg_left hm_D hm_inv_nn
      rwa [← mul_assoc, inv_mul_cancel₀ hm_pos.ne', one_mul] at this
    exact le_trans h1 (mul_le_mul_of_nonneg_left hLx_le hm_inv_nn)
  have hxt_le : ‖xt‖ ≤ R_t * S := by
    rw [hxt_eq]
    have hGx : ‖Gt x‖ ≤ M_Γ * S :=
      le_trans (ContinuousLinearMap.le_opNorm _ _)
        (le_trans (mul_le_mul_of_nonneg_right hGt_bd (norm_nonneg _))
          (mul_le_mul_of_nonneg_left hx_le hM_Γ))
    calc ‖D - Gt x‖ ≤ ‖D‖ + ‖Gt x‖ := norm_sub_le _ _
      _ ≤ m⁻¹ * S + M_Γ * S := add_le_add hD_le hGx
      _ = R_t * S := by dsimp only [R_t]; ring
  have hE_le : ‖E‖ ≤ ε * R_E * S := by
    have h1 : ‖B D‖ ≤ ε * K * m⁻¹ * S := by
      calc ‖B D‖ ≤ ‖B‖ * ‖D‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (K * ‖x‖) * (m⁻¹ * S) :=
            mul_le_mul hAb hD_le (norm_nonneg _) (mul_nonneg hK0 (norm_nonneg _))
        _ ≤ (K * ε) * (m⁻¹ * S) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx_lt.le hK0)
              (mul_nonneg hm_inv_nn hS0)
        _ = ε * K * m⁻¹ * S := by ring
    have h2 : ‖q‖ ≤ ε * K * S := by
      calc ‖q‖ ≤ K * ‖x‖ ^ 2 := hQb
        _ = K * ‖x‖ * ‖x‖ := by ring
        _ ≤ K * ε * S :=
            mul_le_mul (mul_le_mul_of_nonneg_left hx_lt.le hK0) hx_le (norm_nonneg _)
              (mul_nonneg hK0 hε_pos.le)
        _ = ε * K * S := by ring
    calc ‖E‖ ≤ ‖B D‖ + ‖q‖ := norm_add_le _ _
      _ ≤ ε * K * m⁻¹ * S + ε * K * S := add_le_add h1 h2
      _ = ε * R_E * S := by dsimp only [R_E]; ring
  have hxs_le : ‖xs‖ ≤ R_s * S := by
    rw [hpde, norm_neg]
    have hE_le1 : ‖E‖ ≤ R_E * S :=
      le_trans hE_le (by
        have := mul_le_mul_of_nonneg_right hε_le1 (mul_nonneg hR_E hS0)
        linarith only [this])
    calc ‖Lx + E‖ ≤ ‖Lx‖ + ‖E‖ := norm_add_le _ _
      _ ≤ S + R_E * S := add_le_add hLx_le hE_le1
      _ = R_s * S := by dsimp only [R_s]; ring
  -- Rewrite the combined expression using `hpde` and `hpde_s`
  have hrew : (2 * ‖xs‖ ^ 2 + 2 * ⟪xss, x⟫_ℝ) + 2 * (⟪Lxs, x⟫_ℝ - ⟪xs, Lx⟫_ℝ) +
      2 * (⟪xt, B xs⟫_ℝ + ⟪x, Bt xs⟫_ℝ + ⟪x, (Bv xt) xs⟫_ℝ + ⟪x, B xst⟫_ℝ) =
      4 * ‖Lx‖ ^ 2 + 6 * ⟪Lx, E⟫_ℝ + 2 * ‖E‖ ^ 2
      - 2 * ⟪(Bv xs) D, x⟫_ℝ - 2 * ⟪Qv xs, x⟫_ℝ
      + 2 * ⟪xt, B xs⟫_ℝ + 2 * ⟪x, Bt xs⟫_ℝ + 2 * ⟪x, (Bv xt) xs⟫_ℝ
      - 2 * ⟪B (Gt xs), x⟫_ℝ := by
    have hnorm_xs : ‖xs‖ ^ 2 = ‖Lx‖ ^ 2 + 2 * ⟪Lx, E⟫_ℝ + ‖E‖ ^ 2 := by
      rw [hpde, norm_neg, norm_add_sq_real]
    have hxs_Lx : ⟪xs, Lx⟫_ℝ = -‖Lx‖ ^ 2 - ⟪Lx, E⟫_ℝ := by
      rw [hpde, inner_neg_left, inner_add_left, real_inner_self_eq_norm_sq, real_inner_comm E]
      ring
    have hxss_x : ⟪xss, x⟫_ℝ =
        -⟪Lxs, x⟫_ℝ - ⟪(Bv xs) D, x⟫_ℝ - ⟪B xst, x⟫_ℝ - ⟪B (Gt xs), x⟫_ℝ - ⟪Qv xs, x⟫_ℝ := by
      rw [hpde_s, inner_neg_left, inner_add_left, inner_add_left, inner_add_left,
        map_add, inner_add_left]
      ring
    have hcomm_ibp : ⟪x, B xst⟫_ℝ = ⟪B xst, x⟫_ℝ := real_inner_comm _ _
    rw [hnorm_xs, hxs_Lx, hxss_x, hcomm_ibp]
    ring
  -- Bound each of the 7 error terms
  have he1 : |6 * ⟪Lx, E⟫_ℝ| ≤ ε * (6 * R_E) * S ^ 2 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    calc 6 * |⟪Lx, E⟫_ℝ|
        ≤ 6 * (‖Lx‖ * ‖E‖) := mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num)
      _ ≤ 6 * (S * (ε * R_E * S)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hLx_le hE_le (norm_nonneg _) hS0) (by norm_num)
      _ = ε * (6 * R_E) * S ^ 2 := by ring
  have he2 : |2 * ⟪(Bv xs) D, x⟫_ℝ| ≤ ε * (2 * K * m⁻¹ * R_s) * S ^ 2 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hnorm : ‖(Bv xs) D‖ ≤ K * m⁻¹ * R_s * S ^ 2 := by
      calc ‖(Bv xs) D‖ ≤ ‖Bv xs‖ * ‖D‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (K * ‖xs‖) * (m⁻¹ * S) :=
            mul_le_mul (hAv xs) hD_le (norm_nonneg _) (mul_nonneg hK0 (norm_nonneg _))
        _ ≤ (K * (R_s * S)) * (m⁻¹ * S) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxs_le hK0)
              (mul_nonneg hm_inv_nn hS0)
        _ = K * m⁻¹ * R_s * S ^ 2 := by ring
    calc 2 * |⟪(Bv xs) D, x⟫_ℝ|
        ≤ 2 * (‖(Bv xs) D‖ * ‖x‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num)
      _ ≤ 2 * (K * m⁻¹ * R_s * S ^ 2 * ε) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hnorm hx_lt.le (norm_nonneg _)
              (mul_nonneg (mul_nonneg (mul_nonneg hK0 hm_inv_nn) hR_s) (sq_nonneg S)))
            (by norm_num)
      _ = ε * (2 * K * m⁻¹ * R_s) * S ^ 2 := by ring
  have he3 : |2 * ⟪Qv xs, x⟫_ℝ| ≤ ε * (2 * K * R_s) * S ^ 2 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hnorm : ‖Qv xs‖ ≤ ε * K * R_s * S := by
      calc ‖Qv xs‖ ≤ K * ‖x‖ * ‖xs‖ := hQv xs
        _ ≤ K * ε * (R_s * S) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hx_lt.le hK0) hxs_le (norm_nonneg _)
              (mul_nonneg hK0 hε_pos.le)
        _ = ε * K * R_s * S := by ring
    calc 2 * |⟪Qv xs, x⟫_ℝ|
        ≤ 2 * (‖Qv xs‖ * ‖x‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num)
      _ ≤ 2 * ((ε * K * R_s * S) * S) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hnorm hx_le (norm_nonneg _)
              (mul_nonneg (mul_nonneg (mul_nonneg hε_pos.le hK0) hR_s) hS0))
            (by norm_num)
      _ = ε * (2 * K * R_s) * S ^ 2 := by ring
  have he4 : |2 * ⟪xt, B xs⟫_ℝ| ≤ ε * (2 * K * R_t * R_s) * S ^ 2 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hnorm : ‖B xs‖ ≤ ε * K * R_s * S := by
      calc ‖B xs‖ ≤ ‖B‖ * ‖xs‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (K * ‖x‖) * (R_s * S) :=
            mul_le_mul hAb hxs_le (norm_nonneg _) (mul_nonneg hK0 (norm_nonneg _))
        _ ≤ (K * ε) * (R_s * S) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx_lt.le hK0)
              (mul_nonneg hR_s hS0)
        _ = ε * K * R_s * S := by ring
    calc 2 * |⟪xt, B xs⟫_ℝ|
        ≤ 2 * (‖xt‖ * ‖B xs‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num)
      _ ≤ 2 * ((R_t * S) * (ε * K * R_s * S)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hxt_le hnorm (norm_nonneg _) (mul_nonneg hR_t hS0)) (by norm_num)
      _ = ε * (2 * K * R_t * R_s) * S ^ 2 := by ring
  have he5 : |2 * ⟪x, Bt xs⟫_ℝ| ≤ ε * (2 * K * R_s) * S ^ 2 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hnorm : ‖Bt xs‖ ≤ ε * K * R_s * S := by
      calc ‖Bt xs‖ ≤ ‖Bt‖ * ‖xs‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (K * ‖x‖) * (R_s * S) :=
            mul_le_mul hAt hxs_le (norm_nonneg _) (mul_nonneg hK0 (norm_nonneg _))
        _ ≤ (K * ε) * (R_s * S) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx_lt.le hK0)
              (mul_nonneg hR_s hS0)
        _ = ε * K * R_s * S := by ring
    calc 2 * |⟪x, Bt xs⟫_ℝ|
        ≤ 2 * (‖x‖ * ‖Bt xs‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num)
      _ ≤ 2 * (S * (ε * K * R_s * S)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hx_le hnorm (norm_nonneg _) hS0) (by norm_num)
      _ = ε * (2 * K * R_s) * S ^ 2 := by ring
  have he6 : |2 * ⟪x, (Bv xt) xs⟫_ℝ| ≤ ε * (2 * K * R_t * R_s) * S ^ 2 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hnorm : ‖(Bv xt) xs‖ ≤ K * R_t * R_s * S ^ 2 := by
      calc ‖(Bv xt) xs‖ ≤ ‖Bv xt‖ * ‖xs‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (K * ‖xt‖) * (R_s * S) :=
            mul_le_mul (hAv xt) hxs_le (norm_nonneg _) (mul_nonneg hK0 (norm_nonneg _))
        _ ≤ (K * (R_t * S)) * (R_s * S) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxt_le hK0)
              (mul_nonneg hR_s hS0)
        _ = K * R_t * R_s * S ^ 2 := by ring
    calc 2 * |⟪x, (Bv xt) xs⟫_ℝ|
        ≤ 2 * (‖x‖ * ‖(Bv xt) xs‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num)
      _ ≤ 2 * (ε * (K * R_t * R_s * S ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hx_lt.le hnorm (norm_nonneg _) hε_pos.le) (by norm_num)
      _ = ε * (2 * K * R_t * R_s) * S ^ 2 := by ring
  have he7 : |2 * ⟪B (Gt xs), x⟫_ℝ| ≤ ε * (2 * K * M_Γ * R_s) * S ^ 2 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hGxs : ‖Gt xs‖ ≤ M_Γ * R_s * S := by
      calc ‖Gt xs‖ ≤ ‖Gt‖ * ‖xs‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ M_Γ * (R_s * S) := mul_le_mul hGt_bd hxs_le (norm_nonneg _) hM_Γ
        _ = M_Γ * R_s * S := by ring
    have hnorm : ‖B (Gt xs)‖ ≤ ε * K * M_Γ * R_s * S := by
      calc ‖B (Gt xs)‖ ≤ ‖B‖ * ‖Gt xs‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (K * ‖x‖) * (M_Γ * R_s * S) :=
            mul_le_mul hAb hGxs (norm_nonneg _) (mul_nonneg hK0 (norm_nonneg _))
        _ ≤ (K * ε) * (M_Γ * R_s * S) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx_lt.le hK0)
              (mul_nonneg (mul_nonneg hM_Γ hR_s) hS0)
        _ = ε * K * M_Γ * R_s * S := by ring
    calc 2 * |⟪B (Gt xs), x⟫_ℝ|
        ≤ 2 * (‖B (Gt xs)‖ * ‖x‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num)
      _ ≤ 2 * ((ε * K * M_Γ * R_s * S) * S) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hnorm hx_le (norm_nonneg _)
              (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hε_pos.le hK0) hM_Γ) hR_s) hS0))
            (by norm_num)
      _ = ε * (2 * K * M_Γ * R_s) * S ^ 2 := by ring
  have hE2_nn : 0 ≤ 2 * ‖E‖ ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
  have hS_bound : ε * C_pt * S ^ 2 ≤ ε * (2 * C_pt) * (‖Lx‖ ^ 2 + ‖x‖ ^ 2) := by
    have := mul_le_mul_of_nonneg_left hS_sq (mul_nonneg hε_pos.le hC_pt)
    linarith only [this]
  have h1 := (abs_le.mp he1).1
  have h2 := (abs_le.mp he2).2
  have h3 := (abs_le.mp he3).2
  have h4 := (abs_le.mp he4).1
  have h5 := (abs_le.mp he5).1
  have h6 := (abs_le.mp he6).1
  have h7 := (abs_le.mp he7).2
  rw [hrew]
  have hdist : ε * C_pt * S ^ 2 =
      ε * (6 * R_E) * S ^ 2 + ε * (2 * K * m⁻¹ * R_s) * S ^ 2 + ε * (2 * K * R_s) * S ^ 2 +
      ε * (2 * K * R_t * R_s) * S ^ 2 + ε * (2 * K * R_s) * S ^ 2 +
      ε * (2 * K * R_t * R_s) * S ^ 2 + ε * (2 * K * M_Γ * R_s) * S ^ 2 := by
    dsimp only [C_pt]; ring
  have hsum : 4 * ‖Lx‖ ^ 2 - ε * C_pt * S ^ 2 ≤
      4 * ‖Lx‖ ^ 2 + 6 * ⟪Lx, E⟫_ℝ + 2 * ‖E‖ ^ 2
      - 2 * ⟪(Bv xs) D, x⟫_ℝ - 2 * ⟪Qv xs, x⟫_ℝ
      + 2 * ⟪xt, B xs⟫_ℝ + 2 * ⟪x, Bt xs⟫_ℝ + 2 * ⟪x, (Bv xt) xs⟫_ℝ
      - 2 * ⟪B (Gt xs), x⟫_ℝ := by
    have t2 : -(ε * (2 * K * m⁻¹ * R_s) * S ^ 2) ≤ -(2 * ⟪(Bv xs) D, x⟫_ℝ) := neg_le_neg h2
    have t3 : -(ε * (2 * K * R_s) * S ^ 2) ≤ -(2 * ⟪Qv xs, x⟫_ℝ) := neg_le_neg h3
    have t7 : -(ε * (2 * K * M_Γ * R_s) * S ^ 2) ≤ -(2 * ⟪B (Gt xs), x⟫_ℝ) := neg_le_neg h7
    have hall := add_le_add (add_le_add (add_le_add (add_le_add
      (add_le_add (add_le_add h1 t2) t3) h4) h5) h6) t7
    have hL : 4 * ‖Lx‖ ^ 2 - ε * C_pt * S ^ 2 =
        4 * ‖Lx‖ ^ 2 +
          (-(ε * (6 * R_E) * S ^ 2) + -(ε * (2 * K * m⁻¹ * R_s) * S ^ 2) +
           -(ε * (2 * K * R_s) * S ^ 2) + -(ε * (2 * K * R_t * R_s) * S ^ 2) +
           -(ε * (2 * K * R_s) * S ^ 2) + -(ε * (2 * K * R_t * R_s) * S ^ 2) +
           -(ε * (2 * K * M_Γ * R_s) * S ^ 2)) := by
      rw [hdist]; ring
    have hR : 4 * ‖Lx‖ ^ 2 + 6 * ⟪Lx, E⟫_ℝ + 2 * ‖E‖ ^ 2
        - 2 * ⟪(Bv xs) D, x⟫_ℝ - 2 * ⟪Qv xs, x⟫_ℝ
        + 2 * ⟪xt, B xs⟫_ℝ + 2 * ⟪x, Bt xs⟫_ℝ + 2 * ⟪x, (Bv xt) xs⟫_ℝ
        - 2 * ⟪B (Gt xs), x⟫_ℝ =
        4 * ‖Lx‖ ^ 2 +
          (6 * ⟪Lx, E⟫_ℝ + -(2 * ⟪(Bv xs) D, x⟫_ℝ) + -(2 * ⟪Qv xs, x⟫_ℝ) +
           2 * ⟪xt, B xs⟫_ℝ + 2 * ⟪x, Bt xs⟫_ℝ + 2 * ⟪x, (Bv xt) xs⟫_ℝ +
           -(2 * ⟪B (Gt xs), x⟫_ℝ)) + 2 * ‖E‖ ^ 2 := by ring
    rw [hL, hR]
    linarith only [hall, hE2_nn]
  linarith only [hsum, hS_bound]

/-! ### Main second-derivative lower bound `f''(s) ≥ 4 (μ' δ)² f(s)` -/

/-- Given the uniform operator and nonlinearity constants, constructs an explicit `ε > 0`
such that every small smooth `1`-periodic solution of `AN.ConnectingCylinderEquation` satisfies
`4 (μ' δ)² f(s) ≤ f''(s)` at every slice `s` where `∀ t, ‖ξ (t, s)‖ < ε`. -/
theorem exists_eps_energy_convexity
    {J Γ : ℝ → (V →L[ℝ] V)}
    (hJ_per : ∀ t, J (t + 1) = J t) (hΓ_per : ∀ t, Γ (t + 1) = Γ t)
    (hJ_cd : ContDiff ℝ ⊤ J) (hΓ_cd : ContDiff ℝ ⊤ Γ)
    (hsym : ∀ ξ η : ℝ → V, AN.PeriodicSmooth ξ → AN.PeriodicSmooth η →
      ∫ t in Icc (0 : ℝ) 1, ⟪AN.asymptoticOperator J Γ ξ t, η t⟫_ℝ =
        ∫ t in Icc (0 : ℝ) 1, ⟪ξ t, AN.asymptoticOperator J Γ η t⟫_ℝ)
    (hgap : 0 < AN.asymptoticGap J Γ)
    {A : ℝ → ℝ → V → (V →L[ℝ] V)} {Q : ℝ → ℝ → V → V}
    (hAQ : AN.ConnectingCylinderData A Q)
    {μ' : ℝ} (hμ'0 : 0 < μ') (hμ'1 : μ' < 1) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ ξ : ℝ × ℝ → V, ContDiff ℝ ⊤ ξ → (∀ t s, ξ (t + 1, s) = ξ (t, s)) →
        AN.ConnectingCylinderEquation J Γ A Q ξ →
        ∀ s : ℝ, (∀ t : ℝ, ‖ξ (t, s)‖ < ε) →
          4 * (μ' * AN.asymptoticGap J Γ) ^ 2 * (∫ t in Icc (0 : ℝ) 1, ‖ξ (t, s)‖ ^ 2) ≤
            ∫ t in Icc (0 : ℝ) 1,
              (2 * ‖fderiv ℝ ξ (t, s) (0, 1)‖ ^ 2 +
               2 * ⟪fderiv ℝ (fderiv ℝ ξ) (t, s) (0, 1) (0, 1), ξ (t, s)⟫_ℝ) := by
  obtain ⟨m, hm_pos, hm_bd⟩ := exists_lower_bound_J hJ_per hΓ_per hJ_cd hΓ_cd hsym hgap
  obtain ⟨M_Γ, hM_Γ, hΓ_bd⟩ := exists_bound_of_continuous_periodic hΓ_cd.continuous hΓ_per
  obtain ⟨ε₀, hε₀, K, hK1, hAQ_bd⟩ := exists_uniform_AQ_bounds hAQ
  have hK0 : 0 ≤ K := le_trans zero_le_one hK1
  let δ : ℝ := AN.asymptoticGap J Γ
  have hδ : 0 < δ := hgap
  -- Combined coefficients using `S = ‖L ξ‖ + ‖ξ‖`
  let R_E : ℝ := K * (m⁻¹ + 1)
  let R_s : ℝ := 1 + R_E
  let R_t : ℝ := m⁻¹ + M_Γ
  let C_pt : ℝ :=
    6 * R_E + 2 * K * m⁻¹ * R_s + 2 * K * R_s +
    2 * K * R_t * R_s + 2 * K * R_s + 2 * K * R_t * R_s + 2 * K * M_Γ * R_s
  have hC_pt : 0 ≤ C_pt := by positivity
  let C_tot : ℝ := 2 * C_pt * (1 + δ⁻¹ ^ 2)
  have hC_tot : 0 ≤ C_tot := by positivity
  have hgap_mu : 0 < 1 - μ' ^ 2 := by nlinarith only [hμ'0, hμ'1]
  let ε : ℝ := min (min ε₀ 1) (4 * (1 - μ' ^ 2) / (C_tot + 1))
  have hε_pos : 0 < ε := lt_min (lt_min hε₀ zero_lt_one) (by positivity)
  have hε_le0 : ε ≤ ε₀ := le_trans (min_le_left _ _) (min_le_left _ _)
  have hε_le1 : ε ≤ 1 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hε_C : ε * C_tot ≤ 4 * (1 - μ' ^ 2) := by
    have h1 : ε ≤ 4 * (1 - μ' ^ 2) / (C_tot + 1) := min_le_right _ _
    have h2 : ε * (C_tot + 1) ≤ 4 * (1 - μ' ^ 2) := (le_div_iff₀ (by positivity)).mp h1
    nlinarith only [h2, hε_pos]
  refine ⟨ε, hε_pos, ?_⟩
  intro ξ hξ hper heq s hsmall
  let A₀ : ℝ × V → (V →L[ℝ] V) := fun p => A p.1 0 p.2
  let Q₀ : ℝ × V → V := fun p => Q p.1 0 p.2
  have hA_cd := hAQ.1
  have hA_per := hAQ.2.2.1
  have hA_s := hAQ.2.2.2.2.2.2.2.1
  have hQ_s := hAQ.2.2.2.2.2.2.2.2
  have hA₀_cd : ContDiff ℝ ⊤ A₀ :=
    hA_cd.comp ((contDiff_fst.prod contDiff_const).prod contDiff_snd)
  -- Slice sections `x(t) = ξ(t, s)` and `xs(t) = ∂_s ξ(t, s)`
  let x : ℝ → V := fun t => ξ (t, s)
  let xt : ℝ → V := fun t => fderiv ℝ ξ (t, s) (1, 0)
  let xs : ℝ → V := fun t => fderiv ℝ ξ (t, s) (0, 1)
  let xss : ℝ → V := fun t => fderiv ℝ (fderiv ℝ ξ) (t, s) (0, 1) (0, 1)
  let xst : ℝ → V := fun t => fderiv ℝ (fderiv ℝ ξ) (t, s) (1, 0) (0, 1)
  let D : ℝ → V := fun t => AN.covariantDerivative Γ ξ t s
  let Ds : ℝ → V := fun t => xst t + Γ t (xs t)
  let Lx : ℝ → V := fun t => AN.asymptoticOperator J Γ x t
  let Lxs : ℝ → V := fun t => AN.asymptoticOperator J Γ xs t
  let E : ℝ → V := fun t => A₀ (t, x t) (D t) + Q₀ (t, x t)
  have hx_ps : AN.PeriodicSmooth x :=
    ⟨hξ.comp (contDiff_id.prod contDiff_const), fun t => hper t s⟩
  have hfd_cd : ContDiff ℝ ⊤ (fderiv ℝ ξ) := hξ.fderiv_right (m := ⊤) le_top
  have hxs_ps : AN.PeriodicSmooth xs :=
    ⟨(hfd_cd.clm_apply contDiff_const).comp (contDiff_id.prod contDiff_const),
      fun t => by dsimp only [xs]; rw [fderiv_xi_periodic_t hper]⟩
  have hLx_eq : ∀ t, Lx t = J t (D t) := by
    intro t
    have hd : deriv x t = xt t := (hasDerivAt_xi_t hξ t s).deriv
    simp only [Lx, AN.asymptoticOperator, D, AN.covariantDerivative, x, xt, hd]
  have hLxs_eq : ∀ t, Lxs t = J t (Ds t) := by
    intro t
    have hd : deriv xs t = xst t := (hasDerivAt_fderiv_xi_dir_t hξ (0, 1) t s).deriv
    simp only [Lxs, AN.asymptoticOperator, Ds, xs, xst, hd]
  have hpde : ∀ t, xs t = -(Lx t + E t) := by
    intro t
    have h := heq t s
    rw [hA_s t s, hQ_s t s] at h
    have hLx := hLx_eq t
    dsimp only [xs, E, A₀, Q₀, D]
    rw [hLx]
    exact eq_neg_of_add_eq_zero_left (by simpa only [add_assoc] using h)
  have hpde_s : ∀ t,
      xss t = -(Lxs t + (fderiv ℝ A₀ (t, x t) (0, xs t)) (D t) +
        A₀ (t, x t) (Ds t) + fderiv ℝ Q₀ (t, x t) (0, xs t)) := by
    intro t
    have h := pde_diff_s hAQ hξ heq t s
    have hsym_p := mixed_partial_symm_xi hξ t s
    rw [hsym_p] at h
    have hLxs := hLxs_eq t
    dsimp only [xss, Ds, xs, x, xst, D, A₀, Q₀] at hLxs ⊢
    rw [hLxs]
    exact eq_neg_of_add_eq_zero_left (by simpa only [add_assoc] using h)
  -- Continuity of all integrand terms on `ℝ`:
  have hfd2_cont : Continuous (fderiv ℝ (fderiv ℝ ξ)) :=
    (hfd_cd.fderiv_right (m := 0) le_top).continuous
  have hx_cont : Continuous x := hx_ps.1.continuous
  have hxt_cont : Continuous xt :=
    ((ContinuousLinearMap.apply ℝ V (1, 0)).continuous.comp hfd_cd.continuous).comp
      (continuous_id.prod_mk continuous_const)
  have hxs_cont : Continuous xs := hxs_ps.1.continuous
  have hxss_cont : Continuous xss :=
    ((ContinuousLinearMap.apply ℝ V (0, 1)).continuous.comp
      ((ContinuousLinearMap.apply ℝ (ℝ × ℝ →L[ℝ] V) (0, 1)).continuous.comp hfd2_cont)).comp
      (continuous_id.prod_mk continuous_const)
  have hxst_cont : Continuous xst :=
    ((ContinuousLinearMap.apply ℝ V (0, 1)).continuous.comp
      ((ContinuousLinearMap.apply ℝ (ℝ × ℝ →L[ℝ] V) (1, 0)).continuous.comp hfd2_cont)).comp
      (continuous_id.prod_mk continuous_const)
  have hD_cont : Continuous D := hxt_cont.add (hΓ_cd.continuous.clm_apply hx_cont)
  have hDs_cont : Continuous Ds := hxst_cont.add (hΓ_cd.continuous.clm_apply hxs_cont)
  have hLx_cont : Continuous Lx :=
    Continuous.congr (hJ_cd.continuous.clm_apply hD_cont) (fun t => (hLx_eq t).symm)
  have hLxs_cont : Continuous Lxs :=
    Continuous.congr (hJ_cd.continuous.clm_apply hDs_cont) (fun t => (hLxs_eq t).symm)
  have hB_cont : Continuous fun t => A₀ (t, x t) :=
    hA₀_cd.continuous.comp (continuous_id.prod_mk hx_cont)
  have hA₀_d_cont : Continuous (fderiv ℝ A₀) := (hA₀_cd.fderiv_right (m := 0) le_top).continuous
  -- Integration by parts in `t` for `t ↦ ⟪x t, A₀ (t, x t) (xs t)⟫_ℝ`
  let IBP : ℝ → ℝ := fun t => ⟪x t, A₀ (t, x t) (xs t)⟫_ℝ
  let IBP' : ℝ → ℝ := fun t =>
    ⟪xt t, A₀ (t, x t) (xs t)⟫_ℝ +
    ⟪x t, (fderiv ℝ A₀ (t, x t) (1, 0)) (xs t)⟫_ℝ +
    ⟪x t, (fderiv ℝ A₀ (t, x t) (0, xt t)) (xs t)⟫_ℝ +
    ⟪x t, A₀ (t, x t) (xst t)⟫_ℝ
  have hIBP_d : ∀ t, HasDerivAt IBP (IBP' t) t := by
    intro t
    have hx_d : HasDerivAt x (xt t) t := hasDerivAt_xi_t hξ t s
    have hxs_d : HasDerivAt xs (xst t) t := hasDerivAt_fderiv_xi_dir_t hξ (0, 1) t s
    have hpair_d : HasDerivAt (fun τ => (τ, x τ)) (1, xt t) t :=
      (hasDerivAt_id t).prod hx_d
    have hB_d : HasDerivAt (fun τ => A₀ (τ, x τ)) (fderiv ℝ A₀ (t, x t) (1, xt t)) t := by
      have h := ((hA₀_cd.differentiable le_top (t, x t)).hasFDerivAt).comp_hasDerivAt t hpair_d
      exact h
    have hBxs_d : HasDerivAt (fun τ => A₀ (τ, x τ) (xs τ))
        ((fderiv ℝ A₀ (t, x t) (1, xt t)) (xs t) + A₀ (t, x t) (xst t)) t :=
      hB_d.clm_apply hxs_d
    have hin := hx_d.inner ℝ hBxs_d
    have hsplit : (1, xt t) = ((1 : ℝ), (0 : V)) + ((0 : ℝ), xt t) := by ext <;> simp
    have hlin : fderiv ℝ A₀ (t, x t) (1, xt t) =
        fderiv ℝ A₀ (t, x t) (1, 0) + fderiv ℝ A₀ (t, x t) (0, xt t) := by
      rw [hsplit, map_add]
    convert hin using 1
    dsimp only [IBP']
    rw [hlin, ContinuousLinearMap.add_apply, inner_add_right, inner_add_right]
    ring
  have hIBP'_cont : Continuous IBP' := by
    have h1 : Continuous fun t => ⟪xt t, A₀ (t, x t) (xs t)⟫_ℝ :=
      hxt_cont.inner (hB_cont.clm_apply hxs_cont)
    have h2 : Continuous fun t => ⟪x t, (fderiv ℝ A₀ (t, x t) (1, 0)) (xs t)⟫_ℝ :=
      hx_cont.inner
        (((hA₀_d_cont.comp (continuous_id.prod_mk hx_cont)).clm_apply continuous_const).clm_apply hxs_cont)
    have h3 : Continuous fun t => ⟪x t, (fderiv ℝ A₀ (t, x t) (0, xt t)) (xs t)⟫_ℝ :=
      hx_cont.inner
        (((hA₀_d_cont.comp (continuous_id.prod_mk hx_cont)).clm_apply
          (continuous_const.prod_mk hxt_cont)).clm_apply hxs_cont)
    have h4 : Continuous fun t => ⟪x t, A₀ (t, x t) (xst t)⟫_ℝ :=
      hx_cont.inner (hB_cont.clm_apply hxst_cont)
    exact ((h1.add h2).add h3).add h4
  have hIBP_per : IBP 1 = IBP 0 := by
    have h01 : (0 : ℝ) + 1 = 1 := by ring
    dsimp only [IBP, A₀]
    rw [← h01, hx_ps.2, hxs_ps.2, hA_per]
  have hIBP_zero : ∫ t in Icc (0 : ℝ) 1, IBP' t = 0 :=
    integral_Icc_zero_one_deriv_eq_zero (fun t _ => hIBP_d t) hIBP'_cont.continuousOn hIBP_per
  -- Symmetry identity `∫ ⟪Lxs t, x t⟫ = ∫ ⟪xs t, Lx t⟫`
  have hsym_s : ∫ t in Icc (0 : ℝ) 1, ⟪Lxs t, x t⟫_ℝ = ∫ t in Icc (0 : ℝ) 1, ⟪xs t, Lx t⟫_ℝ :=
    hsym xs x hxs_ps hx_ps
  -- Pointwise lower bound on `2 ‖xs‖² + 2 ⟪xss, x⟫ + 2 (⟪Lxs, x⟫ - ⟪xs, Lx⟫) + 2 IBP'`
  let G : ℝ → ℝ := fun t =>
    (2 * ‖xs t‖ ^ 2 + 2 * ⟪xss t, x t⟫_ℝ) +
    2 * (⟪Lxs t, x t⟫_ℝ - ⟪xs t, Lx t⟫_ℝ) +
    2 * IBP' t
  have hG_int_eq : ∫ t in Icc (0 : ℝ) 1, G t =
      ∫ t in Icc (0 : ℝ) 1, (2 * ‖xs t‖ ^ 2 + 2 * ⟪xss t, x t⟫_ℝ) := by
    have hi1 : IntegrableOn (fun t => 2 * ‖xs t‖ ^ 2 + 2 * ⟪xss t, x t⟫_ℝ) (Icc 0 1) volume :=
      ((continuous_const.mul (hxs_cont.norm.pow 2)).add
        (continuous_const.mul (hxss_cont.inner hx_cont))).continuousOn.integrableOn_Icc
    have hi2 : IntegrableOn (fun t => ⟪Lxs t, x t⟫_ℝ) (Icc 0 1) volume :=
      (hLxs_cont.inner hx_cont).continuousOn.integrableOn_Icc
    have hi3 : IntegrableOn (fun t => ⟪xs t, Lx t⟫_ℝ) (Icc 0 1) volume :=
      (hxs_cont.inner hLx_cont).continuousOn.integrableOn_Icc
    have hi_diff : IntegrableOn (fun t => 2 * (⟪Lxs t, x t⟫_ℝ - ⟪xs t, Lx t⟫_ℝ)) (Icc 0 1) volume :=
      (hi2.sub hi3).const_mul 2
    have hi_12 : IntegrableOn
        (fun t => (2 * ‖xs t‖ ^ 2 + 2 * ⟪xss t, x t⟫_ℝ) + 2 * (⟪Lxs t, x t⟫_ℝ - ⟪xs t, Lx t⟫_ℝ))
        (Icc 0 1) volume := hi1.add hi_diff
    have hi_ibp : IntegrableOn (fun t => 2 * IBP' t) (Icc 0 1) volume :=
      hIBP'_cont.continuousOn.integrableOn_Icc.const_mul 2
    dsimp only [G]
    rw [integral_add hi_12 hi_ibp, integral_add hi1 hi_diff,
      integral_mul_left, integral_mul_left, integral_sub hi2 hi3, hsym_s, sub_self,
      mul_zero, add_zero, hIBP_zero, mul_zero, add_zero]
  -- Now prove the pointwise inequality `4 ‖Lx t‖² - ε * (2 * C_pt) * (‖Lx t‖² + ‖x t‖²) ≤ G t`
  have hG_pt : ∀ t : ℝ,
      4 * ‖Lx t‖ ^ 2 - ε * (2 * C_pt) * (‖Lx t‖ ^ 2 + ‖x t‖ ^ 2) ≤ G t := by
    intro t
    have hx_lt : ‖x t‖ < ε := hsmall t
    have hx_lt0 : ‖x t‖ < ε₀ := lt_of_lt_of_le hx_lt hε_le0
    obtain ⟨hAb, hAt_b, hAv_b, hQb, hQv_b⟩ := hAQ_bd t (x t) hx_lt0
    have hm_D : m * ‖D t‖ ≤ ‖Lx t‖ := by rw [hLx_eq t]; exact hm_bd t (D t)
    have hxt_eq : xt t = D t - Γ t (x t) := by dsimp only [D, AN.covariantDerivative, xt, x]; abel
    have hpt := energy_pointwise_lower_bound
      (B := A₀ (t, x t)) (Bt := fderiv ℝ A₀ (t, x t) (1, 0)) (Gt := Γ t)
      (Bv := fun w => fderiv ℝ A₀ (t, x t) (0, w)) (Qv := fun w => fderiv ℝ Q₀ (t, x t) (0, w))
      (q := Q₀ (t, x t))
      hm_pos hM_Γ hK0 hε_pos hε_le1 hx_lt hm_D hxt_eq (hΓ_bd t)
      hAb hAt_b hAv_b hQb hQv_b (hpde t) (hpde_s t)
    exact hpt
  -- Integrate the pointwise bound over `[0, 1]` and apply the spectral gap inequality
  have hi_Lx : IntegrableOn (fun t => ‖Lx t‖ ^ 2) (Icc 0 1) volume :=
    (hLx_cont.norm.pow 2).continuousOn.integrableOn_Icc
  have hi_x : IntegrableOn (fun t => ‖x t‖ ^ 2) (Icc 0 1) volume :=
    (hx_cont.norm.pow 2).continuousOn.integrableOn_Icc
  have hi_G : IntegrableOn G (Icc 0 1) volume := by
    have h1 : IntegrableOn (fun t => 2 * ‖xs t‖ ^ 2 + 2 * ⟪xss t, x t⟫_ℝ) (Icc 0 1) volume :=
      ((continuous_const.mul (hxs_cont.norm.pow 2)).add
        (continuous_const.mul (hxss_cont.inner hx_cont))).continuousOn.integrableOn_Icc
    have h2 : IntegrableOn (fun t => 2 * (⟪Lxs t, x t⟫_ℝ - ⟪xs t, Lx t⟫_ℝ)) (Icc 0 1) volume :=
      (continuous_const.mul ((hLxs_cont.inner hx_cont).sub (hxs_cont.inner hLx_cont))).continuousOn.integrableOn_Icc
    have h3 : IntegrableOn (fun t => 2 * IBP' t) (Icc 0 1) volume :=
      hIBP'_cont.continuousOn.integrableOn_Icc.const_mul 2
    exact (h1.add h2).add h3
  have hi_4Lx : IntegrableOn (fun t => 4 * ‖Lx t‖ ^ 2) (Icc 0 1) volume := hi_Lx.const_mul 4
  have hi_Lx_x : IntegrableOn (fun t => ‖Lx t‖ ^ 2 + ‖x t‖ ^ 2) (Icc 0 1) volume := hi_Lx.add hi_x
  have hi_err : IntegrableOn (fun t => ε * (2 * C_pt) * (‖Lx t‖ ^ 2 + ‖x t‖ ^ 2)) (Icc 0 1) volume :=
    hi_Lx_x.const_mul (ε * (2 * C_pt))
  have hi_lhs : IntegrableOn (fun t => 4 * ‖Lx t‖ ^ 2 - ε * (2 * C_pt) * (‖Lx t‖ ^ 2 + ‖x t‖ ^ 2))
      (Icc 0 1) volume := hi_4Lx.sub hi_err
  have hmono : ∫ t in Icc (0 : ℝ) 1, (4 * ‖Lx t‖ ^ 2 - ε * (2 * C_pt) * (‖Lx t‖ ^ 2 + ‖x t‖ ^ 2)) ≤
      ∫ t in Icc (0 : ℝ) 1, G t :=
    setIntegral_mono_on hi_lhs hi_G measurableSet_Icc (fun t _ => hG_pt t)
  rw [hG_int_eq, integral_sub hi_4Lx hi_err,
    integral_mul_left, integral_mul_left, integral_add hi_Lx hi_x] at hmono
  -- Apply `δ² ∫ ‖x‖² ≤ ∫ ‖Lx‖²`
  have hgap_x := asymptoticGap_le_L2 hgap hx_ps
  have hx_le_Lx : ∫ t in Icc (0 : ℝ) 1, ‖x t‖ ^ 2 ≤ δ⁻¹ ^ 2 * ∫ t in Icc (0 : ℝ) 1, ‖Lx t‖ ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hgap_x (sq_nonneg δ⁻¹)
    rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hδ.ne', one_pow, one_mul] at h
    exact h
  have hLx_nn : 0 ≤ ∫ t in Icc (0 : ℝ) 1, ‖Lx t‖ ^ 2 :=
    setIntegral_nonneg measurableSet_Icc fun _ _ => sq_nonneg _
  have hcombine : (4 - ε * C_tot) * (∫ t in Icc (0 : ℝ) 1, ‖Lx t‖ ^ 2) ≤
      ∫ t in Icc (0 : ℝ) 1, (2 * ‖xs t‖ ^ 2 + 2 * ⟪xss t, x t⟫_ℝ) := by
    have h1 : (∫ t in Icc (0 : ℝ) 1, ‖Lx t‖ ^ 2) + (∫ t in Icc (0 : ℝ) 1, ‖x t‖ ^ 2) ≤
        (1 + δ⁻¹ ^ 2) * (∫ t in Icc (0 : ℝ) 1, ‖Lx t‖ ^ 2) := by
      linarith only [hx_le_Lx]
    have h2 : ε * (2 * C_pt) * ((∫ t in Icc (0 : ℝ) 1, ‖Lx t‖ ^ 2) + (∫ t in Icc (0 : ℝ) 1, ‖x t‖ ^ 2)) ≤
        ε * C_tot * (∫ t in Icc (0 : ℝ) 1, ‖Lx t‖ ^ 2) := by
      have := mul_le_mul_of_nonneg_left h1 (mul_nonneg hε_pos.le (by positivity : (0 : ℝ) ≤ 2 * C_pt))
      dsimp only [C_tot]
      linarith only [this]
    linarith only [hmono, h2]
  have hcoeff : 4 * μ' ^ 2 ≤ 4 - ε * C_tot := by linarith only [hε_C]
  calc 4 * (μ' * δ) ^ 2 * (∫ t in Icc (0 : ℝ) 1, ‖ξ (t, s)‖ ^ 2)
      = 4 * μ' ^ 2 * (δ ^ 2 * ∫ t in Icc (0 : ℝ) 1, ‖x t‖ ^ 2) := by ring
    _ ≤ 4 * μ' ^ 2 * (∫ t in Icc (0 : ℝ) 1, ‖Lx t‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hgap_x (by positivity)
    _ ≤ (4 - ε * C_tot) * (∫ t in Icc (0 : ℝ) 1, ‖Lx t‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hcoeff hLx_nn
    _ ≤ ∫ t in Icc (0 : ℝ) 1, (2 * ‖xs t‖ ^ 2 + 2 * ⟪xss t, x t⟫_ℝ) := hcombine

end EnergyConvexity

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckCylL2
