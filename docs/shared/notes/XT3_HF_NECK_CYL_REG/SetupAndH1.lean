import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckCylReg.HigherOrderCalculus

/-!
# Cylinder Setup, Perturbed Elliptic `H¹` Estimate, Cutoff Sobolev Wrappers, and `L² → H¹`

Provides:
1. `iter_absorb`: elementary dyadic absorption lemma (no `sSup` or continuity needed).
2. `CylSetup`: bundled fixed analytic constants for `(V, J, Γ, A, Q)` via `J_coercive` and
   `connectingCylinder_uniformBounds`.
3. `perturbed_elliptic_H1`: reusable interior `H¹` elliptic estimate for
   `∂_s w + J ∂_t w + A(t, 0, ξ) ∂_t w = R`.
4. Cutoff wrappers `cylIntL4_cutoff_le`, `cylIntL6_cutoff_le`, `cyl_Linf_cutoff_le` converting
   global `[-1, 1]` inequalities into nested-cylinder inequalities `[-r₁, r₁] ⊂ [-r₂, r₂]`.
5. `bootstrap_H1`: `L²([-1, 1]) → H¹([-7/8, 7/8])`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckCylReg

open MeasureTheory Filter Topology
open ImplicitAtlas.Full
open scoped RealInnerProductSpace

/-! ### Elementary dyadic iteration absorption lemma -/

lemma iter_absorb {R A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (Φ : ℝ → ℝ) (hbd : ∀ ρ, 0 ≤ ρ → ρ < R → Φ ρ ≤ B)
    (hstep : ∀ ρ, 0 ≤ ρ → ρ < R → Φ ρ ≤ A + (1 / 2) * Φ ((R + ρ) / 2))
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρR : ρ < R) :
    Φ ρ ≤ 2 * A := by
  have hind : ∀ n : ℕ, ∀ r, 0 ≤ r → r < R → Φ r ≤ 2 * A * (1 - (1 / 2) ^ n) + (1 / 2) ^ n * B := by
    intro n
    induction n with
    | zero => intro r hr0 hrR; simpa using hbd r hr0 hrR
    | succ n ih =>
      intro r hr0 hrR
      have h1 := hstep r hr0 hrR
      have h2 := ih ((R + r) / 2) (by linarith only [hr0, hrR]) (by linarith only [hrR])
      have hpow : (1 / 2 : ℝ) ^ (n + 1) = (1 / 2) * (1 / 2) ^ n := by ring
      have hcalc : A + (1 / 2) * (2 * A * (1 - (1 / 2) ^ n) + (1 / 2) ^ n * B) =
          2 * A * (1 - (1 / 2) ^ (n + 1)) + (1 / 2) ^ (n + 1) * B := by rw [hpow]; ring
      linarith only [h1, h2, hcalc]
  by_contra hgt
  push_neg at hgt
  have hpos : 0 < Φ ρ - 2 * A := sub_pos.mpr hgt
  have htend : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n * B) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_const B
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨n, hn⟩ := htend (Φ ρ - 2 * A) hpos
  have h1 := hind n ρ hρ0 hρR
  have h2 := hn n le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg (by norm_num) n) hB)] at h2
  have h3 : 0 ≤ (1 / 2 : ℝ) ^ n * (2 * A) := by positivity
  linarith only [h1, h2, h3]

/-! ### Bundled cylinder data and reusable perturbed elliptic `H¹` estimate -/

section SetupAndH1
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Bundled fixed analytic data for a connecting cylinder equation on `V`. -/
structure CylSetup (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (J Γ : ℝ → (V →L[ℝ] V)) (A : ℝ → ℝ → V → (V →L[ℝ] V)) (Q : ℝ → ℝ → V → V) where
  hJper : ∀ t, J (t + 1) = J t
  hΓper : ∀ t, Γ (t + 1) = Γ t
  hJcd : ContDiff ℝ ⊤ J
  hΓcd : ContDiff ℝ ⊤ Γ
  hJskew : ∀ t x y, @inner ℝ _ _ (J t x) y = -@inner ℝ _ _ x (J t y)
  m : ℝ
  hm : 0 < m
  hJcoerc : ∀ t v, m * ‖v‖ ≤ ‖J t v‖
  MJ_iter : ℕ → ℝ
  MΓ_iter : ℕ → ℝ
  hMJ_nn : ∀ k, 0 ≤ MJ_iter k
  hMΓ_nn : ∀ k, 0 ≤ MΓ_iter k
  hMJ : ∀ k t, ‖iteratedDeriv k J t‖ ≤ MJ_iter k
  hMΓ : ∀ k t, ‖iteratedDeriv k Γ t‖ ≤ MΓ_iter k
  hAQ : AN.ConnectingCylinderData A Q
  ub : ConnectingCylinderUniformBounds A Q
  C_cut : ℝ
  hC_cut_pos : 0 < C_cut
  hC_cut : ∀ {r₁ r₂ : ℝ}, r₁ < r₂ → ∀ s : ℝ, |deriv (cylCutoff r₁ r₂) s| ≤ C_cut / (r₂ - r₁)

def CylSetup.A₀ {J Γ A Q} (_ : CylSetup V J Γ A Q) : ℝ × V → (V →L[ℝ] V) := fun p => A p.1 0 p.2
def CylSetup.Q₀ {J Γ A Q} (_ : CylSetup V J Γ A Q) : ℝ × V → V := fun p => Q p.1 0 p.2

lemma CylSetup.A₀_contDiff {J Γ A Q} (S : CylSetup V J Γ A Q) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) S.A₀ :=
  contDiff_top_to_infty (S.hAQ.1.comp ((contDiff_fst.prod contDiff_const).prod contDiff_snd))

lemma CylSetup.Q₀_contDiff {J Γ A Q} (S : CylSetup V J Γ A Q) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) S.Q₀ :=
  contDiff_top_to_infty (S.hAQ.2.1.comp ((contDiff_fst.prod contDiff_const).prod contDiff_snd))

lemma iterDeriv_periodic_of_top {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    (hf : ContDiff ℝ ⊤ f) (hper : ∀ t, f (t + 1) = f t) :
    ∀ k t, iteratedDeriv k f (t + 1) = iteratedDeriv k f t := by
  intro k
  induction k with
  | zero => simpa using hper
  | succ k ih =>
    intro t
    rw [iteratedDeriv_succ]
    have hcd_k : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (iteratedDeriv k f) :=
      contDiff_iteratedDeriv_infty (contDiff_top_to_infty hf) k
    exact periodic_deriv (fun τ => hcd_k.differentiable
      (by decide : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)) τ) ih t

lemma iterDeriv_continuous_of_top {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    (hf : ContDiff ℝ ⊤ f) (k : ℕ) : Continuous (iteratedDeriv k f) :=
  (contDiff_iteratedDeriv_infty (contDiff_top_to_infty hf) k).continuous

lemma build_cylSetup {J Γ : ℝ → (V →L[ℝ] V)} {A : ℝ → ℝ → V → (V →L[ℝ] V)} {Q : ℝ → ℝ → V → V}
    (hJper : ∀ t, J (t + 1) = J t) (hΓper : ∀ t, Γ (t + 1) = Γ t)
    (hJcd : ContDiff ℝ ⊤ J) (hΓcd : ContDiff ℝ ⊤ Γ)
    (hsym : ∀ ξ η : ℝ → V, AN.PeriodicSmooth ξ → AN.PeriodicSmooth η →
      ∫ t in Set.Icc 0 1, @inner ℝ _ _ (AN.asymptoticOperator J Γ ξ t) (η t) =
        ∫ t in Set.Icc 0 1, @inner ℝ _ _ (ξ t) (AN.asymptoticOperator J Γ η t))
    (hgap : 0 < AN.asymptoticGap J Γ)
    (hAQ : AN.ConnectingCylinderData A Q) :
    Nonempty (CylSetup V J Γ A Q) := by
  obtain ⟨m, hm, hJcoerc⟩ := J_coercive hJper hΓper hJcd hΓcd hsym hgap
  obtain ⟨ub⟩ := connectingCylinder_uniformBounds hAQ
  obtain ⟨C_cut, hC_cut_pos, hC_cut⟩ := exists_cylCutoff_deriv_const
  have hJ_bd : ∀ k, ∃ M : ℝ, 0 ≤ M ∧ ∀ t, ‖iteratedDeriv k J t‖ ≤ M :=
    fun k => periodic_bounded_of_continuous (iterDeriv_continuous_of_top hJcd k)
      (iterDeriv_periodic_of_top hJcd hJper k)
  have hΓ_bd : ∀ k, ∃ M : ℝ, 0 ≤ M ∧ ∀ t, ‖iteratedDeriv k Γ t‖ ≤ M :=
    fun k => periodic_bounded_of_continuous (iterDeriv_continuous_of_top hΓcd k)
      (iterDeriv_periodic_of_top hΓcd hΓper k)
  choose MJ_iter hMJ_nn hMJ using hJ_bd
  choose MΓ_iter hMΓ_nn hMΓ using hΓ_bd
  exact ⟨{
    hJper := hJper, hΓper := hΓper, hJcd := hJcd, hΓcd := hΓcd
    hJskew := J_skew hJper hΓper hJcd hΓcd hsym
    m := m, hm := hm, hJcoerc := hJcoerc
    MJ_iter := MJ_iter, MΓ_iter := MΓ_iter, hMJ_nn := hMJ_nn, hMΓ_nn := hMΓ_nn
    hMJ := hMJ, hMΓ := hMΓ, hAQ := hAQ, ub := ub
    C_cut := C_cut, hC_cut_pos := hC_cut_pos, hC_cut := hC_cut
  }⟩

def cylIntL4 (r : ℝ) (u : ℝ × ℝ → V) : ℝ :=
  ∫ s in Set.Icc (-r) r, ∫ t in Set.Icc (0 : ℝ) 1, ‖u (t, s)‖ ^ 4

def cylIntL6 (r : ℝ) (u : ℝ × ℝ → V) : ℝ :=
  ∫ s in Set.Icc (-r) r, ∫ t in Set.Icc (0 : ℝ) 1, ‖u (t, s)‖ ^ 6

omit [InnerProductSpace ℝ V] in
lemma cylIntL4_nonneg (r : ℝ) (u : ℝ × ℝ → V) : 0 ≤ cylIntL4 r u :=
  integral_nonneg fun _ => integral_nonneg fun _ => by positivity

omit [InnerProductSpace ℝ V] in
lemma cylIntL6_nonneg (r : ℝ) (u : ℝ × ℝ → V) : 0 ≤ cylIntL6 r u :=
  integral_nonneg fun _ => integral_nonneg fun _ => by positivity

omit [InnerProductSpace ℝ V] in
lemma cylIntL4_eq_interval {r : ℝ} (hr : 0 ≤ r) (u : ℝ × ℝ → V) :
    cylIntL4 r u = ∫ s in (-r)..r, ∫ t in (0 : ℝ)..1, ‖u (t, s)‖ ^ 4 := by
  unfold cylIntL4
  rw [integral_Icc_eq_interval (by linarith only [hr])]
  exact intervalIntegral.integral_congr fun s _ => integral_Icc_eq_interval zero_le_one _

omit [InnerProductSpace ℝ V] in
lemma cylIntL6_eq_interval {r : ℝ} (hr : 0 ≤ r) (u : ℝ × ℝ → V) :
    cylIntL6 r u = ∫ s in (-r)..r, ∫ t in (0 : ℝ)..1, ‖u (t, s)‖ ^ 6 := by
  unfold cylIntL6
  rw [integral_Icc_eq_interval (by linarith only [hr])]
  exact intervalIntegral.integral_congr fun s _ => integral_Icc_eq_interval zero_le_one _

omit [InnerProductSpace ℝ V] in
lemma cylIntSq_le_of_pointwise {r : ℝ} (hr : 0 ≤ r) {u : ℝ × ℝ → V} {g : ℝ × ℝ → ℝ}
    (hu : Continuous u) (hg : Continuous g)
    (hpt : ∀ t s, |s| ≤ r → ‖u (t, s)‖ ^ 2 ≤ g (t, s)) :
    cylIntSq r u ≤ ∫ s in (-r)..r, ∫ t in (0 : ℝ)..1, g (t, s) := by
  rw [cylIntSq_eq_interval hr]
  refine intervalIntegral.integral_mono_on (by linarith only [hr])
    ((continuous_param_integral (hu.norm.pow 2)).intervalIntegrable _ _)
    ((continuous_param_integral hg).intervalIntegrable _ _) fun s hs => ?_
  refine intervalIntegral.integral_mono_on zero_le_one
    (((hu.norm.pow 2).comp (continuous_id.prod_mk continuous_const)).intervalIntegrable 0 1)
    ((hg.comp (continuous_id.prod_mk continuous_const)).intervalIntegrable 0 1) fun t _ =>
    hpt t s (abs_le.mpr hs)

lemma cylIntSq_cutoff_le {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (h12 : r₁ < r₂) (hr₂ : r₂ ≤ 1)
    {w : ℝ × ℝ → V} (hw : Continuous w) :
    cylL2Sq (fun p => cylCutoff r₁ r₂ p.2 • w p) ≤ cylIntSq r₂ w := by
  unfold cylL2Sq
  rw [cylIntSq_eq_interval zero_le_one, cylIntSq_eq_interval (by linarith only [hr₁, h12])]
  let F : ℝ → ℝ := fun s => ∫ t in (0 : ℝ)..1, ‖cylCutoff r₁ r₂ s • w (t, s)‖ ^ 2
  have hF_cont : Continuous F :=
    continuous_param_integral ((((cylCutoff_contDiff r₁ r₂).continuous.comp continuous_snd).smul hw).norm.pow 2)
  have hF_zero : ∀ s, r₂ ≤ |s| → F s = 0 := fun s hs => by
    simp only [F, cylCutoff_eq_zero h12 hs, zero_smul, norm_zero, zero_pow two_ne_zero,
      intervalIntegral.integral_zero]
  have hsplit : ∫ s in (-1 : ℝ)..1, F s =
      (∫ s in (-1 : ℝ)..(-r₂), F s) + (∫ s in (-r₂)..r₂, F s) + (∫ s in r₂..1, F s) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hF_cont.intervalIntegrable _ _)
        (hF_cont.intervalIntegrable _ _),
      intervalIntegral.integral_add_adjacent_intervals (hF_cont.intervalIntegrable _ _)
        (hF_cont.intervalIntegrable _ _)]
  have hleft : ∫ s in (-1 : ℝ)..(-r₂), F s = 0 := by
    rw [← intervalIntegral.integral_zero (a := (-1 : ℝ)) (b := -r₂)]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le (by linarith only [hr₂])] at hs
    exact hF_zero s (by rw [abs_of_nonpos (by linarith only [hs.2, hr₁, h12])]; linarith only [hs.2])
  have hright : ∫ s in r₂..1, F s = 0 := by
    rw [← intervalIntegral.integral_zero (a := r₂) (b := (1 : ℝ))]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le hr₂] at hs
    exact hF_zero s (by rw [abs_of_nonneg (by linarith only [hs.1, hr₁, h12])]; exact hs.1)
  change ∫ s in (-1 : ℝ)..1, F s ≤ _
  rw [hsplit, hleft, hright, zero_add, add_zero]
  refine intervalIntegral.integral_mono_on (by linarith only [hr₁, h12])
    (hF_cont.intervalIntegrable _ _) ((continuous_param_integral (hw.norm.pow 2)).intervalIntegrable _ _)
    fun s _ => intervalIntegral.integral_mono_on zero_le_one
      (((((cylCutoff_contDiff r₁ r₂).continuous.comp continuous_snd).smul hw).norm.pow 2).comp
        (continuous_id.prod_mk continuous_const) |>.intervalIntegrable 0 1)
      (((hw.norm.pow 2).comp (continuous_id.prod_mk continuous_const)).intervalIntegrable 0 1) fun t _ => ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (cylCutoff_nonneg r₁ r₂ s), mul_pow]
  have hc1 : cylCutoff r₁ r₂ s ^ 2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (cylCutoff_nonneg r₁ r₂ s) (cylCutoff_le_one r₁ r₂ s) 2
  have := mul_le_mul_of_nonneg_right hc1 (sq_nonneg ‖w (t, s)‖)
  linarith only [this]

lemma cylIntSq_deriv_cutoff_le {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (h12 : r₁ < r₂) (hr₂ : r₂ ≤ 1)
    {C : ℝ} (_hCnn : 0 ≤ C) (hC : ∀ s, |deriv (cylCutoff r₁ r₂) s| ≤ C / (r₂ - r₁))
    {w : ℝ × ℝ → V} (hw : Continuous w) :
    cylL2Sq (fun p => deriv (cylCutoff r₁ r₂) p.2 • w p) ≤ (C / (r₂ - r₁)) ^ 2 * cylIntSq r₂ w := by
  have hχ_cd := cylCutoff_contDiff r₁ r₂
  have hdχ_cont : Continuous (deriv (cylCutoff r₁ r₂)) :=
    (hχ_cd.of_le (by decide : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))).continuous_deriv le_rfl
  unfold cylL2Sq
  rw [cylIntSq_eq_interval zero_le_one, cylIntSq_eq_interval (by linarith only [hr₁, h12])]
  let F : ℝ → ℝ := fun s => ∫ t in (0 : ℝ)..1, ‖deriv (cylCutoff r₁ r₂) s • w (t, s)‖ ^ 2
  have hF_cont : Continuous F :=
    continuous_param_integral (((hdχ_cont.comp continuous_snd).smul hw).norm.pow 2)
  have hdχ_zero : ∀ s, r₂ < |s| → deriv (cylCutoff r₁ r₂) s = 0 := fun s hs => by
    have hopen : IsOpen {x : ℝ | r₂ < |x|} := isOpen_lt continuous_const continuous_abs
    have hev : cylCutoff r₁ r₂ =ᶠ[𝓝 s] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem (hopen.mem_nhds hs) fun x hx => cylCutoff_eq_zero h12 (le_of_lt hx)
    rw [hev.deriv_eq, deriv_const]
  have hsplit : ∫ s in (-1 : ℝ)..1, F s =
      (∫ s in (-1 : ℝ)..(-r₂), F s) + (∫ s in (-r₂)..r₂, F s) + (∫ s in r₂..1, F s) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hF_cont.intervalIntegrable _ _)
        (hF_cont.intervalIntegrable _ _),
      intervalIntegral.integral_add_adjacent_intervals (hF_cont.intervalIntegrable _ _)
        (hF_cont.intervalIntegrable _ _)]
  have hleft : ∫ s in (-1 : ℝ)..(-r₂), F s = 0 := by
    rw [← intervalIntegral.integral_zero (a := (-1 : ℝ)) (b := -r₂)]
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ s ∂volume, s ≠ -r₂ := ae_iff.mpr (by simp)
    filter_upwards [hne] with s hsne hs
    rw [Set.uIoc_of_le (by linarith only [hr₂])] at hs
    have hlt : r₂ < |s| := by
      have : s < -r₂ := lt_of_le_of_ne hs.2 hsne
      rw [abs_of_neg (by linarith only [this, hr₁, h12])]; linarith only [this]
    simp only [F, hdχ_zero s hlt, zero_smul, norm_zero, zero_pow two_ne_zero, intervalIntegral.integral_zero]
  have hright : ∫ s in r₂..1, F s = 0 := by
    rw [← intervalIntegral.integral_zero (a := r₂) (b := (1 : ℝ))]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with s hs
    rw [Set.uIoc_of_le hr₂] at hs
    have hlt : r₂ < |s| := by
      rw [abs_of_pos (by linarith only [hs.1, hr₁, h12])]; exact hs.1
    simp only [F, hdχ_zero s hlt, zero_smul, norm_zero, zero_pow two_ne_zero, intervalIntegral.integral_zero]
  change ∫ s in (-1 : ℝ)..1, F s ≤ _
  rw [hsplit, hleft, hright, zero_add, add_zero, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on (by linarith only [hr₁, h12])
    (hF_cont.intervalIntegrable _ _)
    ((continuous_const.mul (continuous_param_integral (hw.norm.pow 2))).intervalIntegrable _ _) fun s _ => ?_
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on zero_le_one
    ((((hdχ_cont.comp continuous_snd).smul hw).norm.pow 2).comp
      (continuous_id.prod_mk continuous_const) |>.intervalIntegrable 0 1)
    ((continuous_const.mul ((hw.norm.pow 2).comp (continuous_id.prod_mk continuous_const))).intervalIntegrable 0 1)
    fun t _ => ?_
  rw [norm_smul, Real.norm_eq_abs, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hC s) 2) (sq_nonneg _)

lemma cylIntSq_ds_cutoff_le {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (h12 : r₁ < r₂) (hr₂ : r₂ ≤ 1)
    {C : ℝ} (hCnn : 0 ≤ C) (hC : ∀ s, |deriv (cylCutoff r₁ r₂) s| ≤ C / (r₂ - r₁))
    {w : ℝ × ℝ → V} (hw : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) w) :
    cylL2Sq (ds (fun p => cylCutoff r₁ r₂ p.2 • w p)) ≤
      2 * (C / (r₂ - r₁)) ^ 2 * cylIntSq r₂ w + 2 * cylIntSq r₂ (ds w) := by
  have hχ_cd := cylCutoff_contDiff r₁ r₂
  have hdχ_cont : Continuous (deriv (cylCutoff r₁ r₂)) :=
    (hχ_cd.of_le (by decide : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))).continuous_deriv le_rfl
  have hds_cd := contDiff_ds hw
  have h1_cont : Continuous (fun p : ℝ × ℝ => ‖deriv (cylCutoff r₁ r₂) p.2 • w p‖ ^ 2) :=
    ((hdχ_cont.comp continuous_snd).smul hw.continuous).norm.pow 2
  have h2_cont : Continuous (fun p : ℝ × ℝ => ‖cylCutoff r₁ r₂ p.2 • ds w p‖ ^ 2) :=
    ((hχ_cd.continuous.comp continuous_snd).smul hds_cd.continuous).norm.pow 2
  have hpt : ∀ t s, |s| ≤ 1 →
      ‖ds (fun p => cylCutoff r₁ r₂ p.2 • w p) (t, s)‖ ^ 2 ≤
        2 * ‖deriv (cylCutoff r₁ r₂) s • w (t, s)‖ ^ 2 + 2 * ‖cylCutoff r₁ r₂ s • ds w (t, s)‖ ^ 2 := by
    intro t s _
    rw [ds_smul_s hχ_cd hw (t, s)]
    have htri := norm_add_le (deriv (cylCutoff r₁ r₂) s • w (t, s)) (cylCutoff r₁ r₂ s • ds w (t, s))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖deriv (cylCutoff r₁ r₂) s • w (t, s)‖ - ‖cylCutoff r₁ r₂ s • ds w (t, s)‖), hsq]
  have hu_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p => cylCutoff r₁ r₂ p.2 • w p) :=
    (hχ_cd.comp contDiff_snd).smul hw
  have hle := cylIntSq_le_of_pointwise zero_le_one (contDiff_ds hu_cd).continuous
    ((continuous_const.mul h1_cont).add (continuous_const.mul h2_cont)) hpt
  have hsplit : (∫ s in (-1 : ℝ)..1, ∫ t in (0 : ℝ)..1,
        (2 * ‖deriv (cylCutoff r₁ r₂) s • w (t, s)‖ ^ 2 + 2 * ‖cylCutoff r₁ r₂ s • ds w (t, s)‖ ^ 2)) =
      2 * cylL2Sq (fun p => deriv (cylCutoff r₁ r₂) p.2 • w p) +
      2 * cylL2Sq (fun p => cylCutoff r₁ r₂ p.2 • ds w p) := by
    unfold cylL2Sq
    rw [cylIntSq_eq_interval zero_le_one, cylIntSq_eq_interval zero_le_one]
    have ho1 : IntervalIntegrable (fun s => 2 * ∫ t in (0 : ℝ)..1, ‖deriv (cylCutoff r₁ r₂) s • w (t, s)‖ ^ 2) volume (-1) 1 :=
      (continuous_const.mul (continuous_param_integral h1_cont)).intervalIntegrable (-1) 1
    have ho2 : IntervalIntegrable (fun s => 2 * ∫ t in (0 : ℝ)..1, ‖cylCutoff r₁ r₂ s • ds w (t, s)‖ ^ 2) volume (-1) 1 :=
      (continuous_const.mul (continuous_param_integral h2_cont)).intervalIntegrable (-1) 1
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add ho1 ho2]
    refine intervalIntegral.integral_congr fun s _ => ?_
    have hi1 : IntervalIntegrable (fun t => 2 * ‖deriv (cylCutoff r₁ r₂) s • w (t, s)‖ ^ 2) volume 0 1 :=
      (continuous_const.mul (h1_cont.comp (continuous_id.prod_mk continuous_const))).intervalIntegrable 0 1
    have hi2 : IntervalIntegrable (fun t => 2 * ‖cylCutoff r₁ r₂ s • ds w (t, s)‖ ^ 2) volume 0 1 :=
      (continuous_const.mul (h2_cont.comp (continuous_id.prod_mk continuous_const))).intervalIntegrable 0 1
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add hi1 hi2]
  have hb1 := cylIntSq_deriv_cutoff_le hr₁ h12 hr₂ hCnn hC hw.continuous
  have hb2 := cylIntSq_cutoff_le hr₁ h12 hr₂ hds_cd.continuous
  linarith only [hle, hsplit, hb1, hb2]

lemma cylIntSq_dt_cutoff_le {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (h12 : r₁ < r₂) (hr₂ : r₂ ≤ 1)
    {w : ℝ × ℝ → V} (hw : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) w) :
    cylL2Sq (dt (fun p => cylCutoff r₁ r₂ p.2 • w p)) ≤ cylIntSq r₂ (dt w) := by
  have heq : dt (fun p => cylCutoff r₁ r₂ p.2 • w p) = fun p => cylCutoff r₁ r₂ p.2 • dt w p :=
    funext fun p => dt_smul_s (cylCutoff_contDiff r₁ r₂) hw p
  rw [heq]
  exact cylIntSq_cutoff_le hr₁ h12 hr₂ (contDiff_dt hw).continuous

lemma cylIntSq_le_cutoff_on_inner {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (h12 : r₁ < r₂) (hr₂ : r₂ ≤ 1)
    {w : ℝ × ℝ → V} (hw : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) w) :
    cylIntSq r₁ (dt w) ≤ cylL2Sq (dt (fun p => cylCutoff r₁ r₂ p.2 • w p)) ∧
    cylIntSq r₁ (ds w) ≤ cylL2Sq (ds (fun p => cylCutoff r₁ r₂ p.2 • w p)) := by
  have hχ_cd := cylCutoff_contDiff r₁ r₂
  have hu_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p => cylCutoff r₁ r₂ p.2 • w p) :=
    (hχ_cd.comp contDiff_snd).smul hw
  have hdχ_zero : ∀ s, |s| < r₁ → deriv (cylCutoff r₁ r₂) s = 0 := fun s hs => by
    have hopen : IsOpen {x : ℝ | |x| < r₁} := isOpen_lt continuous_abs continuous_const
    have hev : cylCutoff r₁ r₂ =ᶠ[𝓝 s] fun _ => (1 : ℝ) :=
      Filter.eventually_of_mem (hopen.mem_nhds hs) fun x hx => cylCutoff_eq_one h12 (le_of_lt hx)
    rw [hev.deriv_eq, deriv_const]
  constructor
  · have h1 := cylIntSq_mono (r₁ := r₁) (r₂ := 1) hr₁ (by linarith only [h12, hr₂]) (contDiff_dt hu_cd).continuous
    refine (le_of_eq ?_).trans h1
    rw [cylIntSq_eq_interval hr₁, cylIntSq_eq_interval hr₁]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le (by linarith only [hr₁])] at hs
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [dt_smul_s hχ_cd hw (t, s), cylCutoff_eq_one h12 (abs_le.mpr hs), one_smul]
  · have h1 := cylIntSq_mono (r₁ := r₁) (r₂ := 1) hr₁ (by linarith only [h12, hr₂]) (contDiff_ds hu_cd).continuous
    refine (le_of_eq ?_).trans h1
    rw [cylIntSq_eq_interval hr₁, cylIntSq_eq_interval hr₁]
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ s ∂volume, s ≠ -r₁ ∧ s ≠ r₁ :=
      (ae_iff.mpr (by simp)).and (ae_iff.mpr (by simp))
    filter_upwards [hne] with s ⟨_, hne2⟩ hs
    rw [Set.uIoc_of_le (by linarith only [hr₁])] at hs
    have hlt : |s| < r₁ := abs_lt.mpr ⟨hs.1, lt_of_le_of_ne hs.2 hne2⟩
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [ds_smul_s hχ_cd hw (t, s), hdχ_zero s hlt, zero_smul, zero_add,
      cylCutoff_eq_one h12 (le_of_lt hlt), one_smul]

/-! ### Nested-cylinder cutoff wrappers for `L⁴`, `L⁶`, and `L∞` -/

lemma cylIntL4_cutoff_le {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (h12 : r₁ < r₂) (hr₂ : r₂ ≤ 1)
    {C : ℝ} (hCnn : 0 ≤ C) (hC : ∀ s, |deriv (cylCutoff r₁ r₂) s| ≤ C / (r₂ - r₁))
    {w : ℝ × ℝ → V} (hw : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) w)
    (hper : ∀ t s, w (t + 1, s) = w (t, s)) :
    cylIntL4 r₁ w ≤
      4 * cylIntSq r₂ w *
        ((1 + 2 * (C / (r₂ - r₁)) ^ 2) * cylIntSq r₂ w + cylIntSq r₂ (dt w) + 2 * cylIntSq r₂ (ds w)) := by
  let u : ℝ × ℝ → V := fun p => cylCutoff r₁ r₂ p.2 • w p
  have hu : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u := ((cylCutoff_contDiff r₁ r₂).comp contDiff_snd).smul hw
  have hu_per : ∀ t s, u (t + 1, s) = u (t, s) := fun t s => by simp only [u, hper t s]
  have hu_bdry : ∀ t, u (t, -1) = 0 := fun t => by
    simp only [u, cylCutoff_eq_zero h12 (by rw [abs_neg, abs_one]; exact hr₂), zero_smul]
  have hinner : cylIntL4 r₁ w ≤ cylL4Pow4 u := by
    have hmono : cylIntL4 r₁ u ≤ cylL4Pow4 u := by
      unfold cylIntL4 cylL4Pow4
      refine MeasureTheory.setIntegral_mono_set ?_ (Filter.Eventually.of_forall fun _ =>
        integral_nonneg fun _ => by positivity)
        (Filter.Eventually.of_forall (Set.Icc_subset_Icc (by linarith only [h12, hr₂]) (by linarith only [h12, hr₂])))
      have heq : (fun s => ∫ t in Set.Icc (0 : ℝ) 1, ‖u (t, s)‖ ^ 4) =
          fun s => ∫ t in (0 : ℝ)..1, ‖u (t, s)‖ ^ 4 := funext fun s => integral_Icc_eq_interval zero_le_one _
      rw [heq]; exact (continuous_param_integral (hu.continuous.norm.pow 4)).integrableOn_Icc
    refine (le_of_eq ?_).trans hmono
    rw [cylIntL4_eq_interval hr₁, cylIntL4_eq_interval hr₁]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le (by linarith only [hr₁])] at hs
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [u, cylCutoff_eq_one h12 (abs_le.mpr hs), one_smul]
  have hlad := ladyzhenskaya_H1_L4 hu hu_per hu_bdry
  have h0 := cylIntSq_cutoff_le hr₁ h12 hr₂ hw.continuous
  have hdt := cylIntSq_dt_cutoff_le hr₁ h12 hr₂ hw
  have hds := cylIntSq_ds_cutoff_le hr₁ h12 hr₂ hCnn hC hw
  have hsum : cylL2Sq u + cylL2Sq (dt u) + cylL2Sq (ds u) ≤
      (1 + 2 * (C / (r₂ - r₁)) ^ 2) * cylIntSq r₂ w + cylIntSq r₂ (dt w) + 2 * cylIntSq r₂ (ds w) := by
    linarith only [h0, hdt, hds]
  have hmul : 4 * cylL2Sq u * (cylL2Sq u + cylL2Sq (dt u) + cylL2Sq (ds u)) ≤
      4 * cylIntSq r₂ w *
        ((1 + 2 * (C / (r₂ - r₁)) ^ 2) * cylIntSq r₂ w + cylIntSq r₂ (dt w) + 2 * cylIntSq r₂ (ds w)) :=
    mul_le_mul (mul_le_mul_of_nonneg_left h0 (by norm_num)) hsum
      (add_nonneg (add_nonneg (cylIntSq_nonneg 1 u) (cylIntSq_nonneg 1 (dt u))) (cylIntSq_nonneg 1 (ds u)))
      (mul_nonneg (by norm_num) (cylIntSq_nonneg r₂ w))
  exact (hinner.trans hlad).trans hmul

lemma cylIntL6_cutoff_le {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (h12 : r₁ < r₂) (hr₂ : r₂ ≤ 1)
    {C : ℝ} (hCnn : 0 ≤ C) (hC : ∀ s, |deriv (cylCutoff r₁ r₂) s| ≤ C / (r₂ - r₁))
    {w : ℝ × ℝ → V} (hw : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) w)
    (hper : ∀ t s, w (t + 1, s) = w (t, s)) :
    cylIntL6 r₁ w ≤
      80 * ((1 + 2 * (C / (r₂ - r₁)) ^ 2) * cylIntSq r₂ w + cylIntSq r₂ (dt w) + 2 * cylIntSq r₂ (ds w)) ^ 3 := by
  let u : ℝ × ℝ → V := fun p => cylCutoff r₁ r₂ p.2 • w p
  have hu : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u := ((cylCutoff_contDiff r₁ r₂).comp contDiff_snd).smul hw
  have hu_per : ∀ t s, u (t + 1, s) = u (t, s) := fun t s => by simp only [u, hper t s]
  have hu_bdry : ∀ t, u (t, -1) = 0 := fun t => by
    simp only [u, cylCutoff_eq_zero h12 (by rw [abs_neg, abs_one]; exact hr₂), zero_smul]
  have hinner : cylIntL6 r₁ w ≤ cylL6Pow6 u := by
    have hmono : cylIntL6 r₁ u ≤ cylL6Pow6 u := by
      unfold cylIntL6 cylL6Pow6
      refine MeasureTheory.setIntegral_mono_set ?_ (Filter.Eventually.of_forall fun _ =>
        integral_nonneg fun _ => by positivity)
        (Filter.Eventually.of_forall (Set.Icc_subset_Icc (by linarith only [h12, hr₂]) (by linarith only [h12, hr₂])))
      have heq : (fun s => ∫ t in Set.Icc (0 : ℝ) 1, ‖u (t, s)‖ ^ 6) =
          fun s => ∫ t in (0 : ℝ)..1, ‖u (t, s)‖ ^ 6 := funext fun s => integral_Icc_eq_interval zero_le_one _
      rw [heq]; exact (continuous_param_integral (hu.continuous.norm.pow 6)).integrableOn_Icc
    refine (le_of_eq ?_).trans hmono
    rw [cylIntL6_eq_interval hr₁, cylIntL6_eq_interval hr₁]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le (by linarith only [hr₁])] at hs
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [u, cylCutoff_eq_one h12 (abs_le.mpr hs), one_smul]
  have hsob := sobolev_H1_L6 hu hu_per hu_bdry
  have h0 := cylIntSq_cutoff_le hr₁ h12 hr₂ hw.continuous
  have hdt := cylIntSq_dt_cutoff_le hr₁ h12 hr₂ hw
  have hds := cylIntSq_ds_cutoff_le hr₁ h12 hr₂ hCnn hC hw
  have hsum : cylL2Sq u + cylL2Sq (dt u) + cylL2Sq (ds u) ≤
      (1 + 2 * (C / (r₂ - r₁)) ^ 2) * cylIntSq r₂ w + cylIntSq r₂ (dt w) + 2 * cylIntSq r₂ (ds w) := by
    linarith only [h0, hdt, hds]
  refine (hinner.trans hsob).trans ?_
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (add_nonneg (add_nonneg (cylIntSq_nonneg 1 u) (cylIntSq_nonneg 1 (dt u)))
      (cylIntSq_nonneg 1 (ds u))) hsum 3) (by norm_num)

lemma cyl_Linf_cutoff_le {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (h12 : r₁ < r₂) (hr₂ : r₂ ≤ 1)
    {C : ℝ} (hCnn : 0 ≤ C) (hC : ∀ s, |deriv (cylCutoff r₁ r₂) s| ≤ C / (r₂ - r₁))
    {w : ℝ × ℝ → V} (hw : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) w)
    (hper : ∀ t s, w (t + 1, s) = w (t, s))
    {t s : ℝ} (hs : |s| ≤ r₁) :
    ‖w (t, s)‖ ^ 2 ≤
      4 * (1 + (C / (r₂ - r₁)) ^ 2) *
        (cylIntSq r₂ w + cylIntSq r₂ (dt w) + cylIntSq r₂ (ds w) + cylIntSq r₂ (ds (dt w))) := by
  let u : ℝ × ℝ → V := fun p => cylCutoff r₁ r₂ p.2 • w p
  have hu : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u := ((cylCutoff_contDiff r₁ r₂).comp contDiff_snd).smul hw
  have hu_per : ∀ t' s', u (t' + 1, s') = u (t', s') := fun t' s' => by simp only [u, hper t' s']
  have hu_bdry : ∀ t', u (t', -1) = 0 := fun t' => by
    simp only [u, cylCutoff_eq_zero h12 (by rw [abs_neg, abs_one]; exact hr₂), zero_smul]
  have hs_mem : s ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp (hs.trans (by linarith only [h12, hr₂]))
  have hu_eq : u (t, s) = w (t, s) := by simp only [u, cylCutoff_eq_one h12 hs, one_smul]
  have hsob := sobolev_H2_Linf hu hu_per hu_bdry t hs_mem
  rw [hu_eq] at hsob
  have h0 := cylIntSq_cutoff_le hr₁ h12 hr₂ hw.continuous
  have hdt := cylIntSq_dt_cutoff_le hr₁ h12 hr₂ hw
  have hds := cylIntSq_ds_cutoff_le hr₁ h12 hr₂ hCnn hC hw
  have hdst : cylL2Sq (ds (dt u)) ≤
      2 * (C / (r₂ - r₁)) ^ 2 * cylIntSq r₂ (dt w) + 2 * cylIntSq r₂ (ds (dt w)) := by
    have heq : dt u = fun p => cylCutoff r₁ r₂ p.2 • dt w p :=
      funext fun p => dt_smul_s (cylCutoff_contDiff r₁ r₂) hw p
    rw [heq]
    exact cylIntSq_ds_cutoff_le hr₁ h12 hr₂ hCnn hC (contDiff_dt hw)
  have hKnn : 0 ≤ (C / (r₂ - r₁)) ^ 2 := sq_nonneg _
  nlinarith only [hsob, h0, hdt, hds, hdst, hKnn,
    cylIntSq_nonneg r₂ w, cylIntSq_nonneg r₂ (dt w), cylIntSq_nonneg r₂ (ds w), cylIntSq_nonneg r₂ (ds (dt w))]

/-- Reusable perturbed `H¹` elliptic estimate: if `w` solves `∂_s w + J ∂_t w + A(t, 0, ξ) ∂_t w = R`
and `‖ξ‖ < ε` on `|s| ≤ 1` with `ε ≤ r₀` and `2 (MA 1 * ε)^2 ≤ (1/2) m^2`, then on any nested
cylinder `[-r₁, r₁] ⊂ [-r₂, r₂] ⊆ [-1, 1]`,
`cylIntSq r₁ (ds w) + cylIntSq r₁ (dt w) ≤ K_ell * ((1 / (r₂ - r₁)^2 + 1) * cylIntSq r₂ w + cylIntSq r₂ R)`. -/
theorem perturbed_elliptic_H1 {J Γ A Q} (S : CylSetup V J Γ A Q) :
    ∃ K_ell : ℝ, 0 < K_ell ∧
      ∀ {ε : ℝ}, 0 < ε → ε ≤ S.ub.r₀ → 2 * (S.ub.MA 1 * ε) ^ 2 ≤ (1 / 2) * S.m ^ 2 →
      ∀ {ξ w R : ℝ × ℝ → V},
        ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ →
        ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) w →
        ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) R →
        (∀ t s, w (t + 1, s) = w (t, s)) →
        (∀ t s, |s| ≤ 1 → ‖ξ (t, s)‖ < ε) →
        (∀ t s, ds w (t, s) + J t (dt w (t, s)) + A t 0 (ξ (t, s)) (dt w (t, s)) = R (t, s)) →
        ∀ {r₁ r₂ : ℝ}, 0 ≤ r₁ → r₁ < r₂ → r₂ ≤ 1 →
          cylIntSq r₁ (ds w) + cylIntSq r₁ (dt w) ≤
            K_ell * (((1 / (r₂ - r₁) ^ 2) + 1) * cylIntSq r₂ w + cylIntSq r₂ R) := by
  set α : ℝ := min (1 / 2) ((1 / 2) * S.m ^ 2)
  have hα_pos : 0 < α := lt_min (by norm_num) (mul_pos (by norm_num) (sq_pos_of_pos S.hm))
  set B_num : ℝ := max (4 * S.C_cut ^ 2) (max ((1 / 2) * S.MJ_iter 1 ^ 2) 4)
  have hB_pos : 0 < B_num := lt_of_lt_of_le (by norm_num) ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨B_num / α, div_pos hB_pos hα_pos, fun {ε} hε_pos hε_r0 hε_abs {ξ w R} hξ hw hR hper hsmall heq {r₁ r₂} hr₁ h12 hr₂ => ?_⟩
  let χ : ℝ → ℝ := cylCutoff r₁ r₂
  have hχ_cd := cylCutoff_contDiff r₁ r₂
  let u : ℝ × ℝ → V := fun p => χ p.2 • w p
  have hu_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u := (hχ_cd.comp contDiff_snd).smul hw
  have hu_per : ∀ t s, u (t + 1, s) = u (t, s) := fun t s => by simp only [u, hper t s]
  have hu_bdry : ∀ t, u (t, -1) = 0 ∧ u (t, 1) = 0 := fun t => by
    have h1 : χ (-1) = 0 := cylCutoff_eq_zero h12 (by rw [abs_neg, abs_one]; exact hr₂)
    have h2 : χ 1 = 0 := cylCutoff_eq_zero h12 (by rw [abs_one]; exact hr₂)
    simp only [u, h1, h2, zero_smul, and_self]
  have hMJ1 : ∀ t, ‖deriv J t‖ ≤ S.MJ_iter 1 := fun t => by
    simpa [iteratedDeriv_one] using S.hMJ 1 t
  have hell := elliptic_H1_coercivity S.hm (S.hMJ_nn 1) S.hJper S.hJcd S.hJskew S.hJcoerc hMJ1
    hu_cd hu_per hu_bdry
  have hLu_eq : ∀ t s, ds u (t, s) + J t (dt u (t, s)) =
      (deriv χ s • w (t, s) + χ s • R (t, s)) - A t 0 (ξ (t, s)) (dt u (t, s)) := fun t s => by
    rw [ds_smul_s hχ_cd hw (t, s), dt_smul_s hχ_cd hw (t, s), _root_.map_smul, _root_.map_smul]
    have h0 := congrArg (fun v => χ s • v) (heq t s)
    simp only [smul_add] at h0
    rw [← h0]; abel
  have hLu_sq : cylL2Sq (fun p => ds u p + J p.1 (dt u p)) ≤
      4 * cylL2Sq (fun p => deriv χ p.2 • w p) + 4 * cylL2Sq (fun p => χ p.2 • R p) +
      (2 * (S.ub.MA 1 * ε) ^ 2) * cylL2Sq (dt u) := by
    have hdχ_cont : Continuous (deriv χ) :=
      (hχ_cd.of_le (by decide : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))).continuous_deriv le_rfl
    have hL_cont : Continuous (fun p : ℝ × ℝ => ds u p + J p.1 (dt u p)) :=
      (contDiff_ds hu_cd).continuous.add ((S.hJcd.continuous.comp continuous_fst).clm_apply (contDiff_dt hu_cd).continuous)
    have h1_cont : Continuous (fun p : ℝ × ℝ => ‖deriv χ p.2 • w p‖ ^ 2) :=
      ((hdχ_cont.comp continuous_snd).smul hw.continuous).norm.pow 2
    have h2_cont : Continuous (fun p : ℝ × ℝ => ‖χ p.2 • R p‖ ^ 2) :=
      ((hχ_cd.continuous.comp continuous_snd).smul hR.continuous).norm.pow 2
    have h3_cont : Continuous (fun p : ℝ × ℝ => ‖dt u p‖ ^ 2) :=
      (contDiff_dt hu_cd).continuous.norm.pow 2
    have hpt : ∀ t s, |s| ≤ 1 →
        ‖ds u (t, s) + J t (dt u (t, s))‖ ^ 2 ≤
          4 * ‖deriv χ s • w (t, s)‖ ^ 2 + 4 * ‖χ s • R (t, s)‖ ^ 2 +
          (2 * (S.ub.MA 1 * ε) ^ 2) * ‖dt u (t, s)‖ ^ 2 := by
      intro t s hs
      rw [hLu_eq t s]
      have hξs : ‖ξ (t, s)‖ < ε := hsmall t s hs
      have hA_le : ‖A t 0 (ξ (t, s)) (dt u (t, s))‖ ≤ (S.ub.MA 1 * ε) * ‖dt u (t, s)‖ := by
        have hAn := (S.ub.A_norm_le t (ξ (t, s)) (hξs.trans_le hε_r0)).trans
          (mul_le_mul_of_nonneg_left hξs.le (S.ub.MA_nonneg 1))
        exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hAn (norm_nonneg _))
      have htri1 : ‖deriv χ s • w (t, s) + χ s • R (t, s) - A t 0 (ξ (t, s)) (dt u (t, s))‖ ≤
          ‖deriv χ s • w (t, s)‖ + ‖χ s • R (t, s)‖ + (S.ub.MA 1 * ε) * ‖dt u (t, s)‖ := by
        have t1 := norm_sub_le (deriv χ s • w (t, s) + χ s • R (t, s)) (A t 0 (ξ (t, s)) (dt u (t, s)))
        have t2 := norm_add_le (deriv χ s • w (t, s)) (χ s • R (t, s))
        linarith only [t1, t2, hA_le]
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri1 2
      have halg : ∀ a b c : ℝ, (a + b + c) ^ 2 ≤ 4 * a ^ 2 + 4 * b ^ 2 + 2 * c ^ 2 := by
        intro a b c; nlinarith [sq_nonneg (a - b), sq_nonneg (a + b - c)]
      have h2 := halg ‖deriv χ s • w (t, s)‖ ‖χ s • R (t, s)‖ ((S.ub.MA 1 * ε) * ‖dt u (t, s)‖)
      rw [mul_pow] at h2
      linarith only [hsq, h2]
    have hle := cylIntSq_le_of_pointwise zero_le_one hL_cont
      (((continuous_const.mul h1_cont).add (continuous_const.mul h2_cont)).add (continuous_const.mul h3_cont)) hpt
    refine hle.trans_eq ?_
    unfold cylL2Sq
    rw [cylIntSq_eq_interval zero_le_one, cylIntSq_eq_interval zero_le_one, cylIntSq_eq_interval zero_le_one]
    have ho1 : IntervalIntegrable (fun s => 4 * ∫ t in (0 : ℝ)..1, ‖deriv χ s • w (t, s)‖ ^ 2) volume (-1) 1 :=
      (continuous_const.mul (continuous_param_integral h1_cont)).intervalIntegrable (-1) 1
    have ho2 : IntervalIntegrable (fun s => 4 * ∫ t in (0 : ℝ)..1, ‖χ s • R (t, s)‖ ^ 2) volume (-1) 1 :=
      (continuous_const.mul (continuous_param_integral h2_cont)).intervalIntegrable (-1) 1
    have ho3 : IntervalIntegrable (fun s => (2 * (S.ub.MA 1 * ε) ^ 2) * ∫ t in (0 : ℝ)..1, ‖dt u (t, s)‖ ^ 2) volume (-1) 1 :=
      (continuous_const.mul (continuous_param_integral h3_cont)).intervalIntegrable (-1) 1
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add ho1 ho2,
      ← intervalIntegral.integral_add (ho1.add ho2) ho3]
    refine intervalIntegral.integral_congr fun s _ => ?_
    have hi1 : IntervalIntegrable (fun t => 4 * ‖deriv χ s • w (t, s)‖ ^ 2) volume 0 1 :=
      (continuous_const.mul (h1_cont.comp (continuous_id.prod_mk continuous_const))).intervalIntegrable 0 1
    have hi2 : IntervalIntegrable (fun t => 4 * ‖χ s • R (t, s)‖ ^ 2) volume 0 1 :=
      (continuous_const.mul (h2_cont.comp (continuous_id.prod_mk continuous_const))).intervalIntegrable 0 1
    have hi3 : IntervalIntegrable (fun t => (2 * (S.ub.MA 1 * ε) ^ 2) * ‖dt u (t, s)‖ ^ 2) volume 0 1 :=
      (continuous_const.mul (h3_cont.comp (continuous_id.prod_mk continuous_const))).intervalIntegrable 0 1
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hi1 hi2,
      ← intervalIntegral.integral_add (hi1.add hi2) hi3]
  have hrhs1 := cylIntSq_deriv_cutoff_le hr₁ h12 hr₂ S.hC_cut_pos.le (S.hC_cut h12) hw.continuous
  have hrhs2 := cylIntSq_cutoff_le hr₁ h12 hr₂ hR.continuous
  have hrhs3 := cylIntSq_cutoff_le hr₁ h12 hr₂ hw.continuous
  have hinner := cylIntSq_le_cutoff_on_inner hr₁ h12 hr₂ hw
  have hdt_nn : 0 ≤ cylL2Sq (dt u) := cylIntSq_nonneg 1 (dt u)
  have hds_nn : 0 ≤ cylL2Sq (ds u) := cylIntSq_nonneg 1 (ds u)
  have habs : (1 / 2) * cylL2Sq (ds u) + (1 / 2) * S.m ^ 2 * cylL2Sq (dt u) ≤
      (4 * (S.C_cut / (r₂ - r₁)) ^ 2 + (1 / 2) * S.MJ_iter 1 ^ 2) * cylIntSq r₂ w +
      4 * cylIntSq r₂ R := by
    have hmul : (2 * (S.ub.MA 1 * ε) ^ 2) * cylL2Sq (dt u) ≤ (1 / 2) * S.m ^ 2 * cylL2Sq (dt u) :=
      mul_le_mul_of_nonneg_right hε_abs hdt_nn
    nlinarith only [hell, hLu_sq, hmul, hrhs1, hrhs2, hrhs3, S.hMJ_nn 1]
  have hα_lhs : α * (cylIntSq r₁ (ds w) + cylIntSq r₁ (dt w)) ≤
      (1 / 2) * cylL2Sq (ds u) + (1 / 2) * S.m ^ 2 * cylL2Sq (dt u) := by
    have hα1 : α ≤ 1 / 2 := min_le_left _ _
    have hα2 : α ≤ (1 / 2) * S.m ^ 2 := min_le_right _ _
    nlinarith only [hα1, hα2, hinner.1, hinner.2, hds_nn, hdt_nn, cylIntSq_nonneg r₁ (ds w),
      cylIntSq_nonneg r₁ (dt w)]
  have hB_rhs : (4 * (S.C_cut / (r₂ - r₁)) ^ 2 + (1 / 2) * S.MJ_iter 1 ^ 2) * cylIntSq r₂ w +
      4 * cylIntSq r₂ R ≤ B_num * (((1 / (r₂ - r₁) ^ 2) + 1) * cylIntSq r₂ w + cylIntSq r₂ R) := by
    have hB1 : 4 * S.C_cut ^ 2 ≤ B_num := le_max_left _ _
    have hB2 : (1 / 2) * S.MJ_iter 1 ^ 2 ≤ B_num := (le_max_left _ _).trans (le_max_right _ _)
    have hB3 : 4 ≤ B_num := (le_max_right _ _).trans (le_max_right _ _)
    have hdiv : 4 * (S.C_cut / (r₂ - r₁)) ^ 2 = (4 * S.C_cut ^ 2) * (1 / (r₂ - r₁) ^ 2) := by
      rw [div_pow]; ring
    rw [hdiv]
    have hinv_nn : 0 ≤ 1 / (r₂ - r₁) ^ 2 := by positivity
    have h1 := mul_le_mul_of_nonneg_right hB1 hinv_nn
    have h2 := mul_le_mul_of_nonneg_right (add_le_add h1 hB2) (cylIntSq_nonneg r₂ w)
    have h3 := mul_le_mul_of_nonneg_right hB3 (cylIntSq_nonneg r₂ R)
    have hrew : (B_num * (1 / (r₂ - r₁) ^ 2) + B_num) * cylIntSq r₂ w + B_num * cylIntSq r₂ R =
        B_num * ((1 / (r₂ - r₁) ^ 2 + 1) * cylIntSq r₂ w + cylIntSq r₂ R) := by ring
    linarith only [h2, h3, hrew]
  rw [div_mul_eq_mul_div, le_div_iff₀' hα_pos]
  exact hα_lhs.trans (habs.trans hB_rhs)

/-! ### Stage 1: `L²([-1, 1]) → H¹([-7/8, 7/8])` -/

lemma pde_split {J Γ A Q} (S : CylSetup V J Γ A Q) {ξ : ℝ × ℝ → V}
    (hξeq : AN.ConnectingCylinderEquation J Γ A Q ξ) (t s : ℝ) :
    ds ξ (t, s) + J t (dt ξ (t, s)) + A t 0 (ξ (t, s)) (dt ξ (t, s)) =
      -(J t (Γ t (ξ (t, s))) + A t 0 (ξ (t, s)) (Γ t (ξ (t, s))) + Q t 0 (ξ (t, s))) := by
  have h0 := hξeq t s
  simp only [AN.covariantDerivative, S.hAQ.2.2.2.2.2.2.2.1 t s, S.hAQ.2.2.2.2.2.2.2.2 t s,
    map_add] at h0
  change ds ξ (t, s) + (J t (dt ξ (t, s)) + J t (Γ t (ξ (t, s)))) +
      (A t 0 (ξ (t, s)) (dt ξ (t, s)) + A t 0 (ξ (t, s)) (Γ t (ξ (t, s)))) +
      Q t 0 (ξ (t, s)) = 0 at h0
  rw [eq_neg_iff_add_eq_zero]
  rw [← h0]; abel

theorem bootstrap_H1 {J Γ A Q} (S : CylSetup V J Γ A Q) :
    ∃ C1 : ℝ, 0 < C1 ∧
      ∀ {ε : ℝ}, 0 < ε → ε ≤ min S.ub.r₀ 1 → 2 * (S.ub.MA 1 * ε) ^ 2 ≤ (1 / 2) * S.m ^ 2 →
      ∀ {ξ : ℝ × ℝ → V}, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ →
        (∀ t s, ξ (t + 1, s) = ξ (t, s)) →
        (∀ t s, |s| ≤ 1 → ‖ξ (t, s)‖ < ε) →
        AN.ConnectingCylinderEquation J Γ A Q ξ →
        cylIntSq (7 / 8) (ds ξ) + cylIntSq (7 / 8) (dt ξ) ≤ C1 * cylL2Sq ξ := by
  obtain ⟨K_ell, hK_pos, hEll⟩ := perturbed_elliptic_H1 S
  set K_R0 : ℝ := S.MJ_iter 0 * S.MΓ_iter 0 + S.ub.MA 1 * S.MΓ_iter 0 + S.ub.MQ 2
  have hKR0_nn : 0 ≤ K_R0 := by
    have := S.hMJ_nn 0; have := S.hMΓ_nn 0; have := S.ub.MA_nonneg 1; have := S.ub.MQ_nonneg 2
    positivity
  set C1 : ℝ := K_ell * (65 + K_R0 ^ 2)
  refine ⟨C1, mul_pos hK_pos (by positivity), fun {ε} hε_pos hε_le hε_abs {ξ} hξ hper hsmall hξeq => ?_⟩
  let R0 : ℝ × ℝ → V := fun p =>
    -(J p.1 (Γ p.1 (ξ p)) + S.A₀ (p.1, ξ p) (Γ p.1 (ξ p)) + S.Q₀ (p.1, ξ p))
  have hR0_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) R0 := by
    have hΓξ := ((contDiff_top_to_infty S.hΓcd).comp contDiff_fst).clm_apply hξ
    have h1 := ((contDiff_top_to_infty S.hJcd).comp contDiff_fst).clm_apply hΓξ
    have h2 := (S.A₀_contDiff.comp (contDiff_fst.prod hξ)).clm_apply hΓξ
    have h3 := S.Q₀_contDiff.comp (contDiff_fst.prod hξ)
    exact ((h1.add h2).add h3).neg
  have hR0_sq : cylL2Sq R0 ≤ K_R0 ^ 2 * cylL2Sq ξ := by
    have hpt : ∀ t s, |s| ≤ 1 → ‖R0 (t, s)‖ ^ 2 ≤ K_R0 ^ 2 * ‖ξ (t, s)‖ ^ 2 := by
      intro t s hs
      have hξs : ‖ξ (t, s)‖ < ε := hsmall t s hs
      have hξr0 : ‖ξ (t, s)‖ < S.ub.r₀ := hξs.trans_le (hε_le.trans (min_le_left _ _))
      have hξ1 : ‖ξ (t, s)‖ ≤ 1 := hξs.le.trans (hε_le.trans (min_le_right _ _))
      have hJ0 : ‖J t‖ ≤ S.MJ_iter 0 := by simpa [iteratedDeriv_zero] using S.hMJ 0 t
      have hΓ0 : ‖Γ t‖ ≤ S.MΓ_iter 0 := by simpa [iteratedDeriv_zero] using S.hMΓ 0 t
      have hΓξ : ‖Γ t (ξ (t, s))‖ ≤ S.MΓ_iter 0 * ‖ξ (t, s)‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hΓ0 (norm_nonneg _))
      have hb1 : ‖J t (Γ t (ξ (t, s)))‖ ≤ S.MJ_iter 0 * S.MΓ_iter 0 * ‖ξ (t, s)‖ := by
        have := (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hJ0 hΓξ (norm_nonneg _) (S.hMJ_nn 0))
        linarith only [this, show S.MJ_iter 0 * (S.MΓ_iter 0 * ‖ξ (t, s)‖) =
          S.MJ_iter 0 * S.MΓ_iter 0 * ‖ξ (t, s)‖ by ring]
      have hb2 : ‖S.A₀ (t, ξ (t, s)) (Γ t (ξ (t, s)))‖ ≤ S.ub.MA 1 * S.MΓ_iter 0 * ‖ξ (t, s)‖ := by
        have hA := (S.ub.A_norm_le t (ξ (t, s)) hξr0).trans
          (mul_le_mul_of_nonneg_left hξ1 (S.ub.MA_nonneg 1))
        rw [mul_one] at hA
        have h0 := (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul hA hΓξ (norm_nonneg _) (S.ub.MA_nonneg 1))
        change ‖A t 0 (ξ (t, s)) (Γ t (ξ (t, s)))‖ ≤ _
        linarith only [h0, show S.ub.MA 1 * (S.MΓ_iter 0 * ‖ξ (t, s)‖) =
          S.ub.MA 1 * S.MΓ_iter 0 * ‖ξ (t, s)‖ by ring]
      have hb3 : ‖S.Q₀ (t, ξ (t, s))‖ ≤ S.ub.MQ 2 * ‖ξ (t, s)‖ := by
        have hQ := S.ub.Q_norm_le t (ξ (t, s)) hξr0
        have hsq : ‖ξ (t, s)‖ ^ 2 ≤ ‖ξ (t, s)‖ := by
          nlinarith only [hξ1, norm_nonneg (ξ (t, s))]
        exact hQ.trans (mul_le_mul_of_nonneg_left hsq (S.ub.MQ_nonneg 2))
      have htri : ‖R0 (t, s)‖ ≤ K_R0 * ‖ξ (t, s)‖ := by
        simp only [R0, norm_neg]
        have t1 := norm_add_le (J t (Γ t (ξ (t, s))) + S.A₀ (t, ξ (t, s)) (Γ t (ξ (t, s)))) (S.Q₀ (t, ξ (t, s)))
        have t2 := norm_add_le (J t (Γ t (ξ (t, s)))) (S.A₀ (t, ξ (t, s)) (Γ t (ξ (t, s))))
        have hcomb : S.MJ_iter 0 * S.MΓ_iter 0 * ‖ξ (t, s)‖ + S.ub.MA 1 * S.MΓ_iter 0 * ‖ξ (t, s)‖ +
            S.ub.MQ 2 * ‖ξ (t, s)‖ = K_R0 * ‖ξ (t, s)‖ := by simp only [K_R0]; ring
        linarith only [t1, t2, hb1, hb2, hb3, hcomb]
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      rwa [mul_pow] at hsq
    have hle := cylIntSq_le_of_pointwise zero_le_one hR0_cd.continuous
      (continuous_const.mul (hξ.continuous.norm.pow 2)) hpt
    refine hle.trans_eq ?_
    unfold cylL2Sq
    rw [cylIntSq_eq_interval zero_le_one, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => intervalIntegral.integral_const_mul _ _
  have hell := hEll hε_pos (hε_le.trans (min_le_left _ _)) hε_abs hξ hξ hR0_cd hper hsmall
    (fun t s => pde_split S hξeq t s) (r₁ := 7 / 8) (r₂ := 1) (by norm_num) (by norm_num) le_rfl
  have hnum : (1 / ((1 : ℝ) - 7 / 8) ^ 2 + 1) = 65 := by norm_num
  rw [hnum] at hell
  have h1 : 65 * cylL2Sq ξ + cylL2Sq R0 ≤ (65 + K_R0 ^ 2) * cylL2Sq ξ := by
    linarith only [hR0_sq]
  exact (hell.trans (mul_le_mul_of_nonneg_left h1 hK_pos.le)).trans_eq (by simp only [C1]; ring)

end SetupAndH1

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckCylReg
