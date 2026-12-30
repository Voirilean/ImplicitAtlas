import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.SurjRightInvReg.GluingJet

/-!
# Box-level error estimates and `U0_u` sup-norm decay for `GluingApprox`

Provides four compact, reusable analytic building blocks for `GluingApprox.lean`:
1. `exists_neckBox_error_bound`: uniform `W^{m,2}(V0_u)` bound for the combined commutator and
   coefficient-difference error of `Φ_neck` on a unit box.
2. `floerTailNorm_zero_of_box_four`: real `L²`-summed assembly from 4 per-box `W^{m,2}` terms.
3. `U1_u`, `isChartRelCompact_U0_U1_u`, `unitBox_U1_enorm_le_exp_real`, and
   `unitBox_U0_sup_le_exp_real`: exponential `C⁰(U0_u)` decay from `IsFloerTail m δ c_cut`
   (`4 ≤ m`) via Sobolev embedding `U0_u ⋐ U1_u`.
4. `neckK` compact target set for `Φ_neck` on `U0_u`.
-/

noncomputable section

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.SurjRightInvReg

open MeasureTheory Set Filter Topology Metric
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open scoped Manifold ContDiff ENNReal

private theorem two_exp_box : IsSobolevExponent (2 : ℝ≥0∞) := ⟨by norm_num, by norm_num⟩

/-! ### 1. Basic `chartSobolevENorm` algebra helpers -/

section ENormAlg

theorem chartSobolevENorm_congr_ae {U : Set PlaneCoord} {k : ℕ}
    {f g : PlaneCoord → ℝ} (h : f =ᵐ[volume.restrict U] g) :
    chartSobolevENorm U k 2 f = chartSobolevENorm U k 2 g := by
  have hjet : ∀ F : ℕ × ℕ → PlaneCoord → ℝ,
      HasChartWeakJet U k 2 f F ↔ HasChartWeakJet U k 2 g F := by
    intro F
    have hword : ∀ (w : List PlaneCoord) {p q r : PlaneCoord → ℝ},
        p =ᵐ[volume.restrict U] q → chartWeakDerivWord U w p r → chartWeakDerivWord U w q r := by
      intro w; induction w with
      | nil => intro p q r hpq hpr; exact hpq.symm.trans hpr
      | cons v w ih => intro p q r hpq ⟨m, hm, hd⟩; exact ⟨m, ih hpq hm, hd⟩
    constructor <;> intro hF ab hab
    · exact ⟨hword (chartDirectionWord ab) h (hF ab hab).1, (hF ab hab).2⟩
    · exact ⟨hword (chartDirectionWord ab) h.symm (hF ab hab).1, (hF ab hab).2⟩
  unfold chartSobolevENorm chartSobolevNormPow
  congr 1
  exact iInf_congr fun F => iInf_congr_Prop (hjet F) fun _ => rfl

theorem chartSobolev_zero_box {U : Set PlaneCoord} {k : ℕ} :
    IsChartSobolev U k 2 (fun _ => (0 : ℝ)) := by
  refine ⟨fun _ _ => 0, fun ab _ => ⟨?_, aestronglyMeasurable_const, ?_⟩⟩
  · unfold chartWeakDerivMulti
    generalize chartDirectionWord ab = w
    induction w with
    | nil => exact EventuallyEq.rfl
    | cons v w ih => exact ⟨fun _ => 0, ih, Seminorm.weakDeriv_zero U v⟩
  · change eLpNorm (0 : PlaneCoord → ℝ) 2 (volume.restrict U) < ⊤
    rw [eLpNorm_zero]; exact ENNReal.zero_lt_top

theorem chartSobolevENorm_zero_box {U : Set PlaneCoord} (hU : IsOpen U) {k : ℕ} :
    chartSobolevENorm U k 2 (fun _ => (0 : ℝ)) = 0 := by
  have hfin : chartSobolevENorm U k 2 (fun _ => (0 : ℝ)) ≠ ⊤ := by
    obtain ⟨F, hF⟩ := chartSobolev_zero_box (U := U) (k := k)
    unfold chartSobolevENorm
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [h2]
    refine (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_).ne
    have hle : chartSobolevNormPow U k 2 (fun _ => (0 : ℝ)) ≤ chartJetNormPow U k 2 F :=
      iInf_le_of_le F (iInf_le _ hF)
    have hFfin : chartJetNormPow U k 2 F < ⊤ := by
      unfold chartJetNormPow
      rw [ENNReal.sum_lt_top]
      intro ab hab
      rw [h2]
      have hlt := (hF ab hab).2.2
      rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num), h2] at hlt
      have hpow2 := ENNReal.rpow_lt_top_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) hlt.ne
      rw [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num), ENNReal.rpow_one] at hpow2
      exact hpow2
    exact (lt_of_le_of_lt hle hFfin).ne
  have h0 : chartSobolevNorm U k 2 (fun _ => (0 : ℝ)) = 0 := by
    have := ImplicitAtlas.Full.EL.Impl.SobolevSectionsBanach.Algebra.chartNorm_smul U hU k 2
      two_exp_box 0 (fun _ => (0 : ℝ)) chartSobolev_zero_box
    simpa using this
  rw [← ENNReal.ofReal_toReal hfin]
  change ENNReal.ofReal (chartSobolevNorm U k 2 (fun _ => (0 : ℝ))) = 0
  rw [h0, ENNReal.ofReal_zero]

theorem chartSobolevENorm_ne_top_of_isChartSobolev {U : Set PlaneCoord} {k : ℕ}
    {f : PlaneCoord → ℝ} (hf : IsChartSobolev U k 2 f) :
    chartSobolevENorm U k 2 f ≠ ⊤ := by
  obtain ⟨F, hF⟩ := hf
  unfold chartSobolevENorm
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [h2]
  refine (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_).ne
  have hle : chartSobolevNormPow U k 2 f ≤ chartJetNormPow U k 2 F :=
    iInf_le_of_le F (iInf_le _ hF)
  have hFfin : chartJetNormPow U k 2 F < ⊤ := by
    unfold chartJetNormPow
    rw [ENNReal.sum_lt_top]
    intro ab hab
    rw [h2]
    have hlt := (hF ab hab).2.2
    rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num), h2] at hlt
    have hpow2 := ENNReal.rpow_lt_top_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) hlt.ne
    rw [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num), ENNReal.rpow_one] at hpow2
    exact hpow2
  exact (lt_of_le_of_lt hle hFfin).ne

theorem isChartSobolev_add_box {U : Set PlaneCoord} (hU : IsOpen U) {k : ℕ}
    {f g : PlaneCoord → ℝ} (hf : IsChartSobolev U k 2 f) (hg : IsChartSobolev U k 2 g) :
    IsChartSobolev U k 2 (fun y => f y + g y) := by
  obtain ⟨F, hF⟩ := hf
  obtain ⟨G, hG⟩ := hg
  refine ⟨fun ab y => F ab y + G ab y, fun ab hab => ?_⟩
  have hwk : chartWeakDerivMulti U ab (fun y => f y + g y) (fun y => F ab y + G ab y) := by
    unfold chartWeakDerivMulti
    have hrec : ∀ w : List PlaneCoord, ∀ {p₁ p₂ q₁ q₂ : PlaneCoord → ℝ},
        chartWeakDerivWord U w p₁ q₁ → chartWeakDerivWord U w p₂ q₂ →
        chartWeakDerivWord U w (fun y => p₁ y + p₂ y) (fun y => q₁ y + q₂ y) := by
      intro w; induction w with
      | nil =>
        intro p₁ p₂ q₁ q₂ h1 h2
        filter_upwards [h1, h2] with y hy1 hy2; simp [hy1, hy2]
      | cons v w ih =>
        intro p₁ p₂ q₁ q₂ ⟨m₁, hm₁, hd₁⟩ ⟨m₂, hm₂, hd₂⟩
        exact ⟨fun y => m₁ y + m₂ y, ih hm₁ hm₂, Seminorm.weakDeriv_add hU hd₁ hd₂⟩
    exact hrec (chartDirectionWord ab) (hF ab hab).1 (hG ab hab).1
  refine ⟨hwk, (hF ab hab).2.1.add (hG ab hab).2.1, ?_⟩
  exact lt_of_le_of_lt (eLpNorm_add_le (hF ab hab).2.1 (hG ab hab).2.1 (by norm_num))
    (ENNReal.add_lt_top.mpr ⟨(hF ab hab).2.2, (hG ab hab).2.2⟩)

theorem isChartSobolev_smul_box {U : Set PlaneCoord} {k : ℕ}
    (c : ℝ) {f : PlaneCoord → ℝ} (hf : IsChartSobolev U k 2 f) :
    IsChartSobolev U k 2 (fun y => c * f y) := by
  obtain ⟨F, hF⟩ := hf
  refine ⟨fun ab y => c * F ab y, fun ab hab => ?_⟩
  have hwk : chartWeakDerivMulti U ab (fun y => c * f y) (fun y => c * F ab y) := by
    unfold chartWeakDerivMulti
    have hrec : ∀ w : List PlaneCoord, ∀ {p q : PlaneCoord → ℝ},
        chartWeakDerivWord U w p q →
        chartWeakDerivWord U w (fun y => c * p y) (fun y => c * q y) := by
      intro w; induction w with
      | nil => intro p q h; filter_upwards [h] with y hy; simp [hy]
      | cons v w ih =>
        intro p q ⟨m, hm, hd⟩
        exact ⟨fun y => c * m y, ih hm, Seminorm.weakDeriv_smul c hd⟩
    exact hrec (chartDirectionWord ab) (hF ab hab).1
  refine ⟨hwk, (hF ab hab).2.1.const_mul c, ?_⟩
  change eLpNorm (c • F ab) 2 (volume.restrict U) < ⊤
  rw [eLpNorm_const_smul]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top (hF ab hab).2.2

theorem isChartSobolev_sub_box {U : Set PlaneCoord} (hU : IsOpen U) {k : ℕ}
    {f g : PlaneCoord → ℝ} (hf : IsChartSobolev U k 2 f) (hg : IsChartSobolev U k 2 g) :
    IsChartSobolev U k 2 (fun y => f y - g y) := by
  have heq : (fun y => f y - g y) = fun y => f y + (-1 : ℝ) * g y := by
    funext y; ring
  rw [heq]
  exact isChartSobolev_add_box hU hf (isChartSobolev_smul_box (-1) hg)

theorem chartSobolevENorm_toReal_add_le {U : Set PlaneCoord} (hU : IsOpen U) {k : ℕ}
    {f g : PlaneCoord → ℝ} (hf : IsChartSobolev U k 2 f) (hg : IsChartSobolev U k 2 g) :
    (chartSobolevENorm U k 2 (fun y => f y + g y)).toReal ≤
      (chartSobolevENorm U k 2 f).toReal + (chartSobolevENorm U k 2 g).toReal :=
  ImplicitAtlas.Full.EL.Impl.SobolevSectionsBanach.Algebra.chartNorm_add_le U hU k 2
    two_exp_box f g hf hg

theorem chartSobolevENorm_toReal_sub_le {U : Set PlaneCoord} (hU : IsOpen U) {k : ℕ}
    {f g : PlaneCoord → ℝ} (hf : IsChartSobolev U k 2 f) (hg : IsChartSobolev U k 2 g) :
    (chartSobolevENorm U k 2 (fun y => f y - g y)).toReal ≤
      (chartSobolevENorm U k 2 f).toReal + (chartSobolevENorm U k 2 g).toReal := by
  have heq : (fun y => f y - g y) = fun y => f y + (-1 : ℝ) * g y := by
    funext y; ring
  rw [heq]
  have h1 := chartSobolevENorm_toReal_add_le hU hf (isChartSobolev_smul_box (-1) hg)
  have h2 : (chartSobolevENorm U k 2 (fun y => (-1 : ℝ) * g y)).toReal =
      (chartSobolevENorm U k 2 g).toReal := by
    have := ImplicitAtlas.Full.EL.Impl.SobolevSectionsBanach.Algebra.chartNorm_smul U hU k 2
      two_exp_box (-1 : ℝ) g hg
    simpa [chartSobolevNorm] using this
  linarith

end ENormAlg

/-! ### 2. Box-level commutator + coefficient-difference bound -/

section NeckBoxError

/-- Uniform `W^{m,2}(V0_u)` bound for the combined commutator + coefficient-difference error of
`Φ_neck` on a unit box. -/
theorem exists_neckBox_error_bound
    (n m : ℕ) (hm : 4 ≤ m)
    (W_neck K_neck : Set (ℝ × (Fin (n + (n + n)) → ℝ)))
    (hW : IsOpen W_neck) (hK : IsCompact K_neck) (hKW : K_neck ⊆ W_neck)
    (hK0 : ∀ q ∈ K_neck, (q.1, (0 : Fin (n + (n + n)) → ℝ)) ∈ K_neck)
    (Φ_neck : ℝ × (Fin (n + (n + n)) → ℝ) →
      (Fin (n + (n + n)) → ℝ) →L[ℝ] (Fin n → ℝ))
    (hΦ : ContDiffOn ℝ ∞ Φ_neck W_neck)
    (R_K : ℝ≥0∞) (hR_K : R_K ≠ ⊤) :
    ∃ C_box : ℝ, 0 < C_box ∧
      ∀ (u_g u_i : PlaneCoord → Fin (n + (n + n)) → ℝ) (ε_u : ℝ),
        0 ≤ ε_u →
        ContinuousOn u_g U0_u → ContinuousOn u_i U0_u →
        (∀ y ∈ U0_u, ∀ s ∈ Set.Icc (0 : ℝ) 1, (y 0, s • u_g y) ∈ K_neck) →
        (∀ y ∈ U0_u, ∀ s ∈ Set.Icc (0 : ℝ) 1, (y 0, s • u_i y) ∈ K_neck) →
        (∑ p, chartSobolevENorm U0_u m 2 (fun y => u_g y p)) ≤ R_K →
        (∑ p, chartSobolevENorm U0_u m 2 (fun y => u_g y p)) ≤ ENNReal.ofReal ε_u →
        (∑ p, chartSobolevENorm U0_u m 2 (fun y => u_i y p)) ≤ R_K →
        (∑ p, chartSobolevENorm U0_u m 2 (fun y => u_i y p)) ≤ ENNReal.ofReal ε_u →
      ∀ (γ : ℝ → ℝ) (B_γ B_γ' : ℝ),
        ContDiff ℝ ∞ γ → 0 ≤ B_γ → 0 ≤ B_γ' →
        (∀ r ≤ m, ∀ s : ℝ, |iteratedDeriv r γ s| ≤ B_γ) →
        (∀ r ≤ m, ∀ s : ℝ, |iteratedDeriv r (deriv γ) s| ≤ B_γ') →
      ∀ (f : PlaneCoord → Fin n → ℝ) (J_f : PlaneCoord → Fin (n + (n + n)) → ℝ),
        (∀ i : Fin n, IsChartSobolev U0_u m 2 (fun y => f y i)) →
        (∀ p : Fin (n + (n + n)), IsChartSobolev U0_u m 2 (fun y => J_f y p)) →
      ∀ (E_box : PlaneCoord → Fin n → ℝ),
        E_box =ᵐ[volume.restrict V0_u] (fun y =>
          Φ_neck (y 0, u_g y)
            (Fin.append (fun _ => 0) (Fin.append (fun _ => 0) (fun i => deriv γ (y 1) * f y i))) +
          (Φ_neck (y 0, u_g y) - Φ_neck (y 0, 0)) (fun p => γ (y 1) * J_f y p) -
          (Φ_neck (y 0, u_i y) - Φ_neck (y 0, 0)) (fun p => γ (y 1) * J_f y p)) →
        (∑ j : Fin n, (chartSobolevENorm V0_u m 2 (fun y => E_box y j)).toReal) ≤
          C_box * (B_γ' * (∑ i : Fin n, (chartSobolevENorm U0_u m 2 (fun y => f y i)).toReal) +
            ε_u * B_γ *
              (∑ p : Fin (n + (n + n)), (chartSobolevENorm U0_u m 2 (fun y => J_f y p)).toReal)) := by
  obtain ⟨C_mul, hC_mul_top, hmul⟩ := Multiplier.linearMultiplier (n + (n + n)) (n + (n + n)) n m hm
    U0_u V0_u isOpen_U0_u isOpen_V0_u isChartRelCompact_V0_U0_u
    W_neck K_neck hW hK hKW Φ_neck hΦ R_K hR_K
  obtain ⟨C_diff, hC_diff_top, hdiff⟩ := linearMultiplier_zero_diff (n + (n + n)) (n + (n + n)) n m hm
    U0_u V0_u isOpen_U0_u isOpen_V0_u isChartRelCompact_V0_U0_u
    W_neck K_neck hW hK hKW hK0 Φ_neck hΦ R_K hR_K
  let c_ax : ℝ := (2 : ℝ) ^ m * (m + 1 : ℝ)
  have hc_ax_pos : 0 < c_ax := by positivity
  let C_box : ℝ := (C_mul.toReal + 2 * C_diff.toReal + 1) * c_ax
  refine ⟨C_box, by positivity, fun u_g u_i ε_u hε_u hug_c hui_c hug_K hui_K hug_R hug_ε hui_R hui_ε
    γ B_γ B_γ' hγ hBγ hBγ' hγ_bd hγ'_bd f J_f hf hJf E_box hE_ae => ?_⟩
  have hγ'_cd : ContDiff ℝ ∞ (deriv γ) := (contDiff_infty_iff_deriv.mp hγ).2
  -- Commutator input vector `v_comm`
  let v_comm : PlaneCoord → Fin (n + (n + n)) → ℝ := fun y =>
    Fin.append (fun _ => 0) (Fin.append (fun _ => 0) (fun i => deriv γ (y 1) * f y i))
  have hv_comm_sob : ∀ p : Fin (n + (n + n)), IsChartSobolev U0_u m 2 (fun y => v_comm y p) := by
    intro p
    induction p using Fin.addCases with
    | left i =>
      simpa only [v_comm, Fin.append_left] using chartSobolev_zero_box (U := U0_u) (k := m)
    | right q =>
      induction q using Fin.addCases with
      | left i =>
        simpa only [v_comm, Fin.append_right, Fin.append_left] using
          chartSobolev_zero_box (U := U0_u) (k := m)
      | right i =>
        simpa only [v_comm, Fin.append_right] using
          (chartSobolevENorm_mul_axis_le isOpen_U0_u hγ'_cd hBγ' hγ'_bd (hf i)).1
  have hv_comm_sum : (∑ p : Fin (n + (n + n)), chartSobolevENorm U0_u m 2 (fun y => v_comm y p)) ≤
      ENNReal.ofReal (c_ax * B_γ') *
        (∑ i : Fin n, chartSobolevENorm U0_u m 2 (fun y => f y i)) := by
    rw [Fin.sum_univ_add, Fin.sum_univ_add]
    have h0a : (∑ i : Fin n, chartSobolevENorm U0_u m 2
        (fun y => v_comm y (Fin.castAdd (n + n) i))) = 0 :=
      Finset.sum_eq_zero fun i _ => by
        simpa only [v_comm, Fin.append_left] using chartSobolevENorm_zero_box isOpen_U0_u
    have h0b : (∑ i : Fin n, chartSobolevENorm U0_u m 2
        (fun y => v_comm y (Fin.natAdd n (Fin.castAdd n i)))) = 0 :=
      Finset.sum_eq_zero fun i _ => by
        simpa only [v_comm, Fin.append_right, Fin.append_left] using
          chartSobolevENorm_zero_box isOpen_U0_u
    rw [h0a, h0b, zero_add, zero_add, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    simpa only [v_comm, Fin.append_right, c_ax] using
      (chartSobolevENorm_mul_axis_le isOpen_U0_u hγ'_cd hBγ' hγ'_bd (hf i)).2
  -- Scaled 1-jet input vector `v_jet`
  let v_jet : PlaneCoord → Fin (n + (n + n)) → ℝ := fun y p => γ (y 1) * J_f y p
  have hv_jet_sob : ∀ p : Fin (n + (n + n)), IsChartSobolev U0_u m 2 (fun y => v_jet y p) :=
    fun p => (chartSobolevENorm_mul_axis_le isOpen_U0_u hγ hBγ hγ_bd (hJf p)).1
  have hv_jet_sum : (∑ p : Fin (n + (n + n)), chartSobolevENorm U0_u m 2 (fun y => v_jet y p)) ≤
      ENNReal.ofReal (c_ax * B_γ) *
        (∑ p : Fin (n + (n + n)), chartSobolevENorm U0_u m 2 (fun y => J_f y p)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun p _ =>
      (chartSobolevENorm_mul_axis_le isOpen_U0_u hγ hBγ hγ_bd (hJf p)).2
  -- Apply `linearMultiplier` and `linearMultiplier_zero_diff`
  have hug_K1 : ∀ y ∈ U0_u, (y 0, u_g y) ∈ K_neck := fun y hy => by
    simpa using hug_K y hy 1 ⟨zero_le_one, le_rfl⟩
  obtain ⟨hT1_sob, hT1_bd⟩ := hmul u_g v_comm hug_c hug_K1 hug_R hv_comm_sob
  obtain ⟨hT2_sob, hT2_bd⟩ := hdiff u_g v_jet hug_c hug_K hug_R hv_jet_sob
  obtain ⟨hT3_sob, hT3_bd⟩ := hdiff u_i v_jet hui_c hui_K hui_R hv_jet_sob
  -- Triangle inequality on `V0_u` for each component `j : Fin n`
  have hcomp_le : ∀ j : Fin n,
      (chartSobolevENorm V0_u m 2 (fun y => E_box y j)).toReal ≤
        (chartSobolevENorm V0_u m 2 (fun y => Φ_neck (y 0, u_g y) (v_comm y) j)).toReal +
        (chartSobolevENorm V0_u m 2 (fun y => (Φ_neck (y 0, u_g y) - Φ_neck (y 0, 0)) (v_jet y) j)).toReal +
        (chartSobolevENorm V0_u m 2 (fun y => (Φ_neck (y 0, u_i y) - Φ_neck (y 0, 0)) (v_jet y) j)).toReal := by
    intro j
    rw [chartSobolevENorm_congr_ae (hE_ae.mono fun y hy => congrFun hy j)]
    have hsub := chartSobolevENorm_toReal_sub_le isOpen_V0_u
      (isChartSobolev_add_box isOpen_V0_u (hT1_sob j) (hT2_sob j)) (hT3_sob j)
    have hadd := chartSobolevENorm_toReal_add_le isOpen_V0_u (hT1_sob j) (hT2_sob j)
    dsimp only [v_comm, v_jet] at hsub hadd ⊢
    exact hsub.trans (add_le_add_right hadd _)
  -- Convert ENNReal bounds to real bounds
  have hf_fin : ∀ i : Fin n, chartSobolevENorm U0_u m 2 (fun y => f y i) ≠ ⊤ :=
    fun i => chartSobolevENorm_ne_top_of_isChartSobolev (hf i)
  have hJf_fin : ∀ p : Fin (n + (n + n)), chartSobolevENorm U0_u m 2 (fun y => J_f y p) ≠ ⊤ :=
    fun p => chartSobolevENorm_ne_top_of_isChartSobolev (hJf p)
  have hT1_fin : ∀ j : Fin n,
      chartSobolevENorm V0_u m 2 (fun y => Φ_neck (y 0, u_g y) (v_comm y) j) ≠ ⊤ :=
    fun j => chartSobolevENorm_ne_top_of_isChartSobolev (hT1_sob j)
  have hT2_fin : ∀ j : Fin n,
      chartSobolevENorm V0_u m 2 (fun y => (Φ_neck (y 0, u_g y) - Φ_neck (y 0, 0)) (v_jet y) j) ≠ ⊤ :=
    fun j => chartSobolevENorm_ne_top_of_isChartSobolev (hT2_sob j)
  have hT3_fin : ∀ j : Fin n,
      chartSobolevENorm V0_u m 2 (fun y => (Φ_neck (y 0, u_i y) - Φ_neck (y 0, 0)) (v_jet y) j) ≠ ⊤ :=
    fun j => chartSobolevENorm_ne_top_of_isChartSobolev (hT3_sob j)
  have hS1 : (∑ j : Fin n,
      (chartSobolevENorm V0_u m 2 (fun y => Φ_neck (y 0, u_g y) (v_comm y) j)).toReal) ≤
      C_mul.toReal * (c_ax * B_γ') *
        (∑ i : Fin n, (chartSobolevENorm U0_u m 2 (fun y => f y i)).toReal) := by
    rw [← ENNReal.toReal_sum fun j _ => hT1_fin j]
    have hle : (∑ j : Fin n, chartSobolevENorm V0_u m 2 (fun y => Φ_neck (y 0, u_g y) (v_comm y) j)) ≤
        C_mul * (ENNReal.ofReal (c_ax * B_γ') *
          (∑ i : Fin n, chartSobolevENorm U0_u m 2 (fun y => f y i))) :=
      hT1_bd.trans (mul_le_mul_left' hv_comm_sum C_mul)
    have hrhs_ne : C_mul * (ENNReal.ofReal (c_ax * B_γ') *
        (∑ i : Fin n, chartSobolevENorm U0_u m 2 (fun y => f y i))) ≠ ⊤ :=
      ENNReal.mul_ne_top hC_mul_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.sum_ne_top.2 fun i _ => hf_fin i))
    have htr := ENNReal.toReal_mono hrhs_ne hle
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (mul_nonneg hc_ax_pos.le hBγ'),
      ENNReal.toReal_sum fun i _ => hf_fin i, ← mul_assoc] at htr
    exact htr
  have hS2 : (∑ j : Fin n,
      (chartSobolevENorm V0_u m 2
        (fun y => (Φ_neck (y 0, u_g y) - Φ_neck (y 0, 0)) (v_jet y) j)).toReal) ≤
      C_diff.toReal * ε_u * (c_ax * B_γ) *
        (∑ p : Fin (n + (n + n)), (chartSobolevENorm U0_u m 2 (fun y => J_f y p)).toReal) := by
    rw [← ENNReal.toReal_sum fun j _ => hT2_fin j]
    have hle : (∑ j : Fin n, chartSobolevENorm V0_u m 2
        (fun y => (Φ_neck (y 0, u_g y) - Φ_neck (y 0, 0)) (v_jet y) j)) ≤
        C_diff * ENNReal.ofReal ε_u * (ENNReal.ofReal (c_ax * B_γ) *
          (∑ p : Fin (n + (n + n)), chartSobolevENorm U0_u m 2 (fun y => J_f y p))) :=
      hT2_bd.trans (mul_le_mul (mul_le_mul_left' hug_ε C_diff) hv_jet_sum (zero_le _) (zero_le _))
    have hrhs_ne : C_diff * ENNReal.ofReal ε_u * (ENNReal.ofReal (c_ax * B_γ) *
        (∑ p : Fin (n + (n + n)), chartSobolevENorm U0_u m 2 (fun y => J_f y p))) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top hC_diff_top ENNReal.ofReal_ne_top)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.sum_ne_top.2 fun p _ => hJf_fin p))
    have htr := ENNReal.toReal_mono hrhs_ne hle
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hε_u, ENNReal.toReal_ofReal (mul_nonneg hc_ax_pos.le hBγ),
      ENNReal.toReal_sum fun p _ => hJf_fin p, ← mul_assoc] at htr
    exact htr
  have hS3 : (∑ j : Fin n,
      (chartSobolevENorm V0_u m 2
        (fun y => (Φ_neck (y 0, u_i y) - Φ_neck (y 0, 0)) (v_jet y) j)).toReal) ≤
      C_diff.toReal * ε_u * (c_ax * B_γ) *
        (∑ p : Fin (n + (n + n)), (chartSobolevENorm U0_u m 2 (fun y => J_f y p)).toReal) := by
    rw [← ENNReal.toReal_sum fun j _ => hT3_fin j]
    have hle : (∑ j : Fin n, chartSobolevENorm V0_u m 2
        (fun y => (Φ_neck (y 0, u_i y) - Φ_neck (y 0, 0)) (v_jet y) j)) ≤
        C_diff * ENNReal.ofReal ε_u * (ENNReal.ofReal (c_ax * B_γ) *
          (∑ p : Fin (n + (n + n)), chartSobolevENorm U0_u m 2 (fun y => J_f y p))) :=
      hT3_bd.trans (mul_le_mul (mul_le_mul_left' hui_ε C_diff) hv_jet_sum (zero_le _) (zero_le _))
    have hrhs_ne : C_diff * ENNReal.ofReal ε_u * (ENNReal.ofReal (c_ax * B_γ) *
        (∑ p : Fin (n + (n + n)), chartSobolevENorm U0_u m 2 (fun y => J_f y p))) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top hC_diff_top ENNReal.ofReal_ne_top)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.sum_ne_top.2 fun p _ => hJf_fin p))
    have htr := ENNReal.toReal_mono hrhs_ne hle
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hε_u, ENNReal.toReal_ofReal (mul_nonneg hc_ax_pos.le hBγ),
      ENNReal.toReal_sum fun p _ => hJf_fin p, ← mul_assoc] at htr
    exact htr
  have hsum_f_nn : 0 ≤ ∑ i : Fin n, (chartSobolevENorm U0_u m 2 (fun y => f y i)).toReal :=
    Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hsum_J_nn : 0 ≤ ∑ p : Fin (n + (n + n)), (chartSobolevENorm U0_u m 2 (fun y => J_f y p)).toReal :=
    Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have htot : (∑ j : Fin n, (chartSobolevENorm V0_u m 2 (fun y => E_box y j)).toReal) ≤
      (∑ j : Fin n, (chartSobolevENorm V0_u m 2 (fun y => Φ_neck (y 0, u_g y) (v_comm y) j)).toReal) +
      (∑ j : Fin n, (chartSobolevENorm V0_u m 2
        (fun y => (Φ_neck (y 0, u_g y) - Φ_neck (y 0, 0)) (v_jet y) j)).toReal) +
      (∑ j : Fin n, (chartSobolevENorm V0_u m 2
        (fun y => (Φ_neck (y 0, u_i y) - Φ_neck (y 0, 0)) (v_jet y) j)).toReal) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => hcomp_le j
  have hC1_nn : 0 ≤ C_mul.toReal := ENNReal.toReal_nonneg
  have hC2_nn : 0 ≤ C_diff.toReal := ENNReal.toReal_nonneg
  dsimp only [C_box]
  nlinarith [mul_nonneg (mul_nonneg hc_ax_pos.le hBγ') hsum_f_nn,
    mul_nonneg (mul_nonneg (mul_nonneg hc_ax_pos.le hε_u) hBγ) hsum_J_nn]

end NeckBoxError

/-! ### 3. Real `L²`-summed 4-term assembly -/

section FourTermAssembly

theorem floerTailNorm_zero_of_box_four {S_Z : Finset ℤ}
    {val : ℝ} (hval_nn : 0 ≤ val)
    {b : ℤ → ℝ} (hb_nn : ∀ k ∈ S_Z, 0 ≤ b k)
    (hsq : val ^ 2 ≤ ∑ k ∈ S_Z, (b k) ^ 2)
    {A₁ A₂ A₃ A₄ M₁ M₂ M₃ M₄ : ℝ}
    (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (hA₃ : 0 ≤ A₃) (hA₄ : 0 ≤ A₄)
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃) (hM₄ : 0 ≤ M₄)
    {g₁ g₂ g₃ g₄ : ℤ → ℝ}
    (hb : ∀ k ∈ S_Z, b k ≤ A₁ * g₁ k + A₂ * g₂ k + A₃ * g₃ k + A₄ * g₄ k)
    (hg₁ : ∑ k ∈ S_Z, (g₁ k) ^ 2 ≤ M₁ ^ 2)
    (hg₂ : ∑ k ∈ S_Z, (g₂ k) ^ 2 ≤ M₂ ^ 2)
    (hg₃ : ∑ k ∈ S_Z, (g₃ k) ^ 2 ≤ M₃ ^ 2)
    (hg₄ : ∑ k ∈ S_Z, (g₄ k) ^ 2 ≤ M₄ ^ 2) :
    val ≤ 2 * (A₁ * M₁ + A₂ * M₂ + A₃ * M₃ + A₄ * M₄) := by
  have h4sq : ∀ x₁ x₂ x₃ x₄ : ℝ,
      (x₁ + x₂ + x₃ + x₄) ^ 2 ≤ 4 * (x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 + x₄ ^ 2) := fun x₁ x₂ x₃ x₄ => by
    nlinarith [sq_nonneg (x₁ - x₂), sq_nonneg (x₁ - x₃), sq_nonneg (x₁ - x₄),
      sq_nonneg (x₂ - x₃), sq_nonneg (x₂ - x₄), sq_nonneg (x₃ - x₄)]
  have hsum : val ^ 2 ≤
      4 * (A₁ ^ 2 * M₁ ^ 2 + A₂ ^ 2 * M₂ ^ 2 + A₃ ^ 2 * M₃ ^ 2 + A₄ ^ 2 * M₄ ^ 2) := by
    calc val ^ 2
        ≤ ∑ k ∈ S_Z, (b k) ^ 2 := hsq
      _ ≤ ∑ k ∈ S_Z, (A₁ * g₁ k + A₂ * g₂ k + A₃ * g₃ k + A₄ * g₄ k) ^ 2 := by
          refine Finset.sum_le_sum fun k hk => ?_
          nlinarith [hb k hk, hb_nn k hk]
      _ ≤ ∑ k ∈ S_Z, 4 * ((A₁ * g₁ k) ^ 2 + (A₂ * g₂ k) ^ 2 + (A₃ * g₃ k) ^ 2 + (A₄ * g₄ k) ^ 2) :=
          Finset.sum_le_sum fun k _ => h4sq _ _ _ _
      _ = 4 * (A₁ ^ 2 * (∑ k ∈ S_Z, (g₁ k) ^ 2) + A₂ ^ 2 * (∑ k ∈ S_Z, (g₂ k) ^ 2) +
            A₃ ^ 2 * (∑ k ∈ S_Z, (g₃ k) ^ 2) + A₄ ^ 2 * (∑ k ∈ S_Z, (g₄ k) ^ 2)) := by
          rw [← Finset.mul_sum]
          simp_rw [Finset.sum_add_distrib, mul_pow, ← Finset.mul_sum]
      _ ≤ 4 * (A₁ ^ 2 * M₁ ^ 2 + A₂ ^ 2 * M₂ ^ 2 + A₃ ^ 2 * M₃ ^ 2 + A₄ ^ 2 * M₄ ^ 2) := by
          have h1 := mul_le_mul_of_nonneg_left hg₁ (sq_nonneg A₁)
          have h2 := mul_le_mul_of_nonneg_left hg₂ (sq_nonneg A₂)
          have h3 := mul_le_mul_of_nonneg_left hg₃ (sq_nonneg A₃)
          have h4 := mul_le_mul_of_nonneg_left hg₄ (sq_nonneg A₄)
          linarith
  have hrhs_nn : 0 ≤ 2 * (A₁ * M₁ + A₂ * M₂ + A₃ * M₃ + A₄ * M₄) := by positivity
  have hsq_le : val ^ 2 ≤ (2 * (A₁ * M₁ + A₂ * M₂ + A₃ * M₃ + A₄ * M₄)) ^ 2 := by
    refine hsum.trans ?_
    have hnn1 : 0 ≤ A₁ * M₁ := mul_nonneg hA₁ hM₁
    have hnn2 : 0 ≤ A₂ * M₂ := mul_nonneg hA₂ hM₂
    have hnn3 : 0 ≤ A₃ * M₃ := mul_nonneg hA₃ hM₃
    have hnn4 : 0 ≤ A₄ * M₄ := mul_nonneg hA₄ hM₄
    nlinarith [mul_nonneg hnn1 hnn2, mul_nonneg hnn1 hnn3, mul_nonneg hnn1 hnn4,
      mul_nonneg hnn2 hnn3, mul_nonneg hnn2 hnn4, mul_nonneg hnn3 hnn4]
  nlinarith

end FourTermAssembly

/-! ### 4. Enlarged box `U1_u` and `C⁰(U0_u)` exponential decay -/

section SupDecay

/-- Slightly enlarged box `U1_u = (-3/4, 7/4) × (-3/4, 7/4)` containing `closure U0_u`. -/
def U1_u : Set PlaneCoord :=
  {y : PlaneCoord | -(3 / 4) < y 0 ∧ y 0 < 7 / 4 ∧ -(3 / 4) < y 1 ∧ y 1 < 7 / 4}

theorem isOpen_U1_u : IsOpen U1_u :=
  (isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
    ((isOpen_lt (EuclideanSpace.proj (0 : Fin 2)).continuous continuous_const).inter
      ((isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).inter
        (isOpen_lt (EuclideanSpace.proj (1 : Fin 2)).continuous continuous_const)))

theorem isChartRelCompact_U0_U1_u : IsChartRelCompact U0_u U1_u := by
  have hcl : closure U0_u ⊆
      {y : PlaneCoord | -(1 / 2) ≤ y 0 ∧ y 0 ≤ 3 / 2 ∧ -(1 / 2) ≤ y 1 ∧ y 1 ≤ 3 / 2} := by
    refine closure_minimal (fun y hy => ⟨hy.1.le, hy.2.1.le, hy.2.2.1.le, hy.2.2.2.le⟩) ?_
    exact (isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
      ((isClosed_le (EuclideanSpace.proj (0 : Fin 2)).continuous continuous_const).inter
        ((isClosed_le continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).inter
          (isClosed_le (EuclideanSpace.proj (1 : Fin 2)).continuous continuous_const)))
  have hbd : closure U0_u ⊆ closedBall (0 : PlaneCoord) 4 := fun y hy => by
    have h := hcl hy
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
    have hsq : ∑ i : Fin 2, ‖y i‖ ^ 2 ≤ 16 := by
      rw [Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]
      nlinarith [h.1, h.2.1, h.2.2.1, h.2.2.2]
    exact (Real.sqrt_le_sqrt hsq).trans
      (by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
  exact ⟨(isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hbd,
    fun y hy => by
      have h := hcl hy; dsimp only [Set.mem_setOf_eq] at h
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩⟩

private theorem word_restrict_u1 {U V : Set PlaneCoord} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ⊆ V) (ab : ℕ × ℕ) (f g : PlaneCoord → ℝ) (h : chartWeakDerivMulti V ab f g) :
    chartWeakDerivMulti U ab f g := by
  have h1 : ∀ {v : PlaneCoord} {p q : PlaneCoord → ℝ},
      chartWeakDeriv V v p q → chartWeakDeriv U v p q := fun {v p q} hd => by
    refine ⟨hd.1.mono_set hUV, hd.2.1.mono_set hUV, fun φ hφ => ?_⟩
    have hφV : IsChartTestFunction V φ := ⟨hφ.1, hφ.2.1, hφ.2.2.trans hUV⟩
    have hstep := hd.2.2 φ hφV
    have hzero1 : ∀ y ∉ U, p y * fderiv ℝ φ y v = 0 := fun y hy => by
      have hev : φ =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds (fun hmem => hy (hφ.2.2 hmem))] with z hz
        exact image_eq_zero_of_nmem_tsupport hz
      rw [hev.fderiv_eq, fderiv_const_apply, ContinuousLinearMap.zero_apply, mul_zero]
    have hzero2 : ∀ y ∉ U, q y * φ y = 0 := fun y hy => by
      rw [image_eq_zero_of_nmem_tsupport (fun hmem => hy (hφ.2.2 hmem)), mul_zero]
    rw [← (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => hzero1 y fun hyU => hy (hUV hyU)).trans
          (setIntegral_eq_integral_of_forall_compl_eq_zero hzero1).symm,
        ← (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => hzero2 y fun hyU => hy (hUV hyU)).trans
          (setIntegral_eq_integral_of_forall_compl_eq_zero hzero2).symm]
    exact hstep
  unfold chartWeakDerivMulti at h ⊢
  generalize chartDirectionWord ab = w at h ⊢
  induction w generalizing g with
  | nil => exact ae_mono (Measure.restrict_mono hUV le_rfl) h
  | cons v w ih => obtain ⟨h', hh', hd⟩ := h; exact ⟨h', ih _ hh', h1 hd⟩

/-- Exponential `C⁰(U0_u)` decay for any continuous `IsFloerTail m δ c_cut` function (`4 ≤ m`). -/
theorem exists_unitBox_U0_sup_le_exp_real (m : ℕ) (hm : 4 ≤ m) :
    ∃ C_sup : ℝ, 0 < C_sup ∧
      ∀ {n : ℕ} {δ c_cut : ℝ}, 0 ≤ δ →
        ∀ {h : PlaneCoord → Fin n → ℝ},
          IsFloerTail m δ c_cut h →
          ∀ (s₀ : ℝ), c_cut + 1 ≤ s₀ →
            ContinuousOn (fun y => h (y + !₂[0, s₀])) U1_u →
            ∀ y ∈ U0_u, ‖h (y + !₂[0, s₀])‖ ≤
              C_sup * Real.exp (-δ * (s₀ - 1)) * floerTailNorm m δ c_cut h := by
  obtain ⟨Ce, hCe_pos, hemb⟩ :=
    ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Topo.embed
      (k := m) isOpen_U1_u isOpen_U0_u isChartRelCompact_U0_U1_u hm
  refine ⟨Ce * Real.sqrt 3, by positivity, fun {n δ c_cut} hδ {h} hh s₀ hs₀ hcont y hy => ?_⟩
  obtain ⟨G, hG, hfin⟩ := hh
  have hU_sub : (fun z => z + !₂[0, s₀]) '' U1_u ⊆ endStrip c_cut := by
    rintro _ ⟨z, hz, rfl⟩
    show c_cut < (z + !₂[0, s₀]) 1
    have : (z + !₂[0, s₀]) 1 = z 1 + s₀ := rfl
    rw [this]; linarith [hz.2.2.1]
  have hU_open : IsOpen ((fun z => z + !₂[0, s₀]) '' U1_u) :=
    (Homeomorph.addRight !₂[0, s₀]).isOpenMap _ isOpen_U1_u
  have hB_sub : {z : PlaneCoord | 0 ≤ z 0 ∧ z 0 < 1 ∧ s₀ - 1 < z 1 ∧ z 1 < s₀ + 2} ⊆
      endPeriod c_cut := fun z hz => ⟨hz.1, hz.2.1, by linarith [hz.2.2.1]⟩
  have hQ_ne_top : Seminorm.jetQ m δ c_cut G ≠ ⊤ := by
    rw [Seminorm.floerTailJetPow_eq hG] at hfin
    exact fun h => by rw [h, ENNReal.top_pow (by norm_num)] at hfin; exact lt_irrefl ⊤ hfin
  have hband : ∀ (g : PlaneCoord → ℝ≥0∞), Function.Periodic g (planeDir 0) →
      (∫⁻ z in U1_u, g (z + !₂[0, s₀])) ≤
        3 * ∫⁻ z in {z : PlaneCoord | 0 ≤ z 0 ∧ z 0 < 1 ∧ s₀ - 1 < z 1 ∧ z 1 < s₀ + 2}, g z := by
    intro g hg_per
    have hmp := measurePreserving_add_right volume !₂[0, s₀]
    have hme := (Homeomorph.addRight !₂[0, s₀]).measurableEmbedding
    have h1 : (∫⁻ z in U1_u, g (z + !₂[0, s₀])) =
        ∫⁻ z in (fun z => z + !₂[0, s₀]) '' U1_u, g z := by
      rw [← hmp.setLIntegral_comp_preimage_emb hme g _,
        Set.preimage_image_eq U1_u (add_left_injective _)]
    rw [h1]
    let B : Set PlaneCoord :=
      {z : PlaneCoord | 0 ≤ z 0 ∧ z 0 < 1 ∧ s₀ - 1 < z 1 ∧ z 1 < s₀ + 2}
    let B_m1 : Set PlaneCoord := (fun z => z + (-planeDir 0)) '' B
    let B_p1 : Set PlaneCoord := (fun z => z + planeDir 0) '' B
    have hsub : (fun z => z + !₂[0, s₀]) '' U1_u ⊆ B_m1 ∪ (B ∪ B_p1) := by
      rintro _ ⟨z, hz, rfl⟩
      have hz0 : (z + !₂[0, s₀]) 0 = z 0 := by simp
      have hz1 : (z + !₂[0, s₀]) 1 = z 1 + s₀ := rfl
      have hz1_lo : s₀ - 1 < z 1 + s₀ := by linarith [hz.2.2.1]
      have hz1_hi : z 1 + s₀ < s₀ + 2 := by linarith [hz.2.2.2]
      by_cases hlt0 : z 0 < 0
      · left
        refine ⟨(z + !₂[0, s₀]) + planeDir 0, ⟨?_, ?_, ?_, ?_⟩, by abel⟩
        · simp [planeDir]; linarith [hz.1]
        · simp [planeDir]; linarith
        · simp [planeDir, hz1]; exact hz1_lo
        · simp [planeDir, hz1]; exact hz1_hi
      · by_cases hlt1 : z 0 < 1
        · right; left
          exact ⟨by dsimp only; rw [hz0]; exact not_lt.1 hlt0,
            by dsimp only; rw [hz0]; exact hlt1,
            by dsimp only; rw [hz1]; exact hz1_lo,
            by dsimp only; rw [hz1]; exact hz1_hi⟩
        · right; right
          refine ⟨(z + !₂[0, s₀]) - planeDir 0, ⟨?_, ?_, ?_, ?_⟩, by abel⟩
          · simp [planeDir]; linarith [not_lt.1 hlt1]
          · simp [planeDir]; linarith [hz.2.1]
          · simp [planeDir, hz1]; exact hz1_lo
          · simp [planeDir, hz1]; exact hz1_hi
    have hm1 : (∫⁻ z in B_m1, g z) = ∫⁻ z in B, g z := by
      have hmp0 := measurePreserving_add_right volume (-planeDir 0)
      have hme0 := (Homeomorph.addRight (-planeDir 0)).measurableEmbedding
      rw [← hmp0.setLIntegral_comp_preimage_emb hme0 g _,
        Set.preimage_image_eq B (add_left_injective _)]
      exact lintegral_congr fun z => by simpa [add_assoc] using (hg_per (z + (-planeDir 0))).symm
    have hp1 : (∫⁻ z in B_p1, g z) = ∫⁻ z in B, g z := by
      have hmp0 := measurePreserving_add_right volume (planeDir 0)
      have hme0 := (Homeomorph.addRight (planeDir 0)).measurableEmbedding
      rw [← hmp0.setLIntegral_comp_preimage_emb hme0 g _,
        Set.preimage_image_eq B (add_left_injective _)]
      exact lintegral_congr fun z => hg_per z
    calc (∫⁻ z in (fun z => z + !₂[0, s₀]) '' U1_u, g z)
        ≤ ∫⁻ z in B_m1 ∪ (B ∪ B_p1), g z := lintegral_mono_set hsub
      _ ≤ (∫⁻ z in B_m1, g z) + ((∫⁻ z in B, g z) + ∫⁻ z in B_p1, g z) :=
          (lintegral_union_le _ _ _).trans (add_le_add_left (lintegral_union_le _ _ _) _)
      _ = 3 * ∫⁻ z in B, g z := by rw [hm1, hp1]; ring
  have hft_nn : 0 ≤ floerTailNorm m δ c_cut h := by
    unfold floerTailNorm; exact ENNReal.toReal_nonneg
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCe_pos.le (Real.sqrt_nonneg 3))
    (Real.exp_pos _).le) hft_nn)]
  intro i
  have hcoord_pow : (∑ ab ∈ chartMultiIndices m,
        ∫⁻ z in U1_u, ENNReal.ofReal ((G i ab (z + !₂[0, s₀])) ^ 2)) ≤
      ENNReal.ofReal (3 * Real.exp (-(2 * δ * (s₀ - 1)))) * (Seminorm.jetQ m δ c_cut G) ^ 2 := by
    have hterm : ∀ ab ∈ chartMultiIndices m,
        (∫⁻ z in U1_u, ENNReal.ofReal ((G i ab (z + !₂[0, s₀])) ^ 2)) ≤
        ENNReal.ofReal (3 * Real.exp (-(2 * δ * (s₀ - 1)))) *
          ∫⁻ z in endPeriod c_cut, ENNReal.ofReal ((G i ab z) ^ 2 * Real.exp (2 * δ * z 1)) := by
      intro ab hab
      have hper : Function.Periodic (fun z => ENNReal.ofReal ((G i ab z) ^ 2)) (planeDir 0) :=
        fun z => by dsimp only; rw [(hG i ab hab).2.1 z]
      refine (hband _ hper).trans ?_
      rw [ENNReal.ofReal_mul (by norm_num), mul_assoc, show ENNReal.ofReal 3 = 3 by norm_num]
      refine mul_le_mul_left' ?_ 3
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine (lintegral_mono_ae ?_).trans (lintegral_mono_set hB_sub)
      have hB_meas : MeasurableSet
          {z : PlaneCoord | 0 ≤ z 0 ∧ z 0 < 1 ∧ s₀ - 1 < z 1 ∧ z 1 < s₀ + 2} :=
        (isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).measurableSet.inter
          ((isOpen_lt (EuclideanSpace.proj (0 : Fin 2)).continuous continuous_const).measurableSet.inter
            ((isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).measurableSet.inter
              (isOpen_lt (EuclideanSpace.proj (1 : Fin 2)).continuous continuous_const).measurableSet))
      filter_upwards [ae_restrict_mem hB_meas] with z hz
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
      refine ENNReal.ofReal_le_ofReal ?_
      have hexp : 1 ≤ Real.exp (-(2 * δ * (s₀ - 1))) * Real.exp (2 * δ * z 1) := by
        rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith [hz.2.2.1])
      nlinarith [sq_nonneg (G i ab z)]
    calc (∑ ab ∈ chartMultiIndices m, ∫⁻ z in U1_u, ENNReal.ofReal ((G i ab (z + !₂[0, s₀])) ^ 2))
        ≤ ∑ ab ∈ chartMultiIndices m, ENNReal.ofReal (3 * Real.exp (-(2 * δ * (s₀ - 1)))) *
            ∫⁻ z in endPeriod c_cut, ENNReal.ofReal ((G i ab z) ^ 2 * Real.exp (2 * δ * z 1)) :=
          Finset.sum_le_sum hterm
      _ = ENNReal.ofReal (3 * Real.exp (-(2 * δ * (s₀ - 1)))) *
            ∑ ab ∈ chartMultiIndices m,
              ∫⁻ z in endPeriod c_cut, ENNReal.ofReal ((G i ab z) ^ 2 * Real.exp (2 * δ * z 1)) := by
          rw [← Finset.mul_sum]
      _ ≤ ENNReal.ofReal (3 * Real.exp (-(2 * δ * (s₀ - 1)))) * (Seminorm.jetQ m δ c_cut G) ^ 2 := by
          refine mul_le_mul_left' ?_ _
          rw [← Seminorm.floerTailJetPow_eq hG]
          exact Finset.single_le_sum
            (f := fun j : Fin n => ∑ ab ∈ chartMultiIndices m,
              ∫⁻ z in endPeriod c_cut, ENNReal.ofReal ((G j ab z) ^ 2 * Real.exp (2 * δ * z 1)))
            (fun _ _ => zero_le _) (Finset.mem_univ i)
  have hjet : HasChartWeakJet U1_u m 2 (fun z => h (z + !₂[0, s₀]) i)
      (fun ab z => G i ab (z + !₂[0, s₀])) := fun ab hab => by
    have hG_box := chartWeakDerivMulti_translate isOpen_U1_u !₂[0, s₀] ab
      (word_restrict_u1 hU_open (isOpen_endStrip c_cut) hU_sub ab _ _ (hG i ab hab).1)
    have hmp : MeasurePreserving (fun z : PlaneCoord => z + !₂[0, s₀])
        (volume.restrict U1_u) (volume.restrict ((fun z => z + !₂[0, s₀]) '' U1_u)) := by
      have := (measurePreserving_add_right volume !₂[0, s₀]).restrict_preimage_emb
        (Homeomorph.addRight !₂[0, s₀]).measurableEmbedding ((fun z => z + !₂[0, s₀]) '' U1_u)
      rwa [Set.preimage_image_eq U1_u (add_left_injective _)] at this
    refine ⟨hG_box,
      ((hG i ab hab).2.2.mono_measure (Measure.restrict_mono hU_sub le_rfl)).comp_measurePreserving hmp, ?_⟩
    rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [h2]
    refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_
    have hrew : (∫⁻ z in U1_u, ‖G i ab (z + !₂[0, s₀])‖ₑ ^ (2 : ℝ)) =
        ∫⁻ z in U1_u, ENNReal.ofReal ((G i ab (z + !₂[0, s₀])) ^ 2) := by
      refine lintegral_congr fun z => ?_
      rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_two, sq_abs]
    rw [hrew]
    exact (lt_of_le_of_lt ((Finset.single_le_sum (fun _ _ => zero_le _) hab).trans hcoord_pow)
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.pow_lt_top hQ_ne_top.lt_top 2))).ne
  have hen : chartSobolevENorm U1_u m 2 (fun z => h (z + !₂[0, s₀]) i) ≤
      ENNReal.ofReal (Real.sqrt 3 * Real.exp (-δ * (s₀ - 1)) * floerTailNorm m δ c_cut h) := by
    have hpow_le : chartSobolevNormPow U1_u m 2 (fun z => h (z + !₂[0, s₀]) i) ≤
        ENNReal.ofReal (3 * Real.exp (-(2 * δ * (s₀ - 1)))) * (Seminorm.jetQ m δ c_cut G) ^ 2 := by
      unfold chartSobolevNormPow
      refine (iInf_le_of_le (fun ab z => G i ab (z + !₂[0, s₀])) (iInf_le _ hjet)).trans ?_
      unfold chartJetNormPow
      have hrew : ∀ ab ∈ chartMultiIndices m,
          (∫⁻ x in U1_u, ((‖(fun ab z => G i ab (z + !₂[0, s₀])) ab x‖₊ : ℝ≥0∞) ^ (2 : ℝ≥0∞).toReal)) =
          ∫⁻ z in U1_u, ENNReal.ofReal ((G i ab (z + !₂[0, s₀])) ^ 2) := fun ab _ => by
        have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
        rw [h2]; refine lintegral_congr fun z => ?_
        change ‖G i ab (z + !₂[0, s₀])‖ₑ ^ (2 : ℝ) = _
        rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2),
          Real.rpow_two, sq_abs]
      rw [Finset.sum_congr rfl hrew]; exact hcoord_pow
    unfold chartSobolevENorm
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [h2]
    have hr := ENNReal.rpow_le_rpow hpow_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul] at hr
    norm_num at hr
    have hsq : ENNReal.ofReal (3 * Real.exp (-(2 * δ * (s₀ - 1)))) ^ (1 / 2 : ℝ) =
        ENNReal.ofReal (Real.sqrt 3 * Real.exp (-δ * (s₀ - 1))) := by
      rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) (by norm_num)]
      congr 1
      rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num), ← Real.exp_half]
      congr 2; ring
    rw [hsq, ← ENNReal.ofReal_toReal hQ_ne_top,
      ← ENNReal.ofReal_mul (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le),
      ← Seminorm.floerTailNorm_eq hG] at hr
    exact hr
  have hcont_i : ContinuousOn (fun z => h (z + !₂[0, s₀]) i) U1_u :=
    (continuous_apply i).comp_continuousOn hcont
  have hpt := hemb (fun z => h (z + !₂[0, s₀]) i) hcont_i
    (Real.sqrt 3 * Real.exp (-δ * (s₀ - 1)) * floerTailNorm m δ c_cut h)
    (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le) ENNReal.toReal_nonneg)
    hen y hy
  simpa only [Real.norm_eq_abs, mul_assoc] using hpt

end SupDecay

/-! ### 5. Compact target set `neckK` for `Φ_neck` on `U0_u` -/

section NeckCompact

def neckK (n : ℕ) (ρ : ℝ) : Set (ℝ × (Fin (n + (n + n)) → ℝ)) :=
  Set.Icc (-(1 / 2 : ℝ)) (3 / 2) ×ˢ closedBall (0 : Fin (n + (n + n)) → ℝ) ρ

theorem isCompact_neckK (n : ℕ) (ρ : ℝ) : IsCompact (neckK n ρ) :=
  isCompact_Icc.prod (isCompact_closedBall _ _)

theorem neckK_zero (n : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∀ q ∈ neckK n ρ, (q.1, (0 : Fin (n + (n + n)) → ℝ)) ∈ neckK n ρ := fun q hq =>
  ⟨hq.1, mem_closedBall_self hρ⟩

theorem neckK_subset_W {n : ℕ} {ρ : ℝ}
    {W_neck : Set (ℝ × (Fin (n + (n + n)) → ℝ))}
    (hW : ∀ q : ℝ × (Fin (n + (n + n)) → ℝ),
      ‖FloerOperatorBound.RegularityLocal.leftCLM n (n + n) q.2‖ ≤ ρ → q ∈ W_neck) :
    neckK n ρ ⊆ W_neck := fun q hq => by
  apply hW q
  have hq_norm : ‖q.2‖ ≤ ρ := mem_closedBall_zero_iff.mp hq.2
  have hle : ‖FloerOperatorBound.RegularityLocal.leftCLM n (n + n) q.2‖ ≤ ‖q.2‖ := by
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro i
    change ‖q.2 (Fin.castAdd (n + n) i)‖ ≤ ‖q.2‖
    exact norm_le_pi_norm q.2 (Fin.castAdd (n + n) i)
  exact hle.trans hq_norm

theorem mem_neckK_of_norm_le {n : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    {u : PlaneCoord → Fin (n + (n + n)) → ℝ}
    (hu : ∀ y ∈ U0_u, ‖u y‖ ≤ ρ) :
    ∀ y ∈ U0_u, ∀ s ∈ Set.Icc (0 : ℝ) 1, (y 0, s • u y) ∈ neckK n ρ := fun y hy s hs => by
  refine ⟨⟨hy.1.le, hy.2.1.le⟩, ?_⟩
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
  calc s * ‖u y‖ ≤ 1 * ρ := mul_le_mul hs.2 (hu y hy) (norm_nonneg _) zero_le_one
    _ = ρ := one_mul ρ

end NeckCompact

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.SurjRightInvReg
end
