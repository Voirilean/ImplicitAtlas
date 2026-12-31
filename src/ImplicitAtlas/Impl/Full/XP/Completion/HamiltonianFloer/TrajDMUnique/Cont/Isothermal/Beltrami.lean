import ImplicitAtlas.Impl.Full.GW.GromovLocal.Regularity.Smooth.Cauchy
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Beltrami equation with continuous parameter dependence

Using the Cauchy and Beurling operators (`cauchyOps 1`) already verified in
`ImplicitAtlas.Impl.Full.GW.GromovLocal.Regularity.Smooth.Cauchy`, we solve the
compactly supported Beltrami equation `∂̄ F_y = ν_y ∂ F_y` in `C^{0,1/2}` for a
smooth parameter-dependent Beltrami coefficient `μ : E × ℂ → ℂ` vanishing at
`(y₀, 0)`, obtaining global `C¹` bi-Lipschitz diffeomorphisms `F_y : ℂ → ℂ`
with `F_y 0 = 0` and jointly continuous inverses `H_y : ℂ → ℂ`.
-/

noncomputable section

open Set Metric Complex Filter Topology
open scoped ContDiff
open ImplicitAtlas.Impl.Full.GW.GromovLocal.Regularity.Smooth

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMUnique.Cont.Isothermal

/-! ### Isometric identification `ℂ ≃ Cn 1` -/

/-- Complex-linear isometry `ℂ → Cn 1`. -/
def toC1 (z : ℂ) : Cn 1 :=
  (EuclideanSpace.equiv (Fin 1) ℂ).symm (fun _ => z)

/-- Complex-linear isometry `Cn 1 → ℂ`. -/
def ofC1 (v : Cn 1) : ℂ := v 0

@[simp] lemma ofC1_toC1 (z : ℂ) : ofC1 (toC1 z) = z := rfl

@[simp] lemma toC1_ofC1 (v : Cn 1) : toC1 (ofC1 v) = v := by
  ext i
  fin_cases i
  rfl

lemma norm_toC1 (z : ℂ) : ‖toC1 z‖ = ‖z‖ := by
  rw [EuclideanSpace.norm_eq]
  simp [toC1]

lemma norm_ofC1 (v : Cn 1) : ‖ofC1 v‖ = ‖v‖ := by
  rw [← norm_toC1 (ofC1 v), toC1_ofC1]

/-- Continuous `ℝ`-linear map `ℂ →L[ℝ] Cn 1`. -/
def toC1L : ℂ →L[ℝ] Cn 1 :=
  { toFun := toC1
    map_add' := fun x y => by ext i; fin_cases i; rfl
    map_smul' := fun r x => by ext i; fin_cases i; simp [toC1]
    cont := by
      have h : Continuous (fun z : ℂ => (fun _ : Fin 1 => z)) := continuous_pi fun _ => continuous_id
      exact (EuclideanSpace.equiv (Fin 1) ℂ).symm.continuous.comp h }

/-- Continuous `ℝ`-linear map `Cn 1 →L[ℝ] ℂ`. -/
def ofC1L : Cn 1 →L[ℝ] ℂ :=
  { toFun := ofC1
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    cont := (EuclideanSpace.proj (0 : Fin 1)).continuous }

@[simp] lemma toC1L_apply (z : ℂ) : toC1L z = toC1 z := rfl
@[simp] lemma ofC1L_apply (v : Cn 1) : ofC1L v = ofC1 v := rfl
@[simp] lemma toC1_zero : toC1 0 = 0 := toC1L.map_zero

lemma norm_toC1L_le : ‖toC1L‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
  rw [one_mul, toC1L_apply, norm_toC1]

lemma norm_ofC1L_le : ‖ofC1L‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [one_mul, ofC1L_apply, norm_ofC1]

lemma toC1_smul_I (z : ℂ) : toC1 (Complex.I * z) = Complex.I • toC1 z := by
  ext i
  fin_cases i
  simp [toC1]

lemma ofC1_smul_I (v : Cn 1) : ofC1 (Complex.I • v) = Complex.I * ofC1 v := by
  simp [ofC1]

/-- Scalar Cauchy transform on `ℂ → ℂ` via `cauchyOps 1`. -/
def cauchyC (w : ℂ → ℂ) (z : ℂ) : ℂ :=
  ofC1 ((cauchyOps 1).T (fun ζ => toC1 (w ζ)) z)

/-- Scalar Beurling transform on `ℂ → ℂ` via `cauchyOps 1`. -/
def beurlingC (w : ℂ → ℂ) (z : ℂ) : ℂ :=
  ofC1 ((cauchyOps 1).S (fun ζ => toC1 (w ζ)) z)

/-- `HolBd` transfers along `toC1` with the same constant. -/
lemma holBd_toC1 {α C : ℝ} {w : ℂ → ℂ} (hw : HolBd α w C) :
    HolBd α (fun z => toC1 (w z)) C := by
  refine ⟨hw.nonneg, fun z => ?_, fun z ζ => ?_⟩
  · rw [norm_toC1]; exact hw.bound z
  · rw [show toC1 (w z) - toC1 (w ζ) = toC1 (w z - w ζ) from (toC1L.map_sub _ _).symm, norm_toC1]
    exact hw.holder z ζ

/-- `HolBd` transfers along `ofC1` with the same constant. -/
lemma holBd_ofC1 {α C : ℝ} {w : ℂ → Cn 1} (hw : HolBd α w C) :
    HolBd α (fun z => ofC1 (w z)) C := by
  refine ⟨hw.nonneg, fun z => ?_, fun z ζ => ?_⟩
  · rw [norm_ofC1]; exact hw.bound z
  · rw [show ofC1 (w z) - ofC1 (w ζ) = ofC1 (w z - w ζ) from (ofC1L.map_sub _ _).symm, norm_ofC1]
    exact hw.holder z ζ

/-- Admissibility for `toC1 ∘ w` from scalar `HolBd` and support in `closedBall 0 3`. -/
lemma adm_toC1 {w : ℂ → ℂ} {C : ℝ} (hw : HolBd (1/2) w C) (hsupp : ∀ z, 3 < ‖z‖ → w z = 0) :
    Adm (1/2) (fun z => toC1 (w z)) C 3 :=
  ⟨by norm_num, by norm_num, by norm_num, holBd_toC1 hw, fun z hz => by
    rw [hsupp z hz]; exact toC1L.map_zero⟩

lemma beurlingC_sub {w₁ w₂ : ℂ → ℂ} {C₁ C₂ : ℝ}
    (h₁ : HolBd (1/2) w₁ C₁) (hs₁ : ∀ z, 3 < ‖z‖ → w₁ z = 0)
    (h₂ : HolBd (1/2) w₂ C₂) (hs₂ : ∀ z, 3 < ‖z‖ → w₂ z = 0) (z : ℂ) :
    beurlingC (fun ζ => w₁ ζ - w₂ ζ) z = beurlingC w₁ z - beurlingC w₂ z := by
  unfold beurlingC
  have hsub := (cauchyOps 1).S_sub (adm_toC1 h₁ hs₁) (adm_toC1 h₂ hs₂) z
  have hfun : (fun ζ => toC1 (w₁ ζ - w₂ ζ)) = (fun ζ => toC1 (w₁ ζ) - toC1 (w₂ ζ)) := by
    funext ζ; exact toC1L.map_sub _ _
  rw [hfun, hsub]
  rfl

lemma beurlingC_zero (z : ℂ) : beurlingC (fun _ => 0) z = 0 := by
  unfold beurlingC
  have h0 : HolBd (1/2) (fun _ : ℂ => (0 : ℂ)) 0 := by
    simpa using holBd_const (α := (1/2 : ℝ)) (0 : ℂ)
  have hsmul := (cauchyOps 1).S_smul (adm_toC1 h0 (fun _ _ => rfl)) 0 z
  have hfun : (fun _ : ℂ => toC1 (0 : ℂ)) = (fun x : ℂ => (0 : ℝ) • toC1 (0 : ℂ)) := by
    funext _; simp
  rw [hfun, hsmul, zero_smul]
  rfl

lemma contDiff_cauchyC {w : ℂ → ℂ} {C : ℝ} (hw : HolBd (1/2) w C)
    (hs : ∀ z, 3 < ‖z‖ → w z = 0) : ContDiff ℝ 1 (cauchyC w) :=
  ofC1L.contDiff.comp ((cauchyOps 1).contDiff (adm_toC1 hw hs))

lemma fderiv_cauchyC_one {w : ℂ → ℂ} {C : ℝ} (hw : HolBd (1/2) w C)
    (hs : ∀ z, 3 < ‖z‖ → w z = 0) (z : ℂ) :
    fderiv ℝ (cauchyC w) z 1 = beurlingC w z + w z := by
  have hd : Differentiable ℝ ((cauchyOps 1).T (fun ζ => toC1 (w ζ))) :=
    ((cauchyOps 1).contDiff (adm_toC1 hw hs)).differentiable le_rfl
  change pd 1 (fun ζ => ofC1L ((cauchyOps 1).T (fun x => toC1 (w x)) ζ)) z = _
  rw [pd_clm 1 ofC1L hd]
  dsimp only
  rw [(cauchyOps 1).pd_one (adm_toC1 hw hs) z, ofC1L.map_add]
  simp [beurlingC, ofC1L]

lemma fderiv_cauchyC_I {w : ℂ → ℂ} {C : ℝ} (hw : HolBd (1/2) w C)
    (hs : ∀ z, 3 < ‖z‖ → w z = 0) (z : ℂ) :
    fderiv ℝ (cauchyC w) z Complex.I = Complex.I * (beurlingC w z - w z) := by
  have hd : Differentiable ℝ ((cauchyOps 1).T (fun ζ => toC1 (w ζ))) :=
    ((cauchyOps 1).contDiff (adm_toC1 hw hs)).differentiable le_rfl
  change pd Complex.I (fun ζ => ofC1L ((cauchyOps 1).T (fun x => toC1 (w x)) ζ)) z = _
  rw [pd_clm Complex.I ofC1L hd]
  dsimp only
  rw [(cauchyOps 1).pd_I (adm_toC1 hw hs) z]
  simp only [ofC1L_apply, ofC1_smul_I]
  rw [show ofC1 ((cauchyOps 1).S (fun z => toC1 (w z)) z - toC1 (w z)) =
    ofC1 ((cauchyOps 1).S (fun z => toC1 (w z)) z) - ofC1 (toC1 (w z)) from ofC1L.map_sub _ _]
  simp [beurlingC]

lemma norm_cauchyC_sub_le {w₁ w₂ : ℂ → ℂ} {C₁ C₂ D : ℝ}
    (h₁ : HolBd (1/2) w₁ C₁) (hs₁ : ∀ z, 3 < ‖z‖ → w₁ z = 0)
    (h₂ : HolBd (1/2) w₂ C₂) (hs₂ : ∀ z, 3 < ‖z‖ → w₂ z = 0)
    (hD : 0 ≤ D) (hdiff : ∀ z, ‖w₁ z - w₂ z‖ ≤ D) (z : ℂ) :
    ‖cauchyC w₁ z - cauchyC w₂ z‖ ≤ 9 * D := by
  have hcont : ∀ (w : ℂ → ℂ) (C : ℝ), HolBd (1/2) w C → (∀ ζ, 3 < ‖ζ‖ → w ζ = 0) →
      Continuous (fun ζ => toC1 (w ζ)) ∧ HasCompactSupport (fun ζ => toC1 (w ζ)) := by
    intro w C hw hs
    have hcont_w : Continuous w := by
      rw [continuous_iff_continuousAt]
      intro z₀
      rw [Metric.continuousAt_iff]
      intro ε hε
      rcases eq_or_lt_of_le hw.nonneg with hC0 | hCpos
      · refine ⟨1, zero_lt_one, fun ζ _ => ?_⟩
        rw [dist_eq_norm]
        have := hw.holder ζ z₀
        rw [← hC0, zero_mul] at this
        linarith
      · refine ⟨(ε / C) ^ (2 : ℝ), Real.rpow_pos_of_pos (div_pos hε hCpos) _, fun ζ hζ => ?_⟩
        rw [dist_eq_norm] at hζ ⊢
        have h1 : ‖ζ - z₀‖ ^ (1/2 : ℝ) < ε / C := by
          have h2 : ((ε / C) ^ (2 : ℝ)) ^ (1/2 : ℝ) = ε / C := by
            rw [← Real.rpow_mul (div_pos hε hCpos).le]
            norm_num
          rw [← h2]
          exact Real.rpow_lt_rpow (norm_nonneg _) hζ (by norm_num)
        calc ‖w ζ - w z₀‖ ≤ C * ‖ζ - z₀‖ ^ (1/2 : ℝ) := hw.holder ζ z₀
          _ < C * (ε / C) := mul_lt_mul_of_pos_left h1 hCpos
          _ = ε := mul_div_cancel₀ ε hCpos.ne'
    refine ⟨toC1L.continuous.comp hcont_w, HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : ℂ) 3) fun ζ hζ => ?_⟩
    rw [mem_closedBall, dist_zero_right]
    by_contra hlt
    push_neg at hlt
    exact hζ (by simp [hs ζ hlt, toC1L.map_zero])
  obtain ⟨hc1, hs1⟩ := hcont w₁ C₁ h₁ hs₁
  obtain ⟨hc2, hs2⟩ := hcont w₂ C₂ h₂ hs₂
  have hsub := cauchy_sub hc1 hs1 hc2 hs2 z
  change ‖ofC1 (cauchy (fun ζ => toC1 (w₁ ζ)) z) - ofC1 (cauchy (fun ζ => toC1 (w₂ ζ)) z)‖ ≤ 9 * D
  rw [show ofC1 (cauchy (fun ζ => toC1 (w₁ ζ)) z) - ofC1 (cauchy (fun ζ => toC1 (w₂ ζ)) z) =
    ofC1 (cauchy (fun ζ => toC1 (w₁ ζ)) z - cauchy (fun ζ => toC1 (w₂ ζ)) z) from rfl,
    ← hsub, norm_ofC1]
  have hbd := norm_cauchy_le (f := fun x => toC1 (w₁ x) - toC1 (w₂ x))
    (M := D) (R := 3) (by norm_num) hD
    (fun ζ => by
      dsimp only
      rw [show toC1 (w₁ ζ) - toC1 (w₂ ζ) = toC1 (w₁ ζ - w₂ ζ) from (toC1L.map_sub _ _).symm,
        norm_toC1]
      exact hdiff ζ)
    (fun ζ hζ => by dsimp only; rw [hs₁ ζ hζ, hs₂ ζ hζ, sub_self]) z
  linarith

/-! ### `HolBd` multiplication and Cauchy completeness -/

lemma holBd_mul {α C D : ℝ} {f g : ℂ → ℂ} (hf : HolBd α f C) (hg : HolBd α g D) :
    HolBd α (fun z => f z * g z) (2 * C * D) := by
  let B : ℂ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ
  have hB : ‖B‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
    rw [one_mul, ContinuousLinearMap.mul_apply', norm_mul]
  refine (HolBd.bilin B hf hg).mono ?_
  have hCD : 0 ≤ C * D := mul_nonneg hf.nonneg hg.nonneg
  have h1 : 2 * ‖B‖ * C * D ≤ 2 * 1 * C * D := by
    have : 2 * ‖B‖ ≤ 2 * 1 := by linarith
    calc 2 * ‖B‖ * C * D = (2 * ‖B‖) * (C * D) := by ring
      _ ≤ (2 * 1) * (C * D) := mul_le_mul_of_nonneg_right this hCD
      _ = 2 * 1 * C * D := by ring
  linarith

lemma holBd_sub {α C D : ℝ} {f g : ℂ → ℂ} (hf : HolBd α f C) (hg : HolBd α g D) :
    HolBd α (fun z => f z - g z) (C + D) := by
  have hneg : HolBd α (fun z => -g z) D :=
    ⟨hg.nonneg, fun z => by simpa using hg.bound z, fun z w => by
      rw [show (-g z) - (-g w) = -(g z - g w) by ring, norm_neg]
      exact hg.holder z w⟩
  simpa only [sub_eq_add_neg] using hf.add hneg

lemma holBd_of_tendsto {α C : ℝ} {f : ℕ → ℂ → ℂ} {g : ℂ → ℂ}
    (hC : 0 ≤ C) (hf : ∀ k, HolBd α (f k) C)
    (ht : ∀ z, Tendsto (fun k => f k z) atTop (𝓝 (g z))) :
    HolBd α g C := by
  refine ⟨hC, fun z => ?_, fun z w => ?_⟩
  · exact le_of_tendsto (ht z).norm (Eventually.of_forall fun k => (hf k).bound z)
  · exact le_of_tendsto ((ht z).sub (ht w)).norm (Eventually.of_forall fun k => (hf k).holder z w)

/-- Geometric series limit in `HolBd (1/2)`. -/
lemma exists_holBd_limit {w : ℕ → ℂ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hw0 : w 0 = fun _ => 0)
    (hδ : ∀ k, HolBd (1/2) (fun z => w (k + 1) z - w k z) (C * (1/2 : ℝ) ^ k)) :
    ∃ g : ℂ → ℂ, HolBd (1/2) g (2 * C) ∧
      ∀ k, HolBd (1/2) (fun z => g z - w k z) (2 * C * (1/2 : ℝ) ^ k) := by
  have hcau : ∀ z, CauchySeq (fun k => w k z) := fun z =>
    cauchySeq_of_le_geometric (1/2) C (by norm_num) fun k => by
      rw [dist_eq_norm, norm_sub_rev]
      exact (hδ k).bound z
  choose g hg using fun z => cauchySeq_tendsto_of_complete (hcau z)
  have hsum : ∀ k m, HolBd (1/2) (fun z => w (k + m) z - w k z) (2 * C * (1/2 : ℝ) ^ k) := by
    intro k m
    have htele : ∀ j, HolBd (1/2) (fun z => w (k + j) z - w k z)
        (C * (1/2 : ℝ) ^ k * (2 - 2 * (1/2 : ℝ) ^ j)) := by
      intro j
      induction j with
      | zero =>
        simp only [add_zero, sub_self, pow_zero, mul_one, sub_self, mul_zero]
        simpa using holBd_const (α := (1/2 : ℝ)) (0 : ℂ)
      | succ j ih =>
        have heq : (fun z => w (k + (j + 1)) z - w k z) =
            (fun z => (w (k + j + 1) z - w (k + j) z) + (w (k + j) z - w k z)) := by
          funext z; ring
        rw [heq]
        refine ((hδ (k + j)).add ih).mono ?_
        rw [pow_add, pow_succ]
        ring_nf
        exact le_rfl
    refine (htele m).mono ?_
    have h1 : 0 ≤ C * (1/2 : ℝ) ^ k := by positivity
    have h2 : 0 ≤ (1/2 : ℝ) ^ m := by positivity
    nlinarith
  have htail : ∀ k, HolBd (1/2) (fun z => g z - w k z) (2 * C * (1/2 : ℝ) ^ k) := fun k => by
    refine holBd_of_tendsto (by positivity) (fun m => hsum k m) fun z => ?_
    simpa only [Function.comp_apply, add_comm k] using
      ((hg z).comp (tendsto_add_atTop_nat k)).sub tendsto_const_nhds
  refine ⟨g, ?_, htail⟩
  simpa [hw0] using htail 0

/-! ### Solving the scalar Beltrami fixed-point equation `g = ν * (1 + S g)` -/

/-- Solving `g = ν * (1 + beurlingC g)` in `HolBd (1/2)` for small compactly supported `ν`,
with Lipschitz dependence on `ν`. -/
lemma solve_beltrami_fixed :
    ∃ K : ℝ, 0 ≤ K ∧
      (∀ (w : ℂ → ℂ) (C : ℝ), HolBd (1/2) w C → (∀ z, 3 < ‖z‖ → w z = 0) →
        HolBd (1/2) (beurlingC w) (K * C)) ∧
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ 8 * (1 + K) * ε₀ ≤ 1/2 ∧
        ∀ (ν : ℂ → ℂ), HolBd (1/2) ν ε₀ → (∀ z, 3 < ‖z‖ → ν z = 0) →
          ∃ g : ℂ → ℂ,
            HolBd (1/2) g (4 * ε₀) ∧
            (∀ z, 3 < ‖z‖ → g z = 0) ∧
            (∀ z, g z = ν z * (1 + beurlingC g z)) ∧
            ∀ (ν' : ℂ → ℂ) (g' : ℂ → ℂ) (D : ℝ),
              HolBd (1/2) ν' ε₀ → (∀ z, 3 < ‖z‖ → ν' z = 0) →
              HolBd (1/2) g' (4 * ε₀) → (∀ z, 3 < ‖z‖ → g' z = 0) →
              (∀ z, g' z = ν' z * (1 + beurlingC g' z)) →
              HolBd (1/2) (fun z => ν z - ν' z) D →
              HolBd (1/2) (fun z => g z - g' z) (4 * (1 + 4 * K * ε₀) * D) := by
  obtain ⟨K, hK, hS⟩ := (cauchyOps 1).S_bound (1/2) 3 (by norm_num) (by norm_num) (by norm_num)
  have hSK : ∀ (w : ℂ → ℂ) (C : ℝ), HolBd (1/2) w C → (∀ z, 3 < ‖z‖ → w z = 0) →
      HolBd (1/2) (beurlingC w) (K * C) := fun w C hw hs =>
    holBd_ofC1 (hS (fun z => toC1 (w z)) C (adm_toC1 hw hs))
  have hden : (0 : ℝ) < 16 * (1 + K) := by positivity
  set ε₀ : ℝ := (16 * (1 + K))⁻¹
  have hε₀ : 0 < ε₀ := inv_pos.mpr hden
  have h8Kε : 8 * (1 + K) * ε₀ ≤ 1/2 := by
    have : ε₀ * (16 * (1 + K)) = 1 := inv_mul_cancel₀ hden.ne'
    linarith
  have h2Kε : 2 * ε₀ * K ≤ 1/4 := by
    have : ε₀ * (16 * (1 + K)) = 1 := inv_mul_cancel₀ hden.ne'
    nlinarith
  have hKε : 2 * ε₀ * (1 + K) ≤ 1/4 := by
    have : ε₀ * (16 * (1 + K)) = 1 := inv_mul_cancel₀ hden.ne'
    nlinarith
  refine ⟨K, hK, hSK, ε₀, hε₀, h8Kε, fun ν hν hνs => ?_⟩
  let w : ℕ → ℂ → ℂ := Nat.rec (fun _ => 0) fun _ v z => ν z * (1 + beurlingC v z)
  have hw0 : w 0 = fun _ => 0 := rfl
  have hws : ∀ j z, w (j + 1) z = ν z * (1 + beurlingC (w j) z) := fun _ _ => rfl
  have hsupp : ∀ j z, 3 < ‖z‖ → w j z = 0 := by
    intro j z hz
    cases j with
    | zero => rfl
    | succ j => rw [hws, hνs z hz, zero_mul]
  have hmul : ∀ (v : ℂ → ℂ) (C : ℝ), HolBd (1/2) v C → (∀ z, 3 < ‖z‖ → v z = 0) →
      HolBd (1/2) (fun z => ν z * beurlingC v z) (C / 2) := by
    intro v C hv hvs
    have h1 := holBd_mul hν (hSK v C hv hvs)
    refine h1.mono ?_
    have hC := hv.nonneg
    nlinarith
  have hwHol : ∀ j, ∃ C, HolBd (1/2) (w j) C := by
    intro j
    induction j with
    | zero => exact ⟨0, by simpa [hw0] using holBd_const (α := (1/2 : ℝ)) (0 : ℂ)⟩
    | succ j ih =>
      obtain ⟨C, hC⟩ := ih
      have h1 : HolBd (1/2) (fun z => (1 : ℂ) + beurlingC (w j) z) (1 + K * C) := by
        have hc1 : HolBd (1/2) (fun _ : ℂ => (1 : ℂ)) 1 := by
          simpa using holBd_const (α := (1/2 : ℝ)) (1 : ℂ)
        exact hc1.add (hSK (w j) C hC (hsupp j))
      exact ⟨_, holBd_mul hν h1⟩
  have hδ : ∀ j, HolBd (1/2) (fun z => w (j + 1) z - w j z) (ε₀ * (1/2 : ℝ) ^ j) := by
    intro j
    induction j with
    | zero =>
      simp only [zero_add, pow_zero, mul_one]
      have heq : (fun z => w 1 z - w 0 z) = ν := by
        funext z
        simp only [hws, hw0, beurlingC_zero, add_zero, mul_one, sub_zero]
      rw [heq]
      exact hν
    | succ j ih =>
      obtain ⟨C1, hC1⟩ := hwHol (j + 1)
      obtain ⟨C0, hC0⟩ := hwHol j
      have hδs : ∀ z, 3 < ‖z‖ → w (j + 1) z - w j z = 0 := fun z hz => by
        rw [hsupp (j + 1) z hz, hsupp j z hz, sub_zero]
      have heq : (fun z => w (j + 2) z - w (j + 1) z) =
          (fun z => ν z * beurlingC (fun ζ => w (j + 1) ζ - w j ζ) z) := by
        funext z
        rw [hws (j + 1), hws j, beurlingC_sub hC1 (hsupp (j + 1)) hC0 (hsupp j) z]
        ring
      rw [heq]
      refine (hmul _ _ ih hδs).mono ?_
      rw [pow_succ]
      ring_nf
      exact le_rfl
  obtain ⟨g, hgHol, hgtail⟩ := exists_holBd_limit hε₀.le hw0 hδ
  have hpow : Tendsto (fun j : ℕ => (1/2 : ℝ) ^ j) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hgs : ∀ z, 3 < ‖z‖ → g z = 0 := by
    intro z hz
    have h1 : ∀ j, ‖g z‖ ≤ 2 * ε₀ * (1/2 : ℝ) ^ j := fun j => by
      have := (hgtail j).bound z
      rwa [hsupp j z hz, sub_zero] at this
    have h2 := hpow.const_mul (2 * ε₀)
    rw [mul_zero] at h2
    exact norm_le_zero_iff.mp (ge_of_tendsto' h2 h1)
  have hgeq : ∀ z, g z = ν z * (1 + beurlingC g z) := by
    intro z
    have hbd : ∀ j, ‖g z - ν z * (1 + beurlingC g z)‖ ≤
        2 * ε₀ * (1/2 : ℝ) ^ (j + 1) + ε₀ * K * (2 * ε₀ * (1/2 : ℝ) ^ j) := by
      intro j
      obtain ⟨Cj, hCj⟩ := hwHol j
      have hdiff_s : ∀ ζ, 3 < ‖ζ‖ → g ζ - w j ζ = 0 := fun ζ hζ => by
        rw [hgs ζ hζ, hsupp j ζ hζ, sub_zero]
      have hsub := beurlingC_sub hgHol hgs hCj (hsupp j) z
      have hSdiff : ‖beurlingC g z - beurlingC (w j) z‖ ≤ K * (2 * ε₀ * (1/2 : ℝ) ^ j) := by
        rw [← hsub]
        exact (hSK _ _ (hgtail j) hdiff_s).bound z
      have hsplit : g z - ν z * (1 + beurlingC g z) =
          (g z - w (j + 1) z) - ν z * (beurlingC g z - beurlingC (w j) z) := by
        rw [hws j]; ring
      rw [hsplit]
      calc ‖(g z - w (j + 1) z) - ν z * (beurlingC g z - beurlingC (w j) z)‖
          ≤ ‖g z - w (j + 1) z‖ + ‖ν z * (beurlingC g z - beurlingC (w j) z)‖ := norm_sub_le _ _
        _ ≤ 2 * ε₀ * (1/2 : ℝ) ^ (j + 1) + ‖ν z‖ * ‖beurlingC g z - beurlingC (w j) z‖ := by
            rw [norm_mul]; exact add_le_add ((hgtail (j + 1)).bound z) le_rfl
        _ ≤ 2 * ε₀ * (1/2 : ℝ) ^ (j + 1) + ε₀ * (K * (2 * ε₀ * (1/2 : ℝ) ^ j)) := by
            gcongr; exact hν.bound z
        _ = 2 * ε₀ * (1/2 : ℝ) ^ (j + 1) + ε₀ * K * (2 * ε₀ * (1/2 : ℝ) ^ j) := by ring
    have hlim : Tendsto (fun j : ℕ =>
        2 * ε₀ * (1/2 : ℝ) ^ (j + 1) + ε₀ * K * (2 * ε₀ * (1/2 : ℝ) ^ j)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun j : ℕ => 2 * ε₀ * (1/2 : ℝ) ^ (j + 1)) atTop (𝓝 0) := by
        simpa using (hpow.comp (tendsto_add_atTop_nat 1)).const_mul (2 * ε₀)
      have h2 : Tendsto (fun j : ℕ => ε₀ * K * (2 * ε₀ * (1/2 : ℝ) ^ j)) atTop (𝓝 0) := by
        simpa using (hpow.const_mul (2 * ε₀)).const_mul (ε₀ * K)
      simpa using h1.add h2
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (ge_of_tendsto' hlim hbd))
  refine ⟨g, hgHol.mono (by linarith), hgs, hgeq, ?_⟩
  -- Lipschitz stability with respect to `ν`
  intro ν' g' D hν' hν's hg' hg's hg'eq hD
  have hD0 : 0 ≤ D := hD.nonneg
  have hdiff_s : ∀ z, 3 < ‖z‖ → g z - g' z = 0 := fun z hz => by
    rw [hgs z hz, hg's z hz, sub_zero]
  have h1S : HolBd (1/2) (fun z => (1 : ℂ) + beurlingC g' z) (1 + 4 * K * ε₀) := by
    have hc1 : HolBd (1/2) (fun _ : ℂ => (1 : ℂ)) 1 := by
      simpa using holBd_const (α := (1/2 : ℝ)) (1 : ℂ)
    have hSg' : HolBd (1/2) (beurlingC g') (K * (4 * ε₀)) := hSK g' (4 * ε₀) hg' hg's
    refine (hc1.add hSg').mono (le_of_eq (by ring))
  have hterm1 : HolBd (1/2) (fun z => (ν z - ν' z) * (1 + beurlingC g' z))
      (2 * (1 + 4 * K * ε₀) * D) := by
    refine (holBd_mul hD h1S).mono (le_of_eq (by ring))
  -- Iterative bound on `g - g'` via `HolBd` norm
  have hmain : ∀ M : ℝ, HolBd (1/2) (fun z => g z - g' z) M →
      HolBd (1/2) (fun z => g z - g' z) (2 * (1 + 4 * K * ε₀) * D + M / 2) := by
    intro M hM
    have heq : (fun z => g z - g' z) =
        (fun z => (ν z - ν' z) * (1 + beurlingC g' z) +
          ν z * beurlingC (fun ζ => g ζ - g' ζ) z) := by
      funext z
      rw [hgeq z, hg'eq z, beurlingC_sub hgHol hgs hg' hg's z]
      ring
    rw [heq]
    exact hterm1.add (hmul _ M hM hdiff_s)
  set A : ℝ := 2 * (1 + 4 * K * ε₀) * D
  have hA0 : 0 ≤ A := by positivity
  have hiter : ∀ k : ℕ, HolBd (1/2) (fun z => g z - g' z)
      (2 * A + (8 * ε₀) * (1/2 : ℝ) ^ k) := by
    intro k
    induction k with
    | zero =>
      rw [pow_zero, mul_one]
      have h0 : HolBd (1/2) (fun z => g z - g' z) (4 * ε₀ + 4 * ε₀) :=
        holBd_sub (hgHol.mono (by linarith)) hg'
      exact h0.mono (by linarith)
    | succ k ih =>
      refine (hmain _ ih).mono ?_
      rw [pow_succ]
      ring_nf
      exact le_rfl
  refine ⟨by positivity, fun z => ?_, fun z w => ?_⟩
  · have hlim : Tendsto (fun k : ℕ => 2 * A + (8 * ε₀) * (1/2 : ℝ) ^ k) atTop (𝓝 (2 * A)) := by
      simpa using tendsto_const_nhds.add (hpow.const_mul (8 * ε₀))
    have hle : ‖g z - g' z‖ ≤ 2 * A :=
      ge_of_tendsto' hlim fun k => (hiter k).bound z
    have h2A : 2 * A = 4 * (1 + 4 * K * ε₀) * D := by dsimp only [A]; ring
    rwa [← h2A]
  · have hlim : Tendsto (fun k : ℕ => (2 * A + (8 * ε₀) * (1/2 : ℝ) ^ k) * ‖z - w‖ ^ (1/2 : ℝ))
        atTop (𝓝 (2 * A * ‖z - w‖ ^ (1/2 : ℝ))) := by
      have h1 : Tendsto (fun k : ℕ => 2 * A + (8 * ε₀) * (1/2 : ℝ) ^ k) atTop (𝓝 (2 * A)) := by
        simpa using tendsto_const_nhds.add (hpow.const_mul (8 * ε₀))
      exact h1.mul_const _
    have hle : ‖(g z - g' z) - (g w - g' w)‖ ≤ 2 * A * ‖z - w‖ ^ (1/2 : ℝ) :=
      ge_of_tendsto' hlim fun k => (hiter k).holder z w
    have h2A : 2 * A = 4 * (1 + 4 * K * ε₀) * D := by dsimp only [A]; ring
    rwa [← h2A]

/-! ### Global `C¹` bi-Lipschitz diffeomorphism from `f(z) = z + T(g)(z) - T(g)(0)` -/

/-- Operator norm bound for a real-linear map `L : ℂ →L[ℝ] ℂ` from its values on `1` and `I`. -/
lemma opNorm_complex_le (L : ℂ →L[ℝ] ℂ) : ‖L‖ ≤ ‖L 1‖ + ‖L Complex.I‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by
    apply Complex.ext <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul]
  calc ‖v.re • L 1 + v.im • L Complex.I‖
      ≤ ‖v.re • L 1‖ + ‖v.im • L Complex.I‖ := norm_add_le _ _
    _ = |v.re| * ‖L 1‖ + |v.im| * ‖L Complex.I‖ := by simp [norm_smul]
    _ ≤ ‖v‖ * ‖L 1‖ + ‖v‖ * ‖L Complex.I‖ := by
        gcongr
        · rw [Complex.norm_eq_abs]; exact Complex.abs_re_le_abs v
        · rw [Complex.norm_eq_abs]; exact Complex.abs_im_le_abs v
    _ = (‖L 1‖ + ‖L Complex.I‖) * ‖v‖ := by ring

/-- Every `C¹` map `F : ℂ → ℂ` with `‖DF - Id‖ ≤ 1/2` is a bi-Lipschitz `C¹` diffeomorphism
of `ℂ` onto `ℂ`. -/
lemma exists_global_inverse_of_norm_sub_id_le {F : ℂ → ℂ} (hF : ContDiff ℝ 1 F)
    (hDF : ∀ z, ‖fderiv ℝ (fun ζ => F ζ - ζ) z‖ ≤ 1/2) :
    ∃ H : ℂ → ℂ,
      (∀ z, H (F z) = z) ∧
      (∀ w, F (H w) = w) ∧
      (∀ z₁ z₂, (1/2 : ℝ) * ‖z₁ - z₂‖ ≤ ‖F z₁ - F z₂‖) ∧
      (∀ z₁ z₂, ‖F z₁ - F z₂‖ ≤ (3/2 : ℝ) * ‖z₁ - z₂‖) ∧
      (∀ w₁ w₂, ‖H w₁ - H w₂‖ ≤ 2 * ‖w₁ - w₂‖) ∧
      (∀ w, ∃ e : ℂ ≃L[ℝ] ℂ,
        HasFDerivAt F (e : ℂ →L[ℝ] ℂ) (H w) ∧
        HasFDerivAt H (e.symm : ℂ →L[ℝ] ℂ) w) := by
  have hGdiff : Differentiable ℝ (fun ζ => F ζ - ζ) :=
    (hF.differentiable le_rfl).sub differentiable_id
  have hGlip : ∀ z₁ z₂, ‖(F z₁ - z₁) - (F z₂ - z₂)‖ ≤ (1/2 : ℝ) * ‖z₁ - z₂‖ := fun z₁ z₂ =>
    convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun z _ => hGdiff z) (fun z _ => hDF z) (mem_univ z₂) (mem_univ z₁)
  have hlower : ∀ z₁ z₂, (1/2 : ℝ) * ‖z₁ - z₂‖ ≤ ‖F z₁ - F z₂‖ := fun z₁ z₂ => by
    have h1 := hGlip z₁ z₂
    have h2 : ‖z₁ - z₂‖ - ‖F z₁ - F z₂‖ ≤ ‖(F z₁ - z₁) - (F z₂ - z₂)‖ := by
      have : (z₁ - z₂) - (F z₁ - F z₂) = -((F z₁ - z₁) - (F z₂ - z₂)) := by ring
      calc ‖z₁ - z₂‖ - ‖F z₁ - F z₂‖ ≤ ‖(z₁ - z₂) - (F z₁ - F z₂)‖ := norm_sub_norm_le _ _
        _ = ‖(F z₁ - z₁) - (F z₂ - z₂)‖ := by rw [this, norm_neg]
    linarith
  have hupper : ∀ z₁ z₂, ‖F z₁ - F z₂‖ ≤ (3/2 : ℝ) * ‖z₁ - z₂‖ := fun z₁ z₂ => by
    have h1 := hGlip z₁ z₂
    have h2 : F z₁ - F z₂ = ((F z₁ - z₁) - (F z₂ - z₂)) + (z₁ - z₂) := by ring
    calc ‖F z₁ - F z₂‖ ≤ ‖(F z₁ - z₁) - (F z₂ - z₂)‖ + ‖z₁ - z₂‖ := by
          rw [h2]; exact norm_add_le _ _
      _ ≤ (1/2 : ℝ) * ‖z₁ - z₂‖ + ‖z₁ - z₂‖ := by linarith
      _ = (3/2 : ℝ) * ‖z₁ - z₂‖ := by ring
  -- Surjectivity by Banach fixed point theorem on `z ↦ w - (F z - z)`
  have hsurj : ∀ w : ℂ, ∃ z : ℂ, F z = w := fun w => by
    let φ : ℂ → ℂ := fun z => w - (F z - z)
    have hcontr : ContractingWith ⟨1/2, by norm_num⟩ φ := by
      refine ⟨by exact_mod_cast (by norm_num : (1/2 : ℝ) < 1),
        LipschitzWith.of_dist_le_mul fun z₁ z₂ => ?_⟩
      simp only [φ, NNReal.coe_mk, dist_eq_norm]
      rw [show (w - (F z₁ - z₁)) - (w - (F z₂ - z₂)) = -((F z₁ - z₁) - (F z₂ - z₂)) by ring,
        norm_neg]
      exact hGlip z₁ z₂
    let z : ℂ := hcontr.fixedPoint φ
    have hz : φ z = z := hcontr.fixedPoint_isFixedPt
    refine ⟨z, ?_⟩
    have : w - (F z - z) = z := hz
    linear_combination -this
  choose H hFH using hsurj
  have hHF : ∀ z, H (F z) = z := fun z => by
    have h1 := hlower (H (F z)) z
    rw [hFH (F z), sub_self, norm_zero] at h1
    have h2 : ‖H (F z) - z‖ ≤ 0 := by linarith
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h2)
  have hHlip : ∀ w₁ w₂, ‖H w₁ - H w₂‖ ≤ 2 * ‖w₁ - w₂‖ := fun w₁ w₂ => by
    have h1 := hlower (H w₁) (H w₂)
    rw [hFH w₁, hFH w₂] at h1
    linarith
  -- Local inverse theorem gives `HasFDerivAt H` at every `w`
  have hHderiv : ∀ w, ∃ e : ℂ ≃L[ℝ] ℂ,
      HasFDerivAt F (e : ℂ →L[ℝ] ℂ) (H w) ∧ HasFDerivAt H (e.symm : ℂ →L[ℝ] ℂ) w := by
    intro w
    set z := H w
    have hDFz : ‖fderiv ℝ F z - ContinuousLinearMap.id ℝ ℂ‖ ≤ 1/2 := by
      have h1 : fderiv ℝ (fun ζ => F ζ - ζ) z = fderiv ℝ F z - ContinuousLinearMap.id ℝ ℂ :=
        ((hF.differentiable le_rfl z).hasFDerivAt.sub (hasFDerivAt_id z)).fderiv
      rw [← h1]
      exact hDF z
    have hinv_u : IsUnit (fderiv ℝ F z) := by
      have hlt : ‖ContinuousLinearMap.id ℝ ℂ - fderiv ℝ F z‖ < 1 := by
        rw [norm_sub_rev]; linarith
      have hu := isUnit_one_sub_of_norm_lt_one hlt
      have heq : (1 : ℂ →L[ℝ] ℂ) - (ContinuousLinearMap.id ℝ ℂ - fderiv ℝ F z) = fderiv ℝ F z := by
        change ContinuousLinearMap.id ℝ ℂ - (ContinuousLinearMap.id ℝ ℂ - fderiv ℝ F z) = _
        abel
      rwa [heq] at hu
    let e : ℂ ≃L[ℝ] ℂ := ContinuousLinearEquiv.ofUnit hinv_u.unit
    have he_coe : (e : ℂ →L[ℝ] ℂ) = fderiv ℝ F z := hinv_u.unit_spec
    have hstrict : HasStrictFDerivAt F (e : ℂ →L[ℝ] ℂ) z := by
      rw [he_coe]
      exact (hF.contDiffAt.hasStrictFDerivAt le_rfl)
    have hcontH : ContinuousAt H w := by
      refine (LipschitzWith.of_dist_le_mul (K := ⟨2, by norm_num⟩) fun w₁ w₂ => ?_).continuous.continuousAt
      simpa [dist_eq_norm] using hHlip w₁ w₂
    have hev : H =ᶠ[𝓝 w] hstrict.localInverse F e z := by
      have hleft := hstrict.eventually_left_inverse
      have hpull : ∀ᶠ w' in 𝓝 w, hstrict.localInverse F e z (F (H w')) = H w' :=
        hcontH.eventually hleft
      filter_upwards [hpull] with w' hw'
      rw [hFH w'] at hw'
      exact hw'.symm
    have hF' : HasFDerivAt F (e : ℂ →L[ℝ] ℂ) z := hstrict.hasFDerivAt
    have hH' : HasFDerivAt H (e.symm : ℂ →L[ℝ] ℂ) w := by
      have h2 := (hstrict.to_localInverse (f := F) (f' := e) (a := z)).hasFDerivAt
      rw [hFH w] at h2
      exact h2.congr_of_eventuallyEq hev
    exact ⟨e, hF', hH'⟩
  exact ⟨H, hHF, hFH, hlower, hupper, hHlip, hHderiv⟩

/-! ### Algebraic equivalence between Beltrami equation and `J`-holomorphicity -/

/-- If `F` solves the Beltrami equation with `μ = (J 1 - I) / (I - conj(J 1))` at `z`,
where `J² = -Id` and `(J 1).im ≠ 0`, then `DF_z (J v) = I * DF_z v` for all `v : ℂ`. -/
lemma fderiv_comp_J_of_beltrami {F : ℂ → ℂ} {z : ℂ} {J : ℂ →L[ℝ] ℂ}
    (hFd : DifferentiableAt ℝ F z)
    (hJsq : ∀ v, J (J v) = -v)
    (hJim : (J 1).im ≠ 0)
    (hden : Complex.I - starRingEnd ℂ (J 1) ≠ 0)
    (hbel : (2 : ℝ)⁻¹ • (fderiv ℝ F z 1 + Complex.I * fderiv ℝ F z Complex.I) =
      ((J 1 - Complex.I) / (Complex.I - starRingEnd ℂ (J 1))) *
        ((2 : ℝ)⁻¹ • (fderiv ℝ F z 1 - Complex.I * fderiv ℝ F z Complex.I))) :
    ∀ v : ℂ, fderiv ℝ F z (J v) = Complex.I * fderiv ℝ F z v := by
  set L := fderiv ℝ F z
  set a := (2 : ℝ)⁻¹ • (L 1 - Complex.I * L Complex.I)
  set b := (2 : ℝ)⁻¹ • (L 1 + Complex.I * L Complex.I)
  have hL_decomp : ∀ w : ℂ, L w = w * a + starRingEnd ℂ w * b := by
    intro w
    have hw : w = w.re • (1 : ℂ) + w.im • Complex.I := by
      apply Complex.ext <;> simp
    conv_lhs => rw [hw]
    rw [map_add, map_smul, map_smul]
    simp only [Complex.real_smul, a, b]
    have hconj : starRingEnd ℂ w = (w.re : ℂ) - (w.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    have hw2 : w = (w.re : ℂ) + (w.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    have hrhs : w * ((2 : ℝ)⁻¹ • (L 1 - Complex.I * L Complex.I)) +
        starRingEnd ℂ w * ((2 : ℝ)⁻¹ • (L 1 + Complex.I * L Complex.I)) =
        ((w.re : ℂ) + (w.im : ℂ) * Complex.I) * ((2 : ℝ)⁻¹ • (L 1 - Complex.I * L Complex.I)) +
        ((w.re : ℂ) - (w.im : ℂ) * Complex.I) * ((2 : ℝ)⁻¹ • (L 1 + Complex.I * L Complex.I)) := by
      rw [← hw2, ← hconj]
    simp only [Complex.real_smul] at hrhs ⊢
    rw [hrhs]
    push_cast
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination (w.im : ℂ) * L Complex.I * hI2
  have hbel' : (Complex.I - starRingEnd ℂ (J 1)) * b = (J 1 - Complex.I) * a := by
    have := congrArg ((Complex.I - starRingEnd ℂ (J 1)) * ·) hbel
    dsimp only at this
    rw [← mul_assoc, mul_div_cancel₀ _ hden] at this
    exact this
  have hL_J1 : L (J 1) = Complex.I * L 1 := by
    rw [hL_decomp (J 1), hL_decomp 1]
    simp only [map_one, one_mul]
    linear_combination -hbel'
  intro v
  set c₂ : ℝ := v.im / (J 1).im
  set c₁ : ℝ := v.re - c₂ * (J 1).re
  have hv : v = c₁ • (1 : ℂ) + c₂ • (J 1) := by
    apply Complex.ext
    · simp [c₁, c₂]
    · simp [c₁, c₂, div_mul_cancel₀ _ hJim]
  conv_lhs => rw [hv]
  conv_rhs => rw [hv]
  rw [map_add, map_smul, map_smul, hJsq 1, map_add, map_smul, map_smul, map_neg,
    map_add, map_smul, map_smul, hL_J1]
  simp only [Complex.real_smul]
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination -(c₂ : ℂ) * L 1 * hI2

/-! ### Main parameter-dependent Beltrami solver -/

set_option maxHeartbeats 800000 in
/-- Main Beltrami solver for a smooth family `μ : E × ℂ → ℂ` vanishing at `(y₀, 0)` on
`Metric.ball y₀ ρB ×ˢ Metric.ball 0 ρZ` (where `E` is finite-dimensional over `ℝ`). -/
theorem solve_beltrami_family {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {y₀ : E} {ρB ρZ : ℝ} (hρB : 0 < ρB) (hρZ : 0 < ρZ)
    {μ : E × ℂ → ℂ} (hμ : ContDiffOn ℝ 2 μ (Metric.ball y₀ ρB ×ˢ Metric.ball 0 ρZ))
    (hμ0 : μ (y₀, 0) = 0) :
    ∃ (rB δ : ℝ), 0 < rB ∧ rB ≤ ρB ∧ 0 < δ ∧ 2 * δ < ρZ ∧
      ∃ (F H : E → ℂ → ℂ),
        ContinuousOn (fun p : E × ℂ => F p.1 p.2) (Metric.ball y₀ rB ×ˢ Set.univ) ∧
        ContinuousOn (fun p : E × ℂ => H p.1 p.2) (Metric.ball y₀ rB ×ˢ Set.univ) ∧
        (∀ y ∈ Metric.ball y₀ rB, F y 0 = 0 ∧ H y 0 = 0) ∧
        (∀ y ∈ Metric.ball y₀ rB, ∀ z, H y (F y z) = z) ∧
        (∀ y ∈ Metric.ball y₀ rB, ∀ w, F y (H y w) = w) ∧
        (∀ y ∈ Metric.ball y₀ rB, ∀ w ∈ Metric.ball (0 : ℂ) (1/2),
          H y w ∈ Metric.ball (0 : ℂ) 1) ∧
        (∀ y ∈ Metric.ball y₀ rB, ContDiff ℝ 1 (F y)) ∧
        (∀ y ∈ Metric.ball y₀ rB, ∀ w, ∃ e : ℂ ≃L[ℝ] ℂ,
          HasFDerivAt (F y) (e : ℂ →L[ℝ] ℂ) (H y w) ∧
          HasFDerivAt (H y) (e.symm : ℂ →L[ℝ] ℂ) w) ∧
        (∀ y ∈ Metric.ball y₀ rB, ∀ z ∈ Metric.ball (0 : ℂ) 1,
          (2 : ℝ)⁻¹ • (fderiv ℝ (F y) z 1 + Complex.I * fderiv ℝ (F y) z Complex.I) =
            μ (y, (δ : ℂ) * z) *
              ((2 : ℝ)⁻¹ • (fderiv ℝ (F y) z 1 - Complex.I * fderiv ℝ (F y) z Complex.I))) := by
  obtain ⟨K, hK, hSK, ε₀, hε₀, h8Kε, hsolve⟩ := solve_beltrami_fixed
  -- Smooth cutoff `χ : ℂ → ℝ` with `χ = 1` on `closedBall 0 1` and `χ = 0` outside `ball 0 2`
  let bump : ContDiffBump (0 : ℂ) := ⟨1, 2, by norm_num, by norm_num⟩
  let χ : ℂ → ℝ := bump
  have hχ_one : ∀ z ∈ closedBall (0 : ℂ) 1, χ z = 1 := fun z hz => bump.one_of_mem_closedBall hz
  have hχ_zero : ∀ z, 2 ≤ ‖z‖ → χ z = 0 := fun z hz =>
    bump.zero_of_le_dist (by simpa [dist_zero_right] using hz)
  have hχ_bound : ∀ z, ‖χ z‖ ≤ 1 := fun z => by
    rw [Real.norm_of_nonneg bump.nonneg]
    exact bump.le_one
  obtain ⟨Mχ, Lχ, hMχ, hLχ, _, hχ_lip⟩ := exists_bound_of_compact
    (bump.contDiff.of_le (by exact_mod_cast le_top)) bump.hasCompactSupport
  -- Compact convex neighborhood inside `ball y₀ ρB ×ˢ ball 0 ρZ`
  set rB₀ : ℝ := ρB / 2
  set rZ₀ : ℝ := ρZ / 2
  have hrB₀ : 0 < rB₀ := half_pos hρB
  have hrZ₀ : 0 < rZ₀ := half_pos hρZ
  let Kset : Set (E × ℂ) := closedBall y₀ rB₀ ×ˢ closedBall (0 : ℂ) rZ₀
  have hKsub : Kset ⊆ Metric.ball y₀ ρB ×ˢ Metric.ball (0 : ℂ) ρZ :=
    Set.prod_mono (closedBall_subset_ball (half_lt_self hρB))
      (closedBall_subset_ball (half_lt_self hρZ))
  have hKcomp : IsCompact Kset := (isCompact_closedBall y₀ rB₀).prod (isCompact_closedBall 0 rZ₀)
  have hKconv : Convex ℝ Kset := (convex_closedBall y₀ rB₀).prod (convex_closedBall 0 rZ₀)
  have hopen : IsOpen (Metric.ball y₀ ρB ×ˢ Metric.ball (0 : ℂ) ρZ) :=
    isOpen_ball.prod isOpen_ball
  -- Bounds on `fderiv ℝ μ` and `fderiv ℝ (fderiv ℝ μ)` on `Kset`
  have hμ_diff1 : ContDiffOn ℝ 1 (fderiv ℝ μ) (Metric.ball y₀ ρB ×ˢ Metric.ball (0 : ℂ) ρZ) :=
    hμ.fderiv_of_isOpen hopen (by decide : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hμ_diff2 : ContDiffOn ℝ 0 (fderiv ℝ (fderiv ℝ μ))
      (Metric.ball y₀ ρB ×ˢ Metric.ball (0 : ℂ) ρZ) :=
    hμ_diff1.fderiv_of_isOpen hopen (by decide : (0 : WithTop ℕ∞) + 1 ≤ 1)
  have hcont1 : ContinuousOn (fun p => ‖fderiv ℝ μ p‖) Kset :=
    continuous_norm.comp_continuousOn (hμ_diff1.continuousOn.mono hKsub)
  have hcont2 : ContinuousOn (fun p => ‖fderiv ℝ (fderiv ℝ μ) p‖) Kset := by
    have hc := hμ_diff2.continuousOn.mono hKsub
    rw [Metric.continuousOn_iff] at hc ⊢
    intro p hp ε hε
    obtain ⟨δ', hδ', h⟩ := hc p hp ε hε
    exact ⟨δ', hδ', fun q hq hqp =>
      (abs_norm_sub_norm_le (fderiv ℝ (fderiv ℝ μ) q) (fderiv ℝ (fderiv ℝ μ) p)).trans_lt
        (by simpa [dist_eq_norm] using h q hq hqp)⟩
  obtain ⟨M₁₀, hM₁₀⟩ := hKcomp.exists_bound_of_continuousOn hcont1
  obtain ⟨M₂₀, hM₂₀⟩ := hKcomp.exists_bound_of_continuousOn hcont2
  set M₁ : ℝ := max M₁₀ 1
  set M₂ : ℝ := max M₂₀ 1
  have hM₁ : 0 < M₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hM₂ : 0 < M₂ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hDF1 : ∀ p ∈ Kset, ‖fderiv ℝ μ p‖ ≤ M₁ := fun p hp => by
    have := hM₁₀ p hp
    rw [Real.norm_eq_abs, _root_.abs_of_nonneg (norm_nonneg _)] at this
    exact this.trans (le_max_left _ _)
  have hDF2 : ∀ p ∈ Kset, ‖fderiv ℝ (fderiv ℝ μ) p‖ ≤ M₂ := fun p hp => by
    have := hM₂₀ p hp
    rw [Real.norm_eq_abs] at this
    exact ((le_abs_self _).trans this).trans (le_max_left _ _)
  have hμ_lip : ∀ p ∈ Kset, ∀ q ∈ Kset, ‖μ p - μ q‖ ≤ M₁ * ‖p - q‖ := fun p hp q hq =>
    hKconv.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun x hx => (hμ.differentiableOn (by decide : (1 : WithTop ℕ∞) ≤ 2)).differentiableAt (hopen.mem_nhds (hKsub hx)))
      hDF1 hq hp
  have hDF_lip : ∀ p ∈ Kset, ∀ q ∈ Kset, ‖fderiv ℝ μ p - fderiv ℝ μ q‖ ≤ M₂ * ‖p - q‖ :=
    fun p hp q hq =>
      hKconv.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
        (fun x hx => (hμ_diff1.differentiableOn le_rfl).differentiableAt
          (hopen.mem_nhds (hKsub hx)))
        hDF2 hq hp
  -- Choose `ε ≤ ε₀` small enough so that `‖DF - Id‖ ≤ 1/2`
  set ε : ℝ := min ε₀ (16 * (1 + K))⁻¹
  have hε_pos : 0 < ε := lt_min hε₀ (by positivity)
  have hε_le : ε ≤ ε₀ := min_le_left _ _
  -- Choose `rB` and `δ` small enough so `HolBd (1/2) (ν y) ε`
  set scale : ℝ := (2 + Lχ) * M₁ + M₁
  have hscale : 0 < scale := by positivity
  set rB : ℝ := min rB₀ (ε / (4 * scale))
  set δ : ℝ := min (rZ₀ / 4) (ε / (8 * scale))
  have hrB_pos : 0 < rB := lt_min hrB₀ (by positivity)
  have hrB_le : rB ≤ rB₀ := min_le_left _ _
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have h2δ_le : 2 * δ ≤ rZ₀ := by
    have : δ ≤ rZ₀ / 4 := min_le_left _ _
    linarith
  -- Define cut-off rescaled Beltrami coefficient `ν y z`
  let ν : E → ℂ → ℂ := fun y z => if ‖z‖ ≤ 2 then (χ z : ℂ) * μ (y, (δ : ℂ) * z) else 0
  have hν_supp : ∀ y z, 2 ≤ ‖z‖ → ν y z = 0 := by
    intro y z hz
    dsimp only [ν]
    by_cases h2 : ‖z‖ ≤ 2
    · rw [if_pos h2, hχ_zero z hz, Complex.ofReal_zero, zero_mul]
    · rw [if_neg h2]
  have hν_supp3 : ∀ y z, 3 < ‖z‖ → ν y z = 0 := fun y z hz => hν_supp y z (by linarith)
  have hmemK : ∀ y ∈ Metric.ball y₀ rB, ∀ z : ℂ, ‖z‖ ≤ 2 → (y, (δ : ℂ) * z) ∈ Kset := by
    intro y hy z hz
    refine ⟨closedBall_subset_closedBall hrB_le (ball_subset_closedBall hy), ?_⟩
    rw [mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
    calc δ * ‖z‖ ≤ δ * 2 := mul_le_mul_of_nonneg_left hz hδ_pos.le
      _ = 2 * δ := by ring
      _ ≤ rZ₀ := h2δ_le
  -- Uniform `HolBd (1/2) (ν y) ε`
  have hν_hol : ∀ y ∈ Metric.ball y₀ rB, HolBd (1/2) (ν y) ε := by
    intro y hy
    have hy_norm : ‖y - y₀‖ ≤ rB := by
      have := mem_ball.mp hy; rw [dist_eq_norm] at this; exact this.le
    have hMbd : ∀ z, ‖z‖ ≤ 2 → ‖μ (y, (δ : ℂ) * z)‖ ≤ M₁ * (rB + 2 * δ) := by
      intro z hz
      have h0K : (y₀, (0 : ℂ)) ∈ Kset := ⟨mem_closedBall_self hrB₀.le, mem_closedBall_self hrZ₀.le⟩
      have h1 := hμ_lip (y, (δ : ℂ) * z) (hmemK y hy z hz) (y₀, 0) h0K
      rw [hμ0, sub_zero] at h1
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ hM₁.le)
      rw [Prod.norm_def]
      simp only [Prod.fst_sub, Prod.snd_sub, sub_zero, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hδ_pos.le]
      exact max_le (by linarith) (by nlinarith)
    have hbd : ∀ z, ‖ν y z‖ ≤ M₁ * (rB + 2 * δ) := by
      intro z
      by_cases hz : ‖z‖ ≤ 2
      · simp only [ν, hz, ↓reduceIte, norm_mul, Complex.norm_real]
        calc ‖χ z‖ * ‖μ (y, (δ : ℂ) * z)‖ ≤ 1 * (M₁ * (rB + 2 * δ)) :=
              mul_le_mul (hχ_bound z) (hMbd z hz) (norm_nonneg _) zero_le_one
          _ = M₁ * (rB + 2 * δ) := one_mul _
      · rw [hν_supp y z (le_of_not_ge hz), norm_zero]; positivity
    have hlip : ∀ z w, ‖ν y z - ν y w‖ ≤ (Lχ * M₁ * (rB + 2 * δ) + M₁ * δ) * ‖z - w‖ := by
      intro z w
      by_cases hz : ‖z‖ ≤ 2
      · by_cases hw : ‖w‖ ≤ 2
        · simp only [ν, hz, hw, ↓reduceIte]
          have hsplit : (χ z : ℂ) * μ (y, (δ : ℂ) * z) - (χ w : ℂ) * μ (y, (δ : ℂ) * w) =
              ((χ z - χ w : ℝ) : ℂ) * μ (y, (δ : ℂ) * z) +
              (χ w : ℂ) * (μ (y, (δ : ℂ) * z) - μ (y, (δ : ℂ) * w)) := by
            push_cast; ring
          rw [hsplit]
          have hμzw := hμ_lip (y, (δ : ℂ) * z) (hmemK y hy z hz) (y, (δ : ℂ) * w) (hmemK y hy w hw)
          have hpn : ‖((y, (δ : ℂ) * z) : E × ℂ) - (y, (δ : ℂ) * w)‖ = δ * ‖z - w‖ := by
            rw [Prod.norm_def]
            simp only [Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero, ← mul_sub, norm_mul,
              Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
            exact max_eq_right (by positivity)
          rw [hpn] at hμzw
          calc ‖((χ z - χ w : ℝ) : ℂ) * μ (y, (δ : ℂ) * z) +
                  (χ w : ℂ) * (μ (y, (δ : ℂ) * z) - μ (y, (δ : ℂ) * w))‖
              ≤ ‖((χ z - χ w : ℝ) : ℂ) * μ (y, (δ : ℂ) * z)‖ +
                  ‖(χ w : ℂ) * (μ (y, (δ : ℂ) * z) - μ (y, (δ : ℂ) * w))‖ := norm_add_le _ _
            _ = ‖χ z - χ w‖ * ‖μ (y, (δ : ℂ) * z)‖ +
                  ‖χ w‖ * ‖μ (y, (δ : ℂ) * z) - μ (y, (δ : ℂ) * w)‖ := by
                simp only [norm_mul, Complex.norm_real]
            _ ≤ (Lχ * ‖z - w‖) * (M₁ * (rB + 2 * δ)) + 1 * (M₁ * (δ * ‖z - w‖)) := by
                gcongr
                · exact hχ_lip z w
                · exact hMbd z hz
                · exact hχ_bound w
            _ = (Lχ * M₁ * (rB + 2 * δ) + M₁ * δ) * ‖z - w‖ := by ring
        · rw [hν_supp y w (le_of_not_ge hw), sub_zero]
          simp only [ν, hz, ↓reduceIte, norm_mul, Complex.norm_real]
          have hχw0 : χ w = 0 := hχ_zero w (le_of_not_ge hw)
          calc ‖χ z‖ * ‖μ (y, (δ : ℂ) * z)‖ = ‖χ z - χ w‖ * ‖μ (y, (δ : ℂ) * z)‖ := by
                rw [hχw0, sub_zero]
            _ ≤ (Lχ * ‖z - w‖) * (M₁ * (rB + 2 * δ)) := by
                gcongr
                · exact hχ_lip z w
                · exact hMbd z hz
            _ ≤ (Lχ * M₁ * (rB + 2 * δ) + M₁ * δ) * ‖z - w‖ := by
                have : 0 ≤ M₁ * δ * ‖z - w‖ := by positivity
                nlinarith
      · by_cases hw : ‖w‖ ≤ 2
        · rw [hν_supp y z (le_of_not_ge hz), zero_sub, norm_neg]
          simp only [ν, hw, ↓reduceIte, norm_mul, Complex.norm_real]
          have hχz0 : χ z = 0 := hχ_zero z (le_of_not_ge hz)
          calc ‖χ w‖ * ‖μ (y, (δ : ℂ) * w)‖ = ‖χ w - χ z‖ * ‖μ (y, (δ : ℂ) * w)‖ := by
                rw [hχz0, sub_zero]
            _ ≤ (Lχ * ‖w - z‖) * (M₁ * (rB + 2 * δ)) := by
                gcongr
                · exact hχ_lip w z
                · exact hMbd w hw
            _ ≤ (Lχ * M₁ * (rB + 2 * δ) + M₁ * δ) * ‖z - w‖ := by
                rw [norm_sub_rev]
                have : 0 ≤ M₁ * δ * ‖z - w‖ := by positivity
                nlinarith
        · rw [hν_supp y z (le_of_not_ge hz), hν_supp y w (le_of_not_ge hw), sub_self, norm_zero]
          positivity
    refine (holBd_of_lip (by norm_num) (by norm_num) (by positivity) (by positivity) hbd hlip).mono ?_
    have hrB2 : rB ≤ ε / (4 * scale) := min_le_right _ _
    have hδ2 : δ ≤ ε / (8 * scale) := min_le_right _ _
    have hrB_mul : rB * scale ≤ ε / 4 := by
      have := mul_le_mul_of_nonneg_right hrB2 hscale.le
      rw [div_mul_eq_mul_div, show ε * scale / (4 * scale) = ε / 4 from by field_simp; ring] at this
      exact this
    have hδ_mul : δ * scale ≤ ε / 8 := by
      have := mul_le_mul_of_nonneg_right hδ2 hscale.le
      rw [div_mul_eq_mul_div, show ε * scale / (8 * scale) = ε / 8 from by field_simp; ring] at this
      exact this
    have hbound_calc : 2 * (M₁ * (rB + 2 * δ)) + (Lχ * M₁ * (rB + 2 * δ) + M₁ * δ) ≤
        (rB + 2 * δ) * scale := by
      dsimp only [scale]
      have : 0 ≤ M₁ * rB := by positivity
      nlinarith
    have hsum : (rB + 2 * δ) * scale ≤ ε / 2 := by nlinarith
    exact hbound_calc.trans (hsum.trans (by linarith))
  -- Lipschitz dependence of `ν y` on `y` in `HolBd (1/2)`
  set Lν : ℝ := 2 * M₁ + Lχ * M₁ + M₂ * δ
  have hLν : 0 ≤ Lν := by positivity
  have hν_lip : ∀ y ∈ Metric.ball y₀ rB, ∀ y' ∈ Metric.ball y₀ rB,
      HolBd (1/2) (fun z => ν y z - ν y' z) (Lν * ‖y - y'‖) := by
    intro y hy y' hy'
    have hMdiff : ∀ z, ‖z‖ ≤ 2 → ‖μ (y, (δ : ℂ) * z) - μ (y', (δ : ℂ) * z)‖ ≤ M₁ * ‖y - y'‖ := by
      intro z hz
      have h1 := hμ_lip (y, (δ : ℂ) * z) (hmemK y hy z hz) (y', (δ : ℂ) * z) (hmemK y' hy' z hz)
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ hM₁.le)
      rw [Prod.norm_def]
      simp only [Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero]
      exact max_le le_rfl (norm_nonneg _)
    have hbd : ∀ z, ‖ν y z - ν y' z‖ ≤ M₁ * ‖y - y'‖ := by
      intro z
      by_cases hz : ‖z‖ ≤ 2
      · simp only [ν, hz, ↓reduceIte, ← mul_sub, norm_mul, Complex.norm_real]
        calc ‖χ z‖ * ‖μ (y, (δ : ℂ) * z) - μ (y', (δ : ℂ) * z)‖
            ≤ 1 * (M₁ * ‖y - y'‖) := mul_le_mul (hχ_bound z) (hMdiff z hz) (norm_nonneg _) zero_le_one
          _ = M₁ * ‖y - y'‖ := one_mul _
      · rw [hν_supp y z (le_of_not_ge hz), hν_supp y' z (le_of_not_ge hz), sub_self, norm_zero]
        positivity
    -- Mixed difference bound using MVT on `z ↦ μ(y, δz) - μ(y', δz)`
    have hmixed : ∀ z w, ‖z‖ ≤ 2 → ‖w‖ ≤ 2 →
        ‖(μ (y, (δ : ℂ) * z) - μ (y', (δ : ℂ) * z)) -
          (μ (y, (δ : ℂ) * w) - μ (y', (δ : ℂ) * w))‖ ≤ M₂ * δ * ‖y - y'‖ * ‖z - w‖ := by
      intro z w hz hw
      let φ : ℂ → ℂ := fun ζ => μ (y, (δ : ℂ) * ζ) - μ (y', (δ : ℂ) * ζ)
      have hconv : Convex ℝ (closedBall (0 : ℂ) 2) := convex_closedBall 0 2
      have hdiff_φ : ∀ ζ ∈ closedBall (0 : ℂ) 2, DifferentiableAt ℝ φ ζ ∧
          ‖fderiv ℝ φ ζ‖ ≤ M₂ * δ * ‖y - y'‖ := by
        intro ζ hζ
        rw [mem_closedBall, dist_zero_right] at hζ
        have hinc : HasFDerivAt (fun t : ℂ => (y, (δ : ℂ) * t))
            ((0 : ℂ →L[ℝ] E).prod ((δ : ℝ) • ContinuousLinearMap.id ℝ ℂ)) ζ := by
          have h1 : HasFDerivAt (fun t : ℂ => (δ : ℂ) * t) ((δ : ℝ) • ContinuousLinearMap.id ℝ ℂ) ζ := by
            simpa only [Complex.real_smul] using (hasFDerivAt_id ζ).const_smul δ
          exact (hasFDerivAt_const y ζ).prod h1
        have hinc' : HasFDerivAt (fun t : ℂ => (y', (δ : ℂ) * t))
            ((0 : ℂ →L[ℝ] E).prod ((δ : ℝ) • ContinuousLinearMap.id ℝ ℂ)) ζ := by
          have h1 : HasFDerivAt (fun t : ℂ => (δ : ℂ) * t) ((δ : ℝ) • ContinuousLinearMap.id ℝ ℂ) ζ := by
            simpa only [Complex.real_smul] using (hasFDerivAt_id ζ).const_smul δ
          exact (hasFDerivAt_const y' ζ).prod h1
        have hμ1 := ((hμ.differentiableOn (by decide : (1 : WithTop ℕ∞) ≤ 2)).differentiableAt
          (hopen.mem_nhds (hKsub (hmemK y hy ζ hζ)))).hasFDerivAt
        have hμ2 := ((hμ.differentiableOn (by decide : (1 : WithTop ℕ∞) ≤ 2)).differentiableAt
          (hopen.mem_nhds (hKsub (hmemK y' hy' ζ hζ)))).hasFDerivAt
        have hφd : HasFDerivAt φ
            ((fderiv ℝ μ (y, (δ : ℂ) * ζ)).comp ((0 : ℂ →L[ℝ] E).prod ((δ : ℝ) • ContinuousLinearMap.id ℝ ℂ)) -
             (fderiv ℝ μ (y', (δ : ℂ) * ζ)).comp ((0 : ℂ →L[ℝ] E).prod ((δ : ℝ) • ContinuousLinearMap.id ℝ ℂ))) ζ :=
          (hμ1.comp ζ hinc).sub (hμ2.comp ζ hinc')
        refine ⟨hφd.differentiableAt, ?_⟩
        rw [hφd.fderiv]
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
        simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.prod_apply, ContinuousLinearMap.zero_apply,
          ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply]
        rw [← ContinuousLinearMap.sub_apply]
        calc ‖(fderiv ℝ μ (y, (δ : ℂ) * ζ) - fderiv ℝ μ (y', (δ : ℂ) * ζ)) (0, δ • v)‖
            ≤ ‖fderiv ℝ μ (y, (δ : ℂ) * ζ) - fderiv ℝ μ (y', (δ : ℂ) * ζ)‖ * ‖((0 : E), δ • v)‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ (M₂ * ‖((y, (δ : ℂ) * ζ) : E × ℂ) - (y', (δ : ℂ) * ζ)‖) * (δ * ‖v‖) := by
              gcongr
              · exact hDF_lip _ (hmemK y hy ζ hζ) _ (hmemK y' hy' ζ hζ)
              · rw [Prod.norm_def, norm_zero, norm_smul, Real.norm_of_nonneg hδ_pos.le]
                exact max_le (by positivity) le_rfl
          _ = M₂ * δ * ‖y - y'‖ * ‖v‖ := by
              have hpn : ‖((y, (δ : ℂ) * ζ) : E × ℂ) - (y', (δ : ℂ) * ζ)‖ = ‖y - y'‖ := by
                rw [Prod.norm_def]; simp
              rw [hpn]; ring
      exact hconv.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
        (fun ζ hζ => (hdiff_φ ζ hζ).1) (fun ζ hζ => (hdiff_φ ζ hζ).2)
        (by simpa [mem_closedBall, dist_zero_right] using hw)
        (by simpa [mem_closedBall, dist_zero_right] using hz)
    have hlip : ∀ z w, ‖(ν y z - ν y' z) - (ν y w - ν y' w)‖ ≤
        ((Lχ * M₁ + M₂ * δ) * ‖y - y'‖) * ‖z - w‖ := by
      intro z w
      by_cases hz : ‖z‖ ≤ 2
      · by_cases hw : ‖w‖ ≤ 2
        · simp only [ν, hz, hw, ↓reduceIte, ← mul_sub]
          set d : ℂ → ℂ := fun ζ => μ (y, (δ : ℂ) * ζ) - μ (y', (δ : ℂ) * ζ)
          have hsplit : (χ z : ℂ) * d z - (χ w : ℂ) * d w =
              ((χ z - χ w : ℝ) : ℂ) * d z + (χ w : ℂ) * (d z - d w) := by
            push_cast; ring
          rw [hsplit]
          calc ‖((χ z - χ w : ℝ) : ℂ) * d z + (χ w : ℂ) * (d z - d w)‖
              ≤ ‖((χ z - χ w : ℝ) : ℂ) * d z‖ + ‖(χ w : ℂ) * (d z - d w)‖ := norm_add_le _ _
            _ = ‖χ z - χ w‖ * ‖d z‖ + ‖χ w‖ * ‖d z - d w‖ := by
                simp only [norm_mul, Complex.norm_real]
            _ ≤ (Lχ * ‖z - w‖) * (M₁ * ‖y - y'‖) + 1 * (M₂ * δ * ‖y - y'‖ * ‖z - w‖) := by
                gcongr
                · exact hχ_lip z w
                · exact hMdiff z hz
                · exact hχ_bound w
                · exact hmixed z w hz hw
            _ = ((Lχ * M₁ + M₂ * δ) * ‖y - y'‖) * ‖z - w‖ := by ring
        · rw [hν_supp y w (le_of_not_ge hw), hν_supp y' w (le_of_not_ge hw), sub_self, sub_zero]
          simp only [ν, hz, ↓reduceIte, ← mul_sub, norm_mul, Complex.norm_real]
          have hχw0 : χ w = 0 := hχ_zero w (le_of_not_ge hw)
          calc ‖χ z‖ * ‖μ (y, (δ : ℂ) * z) - μ (y', (δ : ℂ) * z)‖
              = ‖χ z - χ w‖ * ‖μ (y, (δ : ℂ) * z) - μ (y', (δ : ℂ) * z)‖ := by rw [hχw0, sub_zero]
            _ ≤ (Lχ * ‖z - w‖) * (M₁ * ‖y - y'‖) := by
                gcongr
                · exact hχ_lip z w
                · exact hMdiff z hz
            _ ≤ ((Lχ * M₁ + M₂ * δ) * ‖y - y'‖) * ‖z - w‖ := by
                have : 0 ≤ M₂ * δ * ‖y - y'‖ * ‖z - w‖ := by positivity
                nlinarith
      · by_cases hw : ‖w‖ ≤ 2
        · rw [hν_supp y z (le_of_not_ge hz), hν_supp y' z (le_of_not_ge hz), sub_self, zero_sub,
            norm_neg]
          simp only [ν, hw, ↓reduceIte, ← mul_sub, norm_mul, Complex.norm_real]
          have hχz0 : χ z = 0 := hχ_zero z (le_of_not_ge hz)
          calc ‖χ w‖ * ‖μ (y, (δ : ℂ) * w) - μ (y', (δ : ℂ) * w)‖
              = ‖χ w - χ z‖ * ‖μ (y, (δ : ℂ) * w) - μ (y', (δ : ℂ) * w)‖ := by rw [hχz0, sub_zero]
            _ ≤ (Lχ * ‖w - z‖) * (M₁ * ‖y - y'‖) := by
                gcongr
                · exact hχ_lip w z
                · exact hMdiff w hw
            _ ≤ ((Lχ * M₁ + M₂ * δ) * ‖y - y'‖) * ‖z - w‖ := by
                rw [norm_sub_rev]
                have : 0 ≤ M₂ * δ * ‖y - y'‖ * ‖z - w‖ := by positivity
                nlinarith
        · rw [hν_supp y z (le_of_not_ge hz), hν_supp y' z (le_of_not_ge hz),
            hν_supp y w (le_of_not_ge hw), hν_supp y' w (le_of_not_ge hw)]
          simp only [sub_self, norm_zero]
          positivity
    refine (holBd_of_lip (by norm_num) (by norm_num) (by positivity) (by positivity) hbd hlip).mono ?_
    exact le_of_eq (by dsimp only [Lν]; ring)
  -- For each `y ∈ ball y₀ rB`, solve `g y = ν y * (1 + S (g y))`
  have hex_g : ∀ y : E, ∃ g : ℂ → ℂ, y ∈ Metric.ball y₀ rB →
      HolBd (1/2) g (4 * ε₀) ∧ (∀ z, 3 < ‖z‖ → g z = 0) ∧
      (∀ z, g z = ν y z * (1 + beurlingC g z)) ∧
      (∀ z, ‖fderiv ℝ (cauchyC g) z‖ ≤ 1/2) ∧
      (∀ y' ∈ Metric.ball y₀ rB, ∀ g' : ℂ → ℂ,
        HolBd (1/2) g' (4 * ε₀) → (∀ z, 3 < ‖z‖ → g' z = 0) →
        (∀ z, g' z = ν y' z * (1 + beurlingC g' z)) →
        HolBd (1/2) (fun z => g z - g' z) (4 * (1 + 4 * K * ε₀) * (Lν * ‖y - y'‖))) := by
    intro y
    by_cases hy : y ∈ Metric.ball y₀ rB
    · obtain ⟨g, hgHol, hgs, hgeq, hglip⟩ := hsolve (ν y) ((hν_hol y hy).mono hε_le) (hν_supp3 y)
      -- Refine `HolBd (1/2) g (4 * ε₀)` to `‖DF(cauchyC g)‖ ≤ 1/2`
      -- Notice `g = ν y * (1 + S g)` gives `‖g z‖ ≤ ε * (1 + 4 * K * ε₀)`
      have hDF_cauchy : ∀ z, ‖fderiv ℝ (cauchyC g) z‖ ≤ 1/2 := by
        intro z
        have hSg := hSK g (4 * ε₀) hgHol hgs
        have h1 : ‖fderiv ℝ (cauchyC g) z 1‖ ≤ K * (4 * ε₀) + 4 * ε₀ := by
          rw [fderiv_cauchyC_one hgHol hgs z]
          exact (norm_add_le _ _).trans (add_le_add (hSg.bound z) (hgHol.bound z))
        have h2 : ‖fderiv ℝ (cauchyC g) z Complex.I‖ ≤ K * (4 * ε₀) + 4 * ε₀ := by
          rw [fderiv_cauchyC_I hgHol hgs z, norm_mul, Complex.norm_I, one_mul]
          exact (norm_sub_le _ _).trans (add_le_add (hSg.bound z) (hgHol.bound z))
        have h3 := opNorm_complex_le (fderiv ℝ (cauchyC g) z)
        linarith
      exact ⟨g, fun _ => ⟨hgHol, hgs, hgeq, hDF_cauchy, fun y' hy' g' hg' hg's hg'eq =>
        hglip (ν y') g' (Lν * ‖y - y'‖) ((hν_hol y' hy').mono hε_le) (hν_supp3 y')
          hg' hg's hg'eq (hν_lip y hy y' hy')⟩⟩
    · exact ⟨fun _ => 0, fun h => absurd h hy⟩
  choose g hg_prop using hex_g
  -- Define `F y z := z + cauchyC (g y) z - cauchyC (g y) 0`
  let F : E → ℂ → ℂ := fun y z => z + cauchyC (g y) z - cauchyC (g y) 0
  have hF0 : ∀ y, F y 0 = 0 := fun y => by simp [F]
  have hFc1 : ∀ y ∈ Metric.ball y₀ rB, ContDiff ℝ 1 (F y) := by
    intro y hy
    obtain ⟨hgHol, hgs, _, _, _⟩ := hg_prop y hy
    have hTc := contDiff_cauchyC hgHol hgs
    exact (contDiff_id.add hTc).sub contDiff_const
  have hDF_sub : ∀ y ∈ Metric.ball y₀ rB, ∀ z, ‖fderiv ℝ (fun ζ => F y ζ - ζ) z‖ ≤ 1/2 := by
    intro y hy z
    obtain ⟨_, _, _, hDFc, _⟩ := hg_prop y hy
    have heq : (fun ζ => F y ζ - ζ) = (fun ζ => cauchyC (g y) ζ - cauchyC (g y) 0) := by
      funext ζ; simp only [F]; ring
    rw [heq]
    have hderiv : fderiv ℝ (fun ζ => cauchyC (g y) ζ - cauchyC (g y) 0) z =
        fderiv ℝ (cauchyC (g y)) z := by
      have hsub := ((contDiff_cauchyC (hg_prop y hy).1 (hg_prop y hy).2.1).differentiable le_rfl z).hasFDerivAt.sub
        (hasFDerivAt_const (cauchyC (g y) 0) z)
      simpa using hsub.fderiv
    rw [hderiv]
    exact hDFc z
  -- Construct global inverse `H y` for each `y`
  have hex_H : ∀ y : E, ∃ H : ℂ → ℂ, y ∈ Metric.ball y₀ rB →
      (∀ z, H (F y z) = z) ∧
      (∀ w, F y (H w) = w) ∧
      (∀ z₁ z₂, (1/2 : ℝ) * ‖z₁ - z₂‖ ≤ ‖F y z₁ - F y z₂‖) ∧
      (∀ z₁ z₂, ‖F y z₁ - F y z₂‖ ≤ (3/2 : ℝ) * ‖z₁ - z₂‖) ∧
      (∀ w₁ w₂, ‖H w₁ - H w₂‖ ≤ 2 * ‖w₁ - w₂‖) ∧
      (∀ w, ∃ e : ℂ ≃L[ℝ] ℂ,
        HasFDerivAt (F y) (e : ℂ →L[ℝ] ℂ) (H w) ∧
        HasFDerivAt H (e.symm : ℂ →L[ℝ] ℂ) w) := by
    intro y
    by_cases hy : y ∈ Metric.ball y₀ rB
    · obtain ⟨H, h1, h2, h3, h4, h5, h6⟩ :=
        exists_global_inverse_of_norm_sub_id_le (hFc1 y hy) (hDF_sub y hy)
      exact ⟨H, fun _ => ⟨h1, h2, h3, h4, h5, h6⟩⟩
    · exact ⟨fun _ => 0, fun h => absurd h hy⟩
  choose H hH_prop using hex_H
  -- Uniform Lipschitz constant for `F y z` in `y`
  set CF : ℝ := 18 * (4 * (1 + 4 * K * ε₀) * Lν)
  have hCF0 : 0 ≤ CF := by positivity
  have hF_lip_y : ∀ y ∈ Metric.ball y₀ rB, ∀ y' ∈ Metric.ball y₀ rB, ∀ z : ℂ,
      ‖F y z - F y' z‖ ≤ CF * ‖y - y'‖ := by
    intro y hy y' hy' z
    obtain ⟨hg1, hgs1, hgeq1, _, hglip1⟩ := hg_prop y hy
    obtain ⟨hg2, hgs2, hgeq2, _, _⟩ := hg_prop y' hy'
    have hgd := hglip1 y' hy' (g y') hg2 hgs2 hgeq2
    have hD0 : 0 ≤ 4 * (1 + 4 * K * ε₀) * (Lν * ‖y - y'‖) := by positivity
    have hz_bd := norm_cauchyC_sub_le hg1 hgs1 hg2 hgs2 hD0 (fun ζ => hgd.bound ζ) z
    have h0_bd := norm_cauchyC_sub_le hg1 hgs1 hg2 hgs2 hD0 (fun ζ => hgd.bound ζ) 0
    have hsplit : F y z - F y' z =
        (cauchyC (g y) z - cauchyC (g y') z) - (cauchyC (g y) 0 - cauchyC (g y') 0) := by
      simp only [F]; ring
    rw [hsplit]
    calc ‖(cauchyC (g y) z - cauchyC (g y') z) - (cauchyC (g y) 0 - cauchyC (g y') 0)‖
        ≤ ‖cauchyC (g y) z - cauchyC (g y') z‖ + ‖cauchyC (g y) 0 - cauchyC (g y') 0‖ :=
          norm_sub_le _ _
      _ ≤ 9 * (4 * (1 + 4 * K * ε₀) * (Lν * ‖y - y'‖)) +
            9 * (4 * (1 + 4 * K * ε₀) * (Lν * ‖y - y'‖)) := add_le_add hz_bd h0_bd
      _ = CF * ‖y - y'‖ := by dsimp only [CF]; ring
  -- Joint continuity of `F` on `ball y₀ rB ×ˢ univ`
  have hF_cont : ContinuousOn (fun p : E × ℂ => F p.1 p.2) (Metric.ball y₀ rB ×ˢ Set.univ) := by
    refine Metric.continuousOn_iff.mpr fun p hp εc hεc => ?_
    have hy : p.1 ∈ Metric.ball y₀ rB := hp.1
    set L := CF + 3/2
    have hL : 0 < L := by positivity
    refine ⟨εc / L, div_pos hεc hL, fun q hq hdist => ?_⟩
    have hy' : q.1 ∈ Metric.ball y₀ rB := hq.1
    rw [dist_eq_norm] at hdist ⊢
    have h1 : ‖q.1 - p.1‖ < εc / L := lt_of_le_of_lt (le_max_left _ _) (by simpa [Prod.norm_def] using hdist)
    have h2 : ‖q.2 - p.2‖ < εc / L := lt_of_le_of_lt (le_max_right _ _) (by simpa [Prod.norm_def] using hdist)
    calc ‖F q.1 q.2 - F p.1 p.2‖
        = ‖(F q.1 q.2 - F p.1 q.2) + (F p.1 q.2 - F p.1 p.2)‖ := by ring_nf
      _ ≤ ‖F q.1 q.2 - F p.1 q.2‖ + ‖F p.1 q.2 - F p.1 p.2‖ := norm_add_le _ _
      _ ≤ CF * ‖q.1 - p.1‖ + (3/2 : ℝ) * ‖q.2 - p.2‖ :=
          add_le_add (hF_lip_y q.1 hy' p.1 hy q.2) ((hH_prop p.1 hy).2.2.2.1 q.2 p.2)
      _ ≤ CF * (εc / L) + (3/2 : ℝ) * ‖q.2 - p.2‖ :=
          add_le_add (mul_le_mul_of_nonneg_left h1.le hCF0) le_rfl
      _ < CF * (εc / L) + (3/2 : ℝ) * (εc / L) :=
          add_lt_add_left (mul_lt_mul_of_pos_left h2 (by norm_num)) _
      _ = L * (εc / L) := by dsimp only [L]; ring
      _ = εc := mul_div_cancel₀ εc hL.ne'
  -- Joint continuity of `H` on `ball y₀ rB ×ˢ univ`
  have hH_cont : ContinuousOn (fun p : E × ℂ => H p.1 p.2) (Metric.ball y₀ rB ×ˢ Set.univ) := by
    refine Metric.continuousOn_iff.mpr fun p hp εc hεc => ?_
    have hy : p.1 ∈ Metric.ball y₀ rB := hp.1
    set L := 2 * CF + 2
    have hL : 0 < L := by positivity
    refine ⟨εc / L, div_pos hεc hL, fun q hq hdist => ?_⟩
    have hy' : q.1 ∈ Metric.ball y₀ rB := hq.1
    rw [dist_eq_norm] at hdist ⊢
    have h1 : ‖q.1 - p.1‖ < εc / L := lt_of_le_of_lt (le_max_left _ _) (by simpa [Prod.norm_def] using hdist)
    have h2 : ‖q.2 - p.2‖ < εc / L := lt_of_le_of_lt (le_max_right _ _) (by simpa [Prod.norm_def] using hdist)
    have hH_y : ‖H q.1 q.2 - H p.1 q.2‖ ≤ 2 * CF * ‖q.1 - p.1‖ := by
      have hinv := (hH_prop p.1 hy).1 (H q.1 q.2)
      have hFHq := (hH_prop q.1 hy').2.1 q.2
      calc ‖H q.1 q.2 - H p.1 q.2‖
          = ‖H p.1 (F p.1 (H q.1 q.2)) - H p.1 (F q.1 (H q.1 q.2))‖ := by rw [hinv, hFHq]
        _ ≤ 2 * ‖F p.1 (H q.1 q.2) - F q.1 (H q.1 q.2)‖ := (hH_prop p.1 hy).2.2.2.2.1 _ _
        _ = 2 * ‖F q.1 (H q.1 q.2) - F p.1 (H q.1 q.2)‖ := by rw [norm_sub_rev]
        _ ≤ 2 * (CF * ‖q.1 - p.1‖) := by gcongr; exact hF_lip_y q.1 hy' p.1 hy (H q.1 q.2)
        _ = 2 * CF * ‖q.1 - p.1‖ := by ring
    calc ‖H q.1 q.2 - H p.1 p.2‖
        = ‖(H q.1 q.2 - H p.1 q.2) + (H p.1 q.2 - H p.1 p.2)‖ := by ring_nf
      _ ≤ ‖H q.1 q.2 - H p.1 q.2‖ + ‖H p.1 q.2 - H p.1 p.2‖ := norm_add_le _ _
      _ ≤ 2 * CF * ‖q.1 - p.1‖ + 2 * ‖q.2 - p.2‖ :=
          add_le_add hH_y ((hH_prop p.1 hy).2.2.2.2.1 q.2 p.2)
      _ ≤ 2 * CF * (εc / L) + 2 * ‖q.2 - p.2‖ :=
          add_le_add (mul_le_mul_of_nonneg_left h1.le (by positivity)) le_rfl
      _ < 2 * CF * (εc / L) + 2 * (εc / L) :=
          add_lt_add_left (mul_lt_mul_of_pos_left h2 (by norm_num)) _
      _ = L * (εc / L) := by dsimp only [L]; ring
      _ = εc := mul_div_cancel₀ εc hL.ne'
  -- Assemble all conclusions
  refine ⟨rB, δ, hrB_pos, hrB_le.trans (half_lt_self hρB).le, hδ_pos,
    lt_of_le_of_lt h2δ_le (half_lt_self hρZ), F, H,
    hF_cont, hH_cont, ?_, ?_, ?_, ?_, hFc1, ?_, ?_⟩
  · intro y hy
    refine ⟨hF0 y, ?_⟩
    have := (hH_prop y hy).1 0
    rwa [hF0 y] at this
  · intro y hy z; exact (hH_prop y hy).1 z
  · intro y hy w; exact (hH_prop y hy).2.1 w
  · intro y hy w hw
    rw [mem_ball, dist_zero_right] at hw ⊢
    have hH0 : H y 0 = 0 := by
      have := (hH_prop y hy).1 0; rwa [hF0 y] at this
    have hlip := (hH_prop y hy).2.2.2.2.1 w 0
    rw [hH0, sub_zero, sub_zero] at hlip
    linarith
  · intro y hy w; exact (hH_prop y hy).2.2.2.2.2 w
  · -- Beltrami PDE on `ball 0 1`
    intro y hy z hz
    obtain ⟨hgHol, hgs, hgeq, _, _⟩ := hg_prop y hy
    have hTc := contDiff_cauchyC hgHol hgs
    have hFd : HasFDerivAt (F y) (ContinuousLinearMap.id ℝ ℂ + fderiv ℝ (cauchyC (g y)) z) z := by
      have h1 := ((hasFDerivAt_id z).add (hTc.differentiable le_rfl z).hasFDerivAt).sub
        (hasFDerivAt_const (cauchyC (g y) 0) z)
      simpa [F] using h1
    rw [hFd.fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.id_apply]
    rw [fderiv_cauchyC_one hgHol hgs z, fderiv_cauchyC_I hgHol hgs z]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    have hdbar : (2 : ℝ)⁻¹ • ((1 + (beurlingC (g y) z + g y z)) +
        Complex.I * (Complex.I + Complex.I * (beurlingC (g y) z - g y z))) = g y z := by
      simp only [Complex.real_smul]
      push_cast
      linear_combination (1/2 : ℂ) * (1 + beurlingC (g y) z - g y z) * hI2
    have hdz : (2 : ℝ)⁻¹ • ((1 + (beurlingC (g y) z + g y z)) -
        Complex.I * (Complex.I + Complex.I * (beurlingC (g y) z - g y z))) =
        1 + beurlingC (g y) z := by
      simp only [Complex.real_smul]
      push_cast
      linear_combination -(1/2 : ℂ) * (1 + beurlingC (g y) z - g y z) * hI2
    rw [hdbar, hdz, hgeq z]
    have hz1 : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz
    have hz2 : ‖z‖ ≤ 2 := by
      rw [mem_closedBall, dist_zero_right] at hz1; linarith
    simp only [ν, hz2, ↓reduceIte, hχ_one z hz1, Complex.ofReal_one, one_mul]

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMUnique.Cont.Isothermal
