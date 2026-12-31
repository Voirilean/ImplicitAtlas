import Mathlib
import ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison.SectionPush
import ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison.SplitPartition

/-!
# The continuous linear pairing `DualSpace d →ₗ[ℝ] (Y →L[ℝ] ℝ)`

Using a `SplitBallCover`, we glue the local dual forms `dualFrame (P.coordFrame y) (localDensity P g y)`
against a partition of unity `C.χ_ext`, define the global pairing on `Y`, and prove its continuity
and `ℝ`-linearity.
-/

noncomputable section

open Set Filter Metric MeasureTheory TopologicalSpace
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.GW.NodalIndex
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.Components
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Cokernel
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization
open scoped Topology Manifold ContDiff BigOperators Classical ENNReal

namespace ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison

section SobolevL2

lemma memℒp_of_isChartSobolev {U : Set PlaneCoord} {m : ℕ} {f : PlaneCoord → ℝ}
    (hf : IsChartSobolev U m 2 f) :
    Memℒp f 2 (volume.restrict U) := by
  obtain ⟨G, hG⟩ := hf
  have h00 : (0, 0) ∈ chartMultiIndices m := by simp [chartMultiIndices]
  exact (hG (0, 0) h00).2.ae_eq (hG (0, 0) h00).1.symm

lemma eLpNorm_le_chartSobolevNorm {U : Set PlaneCoord} {m : ℕ} {f : PlaneCoord → ℝ}
    (hf : IsChartSobolev U m 2 f) :
    (eLpNorm f 2 (volume.restrict U)).toReal ≤ chartSobolevNorm U m 2 f := by
  obtain ⟨G, hG⟩ := hf
  have h00 : (0, 0) ∈ chartMultiIndices m := by simp [chartMultiIndices]
  have hfin : chartJetNormPow U m 2 G ≠ ⊤ :=
    (ENNReal.sum_lt_top.2 fun ab hab =>
      (eLpNorm_lt_top_iff_lintegral_rpow_nnnorm_lt_top (by norm_num) (by norm_num)).1
        (hG ab hab).2.2).ne
  have hpow_le : ∫⁻ x in U, (‖f x‖₊ : ℝ≥0∞) ^ (2 : ℝ≥0∞).toReal ≤
      chartSobolevNormPow U m 2 f := by
    refine le_iInf fun H => le_iInf fun hH => ?_
    have hae : f =ᵐ[volume.restrict U] H (0, 0) := (hH (0, 0) h00).1
    have hl : ∫⁻ x in U, (‖f x‖₊ : ℝ≥0∞) ^ (2 : ℝ≥0∞).toReal =
        ∫⁻ x in U, (‖H (0, 0) x‖₊ : ℝ≥0∞) ^ (2 : ℝ≥0∞).toReal :=
      lintegral_congr_ae (hae.mono fun _ hy => by dsimp only; rw [hy])
    rw [hl]
    exact Finset.single_le_sum
      (f := fun ab => ∫⁻ x in U, (‖H ab x‖₊ : ℝ≥0∞) ^ (2 : ℝ≥0∞).toReal)
      (fun _ _ => zero_le _) h00
  have he_le : eLpNorm f 2 (volume.restrict U) ≤ chartSobolevENorm U m 2 f := by
    rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
    exact ENNReal.rpow_le_rpow hpow_le (by norm_num)
  have hsob_fin : chartSobolevENorm U m 2 f ≠ ⊤ := by
    have h1 : chartSobolevNormPow U m 2 f ≤ chartJetNormPow U m 2 G := iInf₂_le G hG
    exact ne_top_of_le_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hfin)
      (ENNReal.rpow_le_rpow h1 (by norm_num))
  exact ENNReal.toReal_mono hsob_fin he_le

lemma integrable_mul_of_isChartSobolev {U : Set PlaneCoord} (hU : volume U < ⊤) {m : ℕ}
    {f ψ : PlaneCoord → ℝ} (hf : IsChartSobolev U m 2 f) (hψ : Continuous ψ)
    {M : ℝ} (hM : ∀ x, ‖ψ x‖ ≤ M) :
    IntegrableOn (fun x => f x * ψ x) U volume ∧
      ‖∫ x in U, f x * ψ x‖ ≤
        max M 0 * (volume U).toReal ^ (1 / 2 : ℝ) * chartSobolevNorm U m 2 f := by
  haveI : IsFiniteMeasure (volume.restrict U) := ⟨by simpa using hU⟩
  have hf2 : Memℒp f 2 (volume.restrict U) := memℒp_of_isChartSobolev hf
  have hf1 : Integrable f (volume.restrict U) := hf2.integrable one_le_two
  have hint : IntegrableOn (fun x => f x * ψ x) U volume :=
    (hf1.bdd_mul hψ.aestronglyMeasurable
      ⟨max M 0, fun x => (hM x).trans (le_max_left _ _)⟩).congr
      (Eventually.of_forall fun x => mul_comm _ _)
  refine ⟨hint, ?_⟩
  have hbound1 : ‖∫ x in U, f x * ψ x‖ ≤ max M 0 * ∫ x in U, ‖f x‖ := by
    calc ‖∫ x in U, f x * ψ x‖
        ≤ ∫ x in U, ‖f x * ψ x‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ x in U, max M 0 * ‖f x‖ := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun x => norm_nonneg _)
            (hf1.norm.const_mul (max M 0)) (Eventually.of_forall fun x => ?_)
          dsimp only
          rw [norm_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right ((hM x).trans (le_max_left _ _)) (norm_nonneg _)
      _ = max M 0 * ∫ x in U, ‖f x‖ := by
          simpa only [smul_eq_mul] using integral_smul (max M 0) (fun x => ‖f x‖)
  have hL1 : ∫ x in U, ‖f x‖ = (eLpNorm f 1 (volume.restrict U)).toReal := by
    rw [eLpNorm_one_eq_lintegral_enorm, integral_norm_eq_lintegral_enorm hf1.aestronglyMeasurable]
  have hL12 : eLpNorm f 1 (volume.restrict U) ≤
      eLpNorm f 2 (volume.restrict U) * (volume.restrict U Set.univ) ^ (1 / (1 : ℝ) - 1 / (2 : ℝ)) :=
    eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num) hf2.aestronglyMeasurable
  have hL12_real : (eLpNorm f 1 (volume.restrict U)).toReal ≤
      (eLpNorm f 2 (volume.restrict U)).toReal * (volume U).toReal ^ (1 / 2 : ℝ) := by
    have hfin1 : eLpNorm f 2 (volume.restrict U) ≠ ⊤ := hf2.2.ne
    have hfin2 : (volume U) ^ (1 / 2 : ℝ) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by norm_num) hU.ne
    have hsub : (1 / (1 : ℝ) - 1 / (2 : ℝ)) = (1 / 2 : ℝ) := by norm_num
    rw [Measure.restrict_apply_univ, hsub] at hL12
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top hfin1 hfin2) hL12
    rwa [ENNReal.toReal_mul, ← ENNReal.toReal_rpow] at h
  calc ‖∫ x in U, f x * ψ x‖
      ≤ max M 0 * ∫ x in U, ‖f x‖ := hbound1
    _ = max M 0 * (eLpNorm f 1 (volume.restrict U)).toReal := by rw [hL1]
    _ ≤ max M 0 * ((eLpNorm f 2 (volume.restrict U)).toReal * (volume U).toReal ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hL12_real (le_max_right _ _)
    _ ≤ max M 0 * (chartSobolevNorm U m 2 f * (volume U).toReal ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (eLpNorm_le_chartSobolevNorm hf)
            (Real.rpow_nonneg ENNReal.toReal_nonneg _))
          (le_max_right _ _)
    _ = max M 0 * (volume U).toReal ^ (1 / 2 : ℝ) * chartSobolevNorm U m 2 f := by ring

end SobolevL2

section PairingDef

variable {Γ : NodalCurve} {A ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
  {B : CompactNormalizedBundle Γ.N A ι} {n : ℕ} {d : Divisors Γ n} {τ : FrameFamily Γ A ι n}

/-- Local smooth compactly supported weight for `g : DualSpace d` on patch `j` of `C`. -/
def pairingWeight (C : SplitBallCover B d τ) (g : DualSpace d) (j : C.t) (y : PlaneCoord) :
    ι → ℝ :=
  if y ∈ (C.P j).coordOpen then
    C.χ_ext j y • dualFrame ((C.P j).coordFrame y) (localDensity (C.P j) g y)
  else 0

lemma pairingWeight_eq_of_mem (C : SplitBallCover B d τ) (g : DualSpace d) (j : C.t)
    {y : PlaneCoord} (hy : y ∈ (C.P j).coordOpen) :
    pairingWeight C g j y =
      C.χ_ext j y • dualFrame ((C.P j).coordFrame y) (localDensity (C.P j) g y) :=
  if_pos hy

lemma pairingWeight_supp (C : SplitBallCover B d τ) (g : DualSpace d) (j : C.t)
    {y : PlaneCoord} (hy : y ∉ closedBall (C.c j) (2 * C.r j)) :
    pairingWeight C g j y = 0 := by
  unfold pairingWeight
  split_ifs with h
  · rw [C.χ_ext_supp j hy, zero_smul]
  · rfl

lemma pairingWeight_contDiff (hHol : HolomorphicCharts Γ B)
    (C : SplitBallCover B d τ) (g : DualSpace d) (j : C.t) :
    ContDiff ℝ ∞ (pairingWeight C g j) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ (C.P j).coordOpen
  · have hopen := (C.P j).isOpen_coordOpen hHol
    have hd : ContDiffOn ℝ ∞
        (fun x => dualFrame ((C.P j).coordFrame x) (localDensity (C.P j) g x))
        (C.P j).coordOpen :=
      dualFrame_contDiffOn hopen (C.P j).coordFrame ((C.P j).coordFrame_contDiffOn hHol)
        (localDensity_contDiffOn hHol (C.P j) g)
    have hsm : ContDiffAt ℝ ∞
        (fun x => C.χ_ext j x • dualFrame ((C.P j).coordFrame x) (localDensity (C.P j) g x)) y :=
      (C.χ_ext_contDiff j).contDiffAt.smul (hd.contDiffAt (hopen.mem_nhds hy))
    refine hsm.congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hy] with x hx
    exact pairingWeight_eq_of_mem C g j hx
  · have hy2 : y ∉ closedBall (C.c j) (2 * C.r j) := fun hm =>
      hy ((C.hsub j) ((closedBall_subset_closedBall (by linarith [C.hr j])) hm))
    refine (contDiffAt_const (c := (0 : ι → ℝ))).congr_of_eventuallyEq ?_
    have hcl : IsClosed (closedBall (C.c j) (2 * C.r j)) := isClosed_ball
    filter_upwards [hcl.isOpen_compl.mem_nhds hy2] with x hx
    exact pairingWeight_supp C g j hx

lemma pairingWeight_isTest (hHol : HolomorphicCharts Γ B)
    (C : SplitBallCover B d τ) (g : DualSpace d) (j : C.t) (i : ι) :
    IsChartTestFunction (B.S.core (C.a j)) (fun y => pairingWeight C g j y i) := by
  have hsub2 : closedBall (C.c j) (2 * C.r j) ⊆ B.S.core (C.a j) :=
    (closedBall_subset_closedBall (by linarith [C.hr j])).trans (C.hsubCore j)
  have hsupp_sub : Function.support (fun y => pairingWeight C g j y i) ⊆
      closedBall (C.c j) (2 * C.r j) := by
    intro y hy
    by_contra hnot
    exact hy (by simp [pairingWeight_supp C g j hnot])
  refine ⟨fun m => ((contDiff_pi.1 (pairingWeight_contDiff hHol C g j)) i).of_le
      (WithTop.coe_le_coe.mpr le_top),
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) hsupp_sub, ?_⟩
  exact (closure_minimal hsupp_sub isClosed_ball).trans hsub2

lemma pairingWeight_add (hHol : HolomorphicCharts Γ B)
    (C : SplitBallCover B d τ) (g₁ g₂ : DualSpace d) (j : C.t) (y : PlaneCoord) :
    pairingWeight C (g₁ + g₂) j y = pairingWeight C g₁ j y + pairingWeight C g₂ j y := by
  unfold pairingWeight
  split_ifs with h
  · rw [localDensity_add hHol (C.P j) g₁ g₂ h, map_add, smul_add]
  · simp

lemma pairingWeight_smul (hHol : HolomorphicCharts Γ B)
    (C : SplitBallCover B d τ) (r : ℝ) (g : DualSpace d) (j : C.t) (y : PlaneCoord) :
    pairingWeight C (r • g) j y = r • pairingWeight C g j y := by
  unfold pairingWeight
  split_ifs with h
  · rw [localDensity_smul hHol (C.P j) r g h, _root_.map_smul, smul_comm]
  · simp

lemma pairingWeight_bdd (hHol : HolomorphicCharts Γ B)
    (C : SplitBallCover B d τ) (g : DualSpace d) (j : C.t) (i : ι) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y : PlaneCoord, ‖pairingWeight C g j y i‖ ≤ M := by
  have hcont : Continuous (fun y => ‖pairingWeight C g j y i‖) :=
    ((contDiff_pi.1 (pairingWeight_contDiff hHol C g j)) i).continuous.norm
  obtain ⟨M, hM⟩ := (isCompact_closedBall (C.c j) (2 * C.r j)).exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun y => ?_⟩
  by_cases hy : y ∈ closedBall (C.c j) (2 * C.r j)
  · have h1 := hM y hy
    rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
    exact h1.trans (le_max_left _ _)
  · rw [pairingWeight_supp C g j hy]; simp

variable {k : ℕ} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Raw value of the global pairing `⟨g, η⟩`. -/
def pairingVal (C : SplitBallCover B d τ) (RY : SobolevRealization B.S B.F (k - 1) 2 Y)
    (g : DualSpace d) (η : Y) : ℝ :=
  ∑ j : C.t, ∫ y in B.S.core (C.a j), ∑ i : ι, RY.sec η (C.a j) y i * pairingWeight C g j y i

lemma pairingVal_exists_bound (hHol : HolomorphicCharts Γ B)
    (C : SplitBallCover B d τ) (RY : SobolevRealization B.S B.F (k - 1) 2 Y)
    (g : DualSpace d) :
    ∃ K : ℝ, ∀ η : Y, ‖pairingVal C RY g η‖ ≤ K * ‖η‖ := by
  have hcore_fin : ∀ b : A, volume (B.S.core b) < ⊤ := fun b =>
    lt_of_le_of_lt (measure_mono subset_closure) (B.S.relCompact_core b).1.measure_lt_top
  choose M hM0 hM using fun (j : C.t) (i : ι) => pairingWeight_bdd hHol C g j i
  have hint : ∀ (η : Y) (j : C.t) (i : ι),
      IntegrableOn (fun y => RY.sec η (C.a j) y i * pairingWeight C g j y i)
        (B.S.core (C.a j)) volume := fun η j i =>
    (integrable_mul_of_isChartSobolev (hcore_fin (C.a j)) ((RY.mem η).2 (C.a j) i)
      ((contDiff_pi.1 (pairingWeight_contDiff hHol C g j)) i).continuous (hM j i)).1
  obtain ⟨_, c2, _, _, hYn⟩ := RY.norm_equiv
  let Kmax : ℝ := ∑ j : C.t, ∑ i : ι, M j i * (volume (B.S.core (C.a j))).toReal ^ (1 / 2 : ℝ)
  refine ⟨Kmax * c2, fun η => ?_⟩
  have h1 : ‖pairingVal C RY g η‖ ≤
      ∑ j : C.t, ∑ i : ι, M j i * (volume (B.S.core (C.a j))).toReal ^ (1 / 2 : ℝ) *
        chartSobolevNorm (B.S.core (C.a j)) (k - 1) 2 (fun y => RY.sec η (C.a j) y i) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [integral_finset_sum _ fun i _ => hint η j i]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    have hb := (integrable_mul_of_isChartSobolev (hcore_fin (C.a j)) ((RY.mem η).2 (C.a j) i)
      ((contDiff_pi.1 (pairingWeight_contDiff hHol C g j)) i).continuous (hM j i)).2
    rwa [max_eq_left (hM0 j i)] at hb
  have hsob_le : ∀ (j : C.t) (i : ι),
      chartSobolevNorm (B.S.core (C.a j)) (k - 1) 2 (fun y => RY.sec η (C.a j) y i) ≤ c2 * ‖η‖ := by
    intro j i
    have hnn : ∀ b : A, 0 ≤ chartSobolevNormVec (B.S.core b) (k - 1) 2 (RY.sec η b) := fun b =>
      Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
    have hni : ∀ l : ι, 0 ≤ chartSobolevNorm (B.S.core (C.a j)) (k - 1) 2 (fun y => RY.sec η (C.a j) y l) :=
      fun _ => ENNReal.toReal_nonneg
    calc chartSobolevNorm (B.S.core (C.a j)) (k - 1) 2 (fun y => RY.sec η (C.a j) y i)
        ≤ chartSobolevNormVec (B.S.core (C.a j)) (k - 1) 2 (RY.sec η (C.a j)) :=
          Finset.single_le_sum (fun l _ => hni l) (Finset.mem_univ i)
      _ ≤ ∑ b : A, chartSobolevNormVec (B.S.core b) (k - 1) 2 (RY.sec η b) :=
          Finset.single_le_sum (fun b _ => hnn b) (Finset.mem_univ (C.a j))
      _ ≤ c2 * ‖η‖ := (hYn η).2
  calc ‖pairingVal C RY g η‖
      ≤ ∑ j : C.t, ∑ i : ι, M j i * (volume (B.S.core (C.a j))).toReal ^ (1 / 2 : ℝ) *
          chartSobolevNorm (B.S.core (C.a j)) (k - 1) 2 (fun y => RY.sec η (C.a j) y i) := h1
    _ ≤ ∑ j : C.t, ∑ i : ι, M j i * (volume (B.S.core (C.a j))).toReal ^ (1 / 2 : ℝ) * (c2 * ‖η‖) := by
        refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => ?_
        exact mul_le_mul_of_nonneg_left (hsob_le j i)
          (mul_nonneg (hM0 j i) (Real.rpow_nonneg ENNReal.toReal_nonneg _))
    _ = Kmax * c2 * ‖η‖ := by
        simp only [Kmax, Finset.sum_mul, mul_assoc]

/-- Continuous linear functional `Y →L[ℝ] ℝ` associated to `g : DualSpace d`. -/
def pairingCLM (hHol : HolomorphicCharts Γ B)
    (C : SplitBallCover B d τ) (RY : SobolevRealization B.S B.F (k - 1) 2 Y)
    (g : DualSpace d) : Y →L[ℝ] ℝ :=
  LinearMap.mkContinuousOfExistsBound
    { toFun := pairingVal C RY g
      map_add' := fun η₁ η₂ => by
        have hcore_fin : ∀ b : A, volume (B.S.core b) < ⊤ := fun b =>
          lt_of_le_of_lt (measure_mono subset_closure) (B.S.relCompact_core b).1.measure_lt_top
        have hint : ∀ (η : Y) (j : C.t),
            IntegrableOn (fun y => ∑ i, RY.sec η (C.a j) y i * pairingWeight C g j y i)
              (B.S.core (C.a j)) volume := fun η j =>
          integrable_finset_sum _ fun i _ => by
            obtain ⟨M, _, hM⟩ := pairingWeight_bdd hHol C g j i
            exact (integrable_mul_of_isChartSobolev (hcore_fin (C.a j)) ((RY.mem η).2 (C.a j) i)
              ((contDiff_pi.1 (pairingWeight_contDiff hHol C g j)) i).continuous hM).1
        unfold pairingVal
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← integral_add (hint η₁ j) (hint η₂ j)]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only [map_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r η => by
        unfold pairingVal
        simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← smul_eq_mul, ← integral_smul]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only [_root_.map_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum] }
    (pairingVal_exists_bound hHol C RY g)

lemma pairingCLM_apply (hHol : HolomorphicCharts Γ B)
    (C : SplitBallCover B d τ) (RY : SobolevRealization B.S B.F (k - 1) 2 Y)
    (g : DualSpace d) (η : Y) :
    pairingCLM hHol C RY g η = pairingVal C RY g η := rfl

/-- The `ℝ`-linear pairing map `DualSpace d →ₗ[ℝ] (Y →L[ℝ] ℝ)`. -/
def pairing (hHol : HolomorphicCharts Γ B)
    (C : SplitBallCover B d τ) (RY : SobolevRealization B.S B.F (k - 1) 2 Y) :
    DualSpace d →ₗ[ℝ] (Y →L[ℝ] ℝ) where
  toFun g := pairingCLM hHol C RY g
  map_add' g₁ g₂ := by
    ext η
    simp only [ContinuousLinearMap.add_apply, pairingCLM_apply]
    have hcore_fin : ∀ b : A, volume (B.S.core b) < ⊤ := fun b =>
      lt_of_le_of_lt (measure_mono subset_closure) (B.S.relCompact_core b).1.measure_lt_top
    have hint : ∀ (g : DualSpace d) (j : C.t),
        IntegrableOn (fun y => ∑ i, RY.sec η (C.a j) y i * pairingWeight C g j y i)
          (B.S.core (C.a j)) volume := fun g j =>
      integrable_finset_sum _ fun i _ => by
        obtain ⟨M, _, hM⟩ := pairingWeight_bdd hHol C g j i
        exact (integrable_mul_of_isChartSobolev (hcore_fin (C.a j)) ((RY.mem η).2 (C.a j) i)
          ((contDiff_pi.1 (pairingWeight_contDiff hHol C g j)) i).continuous hM).1
    unfold pairingVal
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← integral_add (hint g₁ j) (hint g₂ j)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [pairingWeight_add hHol, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' r g := by
    ext η
    simp only [RingHom.id_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, pairingCLM_apply]
    unfold pairingVal
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← smul_eq_mul, ← integral_smul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [pairingWeight_smul hHol, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring

end PairingDef

end ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison
end
