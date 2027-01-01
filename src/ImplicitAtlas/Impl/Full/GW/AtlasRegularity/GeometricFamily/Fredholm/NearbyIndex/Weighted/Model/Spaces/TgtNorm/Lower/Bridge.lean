import Mathlib
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces.Ordered
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Sobolev.JetBridge
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Sobolev.CylShift
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert.WeakJet
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Cover.Transition
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Pert.LocalPert
import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op.Ends
import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Cokernel.Transport
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas.NodeChart

/-!
# Analytic Sobolev bridges for `XT3_GW_WMODEL_TGT_NORM_LOWER`

Provides:
1. `weightedSq_le_chartSobolevNormVec_sq`: bounds the unweighted `pieceJets` L² integral on an open
   set `W` by `2 ^ (m + 1) * (chartSobolevNormVec W m 2 f) ^ 2`.
2. `isChartSobolevVec_of_pieceNormSq_open`: extracts `IsChartSobolevVec V m 2 f` on any bounded
   open subset `V ⊆ reg.strip` from `IsPeriodicIn reg f` and `HasPieceNormSq reg 0 m δ 0 f s`.
3. `exp_weighted_end_bound`: for a periodic function `f` on `CylinderRegion.positive 0` with
   `HasPieceNormSq`, proves `IsEndSobolevVec (positive 1) m (e^{δ (s-1)} f)` and bounds the
   weighted tail integral over `(positive 1).period` by `C(m, δ) * (endSobolevNormVec ...)^2`.
4. `hasSmoothChartInverse_of_contDiffAt_bijective`: constructs a local `HasSmoothChartInverse`
   around any point where `Φ : PlaneCoord → PlaneCoord` is `C^∞` with bijective `fderiv`.
-/

noncomputable section
open scoped Manifold ContDiff BigOperators ENNReal Topology Pointwise
open ImplicitAtlas.Full ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Sobolev
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Cover
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Pert.LocalPert
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas
open MeasureTheory Set Filter Metric

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.TgtNorm.Lower

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 4000

private instance : SecondCountableTopology PlaneCoord :=
  (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.isInducing.secondCountableTopology

/-! ### 1. Bounding `pieceJets` L² integral by `chartSobolevNormVec` -/

lemma lintegral_sq_le_chartSobolevNorm_sq {W : Set PlaneCoord} (hW : IsOpen W) {m : ℕ}
    {f : PlaneCoord → ℝ} {G : ℕ × ℕ → PlaneCoord → ℝ}
    (hG : HasChartWeakJet W m 2 f G) {ab : ℕ × ℕ} (hab : ab ∈ chartMultiIndices m) :
    ∫ x in W, (G ab x) ^ 2 ≤ (chartSobolevNorm W m 2 f) ^ 2 := by
  have hmem : Memℒp (G ab) 2 (volume.restrict W) := (hG ab hab).2
  have hint : IntegrableOn (fun x => (G ab x) ^ 2) W volume := hmem.integrable_sq
  have hlin_eq : ENNReal.ofReal (∫ x in W, (G ab x) ^ 2) =
      ∫⁻ x in W, (‖G ab x‖₊ : ℝ≥0∞) ^ (2 : ℝ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => sq_nonneg _)]
    refine lintegral_congr fun x => ?_
    have h1 : (‖G ab x‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖G ab x‖ := by
      rw [ENNReal.ofReal_eq_coe_nnreal (norm_nonneg _)]; rfl
    rw [h1, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
      Real.rpow_two, Real.norm_eq_abs, sq_abs]
  have hpow_le : ∫⁻ x in W, (‖G ab x‖₊ : ℝ≥0∞) ^ (2 : ℝ) ≤ chartJetNormPow W m 2 G := by
    unfold chartJetNormPow
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [h2]
    exact Finset.single_le_sum (f := fun cd => ∫⁻ x in W, (‖G cd x‖₊ : ℝ≥0∞) ^ (2 : ℝ))
      (fun _ _ => zero_le _) hab
  have hjet_lt : chartJetNormPow W m 2 G < ⊤ := by
    unfold chartJetNormPow
    rw [ENNReal.sum_lt_top]
    intro cd hcd
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [h2]
    have hlt := (hG cd hcd).2.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num), h2] at hlt
    have hlt' : (∫⁻ x in W, (‖G cd x‖₊ : ℝ≥0∞) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) < ⊤ := by
      simpa [enorm_eq_nnnorm] using hlt
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at hlt'
    exact lt_irrefl _ hlt'
  have hnorm_eq : chartSobolevNorm W m 2 f = (chartJetNormPow W m 2 G ^ (1 / 2 : ℝ)).toReal := by
    unfold chartSobolevNorm chartSobolevENorm
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [h2, weakJetNormAgreement_ae W hW m 2 f G hG]
  rw [hnorm_eq, ← ENNReal.toReal_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]
  norm_num
  have hle_real : ∫ x in W, (G ab x) ^ 2 ≤ (chartJetNormPow W m 2 G).toReal := by
    rw [← ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _), hlin_eq]
    exact ENNReal.toReal_mono hjet_lt.ne hpow_le
  simpa using hle_real

theorem weightedSq_le_chartSobolevNormVec_sq {ι : Type} [Fintype ι] {W : Set PlaneCoord}
    (hW : IsOpen W) {m : ℕ} {f : PlaneCoord → ι → ℝ} {J : List (Fin 2) → PlaneCoord → ι → ℝ}
    (hJ : HasCovJet W 0 m f J) (hf : IsChartSobolevVec W m 2 f) :
    IntegrableOn (fun x => ∑ j ∈ Finset.range (m + 1), (pieceJets 0 f J x j) ^ 2) W volume ∧
    ∫ x in W, (∑ j ∈ Finset.range (m + 1), (pieceJets 0 f J x j) ^ 2) ≤
      (2 : ℝ) ^ (m + 1) * (chartSobolevNormVec W m 2 f) ^ 2 := by
  choose G hG using hf
  have hord : HasCovJet W 0 m f (fun w x i => G i (degree w) x) := orderedJet hW hG
  have hae : ∀ w : List (Fin 2), w.length ≤ m →
      J w =ᵐ[volume.restrict W] (fun x i => G i (degree w) x) := fun w hw =>
    wordUnique hW w (hJ w hw) (hord w hw)
  have hf0 : f =ᵐ[volume.restrict W] (fun x i => G i (0, 0) x) := by
    have h0 := hord [] (Nat.zero_le m)
    simpa [chartWeakCovWord, degree] using h0
  have hterm_int : ∀ (j : ℕ), j ≤ m →
      IntegrableOn (fun x => (pieceJets 0 f J x j) ^ 2) W volume ∧
      ∫ x in W, (pieceJets 0 f J x j) ^ 2 ≤
        (2 : ℝ) ^ j * (chartSobolevNormVec W m 2 f) ^ 2 := by
    intro j hj
    have hsum_sq_le : ∑ i : ι, (chartSobolevNorm W m 2 (fun x => f x i)) ^ 2 ≤
        (chartSobolevNormVec W m 2 f) ^ 2 := by
      unfold chartSobolevNormVec
      have hnn : ∀ i : ι, 0 ≤ chartSobolevNorm W m 2 (fun x => f x i) := fun _ => ENNReal.toReal_nonneg
      calc ∑ i : ι, (chartSobolevNorm W m 2 (fun x => f x i)) ^ 2
          ≤ ∑ i : ι, chartSobolevNorm W m 2 (fun x => f x i) *
              (∑ i' : ι, chartSobolevNorm W m 2 (fun x => f x i')) := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [sq]
            exact mul_le_mul_of_nonneg_left
              (Finset.single_le_sum (fun i' _ => hnn i') (Finset.mem_univ i)) (hnn i)
        _ = (∑ i : ι, chartSobolevNorm W m 2 (fun x => f x i)) ^ 2 := by
            rw [← Finset.sum_mul, sq]
    cases j with
    | zero =>
      have heq : (fun x => (pieceJets 0 f J x 0) ^ 2) =ᵐ[volume.restrict W]
          (fun x => ∑ i : ι, (G i (0, 0) x) ^ 2) := by
        filter_upwards [hf0] with x hx
        rw [pieceJets, sub_zero]
        unfold frameNormSq
        rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [congrFun hx i]
      have hint_i : ∀ i : ι, IntegrableOn (fun x => (G i (0, 0) x) ^ 2) W volume := fun i =>
        ((hG i (0, 0) (degree_mem (k := m) (w := []) (Nat.zero_le m))).2).integrable_sq
      have hint_sum : IntegrableOn (fun x => ∑ i : ι, (G i (0, 0) x) ^ 2) W volume :=
        integrable_finset_sum _ fun i _ => hint_i i
      refine ⟨hint_sum.congr_fun_ae heq.symm, ?_⟩
      rw [integral_congr_ae heq, integral_finset_sum _ fun i _ => hint_i i]
      simp only [pow_zero, one_mul]
      refine (Finset.sum_le_sum fun i _ =>
        lintegral_sq_le_chartSobolevNorm_sq hW (hG i) (degree_mem (k := m) (w := []) (Nat.zero_le m))).trans hsum_sq_le
    | succ j' =>
      have hw_int : ∀ w : Fin (j' + 1) → Fin 2,
          IntegrableOn (fun x => frameNormSq (J (List.ofFn w) x)) W volume ∧
          ∫ x in W, frameNormSq (J (List.ofFn w) x) ≤ (chartSobolevNormVec W m 2 f) ^ 2 := by
        intro w
        have hlen : (List.ofFn w).length ≤ m := by simp [hj]
        have heq_w : (fun x => frameNormSq (J (List.ofFn w) x)) =ᵐ[volume.restrict W]
            (fun x => ∑ i : ι, (G i (degree (List.ofFn w)) x) ^ 2) := by
          filter_upwards [hae (List.ofFn w) hlen] with x hx
          unfold frameNormSq
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [congrFun hx i]
        have hmem_deg : degree (List.ofFn w) ∈ chartMultiIndices m := degree_mem hlen
        have hint_i : ∀ i : ι, IntegrableOn (fun x => (G i (degree (List.ofFn w)) x) ^ 2) W volume :=
          fun i => ((hG i _ hmem_deg).2).integrable_sq
        have hint_sum : IntegrableOn (fun x => ∑ i : ι, (G i (degree (List.ofFn w)) x) ^ 2) W volume :=
          integrable_finset_sum _ fun i _ => hint_i i
        refine ⟨hint_sum.congr_fun_ae heq_w.symm, ?_⟩
        rw [integral_congr_ae heq_w, integral_finset_sum _ fun i _ => hint_i i]
        exact (Finset.sum_le_sum fun i _ =>
          lintegral_sq_le_chartSobolevNorm_sq hW (hG i) hmem_deg).trans hsum_sq_le
      have heq_j : (fun x => (pieceJets 0 f J x (j' + 1)) ^ 2) =
          (fun x => ∑ w : Fin (j' + 1) → Fin 2, frameNormSq (J (List.ofFn w) x)) := by
        funext x
        rw [pieceJets]
        unfold covTensorNormSq
        rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => show 0 ≤ frameNormSq _ from Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      rw [heq_j]
      refine ⟨integrable_finset_sum _ fun w _ => (hw_int w).1, ?_⟩
      rw [integral_finset_sum _ fun w _ => (hw_int w).1]
      calc ∑ w : Fin (j' + 1) → Fin 2, ∫ x in W, frameNormSq (J (List.ofFn w) x)
          ≤ ∑ _w : Fin (j' + 1) → Fin 2, (chartSobolevNormVec W m 2 f) ^ 2 :=
            Finset.sum_le_sum fun w _ => (hw_int w).2
        _ = (2 : ℝ) ^ (j' + 1) * (chartSobolevNormVec W m 2 f) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              Fintype.card_fin, nsmul_eq_mul]
            push_cast; rfl
  refine ⟨integrable_finset_sum _ fun j hj => (hterm_int j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).1, ?_⟩
  rw [integral_finset_sum _ fun j hj => (hterm_int j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).1]
  calc ∑ j ∈ Finset.range (m + 1), ∫ x in W, (pieceJets 0 f J x j) ^ 2
      ≤ ∑ j ∈ Finset.range (m + 1), (2 : ℝ) ^ j * (chartSobolevNormVec W m 2 f) ^ 2 :=
        Finset.sum_le_sum fun j hj => (hterm_int j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).2
    _ = (∑ j ∈ Finset.range (m + 1), (2 : ℝ) ^ j) * (chartSobolevNormVec W m 2 f) ^ 2 := by
        rw [← Finset.sum_mul]
    _ ≤ (2 : ℝ) ^ (m + 1) * (chartSobolevNormVec W m 2 f) ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have hgeom : (∑ j ∈ Finset.range (m + 1), (2 : ℝ) ^ j) = (2 : ℝ) ^ (m + 1) - 1 := by
          have := geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1) (m + 1)
          linarith
        linarith

/-! ### 2. `HasPieceNormSq` → `IsChartSobolevVec` on bounded open subsets of `reg.strip` -/

lemma distance_nonneg_of_mem_strip (reg : CylinderRegion) {x : PlaneCoord} (hx : x ∈ reg.strip) :
    0 ≤ reg.distance x := by
  cases reg with
  | positive a =>
    simp only [CylinderRegion.strip, Set.mem_setOf_eq] at hx
    simp only [CylinderRegion.distance]; linarith
  | negative b =>
    simp only [CylinderRegion.strip, Set.mem_setOf_eq] at hx
    simp only [CylinderRegion.distance]; linarith
  | finite a b =>
    simp only [CylinderRegion.strip, Set.mem_setOf_eq] at hx
    simp only [CylinderRegion.distance]
    exact le_min (by linarith [hx.1]) (by linarith [hx.2])

lemma integrableOn_pieceJets_of_bounded {ι : Type} [Fintype ι] {reg : CylinderRegion}
    {V : Set PlaneCoord} (hV_open : IsOpen V) (hV_bdd : Bornology.IsBounded V)
    (hV_sub : V ⊆ reg.strip) {m : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    {f : PlaneCoord → ι → ℝ} {G : List (Fin 2) → PlaneCoord → ι → ℝ}
    (hper : IsPeriodicIn reg f) (hG : HasCovJet reg.strip 0 m f G)
    (hwf : weightedFinite (volume.restrict reg.period) m δ reg.distance (pieceJets 0 f G)) :
    IntegrableOn (fun x => ∑ j ∈ Finset.range (m + 1), (pieceJets 0 f G x j) ^ 2) V volume := by
  let E : PlaneCoord → ℝ := fun x => ∑ j ∈ Finset.range (m + 1), (pieceJets 0 f G x j) ^ 2
  have hE_nn : ∀ x, 0 ≤ E x := fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (0 : PlaneCoord) |>.mp hV_bdd
  let M : ℤ := ⌈max R 0⌉ + 1
  let S : ℤ → Set PlaneCoord := fun n =>
    V ∩ {z : PlaneCoord | (n : ℝ) ≤ z 0 ∧ z 0 < (n : ℝ) + 1}
  have hS_meas : ∀ n : ℤ, MeasurableSet (S n) := fun n =>
    hV_open.measurableSet.inter
      ((measurableSet_le measurable_const (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable).inter
       (measurableSet_lt (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable measurable_const))
  have hS_int : ∀ n : ℤ, IntegrableOn E (S n) volume := by
    intro n
    let T : Set PlaneCoord := (fun x => intShift n + x) ⁻¹' S n
    have hT_meas : MeasurableSet T :=
      (hS_meas n).preimage (continuous_const.add continuous_id).measurable
    have hT_sub_strip : T ⊆ reg.strip := fun x hx =>
      (mem_strip_intShift_add reg n x).mp (hV_sub hx.1)
    have hT_sub_period : T ⊆ reg.period := by
      intro x hx
      have hstrip := hT_sub_strip hx
      have h0 : 0 ≤ x 0 ∧ x 0 < 1 := by
        have hnx := hx.2
        simp only [Set.mem_setOf_eq, PiLp.add_apply, intShift_apply_zero] at hnx
        constructor <;> linarith
      refine ⟨h0.1, h0.2, ?_⟩
      cases reg with
      | positive a => exact le_of_lt hstrip
      | negative b => exact le_of_lt hstrip
      | finite a b => exact ⟨le_of_lt hstrip.1, le_of_lt hstrip.2⟩
    have hmp : MeasurePreserving (fun x : PlaneCoord => intShift n + x) volume volume :=
      measurePreserving_add_left volume (intShift n)
    have h_ae : (fun x => E (intShift n + x)) =ᵐ[volume.restrict T] E :=
      ae_restrict_of_ae_restrict_of_subset hT_sub_strip (pieceJets_energy_intShift_ae hper hG 0 n)
    have hwf_T : IntegrableOn (fun x => E x * Real.exp (2 * δ * reg.distance x)) T volume :=
      IntegrableOn.mono_set hwf hT_sub_period
    have hint_T : IntegrableOn E T volume := by
      refine hwf_T.mono' ?_ ?_
      · have hexp_cont : Continuous (fun x => Real.exp (-(2 * δ * reg.distance x))) :=
          Real.continuous_exp.comp (continuous_const.mul reg.continuous_distance).neg
        refine (hwf_T.aestronglyMeasurable.mul hexp_cont.aestronglyMeasurable).congr ?_
        filter_upwards with x
        change (E x * Real.exp (2 * δ * reg.distance x)) * Real.exp (-(2 * δ * reg.distance x)) = E x
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      · exact (ae_restrict_iff' hT_meas).mpr (Filter.Eventually.of_forall fun x hx => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hE_nn x)]
          have hd : 0 ≤ reg.distance x := distance_nonneg_of_mem_strip reg (hT_sub_strip hx)
          have hexp : 1 ≤ Real.exp (2 * δ * reg.distance x) :=
            Real.one_le_exp (by positivity)
          calc E x = E x * 1 := (mul_one _).symm
            _ ≤ E x * Real.exp (2 * δ * reg.distance x) := mul_le_mul_of_nonneg_left hexp (hE_nn x))
    have hint_shift : IntegrableOn (fun x => E (intShift n + x)) T volume :=
      hint_T.congr_fun_ae h_ae.symm
    exact (hmp.integrableOn_comp_preimage (Homeomorph.addLeft (intShift n)).measurableEmbedding).mp
      hint_shift
  have hV_cover : V ⊆ ⋃ n ∈ Finset.Icc (-M) M, S n := by
    intro z hz
    have hz_norm : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hz
    have hz0_abs : |z 0| ≤ R := by
      have h1 : |z 0| ≤ ‖z‖ := by
        rw [EuclideanSpace.norm_eq]
        refine Real.le_sqrt_of_sq_le ?_
        rw [sq_abs]
        have h := Finset.single_le_sum (f := fun j : Fin 2 => ‖z j‖ ^ 2)
          (fun j _ => sq_nonneg ‖z j‖) (Finset.mem_univ (0 : Fin 2))
        simpa [Real.norm_eq_abs, sq_abs] using h
      exact h1.trans hz_norm
    have hR_le : R ≤ (⌈max R 0⌉ : ℝ) := (le_max_left R 0).trans (Int.le_ceil (max R 0))
    have hM_lo : (-M : ℝ) ≤ z 0 := by
      have := (abs_le.mp hz0_abs).1
      dsimp only [M]; push_cast; linarith
    have hM_hi : z 0 < (M : ℝ) := by
      have := (abs_le.mp hz0_abs).2
      dsimp only [M]; push_cast; linarith
    have hfl_mem : ⌊z 0⌋ ∈ Finset.Icc (-M) M := by
      rw [Finset.mem_Icc]
      exact ⟨Int.le_floor.mpr (by simpa using hM_lo), le_of_lt (Int.floor_lt.mpr hM_hi)⟩
    exact Set.mem_biUnion hfl_mem ⟨hz, Int.floor_le (z 0), Int.lt_floor_add_one (z 0)⟩
  have hbi : ∀ (s : Finset ℤ),
      IntegrableOn (fun x => ∑ j ∈ Finset.range (m + 1), (pieceJets 0 f G x j) ^ 2)
        (⋃ n ∈ s, S n) volume := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [integrableOn_empty]
    | @insert a s' _ ih =>
      have : (⋃ n ∈ insert a s', S n) = S a ∪ ⋃ n ∈ s', S n := by
        ext x; simp
      rw [this]
      exact (hS_int a).union ih
  exact (hbi (Finset.Icc (-M) M)).mono_set hV_cover

theorem isChartSobolevVec_of_pieceNormSq_open {ι : Type} [Fintype ι] {reg : CylinderRegion}
    {V : Set PlaneCoord} (hV_open : IsOpen V) (hV_bdd : Bornology.IsBounded V)
    (hV_sub : V ⊆ reg.strip) {m : ℕ} (hm : 1 ≤ m) {δ s : ℝ} (hδ : 0 ≤ δ)
    {f : PlaneCoord → ι → ℝ} (hper : IsPeriodicIn reg f)
    (hP : HasPieceNormSq reg 0 m δ 0 f s) :
    IsChartSobolevVec V m 2 f := by
  obtain ⟨G, hG, hwf, -⟩ := hP
  have hint_E : IntegrableOn (fun x => ∑ j ∈ Finset.range (m + 1), (pieceJets 0 f G x j) ^ 2) V volume :=
    integrableOn_pieceJets_of_bounded hV_open hV_bdd hV_sub hδ hper hG hwf
  have hG_V : HasCovJet V 0 m f G := hasCovJet_mono hV_sub hV_open.measurableSet hG
  intro i
  let H : ℕ × ℕ → PlaneCoord → ℝ := fun ab x =>
    if ab = (0, 0) then f x i else G (multiWord ab) x i
  refine ⟨H, fun ab hab => ?_⟩
  have hweak : chartWeakDerivMulti V ab (fun x => f x i) (H ab) := by
    have hlen : (multiWord ab).length ≤ m := by
      simp only [chartMultiIndices, Finset.mem_filter] at hab
      simpa using hab.2
    unfold chartWeakDerivMulti
    rw [← multiWord_map_planeDir]
    by_cases h0 : ab = (0, 0)
    · subst h0
      simp only [H, ↓reduceIte, multiWord, List.replicate_zero, List.append_nil, List.map_nil]
      exact EventuallyEq.rfl
    · simp only [H, h0, ↓reduceIte]
      exact chartWeakCovWord_zero_to_derivWord (hG_V (multiWord ab) hlen) i
  have hmeas : AEStronglyMeasurable (H ab) (volume.restrict V) := by
    by_cases h0 : ab = (0, 0)
    · subst h0
      simp only [H, ↓reduceIte]
      have h1 := hG_V [0] (by simpa using hm)
      rcases h1 with ⟨mid, hmid, h', hh', -⟩
      have hloc_mid : LocallyIntegrableOn (fun x => mid x i) V volume := (hh' i).1
      have hae_mid : (fun x => f x i) =ᵐ[volume.restrict V] (fun x => mid x i) :=
        hmid.mono fun x hx => congrFun hx i
      exact hloc_mid.aestronglyMeasurable.congr hae_mid.symm
    · have hne : chartDirectionWord ab ≠ [] := by
        intro hemp
        have := congrArg List.length hemp
        simp only [chartDirectionWord, List.length_append, List.length_replicate,
          List.length_nil] at this
        exact h0 (Prod.ext (by omega) (by omega))
      cases hword : chartDirectionWord ab with
      | nil => exact absurd hword hne
      | cons v rest =>
        rw [chartWeakDerivMulti, hword] at hweak
        rcases hweak with ⟨_, _, hd⟩
        exact hd.2.1.aestronglyMeasurable
  have hbound : ∀ x, (H ab x) ^ 2 ≤ ∑ j ∈ Finset.range (m + 1), (pieceJets 0 f G x j) ^ 2 := by
    intro x
    simp only [chartMultiIndices, Finset.mem_filter] at hab
    by_cases h0 : ab = (0, 0)
    · subst h0
      simp only [H, ↓reduceIte]
      have hnn : 0 ≤ frameNormSq (f x) := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hsq : (f x i) ^ 2 ≤ (pieceJets 0 f G x 0) ^ 2 := by
        rw [pieceJets, sub_zero, Real.sq_sqrt hnn]
        exact Finset.single_le_sum (f := fun i' => (f x i') ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      exact hsq.trans (Finset.single_le_sum (f := fun j => (pieceJets 0 f G x j) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_range.mpr (Nat.succ_pos m)))
    · simp only [H, h0, ↓reduceIte]
      have hpos : 1 ≤ ab.1 + ab.2 := by
        rcases ab with ⟨a, b⟩
        by_contra hc; push_neg at hc
        exact h0 (Prod.ext (by omega) (by omega))
      obtain ⟨j', hj'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ab.1 + ab.2 ≠ 0)
      have hnn : 0 ≤ covTensorNormSq G (j' + 1) x :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hsq : (G (multiWord ab) x i) ^ 2 ≤ (pieceJets 0 f G x (j' + 1)) ^ 2 := by
        rw [pieceJets, Real.sq_sqrt hnn]
        have := sq_le_covTensorNormSq G (multiWord ab) x i
        rwa [multiWord_length, hj'] at this
      exact hsq.trans (Finset.single_le_sum (f := fun j => (pieceJets 0 f G x j) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_range.mpr (by omega)))
  have hsq_int : Integrable (fun x => (H ab x) ^ 2) (volume.restrict V) := by
    refine hint_E.mono' (hmeas.pow 2) (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hbound x
  exact ⟨hweak, (memℒp_two_iff_integrable_sq hmeas).mpr hsq_int⟩

/-! ### 3. Exponential weight Leibniz rule and bubble-end tail bound -/

def expCoeff (c : ℝ) (b r : ℕ) : ℝ := (b.choose r : ℝ) * c ^ (b - r)

lemma expCoeff_abs_le (c : ℝ) (b r : ℕ) (_hr : r ≤ b) :
    |expCoeff c b r| ≤ (|c| + 1) ^ b * (b.choose r : ℝ) := by
  unfold expCoeff
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have h1 : |c| ^ (b - r) ≤ (|c| + 1) ^ (b - r) :=
    pow_le_pow_left₀ (abs_nonneg c) (by linarith) _
  have h2 : (|c| + 1) ^ (b - r) ≤ (|c| + 1) ^ b :=
    pow_le_pow_right₀ (by linarith [abs_nonneg c]) (Nat.sub_le b r)
  exact h1.trans h2

lemma expWeight_contDiff (c : ℝ) :
    ContDiff ℝ ∞ (fun x : PlaneCoord => Real.exp (c * (x 1 - 1))) :=
  Real.contDiff_exp.comp (contDiff_const.mul
    (((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff).sub contDiff_const))

lemma fderiv_expWeight (c : ℝ) (x : PlaneCoord) (d : Fin 2) :
    fderiv ℝ (fun y : PlaneCoord => Real.exp (c * (y 1 - 1))) x (planeDir d) =
      if d = 0 then 0 else c * Real.exp (c * (x 1 - 1)) := by
  have hlin : HasFDerivAt (fun y : PlaneCoord => c * (y 1 - 1))
      (c • (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ)) x := by
    have h1 : HasFDerivAt (fun y : PlaneCoord => y 1 - 1)
        (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ) x := by
      simpa using ((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).hasFDerivAt).sub
        (hasFDerivAt_const (1 : ℝ) x)
    simpa using h1.const_mul c
  have hexp : HasFDerivAt (fun y : PlaneCoord => Real.exp (c * (y 1 - 1)))
      (Real.exp (c * (x 1 - 1)) • (c • (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ))) x := by
    simpa [Function.comp_def] using (Real.hasDerivAt_exp (c * (x 1 - 1))).comp_hasFDerivAt x hlin
  rw [hexp.fderiv]
  fin_cases d
  · simp [planeDir, EuclideanSpace.single_apply]
  · simp [planeDir, EuclideanSpace.single_apply, mul_comm]

lemma chartWeakDeriv_finset_sum {ι' : Type*} {U : Set PlaneCoord} (hU : IsOpen U) (v : PlaneCoord)
    (s : Finset ι') {f g : ι' → PlaneCoord → ℝ}
    (h : ∀ i ∈ s, chartWeakDeriv U v (f i) (g i)) :
    chartWeakDeriv U v (fun x => ∑ i ∈ s, f i x) (fun x => ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simpa using locallyIntegrableOn_zero (μ := volume) (s := U),
      by simpa using locallyIntegrableOn_zero (μ := volume) (s := U), fun φ _ => by simp⟩
  | @insert a s' ha ih =>
    have h1 := h a (Finset.mem_insert_self a s')
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have hadd := chartWeakDeriv_add hU h1 h2
    refine chartWeakDeriv_congr ?_ ?_ hadd
    · exact Filter.Eventually.of_forall fun x => by simp [Finset.sum_insert ha]
    · exact Filter.Eventually.of_forall fun x => by simp [Finset.sum_insert ha]

lemma chartWeakDeriv_step_zero {U : Set PlaneCoord} (hU : IsOpen U) {m : ℕ}
    {g : PlaneCoord → ℝ} {H : ℕ × ℕ → PlaneCoord → ℝ}
    (hH : ∀ ab ∈ chartMultiIndices m, chartWeakDerivMulti U ab g (H ab))
    {a b : ℕ} (hab : a + b + 1 ≤ m) :
    chartWeakDeriv U (planeDir 0) (H (a, b)) (H (a + 1, b)) := by
  have hmem : (a, b) ∈ chartMultiIndices m := by
    simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
  have hmem' : (a + 1, b) ∈ chartMultiIndices m := by
    simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
  have h1 := hH (a, b) hmem
  have h2 := hH (a + 1, b) hmem'
  have hword : chartDirectionWord (a + 1, b) = planeDir 0 :: chartDirectionWord (a, b) := by
    simp [chartDirectionWord, List.replicate_succ]
  rw [chartWeakDerivMulti, hword] at h2
  rcases h2 with ⟨mid, hmid, hd⟩
  have hae : mid =ᵐ[volume.restrict U] H (a, b) :=
    weakWordUnique_ae U hU _ _ _ _ _ EventuallyEq.rfl hmid h1
  exact chartWeakDeriv_congr hae EventuallyEq.rfl hd

lemma chartWeakDeriv_step_one_zero {U : Set PlaneCoord} (hU : IsOpen U) {m : ℕ}
    {g : PlaneCoord → ℝ} {H : ℕ × ℕ → PlaneCoord → ℝ}
    (hH : ∀ ab ∈ chartMultiIndices m, chartWeakDerivMulti U ab g (H ab))
    {b : ℕ} (hb : b + 1 ≤ m) :
    chartWeakDeriv U (planeDir 1) (H (0, b)) (H (0, b + 1)) := by
  have hmem : (0, b) ∈ chartMultiIndices m := by
    simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
  have hmem' : (0, b + 1) ∈ chartMultiIndices m := by
    simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
  have h1 := hH (0, b) hmem
  have h2 := hH (0, b + 1) hmem'
  have hword : chartDirectionWord (0, b + 1) = planeDir 1 :: chartDirectionWord (0, b) := by
    simp [chartDirectionWord, List.replicate_succ]
  rw [chartWeakDerivMulti, hword] at h2
  rcases h2 with ⟨mid, hmid, hd⟩
  have hae : mid =ᵐ[volume.restrict U] H (0, b) :=
    weakWordUnique_ae U hU _ _ _ _ _ EventuallyEq.rfl hmid h1
  exact chartWeakDeriv_congr hae EventuallyEq.rfl hd

theorem exp_mul_weakDerivMulti {U : Set PlaneCoord} (hU : IsOpen U) (c : ℝ) {m : ℕ}
    {g : PlaneCoord → ℝ} {H : ℕ × ℕ → PlaneCoord → ℝ}
    (hH : ∀ ab ∈ chartMultiIndices m, chartWeakDerivMulti U ab g (H ab)) :
    ∀ ab ∈ chartMultiIndices m,
      chartWeakDerivMulti U ab (fun x => Real.exp (c * (x 1 - 1)) * g x)
        (fun x => Real.exp (c * (x 1 - 1)) *
          ∑ r ∈ Finset.range (ab.2 + 1), expCoeff c ab.2 r * H (ab.1, r) x) := by
  have hbase : ∀ b : ℕ, b ≤ m →
      chartWeakDerivMulti U (0, b) (fun x => Real.exp (c * (x 1 - 1)) * g x)
        (fun x => Real.exp (c * (x 1 - 1)) *
          ∑ r ∈ Finset.range (b + 1), expCoeff c b r * H (0, r) x) := by
    intro b hb
    induction b with
    | zero =>
      have h0 := hH (0, 0) (by simp [chartMultiIndices])
      simp only [chartWeakDerivMulti, chartDirectionWord, List.replicate_zero, List.append_nil,
        chartWeakDerivWord] at h0 ⊢
      filter_upwards [h0] with x hx
      simp [expCoeff, hx]
    | succ b ih =>
      have hih := ih (by omega)
      have hword : chartDirectionWord (0, b + 1) = planeDir 1 :: chartDirectionWord (0, b) := by
        simp [chartDirectionWord, List.replicate_succ]
      rw [chartWeakDerivMulti, hword]
      refine ⟨_, hih, ?_⟩
      have hsum_deriv : chartWeakDeriv U (planeDir 1)
          (fun x => ∑ r ∈ Finset.range (b + 1), expCoeff c b r * H (0, r) x)
          (fun x => ∑ r ∈ Finset.range (b + 1), expCoeff c b r * H (0, r + 1) x) := by
        refine chartWeakDeriv_finset_sum hU (planeDir 1) (Finset.range (b + 1)) fun r hr => ?_
        have hr_le : r + 1 ≤ m := by rw [Finset.mem_range] at hr; omega
        exact chartWeakDeriv_const_mul (expCoeff c b r) (chartWeakDeriv_step_one_zero hU hH hr_le)
      have hmul := chartWeakDeriv_mul_smooth hU (expWeight_contDiff c).contDiffOn (1 : Fin 2) hsum_deriv
      refine chartWeakDeriv_congr EventuallyEq.rfl (Filter.Eventually.of_forall fun x => ?_) hmul
      rw [fderiv_expWeight c x 1]
      simp only [Fin.one_eq_zero_iff, Nat.succ_ne_zero, ↓reduceIte]
      have halg :
          c * Real.exp (c * (x 1 - 1)) * (∑ r ∈ Finset.range (b + 1), expCoeff c b r * H (0, r) x) +
          Real.exp (c * (x 1 - 1)) * (∑ r ∈ Finset.range (b + 1), expCoeff c b r * H (0, r + 1) x) =
          Real.exp (c * (x 1 - 1)) * (∑ r ∈ Finset.range (b + 1 + 1), expCoeff c (b + 1) r * H (0, r) x) := by
        rw [show c * Real.exp (c * (x 1 - 1)) * (∑ r ∈ Finset.range (b + 1), expCoeff c b r * H (0, r) x) =
          Real.exp (c * (x 1 - 1)) * (∑ r ∈ Finset.range (b + 1), (c * expCoeff c b r) * H (0, r) x) by
            rw [Finset.mul_sum]; ring_nf; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring]
        rw [← mul_add]
        congr 1
        rw [Finset.sum_range_succ' (fun r => expCoeff c (b + 1) r * H (0, r) x) (b + 1)]
        rw [Finset.sum_range_succ' (fun r => (c * expCoeff c b r) * H (0, r) x) b]
        rw [Finset.sum_range_succ (fun r => expCoeff c b r * H (0, r + 1) x) b]
        rw [Finset.sum_range_succ (fun r => expCoeff c (b + 1) (r + 1) * H (0, r + 1) x) b]
        have h0_term : c * expCoeff c b 0 * H (0, 0) x = expCoeff c (b + 1) 0 * H (0, 0) x := by
          simp [expCoeff, pow_succ']
        have htop_term : expCoeff c b b * H (0, b + 1) x = expCoeff c (b + 1) (b + 1) * H (0, b + 1) x := by
          simp [expCoeff]
        have hmid_terms :
            (∑ k ∈ Finset.range b, c * expCoeff c b (k + 1) * H (0, k + 1) x) +
            (∑ k ∈ Finset.range b, expCoeff c b k * H (0, k + 1) x) =
            ∑ k ∈ Finset.range b, expCoeff c (b + 1) (k + 1) * H (0, k + 1) x := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k hk => ?_
          have hkb : k < b := Finset.mem_range.mp hk
          have hsub : b - k = b - (k + 1) + 1 := by omega
          unfold expCoeff
          rw [Nat.choose_succ_succ, Nat.cast_add, Nat.succ_sub_succ, hsub, pow_succ']
          ring
        linarith
      exact halg
  rintro ⟨a, b⟩ hab
  have hab_le : a + b ≤ m := (Finset.mem_filter.mp hab).2
  induction a with
  | zero => exact hbase b (by omega)
  | succ a ih =>
    have hih := ih (by simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range]; omega) (by omega)
    have hword : chartDirectionWord (a + 1, b) = planeDir 0 :: chartDirectionWord (a, b) := by
      simp [chartDirectionWord, List.replicate_succ]
    rw [chartWeakDerivMulti, hword]
    refine ⟨_, hih, ?_⟩
    have hsum_deriv : chartWeakDeriv U (planeDir 0)
        (fun x => ∑ r ∈ Finset.range (b + 1), expCoeff c b r * H (a, r) x)
        (fun x => ∑ r ∈ Finset.range (b + 1), expCoeff c b r * H (a + 1, r) x) := by
      refine chartWeakDeriv_finset_sum hU (planeDir 0) (Finset.range (b + 1)) fun r hr => ?_
      have hr_le : a + r + 1 ≤ m := by rw [Finset.mem_range] at hr; omega
      exact chartWeakDeriv_const_mul (expCoeff c b r) (chartWeakDeriv_step_zero hU hH hr_le)
    have hmul := chartWeakDeriv_mul_smooth hU (expWeight_contDiff c).contDiffOn (0 : Fin 2) hsum_deriv
    refine chartWeakDeriv_congr EventuallyEq.rfl (Filter.Eventually.of_forall fun x => ?_) hmul
    rw [fderiv_expWeight c x 0]
    simp

lemma positive_period_ae_mem_strip (a : ℝ) :
    ∀ᵐ y ∂(volume.restrict (CylinderRegion.positive a).period),
      y ∈ (CylinderRegion.positive a).strip := by
  have hdiff : (CylinderRegion.positive a).period \ (CylinderRegion.positive a).strip ⊆
      {y : PlaneCoord | y 1 = a} := by
    intro y ⟨hp, hs⟩
    simp only [CylinderRegion.period, CylinderRegion.strip, Set.mem_setOf_eq] at hp hs
    exact le_antisymm (not_lt.mp hs) hp.2.2
  have hnull : volume {y : PlaneCoord | y 1 = a} = 0 := by
    have h1 : {y : PlaneCoord | y 1 = a} =
        ((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ) ⁻¹' {a}) := rfl
    have hsub : {y : PlaneCoord | y 1 = a} =
        (EuclideanSpace.equiv (Fin 2) ℝ).symm '' ({f : Fin 2 → ℝ | f 1 = a}) := by
      ext y; simp
    have heq : {y : PlaneCoord | y 1 = a} =
        (LinearMap.ker (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).toLinearMap : Set PlaneCoord) +
          {a • planeDir 1} := by
      ext y
      simp only [Set.mem_setOf_eq, Set.mem_add, SetLike.mem_coe, LinearMap.mem_ker,
        Set.mem_singleton_iff]
      constructor
      · intro hy
        refine ⟨y - a • planeDir 1, ?_, a • planeDir 1, rfl, sub_add_cancel _ _⟩
        change (y - a • planeDir 1) 1 = 0
        simp [planeDir, EuclideanSpace.single_apply, hy]
      · rintro ⟨v, hv, _, rfl, rfl⟩
        change v 1 = 0 at hv
        simp [planeDir, EuclideanSpace.single_apply, hv]
    have hlt : LinearMap.ker (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).toLinearMap ≠ ⊤ := by
      intro htop
      have hmem : planeDir 1 ∈ LinearMap.ker (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).toLinearMap := by
        rw [htop]; trivial
      change (planeDir 1) 1 = 0 at hmem
      simp [planeDir] at hmem
    have hzero := Measure.addHaar_submodule volume
      (LinearMap.ker (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).toLinearMap) hlt
    rw [heq, Set.add_singleton, image_add_right, measure_preimage_add_right]
    exact hzero
  have hmeas_per : MeasurableSet (CylinderRegion.positive a).period := by
    have : (CylinderRegion.positive a).period =
        ((EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ) ⁻¹' Set.Ico 0 1) ∩
        ((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ) ⁻¹' Set.Ici a) := by
      ext y; simp [CylinderRegion.period, and_assoc]
    rw [this]
    exact (measurableSet_Ico.preimage (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable).inter
      (measurableSet_Ici.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable)
  rw [ae_restrict_iff' hmeas_per]
  have hnull' : volume ((CylinderRegion.positive a).period \ (CylinderRegion.positive a).strip) = 0 :=
    measure_mono_null hdiff hnull
  filter_upwards [compl_mem_ae_iff.mpr hnull'] with y hy hy_per
  by_contra hns
  exact hy ⟨hy_per, hns⟩

lemma lintegral_sq_le_endSobolevNorm_sq {N : ℝ} {m : ℕ}
    {f : PlaneCoord → ℝ} {G : ℕ × ℕ → PlaneCoord → ℝ}
    (hG : HasEndWeakJet (CylinderRegion.positive N) m f G)
    {ab : ℕ × ℕ} (hab : ab ∈ chartMultiIndices m)
    (hmeas : AEStronglyMeasurable (G ab) (volume.restrict (CylinderRegion.positive N).period)) :
    ∫ y in (CylinderRegion.positive N).period, (G ab y) ^ 2 ≤
      (endSobolevNorm (CylinderRegion.positive N) m f) ^ 2 := by
  have hpow_lt : ∫⁻ y in (CylinderRegion.positive N).period, (‖G ab y‖₊ : ℝ≥0∞) ^ (2 : ℝ) < ⊤ :=
    (hG ab hab).2
  have hmem : Memℒp (G ab) 2 (volume.restrict (CylinderRegion.positive N).period) := by
    refine ⟨hmeas, ?_⟩
    rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [h2]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (by simpa [enorm_eq_nnnorm] using hpow_lt.ne)
  have hint : IntegrableOn (fun y => (G ab y) ^ 2) (CylinderRegion.positive N).period volume :=
    hmem.integrable_sq
  have hlin_eq : ENNReal.ofReal (∫ y in (CylinderRegion.positive N).period, (G ab y) ^ 2) =
      ∫⁻ y in (CylinderRegion.positive N).period, (‖G ab y‖₊ : ℝ≥0∞) ^ (2 : ℝ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => sq_nonneg _)]
    refine lintegral_congr fun y => ?_
    have h1 : (‖G ab y‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖G ab y‖ := by
      rw [ENNReal.ofReal_eq_coe_nnreal (norm_nonneg _)]; rfl
    rw [h1, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
      Real.rpow_two, Real.norm_eq_abs, sq_abs]
  have hpow_le : ∫⁻ y in (CylinderRegion.positive N).period, (‖G ab y‖₊ : ℝ≥0∞) ^ (2 : ℝ) ≤
      endJetNormPow (CylinderRegion.positive N) m G := by
    unfold endJetNormPow
    exact Finset.single_le_sum
      (f := fun cd => ∫⁻ y in (CylinderRegion.positive N).period, (‖G cd y‖₊ : ℝ≥0∞) ^ (2 : ℝ))
      (fun _ _ => zero_le _) hab
  have hjet_lt : endJetNormPow (CylinderRegion.positive N) m G < ⊤ := by
    unfold endJetNormPow
    rw [ENNReal.sum_lt_top]
    intro cd hcd
    exact (hG cd hcd).2
  have hnorm_eq : endSobolevNorm (CylinderRegion.positive N) m f =
      (endJetNormPow (CylinderRegion.positive N) m G ^ (1 / 2 : ℝ)).toReal :=
    endNorm_eq (dir := EndDirection.positive) (N := N) hG
  rw [hnorm_eq, ← ENNReal.toReal_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]
  norm_num
  have hle_real : ∫ y in (CylinderRegion.positive N).period, (G ab y) ^ 2 ≤
      (endJetNormPow (CylinderRegion.positive N) m G).toReal := by
    rw [← ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _), hlin_eq]
    exact ENNReal.toReal_mono hjet_lt.ne hpow_le
  simpa using hle_real

theorem exp_weighted_end_bound {ι : Type} [Fintype ι] (m : ℕ) (hm : 1 ≤ m) (δ : ℝ) (hδ : 0 ≤ δ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (f : PlaneCoord → ι → ℝ) (G : List (Fin 2) → PlaneCoord → ι → ℝ) (s : ℝ),
        IsPeriodicIn (CylinderRegion.positive 0) f →
        HasCovJet (CylinderRegion.positive 0).strip 0 m f G →
        HasWeightedNormSq (volume.restrict (CylinderRegion.positive 0).period) m δ
          (CylinderRegion.positive 0).distance 0 (pieceJets 0 f G) s →
        let wf : PlaneCoord → ι → ℝ := fun y => Real.exp (δ * (y 1 - 1)) • f y
        IsEndSobolevVec (CylinderRegion.positive 1) m wf ∧
        ∫ y in (CylinderRegion.positive 1).period,
          (∑ j ∈ Finset.range (m + 1), (pieceJets 0 f G y j) ^ 2) *
            Real.exp (2 * δ * (CylinderRegion.positive 0).distance y) ≤
          C * (endSobolevNormVec (CylinderRegion.positive 1) m wf) ^ 2 := by
  let B : ℝ := (m + 1 : ℝ) * ((|δ| + 1) ^ m * (2 : ℝ) ^ m) ^ 2
  let C : ℝ := Real.exp (2 * δ) * (2 : ℝ) ^ (m + 1) * (m + 1 : ℝ) * B + 1
  refine ⟨C, by positivity, fun f G s hper hG hW => ?_⟩
  dsimp only
  let wf : PlaneCoord → ι → ℝ := fun y => Real.exp (δ * (y 1 - 1)) • f y
  change IsEndSobolevVec (CylinderRegion.positive 1) m wf ∧ _
  have hsub_strip : (CylinderRegion.positive 1).strip ⊆ (CylinderRegion.positive 0).strip := by
    intro y hy; simp only [CylinderRegion.strip, Set.mem_setOf_eq] at hy ⊢; linarith
  have hsub_per : (CylinderRegion.positive 1).period ⊆ (CylinderRegion.positive 0).period := by
    intro y hy; simp only [CylinderRegion.period, Set.mem_setOf_eq] at hy ⊢
    exact ⟨hy.1, hy.2.1, by linarith [hy.2.2]⟩
  have hG1 : HasCovJet (CylinderRegion.positive 1).strip 0 m f G :=
    hasCovJet_mono hsub_strip (CylinderRegion.positive 1).isOpen_strip.measurableSet hG
  -- Build componentwise multi-index weak jets H_f on positive 1
  let H_f : ι → ℕ × ℕ → PlaneCoord → ℝ := fun i ab y =>
    if ab = (0, 0) then f y i else G (multiWord ab) y i
  have hHf_weak : ∀ i ab, ab ∈ chartMultiIndices m →
      chartWeakDerivMulti (CylinderRegion.positive 1).strip ab (fun y => f y i) (H_f i ab) := by
    intro i ab hab
    have hlen : (multiWord ab).length ≤ m := by
      simp only [chartMultiIndices, Finset.mem_filter] at hab; simpa using hab.2
    unfold chartWeakDerivMulti
    rw [← multiWord_map_planeDir]
    by_cases h0 : ab = (0, 0)
    · subst h0; simp only [H_f, ↓reduceIte, multiWord, List.replicate_zero, List.append_nil, List.map_nil]
      exact EventuallyEq.rfl
    · simp only [H_f, h0, ↓reduceIte]
      exact chartWeakCovWord_zero_to_derivWord (hG1 (multiWord ab) hlen) i
  have hwf_end : IsEndSobolevVec (CylinderRegion.positive 1) m wf := by
    intro i
    refine ⟨?_, ?_⟩
    · -- IsEndPeriodic
      have hper1 : ∀ᵐ y ∂(volume.restrict (CylinderRegion.positive 1).strip),
          f (y + planeDir 0) = f y :=
        ae_restrict_of_ae_restrict_of_subset hsub_strip hper
      filter_upwards [hper1] with y hy
      have h1 : (y + planeDir 0) 1 = y 1 := by simp [planeDir, EuclideanSpace.single_apply]
      change Real.exp (δ * ((y + planeDir 0) 1 - 1)) * f (y + planeDir 0) i =
        Real.exp (δ * (y 1 - 1)) * f y i
      rw [h1, hy]
    · -- HasEndWeakJet
      let WJet : ℕ × ℕ → PlaneCoord → ℝ := fun ab y =>
        Real.exp (δ * (y 1 - 1)) *
          ∑ r ∈ Finset.range (ab.2 + 1), expCoeff δ ab.2 r * H_f i (ab.1, r) y
      refine ⟨WJet, fun ab hab => ?_⟩
      refine ⟨exp_mul_weakDerivMulti (CylinderRegion.positive 1).isOpen_strip δ (hHf_weak i) ab hab, ?_⟩
      -- Bound lintegral of ‖WJet ab y‖₊^2 over positive 1 period using hW.1
      have hE_int : IntegrableOn
          (fun y => (∑ j ∈ Finset.range (m + 1), (pieceJets 0 f G y j) ^ 2) *
            Real.exp (2 * δ * (CylinderRegion.positive 0).distance y))
          (CylinderRegion.positive 1).period volume :=
        IntegrableOn.mono_set hW.1 hsub_per
      have hlin_le : ∫⁻ y in (CylinderRegion.positive 1).period, (‖WJet ab y‖₊ : ℝ≥0∞) ^ (2 : ℝ) ≤
          ENNReal.ofReal ((m + 1 : ℝ) * B) *
            ∫⁻ y in (CylinderRegion.positive 1).period,
              ENNReal.ofReal ((∑ j ∈ Finset.range (m + 1), (pieceJets 0 f G y j) ^ 2) *
                Real.exp (2 * δ * (CylinderRegion.positive 0).distance y)) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono_ae ?_
        · filter_upwards with y
          have h1 : (‖WJet ab y‖₊ : ℝ≥0∞) ^ (2 : ℝ) = ENNReal.ofReal ((WJet ab y) ^ 2) := by
            have hcoe : (‖WJet ab y‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖WJet ab y‖ := by
              rw [ENNReal.ofReal_eq_coe_nnreal (norm_nonneg _)]; rfl
            rw [hcoe, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
              Real.rpow_two, Real.norm_eq_abs, sq_abs]
          rw [h1, ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          -- Re-derive with (m+1)*B directly
          have hab_le : ab.1 + ab.2 ≤ m := (Finset.mem_filter.mp hab).2
          have hsum_sq : (∑ r ∈ Finset.range (ab.2 + 1), expCoeff δ ab.2 r * H_f i (ab.1, r) y) ^ 2 ≤
              (ab.2 + 1 : ℝ) * ∑ r ∈ Finset.range (ab.2 + 1),
                (expCoeff δ ab.2 r * H_f i (ab.1, r) y) ^ 2 := by
            simpa using sq_sum_le_card_mul_sum_sq (s := Finset.range (ab.2 + 1))
              (f := fun r => expCoeff δ ab.2 r * H_f i (ab.1, r) y)
          have hterm_le : ∀ r ∈ Finset.range (ab.2 + 1),
              (expCoeff δ ab.2 r * H_f i (ab.1, r) y) ^ 2 ≤
                ((|δ| + 1) ^ m * (2 : ℝ) ^ m) ^ 2 *
                  (∑ j ∈ Finset.range (m + 1), (pieceJets 0 f G y j) ^ 2) := by
            intro r hr
            have hr_le : r ≤ ab.2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
            have hcoeff : |expCoeff δ ab.2 r| ≤ (|δ| + 1) ^ m * (2 : ℝ) ^ m := by
              have h1' := expCoeff_abs_le δ ab.2 r hr_le
              have h2' : (|δ| + 1) ^ ab.2 ≤ (|δ| + 1) ^ m :=
                pow_le_pow_right₀ (by linarith [abs_nonneg δ]) (by omega)
              have h3' : (ab.2.choose r : ℝ) ≤ (2 : ℝ) ^ m := by
                have hc : ab.2.choose r ≤ 2 ^ ab.2 := by
                  have := Nat.sum_range_choose ab.2
                  exact (Finset.single_le_sum (f := fun k => ab.2.choose k) (fun _ _ => Nat.zero_le _)
                    (Finset.mem_range.mpr (by omega))).trans this.le
                have hc' : (ab.2.choose r : ℝ) ≤ (2 : ℝ) ^ ab.2 := by exact_mod_cast hc
                exact hc'.trans (pow_le_pow_right₀ (by norm_num) (by omega))
              exact h1'.trans (mul_le_mul h2' h3' (Nat.cast_nonneg _) (by positivity))
            have hHf_sq : (H_f i (ab.1, r) y) ^ 2 ≤
                ∑ j ∈ Finset.range (m + 1), (pieceJets 0 f G y j) ^ 2 := by
              by_cases h0 : (ab.1, r) = (0, 0)
              · simp only [H_f, h0, ↓reduceIte]
                have hnn : 0 ≤ frameNormSq (f y) := Finset.sum_nonneg fun _ _ => sq_nonneg _
                have hsq : (f y i) ^ 2 ≤ (pieceJets 0 f G y 0) ^ 2 := by
                  rw [pieceJets, sub_zero, Real.sq_sqrt hnn]
                  exact Finset.single_le_sum (f := fun i' => (f y i') ^ 2)
                    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
                exact hsq.trans (Finset.single_le_sum (f := fun j => (pieceJets 0 f G y j) ^ 2)
                  (fun _ _ => sq_nonneg _) (Finset.mem_range.mpr (Nat.succ_pos m)))
              · simp only [H_f, h0, ↓reduceIte]
                have hpos : 1 ≤ ab.1 + r := by
                  by_contra hc; push_neg at hc
                  exact h0 (Prod.ext (by omega) (by omega))
                obtain ⟨j', hj'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ab.1 + r ≠ 0)
                have hnn : 0 ≤ covTensorNormSq G (j' + 1) y :=
                  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
                have hsq : (G (multiWord (ab.1, r)) y i) ^ 2 ≤ (pieceJets 0 f G y (j' + 1)) ^ 2 := by
                  rw [pieceJets, Real.sq_sqrt hnn]
                  have := sq_le_covTensorNormSq G (multiWord (ab.1, r)) y i
                  rwa [multiWord_length, hj'] at this
                exact hsq.trans (Finset.single_le_sum (f := fun j => (pieceJets 0 f G y j) ^ 2)
                  (fun _ _ => sq_nonneg _) (Finset.mem_range.mpr (by omega)))
            rw [mul_pow]
            have hcoeff_sq : (expCoeff δ ab.2 r) ^ 2 ≤ ((|δ| + 1) ^ m * (2 : ℝ) ^ m) ^ 2 := by
              rw [← sq_abs (expCoeff δ ab.2 r)]
              exact pow_le_pow_left₀ (abs_nonneg _) hcoeff 2
            exact mul_le_mul hcoeff_sq hHf_sq (sq_nonneg _) (sq_nonneg _)
          have hexp_le : (Real.exp (δ * (y 1 - 1))) ^ 2 ≤
              Real.exp (2 * δ * (CylinderRegion.positive 0).distance y) := by
            rw [← Real.exp_nat_mul]
            refine Real.exp_le_exp.mpr ?_
            simp only [CylinderRegion.distance, sub_zero]
            push_cast; linarith
          have hsum_le : ∑ r ∈ Finset.range (ab.2 + 1), (expCoeff δ ab.2 r * H_f i (ab.1, r) y) ^ 2 ≤
              (ab.2 + 1 : ℝ) * (((|δ| + 1) ^ m * (2 : ℝ) ^ m) ^ 2 *
                (∑ j ∈ Finset.range (m + 1), (pieceJets 0 f G y j) ^ 2)) := by
            calc ∑ r ∈ Finset.range (ab.2 + 1), (expCoeff δ ab.2 r * H_f i (ab.1, r) y) ^ 2
                ≤ ∑ _r ∈ Finset.range (ab.2 + 1), (((|δ| + 1) ^ m * (2 : ℝ) ^ m) ^ 2 *
                    (∑ j ∈ Finset.range (m + 1), (pieceJets 0 f G y j) ^ 2)) :=
                  Finset.sum_le_sum hterm_le
              _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; rfl
          have hcard_le : (ab.2 + 1 : ℝ) ≤ (m + 1 : ℝ) := by exact_mod_cast (by omega : ab.2 + 1 ≤ m + 1)
          dsimp only [WJet]
          rw [mul_pow]
          have hinner : (∑ r ∈ Finset.range (ab.2 + 1), expCoeff δ ab.2 r * H_f i (ab.1, r) y) ^ 2 ≤
              (m + 1 : ℝ) * B * (∑ j ∈ Finset.range (m + 1), (pieceJets 0 f G y j) ^ 2) := by
            calc (∑ r ∈ Finset.range (ab.2 + 1), expCoeff δ ab.2 r * H_f i (ab.1, r) y) ^ 2
                ≤ (ab.2 + 1 : ℝ) * ((ab.2 + 1 : ℝ) * (((|δ| + 1) ^ m * (2 : ℝ) ^ m) ^ 2 *
                    (∑ j ∈ Finset.range (m + 1), (pieceJets 0 f G y j) ^ 2))) :=
                  hsum_sq.trans (mul_le_mul_of_nonneg_left hsum_le (by positivity))
              _ = ((ab.2 + 1 : ℝ) * (ab.2 + 1 : ℝ)) * (((|δ| + 1) ^ m * (2 : ℝ) ^ m) ^ 2 *
                    (∑ j ∈ Finset.range (m + 1), (pieceJets 0 f G y j) ^ 2)) := by ring
              _ ≤ ((m + 1 : ℝ) * (m + 1 : ℝ)) * (((|δ| + 1) ^ m * (2 : ℝ) ^ m) ^ 2 *
                    (∑ j ∈ Finset.range (m + 1), (pieceJets 0 f G y j) ^ 2)) := by
                  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                  exact mul_le_mul hcard_le hcard_le (by positivity) (by positivity)
              _ = (m + 1 : ℝ) * B * (∑ j ∈ Finset.range (m + 1), (pieceJets 0 f G y j) ^ 2) := by
                  dsimp only [B]; ring
          calc (Real.exp (δ * (y 1 - 1))) ^ 2 *
                (∑ r ∈ Finset.range (ab.2 + 1), expCoeff δ ab.2 r * H_f i (ab.1, r) y) ^ 2
              ≤ Real.exp (2 * δ * (CylinderRegion.positive 0).distance y) *
                ((m + 1 : ℝ) * B * ∑ j ∈ Finset.range (m + 1), (pieceJets 0 f G y j) ^ 2) :=
                mul_le_mul hexp_le hinner (sq_nonneg _) (Real.exp_pos _).le
            _ = (m + 1 : ℝ) * B * ((∑ j ∈ Finset.range (m + 1), (pieceJets 0 f G y j) ^ 2) *
                Real.exp (2 * δ * (CylinderRegion.positive 0).distance y)) := by ring
      refine lt_of_le_of_lt hlin_le ?_
      refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
      exact (ofReal_integral_eq_lintegral_ofReal hE_int (ae_of_all _ fun _ =>
        mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Real.exp_pos _).le)).symm ▸
        ENNReal.ofReal_lt_top
  refine ⟨hwf_end, ?_⟩
  -- Backward direction: express e^{δ(y 1 - 1)} * G w y i from any HasEndWeakJet of wf
  have hjet_ex : ∀ i : ι, ∃ W : ℕ × ℕ → PlaneCoord → ℝ,
      HasEndWeakJet (CylinderRegion.positive 1) m (fun y => wf y i) W := fun i => (hwf_end i).2
  choose W hW_jet using hjet_ex
  have hW_meas : ∀ i ab, ab ∈ chartMultiIndices m →
      AEStronglyMeasurable (W i ab) (volume.restrict (CylinderRegion.positive 1).period) := by
    intro i ab hab
    have hmeas_strip : AEStronglyMeasurable (W i ab) (volume.restrict (CylinderRegion.positive 1).strip) := by
      by_cases h0 : ab = (0, 0)
      · subst h0
        have h1 := (hW_jet i (1, 0) (by simp only [chartMultiIndices, Finset.mem_filter,
          Finset.mem_product, Finset.mem_range]; omega)).1
        have h0' := (hW_jet i (0, 0) (by simp [chartMultiIndices])).1
        rw [chartWeakDerivMulti, show chartDirectionWord (1, 0) = [planeDir 0] by
          simp [chartDirectionWord]] at h1
        rcases h1 with ⟨mid, hmid, hd⟩
        have hae : mid =ᵐ[volume.restrict (CylinderRegion.positive 1).strip] W i (0, 0) :=
          hmid.symm.trans h0'
        exact hd.1.aestronglyMeasurable.congr hae
      · have hne : chartDirectionWord ab ≠ [] := by
          intro hemp
          have := congrArg List.length hemp
          simp only [chartDirectionWord, List.length_append, List.length_replicate,
            List.length_nil] at this
          exact h0 (Prod.ext (by omega) (by omega))
        have h1 := (hW_jet i ab hab).1
        cases hword : chartDirectionWord ab with
        | nil => exact absurd hword hne
        | cons v rest =>
          rw [chartWeakDerivMulti, hword] at h1
          rcases h1 with ⟨_, _, hd⟩
          exact hd.2.1.aestronglyMeasurable
    have hae_per := positive_period_ae_mem_strip 1
    have hle : volume.restrict (CylinderRegion.positive 1).period ≤
        volume.restrict (CylinderRegion.positive 1).strip := by
      rw [Measure.le_iff]
      intro s hs
      rw [Measure.restrict_apply hs, Measure.restrict_apply hs]
      have hsub_ae : (s ∩ (CylinderRegion.positive 1).period : Set PlaneCoord) ≤ᵐ[volume]
          (s ∩ (CylinderRegion.positive 1).strip : Set PlaneCoord) := by
        have h1 : ∀ᵐ y ∂(volume.restrict (CylinderRegion.positive 1).period),
            y ∈ (CylinderRegion.positive 1).strip := hae_per
        rw [ae_restrict_iff' (by
          have : (CylinderRegion.positive 1).period =
              ((EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ) ⁻¹' Set.Ico 0 1) ∩
              ((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ) ⁻¹' Set.Ici 1) := by
            ext y; simp [CylinderRegion.period, and_assoc]
          rw [this]
          exact (measurableSet_Ico.preimage (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable).inter
            (measurableSet_Ici.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable))] at h1
        filter_upwards [h1] with y hy
        change y ∈ s ∩ (CylinderRegion.positive 1).period → y ∈ s ∩ (CylinderRegion.positive 1).strip
        rintro ⟨hys, hyp⟩
        exact ⟨hys, hy hyp⟩
      exact measure_mono_ae hsub_ae
    exact hmeas_strip.mono_measure hle
  -- From exp_mul_weakDerivMulti with c = -δ, express f's weak derivatives via W
  have hf_eq : ∀ i : ι, (fun y => Real.exp (-δ * (y 1 - 1)) * wf y i) = (fun y => f y i) := by
    intro i; funext y
    change Real.exp (-δ * (y 1 - 1)) * (Real.exp (δ * (y 1 - 1)) * f y i) = f y i
    rw [← mul_assoc, ← Real.exp_add, show -δ * (y 1 - 1) + δ * (y 1 - 1) = 0 by ring,
      Real.exp_zero, one_mul]
  let F_back : ι → ℕ × ℕ → PlaneCoord → ℝ := fun i ab y =>
    Real.exp (-δ * (y 1 - 1)) *
      ∑ r ∈ Finset.range (ab.2 + 1), expCoeff (-δ) ab.2 r * W i (ab.1, r) y
  have hF_back : ∀ i ab, ab ∈ chartMultiIndices m →
      chartWeakDerivMulti (CylinderRegion.positive 1).strip ab (fun y => f y i) (F_back i ab) := by
    intro i ab hab
    rw [← hf_eq i]
    exact exp_mul_weakDerivMulti (CylinderRegion.positive 1).isOpen_strip (-δ)
      (fun cd hcd => (hW_jet i cd hcd).1) ab hab
  -- By uniqueness on bounded open rectangles covering positive 1 period, relate G w y i to F_back i (degree w) y
  have hae_word : ∀ (w : List (Fin 2)), w.length ≤ m → ∀ i : ι,
      (fun y => G w y i) =ᵐ[volume.restrict (CylinderRegion.positive 1).period] F_back i (degree w) := by
    intro w hw i
    let U : ℕ → Set PlaneCoord := fun n =>
      {y : PlaneCoord | -1 < y 0 ∧ y 0 < 2 ∧ 1 < y 1 ∧ y 1 < (n : ℝ) + 2}
    have hU_open : ∀ n : ℕ, IsOpen (U n) := fun n =>
      (isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).inter
        ((isOpen_lt (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous continuous_const).inter
          ((isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).inter
            (isOpen_lt (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous continuous_const)))
    have hU_bdd : ∀ n : ℕ, Bornology.IsBounded (U n) := fun n => by
      refine (Metric.isBounded_closedBall (x := (0 : PlaneCoord)) (r := (n : ℝ) + 5)).subset fun y hy => ?_
      rw [Metric.mem_closedBall, dist_zero_right]
      have h0 : |y 0| ≤ 2 := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2.1]⟩
      have h1 : |y 1| ≤ (n : ℝ) + 2 := abs_le.mpr ⟨by linarith [hy.2.2.1], by linarith [hy.2.2.2]⟩
      have hsq : ‖y‖ ^ 2 ≤ (|y 0| + |y 1|) ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
          Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs]
        nlinarith [sq_abs (y 0), sq_abs (y 1), abs_nonneg (y 0), abs_nonneg (y 1)]
      have hle : ‖y‖ ≤ |y 0| + |y 1| :=
        (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq
      linarith
    have hU_sub1 : ∀ n : ℕ, U n ⊆ (CylinderRegion.positive 1).strip := fun n y hy => hy.2.2.1
    have hU_sub0 : ∀ n : ℕ, U n ⊆ (CylinderRegion.positive 0).strip := fun n y hy => hsub_strip (hU_sub1 n hy)
    have hU_ae : ∀ n : ℕ, (fun y => G w y i) =ᵐ[volume.restrict (U n)] F_back i (degree w) := by
      intro n
      have hsob : IsChartSobolevVec (U n) m 2 f :=
        isChartSobolevVec_of_pieceNormSq_open (hU_open n) (hU_bdd n) (hU_sub0 n) hm hδ hper
          ⟨G, hG, by simpa [frameNormSq] using hW⟩
      choose K hK using hsob
      have hord : HasCovJet (U n) 0 m f (fun w' y j => K j (degree w') y) := orderedJet (hU_open n) hK
      have hG_Un : HasCovJet (U n) 0 m f G := hasCovJet_mono (hU_sub0 n) (hU_open n).measurableSet hG
      have h1 : G w =ᵐ[volume.restrict (U n)] (fun y j => K j (degree w) y) :=
        wordUnique (hU_open n) w (hG_Un w hw) (hord w hw)
      have h2 : K i (degree w) =ᵐ[volume.restrict (U n)] F_back i (degree w) := by
        have hword_mono : ∀ (l : List PlaneCoord) (p q : PlaneCoord → ℝ),
            chartWeakDerivWord (CylinderRegion.positive 1).strip l p q →
            chartWeakDerivWord (U n) l p q := by
          intro l
          induction l with
          | nil =>
            intro p q h
            exact ae_restrict_of_ae_restrict_of_subset (hU_sub1 n) h
          | cons v l ih =>
            rintro p q ⟨r, hr, hdrv⟩
            refine ⟨r, ih p r hr, hdrv.1.mono_set (hU_sub1 n), hdrv.2.1.mono_set (hU_sub1 n), ?_⟩
            intro φ hφ
            have hφ' : IsChartTestFunction (CylinderRegion.positive 1).strip φ :=
              ⟨hφ.1, hφ.2.1, hφ.2.2.trans (hU_sub1 n)⟩
            have hzero_outside : ∀ (S : Set PlaneCoord), tsupport φ ⊆ S →
                (∀ x, x ∉ S → r x * (fderiv ℝ φ x) v = 0) ∧ (∀ x, x ∉ S → q x * φ x = 0) := by
              intro S hS
              refine ⟨fun x hx => ?_, fun x hx => ?_⟩
              · have hnotin : x ∉ tsupport φ := fun ht => hx (hS ht)
                have hzero : φ =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
                  filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnotin] with y hy
                  by_contra hne
                  exact hy (subset_tsupport φ hne)
                rw [hzero.fderiv_eq, fderiv_const]; simp
              · have hnotin : x ∉ tsupport φ := fun ht => hx (hS ht)
                have hφx : φ x = 0 := by
                  by_contra hne
                  exact hnotin (subset_tsupport φ hne)
                simp [hφx]
            rw [setIntegral_eq_integral_of_forall_compl_eq_zero (hzero_outside (U n) hφ.2.2).1,
              setIntegral_eq_integral_of_forall_compl_eq_zero (hzero_outside (U n) hφ.2.2).2,
              ← setIntegral_eq_integral_of_forall_compl_eq_zero (hzero_outside _ hφ'.2.2).1,
              ← setIntegral_eq_integral_of_forall_compl_eq_zero (hzero_outside _ hφ'.2.2).2]
            exact hdrv.2.2 φ hφ'
        have hF_Un : chartWeakDerivMulti (U n) (degree w) (fun y => f y i) (F_back i (degree w)) :=
          hword_mono _ _ _ (hF_back i (degree w) (degree_mem hw))
        exact weakWordUnique_ae (U n) (hU_open n) _ _ _ _ _ EventuallyEq.rfl
          (hK i (degree w) (degree_mem hw)).1 hF_Un
      have h1i : (fun y => G w y i) =ᵐ[volume.restrict (U n)] K i (degree w) :=
        h1.mono fun y hy => congrFun hy i
      exact h1i.trans h2
    have hnull_Un : ∀ n : ℕ, volume ({y ∈ U n | G w y i ≠ F_back i (degree w) y}) = 0 := by
      intro n
      have h := hU_ae n
      rw [Filter.EventuallyEq, ae_restrict_iff' (hU_open n).measurableSet, ae_iff] at h
      simpa [Set.setOf_and, Classical.not_imp] using h
    have hcover : (CylinderRegion.positive 1).period ∩ (CylinderRegion.positive 1).strip ⊆ ⋃ n : ℕ, U n := by
      intro y ⟨hp, hs⟩
      obtain ⟨n, hn⟩ := exists_nat_gt (y 1)
      refine Set.mem_iUnion.mpr ⟨n, ?_⟩
      simp only [CylinderRegion.period, CylinderRegion.strip, Set.mem_setOf_eq] at hp hs
      exact ⟨by linarith [hp.1], by linarith [hp.2.1], hs, by linarith⟩
    have hnull_union : volume (⋃ n : ℕ, {y ∈ U n | G w y i ≠ F_back i (degree w) y}) = 0 :=
      measure_iUnion_null hnull_Un
    have hper_meas : MeasurableSet (CylinderRegion.positive 1).period := by
      have : (CylinderRegion.positive 1).period =
          ((EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ) ⁻¹' Set.Ico 0 1) ∩
          ((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ) ⁻¹' Set.Ici 1) := by
        ext y; simp [CylinderRegion.period, and_assoc]
      rw [this]
      exact (measurableSet_Ico.preimage (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable).inter
        (measurableSet_Ici.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable)
    have hae_per := positive_period_ae_mem_strip 1
    rw [Filter.EventuallyEq, ae_restrict_iff' hper_meas]
    rw [ae_restrict_iff' hper_meas] at hae_per
    filter_upwards [hae_per, compl_mem_ae_iff.mpr hnull_union] with y hy_strip hy_good hy_per
    by_contra hne
    have hmem : y ∈ ⋃ n : ℕ, U n := hcover ⟨hy_per, hy_strip hy_per⟩
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hmem
    exact hy_good (Set.mem_iUnion.mpr ⟨n, hn, hne⟩)
  -- Also relate f y i to F_back i (0, 0) y a.e. on positive 1 period
  have hae_f0 : ∀ i : ι,
      (fun y => f y i) =ᵐ[volume.restrict (CylinderRegion.positive 1).period] F_back i (0, 0) := by
    intro i
    have h0 := hG [] (Nat.zero_le m)
    have h0_per : (fun y => f y i) =ᵐ[volume.restrict (CylinderRegion.positive 1).period] (fun y => G [] y i) := by
      have hper_meas : MeasurableSet (CylinderRegion.positive 1).period := by
        have : (CylinderRegion.positive 1).period =
            ((EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ) ⁻¹' Set.Ico 0 1) ∩
            ((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ) ⁻¹' Set.Ici 1) := by
          ext y; simp [CylinderRegion.period, and_assoc]
        rw [this]
        exact (measurableSet_Ico.preimage (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable).inter
          (measurableSet_Ici.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable)
      have hae_per := positive_period_ae_mem_strip 1
      change f =ᵐ[volume.restrict (CylinderRegion.positive 0).strip] G [] at h0
      rw [ae_restrict_iff' hper_meas] at hae_per
      rw [Filter.EventuallyEq, ae_restrict_iff' (CylinderRegion.positive 0).isOpen_strip.measurableSet] at h0
      rw [Filter.EventuallyEq, ae_restrict_iff' hper_meas]
      filter_upwards [hae_per, h0] with y hy_strip hy0 hy_per
      exact congrFun (hy0 (hsub_strip (hy_strip hy_per))) i
    exact h0_per.trans (by simpa [degree] using hae_word [] (Nat.zero_le m) i)
  -- Bound each word/component squared weighted integral by (m+1)*B * (endSobolevNormVec ...)^2
  have hsum_sq_le : ∑ i : ι, (endSobolevNorm (CylinderRegion.positive 1) m (fun y => wf y i)) ^ 2 ≤
      (endSobolevNormVec (CylinderRegion.positive 1) m wf) ^ 2 := by
    unfold endSobolevNormVec
    have hnn : ∀ i : ι, 0 ≤ endSobolevNorm (CylinderRegion.positive 1) m (fun y => wf y i) :=
      fun _ => ENNReal.toReal_nonneg
    calc ∑ i : ι, (endSobolevNorm (CylinderRegion.positive 1) m (fun y => wf y i)) ^ 2
        ≤ ∑ i : ι, endSobolevNorm (CylinderRegion.positive 1) m (fun y => wf y i) *
            (∑ i' : ι, endSobolevNorm (CylinderRegion.positive 1) m (fun y => wf y i')) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [sq]
          exact mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (fun i' _ => hnn i') (Finset.mem_univ i)) (hnn i)
      _ = (∑ i : ι, endSobolevNorm (CylinderRegion.positive 1) m (fun y => wf y i)) ^ 2 := by
          rw [← Finset.sum_mul, sq]
  have hFback_int : ∀ (i : ι) (ab : ℕ × ℕ), ab ∈ chartMultiIndices m →
      IntegrableOn (fun y => (F_back i ab y) ^ 2 * Real.exp (2 * δ * (CylinderRegion.positive 0).distance y))
        (CylinderRegion.positive 1).period volume ∧
      ∫ y in (CylinderRegion.positive 1).period,
          (F_back i ab y) ^ 2 * Real.exp (2 * δ * (CylinderRegion.positive 0).distance y) ≤
        Real.exp (2 * δ) * (m + 1 : ℝ) * B *
          (endSobolevNorm (CylinderRegion.positive 1) m (fun y => wf y i)) ^ 2 := by
    intro i ab hab
    have hab_le : ab.1 + ab.2 ≤ m := (Finset.mem_filter.mp hab).2
    have hW_int : ∀ r ∈ Finset.range (ab.2 + 1),
        IntegrableOn (fun y => (W i (ab.1, r) y) ^ 2) (CylinderRegion.positive 1).period volume ∧
        ∫ y in (CylinderRegion.positive 1).period, (W i (ab.1, r) y) ^ 2 ≤
          (endSobolevNorm (CylinderRegion.positive 1) m (fun y => wf y i)) ^ 2 := by
      intro r hr
      have hr_le : r ≤ ab.2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hmem_r : (ab.1, r) ∈ chartMultiIndices m := by
        simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
      have hmeas_r := hW_meas i (ab.1, r) hmem_r
      have hpow_lt := (hW_jet i (ab.1, r) hmem_r).2
      have hmemLp : Memℒp (W i (ab.1, r)) 2 (volume.restrict (CylinderRegion.positive 1).period) := by
        refine ⟨hmeas_r, ?_⟩
        rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
        have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
        rw [h2]
        exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (by simpa [enorm_eq_nnnorm] using hpow_lt.ne)
      exact ⟨hmemLp.integrable_sq, lintegral_sq_le_endSobolevNorm_sq (hW_jet i) hmem_r hmeas_r⟩
    have hpt_eq : ∀ y : PlaneCoord,
        (F_back i ab y) ^ 2 * Real.exp (2 * δ * (CylinderRegion.positive 0).distance y) =
        Real.exp (2 * δ) *
          (∑ r ∈ Finset.range (ab.2 + 1), expCoeff (-δ) ab.2 r * W i (ab.1, r) y) ^ 2 := by
      intro y
      dsimp only [F_back]
      rw [mul_pow, mul_assoc, mul_comm ((∑ r ∈ Finset.range (ab.2 + 1), _) ^ 2), ← mul_assoc,
        ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      simp only [CylinderRegion.distance, sub_zero]
      congr 1; push_cast; ring
    have hpt_le : ∀ y : PlaneCoord,
        (F_back i ab y) ^ 2 * Real.exp (2 * δ * (CylinderRegion.positive 0).distance y) ≤
        Real.exp (2 * δ) * B *
          ∑ r ∈ Finset.range (ab.2 + 1), (W i (ab.1, r) y) ^ 2 := by
      intro y
      rw [hpt_eq y]
      have hsum_sq : (∑ r ∈ Finset.range (ab.2 + 1), expCoeff (-δ) ab.2 r * W i (ab.1, r) y) ^ 2 ≤
          (ab.2 + 1 : ℝ) * ∑ r ∈ Finset.range (ab.2 + 1),
            (expCoeff (-δ) ab.2 r * W i (ab.1, r) y) ^ 2 := by
        simpa using sq_sum_le_card_mul_sum_sq (s := Finset.range (ab.2 + 1))
          (f := fun r => expCoeff (-δ) ab.2 r * W i (ab.1, r) y)
      have hterm_le : ∀ r ∈ Finset.range (ab.2 + 1),
          (expCoeff (-δ) ab.2 r * W i (ab.1, r) y) ^ 2 ≤
            ((|δ| + 1) ^ m * (2 : ℝ) ^ m) ^ 2 * (W i (ab.1, r) y) ^ 2 := by
        intro r hr
        have hr_le : r ≤ ab.2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        have hcoeff : |expCoeff (-δ) ab.2 r| ≤ (|δ| + 1) ^ m * (2 : ℝ) ^ m := by
          have h1 := expCoeff_abs_le (-δ) ab.2 r hr_le
          rw [abs_neg] at h1
          have h2 : (|δ| + 1) ^ ab.2 ≤ (|δ| + 1) ^ m :=
            pow_le_pow_right₀ (by linarith [abs_nonneg δ]) (by omega)
          have h3 : (ab.2.choose r : ℝ) ≤ (2 : ℝ) ^ m := by
            have hc : ab.2.choose r ≤ 2 ^ ab.2 := by
              have := Nat.sum_range_choose ab.2
              exact (Finset.single_le_sum (f := fun k => ab.2.choose k) (fun _ _ => Nat.zero_le _)
                (Finset.mem_range.mpr (by omega))).trans this.le
            have hc' : (ab.2.choose r : ℝ) ≤ (2 : ℝ) ^ ab.2 := by exact_mod_cast hc
            exact hc'.trans (pow_le_pow_right₀ (by norm_num) (by omega))
          exact h1.trans (mul_le_mul h2 h3 (Nat.cast_nonneg _) (by positivity))
        rw [mul_pow]
        have hcoeff_sq : (expCoeff (-δ) ab.2 r) ^ 2 ≤ ((|δ| + 1) ^ m * (2 : ℝ) ^ m) ^ 2 := by
          rw [← sq_abs (expCoeff (-δ) ab.2 r)]
          exact pow_le_pow_left₀ (abs_nonneg _) hcoeff 2
        exact mul_le_mul_of_nonneg_right hcoeff_sq (sq_nonneg _)
      have hcard_le : (ab.2 + 1 : ℝ) ≤ (m + 1 : ℝ) := by exact_mod_cast (by omega : ab.2 + 1 ≤ m + 1)
      have hinner : (∑ r ∈ Finset.range (ab.2 + 1), expCoeff (-δ) ab.2 r * W i (ab.1, r) y) ^ 2 ≤
          B * ∑ r ∈ Finset.range (ab.2 + 1), (W i (ab.1, r) y) ^ 2 := by
        calc (∑ r ∈ Finset.range (ab.2 + 1), expCoeff (-δ) ab.2 r * W i (ab.1, r) y) ^ 2
            ≤ (ab.2 + 1 : ℝ) * ∑ r ∈ Finset.range (ab.2 + 1),
                (((|δ| + 1) ^ m * (2 : ℝ) ^ m) ^ 2 * (W i (ab.1, r) y) ^ 2) :=
              hsum_sq.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_le) (by positivity))
          _ = ((ab.2 + 1 : ℝ) * ((|δ| + 1) ^ m * (2 : ℝ) ^ m) ^ 2) *
                ∑ r ∈ Finset.range (ab.2 + 1), (W i (ab.1, r) y) ^ 2 := by
              rw [← Finset.mul_sum]; ring
          _ ≤ B * ∑ r ∈ Finset.range (ab.2 + 1), (W i (ab.1, r) y) ^ 2 := by
              refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
              dsimp only [B]
              exact mul_le_mul_of_nonneg_right hcard_le (by positivity)
      calc Real.exp (2 * δ) * (∑ r ∈ Finset.range (ab.2 + 1), expCoeff (-δ) ab.2 r * W i (ab.1, r) y) ^ 2
          ≤ Real.exp (2 * δ) * (B * ∑ r ∈ Finset.range (ab.2 + 1), (W i (ab.1, r) y) ^ 2) :=
            mul_le_mul_of_nonneg_left hinner (Real.exp_pos _).le
        _ = _ := by ring
    have hsum_int : IntegrableOn (fun y => Real.exp (2 * δ) * B *
        ∑ r ∈ Finset.range (ab.2 + 1), (W i (ab.1, r) y) ^ 2)
        (CylinderRegion.positive 1).period volume :=
      (integrable_finset_sum _ fun r hr => (hW_int r hr).1).const_mul _
    have hmeas_lhs : AEStronglyMeasurable
        (fun y => (F_back i ab y) ^ 2 * Real.exp (2 * δ * (CylinderRegion.positive 0).distance y))
        (volume.restrict (CylinderRegion.positive 1).period) := by
      have heq_fn : (fun y => (F_back i ab y) ^ 2 * Real.exp (2 * δ * (CylinderRegion.positive 0).distance y)) =
          (fun y => Real.exp (2 * δ) *
            (∑ r ∈ Finset.range (ab.2 + 1), expCoeff (-δ) ab.2 r * W i (ab.1, r) y) ^ 2) :=
        funext hpt_eq
      rw [heq_fn]
      refine (aestronglyMeasurable_const.mul ?_)
      refine (Finset.aestronglyMeasurable_sum (Finset.range (ab.2 + 1)) fun r hr => ?_).pow 2
      have hr_le : r ≤ ab.2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hmem_r : (ab.1, r) ∈ chartMultiIndices m := by
        simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
      exact aestronglyMeasurable_const.mul (hW_meas i (ab.1, r) hmem_r)
    have hint_lhs : IntegrableOn
        (fun y => (F_back i ab y) ^ 2 * Real.exp (2 * δ * (CylinderRegion.positive 0).distance y))
        (CylinderRegion.positive 1).period volume := by
      refine hsum_int.mono' hmeas_lhs (Filter.Eventually.of_forall fun y => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
      exact hpt_le y
    refine ⟨hint_lhs, ?_⟩
    calc ∫ y in (CylinderRegion.positive 1).period,
            (F_back i ab y) ^ 2 * Real.exp (2 * δ * (CylinderRegion.positive 0).distance y)
        ≤ ∫ y in (CylinderRegion.positive 1).period,
            Real.exp (2 * δ) * B * ∑ r ∈ Finset.range (ab.2 + 1), (W i (ab.1, r) y) ^ 2 :=
          integral_mono hint_lhs hsum_int hpt_le
      _ = Real.exp (2 * δ) * B *
            ∑ r ∈ Finset.range (ab.2 + 1), ∫ y in (CylinderRegion.positive 1).period, (W i (ab.1, r) y) ^ 2 := by
          rw [integral_mul_left, integral_finset_sum _ fun r hr => (hW_int r hr).1]
      _ ≤ Real.exp (2 * δ) * B *
            ∑ _r ∈ Finset.range (ab.2 + 1), (endSobolevNorm (CylinderRegion.positive 1) m (fun y => wf y i)) ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r hr => (hW_int r hr).2) (by positivity)
      _ = Real.exp (2 * δ) * B *
            ((ab.2 + 1 : ℝ) * (endSobolevNorm (CylinderRegion.positive 1) m (fun y => wf y i)) ^ 2) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; rfl
      _ ≤ Real.exp (2 * δ) * (m + 1 : ℝ) * B *
            (endSobolevNorm (CylinderRegion.positive 1) m (fun y => wf y i)) ^ 2 := by
          have hcard_le : (ab.2 + 1 : ℝ) ≤ (m + 1 : ℝ) := by exact_mod_cast (by omega : ab.2 + 1 ≤ m + 1)
          have h1 : Real.exp (2 * δ) * B * (ab.2 + 1 : ℝ) ≤ Real.exp (2 * δ) * (m + 1 : ℝ) * B := by
            have hEB : 0 ≤ Real.exp (2 * δ) * B := by positivity
            nlinarith
          calc Real.exp (2 * δ) * B *
                ((ab.2 + 1 : ℝ) * (endSobolevNorm (CylinderRegion.positive 1) m (fun y => wf y i)) ^ 2)
              = (Real.exp (2 * δ) * B * (ab.2 + 1 : ℝ)) *
                (endSobolevNorm (CylinderRegion.positive 1) m (fun y => wf y i)) ^ 2 := by ring
            _ ≤ (Real.exp (2 * δ) * (m + 1 : ℝ) * B) *
                (endSobolevNorm (CylinderRegion.positive 1) m (fun y => wf y i)) ^ 2 :=
                mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  -- Now sum over j ∈ range (m + 1)
  have hterm_j : ∀ j : ℕ, j ≤ m →
      IntegrableOn (fun y => (pieceJets 0 f G y j) ^ 2 *
          Real.exp (2 * δ * (CylinderRegion.positive 0).distance y))
        (CylinderRegion.positive 1).period volume ∧
      ∫ y in (CylinderRegion.positive 1).period,
          (pieceJets 0 f G y j) ^ 2 * Real.exp (2 * δ * (CylinderRegion.positive 0).distance y) ≤
        (2 : ℝ) ^ j * (Real.exp (2 * δ) * (m + 1 : ℝ) * B) *
          (endSobolevNormVec (CylinderRegion.positive 1) m wf) ^ 2 := by
    intro j hj
    cases j with
    | zero =>
      have heq : (fun y => (pieceJets 0 f G y 0) ^ 2 *
            Real.exp (2 * δ * (CylinderRegion.positive 0).distance y))
          =ᵐ[volume.restrict (CylinderRegion.positive 1).period]
          (fun y => ∑ i : ι, (F_back i (0, 0) y) ^ 2 *
            Real.exp (2 * δ * (CylinderRegion.positive 0).distance y)) := by
        have hall : ∀ᵐ y ∂(volume.restrict (CylinderRegion.positive 1).period),
            ∀ i : ι, f y i = F_back i (0, 0) y := ae_all_iff.mpr hae_f0
        filter_upwards [hall] with y hy
        rw [pieceJets, sub_zero, Real.sq_sqrt (show 0 ≤ frameNormSq (f y) from Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        unfold frameNormSq
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by rw [hy i]
      have h0mem : (0, 0) ∈ chartMultiIndices m := by simp [chartMultiIndices]
      have hint_sum : IntegrableOn (fun y => ∑ i : ι, (F_back i (0, 0) y) ^ 2 *
            Real.exp (2 * δ * (CylinderRegion.positive 0).distance y))
          (CylinderRegion.positive 1).period volume :=
        integrable_finset_sum _ fun i _ => (hFback_int i (0, 0) h0mem).1
      refine ⟨hint_sum.congr_fun_ae heq.symm, ?_⟩
      rw [integral_congr_ae heq, integral_finset_sum _ fun i _ => (hFback_int i (0, 0) h0mem).1]
      simp only [pow_zero, one_mul]
      calc ∑ i : ι, ∫ y in (CylinderRegion.positive 1).period,
              (F_back i (0, 0) y) ^ 2 * Real.exp (2 * δ * (CylinderRegion.positive 0).distance y)
          ≤ ∑ i : ι, Real.exp (2 * δ) * (m + 1 : ℝ) * B *
              (endSobolevNorm (CylinderRegion.positive 1) m (fun y => wf y i)) ^ 2 :=
            Finset.sum_le_sum fun i _ => (hFback_int i (0, 0) h0mem).2
        _ = (Real.exp (2 * δ) * (m + 1 : ℝ) * B) *
              ∑ i : ι, (endSobolevNorm (CylinderRegion.positive 1) m (fun y => wf y i)) ^ 2 := by
            rw [← Finset.mul_sum]
        _ ≤ (Real.exp (2 * δ) * (m + 1 : ℝ) * B) *
              (endSobolevNormVec (CylinderRegion.positive 1) m wf) ^ 2 :=
            mul_le_mul_of_nonneg_left hsum_sq_le (by positivity)
    | succ j' =>
      have hw_bound : ∀ w : Fin (j' + 1) → Fin 2,
          IntegrableOn (fun y => frameNormSq (G (List.ofFn w) y) *
              Real.exp (2 * δ * (CylinderRegion.positive 0).distance y))
            (CylinderRegion.positive 1).period volume ∧
          ∫ y in (CylinderRegion.positive 1).period,
              frameNormSq (G (List.ofFn w) y) * Real.exp (2 * δ * (CylinderRegion.positive 0).distance y) ≤
            (Real.exp (2 * δ) * (m + 1 : ℝ) * B) *
              (endSobolevNormVec (CylinderRegion.positive 1) m wf) ^ 2 := by
        intro w
        have hlen : (List.ofFn w).length ≤ m := by simp [hj]
        have hmem_deg : degree (List.ofFn w) ∈ chartMultiIndices m := degree_mem hlen
        have heq_w : (fun y => frameNormSq (G (List.ofFn w) y) *
              Real.exp (2 * δ * (CylinderRegion.positive 0).distance y))
            =ᵐ[volume.restrict (CylinderRegion.positive 1).period]
            (fun y => ∑ i : ι, (F_back i (degree (List.ofFn w)) y) ^ 2 *
              Real.exp (2 * δ * (CylinderRegion.positive 0).distance y)) := by
          have hall : ∀ᵐ y ∂(volume.restrict (CylinderRegion.positive 1).period),
              ∀ i : ι, G (List.ofFn w) y i = F_back i (degree (List.ofFn w)) y :=
            ae_all_iff.mpr fun i => hae_word (List.ofFn w) hlen i
          filter_upwards [hall] with y hy
          unfold frameNormSq
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => by rw [hy i]
        have hint_sum : IntegrableOn (fun y => ∑ i : ι, (F_back i (degree (List.ofFn w)) y) ^ 2 *
              Real.exp (2 * δ * (CylinderRegion.positive 0).distance y))
            (CylinderRegion.positive 1).period volume :=
          integrable_finset_sum _ fun i _ => (hFback_int i _ hmem_deg).1
        refine ⟨hint_sum.congr_fun_ae heq_w.symm, ?_⟩
        rw [integral_congr_ae heq_w, integral_finset_sum _ fun i _ => (hFback_int i _ hmem_deg).1]
        calc ∑ i : ι, ∫ y in (CylinderRegion.positive 1).period,
                (F_back i (degree (List.ofFn w)) y) ^ 2 *
                  Real.exp (2 * δ * (CylinderRegion.positive 0).distance y)
            ≤ ∑ i : ι, Real.exp (2 * δ) * (m + 1 : ℝ) * B *
                (endSobolevNorm (CylinderRegion.positive 1) m (fun y => wf y i)) ^ 2 :=
              Finset.sum_le_sum fun i _ => (hFback_int i _ hmem_deg).2
          _ = (Real.exp (2 * δ) * (m + 1 : ℝ) * B) *
                ∑ i : ι, (endSobolevNorm (CylinderRegion.positive 1) m (fun y => wf y i)) ^ 2 := by
              rw [← Finset.mul_sum]
          _ ≤ (Real.exp (2 * δ) * (m + 1 : ℝ) * B) *
                (endSobolevNormVec (CylinderRegion.positive 1) m wf) ^ 2 :=
              mul_le_mul_of_nonneg_left hsum_sq_le (by positivity)
      have heq_j : (fun y => (pieceJets 0 f G y (j' + 1)) ^ 2 *
            Real.exp (2 * δ * (CylinderRegion.positive 0).distance y)) =
          (fun y => ∑ w : Fin (j' + 1) → Fin 2, frameNormSq (G (List.ofFn w) y) *
            Real.exp (2 * δ * (CylinderRegion.positive 0).distance y)) := by
        funext y
        rw [pieceJets,
          Real.sq_sqrt (show 0 ≤ covTensorNormSq G (j' + 1) y from
            Finset.sum_nonneg fun _ _ => show 0 ≤ frameNormSq _ from Finset.sum_nonneg fun _ _ => sq_nonneg _),
          covTensorNormSq, Finset.sum_mul]
      rw [heq_j]
      refine ⟨integrable_finset_sum _ fun w _ => (hw_bound w).1, ?_⟩
      rw [integral_finset_sum _ fun w _ => (hw_bound w).1]
      calc ∑ w : Fin (j' + 1) → Fin 2, ∫ y in (CylinderRegion.positive 1).period,
              frameNormSq (G (List.ofFn w) y) * Real.exp (2 * δ * (CylinderRegion.positive 0).distance y)
          ≤ ∑ _w : Fin (j' + 1) → Fin 2, (Real.exp (2 * δ) * (m + 1 : ℝ) * B) *
              (endSobolevNormVec (CylinderRegion.positive 1) m wf) ^ 2 :=
            Finset.sum_le_sum fun w _ => (hw_bound w).2
        _ = (2 : ℝ) ^ (j' + 1) * (Real.exp (2 * δ) * (m + 1 : ℝ) * B) *
              (endSobolevNormVec (CylinderRegion.positive 1) m wf) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              Fintype.card_fin, nsmul_eq_mul]
            push_cast; ring
  have heq_tot : (fun y => (∑ j ∈ Finset.range (m + 1), (pieceJets 0 f G y j) ^ 2) *
        Real.exp (2 * δ * (CylinderRegion.positive 0).distance y)) =
      (fun y => ∑ j ∈ Finset.range (m + 1), (pieceJets 0 f G y j) ^ 2 *
        Real.exp (2 * δ * (CylinderRegion.positive 0).distance y)) := by
    funext y; rw [Finset.sum_mul]
  rw [heq_tot, integral_finset_sum _ fun j hj => (hterm_j j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).1]
  calc ∑ j ∈ Finset.range (m + 1), ∫ y in (CylinderRegion.positive 1).period,
          (pieceJets 0 f G y j) ^ 2 * Real.exp (2 * δ * (CylinderRegion.positive 0).distance y)
      ≤ ∑ j ∈ Finset.range (m + 1), (2 : ℝ) ^ j * (Real.exp (2 * δ) * (m + 1 : ℝ) * B) *
          (endSobolevNormVec (CylinderRegion.positive 1) m wf) ^ 2 :=
        Finset.sum_le_sum fun j hj => (hterm_j j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).2
    _ = (∑ j ∈ Finset.range (m + 1), (2 : ℝ) ^ j) * (Real.exp (2 * δ) * (m + 1 : ℝ) * B) *
          (endSobolevNormVec (CylinderRegion.positive 1) m wf) ^ 2 := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]
    _ ≤ C * (endSobolevNormVec (CylinderRegion.positive 1) m wf) ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have hgeom : (∑ j ∈ Finset.range (m + 1), (2 : ℝ) ^ j) = (2 : ℝ) ^ (m + 1) - 1 := by
          have := geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1) (m + 1)
          linarith
        rw [hgeom]
        dsimp only [C]
        have hEBM : 0 ≤ Real.exp (2 * δ) * (m + 1 : ℝ) * B := by positivity
        nlinarith

/-! ### 4. Local `HasSmoothChartInverse` from `ContDiffAt` + bijective `fderiv` -/

theorem hasSmoothChartInverse_of_contDiffAt_bijective {Φ : PlaneCoord → PlaneCoord}
    {x₀ : PlaneCoord} (hΦ : ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ ∞ Φ x)
    (hbij : Function.Bijective (fderiv ℝ Φ x₀)) :
    ∃ U₀ : Set PlaneCoord, IsOpen U₀ ∧ x₀ ∈ U₀ ∧ HasSmoothChartInverse U₀ Φ := by
  let F : PlaneCoord → ℂ := fun x => planeToC (Φ x)
  have hF : ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ ∞ F x :=
    hΦ.mono fun x hx => planeToC.contDiff.contDiffAt.comp x hx
  have hF_bij : Function.Bijective (fderiv ℝ F x₀) := by
    have hfd : fderiv ℝ F x₀ = planeToC.toContinuousLinearMap.comp (fderiv ℝ Φ x₀) := by
      have h1 : HasFDerivAt Φ (fderiv ℝ Φ x₀) x₀ :=
        (hΦ.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
      exact (planeToC.toContinuousLinearMap.hasFDerivAt.comp x₀ h1).fderiv
    rw [hfd]
    exact planeToC.bijective.comp hbij
  obtain ⟨e, hx₀e, he_eq, he_symm⟩ := local_diffeo_plane_complex hF hF_bij
  let e' : PartialHomeomorph PlaneCoord PlaneCoord :=
    e.transHomeomorph planeToC.symm.toHomeomorph
  have hx₀e' : x₀ ∈ e'.source := by simpa [e'] using hx₀e
  have he'_inv : ContDiffOn ℝ ∞ e'.symm e'.target := by
    have hsymm_eq : (e'.symm : PlaneCoord → PlaneCoord) = fun z => e.symm (planeToC z) := by
      funext z; rfl
    rw [hsymm_eq]
    refine he_symm.comp planeToC.contDiff.contDiffOn ?_
    intro z hz
    simpa [e'] using hz
  have hinv := hasSmoothChartInverse_of_partialHomeomorph e' e'.open_source subset_rfl he'_inv
  refine ⟨e'.source, e'.open_source, hx₀e', ?_⟩
  rcases hinv with ⟨hopen_img, g, hg_smooth, hleft⟩
  have he'_eq : Set.EqOn e' Φ e'.source := by
    intro x hx
    change planeToC.symm (e x) = Φ x
    rw [he_eq x (by simpa [e'] using hx)]
    exact planeToC.symm_apply_apply (Φ x)
  have himg_eq : Φ '' e'.source = e' '' e'.source :=
    Set.image_congr fun x hx => (he'_eq hx).symm
  refine ⟨himg_eq ▸ hopen_img, g, himg_eq ▸ hg_smooth, fun x hx => ?_⟩
  rw [← he'_eq hx]
  exact hleft hx

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.TgtNorm.Lower
