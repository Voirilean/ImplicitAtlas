import Mathlib
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.SrcNorm.Lower.EndWeightBase

/-!
# Exponential-Weight Leibniz Bridge on the Positive End Tail `y 1 ≥ 1`

Proves `endTail_weightedIntegral_bound`: on `(EndDirection.positive.region 1).period`, the
weighted `W^{k,2}` integral of `pieceJets v f J` is bounded by
`C(k, δ) * (endSobolevNormVec (.positive.region 1) k g) ^ 2` where
`g y = exp (δ * (y 1 - 1)) • (f y - v)`.
-/

noncomputable section
open scoped Manifold ContDiff Topology BigOperators ENNReal
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded
open MeasureTheory Set Filter

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.SrcNorm.Lower

set_option maxHeartbeats 1600000
set_option maxRecDepth 3000

theorem endTail_weightedIntegral_bound {ι : Type} [Fintype ι] [DecidableEq ι]
    {k : ℕ} (hk : 1 ≤ k) (δ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (v : ι → ℝ) (f : PlaneCoord → ι → ℝ) (J : List (Fin 2) → PlaneCoord → ι → ℝ),
        HasCovJet (EndDirection.positive.region 1).strip 0 k f J →
        IntegrableOn
          (fun y => (∑ l ∈ Finset.range (k + 1), (pieceJets v f J y l) ^ 2) *
            Real.exp (2 * δ * y 1))
          (EndDirection.positive.region 1).period volume →
        ∫ y in (EndDirection.positive.region 1).period,
          (∑ l ∈ Finset.range (k + 1), (pieceJets v f J y l) ^ 2) *
            Real.exp (2 * δ * y 1) ≤
          C * (endSobolevNormVec (EndDirection.positive.region 1) k
            (fun y => Real.exp (δ * (y 1 - 1)) • (f y - v))) ^ 2 := by
  let r₁ := EndDirection.positive.region 1
  let B : ℝ := (max 1 |δ|) ^ k
  have hB_nn : 0 ≤ B := pow_nonneg (le_trans zero_le_one (le_max_left 1 |δ|)) k
  let C : ℝ := Real.exp (2 * δ) * ((2 : ℝ) ^ (k + 1)) * ((2 : ℝ) ^ k) ^ 2 * B ^ 2
  refine ⟨C, by positivity, fun v f J hJ hW_fin => ?_⟩
  let g : PlaneCoord → ι → ℝ := fun y => Real.exp (δ * (y 1 - 1)) • (f y - v)
  have hJ' : HasCovJet r₁.strip 0 k (fun y => f y - v) (subConstJet v f J) :=
    hasCovJet_sub_const r₁.isOpen_strip v hJ
  have hHg_raw := hasCovJet_mat_mul_smooth r₁.isOpen_strip (expDiagMat_contDiffOn δ r₁.strip) hJ'
  have hg_eq : (fun x i => ∑ j : ι, expDiagMat δ x i j * (f x - v) j) = g := by
    funext x i; simp [expDiagMat, g]
  rw [hg_eq] at hHg_raw
  let H := leibnizJet (expDiagMat δ) (subConstJet v f J)
  let G : ι → ℕ × ℕ → PlaneCoord → ℝ := fun m ab y => H (canonicalWord ab) y m
  have hG_end : ∀ m : ι, HasEndWeakJet r₁ k (fun y => g y m) (G m) := by
    intro m ab hab
    have hlen : (canonicalWord ab).length ≤ k := by
      simpa [canonicalWord] using (Finset.mem_filter.mp hab).2
    refine ⟨?_, ?_⟩
    · simpa [G, chartWeakDerivMulti, chartDirectionWord, canonicalWord] using
        component (hHg_raw _ hlen) m
    · have hpt : ∀ y : PlaneCoord, (H (canonicalWord ab) y m) ^ 2 ≤
          (((2 : ℝ) ^ k) ^ 2 * B ^ 2 * Real.exp (-2 * δ)) *
            ((∑ l ∈ Finset.range (k + 1), (pieceJets v f J y l) ^ 2) *
              Real.exp (2 * δ * y 1)) := by
        intro y
        dsimp only [H]
        rw [leibnizJet_expDiagMat]
        have h1 := list_sum_sq_le ((leibnizTerms (canonicalWord ab)).map fun p =>
          expCoeff δ p.1 * Real.exp (δ * (y 1 - 1)) * subConstJet v f J p.2 y m)
        rw [List.length_map, leibnizTerms_length, List.map_map] at h1
        have hterm_le : ∀ p ∈ leibnizTerms (canonicalWord ab),
            (expCoeff δ p.1 * Real.exp (δ * (y 1 - 1)) * subConstJet v f J p.2 y m) ^ 2 ≤
              B ^ 2 * Real.exp (-2 * δ) *
                ((∑ l ∈ Finset.range (k + 1), (pieceJets v f J y l) ^ 2) *
                  Real.exp (2 * δ * y 1)) := by
          intro p hp
          have hpl := leibnizTerms_lengths (canonicalWord ab) p hp
          have hc_le : (expCoeff δ p.1) ^ 2 ≤ B ^ 2 := by
            rw [← sq_abs (expCoeff δ p.1)]
            exact pow_le_pow_left₀ (abs_nonneg _) (abs_expCoeff_le δ p.1 (by omega)) 2
          have hj_le : (subConstJet v f J p.2 y m) ^ 2 ≤
              ∑ l ∈ Finset.range (k + 1), (pieceJets v f J y l) ^ 2 :=
            (subConstJet_sq_le_pieceJets v f J p.2 y m).trans
              (Finset.single_le_sum (f := fun l => (pieceJets v f J y l) ^ 2)
                (fun _ _ => sq_nonneg _) (Finset.mem_range.mpr (by omega)))
          have hexp_eq : (Real.exp (δ * (y 1 - 1))) ^ 2 =
              Real.exp (-2 * δ) * Real.exp (2 * δ * y 1) := by
            rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
          have hmul : (expCoeff δ p.1 * Real.exp (δ * (y 1 - 1)) * subConstJet v f J p.2 y m) ^ 2 =
              (expCoeff δ p.1) ^ 2 * (subConstJet v f J p.2 y m) ^ 2 *
                (Real.exp (-2 * δ) * Real.exp (2 * δ * y 1)) := by
            rw [mul_pow, mul_pow, hexp_eq]; ring
          rw [hmul]
          have h12 := mul_le_mul hc_le hj_le (sq_nonneg _) (sq_nonneg B)
          exact mul_le_mul_of_nonneg_right h12 (by positivity) |>.trans_eq (by ring)
        have hsum_le := list_map_sum_le_const (leibnizTerms (canonicalWord ab))
          (fun p => (expCoeff δ p.1 * Real.exp (δ * (y 1 - 1)) * subConstJet v f J p.2 y m) ^ 2) _ hterm_le
        rw [leibnizTerms_length] at hsum_le
        have hpow : ((2 ^ (canonicalWord ab).length : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by
          exact_mod_cast Nat.pow_le_pow_right (by norm_num) hlen
        have hsum_nn := list_map_sum_nonneg (leibnizTerms (canonicalWord ab))
          (fun p => (expCoeff δ p.1 * Real.exp (δ * (y 1 - 1)) * subConstJet v f J p.2 y m) ^ 2)
          fun _ _ => sq_nonneg _
        have hM_nn : 0 ≤ B ^ 2 * Real.exp (-2 * δ) *
            ((∑ l ∈ Finset.range (k + 1), (pieceJets v f J y l) ^ 2) *
              Real.exp (2 * δ * y 1)) :=
          mul_nonneg (by positivity) (mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Real.exp_pos _).le)
        have hsum_le' := hsum_le.trans (mul_le_mul_of_nonneg_right hpow hM_nn)
        have hstep := h1.trans (mul_le_mul hpow hsum_le' hsum_nn (by positivity))
        linarith
      have hint_dom := hW_fin.const_mul (((2 : ℝ) ^ k) ^ 2 * B ^ 2 * Real.exp (-2 * δ))
      have hlint_le : ∫⁻ y in r₁.period, (‖G m ab y‖₊ : ℝ≥0∞) ^ (2 : ℝ) ≤
          ∫⁻ y in r₁.period, ENNReal.ofReal
            ((((2 : ℝ) ^ k) ^ 2 * B ^ 2 * Real.exp (-2 * δ)) *
              ((∑ l ∈ Finset.range (k + 1), (pieceJets v f J y l) ^ 2) *
                Real.exp (2 * δ * y 1))) := by
        refine lintegral_mono fun y => ?_
        have h1 : (‖G m ab y‖₊ : ℝ≥0∞) ^ (2 : ℝ) = ENNReal.ofReal ((H (canonicalWord ab) y m) ^ 2) := by
          have : (‖G m ab y‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖G m ab y‖ := by
            rw [ENNReal.ofReal_eq_coe_nnreal (norm_nonneg _)]; rfl
          rw [this, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
            Real.rpow_two, Real.norm_eq_abs, sq_abs]
        rw [h1]; exact ENNReal.ofReal_le_ofReal (hpt y)
      exact lt_of_le_of_lt hlint_le ((hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y =>
        mul_nonneg (by positivity)
          (mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Real.exp_pos _).le))).mp hint_dom.2)
  have hG_lp : ∀ m : ι, ∀ ab ∈ chartMultiIndices k,
      Memℒp (G m ab) 2 (volume.restrict r₁.period) :=
    fun m ab hab => endJet_memLp hk (hG_end m) hab
  have hG_sq_le : ∀ m : ι, ∀ ab ∈ chartMultiIndices k,
      ∫ y in r₁.period, (G m ab y) ^ 2 ≤ (endSobolevNorm r₁ k (fun y => g y m)) ^ 2 := by
    intro m ab hab
    rw [integral_sq_eq_eLpNorm_sq (hG_lp m ab hab)]
    have hsq_eq : (endSobolevNorm r₁ k (fun y => g y m)) ^ 2 =
        ∑ ab' ∈ chartMultiIndices k,
          (eLpNorm (G m ab') 2 (volume.restrict r₁.period)).toReal ^ 2 := by
      rw [endNorm_formula hk (hG_end m)]
      have hnn : 0 ≤ ∑ ab' ∈ chartMultiIndices k,
          (eLpNorm (G m ab') 2 (volume.restrict r₁.period)).toReal ^ (2 : ℝ) :=
        Finset.sum_nonneg fun _ _ => Real.rpow_nonneg ENNReal.toReal_nonneg _
      rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hnn]
      exact Finset.sum_congr rfl fun _ _ => Real.rpow_two _
    rw [hsq_eq]
    exact Finset.single_le_sum
      (f := fun ab' => (eLpNorm (G m ab') 2 (volume.restrict r₁.period)).toReal ^ 2)
      (fun _ _ => sq_nonneg _) hab
  have hG_open : ∀ m : ι, HasChartWeakJet endOpenPeriod k 2 (fun y => g y m) (G m) := fun m ab hab =>
    ⟨chartWeakDerivWord_mono r₁.isOpen_strip endOpenPeriod_subset_strip _ _ _ (hG_end m ab hab).1,
      restrict_endPeriod_eq ▸ hG_lp m ab hab⟩
  have hH_ae_G : ∀ w : List (Fin 2), w.length ≤ k →
      H w =ᵐ[volume.restrict r₁.period] (fun y m => G m (degree w) y) := fun w hw => by
    rw [restrict_endPeriod_eq]
    exact wordUnique isOpen_endOpenPeriod w
      (hasCovJet_mono r₁.isOpen_strip endOpenPeriod_subset_strip hHg_raw w hw)
      (orderedJet isOpen_endOpenPeriod hG_open w hw)
  have hRev_raw := hasCovJet_mat_mul_smooth r₁.isOpen_strip (expDiagMat_contDiffOn (-δ) r₁.strip) hHg_raw
  have hrev_eq : (fun x i => ∑ j : ι, expDiagMat (-δ) x i j * g x j) = fun x => f x - v := by
    funext x i
    simp only [expDiagMat, g, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [← mul_assoc, ← Real.exp_add, show -δ * (x 1 - 1) + δ * (x 1 - 1) = 0 by ring,
      Real.exp_zero, one_mul]
  rw [hrev_eq] at hRev_raw
  have hJ'_ae : ∀ w : List (Fin 2), w.length ≤ k →
      subConstJet v f J w =ᵐ[volume.restrict r₁.period] leibnizJet (expDiagMat (-δ)) H w := fun w hw => by
    rw [restrict_endPeriod_eq]
    exact wordUnique isOpen_endOpenPeriod w
      (hasCovJet_mono r₁.isOpen_strip endOpenPeriod_subset_strip hJ' w hw)
      (hasCovJet_mono r₁.isOpen_strip endOpenPeriod_subset_strip hRev_raw w hw)
  have hword_int : ∀ (w : List (Fin 2)) (hw : w.length ≤ k) (m : ι),
      IntegrableOn (fun y => (subConstJet v f J w y m) ^ 2 * Real.exp (2 * δ * (y 1 - 1)))
        r₁.period volume ∧
      ∫ y in r₁.period, (subConstJet v f J w y m) ^ 2 * Real.exp (2 * δ * (y 1 - 1)) ≤
        ((2 : ℝ) ^ k) ^ 2 * B ^ 2 * (endSobolevNorm r₁ k (fun y => g y m)) ^ 2 := by
    intro w hw m
    have hall_H : ∀ᵐ y ∂volume.restrict r₁.period, ∀ p ∈ leibnizTerms w,
        H p.2 y m = G m (degree p.2) y := by
      have hfin : ∀ᵐ y ∂volume.restrict r₁.period,
          ∀ p ∈ ((leibnizTerms w).toFinset : Set (List (Fin 2) × List (Fin 2))),
            H p.2 y m = G m (degree p.2) y := by
        rw [ae_ball_iff (Finset.countable_toSet _)]
        intro p hp
        have hpl := leibnizTerms_lengths w p (List.mem_toFinset.mp hp)
        exact (hH_ae_G p.2 (by omega)).mono fun y hy => congrFun hy m
      exact hfin.mono fun y hy p hp => hy p (List.mem_toFinset.mpr hp)
    have hEq_ae : (fun y => (subConstJet v f J w y m) ^ 2 * Real.exp (2 * δ * (y 1 - 1))) =ᵐ[volume.restrict r₁.period]
        fun y => (((leibnizTerms w).map fun p => expCoeff (-δ) p.1 * G m (degree p.2) y).sum) ^ 2 := by
      filter_upwards [hJ'_ae w hw, hall_H] with y hyJ hyH
      rw [show (subConstJet v f J w y m) ^ 2 * Real.exp (2 * δ * (y 1 - 1)) =
        (Real.exp (δ * (y 1 - 1)) * subConstJet v f J w y m) ^ 2 by
        rw [mul_pow, ← Real.exp_nat_mul, mul_comm]; congr 1; congr 1; ring]
      congr 1
      rw [congrFun hyJ m, leibnizJet_expDiagMat, ← List.sum_map_mul_left]
      congr 1; apply List.map_congr_left; intro p hp
      rw [hyH p hp]
      have hre : Real.exp (δ * (y 1 - 1)) * (expCoeff (-δ) p.1 * Real.exp (-δ * (y 1 - 1)) *
          G m (degree p.2) y) =
          (Real.exp (δ * (y 1 - 1)) * Real.exp (-δ * (y 1 - 1))) *
            (expCoeff (-δ) p.1 * G m (degree p.2) y) := by ring
      rw [hre, ← Real.exp_add, show δ * (y 1 - 1) + -δ * (y 1 - 1) = 0 by ring, Real.exp_zero, one_mul]
    have hpt : ∀ y : PlaneCoord,
        (((leibnizTerms w).map fun p => expCoeff (-δ) p.1 * G m (degree p.2) y).sum) ^ 2 ≤
          ((2 : ℝ) ^ k) * B ^ 2 *
            ((leibnizTerms w).map fun p => (G m (degree p.2) y) ^ 2).sum := by
      intro y
      have h1 := list_sum_sq_le ((leibnizTerms w).map fun p => expCoeff (-δ) p.1 * G m (degree p.2) y)
      rw [List.length_map, leibnizTerms_length, List.map_map] at h1
      have hpow : ((2 ^ w.length : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by
        exact_mod_cast Nat.pow_le_pow_right (by norm_num) hw
      have hterm_le : ((leibnizTerms w).map fun p =>
          (expCoeff (-δ) p.1 * G m (degree p.2) y) ^ 2).sum ≤
          B ^ 2 * ((leibnizTerms w).map fun p => (G m (degree p.2) y) ^ 2).sum := by
        rw [← List.sum_map_mul_left]
        refine list_map_sum_mono _ _ _ fun p hp => ?_
        have hpl := leibnizTerms_lengths w p hp
        rw [mul_pow]
        have hc : (expCoeff (-δ) p.1) ^ 2 ≤ B ^ 2 := by
          rw [← sq_abs (expCoeff (-δ) p.1)]
          have hle := abs_expCoeff_le (k := k) (-δ) p.1 (by omega)
          rw [abs_neg] at hle
          exact pow_le_pow_left₀ (abs_nonneg _) hle 2
        exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)
      have hsum_nn := list_map_sum_nonneg (leibnizTerms w)
        (fun p => (expCoeff (-δ) p.1 * G m (degree p.2) y) ^ 2) fun _ _ => sq_nonneg _
      have hstep := h1.trans (mul_le_mul hpow hterm_le hsum_nn (by positivity))
      linarith
    have hint_rhs : IntegrableOn (fun y => ((2 : ℝ) ^ k) * B ^ 2 *
        ((leibnizTerms w).map fun p => (G m (degree p.2) y) ^ 2).sum) r₁.period volume :=
      (list_map_sum_integrable (leibnizTerms w) (fun p y => (G m (degree p.2) y) ^ 2) fun p hp => by
        have hpl := leibnizTerms_lengths w p hp
        exact integrable_sq_of_memℒp (hG_lp m (degree p.2) (degree_mem (by omega)))).const_mul _
    have hint_sq : IntegrableOn (fun y =>
        (((leibnizTerms w).map fun p => expCoeff (-δ) p.1 * G m (degree p.2) y).sum) ^ 2)
        r₁.period volume := by
      have haesm : AEStronglyMeasurable (fun y =>
          ((leibnizTerms w).map fun p => expCoeff (-δ) p.1 * G m (degree p.2) y).sum)
          (volume.restrict r₁.period) := by
        have haux : ∀ (L : List (List (Fin 2) × List (Fin 2))),
            (∀ p ∈ L, p.2.length ≤ k) →
            AEStronglyMeasurable (fun y => (L.map fun p => expCoeff (-δ) p.1 * G m (degree p.2) y).sum)
              (volume.restrict r₁.period) := by
          intro L
          induction L with
          | nil => intro _; exact aestronglyMeasurable_const
          | cons a L ih =>
            intro hL
            simp only [List.map_cons, List.sum_cons]
            exact ((hG_lp m (degree a.2) (degree_mem (hL a (by simp)))).aestronglyMeasurable.const_mul _).add
              (ih fun p hp => hL p (by simp [hp]))
        exact haux (leibnizTerms w) fun p hp => by
          have hpl := leibnizTerms_lengths w p hp; omega
      exact hint_rhs.mono' (haesm.pow 2) (ae_of_all _ fun y => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt y)
    have hint_lhs := hint_sq.congr_fun_ae hEq_ae.symm
    refine ⟨hint_lhs, ?_⟩
    rw [integral_congr_ae hEq_ae]
    have hmono := integral_mono hint_sq hint_rhs hpt
    rw [integral_mul_left] at hmono
    have hlist := list_map_sum_integral_le (leibnizTerms w)
      (fun p y => (G m (degree p.2) y) ^ 2) ((endSobolevNorm r₁ k (fun y => g y m)) ^ 2)
      fun p hp => by
        have hpl := leibnizTerms_lengths w p hp
        exact ⟨integrable_sq_of_memℒp (hG_lp m (degree p.2) (degree_mem (by omega))),
          hG_sq_le m (degree p.2) (degree_mem (by omega))⟩
    rw [leibnizTerms_length] at hlist
    have hpow : ((2 ^ w.length : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) hw
    have hlist' := hlist.trans (mul_le_mul_of_nonneg_right hpow (sq_nonneg _))
    have hmul := mul_le_mul_of_nonneg_left hlist' (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ k) * B ^ 2)
    linarith
  have hlevel : ∀ l ∈ Finset.range (k + 1),
      IntegrableOn (fun y => (pieceJets v f J y l) ^ 2 * Real.exp (2 * δ * (y 1 - 1)))
        r₁.period volume ∧
      ∫ y in r₁.period, (pieceJets v f J y l) ^ 2 * Real.exp (2 * δ * (y 1 - 1)) ≤
        ((2 : ℝ) ^ l) * ((2 : ℝ) ^ k) ^ 2 * B ^ 2 * (endSobolevNormVec r₁ k g) ^ 2 := by
    intro l hl
    have hlk : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have hvec_sq : ∑ m : ι, (endSobolevNorm r₁ k (fun y => g y m)) ^ 2 ≤
        (endSobolevNormVec r₁ k g) ^ 2 :=
      sum_sq_le_sq_sum_nonneg Finset.univ fun m _ => endNorm_nonneg _ _ _
    cases l with
    | zero =>
      have heq : (fun y => (pieceJets v f J y 0) ^ 2 * Real.exp (2 * δ * (y 1 - 1))) =
          fun y => ∑ m : ι, (subConstJet v f J [] y m) ^ 2 * Real.exp (2 * δ * (y 1 - 1)) := by
        funext y
        simp only [pieceJets, subConstJet, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
          frameNormSq, Finset.sum_mul, Pi.sub_apply]
      rw [heq]
      refine ⟨integrable_finset_sum _ fun m _ => (hword_int [] (Nat.zero_le k) m).1, ?_⟩
      rw [integral_finset_sum _ fun m _ => (hword_int [] (Nat.zero_le k) m).1]
      have h1 := Finset.sum_le_sum fun m (_ : m ∈ Finset.univ) => (hword_int [] (Nat.zero_le k) m).2
      rw [← Finset.mul_sum] at h1
      simp only [pow_zero, one_mul]
      exact h1.trans (mul_le_mul_of_nonneg_left hvec_sq (by positivity))
    | succ n =>
      have heq : (fun y => (pieceJets v f J y (n + 1)) ^ 2 * Real.exp (2 * δ * (y 1 - 1))) =
          fun y => ∑ u : Fin (n + 1) → Fin 2, ∑ m : ι,
            (subConstJet v f J (List.ofFn u) y m) ^ 2 * Real.exp (2 * δ * (y 1 - 1)) := by
        funext y
        rw [pieceJets_sq_succ', Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ => ?_
        cases hof : List.ofFn u with
        | nil => have := congrArg List.length hof; simp at this
        | cons d u' => rfl
      rw [heq]
      have hint_u : ∀ u : Fin (n + 1) → Fin 2,
          IntegrableOn (fun y => ∑ m : ι,
            (subConstJet v f J (List.ofFn u) y m) ^ 2 * Real.exp (2 * δ * (y 1 - 1)))
            r₁.period volume := fun u =>
        integrable_finset_sum _ fun m _ => (hword_int (List.ofFn u) (by simpa using hlk) m).1
      refine ⟨integrable_finset_sum _ fun u _ => hint_u u, ?_⟩
      rw [integral_finset_sum _ fun u _ => hint_u u]
      have hle_u : ∀ u : Fin (n + 1) → Fin 2,
          ∫ y in r₁.period, ∑ m : ι,
            (subConstJet v f J (List.ofFn u) y m) ^ 2 * Real.exp (2 * δ * (y 1 - 1)) ≤
            ((2 : ℝ) ^ k) ^ 2 * B ^ 2 * (endSobolevNormVec r₁ k g) ^ 2 := fun u => by
        rw [integral_finset_sum _ fun m _ => (hword_int (List.ofFn u) (by simpa using hlk) m).1]
        have h1 := Finset.sum_le_sum fun m (_ : m ∈ Finset.univ) =>
          (hword_int (List.ofFn u) (by simpa using hlk) m).2
        rw [← Finset.mul_sum] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left hvec_sq (by positivity))
      calc ∑ u : Fin (n + 1) → Fin 2, ∫ y in r₁.period, ∑ m : ι,
              (subConstJet v f J (List.ofFn u) y m) ^ 2 * Real.exp (2 * δ * (y 1 - 1))
          ≤ ∑ _u : Fin (n + 1) → Fin 2,
              ((2 : ℝ) ^ k) ^ 2 * B ^ 2 * (endSobolevNormVec r₁ k g) ^ 2 :=
            Finset.sum_le_sum fun u _ => hle_u u
        _ = ((2 : ℝ) ^ (n + 1)) * (((2 : ℝ) ^ k) ^ 2 * B ^ 2 * (endSobolevNormVec r₁ k g) ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; simp
        _ = ((2 : ℝ) ^ (n + 1)) * ((2 : ℝ) ^ k) ^ 2 * B ^ 2 * (endSobolevNormVec r₁ k g) ^ 2 := by
            ring
  have hshift : (fun y : PlaneCoord =>
      (∑ l ∈ Finset.range (k + 1), (pieceJets v f J y l) ^ 2) * Real.exp (2 * δ * y 1)) =
      fun y => Real.exp (2 * δ) *
        ∑ l ∈ Finset.range (k + 1), (pieceJets v f J y l) ^ 2 * Real.exp (2 * δ * (y 1 - 1)) := by
    funext y
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have : Real.exp (2 * δ) * ((pieceJets v f J y l) ^ 2 * Real.exp (2 * δ * (y 1 - 1))) =
        (pieceJets v f J y l) ^ 2 * (Real.exp (2 * δ) * Real.exp (2 * δ * (y 1 - 1))) := by ring
    rw [this, ← Real.exp_add]; congr 2; ring
  rw [hshift, integral_mul_left, integral_finset_sum _ fun l hl => (hlevel l hl).1]
  have hsum_le := Finset.sum_le_sum fun l hl => (hlevel l hl).2
  have hgeom : ∑ l ∈ Finset.range (k + 1), (2 : ℝ) ^ l ≤ (2 : ℝ) ^ (k + 1) := by
    have := geom_sum_mul (2 : ℝ) (k + 1); linarith
  have h1 : ∑ l ∈ Finset.range (k + 1),
      ((2 : ℝ) ^ l) * ((2 : ℝ) ^ k) ^ 2 * B ^ 2 * (endSobolevNormVec r₁ k g) ^ 2 ≤
      ((2 : ℝ) ^ (k + 1)) * (((2 : ℝ) ^ k) ^ 2 * B ^ 2 * (endSobolevNormVec r₁ k g) ^ 2) := by
    rw [show (∑ l ∈ Finset.range (k + 1),
      ((2 : ℝ) ^ l) * ((2 : ℝ) ^ k) ^ 2 * B ^ 2 * (endSobolevNormVec r₁ k g) ^ 2) =
      (∑ l ∈ Finset.range (k + 1), (2 : ℝ) ^ l) *
        (((2 : ℝ) ^ k) ^ 2 * B ^ 2 * (endSobolevNormVec r₁ k g) ^ 2) by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring]
    exact mul_le_mul_of_nonneg_right hgeom (by positivity)
  have h2 := mul_le_mul_of_nonneg_left (hsum_le.trans h1) (Real.exp_pos (2 * δ)).le
  dsimp only [C]
  linarith

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.SrcNorm.Lower
