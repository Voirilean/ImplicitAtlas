import Mathlib
import ImplicitAtlas.Specs.Full.EL.WeakDerivatives

/-!
# Classical word derivatives and iterated Riesz kernels on a ball (card PRA01-LC-RK)

Tool lemmas for the local Sobolev embedding (Pardon v6, (B.1.7), (C.1.10), §C.4): the classical
derivative along a word of directions, its relation with `iteratedFDeriv`, and the uniform bound
on a ball of the `m`-fold iterated kernel `‖z‖⁻¹` applied to an `L^p` function when `m p > 2`.
-/

noncomputable section

namespace ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.RieszKernel

open MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

/-! ### Classical word derivatives -/

/-- The classical derivative along a word of directions; as for `chartWeakDerivWord`, the last
letter acts first. -/
def chartWordDeriv : List PlaneCoord → (PlaneCoord → ℝ) → PlaneCoord → ℝ
  | [], f => f
  | v :: w, f => fun x => fderiv ℝ (chartWordDeriv w f) x v

/-- The word derivative along `List.ofFn m` is the iterated derivative evaluated at `m`. -/
theorem chartWordDeriv_ofFn (f : PlaneCoord → ℝ) (hf : ∀ m : ℕ, ContDiff ℝ m f) :
    ∀ (n : ℕ) (m : Fin n → PlaneCoord) (x : PlaneCoord),
      chartWordDeriv (List.ofFn m) f x = iteratedFDeriv ℝ n f x m
  | 0, m, x => by simp [chartWordDeriv]
  | n + 1, m, x => by
      have h : chartWordDeriv (List.ofFn fun i => m i.succ) f
          = fun y => iteratedFDeriv ℝ n f y (fun i => m i.succ) :=
        funext fun y => chartWordDeriv_ofFn f hf n _ y
      have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ n f) x :=
        ((hf (n + 1)).differentiable_iteratedFDeriv (m := n)
          (by exact_mod_cast Nat.lt_succ_self n)).differentiableAt
      rw [List.ofFn_succ, iteratedFDeriv_succ_apply_left]
      show fderiv ℝ (chartWordDeriv (List.ofFn fun i => m i.succ) f) x (m 0) = _
      rw [h, fderiv_continuousMultilinear_apply_const_apply hd]
      rfl

theorem chartWordDeriv_eq_iteratedFDeriv (w : List PlaneCoord) (f : PlaneCoord → ℝ)
    (hf : ∀ m : ℕ, ContDiff ℝ m f) (x : PlaneCoord) :
    chartWordDeriv w f x = iteratedFDeriv ℝ w.length f x (fun i => w.get i) := by
  have := chartWordDeriv_ofFn f hf w.length w.get x
  rwa [List.ofFn_get] at this

private theorem abs_coord_le (v : PlaneCoord) (k : Fin 2) : |v k| ≤ ‖v‖ := by
  rw [EuclideanSpace.norm_eq]
  refine Real.le_sqrt_of_sq_le ?_
  have := Finset.single_le_sum (s := Finset.univ) (f := fun i : Fin 2 => ‖v i‖ ^ 2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ k)
  simpa only [Real.norm_eq_abs] using this

theorem norm_iteratedFDeriv_le (j : ℕ) (u : PlaneCoord → ℝ) (hu : ∀ m : ℕ, ContDiff ℝ m u)
    (x : PlaneCoord) :
    ‖iteratedFDeriv ℝ j u x‖ ≤
      (2 : ℝ) ^ j * ∑ v : Fin j → Fin 2,
        |chartWordDeriv (List.ofFn fun i => planeDir (v i)) u x| := by
  set S := ∑ v : Fin j → Fin 2, |chartWordDeriv (List.ofFn fun i => planeDir (v i)) u x| with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine le_trans ?_ (le_mul_of_one_le_left hS0 (one_le_pow₀ one_le_two))
  refine ContinuousMultilinearMap.opNorm_le_bound hS0 fun m => ?_
  have hm : m = fun i => ∑ k : Fin 2, (m i) k • planeDir k := by
    funext i
    have := (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr (m i)
    simpa [planeDir] using this.symm
  have expand : iteratedFDeriv ℝ j u x m = ∑ v : Fin j → Fin 2,
      (∏ i, (m i) (v i)) • iteratedFDeriv ℝ j u x (fun i => planeDir (v i)) := by
    conv_lhs => rw [hm]
    rw [ContinuousMultilinearMap.map_sum]
    exact Finset.sum_congr rfl fun v _ => ContinuousMultilinearMap.map_smul_univ _ _ _
  rw [expand]
  refine le_trans (norm_sum_le _ _) ?_
  rw [hS, Finset.sum_mul]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [norm_smul, ← chartWordDeriv_ofFn u hu, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [Finset.abs_prod]
  exact Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => abs_coord_le (m i) (v i)

/-! ### Iterated Riesz kernels -/

/-- The `m`-fold iterated Riesz integral of `|g|` on the ball `B(z₀, r)`. -/
def rieszKernelIntegral (z₀ : PlaneCoord) (r : ℝ) : ℕ → (PlaneCoord → ℝ) → PlaneCoord → ℝ
  | 0, g, x => |g x|
  | m + 1, g, x => ∫ y in Metric.ball z₀ r, ‖x - y‖⁻¹ * rieszKernelIntegral z₀ r m g y ∂volume

/-- The same iteration with values in `ℝ≥0∞`. -/
def rieszKernelENN (z₀ : PlaneCoord) (r : ℝ) : ℕ → (PlaneCoord → ℝ) → PlaneCoord → ℝ≥0∞
  | 0, g, x => ‖g x‖ₑ
  | m + 1, g, x =>
      ∫⁻ y in Metric.ball z₀ r, ENNReal.ofReal ‖x - y‖⁻¹ * rieszKernelENN z₀ r m g y

theorem rieszKernelIntegral_nonneg (z₀ : PlaneCoord) (r : ℝ) :
    ∀ (m : ℕ) (g : PlaneCoord → ℝ) (x : PlaneCoord), 0 ≤ rieszKernelIntegral z₀ r m g x
  | 0, g, x => abs_nonneg _
  | m + 1, g, x => integral_nonneg fun y =>
      mul_nonneg (inv_nonneg.2 (norm_nonneg _)) (rieszKernelIntegral_nonneg z₀ r m g y)

theorem ofReal_rieszKernelIntegral_le (z₀ : PlaneCoord) (r : ℝ) :
    ∀ (m : ℕ) (g : PlaneCoord → ℝ) (x : PlaneCoord),
      ENNReal.ofReal (rieszKernelIntegral z₀ r m g x) ≤ rieszKernelENN z₀ r m g x
  | 0, g, x => by
      show ENNReal.ofReal |g x| ≤ ‖g x‖ₑ
      rw [← Real.norm_eq_abs, ofReal_norm_eq_enorm]
  | m + 1, g, x => by
      show ENNReal.ofReal (∫ y in ball z₀ r, ‖x - y‖⁻¹ * rieszKernelIntegral z₀ r m g y)
        ≤ ∫⁻ y in ball z₀ r, ENNReal.ofReal ‖x - y‖⁻¹ * rieszKernelENN z₀ r m g y
      have hnn : ∀ y, 0 ≤ ‖x - y‖⁻¹ * rieszKernelIntegral z₀ r m g y := fun y =>
        mul_nonneg (inv_nonneg.2 (norm_nonneg _)) (rieszKernelIntegral_nonneg z₀ r m g y)
      by_cases hi : Integrable (fun y => ‖x - y‖⁻¹ * rieszKernelIntegral z₀ r m g y)
          (volume.restrict (ball z₀ r))
      · rw [ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hnn)]
        refine lintegral_mono fun y => ?_
        rw [ENNReal.ofReal_mul (inv_nonneg.2 (norm_nonneg _))]
        exact mul_le_mul_left' (ofReal_rieszKernelIntegral_le z₀ r m g y) _
      · rw [integral_undef hi]
        simp

/-- Local integrability of `‖w‖ ^ (-s)` in the plane for `0 < s < 2`. -/
private theorem singular_lt_top {s R : ℝ} (hs0 : 0 < s) (hs2 : s < 2) :
    ∫⁻ w in closedBall (0 : PlaneCoord) R, ENNReal.ofReal (‖w‖ ^ (-s)) < ∞ := by
  rw [lintegral_eq_lintegral_meas_lt (volume.restrict (closedBall (0 : PlaneCoord) R))
    (Filter.Eventually.of_forall fun w => Real.rpow_nonneg (norm_nonneg w) _)
    (measurable_norm.pow_const (-s)).aemeasurable]
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
  refine lt_of_le_of_lt (lintegral_union_le _ _ _) (ENNReal.add_lt_top.2 ⟨?_, ?_⟩)
  · refine lt_of_le_of_lt (lintegral_mono fun t => show
      (volume.restrict (closedBall (0 : PlaneCoord) R)) {w | t < ‖w‖ ^ (-s)}
        ≤ volume (closedBall (0 : PlaneCoord) R) from ?_) ?_
    · exact le_trans (measure_mono (subset_univ _)) (by rw [Measure.restrict_apply_univ])
    · rw [setLIntegral_const]
      refine ENNReal.mul_lt_top measure_closedBall_lt_top ?_
      rw [Real.volume_Ioc]
      exact ENNReal.ofReal_lt_top
  · have hb : ∀ t ∈ Ioi (1 : ℝ),
        (volume.restrict (closedBall (0 : PlaneCoord) R)) {w | t < ‖w‖ ^ (-s)}
          ≤ ENNReal.ofReal (t ^ (-(2 / s))) * volume (ball (0 : PlaneCoord) 1) := by
      intro t ht
      have ht0 : 0 < t := lt_trans one_pos ht
      have hsub : {w : PlaneCoord | t < ‖w‖ ^ (-s)} ⊆ closedBall 0 (t ^ (-(1 / s))) := by
        intro w hw
        rw [mem_closedBall_zero_iff]
        rcases eq_or_lt_of_le (norm_nonneg w) with h0 | h0
        · rw [← h0]
          exact Real.rpow_nonneg ht0.le _
        · have := Real.rpow_lt_rpow_of_neg ht0 hw
            (show -(1 / s) < 0 by rw [neg_lt_zero]; positivity)
          rw [← Real.rpow_mul (norm_nonneg w), show -s * -(1 / s) = 1 by field_simp,
            Real.rpow_one] at this
          exact this.le
      refine le_trans (Measure.restrict_apply_le _ _) (le_trans (measure_mono hsub) ?_)
      rw [Measure.addHaar_closedBall volume _ (Real.rpow_nonneg ht0.le _),
        finrank_euclideanSpace_fin, ← Real.rpow_natCast, ← Real.rpow_mul ht0.le]
      apply le_of_eq
      congr 3
      push_cast
      ring
    refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioi hb) ?_
    rw [lintegral_mul_const' _ _ measure_ball_lt_top.ne]
    refine ENNReal.mul_lt_top ?_ measure_ball_lt_top
    have hint : IntegrableOn (fun t : ℝ => t ^ (-(2 / s))) (Ioi 1) := by
      refine integrableOn_Ioi_rpow_of_lt ?_ one_pos
      rw [neg_lt_neg_iff, one_lt_div hs0]
      exact hs2
    exact hint.setLIntegral_lt_top

private theorem measurable_dist_rpow (x : PlaneCoord) (s : ℝ) :
    Measurable fun y : PlaneCoord => ENNReal.ofReal (‖x - y‖ ^ (-s)) :=
  (((measurable_const.sub measurable_id).norm).pow_const (-s)).ennreal_ofReal

private theorem shift_le (z₀ : PlaneCoord) {r : ℝ} {x : PlaneCoord} (hx : x ∈ closedBall z₀ r)
    (s : ℝ) :
    ∫⁻ y in ball z₀ r, ENNReal.ofReal (‖x - y‖ ^ (-s)) ≤
      ∫⁻ w in closedBall (0 : PlaneCoord) (2 * r), ENNReal.ofReal (‖w‖ ^ (-s)) := by
  have hsub : ball z₀ r ⊆ closedBall x (2 * r) := by
    intro y hy
    rw [mem_closedBall]
    have h1 := dist_triangle y z₀ x
    rw [mem_ball] at hy
    rw [mem_closedBall, dist_comm] at hx
    linarith
  refine le_trans (lintegral_mono_set hsub) (le_of_eq ?_)
  rw [← lintegral_indicator measurableSet_closedBall,
    ← lintegral_indicator measurableSet_closedBall]
  have hmp := Measure.measurePreserving_sub_left (volume : Measure PlaneCoord) x
  have hm : Measurable ((closedBall (0 : PlaneCoord) (2 * r)).indicator
      (fun w => ENNReal.ofReal (‖w‖ ^ (-s)))) :=
    ((measurable_norm.pow_const (-s)).ennreal_ofReal).indicator measurableSet_closedBall
  rw [← hmp.lintegral_comp hm]
  refine lintegral_congr fun y => ?_
  have hiff : y ∈ closedBall x (2 * r) ↔ x - y ∈ closedBall (0 : PlaneCoord) (2 * r) := by
    rw [mem_closedBall, mem_closedBall_zero_iff, dist_comm, dist_eq_norm]
  by_cases h : y ∈ closedBall x (2 * r)
  · rw [indicator_of_mem h, indicator_of_mem (hiff.1 h)]
  · rw [indicator_of_not_mem h, indicator_of_not_mem (mt hiff.2 h)]

private theorem holder_bound (z₀ : PlaneCoord) {r : ℝ} {p q : ℝ} (hpq : p.IsConjExponent q)
    {a : ℝ} {g : PlaneCoord → ℝ}
    (hg : AEMeasurable (fun y => ‖g y‖ₑ) (volume.restrict (ball z₀ r)))
    {x : PlaneCoord} (hx : x ∈ closedBall z₀ r) :
    ∫⁻ y in ball z₀ r, ENNReal.ofReal (‖x - y‖ ^ (-a)) * ‖g y‖ₑ ≤
      (∫⁻ w in closedBall (0 : PlaneCoord) (2 * r), ENNReal.ofReal (‖w‖ ^ (-(a * q)))) ^ (1 / q) *
        (∫⁻ y in ball z₀ r, ‖g y‖ₑ ^ p) ^ (1 / p) := by
  have hq0 : 0 < q := hpq.symm.pos
  refine le_trans (ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (ball z₀ r)) hpq.symm
    (measurable_dist_rpow x a).aemeasurable hg) (mul_le_mul_right' ?_ _)
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  refine le_trans (le_of_eq (lintegral_congr fun y => ?_)) (shift_le z₀ hx (a * q))
  rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hq0.le,
    ← Real.rpow_mul (norm_nonneg _), neg_mul]

private theorem kernel_pair {A B d ε : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hd : 0 < d)
    (hAB : d ≤ A + B) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    A⁻¹ * B⁻¹ ≤ (d / 2) ^ (-ε) * (A ^ (-(2 - ε)) + B ^ (-(2 - ε))) := by
  have key : ∀ A B : ℝ, 0 < A → A ≤ B → d ≤ A + B →
      A⁻¹ * B⁻¹ ≤ (d / 2) ^ (-ε) * A ^ (-(2 - ε)) := by
    intro A B hA hAB h
    have hB : 0 < B := lt_of_lt_of_le hA hAB
    have h1 : B ^ (-(1 - ε)) ≤ A ^ (-(1 - ε)) :=
      Real.rpow_le_rpow_of_nonpos hA hAB (by linarith)
    have h2 : B ^ (-ε) ≤ (d / 2) ^ (-ε) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
    have hBinv : B⁻¹ = B ^ (-(1 - ε)) * B ^ (-ε) := by
      rw [← Real.rpow_add hB, ← Real.rpow_neg_one]
      congr 1
      ring
    have hAe : A ^ (-(2 - ε)) = A⁻¹ * A ^ (-(1 - ε)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hA]
      congr 1
      ring
    rw [hBinv, hAe]
    calc A⁻¹ * (B ^ (-(1 - ε)) * B ^ (-ε))
        ≤ A⁻¹ * (A ^ (-(1 - ε)) * (d / 2) ^ (-ε)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul h1 h2 (Real.rpow_nonneg hB.le _) (Real.rpow_nonneg hA.le _))
            (inv_nonneg.2 hA.le)
      _ = (d / 2) ^ (-ε) * (A⁻¹ * A ^ (-(1 - ε))) := by ring
  have hd2 : 0 ≤ (d / 2) ^ (-ε) := Real.rpow_nonneg (by linarith) _
  have hpos : 0 ≤ (d / 2) ^ (-ε) * (A ^ (-(2 - ε)) + B ^ (-(2 - ε))) :=
    mul_nonneg hd2 (add_nonneg (Real.rpow_nonneg hA _) (Real.rpow_nonneg hB _))
  rcases eq_or_lt_of_le hA with h | hA'
  · rw [← h, inv_zero, zero_mul]
    rw [← h] at hpos
    exact hpos
  rcases eq_or_lt_of_le hB with h | hB'
  · rw [← h, inv_zero, mul_zero]
    rw [← h] at hpos
    exact hpos
  rcases le_total A B with h | h
  · exact (key A B hA' h hAB).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (Real.rpow_nonneg hB _)) hd2)
  · rw [mul_comm A⁻¹]
    exact (key B A hB' h (by linarith)).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (Real.rpow_nonneg hA _)) hd2)

theorem rieszKernelENN_le (z₀ : PlaneCoord) {r : ℝ} (p : ℝ≥0∞)
    (hp : IsSobolevExponent p) (m : ℕ) (hmp : 2 < (m : ℝ≥0∞) * p) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ g : PlaneCoord → ℝ,
      AEMeasurable (fun y => ‖g y‖ₑ) (volume.restrict (ball z₀ r)) →
      ∀ x ∈ closedBall z₀ r, rieszKernelENN z₀ r m g x ≤
        C * (∫⁻ y in ball z₀ r, ‖g y‖ₑ ^ p.toReal) ^ (1 / p.toReal) := by
  have hpr1 : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp.2.ne).2 hp.1
  set pr := p.toReal with hpr
  set q := pr.conjExponent with hq
  have hpq : pr.IsConjExponent q := Real.IsConjExponent.conjExponent hpr1
  have hq1 : 1 < q := hpq.symm.one_lt
  have hinv : ∀ a b : PlaneCoord, ‖a - b‖⁻¹ = ‖a - b‖ ^ (-(1 : ℝ)) := fun a b =>
    (Real.rpow_neg_one _).symm
  set I : ℝ → ℝ≥0∞ := fun s =>
    ∫⁻ w in closedBall (0 : PlaneCoord) (2 * r), ENNReal.ofReal (‖w‖ ^ (-s)) with hI
  have hIfin : ∀ s : ℝ, 0 < s → s < 2 → I s < ∞ := fun s h0 h2 => singular_lt_top h0 h2
  have hI1 : I 1 < ∞ := hIfin 1 one_pos one_lt_two
  match m, hmp with
  | 0, hmp => simp at hmp
  | 1, hmp =>
    have h2p : 2 < p := by simpa using hmp
    have h2pr : 2 < pr := by
      have := (ENNReal.toReal_lt_toReal ENNReal.ofNat_ne_top hp.2.ne).2 h2p
      simpa [hpr] using this
    have hq2 : q < 2 := by
      have hqe : q = pr / (pr - 1) := rfl
      rw [hqe, div_lt_iff₀ (by linarith)]
      linarith
    refine ⟨I q ^ (1 / q), ENNReal.rpow_lt_top_of_nonneg (by positivity)
      (hIfin q (by linarith) hq2).ne, fun g hg x hx => ?_⟩
    have h := holder_bound z₀ hpq (a := 1) hg hx
    rw [one_mul] at h
    refine le_trans (le_of_eq ?_) h
    show (∫⁻ y in ball z₀ r, ENNReal.ofReal ‖x - y‖⁻¹ * ‖g y‖ₑ) = _
    simp only [hinv]
  | k + 2, _ =>
    induction k with
    | zero =>
      set ε : ℝ := 1 / q with hε
      have hε0 : 0 < ε := by positivity
      have hε1 : ε < 1 := by
        rw [hε, div_lt_one (by linarith)]
        exact hq1
      have hεq : ε * q = 1 := by
        rw [hε]
        field_simp
      have hIe : I (2 - ε) < ∞ := hIfin _ (by linarith) (by linarith)
      set D : ℝ≥0∞ := ENNReal.ofReal (2 ^ ε) * (I (2 - ε) + I (2 - ε)) with hD
      have hDfin : D < ∞ :=
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.2 ⟨hIe, hIe⟩)
      refine ⟨D * I 1 ^ (1 / q), ENNReal.mul_lt_top hDfin
        (ENNReal.rpow_lt_top_of_nonneg (by positivity) hI1.ne), fun g hg x hx => ?_⟩
      have hK : ∀ z ∈ ball z₀ r, z ≠ x →
          ∫⁻ y in ball z₀ r, ENNReal.ofReal ‖x - y‖⁻¹ * ENNReal.ofReal ‖y - z‖⁻¹ ≤
            D * ENNReal.ofReal (‖x - z‖ ^ (-ε)) := by
        intro z hz hzx
        have hd : 0 < ‖x - z‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hzx))
        have hpt : ∀ y : PlaneCoord,
            ENNReal.ofReal ‖x - y‖⁻¹ * ENNReal.ofReal ‖y - z‖⁻¹ ≤
              ENNReal.ofReal ((‖x - z‖ / 2) ^ (-ε)) *
                (ENNReal.ofReal (‖x - y‖ ^ (-(2 - ε))) +
                  ENNReal.ofReal (‖z - y‖ ^ (-(2 - ε)))) := by
          intro y
          rw [← ENNReal.ofReal_mul (inv_nonneg.2 (norm_nonneg _)),
            ← ENNReal.ofReal_add (Real.rpow_nonneg (norm_nonneg _) _)
              (Real.rpow_nonneg (norm_nonneg _) _),
            ← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _), norm_sub_rev z y]
          exact ENNReal.ofReal_le_ofReal (kernel_pair (norm_nonneg _) (norm_nonneg _) hd
            (norm_sub_le_norm_sub_add_norm_sub x y z) hε0.le hε1.le)
        have hsplit : (‖x - z‖ / 2) ^ (-ε) = 2 ^ ε * ‖x - z‖ ^ (-ε) := by
          rw [Real.div_rpow (norm_nonneg _) zero_le_two, Real.rpow_neg zero_le_two,
            div_inv_eq_mul, mul_comm]
        refine le_trans (lintegral_mono hpt) ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_add_left (measurable_dist_rpow x (2 - ε)), hsplit,
          ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _), hD]
        calc ENNReal.ofReal (2 ^ ε) * ENNReal.ofReal (‖x - z‖ ^ (-ε)) *
              ((∫⁻ y in ball z₀ r, ENNReal.ofReal (‖x - y‖ ^ (-(2 - ε)))) +
                ∫⁻ y in ball z₀ r, ENNReal.ofReal (‖z - y‖ ^ (-(2 - ε))))
            ≤ ENNReal.ofReal (2 ^ ε) * ENNReal.ofReal (‖x - z‖ ^ (-ε)) *
                (I (2 - ε) + I (2 - ε)) :=
              mul_le_mul_left' (add_le_add (shift_le z₀ hx _)
                (shift_le z₀ (ball_subset_closedBall hz) _)) _
          _ = ENNReal.ofReal (2 ^ ε) * (I (2 - ε) + I (2 - ε)) *
                ENNReal.ofReal (‖x - z‖ ^ (-ε)) := by ring
      have hm1 : Measurable fun w : PlaneCoord × PlaneCoord =>
          ENNReal.ofReal ‖x - w.1‖⁻¹ * ENNReal.ofReal ‖w.1 - w.2‖⁻¹ :=
        (((measurable_const.sub measurable_fst).norm.inv).ennreal_ofReal).mul
          (((measurable_fst.sub measurable_snd).norm.inv).ennreal_ofReal)
      have hunc : AEMeasurable (Function.uncurry fun y z : PlaneCoord =>
            ENNReal.ofReal ‖x - y‖⁻¹ * ENNReal.ofReal ‖y - z‖⁻¹ * ‖g z‖ₑ)
          ((volume.restrict (ball z₀ r)).prod (volume.restrict (ball z₀ r))) :=
        hm1.aemeasurable.mul (hg.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
      show (∫⁻ y in ball z₀ r, ENNReal.ofReal ‖x - y‖⁻¹ *
          ∫⁻ z in ball z₀ r, ENNReal.ofReal ‖y - z‖⁻¹ * ‖g z‖ₑ) ≤ _
      have hswap : (∫⁻ y in ball z₀ r, ENNReal.ofReal ‖x - y‖⁻¹ *
            ∫⁻ z in ball z₀ r, ENNReal.ofReal ‖y - z‖⁻¹ * ‖g z‖ₑ)
          = ∫⁻ z in ball z₀ r, (∫⁻ y in ball z₀ r,
              ENNReal.ofReal ‖x - y‖⁻¹ * ENNReal.ofReal ‖y - z‖⁻¹) * ‖g z‖ₑ := by
        calc _ = ∫⁻ y in ball z₀ r, ∫⁻ z in ball z₀ r,
              ENNReal.ofReal ‖x - y‖⁻¹ * ENNReal.ofReal ‖y - z‖⁻¹ * ‖g z‖ₑ := by
              refine lintegral_congr fun y => ?_
              rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
              simp only [mul_assoc]
          _ = ∫⁻ z in ball z₀ r, ∫⁻ y in ball z₀ r,
              ENNReal.ofReal ‖x - y‖⁻¹ * ENNReal.ofReal ‖y - z‖⁻¹ * ‖g z‖ₑ :=
              lintegral_lintegral_swap hunc
          _ = _ := lintegral_congr fun z => lintegral_mul_const' _ _ enorm_ne_top
      rw [hswap]
      have hae : ∀ᵐ z ∂(volume.restrict (ball z₀ r)),
          (∫⁻ y in ball z₀ r, ENNReal.ofReal ‖x - y‖⁻¹ * ENNReal.ofReal ‖y - z‖⁻¹) * ‖g z‖ₑ
            ≤ D * (ENNReal.ofReal (‖x - z‖ ^ (-ε)) * ‖g z‖ₑ) := by
        filter_upwards [ae_restrict_mem measurableSet_ball,
          ae_restrict_of_ae (show ∀ᵐ z ∂(volume : Measure PlaneCoord), z ≠ x from
            ae_iff.2 (by simp))] with z hz hzx
        rw [← mul_assoc]
        exact mul_le_mul_right' (hK z hz hzx) _
      refine le_trans (lintegral_mono_ae hae) ?_
      rw [lintegral_const_mul' _ _ hDfin.ne]
      have h := holder_bound z₀ hpq (a := ε) hg hx
      rw [hεq] at h
      exact le_trans (mul_le_mul_left' h D) (le_of_eq (mul_assoc _ _ _).symm)
    | succ k ih =>
      have h2 : (2 : ℝ≥0∞) < ((k + 2 : ℕ) : ℝ≥0∞) * p := by
        have h1 : (2 : ℝ≥0∞) * 1 < 2 * p :=
          ENNReal.mul_lt_mul_left' two_ne_zero ENNReal.ofNat_ne_top hp.1
        rw [mul_one] at h1
        have h3 : (2 : ℝ≥0∞) * p ≤ ((k + 2 : ℕ) : ℝ≥0∞) * p :=
          mul_le_mul_right' (by exact_mod_cast Nat.le_add_left 2 k) p
        exact lt_of_le_of_lt (le_refl _) (lt_of_lt_of_le h1 h3)
      obtain ⟨C, hC, hb⟩ := ih h2
      refine ⟨I 1 * C, ENNReal.mul_lt_top hI1 hC, fun g hg x hx => ?_⟩
      show (∫⁻ y in ball z₀ r, ENNReal.ofReal ‖x - y‖⁻¹ * rieszKernelENN z₀ r (k + 2) g y) ≤ _
      have hkm : Measurable fun y : PlaneCoord => ENNReal.ofReal ‖x - y‖⁻¹ :=
        ((measurable_const.sub measurable_id).norm.inv).ennreal_ofReal
      refine le_trans (lintegral_mono_ae (g := fun y => ENNReal.ofReal ‖x - y‖⁻¹ *
        (C * (∫⁻ y in ball z₀ r, ‖g y‖ₑ ^ pr) ^ (1 / pr))) ?_) ?_
      · filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
        exact mul_le_mul_left' (hb g hg y (ball_subset_closedBall hy)) _
      · rw [lintegral_mul_const'' _ hkm.aemeasurable, mul_assoc]
        refine mul_le_mul_right' ?_ _
        simp only [hinv]
        exact shift_le z₀ hx 1

theorem rieszKernelIntegral_le (z₀ : PlaneCoord) (r : ℝ) (hr : 0 < r) (p : ℝ≥0∞)
    (hp : IsSobolevExponent p) (m : ℕ) (hmp : 2 < (m : ℝ≥0∞) * p) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : PlaneCoord → ℝ, Memℒp g p (volume.restrict (Metric.ball z₀ r)) →
      ∀ x ∈ closure (Metric.ball z₀ r),
        rieszKernelIntegral z₀ r m g x ≤
          C * (eLpNorm g p (volume.restrict (Metric.ball z₀ r))).toReal := by
  obtain ⟨C, hC, hb⟩ := rieszKernelENN_le z₀ (r := r) p hp m hmp
  refine ⟨C.toReal + 1, by positivity, fun g hg x hx => ?_⟩
  have hx' : x ∈ closedBall z₀ r := closure_ball_subset_closedBall hx
  have hp0 : p ≠ 0 := (lt_trans one_pos hp.1).ne'
  have h1 := (ofReal_rieszKernelIntegral_le z₀ r m g x).trans (hb g hg.1.enorm x hx')
  rw [← eLpNorm_eq_lintegral_rpow_enorm hp0 hp.2.ne] at h1
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top hC.ne hg.2.ne) h1
  rw [ENNReal.toReal_ofReal (rieszKernelIntegral_nonneg _ _ _ _ _), ENNReal.toReal_mul] at h2
  exact h2.trans (mul_le_mul_of_nonneg_right (by linarith) ENNReal.toReal_nonneg)

end ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.RieszKernel
