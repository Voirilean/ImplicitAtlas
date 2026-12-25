import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Glue
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Frame.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Exp.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp.Basic
import ImplicitAtlas.Impl.Full.EL.FloerCompactify

/-!
Pardon, arXiv:1309.2370, C.1.6 and C.13.2: every Floer orbit has a tube of logarithmic
coordinates, and the weighted tail condition of a locally `W^{k,2}` cylinder does not depend on
the tube or on the admissible cutoff.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap

open MeasureTheory Set Filter ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap
  (word_unique)
open scoped ENNReal ContDiff Topology Manifold

namespace Tube

/-! ### Chart norms and jets -/

theorem coe_sq (r : ℝ) : (‖r‖₊ : ℝ≥0∞) ^ ((2 : ℝ≥0∞).toReal) = ENNReal.ofReal (r ^ 2) := by
  have h2 : (2 : ℝ≥0∞).toReal = ((2 : ℕ) : ℝ) := by norm_num
  have h : (‖r‖₊ : ℝ≥0∞) = ENNReal.ofReal |r| := Real.ennnorm_eq_ofReal_abs r
  rw [h2, ENNReal.rpow_natCast, h, ← ENNReal.ofReal_pow (abs_nonneg r), sq_abs]

theorem jetPow_eq (U : Set PlaneCoord) (k : ℕ) (G : ℕ × ℕ → PlaneCoord → ℝ) :
    chartJetNormPow U k 2 G =
      ∑ ab ∈ chartMultiIndices k, ∫⁻ y in U, ENNReal.ofReal ((G ab y) ^ 2) := by
  unfold chartJetNormPow
  simp only [coe_sq]

theorem enorm_sq (U : Set PlaneCoord) (k : ℕ) (f : PlaneCoord → ℝ) :
    chartSobolevENorm U k 2 f ^ 2 = chartSobolevNormPow U k 2 f := by
  unfold chartSobolevENorm
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [h2, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

theorem enorm_le_jet {U : Set PlaneCoord} {k : ℕ} {f : PlaneCoord → ℝ}
    {G : ℕ × ℕ → PlaneCoord → ℝ} (h : HasChartWeakJet U k 2 f G) :
    chartSobolevENorm U k 2 f ≤ chartJetNormPow U k 2 G ^ (1 / 2 : ℝ) := by
  unfold chartSobolevENorm
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [h2]
  exact ENNReal.rpow_le_rpow (iInf₂_le G h) (by norm_num)

theorem jet_le_enorm {U : Set PlaneCoord} (hU : IsOpen U) {k : ℕ} {f : PlaneCoord → ℝ}
    {H : ℕ × ℕ → PlaneCoord → ℝ}
    (hH : ∀ ab ∈ chartMultiIndices k, chartWeakDerivMulti U ab f (H ab)) :
    chartJetNormPow U k 2 H ≤ chartSobolevENorm U k 2 f ^ 2 := by
  rw [enorm_sq]
  refine le_iInf₂ fun G hG => le_of_eq ?_
  rw [jetPow_eq, jetPow_eq]
  refine Finset.sum_congr rfl fun ab hab => lintegral_congr_ae ?_
  filter_upwards [word_unique hU _ _ _ _ (hH ab hab) (hG ab hab).1] with y hy
  rw [hy]

theorem sq_finite {U : Set PlaneCoord} {g : PlaneCoord → ℝ}
    (h : Memℒp g 2 (volume.restrict U)) : ∫⁻ y in U, ENNReal.ofReal ((g y) ^ 2) < ⊤ := by
  have hi := (memℒp_two_iff_integrable_sq h.1).1 h
  exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun y => sq_nonneg (g y))).1 hi.2

theorem memL2_of_sq {U : Set PlaneCoord} {g : PlaneCoord → ℝ}
    (hm : AEStronglyMeasurable g (volume.restrict U))
    (h : ∫⁻ y in U, ENNReal.ofReal ((g y) ^ 2) < ⊤) : Memℒp g 2 (volume.restrict U) :=
  (memℒp_two_iff_integrable_sq hm).2 ⟨hm.pow 2,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun y => sq_nonneg (g y))).2 h⟩

/-! ### The plane: points, boxes and bands -/

def pt (a b : ℝ) : PlaneCoord := a • planeDir 0 + b • planeDir 1

@[simp] theorem pt_zero (a b : ℝ) : pt a b 0 = a := by simp [pt, planeDir]

@[simp] theorem pt_one (a b : ℝ) : pt a b 1 = b := by simp [pt, planeDir]

theorem add_pt_zero (y : PlaneCoord) (a b : ℝ) : (y + pt a b) 0 = y 0 + a := by
  show y 0 + pt a b 0 = y 0 + a
  rw [pt_zero]

theorem add_pt_one (y : PlaneCoord) (a b : ℝ) : (y + pt a b) 1 = y 1 + b := by
  show y 1 + pt a b 1 = y 1 + b
  rw [pt_one]

theorem cont0 : Continuous fun y : PlaneCoord => y 0 :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous

theorem cont1 : Continuous fun y : PlaneCoord => y 1 :=
  (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous

def box (a b c d : ℝ) : Set PlaneCoord := {y | y 0 ∈ Ioo a b ∧ y 1 ∈ Ioo c d}

theorem isOpen_box (a b c d : ℝ) : IsOpen (box a b c d) :=
  (isOpen_Ioo.preimage cont0).inter (isOpen_Ioo.preimage cont1)

theorem box_relCompact {a b c d a' b' c' d' : ℝ} (h1 : a < a') (h2 : b' < b) (h3 : c < c')
    (h4 : d' < d) : IsChartRelCompact (box a' b' c' d') (box a b c d) := by
  set C : Set PlaneCoord := {y | y 0 ∈ Icc a' b' ∧ y 1 ∈ Icc c' d'} with hC
  have hCc : IsClosed C := (isClosed_Icc.preimage cont0).inter (isClosed_Icc.preimage cont1)
  have hsub : closure (box a' b' c' d') ⊆ C :=
    closure_minimal (fun y hy => ⟨Ioo_subset_Icc_self hy.1, Ioo_subset_Icc_self hy.2⟩) hCc
  have hbdd : Bornology.IsBounded C := by
    refine (Metric.isBounded_closedBall (x := (0 : PlaneCoord))
      (r := (|a'| + |b'|) + (|c'| + |d'|))).subset fun y hy => ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    have h0 : |y 0| ≤ |a'| + |b'| := abs_le.2
      ⟨by linarith [hy.1.1, neg_abs_le a', abs_nonneg b'],
        by linarith [hy.1.2, le_abs_self b', abs_nonneg a']⟩
    have h1' : |y 1| ≤ |c'| + |d'| := abs_le.2
      ⟨by linarith [hy.2.1, neg_abs_le c', abs_nonneg d'],
        by linarith [hy.2.2, le_abs_self d', abs_nonneg c']⟩
    have e : y = pt (y 0) (y 1) := by
      ext i
      fin_cases i <;> simp
    rw [e, pt]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul]
    simpa [planeDir] using add_le_add h0 h1'
  refine ⟨(Metric.isCompact_of_isClosed_isBounded hCc hbdd).of_isClosed_subset isClosed_closure
    hsub, hsub.trans fun y hy => ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  · exact h1.trans_le hy.1.1
  · exact hy.1.2.trans_lt h2
  · exact h3.trans_le hy.2.1
  · exact hy.2.2.trans_lt h4

def band (s t : ℝ) : Set PlaneCoord := {y | 0 ≤ y 0 ∧ y 0 < 1 ∧ s ≤ y 1 ∧ y 1 < t}

theorem band_meas (s t : ℝ) : MeasurableSet (band s t) :=
  (measurableSet_le measurable_const cont0.measurable).inter
    ((measurableSet_lt cont0.measurable measurable_const).inter
      ((measurableSet_le measurable_const cont1.measurable).inter
        (measurableSet_lt cont1.measurable measurable_const)))

/-- The weighted square integrand of the tail condition. -/
def wsq (δ : ℝ) (g : PlaneCoord → ℝ) (y : PlaneCoord) : ℝ≥0∞ :=
  ENNReal.ofReal ((g y) ^ 2 * Real.exp (2 * δ * y 1))

theorem wsq_eq (δ : ℝ) (g : PlaneCoord → ℝ) (y : PlaneCoord) :
    wsq δ g y = ENNReal.ofReal ((g y) ^ 2) * ENNReal.ofReal (Real.exp (2 * δ * y 1)) :=
  ENNReal.ofReal_mul (sq_nonneg _)

theorem sq_le_wsq {δ : ℝ} (hδ : 0 ≤ δ) {s : ℝ} {S : Set PlaneCoord} (hS : MeasurableSet S)
    (hs : ∀ y ∈ S, s ≤ y 1) (g : PlaneCoord → ℝ) :
    ∫⁻ y in S, ENNReal.ofReal ((g y) ^ 2) ≤
      ENNReal.ofReal (Real.exp (-(2 * δ * s))) * ∫⁻ y in S, wsq δ g y := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' hS fun y hy => ?_
  rw [wsq, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : 1 ≤ Real.exp (-(2 * δ * s)) * Real.exp (2 * δ * y 1) := by
    rw [← Real.exp_add]
    exact Real.one_le_exp (by nlinarith [hs y hy])
  calc (g y) ^ 2 = 1 * (g y) ^ 2 := (one_mul _).symm
    _ ≤ (Real.exp (-(2 * δ * s)) * Real.exp (2 * δ * y 1)) * (g y) ^ 2 :=
        mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    _ = _ := by ring

theorem wsq_le_sq {δ : ℝ} (hδ : 0 ≤ δ) {s : ℝ} {S : Set PlaneCoord} (hS : MeasurableSet S)
    (hs : ∀ y ∈ S, y 1 ≤ s) (g : PlaneCoord → ℝ) :
    ∫⁻ y in S, wsq δ g y ≤
      ENNReal.ofReal (Real.exp (2 * δ * s)) * ∫⁻ y in S, ENNReal.ofReal ((g y) ^ 2) := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' hS fun y hy => ?_
  rw [wsq_eq, mul_comm]
  exact mul_le_mul_right' (ENNReal.ofReal_le_ofReal
    (Real.exp_le_exp.2 (by nlinarith [hs y hy]))) _

/-- A periodic weighted integrand has the same integral on every translate of a period. -/
theorem band_shift {δ : ℝ} {g : PlaneCoord → ℝ} (hg : Function.Periodic g (planeDir 0))
    (m : ℤ) (s t : ℝ) :
    ∫⁻ y in {y : PlaneCoord | (m : ℝ) ≤ y 0 ∧ y 0 < (m : ℝ) + 1 ∧ s ≤ y 1 ∧ y 1 < t}, wsq δ g y =
      ∫⁻ y in band s t, wsq δ g y := by
  set c : PlaneCoord := pt (-(m : ℝ)) 0 with hc
  have e : {y : PlaneCoord | (m : ℝ) ≤ y 0 ∧ y 0 < (m : ℝ) + 1 ∧ s ≤ y 1 ∧ y 1 < t} =
      (fun y => y + c) ⁻¹' band s t := by
    ext y
    simp only [band, mem_preimage, mem_setOf_eq, hc, add_pt_zero, add_pt_one, add_zero]
    constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> exact ⟨by linarith, by linarith, h3, h4⟩
  have hw : ∀ y, wsq δ g (y + c) = wsq δ g y := by
    intro y
    have e1 : y + c = y + (-m) • planeDir 0 := by
      simp [hc, pt, Int.cast_smul_eq_zsmul]
    have e2 : g (y + c) = g y := by rw [e1]; exact hg.zsmul (-m) y
    have e3 : (y + c) 1 = y 1 := by rw [hc, add_pt_one, add_zero]
    simp only [wsq, e2, e3]
  have hemb : MeasurableEmbedding (fun y : PlaneCoord => y + c) :=
    (Homeomorph.addRight c).measurableEmbedding
  rw [e, ← (measurePreserving_add_right volume c).setLIntegral_comp_preimage_emb hemb
    (wsq δ g) (band s t)]
  simp only [hw]

theorem box_le_band {δ : ℝ} {g : PlaneCoord → ℝ} (hg : Function.Periodic g (planeDir 0))
    (s t : ℝ) :
    ∫⁻ y in box (-1) 2 s t, wsq δ g y ≤ 3 * ∫⁻ y in band s t, wsq δ g y := by
  set B : Fin 3 → Set PlaneCoord := fun i =>
    {y : PlaneCoord | ((((i : ℕ) : ℤ) - 1 : ℤ) : ℝ) ≤ y 0 ∧
      y 0 < ((((i : ℕ) : ℤ) - 1 : ℤ) : ℝ) + 1 ∧ s ≤ y 1 ∧ y 1 < t} with hB
  have hsub : box (-1) 2 s t ⊆ ⋃ i, B i := by
    rintro y ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    rw [mem_iUnion]
    rcases lt_or_le (y 0) 0 with h | h
    · refine ⟨0, ?_, ?_, h3.le, h4⟩ <;> norm_num <;> linarith
    rcases lt_or_le (y 0) 1 with h' | h'
    · refine ⟨1, ?_, ?_, h3.le, h4⟩ <;> norm_num <;> linarith
    · refine ⟨2, ?_, ?_, h3.le, h4⟩ <;> norm_num <;> linarith
  calc ∫⁻ y in box (-1) 2 s t, wsq δ g y
      ≤ ∫⁻ y in ⋃ i, B i, wsq δ g y := lintegral_mono_set hsub
    _ ≤ ∑' i, ∫⁻ y in B i, wsq δ g y := lintegral_iUnion_le _ _
    _ = ∑' _ : Fin 3, ∫⁻ y in band s t, wsq δ g y :=
        tsum_congr fun i => band_shift hg _ s t
    _ = 3 * ∫⁻ y in band s t, wsq δ g y := by
        rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        norm_num

theorem tsum_bands (R : ℝ) (f : PlaneCoord → ℝ≥0∞) :
    ∑' j : ℕ, ∫⁻ y in band (R + j) (R + j + 1), f y ≤ ∫⁻ y in endPeriod R, f y := by
  have hd : Pairwise (Function.onFun Disjoint fun j : ℕ => band (R + j) (R + j + 1)) := by
    intro i j hij
    refine Set.disjoint_left.2 fun y hi hj => hij ?_
    have h1 : (i : ℝ) < j + 1 := by linarith [hi.2.2.1, hj.2.2.2]
    have h2 : (j : ℝ) < i + 1 := by linarith [hj.2.2.1, hi.2.2.2]
    have h1' : i < j + 1 := by exact_mod_cast h1
    have h2' : j < i + 1 := by exact_mod_cast h2
    omega
  rw [← lintegral_iUnion (fun j => band_meas _ _) hd]
  refine lintegral_mono_set (iUnion_subset fun j y hy => ⟨hy.1, hy.2.1, ?_⟩)
  exact le_trans (le_add_of_nonneg_right (Nat.cast_nonneg j)) hy.2.2.1

theorem tsum_thick (R : ℝ) (f : PlaneCoord → ℝ≥0∞) :
    ∑' j : ℕ, ∫⁻ y in band (R + j) (R + j + 3), f y ≤ 3 * ∫⁻ y in endPeriod R, f y := by
  have hsplit : ∀ j : ℕ, ∫⁻ y in band (R + j) (R + j + 3), f y ≤
      ∑ l : Fin 3, ∫⁻ y in band (R + (l : ℕ) + j) (R + (l : ℕ) + j + 1), f y := by
    intro j
    have hsub : band (R + j) (R + j + 3) ⊆
        ⋃ l : Fin 3, band (R + (l : ℕ) + j) (R + (l : ℕ) + j + 1) := by
      rintro y ⟨h1, h2, h3, h4⟩
      rw [mem_iUnion]
      rcases lt_or_le (y 1) (R + j + 1) with h | h
      · refine ⟨0, h1, h2, ?_, ?_⟩ <;> norm_num <;> linarith
      rcases lt_or_le (y 1) (R + j + 2) with h' | h'
      · refine ⟨1, h1, h2, ?_, ?_⟩ <;> norm_num <;> linarith
      · refine ⟨2, h1, h2, ?_, ?_⟩ <;> norm_num <;> linarith
    refine (lintegral_mono_set hsub).trans ((lintegral_iUnion_le _ _).trans_eq ?_)
    rw [tsum_fintype]
  refine (ENNReal.tsum_le_tsum hsplit).trans ?_
  rw [tsum_sum fun _ _ => ENNReal.summable]
  have hl : ∀ l : Fin 3, ∑' j : ℕ, ∫⁻ y in band (R + (l : ℕ) + j) (R + (l : ℕ) + j + 1), f y ≤
      ∫⁻ y in endPeriod R, f y := by
    intro l
    refine (tsum_bands (R + (l : ℕ)) f).trans (lintegral_mono_set fun y hy => ?_)
    exact ⟨hy.1, hy.2.1, le_trans (le_add_of_nonneg_right (Nat.cast_nonneg _)) hy.2.2⟩
  refine (Finset.sum_le_sum fun l _ => hl l).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

/-! ### The reflection of the circle cylinder -/

def refl1 : PlaneCoord ≃ₗᵢ[ℝ] PlaneCoord :=
  LinearIsometryEquiv.piLpCongrRight 2 fun i : Fin 2 =>
    if i = 0 then LinearIsometryEquiv.refl ℝ ℝ else LinearIsometryEquiv.neg ℝ

@[simp] theorem refl1_zero (y : PlaneCoord) : refl1 y 0 = y 0 := rfl

@[simp] theorem refl1_one (y : PlaneCoord) : refl1 y 1 = -(y 1) := rfl

theorem refl1_refl1 (y : PlaneCoord) : refl1 (refl1 y) = y := by
  ext i
  fin_cases i
  · rfl
  · show -(-(y 1)) = y 1
    rw [neg_neg]

theorem refl1_dir (ab : ℕ × ℕ) :
    ∀ v ∈ chartDirectionWord ab, ∃ σ : ℝ, σ ^ 2 = 1 ∧ refl1 v = σ • v := by
  intro v hv
  have h : v = planeDir 0 ∨ v = planeDir 1 := by
    rcases List.mem_append.1 hv with h | h
    · exact Or.inl (List.eq_of_mem_replicate h)
    · exact Or.inr (List.eq_of_mem_replicate h)
  rcases h with rfl | rfl
  · refine ⟨1, one_pow 2, ?_⟩
    rw [one_smul]
    ext i
    fin_cases i
    · rfl
    · show -((planeDir 0 : PlaneCoord) 1) = (planeDir 0 : PlaneCoord) 1
      simp [planeDir]
  · refine ⟨-1, by norm_num, ?_⟩
    rw [neg_one_smul]
    ext i
    fin_cases i
    · show (planeDir 1 : PlaneCoord) 0 = -((planeDir 1 : PlaneCoord) 0)
      simp [planeDir]
    · rfl

theorem sobolev_refl {U : Set PlaneCoord} (hU : IsOpen U) {k : ℕ} {f : PlaneCoord → ℝ}
    (h : IsChartSobolev U k 2 f) :
    IsChartSobolev (refl1 ⁻¹' U) k 2 (fun y => f (refl1 y)) := by
  obtain ⟨G, hG⟩ := h
  have key : ∀ ab : ℕ × ℕ, ∃ g : PlaneCoord → ℝ, ab ∈ chartMultiIndices k →
      chartWeakDerivMulti (refl1 ⁻¹' U) ab (fun y => f (refl1 y)) g ∧
        Memℒp g 2 (volume.restrict (refl1 ⁻¹' U)) := by
    intro ab
    by_cases hab : ab ∈ chartMultiIndices k
    · obtain ⟨τ, _, hw⟩ := word_sign (T := refl1) _ (refl1_dir ab) _ (hG ab hab).1
      have hp := word_affine hU refl1 0 (chartDirectionWord ab) f _ hw
      simp only [add_zero] at hp
      refine ⟨_, fun _ => ⟨hp, ?_⟩⟩
      exact ((hG ab hab).2.const_mul τ).comp_measurePreserving
        (refl1.measurePreserving.restrict_preimage hU.measurableSet)
    · exact ⟨0, fun h' => absurd h' hab⟩
  choose G' hG' using key
  exact ⟨G', fun ab hab => hG' ab hab⟩

/-! ### Local regularity of the outward map in target charts -/

theorem outward_cont {T : FloerTarget} {p q : FloerEnd T} (u : FloerCylinderMap T p q)
    (b : Bool) : Continuous (u.outward b) := by
  have h0 : Continuous fun y : PlaneCoord => ((y 0 : ℝ) : FloerTime) :=
    continuous_quotient_mk'.comp cont0
  cases b with
  | true => exact u.u.continuous.comp (h0.prod_mk cont1)
  | false => exact u.u.continuous.comp (h0.prod_mk cont1.neg)

theorem outward_periodic {T : FloerTarget} {p q : FloerEnd T} (u : FloerCylinderMap T p q)
    (b : Bool) : Function.Periodic (u.outward b) (planeDir 0) := by
  intro y
  have e0 : (y + planeDir 0) 0 = y 0 + 1 := by
    show y 0 + (planeDir 0 : PlaneCoord) 0 = y 0 + 1
    simp [planeDir]
  have e1 : (y + planeDir 0) 1 = y 1 := by
    show y 1 + (planeDir 0 : PlaneCoord) 1 = y 1
    simp [planeDir]
  have ec : (((y 0 + 1 : ℝ)) : FloerTime) = ((y 0 : ℝ) : FloerTime) :=
    AddCircle.coe_add_period 1 (y 0)
  simp only [FloerCylinderMap.outward, e0, e1, ec]

theorem logAt_periodic (X : FloerCylinderInput) (b : Bool)
    (A : FloerTube (floerOrbitAt X.p X.q b)) (i : Fin A.n) :
    Function.Periodic (fun y => X.map.logAt b A y i) (planeDir 0) := by
  intro y
  have e0 : (y + planeDir 0) 0 = y 0 + 1 := by
    show y 0 + (planeDir 0 : PlaneCoord) 0 = y 0 + 1
    simp [planeDir]
  have ec : (((y 0 + 1 : ℝ)) : FloerTime) = ((y 0 : ℝ) : FloerTime) :=
    AddCircle.coe_add_period 1 (y 0)
  simp only [FloerCylinderMap.logAt, outward_periodic X.map b y, e0, ec]

theorem coord_sobolev (X : FloerCylinderInput) (hl : X.map.localW X.k) (b : Bool)
    (x : X.target.M) {n : ℕ} (e : X.target.E ≃L[ℝ] (Fin n → ℝ)) (z : PlaneCoord) {r : ℝ}
    (h : ∀ y ∈ Metric.closedBall z r,
      X.map.outward b y ∈ (extChartAt X.target.I x).source) :
    ∀ i, IsChartSobolev (Metric.ball z r) X.k 2
      (fun y => e (extChartAt X.target.I x (X.map.outward b y)) i) := by
  have hcomp : ∀ c : PlaneCoord, IsCompact (closure (Metric.ball c r)) := fun c =>
    (isCompact_closedBall c r).of_isClosed_subset isClosed_closure
      Metric.closure_ball_subset_closedBall
  cases b with
  | true =>
    exact hl x (Metric.ball z r) Metric.isOpen_ball (hcomp z)
      (fun y hy => h y (Metric.closure_ball_subset_closedBall hy)) n e
  | false =>
    have hflip : ∀ y, X.map.outward true (refl1 y) = X.map.outward false y := fun _ => rfl
    have h1 := hl x (Metric.ball (refl1 z) r) Metric.isOpen_ball (hcomp _) (fun y hy => by
      have hy' := Metric.closure_ball_subset_closedBall hy
      have hm : refl1 y ∈ Metric.closedBall z r := by
        rw [Metric.mem_closedBall, ← refl1.dist_map, refl1_refl1]
        exact hy'
      have := h _ hm
      rwa [← hflip, refl1_refl1] at this) n e
    intro i
    have h2 := sobolev_refl Metric.isOpen_ball (h1 i)
    have eU : refl1 ⁻¹' Metric.ball (refl1 z) r = Metric.ball z r := by
      ext y
      simp only [mem_preimage, Metric.mem_ball, refl1.dist_map]
    rw [eU] at h2
    exact h2

set_option maxHeartbeats 800000 in
/-- Near every point where the outward map lies in the tube, its logarithm is `W^{k,2}`. -/
theorem logAt_local (X : FloerCylinderInput) (hl : X.map.localW X.k) (b : Bool)
    (A : FloerTube (floerOrbitAt X.p X.q b)) (hk : 4 ≤ X.k) (M' : ℝ)
    (hin : ∀ y : PlaneCoord, M' ≤ y 1 → X.map.outward b y ∈ A.image (y 0 : FloerTime))
    (z : PlaneCoord) (hz : z ∈ endStrip M') :
    ∃ V, IsOpen V ∧ z ∈ V ∧ V ⊆ endStrip M' ∧
      ∀ j, IsChartSobolev V X.k 2 (fun y => X.map.logAt b A y j) := by
  haveI := X.target.σ.manifold
  haveI : X.target.I.Boundaryless := ⟨X.target.boundaryless⟩
  set x : X.target.M := X.map.outward b z with hx
  set c := extChartAt X.target.I x with hc
  set e : X.target.E ≃L[ℝ] (Fin A.n → ℝ) := (A.frame 0).symm with he
  have huc := outward_cont X.map b
  have hS : IsOpen {y : PlaneCoord | X.map.outward b y ∈ c.source ∧ M' < y 1} :=
    ((isOpen_extChartAt_source (I := X.target.I) x).preimage huc).inter
      (isOpen_lt continuous_const cont1)
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hS z ⟨mem_extChartAt_source _, hz⟩
  have hclos : Metric.closedBall z (r / 2) ⊆
      {y : PlaneCoord | X.map.outward b y ∈ c.source ∧ M' < y 1} :=
    (Metric.closedBall_subset_ball (by linarith)).trans hsub
  set f : PlaneCoord → Fin A.n → ℝ := fun y => e (c (X.map.outward b y)) with hf
  have hfc : ContinuousOn f (Metric.closedBall z (r / 2)) := by
    refine e.continuous.comp_continuousOn ?_
    exact (continuousOn_extChartAt (I := X.target.I) x).comp huc.continuousOn
      fun y hy => (hclos hy).1
  set D : Set (ℝ × (Fin A.n → ℝ)) := {w | e.symm w.2 ∈ c.target} with hD
  have hDo : IsOpen D :=
    (isOpen_extChartAt_target (I := X.target.I) x).preimage (e.symm.continuous.comp continuous_snd)
  set F : ℝ × (Fin A.n → ℝ) → ℝ × X.target.M := fun w => (w.1, c.symm (e.symm w.2)) with hF
  have hFc : ContinuousOn F D :=
    continuous_fst.continuousOn.prod
      ((continuousOn_extChartAt_symm (I := X.target.I) x).comp
        (e.symm.continuous.comp continuous_snd).continuousOn fun w hw => hw)
  set W : Set (ℝ × (Fin A.n → ℝ)) := D ∩ F ⁻¹' {v | v.2 ∈ A.image (v.1 : FloerTime)} with hW
  have hWo : IsOpen W := hFc.isOpen_inter_preimage hDo A.openImage
  set Ψ : ℝ × (Fin A.n → ℝ) → Fin A.n → ℝ := fun w =>
    A.log (w.1 : FloerTime) (c.symm (e.symm w.2)) with hΨ
  have hΨs : ContDiffOn ℝ ∞ Ψ W := by
    have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin A.n → ℝ)) X.target.I ∞
        (fun w : ℝ × (Fin A.n → ℝ) => c.symm (e.symm w.2)) W := by
      have hsymm := contMDiffOn_extChartAt_symm (I := X.target.I) (n := ∞) x
      have hlin : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin A.n → ℝ)) 𝓘(ℝ, X.target.E) ∞
          (fun w : ℝ × (Fin A.n → ℝ) => e.symm w.2) W :=
        ((e.symm : (Fin A.n → ℝ) →L[ℝ] X.target.E).contMDiff.comp contMDiff_snd).contMDiffOn
      exact hsymm.comp hlin fun w hw => hw.1
    have h2 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin A.n → ℝ)) (𝓘(ℝ, ℝ).prod X.target.I) ∞
        (fun w => (w.1, c.symm (e.symm w.2))) W := contMDiffOn_fst.prod_mk h1
    have h3 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin A.n → ℝ)) 𝓘(ℝ, Fin A.n → ℝ) ∞ Ψ W :=
      A.smoothLog.comp h2 fun w hw => hw.2
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h3
    exact h3.contDiffOn
  set K : Set (ℝ × (Fin A.n → ℝ)) := (fun y => (y 0, f y)) '' Metric.closedBall z (r / 2) with hK
  have hKc : IsCompact K :=
    (isCompact_closedBall z (r / 2)).image_of_continuousOn (cont0.continuousOn.prod hfc)
  have hback : ∀ y ∈ Metric.closedBall z (r / 2), c.symm (e.symm (f y)) = X.map.outward b y := by
    intro y hy
    rw [hf]
    simp only [e.symm_apply_apply]
    exact c.left_inv (hclos hy).1
  have hKW : K ⊆ W := by
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨?_, ?_⟩
    · show e.symm (f y) ∈ c.target
      rw [hf]
      simp only [e.symm_apply_apply]
      exact c.map_source (hclos hy).1
    · show c.symm (e.symm (f y)) ∈ A.image (y 0 : FloerTime)
      rw [hback y hy]
      exact hin y (hclos hy).2.le
  have hfS : ∀ i, IsChartSobolev (Metric.ball z (r / 2)) X.k 2 (fun y => f y i) :=
    coord_sobolev X hl b x e z fun y hy => (hclos hy).1
  have hfin : (∑ i, chartSobolevENorm (Metric.ball z (r / 2)) X.k 2 (fun y => f y i)) ≠ ⊤ := by
    refine (ENNReal.sum_lt_top.2 fun i _ => ?_).ne
    obtain ⟨G, hG⟩ := hfS i
    refine lt_of_le_of_lt (enorm_le_jet hG) (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_)
    rw [jetPow_eq]
    exact (ENNReal.sum_lt_top.2 fun ab hab => sq_finite (hG ab hab).2).ne
  have hrel : IsChartRelCompact (Metric.ball z (r / 4)) (Metric.ball z (r / 2)) := by
    have h1 : closure (Metric.ball z (r / 4)) ⊆ Metric.closedBall z (r / 4) :=
      Metric.closure_ball_subset_closedBall
    exact ⟨(isCompact_closedBall z (r / 4)).of_isClosed_subset isClosed_closure h1,
      h1.trans (Metric.closedBall_subset_ball (by linarith))⟩
  obtain ⟨C, _, hC⟩ := Comp.sobolevComposition A.n A.n X.k hk (Metric.ball z (r / 2))
    (Metric.ball z (r / 4)) Metric.isOpen_ball Metric.isOpen_ball hrel W K hWo hKc hKW Ψ hΨs
    _ hfin
  have hres := (hC f (hfc.mono Metric.ball_subset_closedBall)
    (fun y hy => ⟨y, Metric.ball_subset_closedBall hy, rfl⟩) le_rfl).1
  refine ⟨Metric.ball z (r / 4), Metric.isOpen_ball, Metric.mem_ball_self (by linarith), ?_,
    fun j => ?_⟩
  · exact fun y hy => (hclos (Metric.ball_subset_closedBall
      (Metric.ball_subset_ball (by linarith) hy))).2
  · have heq : (fun y => Ψ (y 0, f y) j) =ᵐ[volume.restrict (Metric.ball z (r / 4))]
        fun y => X.map.logAt b A y j := by
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with y hy
      have hy' : y ∈ Metric.closedBall z (r / 2) :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hy)
      show A.log (y 0 : FloerTime) (c.symm (e.symm (f y))) j = _
      rw [hback y hy']
      rfl
    obtain ⟨G, hG⟩ := hres j
    exact ⟨G, fun ab hab => ⟨word_congr_left heq _ _ (hG ab hab).1, (hG ab hab).2⟩⟩

/-- The logarithm tends to zero uniformly along the end. -/
theorem logAt_small (X : FloerCylinderInput) (b : Bool)
    (A : FloerTube (floerOrbitAt X.p X.q b)) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ s : ℝ in atTop, ∀ y : PlaneCoord, s ≤ y 1 → ‖X.map.logAt b A y‖ < ρ := by
  have hopen : IsOpen {z : ℝ × X.target.M | z.2 ∈ A.image (z.1 : FloerTime) ∧
      A.log (z.1 : FloerTime) z.2 ∈ Metric.ball (0 : Fin A.n → ℝ) ρ} :=
    A.smoothLog.continuousOn.isOpen_inter_preimage A.openImage Metric.isOpen_ball
  have hopen' : IsOpen {z : X.target.M × FloerTime | z.1 ∈ A.image z.2 ∧
      A.log z.2 z.1 ∈ Metric.ball (0 : Fin A.n → ℝ) ρ} := by
    have hm : IsOpenMap (fun z : ℝ × X.target.M => (z.2, (z.1 : FloerTime))) :=
      (IsOpenMap.id.prodMap QuotientAddGroup.isOpenMap_coe).comp
        (Homeomorph.prodComm ℝ X.target.M).isOpenMap
    have e : {z : X.target.M × FloerTime | z.1 ∈ A.image z.2 ∧
          A.log z.2 z.1 ∈ Metric.ball (0 : Fin A.n → ℝ) ρ} =
        (fun z : ℝ × X.target.M => (z.2, (z.1 : FloerTime))) ''
          {z | z.2 ∈ A.image (z.1 : FloerTime) ∧
            A.log (z.1 : FloerTime) z.2 ∈ Metric.ball (0 : Fin A.n → ℝ) ρ} := by
      ext ⟨x, t⟩
      constructor
      · intro h
        obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective t
        exact ⟨(r, x), h, rfl⟩
      · rintro ⟨⟨r, x'⟩, h, he⟩
        cases he
        exact h
    rw [e]
    exact hm _ hopen
  have hloop : ∀ t, (floerOrbitAt X.p X.q b).loop t ∈ A.image t ∧
      A.log t ((floerOrbitAt X.p X.q b).loop t) ∈ Metric.ball (0 : Fin A.n → ℝ) ρ := fun t => by
    refine ⟨?_, ?_⟩
    · have h := (A.log_exp t 0 (A.zero t)).1
      rwa [A.center] at h
    · rw [A.log_center]
      exact Metric.mem_ball_self hρ
  cases b with
  | true =>
    have h := tendstoLoop_of_angle X.map.positive _ hopen' hloop
    obtain ⟨M, hM⟩ := eventually_atTop.mp h
    filter_upwards [eventually_ge_atTop M] with N hN y hy
    exact mem_ball_zero_iff.1 (hM (y 1) (hN.trans hy) (y 0 : FloerTime)).2
  | false =>
    have h := tendstoLoop_of_angle X.map.negative _ hopen' hloop
    obtain ⟨M, hM⟩ := eventually_atBot.mp h
    filter_upwards [eventually_ge_atTop (-M)] with N hN y hy
    exact mem_ball_zero_iff.1 (hM (-(y 1)) (by linarith) (y 0 : FloerTime)).2

/-! ### Change of tube -/

set_option maxHeartbeats 1600000 in
theorem tail_transfer (X : FloerCylinderInput) (hl : X.map.localW X.k) (b : Bool)
    (A B : FloerTube (floerOrbitAt X.p X.q b)) (N M : ℝ) (hN : 0 ≤ N)
    (hA : X.map.inTube b A N) (hB : X.map.inTube b B M)
    (h : FloerTailBound X.k X.δ N (X.map.logAt b A) ⊤) :
    FloerTailBound X.k X.δ M (X.map.logAt b B) ⊤ := by
  have hk : 4 ≤ X.k := by
    have h6 : 6 ≤ X.k := X.small.1
    omega
  have hδ : 0 ≤ X.δ := X.small.2.1.le
  set δ := X.δ with hδdef
  set k := X.k with hkdef
  set a := X.map.logAt b A with hadef
  set bb := X.map.logAt b B with hbdef
  have huc := outward_cont X.map b
  obtain ⟨G, hG, hfinG⟩ := h
  -- transition map between the two tubes
  set D : Set (ℝ × (Fin A.n → ℝ)) := {z | z.2 ∈ A.dom (z.1 : FloerTime)} with hD
  set F : ℝ × (Fin A.n → ℝ) → ℝ × X.target.M :=
    fun z => (z.1, A.exp (z.1 : FloerTime) z.2) with hF
  set W : Set (ℝ × (Fin A.n → ℝ)) := D ∩ F ⁻¹' {w | w.2 ∈ B.image (w.1 : FloerTime)} with hW
  have hWo : IsOpen W :=
    (continuous_fst.continuousOn.prod A.smoothExp.continuousOn).isOpen_inter_preimage A.openDom
      B.openImage
  set Φ : ℝ × (Fin A.n → ℝ) → Fin B.n → ℝ :=
    fun z => B.log (z.1 : FloerTime) (A.exp (z.1 : FloerTime) z.2) with hΦdef
  have hΦ : ContDiffOn ℝ ∞ Φ W := by
    have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin A.n → ℝ)) (𝓘(ℝ, ℝ).prod X.target.I) ∞
        (fun z : ℝ × (Fin A.n → ℝ) => (z.1, A.exp (z.1 : FloerTime) z.2)) W :=
      contMDiffOn_fst.prod_mk (A.smoothExp.mono inter_subset_left)
    have h2 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin A.n → ℝ)) 𝓘(ℝ, Fin B.n → ℝ) ∞ Φ W :=
      B.smoothLog.comp h1 fun z hz => hz.2
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h2
    exact h2.contDiffOn
  have hcenter : ∀ t : FloerTime, (floerOrbitAt X.p X.q b).loop t ∈ B.image t := fun t => by
    have h := (B.log_exp t 0 (B.zero t)).1
    rwa [B.center] at h
  have hΦ0 : ∀ t : ℝ, Φ (t, 0) = 0 := fun t => by
    show B.log (t : FloerTime) (A.exp (t : FloerTime) 0) = 0
    rw [A.center, B.log_center]
  have hW0 : Icc (-1 : ℝ) 2 ×ˢ {(0 : Fin A.n → ℝ)} ⊆ W := by
    rintro ⟨t, v⟩ ⟨_, hv⟩
    rw [mem_singleton_iff] at hv
    subst hv
    refine ⟨A.zero _, ?_⟩
    show A.exp (t : FloerTime) 0 ∈ B.image (t : FloerTime)
    rw [A.center]
    exact hcenter _
  obtain ⟨ρ, hρ, hthick⟩ :=
    (isCompact_Icc.prod isCompact_singleton).exists_cthickening_subset_open hWo hW0
  set K : Set (ℝ × (Fin A.n → ℝ)) := Icc (-1 : ℝ) 2 ×ˢ Metric.closedBall 0 ρ with hK
  have hKc : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hKW : K ⊆ W := by
    rintro ⟨t, v⟩ ⟨ht, hv⟩
    refine hthick (Metric.mem_cthickening_of_dist_le (t, v) (t, 0) ρ _ ⟨ht, rfl⟩ ?_)
    rw [Prod.dist_eq]
    exact max_le (by simpa using hρ.le) (by simpa using mem_closedBall_zero_iff.1 hv)
  -- choose the far cutoff
  obtain ⟨R0, hR0⟩ := eventually_atTop.1 (logAt_small X b A hρ)
  set R : ℝ := max (max N M) R0 + 1 with hR
  have hRN : N < R := by
    have := le_trans (le_max_left N M) (le_max_left (max N M) R0); linarith
  have hRM : M < R := by
    have := le_trans (le_max_right N M) (le_max_left (max N M) R0); linarith
  have hRR0 : R0 < R := by
    have := le_max_right (max N M) R0; linarith
  have hbΦ : ∀ y : PlaneCoord, N ≤ y 1 → M ≤ y 1 → bb y = Φ (y 0, a y) := by
    intro y hyN hyM
    have h3 := (A.exp_log _ _ (hA y hyN)).2
    show B.log (y 0 : FloerTime) (X.map.outward b y) =
      B.log (y 0 : FloerTime) (A.exp (y 0 : FloerTime) (a y))
    exact congrArg _ h3.symm
  -- the cutoff can be moved slightly inwards
  obtain ⟨M', hM'M, hM'⟩ : ∃ M' < M, ∀ y : PlaneCoord, M' ≤ y 1 →
      X.map.outward b y ∈ B.image (y 0 : FloerTime) := by
    set O : Set PlaneCoord := {y | X.map.outward b y ∈ B.image (y 0 : FloerTime)} with hO
    have hOo : IsOpen O := B.openImage.preimage (cont0.prod_mk huc)
    set Q : Set PlaneCoord := (fun t => pt t M) '' Icc (0 : ℝ) 1 with hQ
    have hQc : IsCompact Q :=
      isCompact_Icc.image ((continuous_id.smul continuous_const).add continuous_const)
    have hQO : Q ⊆ O := by
      rintro _ ⟨t, _, rfl⟩
      exact hB _ (by rw [pt_one])
    obtain ⟨ε, hε, hsub⟩ := hQc.exists_thickening_subset_open hOo hQO
    refine ⟨M - ε / 2, by linarith, fun y hy => ?_⟩
    rcases le_or_lt M (y 1) with h1 | h1
    · exact hB y h1
    have hfr : pt (Int.fract (y 0)) (y 1) ∈ O := by
      refine hsub (Metric.mem_thickening_iff.2 ⟨pt (Int.fract (y 0)) M,
        ⟨_, ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, rfl⟩, ?_⟩)
      have e : pt (Int.fract (y 0)) (y 1) - pt (Int.fract (y 0)) M = (y 1 - M) • planeDir 1 := by
        simp only [pt, sub_smul]
        abel
      rw [dist_eq_norm, e, norm_smul]
      have : ‖(planeDir 1 : PlaneCoord)‖ = 1 := by simp [planeDir]
      rw [this, mul_one, Real.norm_eq_abs, abs_lt]
      exact ⟨by linarith, by linarith⟩
    have ey : y = pt (Int.fract (y 0)) (y 1) + (⌊y 0⌋ : ℤ) • planeDir 0 := by
      rw [← Int.cast_smul_eq_zsmul ℝ]
      ext i
      fin_cases i
      · show y 0 = pt (Int.fract (y 0)) (y 1) 0 + (⌊y 0⌋ : ℝ) * (planeDir 0 : PlaneCoord) 0
        simp [planeDir, Int.fract_add_floor]
      · show y 1 = pt (Int.fract (y 0)) (y 1) 1 + (⌊y 0⌋ : ℝ) * (planeDir 0 : PlaneCoord) 1
        simp [planeDir]
    have hper : X.map.outward b y = X.map.outward b (pt (Int.fract (y 0)) (y 1)) := by
      conv_lhs => rw [ey]
      exact (outward_periodic X.map b).zsmul _ _
    have ht : ((y 0 : ℝ) : FloerTime) =
        ((pt (Int.fract (y 0)) (y 1) 0 : ℝ) : FloerTime) := by
      rw [pt_zero]
      conv_lhs => rw [← Int.fract_add_floor (y 0)]
      have : ((⌊y 0⌋ : ℝ) : FloerTime) = 0 := by
        rw [AddCircle.coe_eq_zero_iff]
        exact ⟨⌊y 0⌋, by simp⟩
      rw [AddCircle.coe_add, this, add_zero]
    rw [hper, ht]
    exact hfr
  -- global weak derivatives of the new logarithm
  have hUo : IsOpen (endStrip M') := isOpen_lt continuous_const cont1
  have hUe : ∀ (y : PlaneCoord) (n : ℤ), y + n • planeDir 0 ∈ endStrip M' ↔ y ∈ endStrip M' := by
    intro y n
    have : (y + n • planeDir 0) 1 = y 1 := by
      rw [← Int.cast_smul_eq_zsmul ℝ]
      show y 1 + (n : ℝ) * (planeDir 0 : PlaneCoord) 1 = y 1
      simp [planeDir]
    simp only [endStrip, mem_setOf_eq, this]
  have hloc := logAt_local X hl b B hk M' hM'
  have hex : ∀ (l : Fin B.n) (ab : ℕ × ℕ), ∃ H : PlaneCoord → ℝ, ab ∈ chartMultiIndices k →
      Function.Periodic H (planeDir 0) ∧
        chartWeakDerivMulti (endStrip M') ab (fun y => bb y l) H := by
    intro l ab
    by_cases hab : ab ∈ chartMultiIndices k
    · obtain ⟨g, hg⟩ := word_of_local hUo (fun y => bb y l) (chartDirectionWord ab) (by
        intro z hz
        obtain ⟨V, hVo, hzV, hVU, hS⟩ := hloc z hz
        obtain ⟨J, hJ⟩ := hS l
        exact ⟨V, hVo, hzV, hVU, J ab, (hJ ab hab).1⟩)
      obtain ⟨g', hp, hg'⟩ := word_periodic hUo hUe (logAt_periodic X b B l) _ g hg
        (fun y => ⌊y 0⌋) (fun y => by
          show ⌊(y + planeDir 0) 0⌋ = ⌊y 0⌋ + 1
          have : (y + planeDir 0) 0 = y 0 + 1 := by
            show y 0 + (planeDir 0 : PlaneCoord) 0 = y 0 + 1
            simp [planeDir]
          rw [this, Int.floor_add_one])
      exact ⟨g', fun _ => ⟨hp, hg'⟩⟩
    · exact ⟨0, fun h' => absurd h' hab⟩
  choose H hH using hex
  have hbc : ∀ l, ContinuousOn (fun y => bb y l) (endStrip M') := by
    intro l
    have h1 : ContinuousOn bb (endStrip M') :=
      B.smoothLog.continuousOn.comp (cont0.prod_mk huc).continuousOn
        fun y hy => hM' y (le_of_lt hy)
    exact (continuous_apply l).comp_continuousOn h1
  have hHm : ∀ l, ∀ ab ∈ chartMultiIndices k,
      AEStronglyMeasurable (H l ab) (volume.restrict (endStrip M')) := fun l ab hab =>
    word_aesm ((hbc l).aestronglyMeasurable hUo.measurableSet) _ _ (hH l ab hab).2
  have hsub : endStrip M ⊆ endStrip M' := fun y hy => lt_trans hM'M hy
  -- weighted estimate far along the end
  set Q : ℝ≥0∞ := ∑ i, ∑ ab ∈ chartMultiIndices k, ∫⁻ y in endPeriod N, wsq δ (G i ab) y with hQ
  have hQfin : Q ≠ ⊤ := hfinG.ne
  set S : ℕ → ℝ≥0∞ := fun j => ∑ i, ∑ ab ∈ chartMultiIndices k,
    ∫⁻ y in band (R + j) (R + j + 3), wsq δ (G i ab) y with hS
  have hSsum : (∑' j, S j) ≠ ⊤ := by
    have h1 : (∑' j, S j) ≤ 3 * Q := by
      rw [hS, hQ, Finset.mul_sum, tsum_sum fun _ _ => ENNReal.summable]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum, tsum_sum fun _ _ => ENNReal.summable]
      refine Finset.sum_le_sum fun ab _ => (tsum_thick R _).trans (mul_le_mul_left' ?_ _)
      exact lintegral_mono_set fun y hy => ⟨hy.1, hy.2.1, le_trans hRN.le hy.2.2⟩
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num) hQfin) h1
  set U0 : Set PlaneCoord := box (-1) 2 0 3 with hU0
  set V0 : Set PlaneCoord := box (-(1 / 2)) (3 / 2) (1 / 2) (5 / 2) with hV0
  have hrel : IsChartRelCompact V0 U0 :=
    box_relCompact (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  set X_ : ℕ → ℝ≥0∞ := fun j => ∑ i, ∑ ab ∈ chartMultiIndices k,
    ∫⁻ y in box (-1) 2 (R + j) (R + j + 3), ENNReal.ofReal ((G i ab y) ^ 2) with hX
  have hXS : ∀ j : ℕ, X_ j ≤ ENNReal.ofReal (Real.exp (-(2 * δ * (R + j)))) * (3 * S j) := by
    intro j
    rw [hX, hS]
    simp only [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun ab hab => ?_
    refine (sq_le_wsq hδ (isOpen_box _ _ _ _).measurableSet (fun y hy => hy.2.1.le)
      (G i ab)).trans (mul_le_mul_left' ?_ _)
    exact box_le_band (hG i ab hab).2.1 _ _
  have hXQ : ∀ j : ℕ, X_ j ≤ 3 * Q := by
    intro j
    rw [hX, hQ]
    simp only [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun ab hab => ?_
    have hj : (0 : ℝ) ≤ R + j := by
      have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      linarith
    have h1 : ∫⁻ y in box (-1) 2 (R + j) (R + j + 3), ENNReal.ofReal ((G i ab y) ^ 2) ≤
        ∫⁻ y in box (-1) 2 (R + j) (R + j + 3), wsq δ (G i ab) y := by
      refine setLIntegral_mono' (isOpen_box _ _ _ _).measurableSet fun y hy => ?_
      refine ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right (sq_nonneg _)
        (Real.one_le_exp ?_))
      exact mul_nonneg (by linarith) (le_trans hj hy.2.1.le)
    refine h1.trans ((box_le_band (hG i ab hab).2.1 _ _).trans (mul_le_mul_left' ?_ _))
    refine lintegral_mono_set fun y hy => ⟨hy.1, hy.2.1, le_trans hRN.le (le_trans ?_ hy.2.2.1)⟩
    exact le_add_of_nonneg_right (Nat.cast_nonneg j)
  set Rb : ℝ≥0∞ := ∑ _i : Fin A.n, (3 * Q) ^ (1 / 2 : ℝ) with hRb
  have hRbfin : Rb ≠ ⊤ := by
    refine (ENNReal.sum_lt_top.2 fun _ _ => ?_).ne
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ENNReal.mul_ne_top (by norm_num) hQfin)
  obtain ⟨C, hCfin, hC⟩ := Comp.sobolevComposition A.n B.n k hk U0 V0 (isOpen_box _ _ _ _)
    (isOpen_box _ _ _ _) hrel W K hWo hKc hKW Φ hΦ Rb hRbfin
  set E : ℝ≥0∞ := (C * (A.n : ℝ≥0∞)) ^ 2 with hE
  have hEfin : E ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.mul_ne_top hCfin (ENNReal.natCast_ne_top _))
  have hfar : ∀ (j : ℕ) (l : Fin B.n), ∀ ab ∈ chartMultiIndices k,
      ∫⁻ y in box (-(1 / 2)) (3 / 2) (1 / 2 + (R + j)) (5 / 2 + (R + j)),
        ENNReal.ofReal ((H l ab y) ^ 2) ≤ E * X_ j := by
    intro j l ab hab
    have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    set c : PlaneCoord := pt 0 (R + j) with hc
    have hc0 : ∀ y : PlaneCoord, (y + c) 0 = y 0 := fun y => by rw [hc, add_pt_zero, add_zero]
    have hc1 : ∀ y : PlaneCoord, (y + c) 1 = y 1 + (R + j) := fun y => by rw [hc, add_pt_one]
    set f : PlaneCoord → Fin A.n → ℝ := fun y => a (y + c) with hf
    have hUN : U0 ⊆ (fun y => y + c) ⁻¹' endStrip N := fun y hy => by
      show N < (y + c) 1
      rw [hc1]
      linarith [hy.2.1]
    have hfc : ContinuousOn f U0 := by
      have h1 : ContinuousOn a {y | N ≤ y 1} :=
        A.smoothLog.continuousOn.comp (cont0.prod_mk huc).continuousOn fun y hy => hA y hy
      refine h1.comp (continuous_id.add continuous_const).continuousOn fun y hy => ?_
      exact le_of_lt (show N < (y + c) 1 from hUN hy)
    have hfK : ∀ y ∈ U0, (y 0, f y) ∈ K := by
      intro y hy
      refine ⟨⟨hy.1.1.le, hy.1.2.le⟩, mem_closedBall_zero_iff.2 (le_of_lt ?_)⟩
      refine hR0 R hRR0.le (y + c) ?_
      rw [hc1]
      linarith [hy.2.1]
    have hfseg : ∀ y ∈ U0, ∀ s ∈ Icc (0 : ℝ) 1, (y 0, s • f y) ∈ K := by
      intro y hy s hs
      refine ⟨(hfK y hy).1, mem_closedBall_zero_iff.2 ?_⟩
      rw [norm_smul, Real.norm_of_nonneg hs.1]
      exact le_trans (mul_le_of_le_one_left (norm_nonneg _) hs.2)
        (mem_closedBall_zero_iff.1 (hfK y hy).2)
    have hshiftU : ∀ (φ : PlaneCoord → ℝ≥0∞),
        ∫⁻ y in U0, φ (y + c) = ∫⁻ y in box (-1) 2 (R + j) (R + j + 3), φ y := by
      intro φ
      have e : U0 = (fun y => y + c) ⁻¹' box (-1) 2 (R + j) (R + j + 3) := by
        ext y
        simp only [hU0, box, mem_preimage, mem_setOf_eq, hc0, hc1, mem_Ioo]
        constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩
      rw [e]
      exact (measurePreserving_add_right volume c).setLIntegral_comp_preimage_emb
        (Homeomorph.addRight c).measurableEmbedding φ _
    have hshiftV : ∀ (φ : PlaneCoord → ℝ≥0∞),
        ∫⁻ y in V0, φ (y + c) =
          ∫⁻ y in box (-(1 / 2)) (3 / 2) (1 / 2 + (R + j)) (5 / 2 + (R + j)), φ y := by
      intro φ
      have e : V0 = (fun y => y + c) ⁻¹'
          box (-(1 / 2)) (3 / 2) (1 / 2 + (R + j)) (5 / 2 + (R + j)) := by
        ext y
        simp only [hV0, box, mem_preimage, mem_setOf_eq, hc0, hc1, mem_Ioo]
        constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩
      rw [e]
      exact (measurePreserving_add_right volume c).setLIntegral_comp_preimage_emb
        (Homeomorph.addRight c).measurableEmbedding φ _
    have hjet : ∀ i, HasChartWeakJet U0 k 2 (fun y => f y i) (fun ab y => G i ab (y + c)) := by
      intro i ab hab
      have hw := word_translate (isOpen_lt continuous_const cont1 : IsOpen (endStrip N)) c _ _ _
        (hG i ab hab).1
      refine ⟨word_restrict (isOpen_box _ _ _ _)
        ((isOpen_lt continuous_const cont1 : IsOpen (endStrip N)).preimage
          (continuous_id.add continuous_const)) hUN _ _ _ hw, ?_⟩
      refine memL2_of_sq ?_ ?_
      · exact ((hG i ab hab).2.2.comp_measurePreserving
          ((measurePreserving_add_right volume c).restrict_preimage
            (isOpen_lt continuous_const cont1 : IsOpen (endStrip N)).measurableSet)).mono_measure
          (Measure.restrict_mono hUN le_rfl)
      · rw [hshiftU (fun y => ENNReal.ofReal ((G i ab y) ^ 2))]
        have h1 : ∫⁻ y in box (-1) 2 (R + j) (R + j + 3), ENNReal.ofReal ((G i ab y) ^ 2) ≤
            X_ j := by
          refine le_trans ?_ (Finset.single_le_sum
            (f := fun i => ∑ ab ∈ chartMultiIndices k,
              ∫⁻ y in box (-1) 2 (R + j) (R + j + 3), ENNReal.ofReal ((G i ab y) ^ 2))
            (fun _ _ => zero_le _) (Finset.mem_univ i))
          exact Finset.single_le_sum
            (f := fun ab => ∫⁻ y in box (-1) 2 (R + j) (R + j + 3),
              ENNReal.ofReal ((G i ab y) ^ 2)) (fun _ _ => zero_le _) hab
        exact lt_of_le_of_lt (h1.trans (hXQ j))
          (ENNReal.mul_ne_top (by norm_num) hQfin).lt_top
    have hnorm : ∀ i, chartSobolevENorm U0 k 2 (fun y => f y i) ≤ X_ j ^ (1 / 2 : ℝ) := by
      intro i
      refine (enorm_le_jet (hjet i)).trans (ENNReal.rpow_le_rpow ?_ (by norm_num))
      rw [jetPow_eq]
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun ab _ =>
        hshiftU (fun y => ENNReal.ofReal ((G i ab y) ^ 2)))) ?_
      exact Finset.single_le_sum
        (f := fun i => ∑ ab ∈ chartMultiIndices k,
          ∫⁻ y in box (-1) 2 (R + j) (R + j + 3), ENNReal.ofReal ((G i ab y) ^ 2))
        (fun _ _ => zero_le _) (Finset.mem_univ i)
    have hsumR : (∑ i, chartSobolevENorm U0 k 2 (fun y => f y i)) ≤ Rb := by
      refine Finset.sum_le_sum fun i _ => (hnorm i).trans ?_
      exact ENNReal.rpow_le_rpow (hXQ j) (by norm_num)
    have hres := (hC f hfc hfK hsumR).2.2 (fun y _ => hΦ0 (y 0)) hfseg
    have hl1 : chartSobolevENorm V0 k 2 (fun y => Φ (y 0, f y) l) ≤
        C * (A.n : ℝ≥0∞) * X_ j ^ (1 / 2 : ℝ) := by
      refine le_trans (Finset.single_le_sum
        (f := fun l => chartSobolevENorm V0 k 2 (fun y => Φ (y 0, f y) l))
        (fun _ _ => zero_le _) (Finset.mem_univ l)) (hres.trans ?_)
      rw [mul_assoc]
      refine mul_le_mul_left' ((Finset.sum_le_sum fun i _ => hnorm i).trans_eq ?_) _
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hVM : V0 ⊆ (fun y => y + c) ⁻¹' endStrip M' := fun y hy => by
      show M' < (y + c) 1
      rw [hc1]
      linarith [hy.2.1]
    have hUM'o : IsOpen ((fun y => y + c) ⁻¹' endStrip M') :=
      hUo.preimage (continuous_id.add continuous_const)
    have heq : (fun y => bb (y + c) l) =ᵐ[volume.restrict V0] fun y => Φ (y 0, f y) l := by
      filter_upwards [ae_restrict_mem (isOpen_box _ _ _ _).measurableSet] with y hy
      have h1 : R ≤ (y + c) 1 := by
        rw [hc1]
        linarith [hy.2.1]
      rw [hbΦ (y + c) (hRN.le.trans h1) (hRM.le.trans h1), hc0]
    have hHj : ∀ ab ∈ chartMultiIndices k,
        chartWeakDerivMulti V0 ab (fun y => Φ (y 0, f y) l) (fun y => H l ab (y + c)) := by
      intro ab hab
      have hw := word_translate hUo c _ _ _ (hH l ab hab).2
      exact word_congr_left heq _ _ (word_restrict (isOpen_box _ _ _ _) hUM'o hVM _ _ _ hw)
    have hsq := (jet_le_enorm (isOpen_box _ _ _ _) hHj).trans
      (pow_le_pow_left' hl1 2)
    rw [jetPow_eq] at hsq
    have hpow : (C * (A.n : ℝ≥0∞) * X_ j ^ (1 / 2 : ℝ)) ^ 2 = E * X_ j := by
      rw [mul_pow, hE, ← ENNReal.rpow_natCast (X_ j ^ (1 / 2 : ℝ)), ← ENNReal.rpow_mul]
      norm_num
    rw [hpow] at hsq
    rw [← hshiftV (fun y => ENNReal.ofReal ((H l ab y) ^ 2))]
    exact le_trans (Finset.single_le_sum
      (f := fun ab => ∫⁻ y in V0, ENNReal.ofReal ((H l ab (y + c)) ^ 2))
      (fun _ _ => zero_le _) hab) hsq
  have htail : ∀ (l : Fin B.n), ∀ ab ∈ chartMultiIndices k,
      ∫⁻ y in endPeriod (R + 1), wsq δ (H l ab) y ≠ ⊤ := by
    intro l ab hab
    have hcover : endPeriod (R + 1) ⊆ ⋃ j : ℕ, band (R + 1 + j) (R + 1 + j + 1) := by
      rintro y ⟨h1, h2, h3⟩
      have h0 : 0 ≤ y 1 - (R + 1) := by linarith
      refine mem_iUnion.2 ⟨⌊y 1 - (R + 1)⌋₊, h1, h2, ?_, ?_⟩
      · have := Nat.floor_le h0; linarith
      · have := Nat.lt_floor_add_one (y 1 - (R + 1)); linarith
    have hpiece : ∀ j : ℕ, ∫⁻ y in band (R + 1 + j) (R + 1 + j + 1), wsq δ (H l ab) y ≤
        ENNReal.ofReal (Real.exp (4 * δ)) * (E * 3) * S j := by
      intro j
      have hsubV : band (R + 1 + j) (R + 1 + j + 1) ⊆
          box (-(1 / 2)) (3 / 2) (1 / 2 + (R + j)) (5 / 2 + (R + j)) := by
        rintro y ⟨h1, h2, h3, h4⟩
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      refine (wsq_le_sq hδ (band_meas _ _) (s := R + j + 2)
        (fun y hy => by linarith [hy.2.2.2]) (H l ab)).trans ?_
      refine (mul_le_mul_left' ((lintegral_mono_set hsubV).trans ((hfar j l ab hab).trans
        (mul_le_mul_left' (hXS j) _))) _).trans_eq ?_
      have hexp : ENNReal.ofReal (Real.exp (2 * δ * (R + j + 2))) *
          ENNReal.ofReal (Real.exp (-(2 * δ * (R + j)))) = ENNReal.ofReal (Real.exp (4 * δ)) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        congr 2
        ring
      rw [← hexp]
      ring
    refine ne_top_of_le_ne_top ?_ ((lintegral_mono_set hcover).trans
      ((lintegral_iUnion_le _ _).trans (ENNReal.tsum_le_tsum hpiece)))
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top hEfin (by norm_num))) hSsum
  -- the compact part
  have hnear : ∀ (l : Fin B.n), ∀ ab ∈ chartMultiIndices k,
      ∫⁻ y in band M (R + 1), wsq δ (H l ab) y ≠ ⊤ := by
    intro l ab hab
    set K1 : Set PlaneCoord := (fun z : ℝ × ℝ => pt z.1 z.2) '' (Icc (0 : ℝ) 1 ×ˢ Icc M (R + 1))
      with hK1
    have hK1c : IsCompact K1 :=
      (isCompact_Icc.prod isCompact_Icc).image
        ((continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const))
    have hbK : band M (R + 1) ⊆ K1 := by
      rintro y ⟨h1, h2, h3, h4⟩
      refine ⟨(y 0, y 1), ⟨⟨h1, h2.le⟩, ⟨h3, h4.le⟩⟩, ?_⟩
      ext i
      fin_cases i <;> simp
    have hK1U : K1 ⊆ endStrip M' := by
      rintro _ ⟨z, hz, rfl⟩
      show M' < pt z.1 z.2 1
      rw [pt_one]
      exact lt_of_lt_of_le hM'M hz.2.1
    have hfinK : ∫⁻ y in K1, ENNReal.ofReal ((H l ab y) ^ 2) < ⊤ := by
      refine hK1c.induction_on (p := fun s => ∫⁻ y in s, ENNReal.ofReal ((H l ab y) ^ 2) < ⊤)
        (by simp) (fun s t hst ht => lt_of_le_of_lt (lintegral_mono_set hst) ht)
        (fun s t hs ht => lt_of_le_of_lt (lintegral_union_le _ _ _)
          (ENNReal.add_lt_top.2 ⟨hs, ht⟩)) (fun z hz => ?_)
      obtain ⟨V, hVo, hzV, hVU, hSv⟩ := hloc z (hK1U hz)
      obtain ⟨J, hJ⟩ := hSv l
      refine ⟨V, mem_nhdsWithin_of_mem_nhds (hVo.mem_nhds hzV), ?_⟩
      have e : H l ab =ᵐ[volume.restrict V] J ab :=
        word_unique hVo _ _ _ _
          (word_restrict hVo hUo hVU _ _ _ (hH l ab hab).2) (hJ ab hab).1
      refine lt_of_eq_of_lt (lintegral_congr_ae ?_) (sq_finite (hJ ab hab).2)
      filter_upwards [e] with y hy
      rw [hy]
    refine ne_top_of_le_ne_top ?_ (wsq_le_sq hδ (band_meas _ _) (s := R + 1)
      (fun y hy => hy.2.2.2.le) (H l ab))
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (lt_of_le_of_lt (lintegral_mono_set hbK) hfinK).ne
  have hall : ∀ (l : Fin B.n), ∀ ab ∈ chartMultiIndices k,
      ∫⁻ y in endPeriod M, wsq δ (H l ab) y < ⊤ := by
    intro l ab hab
    have hsplit : endPeriod M ⊆ band M (R + 1) ∪ endPeriod (R + 1) := by
      rintro y ⟨h1, h2, h3⟩
      rcases lt_or_le (y 1) (R + 1) with h4 | h4
      · exact Or.inl ⟨h1, h2, h3, h4⟩
      · exact Or.inr ⟨h1, h2, h4⟩
    refine lt_of_le_of_lt ((lintegral_mono_set hsplit).trans (lintegral_union_le _ _ _)) ?_
    exact ENNReal.add_lt_top.2 ⟨(hnear l ab hab).lt_top, (htail l ab hab).lt_top⟩
  refine ⟨H, fun l ab hab => ⟨?_, (hH l ab hab).1, ?_⟩, ?_⟩
  · exact word_restrict (isOpen_lt continuous_const cont1) hUo hsub _ _ _ (hH l ab hab).2
  · exact (hHm l ab hab).mono_measure (Measure.restrict_mono hsub le_rfl)
  · exact ENNReal.sum_lt_top.2 fun l _ => ENNReal.sum_lt_top.2 fun ab hab => hall l ab hab

end Tube

/-- Pardon C.1.6: tubes exist and the weighted tail condition is independent of them. -/
theorem floerTubeAnalysis : ImplicitAtlas.Full.EL.FloerTubeAnalysis := by
  constructor
  · intro T p
    obtain ⟨n, frame, hframe⟩ := Tube.Frame.floerLoopFrame T p.loop p.smooth
    exact Tube.Exp.floerTubeOfFrame T p n frame hframe
  · intro X hl b A B N M hN hM hA hB
    exact ⟨fun h => ⟨hB, Tube.tail_transfer X hl b A B N M hN hA hB h.2⟩,
      fun h => ⟨hA, Tube.tail_transfer X hl b B A M N hM hB hA h.2⟩⟩

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
end
