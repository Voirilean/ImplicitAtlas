import Mathlib
import ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison.Mollifier

/-!
# 2D Riemann grid quadrature and convolution derivative identity
-/

noncomputable section
open MeasureTheory Filter Metric Set ImplicitAtlas.Full.EL
open scoped Topology ContDiff BigOperators Convolution

namespace ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison

def box2D (R : ℝ) : Set PlaneCoord :=
  {x : PlaneCoord | x 0 ∈ Ico (-R) R ∧ x 1 ∈ Ico (-R) R}

def cell2D (R : ℝ) (N : ℕ) (a b : Fin N) : Set PlaneCoord :=
  let h := 2 * R / N
  {x : PlaneCoord |
    x 0 ∈ Ico (-R + (a : ℝ) * h) (-R + ((a : ℝ) + 1) * h) ∧
    x 1 ∈ Ico (-R + (b : ℝ) * h) (-R + ((b : ℝ) + 1) * h)}

def pt2D (R : ℝ) (N : ℕ) (a b : Fin N) : PlaneCoord :=
  let h := 2 * R / N
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-R + (a : ℝ) * h, -R + (b : ℝ) * h]

private lemma pt2D_zero (R : ℝ) (N : ℕ) (a b : Fin N) :
    pt2D R N a b 0 = -R + (a : ℝ) * (2 * R / N) := rfl

private lemma pt2D_one (R : ℝ) (N : ℕ) (a b : Fin N) :
    pt2D R N a b 1 = -R + (b : ℝ) * (2 * R / N) := rfl

private def planeToProdMeasEquiv : PlaneCoord ≃ᵐ ℝ × ℝ :=
  planeToCMeasEquiv.trans equivRealProdMeasEquiv

private lemma measurePreserving_planeToProd :
    MeasurePreserving planeToProdMeasEquiv volume (volume.prod volume) :=
  measurePreserving_equivRealProd.comp measurePreserving_planeToC

private lemma cell2D_eq_preimage (R : ℝ) (N : ℕ) (a b : Fin N) :
    let h := 2 * R / N
    cell2D R N a b = planeToProdMeasEquiv ⁻¹'
      (Ico (-R + (a : ℝ) * h) (-R + ((a : ℝ) + 1) * h) ×ˢ
       Ico (-R + (b : ℝ) * h) (-R + ((b : ℝ) + 1) * h)) := by
  ext x
  simp [cell2D, planeToProdMeasEquiv, equivRealProdMeasEquiv, planeToCMeasEquiv, planeToC]

private lemma measurableSet_cell2D (R : ℝ) (N : ℕ) (a b : Fin N) :
    MeasurableSet (cell2D R N a b) := by
  rw [cell2D_eq_preimage]
  exact planeToProdMeasEquiv.measurable (measurableSet_Ico.prod measurableSet_Ico)

private lemma volume_cell2D_toReal {R : ℝ} (hR : 0 < R) {N : ℕ} (hN : 0 < N) (a b : Fin N) :
    (volume (cell2D R N a b)).toReal = (2 * R / N) ^ 2 := by
  have hh : 0 ≤ 2 * R / N := by positivity
  rw [cell2D_eq_preimage,
    measurePreserving_planeToProd.measure_preimage
      (measurableSet_Ico.prod measurableSet_Ico).nullMeasurableSet,
    Measure.prod_prod, Real.volume_Ico, Real.volume_Ico]
  have h1 : (-R + ((a : ℝ) + 1) * (2 * R / N)) - (-R + (a : ℝ) * (2 * R / N)) = 2 * R / N := by ring
  have h2 : (-R + ((b : ℝ) + 1) * (2 * R / N)) - (-R + (b : ℝ) * (2 * R / N)) = 2 * R / N := by ring
  rw [h1, h2, ← ENNReal.ofReal_mul hh, ENNReal.toReal_ofReal (by positivity), sq]

private lemma volume_cell2D_lt_top (R : ℝ) (N : ℕ) (a b : Fin N) :
    volume (cell2D R N a b) < ⊤ := by
  rw [cell2D_eq_preimage,
    measurePreserving_planeToProd.measure_preimage
      (measurableSet_Ico.prod measurableSet_Ico).nullMeasurableSet,
    Measure.prod_prod, Real.volume_Ico, Real.volume_Ico]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

private lemma pairwiseDisjoint_cell2D {R : ℝ} (hR : 0 < R) {N : ℕ} (hN : 0 < N) :
    Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin N × Fin N)) : Set (Fin N × Fin N))
      (fun p => cell2D R N p.1 p.2) := by
  have hh : 0 < 2 * R / N := by positivity
  intro p _ q _ hpq
  rw [Function.onFun, Set.disjoint_left]
  intro x hxp hxq
  have hne : p.1 ≠ q.1 ∨ p.2 ≠ q.2 := by
    by_contra h; push_neg at h; exact hpq (Prod.ext h.1 h.2)
  rcases hne with h1 | h2
  · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h1) with hlt | hlt
    · have hle : ((p.1 : ℕ) : ℝ) + 1 ≤ ((q.1 : ℕ) : ℝ) := by exact_mod_cast hlt
      have : -R + ((p.1 : ℝ) + 1) * (2 * R / N) ≤ -R + (q.1 : ℝ) * (2 * R / N) := by nlinarith
      linarith [hxp.1.2, hxq.1.1]
    · have hle : ((q.1 : ℕ) : ℝ) + 1 ≤ ((p.1 : ℕ) : ℝ) := by exact_mod_cast hlt
      have : -R + ((q.1 : ℝ) + 1) * (2 * R / N) ≤ -R + (p.1 : ℝ) * (2 * R / N) := by nlinarith
      linarith [hxq.1.2, hxp.1.1]
  · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h2) with hlt | hlt
    · have hle : ((p.2 : ℕ) : ℝ) + 1 ≤ ((q.2 : ℕ) : ℝ) := by exact_mod_cast hlt
      have : -R + ((p.2 : ℝ) + 1) * (2 * R / N) ≤ -R + (q.2 : ℝ) * (2 * R / N) := by nlinarith
      linarith [hxp.2.2, hxq.2.1]
    · have hle : ((q.2 : ℕ) : ℝ) + 1 ≤ ((p.2 : ℕ) : ℝ) := by exact_mod_cast hlt
      have : -R + ((q.2 : ℝ) + 1) * (2 * R / N) ≤ -R + (p.2 : ℝ) * (2 * R / N) := by nlinarith
      linarith [hxq.2.2, hxp.2.1]

private lemma biUnion_cell2D {R : ℝ} (hR : 0 < R) {N : ℕ} (hN : 0 < N) :
    (⋃ p ∈ (Finset.univ : Finset (Fin N × Fin N)), cell2D R N p.1 p.2) = box2D R := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hh : 0 < 2 * R / N := by positivity
  have hRN : (N : ℝ) * (2 * R / N) = 2 * R := by field_simp
  ext x
  simp only [mem_iUnion, Finset.mem_univ, exists_true_left, box2D, mem_setOf_eq, cell2D, mem_Ico]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩
    have ha0 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg _
    have haN : (a : ℝ) + 1 ≤ N := by exact_mod_cast a.isLt
    have hb0 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg _
    have hbN : (b : ℝ) + 1 ≤ N := by exact_mod_cast b.isLt
    exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
  · rintro ⟨⟨hx0l, hx0u⟩, ⟨hx1l, hx1u⟩⟩
    have h0_nn : 0 ≤ (x 0 + R) / (2 * R / N) := div_nonneg (by linarith) hh.le
    have h1_nn : 0 ≤ (x 1 + R) / (2 * R / N) := div_nonneg (by linarith) hh.le
    have h0_lt : (x 0 + R) / (2 * R / N) < N := by rw [div_lt_iff₀ hh]; linarith
    have h1_lt : (x 1 + R) / (2 * R / N) < N := by rw [div_lt_iff₀ hh]; linarith
    let a : Fin N := ⟨Nat.floor ((x 0 + R) / (2 * R / N)), (Nat.floor_lt h0_nn).mpr h0_lt⟩
    let b : Fin N := ⟨Nat.floor ((x 1 + R) / (2 * R / N)), (Nat.floor_lt h1_nn).mpr h1_lt⟩
    refine ⟨⟨a, b⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · dsimp only [a]; linarith [(le_div_iff₀ hh).mp (Nat.floor_le h0_nn)]
    · dsimp only [a]; linarith [(div_lt_iff₀ hh).mp (Nat.lt_floor_add_one ((x 0 + R) / (2 * R / N)))]
    · dsimp only [b]; linarith [(le_div_iff₀ hh).mp (Nat.floor_le h1_nn)]
    · dsimp only [b]; linarith [(div_lt_iff₀ hh).mp (Nat.lt_floor_add_one ((x 1 + R) / (2 * R / N)))]

lemma dist_pt2D_le {R : ℝ} (hR : 0 < R) {N : ℕ} (hN : 0 < N) {a b : Fin N}
    {x : PlaneCoord} (hx : x ∈ cell2D R N a b) :
    dist x (pt2D R N a b) ≤ Real.sqrt 2 * (2 * R / N) := by
  have hh : 0 ≤ 2 * R / N := by positivity
  have hprod : 0 ≤ Real.sqrt 2 * (2 * R / N) := mul_nonneg (Real.sqrt_nonneg 2) hh
  rw [dist_eq_norm]
  have hsq : ‖x - pt2D R N a b‖ ^ 2 ≤ (Real.sqrt 2 * (2 * R / N)) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    have h0 : ‖(x - pt2D R N a b) 0‖ ≤ 2 * R / N := by
      simp only [PiLp.sub_apply, pt2D_zero, Real.norm_eq_abs]
      rw [abs_le]; constructor <;> linarith [hx.1.1, hx.1.2]
    have h1 : ‖(x - pt2D R N a b) 1‖ ≤ 2 * R / N := by
      simp only [PiLp.sub_apply, pt2D_one, Real.norm_eq_abs]
      rw [abs_le]; constructor <;> linarith [hx.2.1, hx.2.2]
    have hs0 : ‖(x - pt2D R N a b) 0‖ ^ 2 ≤ (2 * R / N) ^ 2 := by
      nlinarith [norm_nonneg ((x - pt2D R N a b) 0)]
    have hs1 : ‖(x - pt2D R N a b) 1‖ ^ 2 ≤ (2 * R / N) ^ 2 := by
      nlinarith [norm_nonneg ((x - pt2D R N a b) 1)]
    have hrt : (Real.sqrt 2 * (2 * R / N)) ^ 2 = 2 * (2 * R / N) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
    linarith
  nlinarith [norm_nonneg (x - pt2D R N a b)]

lemma riemann_sum_error {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {R : ℝ} (hR : 0 < R) {N : ℕ} (hN : 0 < N) {F : PlaneCoord → E}
    (hF : Integrable F) (hsupp : ∀ x, x ∉ box2D R → F x = 0) {η : ℝ} (_hη : 0 ≤ η)
    (hbd : ∀ p : Fin N × Fin N, ∀ x ∈ cell2D R N p.1 p.2, ‖F x - F (pt2D R N p.1 p.2)‖ ≤ η) :
    ‖(∫ x, F x) - ∑ p : Fin N × Fin N, ((2 * R / N) ^ 2 : ℝ) • F (pt2D R N p.1 p.2)‖ ≤
      (2 * R) ^ 2 * η := by
  have hint_eq : ∫ x, F x = ∑ p : Fin N × Fin N, ∫ x in cell2D R N p.1 p.2, F x := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp, ← biUnion_cell2D hR hN,
      integral_finset_biUnion _ (fun p _ => measurableSet_cell2D R N p.1 p.2)
        (pairwiseDisjoint_cell2D hR hN) (fun p _ => hF.integrableOn)]
  have hsub : (∫ x, F x) - ∑ p : Fin N × Fin N, ((2 * R / N) ^ 2 : ℝ) • F (pt2D R N p.1 p.2) =
      ∑ p : Fin N × Fin N, ∫ x in cell2D R N p.1 p.2, (F x - F (pt2D R N p.1 p.2)) := by
    rw [hint_eq, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← volume_cell2D_toReal hR hN p.1 p.2, ← setIntegral_const,
      integral_sub hF.integrableOn (integrableOn_const.mpr (Or.inr (volume_cell2D_lt_top R N p.1 p.2)))]
  rw [hsub]
  calc ‖∑ p : Fin N × Fin N, ∫ x in cell2D R N p.1 p.2, (F x - F (pt2D R N p.1 p.2))‖
      ≤ ∑ p : Fin N × Fin N, ‖∫ x in cell2D R N p.1 p.2, (F x - F (pt2D R N p.1 p.2))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ p : Fin N × Fin N, ∫ x in cell2D R N p.1 p.2, ‖F x - F (pt2D R N p.1 p.2)‖ :=
        Finset.sum_le_sum fun p _ => norm_integral_le_integral_norm _
    _ ≤ ∑ p : Fin N × Fin N, ((2 * R / N) ^ 2 * η) := by
        refine Finset.sum_le_sum fun p _ => ?_
        have hvol := volume_cell2D_lt_top R N p.1 p.2
        calc ∫ x in cell2D R N p.1 p.2, ‖F x - F (pt2D R N p.1 p.2)‖
            ≤ ∫ _x in cell2D R N p.1 p.2, η :=
              setIntegral_mono_on (hF.integrableOn.sub (integrableOn_const.mpr (Or.inr hvol))).norm
                (integrableOn_const.mpr (Or.inr hvol)) (measurableSet_cell2D R N p.1 p.2)
                (fun x hx => hbd p x hx)
          _ = (2 * R / N) ^ 2 * η := by
              rw [setIntegral_const, smul_eq_mul, volume_cell2D_toReal hR hN p.1 p.2]
    _ = (2 * R) ^ 2 * η := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
        have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
        push_cast; field_simp; ring

private lemma fderiv_conv_right_r_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {g : PlaneCoord → ℝ} {h : PlaneCoord → E}
    (hg : Continuous g) (hgs : HasCompactSupport g) (hh : ContDiff ℝ 1 h)
    (hhs : HasCompactSupport h) (y v : PlaneCoord) :
    fderiv ℝ (g ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h) y v =
      ∫ x, g x • fderiv ℝ h (y - x) v := by
  have hf := hhs.hasFDerivAt_convolution_right (μ := volume)
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E) hg.locallyIntegrable hh y
  rw [hf.fderiv, convolution_def]
  have hint : Integrable (fun x =>
      (ContinuousLinearMap.precompR PlaneCoord (ContinuousLinearMap.lsmul ℝ ℝ))
        (g x) (fderiv ℝ h (y - x))) := by
    refine (((ContinuousLinearMap.precompR PlaneCoord
      (ContinuousLinearMap.lsmul ℝ ℝ)).continuous.comp hg).clm_apply
      ((hh.continuous_fderiv le_rfl).comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport ?_
    exact HasCompactSupport.of_support_subset_isCompact hgs
      (fun x hx => subset_tsupport _ (fun h0 => hx (by simp [h0])))
  let ev := ContinuousLinearMap.apply ℝ E v
  change ev (∫ x, (ContinuousLinearMap.precompR PlaneCoord (ContinuousLinearMap.lsmul ℝ ℝ))
    (g x) (fderiv ℝ h (y - x))) = _
  rw [← ev.integral_comp_comm hint]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp [ev, ContinuousLinearMap.precompR_apply]

private lemma iteratedFDeriv_conv_left_real {g : PlaneCoord → ℝ} {ρ : PlaneCoord → ℂ}
    (hg : Continuous g) (hgs : HasCompactSupport g)
    (hρ : ContDiff ℝ ∞ ρ) (hρs : HasCompactSupport ρ) :
    ∀ (j : ℕ) (y : PlaneCoord),
      iteratedFDeriv ℝ j (g ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ρ) y =
        ∫ x, g x • iteratedFDeriv ℝ j ρ (y - x) := by
  intro j
  induction j with
  | zero =>
    intro y; ext m
    rw [iteratedFDeriv_zero_apply, convolution_def]
    let evalM := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => PlaneCoord) ℂ m
    have hint : Integrable (fun x => g x • iteratedFDeriv ℝ 0 ρ (y - x)) :=
      (hg.smul ((hρ.continuous_iteratedFDeriv (by exact_mod_cast le_top)).comp
        (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport hgs.smul_right
    change ∫ x, g x • ρ (y - x) = evalM (∫ x, g x • iteratedFDeriv ℝ 0 ρ (y - x))
    rw [← evalM.integral_comp_comm hint]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp [evalM, iteratedFDeriv_zero_apply]
  | succ j ih =>
    intro y
    have hfun : iteratedFDeriv ℝ j (g ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ρ) =
        (g ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] iteratedFDeriv ℝ j ρ) := by
      funext u; rw [ih u, convolution_def]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [ContinuousLinearMap.lsmul_apply]
    have hρj : ContDiff ℝ 1 (iteratedFDeriv ℝ j ρ) :=
      hρ.iteratedFDeriv_right (by exact_mod_cast le_top)
    have hρjs : HasCompactSupport (iteratedFDeriv ℝ j ρ) := hρs.iteratedFDeriv j
    ext m
    rw [iteratedFDeriv_succ_apply_left, hfun, fderiv_conv_right_r_apply hg hgs hρj hρjs y (m 0)]
    let evalT := ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => PlaneCoord) ℂ (Fin.tail m)
    let evalM := ContinuousMultilinearMap.apply ℝ (fun _ : Fin (j + 1) => PlaneCoord) ℂ m
    have hint1 : Integrable (fun x => g x • fderiv ℝ (iteratedFDeriv ℝ j ρ) (y - x) (m 0)) :=
      (hg.smul (((hρj.continuous_fderiv le_rfl).comp (continuous_const.sub continuous_id)).clm_apply
        continuous_const)).integrable_of_hasCompactSupport hgs.smul_right
    have hint2 : Integrable (fun x => g x • iteratedFDeriv ℝ (j + 1) ρ (y - x)) :=
      (hg.smul ((hρ.continuous_iteratedFDeriv (by exact_mod_cast le_top)).comp
        (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport hgs.smul_right
    change evalT (∫ x, g x • fderiv ℝ (iteratedFDeriv ℝ j ρ) (y - x) (m 0)) =
      evalM (∫ x, g x • iteratedFDeriv ℝ (j + 1) ρ (y - x))
    rw [← evalT.integral_comp_comm hint1, ← evalM.integral_comp_comm hint2]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [evalT, evalM, ContinuousMultilinearMap.apply_apply,
      ContinuousMultilinearMap.smul_apply, iteratedFDeriv_succ_apply_left]

set_option maxHeartbeats 400000 in
lemma iteratedFDeriv_moll_conv_left {ε : ℝ} (hε : 0 < ε) {g : PlaneCoord → ℂ}
    (hg : Continuous g) (hgs : HasCompactSupport g) :
    ∀ (j : ℕ) (y : PlaneCoord),
      iteratedFDeriv ℝ j (fun u => ∫ x, g x * (radMoll ε (x - u) : ℂ)) y =
        ∫ x, g x • iteratedFDeriv ℝ j (fun z => (radMoll ε z : ℂ)) (y - x) := by
  let gRe : PlaneCoord → ℝ := fun x => (g x).re
  let gIm : PlaneCoord → ℝ := fun x => (g x).im
  have hgRe : Continuous gRe := Complex.continuous_re.comp hg
  have hgIm : Continuous gIm := Complex.continuous_im.comp hg
  have hgsRe : HasCompactSupport gRe := hgs.comp_left Complex.zero_re
  have hgsIm : HasCompactSupport gIm := hgs.comp_left Complex.zero_im
  let ρ : PlaneCoord → ℂ := fun z => (radMoll ε z : ℂ)
  have hρ : ContDiff ℝ ∞ ρ := Complex.ofRealCLM.contDiff.comp (radMoll_contDiff ε)
  have hρs : HasCompactSupport ρ := (radMoll_hasCompactSupport hε).comp_left Complex.ofReal_zero
  let FRe : PlaneCoord → ℂ := gRe ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ρ
  let FIm : PlaneCoord → ℂ := gIm ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ρ
  have hFRe_cd : ContDiff ℝ ∞ FRe :=
    hρs.contDiff_convolution_right (μ := volume)
      (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ) hgRe.locallyIntegrable hρ
  have hFIm_cd : ContDiff ℝ ∞ FIm :=
    hρs.contDiff_convolution_right (μ := volume)
      (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ) hgIm.locallyIntegrable hρ
  have hsplit : (fun u => ∫ x, g x * (radMoll ε (x - u) : ℂ)) =
      FRe + Complex.I • FIm := by
    funext u
    have h1 : Integrable (fun x => (gRe x : ℂ) * (radMoll ε (x - u) : ℂ)) :=
      ((Complex.continuous_ofReal.comp hgRe).mul
        (hρ.continuous.comp (continuous_id.sub continuous_const))).integrable_of_hasCompactSupport
        ((hgsRe.comp_left Complex.ofReal_zero).mul_right)
    have h2 : Integrable (fun x => (gIm x : ℂ) * (radMoll ε (x - u) : ℂ)) :=
      ((Complex.continuous_ofReal.comp hgIm).mul
        (hρ.continuous.comp (continuous_id.sub continuous_const))).integrable_of_hasCompactSupport
        ((hgsIm.comp_left Complex.ofReal_zero).mul_right)
    have hFRe_u : FRe u = ∫ x, (gRe x : ℂ) * (radMoll ε (x - u) : ℂ) := by
      simp only [FRe, convolution_def]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [ContinuousLinearMap.lsmul_apply, Complex.real_smul, ρ]
      rw [← radMoll_symm ε (x - u), neg_sub]
    have hFIm_u : FIm u = ∫ x, (gIm x : ℂ) * (radMoll ε (x - u) : ℂ) := by
      simp only [FIm, convolution_def]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [ContinuousLinearMap.lsmul_apply, Complex.real_smul, ρ]
      rw [← radMoll_symm ε (x - u), neg_sub]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hFRe_u, hFIm_u]
    rw [← integral_mul_left, ← integral_add h1 (h2.const_mul Complex.I)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have hgx : g x = (gRe x : ℂ) + (gIm x : ℂ) * Complex.I := (Complex.re_add_im (g x)).symm
    dsimp only
    rw [hgx]; ring
  have hFIm_smul : ContDiff ℝ ∞ (Complex.I • FIm) := by
    simpa only [Pi.smul_def, smul_eq_mul] using contDiff_const.mul hFIm_cd
  intro j y
  rw [hsplit, iteratedFDeriv_add_apply (hFRe_cd.of_le (by exact_mod_cast le_top))
      (hFIm_smul.of_le (by exact_mod_cast le_top)),
    iteratedFDeriv_const_smul_apply (hFIm_cd.contDiffAt.of_le (by exact_mod_cast le_top)),
    iteratedFDeriv_conv_left_real hgRe hgsRe hρ hρs j y,
    iteratedFDeriv_conv_left_real hgIm hgsIm hρ hρs j y]
  have hintRe : Integrable (fun x => gRe x • iteratedFDeriv ℝ j ρ (y - x)) :=
    (hgRe.smul ((hρ.continuous_iteratedFDeriv (by exact_mod_cast le_top)).comp
      (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport hgsRe.smul_right
  have hintIm : Integrable (fun x => gIm x • iteratedFDeriv ℝ j ρ (y - x)) :=
    (hgIm.smul ((hρ.continuous_iteratedFDeriv (by exact_mod_cast le_top)).comp
      (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport hgsIm.smul_right
  have hintIm' : Integrable (fun x => Complex.I • (gIm x • iteratedFDeriv ℝ j ρ (y - x))) :=
    hintIm.smul Complex.I
  rw [← integral_smul, ← integral_add hintRe hintIm']
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  ext m
  simp only [ContinuousMultilinearMap.add_apply, ContinuousMultilinearMap.smul_apply,
    Complex.real_smul, smul_eq_mul]
  have hgx : g x = (gRe x : ℂ) + (gIm x : ℂ) * Complex.I := (Complex.re_add_im (g x)).symm
  conv_rhs => rw [hgx]
  ring

end ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison
end
