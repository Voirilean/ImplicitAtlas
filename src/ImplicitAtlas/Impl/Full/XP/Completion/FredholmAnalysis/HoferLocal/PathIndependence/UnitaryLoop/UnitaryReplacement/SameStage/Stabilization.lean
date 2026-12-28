import ImplicitAtlas.Specs.Full.EL.FloerSectionModels
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence.FamilyOps
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Inclusion.Dense
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.Mult.Local
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Correction.Basic
import ImplicitAtlas.Impl.Full.EL.SobolevChartCalculus.MatrixMultiplier.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.SameStage.PointEval

/-!
# Compactly supported target stabilizations and norm continuity from local `W^{k-1,2}` convergence

For any `FloerTargetModel x Y` (with `x.raw.k ≥ 6`, `0 < x.raw.δ`):

1. `compactSupportTarget m`: the submodule of `Y` admitting representatives vanishing for `|y 1| ≥ R`.
2. `dense_compactSupportTarget`: `compactSupportTarget m` is dense in `Y`, proved by axial tail
   cutoff `axialCut R` and dominated convergence on the weighted tail integrals.
3. `exists_compactSupport_stabilization`: every Fredholm operator `D : W →L[ℝ] Y` admits a
   surjective stabilization `L : Aux n →ₗ[ℝ] Y` with range in `compactSupportTarget m`.
4. `tendsto_target_of_local_matrix_tendsto`: if a family of target fibre automorphisms `b s`
   converges to `id` in `W^{k-1,2}(P.region)` on every `FloerPatch P`, then its induced action
   `B s v → v` in `Y` for every `v ∈ compactSupportTarget m`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.SameStage

open Filter Topology Set MeasureTheory Metric
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Inclusion
  (tailFn contDiff_tailFn tailFn_eq_zero exists_derK_tail productJet_uniform)
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op
  (IsWordJet evalTerms termsXY termsY stepTerms smooth_termsXY index_termsXY evalTerms_aemeasurable)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Correction
  (uniform_auxiliary)
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus (matrixMultiplier)
open ImplicitAtlas.Full.EL.Impl.SobolevChartBanach (lintegral_nnnorm_rpow_eq)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.Mult
  (local_continuity matLin entries matLin_entries)
open scoped Manifold ContDiff ENNReal

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000

private theorem measurableSet_endPeriod (N : ℝ) : MeasurableSet (endPeriod N) := by
  have h0 : Measurable (fun y : PlaneCoord => y 0) :=
    (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.measurable
  have h1 : Measurable (fun y : PlaneCoord => y 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.measurable
  have heq : endPeriod N = ((fun y : PlaneCoord => y 0) ⁻¹' Set.Ico 0 1) ∩
      ((fun y : PlaneCoord => y 1) ⁻¹' Set.Ici N) := by
    ext y; simp [endPeriod, Set.mem_Ico, Set.mem_Ici, and_assoc]
  rw [heq]
  exact (measurableSet_Ico.preimage h0).inter (measurableSet_Ici.preimage h1)

section AxialCutoff

/-- Smooth `1`-periodic axial cutoff: `1` for `|y 1| ≤ R` and `0` for `|y 1| ≥ R + 1`. -/
def axialCut (R : ℝ) (y : PlaneCoord) : ℝ :=
  (1 - Real.smoothTransition (y 1 - R)) * (1 - Real.smoothTransition (-y 1 - R))

theorem contDiff_axialCut (R : ℝ) : ContDiff ℝ (∞ : WithTop ℕ∞) (axialCut R) := by
  have h1 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun y : PlaneCoord => y 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff
  have ha : ContDiff ℝ (∞ : WithTop ℕ∞) (fun y : PlaneCoord => 1 - Real.smoothTransition (y 1 - R)) :=
    contDiff_const.sub (Real.smoothTransition.contDiff.comp (h1.sub contDiff_const))
  have hb : ContDiff ℝ (∞ : WithTop ℕ∞) (fun y : PlaneCoord => 1 - Real.smoothTransition (-y 1 - R)) :=
    contDiff_const.sub (Real.smoothTransition.contDiff.comp (h1.neg.sub contDiff_const))
  exact ha.mul hb

theorem axialCut_periodic (R : ℝ) (y : PlaneCoord) : axialCut R (y + planeDir 0) = axialCut R y := by
  have h : (y + planeDir 0 : PlaneCoord) 1 = y 1 := by simp [planeDir]
  simp only [axialCut, h]

theorem axialCut_eq_one {R : ℝ} {y : PlaneCoord} (hy : |y 1| ≤ R) : axialCut R y = 1 := by
  rw [abs_le] at hy
  have h1 : Real.smoothTransition (y 1 - R) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have h2 : Real.smoothTransition (-y 1 - R) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  simp [axialCut, h1, h2]

theorem axialCut_eq_zero {R : ℝ} {y : PlaneCoord} (hy : R + 1 ≤ |y 1|) : axialCut R y = 0 := by
  rcases le_abs.mp hy with h | h
  · have h1 : Real.smoothTransition (y 1 - R) = 1 :=
      Real.smoothTransition.one_of_one_le (by linarith)
    simp [axialCut, h1]
  · have h2 : Real.smoothTransition (-y 1 - R) = 1 :=
      Real.smoothTransition.one_of_one_le (by linarith)
    simp [axialCut, h2]

theorem one_sub_axialCut_reflect (b : Bool) {R N : ℝ} (hN : 0 ≤ N) (hNR : N ≤ R)
    {y : PlaneCoord} (hy : N ≤ y 1) :
    1 - axialCut R (reflectAt b y) = Real.smoothTransition (y 1 - R) := by
  cases b with
  | true =>
    change 1 - axialCut R y = Real.smoothTransition (y 1 - R)
    have h2 : Real.smoothTransition (-y 1 - R) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    simp [axialCut, h2]
  | false =>
    have h1 : (reflectAt false y) 1 = -(y 1) := by
      simp [reflectAt, planeDir]; ring
    have ha : Real.smoothTransition (-(y 1) - R) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    simp only [axialCut, h1, ha, sub_zero, one_mul, neg_neg, sub_sub_cancel]

private theorem volume_y1_eq_zero (N : ℝ) : volume {y : PlaneCoord | y 1 = N} = 0 := by
  let S : Submodule ℝ PlaneCoord := LinearMap.ker (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).toLinearMap
  have hSne : S ≠ ⊤ := by
    intro htop
    have hmem : planeDir 1 ∈ S := htop.symm ▸ Submodule.mem_top
    have h1 : (planeDir 1 : PlaneCoord) 1 = 0 := hmem
    simp [planeDir] at h1
  have heq : {y : PlaneCoord | y 1 = N} = (fun y : PlaneCoord => y + -(N • planeDir 1)) ⁻¹' (S : Set PlaneCoord) := by
    ext y
    change y 1 = N ↔ (y + -(N • planeDir 1)) 1 = 0
    have h1 : (y + -(N • planeDir 1) : PlaneCoord) 1 = y 1 - N := by
      simp [planeDir, sub_eq_add_neg]
    rw [h1, sub_eq_zero]
  rw [heq, measure_preimage_add_right]
  exact Measure.addHaar_submodule volume S hSne

private theorem endPeriod_ae_mem_endStrip (N : ℝ) :
    ∀ᵐ y ∂(volume.restrict (endPeriod N)), y ∈ endStrip N := by
  have hsub : {y : PlaneCoord | ¬ y ∈ endStrip N} ∩ endPeriod N ⊆ {y : PlaneCoord | y 1 = N} := by
    rintro y ⟨hns, _, _, hle⟩
    have hnotlt : ¬ N < y 1 := hns
    show y 1 = N
    linarith
  rw [ae_iff, Measure.restrict_apply' (measurableSet_endPeriod N)]
  exact measure_mono_null hsub (volume_y1_eq_zero N)

private theorem restrict_endPeriod_le_endStrip (N : ℝ) :
    volume.restrict (endPeriod N) ≤ volume.restrict (endStrip N) := by
  rw [Measure.le_iff']
  intro s
  have hsub : s ∩ endPeriod N ⊆ (s ∩ endStrip N) ∪ {y : PlaneCoord | y 1 = N} := by
    rintro y ⟨hys, _, _, hle⟩
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact Or.inl ⟨hys, hlt⟩
    · exact Or.inr heq.symm
  have hSo : MeasurableSet (endStrip N) :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).measurableSet
  rw [Measure.restrict_apply' (measurableSet_endPeriod N), Measure.restrict_apply' hSo]
  calc volume (s ∩ endPeriod N) ≤ volume ((s ∩ endStrip N) ∪ {y : PlaneCoord | y 1 = N}) := measure_mono hsub
    _ ≤ volume (s ∩ endStrip N) + volume {y : PlaneCoord | y 1 = N} := measure_union_le _ _
    _ = volume (s ∩ endStrip N) := by rw [volume_y1_eq_zero N, add_zero]

private theorem tailFn_pos_zero (R : ℝ) (y : PlaneCoord) :
    tailFn EndDirection.positive 0 R y = Real.smoothTransition (y 1 - R) := by
  unfold tailFn
  have h : (EndDirection.positive.region 0).distance y = y 1 := by
    simp [EndDirection.region, CylinderRegion.distance]
  rw [h]

private theorem two_exp' : IsSobolevExponent (2 : ℝ≥0∞) := ⟨by norm_num, by norm_num⟩

/-- Dominated convergence for weighted Floer tail norms under smooth axial cutoffs. -/
theorem floerTailNorm_cutoff_tendsto {n m : ℕ} (_hm : 1 ≤ m) {δ N : ℝ}
    {f : PlaneCoord → Fin n → ℝ} (hf : IsFloerTail m δ N f) :
    Tendsto (fun R : ℕ => floerTailNorm m δ N
      (fun y => (Real.smoothTransition (y 1 - (R : ℝ))) • f y)) atTop (𝓝 0) := by
  obtain ⟨G, hG, hfin⟩ := hf
  obtain ⟨K, hK, hder⟩ := exists_derK_tail EndDirection.positive 0 m
  let μ : Measure PlaneCoord := volume.restrict (endPeriod N)
  have hSo : IsOpen (endStrip N) := isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous
  have hsm : ∀ (R : ℝ), ∀ r : ℕ, ContDiffOn ℝ r (tailFn EndDirection.positive 0 R) (endStrip N) :=
    fun R r => ((contDiff_tailFn EndDirection.positive 0 R).of_le (by exact_mod_cast le_top)).contDiffOn
  -- Construct the product jet `H R i ab`
  let H : ℕ → Fin n → ℕ × ℕ → PlaneCoord → ℝ := fun R i ab =>
    evalTerms (termsXY (tailFn EndDirection.positive 0 (R : ℝ)) ab.2 ab.1) (G i)
  have hstrip_le : μ ≤ volume.restrict (endStrip N) := restrict_endPeriod_le_endStrip N
  -- Show `H R` is a valid `FloerTailJet` for `tailFn * f`
  have hjet : ∀ R : ℕ, FloerTailJet m N
      (fun y => (Real.smoothTransition (y 1 - (R : ℝ))) • f y) (H R) := by
    intro R i ab hab
    have hword : IsWordJet (endStrip N) m (fun y => f y i) (G i) := by
      intro ab' hab'
      exact (hG i ab' hab').1
    have hmul := IsWordJet.mul hSo hword (hsm (R : ℝ)) ab hab
    have hfn_eq : (fun y => tailFn EndDirection.positive 0 (R : ℝ) y * f y i) =
        fun y => ((Real.smoothTransition (y 1 - (R : ℝ))) • f y) i := by
      funext y
      rw [tailFn_pos_zero, Pi.smul_apply, smul_eq_mul]
    rw [hfn_eq] at hmul
    refine ⟨hmul, ?_, ?_⟩
    · -- Periodicity of `H R i ab`
      intro y
      -- Every term in `termsXY` is periodic in `planeDir 0`
      have hper_tail : ∀ t ∈ termsXY (tailFn EndDirection.positive 0 (R : ℝ)) ab.2 ab.1,
          Function.Periodic t.1 (planeDir 0) := by
        have hper_step : ∀ (a : PlaneCoord → ℝ), Function.Periodic a (planeDir 0) →
            ∀ v : PlaneCoord, Function.Periodic (fun x => fderiv ℝ a x v) (planeDir 0) := by
          intro a ha v x
          have heq : (fun z => a (z + planeDir 0)) = a := funext ha
          have h1 := fderiv_comp_add_right (𝕜 := ℝ) (f := a) (x := x) (planeDir 0)
          rw [heq] at h1
          exact congrArg (fun L : PlaneCoord →L[ℝ] ℝ => L v) h1.symm
        -- Induct via `termsXY`
        have hbase : Function.Periodic (tailFn EndDirection.positive 0 (R : ℝ)) (planeDir 0) := by
          intro z
          simp only [tailFn_pos_zero]
          have : (z + planeDir 0 : PlaneCoord) 1 = z 1 := by simp [planeDir]
          rw [this]
        have hY : ∀ j, ∀ t ∈ termsY
            (tailFn EndDirection.positive 0 (R : ℝ)) j, Function.Periodic t.1 (planeDir 0) := by
          intro j
          induction j with
          | zero =>
            intro t ht
            simp only [termsY, List.mem_singleton] at ht
            subst ht
            exact hbase
          | succ j ih =>
            intro t ht
            simp only [termsY, stepTerms, List.mem_append, List.mem_map] at ht
            rcases ht with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
            · exact ih s hs
            · exact hper_step s.1 (ih s hs) _
        have hXY : ∀ i' j', ∀ t ∈ termsXY (tailFn EndDirection.positive 0 (R : ℝ)) j' i',
            Function.Periodic t.1 (planeDir 0) := by
          intro i' j'
          induction i' with
          | zero => exact hY j'
          | succ i' ih =>
            intro t ht
            simp only [termsXY, stepTerms, List.mem_append, List.mem_map] at ht
            rcases ht with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
            · exact ih s hs
            · exact hper_step s.1 (ih s hs) _
        exact hXY ab.1 ab.2
      unfold H evalTerms
      congr 1
      refine List.map_congr_left fun t ht => ?_
      have hi := index_termsXY (tailFn EndDirection.positive 0 (R : ℝ)) ab.2 ab.1 t ht
      have hmem : t.2 ∈ chartMultiIndices m := by
        rw [ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization.extMem_idx] at hab ⊢
        omega
      rw [hper_tail t ht y, (hG i t.2 hmem).2.1 y]
    · -- `AEStronglyMeasurable` on `endStrip N`
      refine evalTerms_aemeasurable
        hSo.measurableSet _
        (fun t ht => (smooth_termsXY hSo (hsm (R : ℝ)) ab.2 ab.1 t ht 0).continuousOn) (G i)
        fun t ht => ?_
      have hi := index_termsXY (tailFn EndDirection.positive 0 (R : ℝ)) ab.2 ab.1 t ht
      have hmem : t.2 ∈ chartMultiIndices m := by
        rw [ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization.extMem_idx] at hab ⊢
        omega
      exact (hG i t.2 hmem).2.2
  -- Pointwise bound by integrable dominating function on `endPeriod N`
  have hdom_fin : ∀ i : Fin n,
      (∫⁻ y in endPeriod N, ENNReal.ofReal
        ((2 ^ m * (K * ∑ cd ∈ chartMultiIndices m, |G i cd y|)) ^ 2 *
          Real.exp (2 * δ * y 1))) < ⊤ := by
    intro i
    -- `(|∑ cd|)^2 ≤ card * ∑ (G i cd)^2`
    set c : ℝ := (2 ^ m * K) ^ 2 * ((chartMultiIndices m).card : ℝ)
    have hle_pt : ∀ y : PlaneCoord,
        ENNReal.ofReal ((2 ^ m * (K * ∑ cd ∈ chartMultiIndices m, |G i cd y|)) ^ 2 *
          Real.exp (2 * δ * y 1)) ≤
        ENNReal.ofReal c * ∑ cd ∈ chartMultiIndices m,
          ENNReal.ofReal ((G i cd y) ^ 2 * Real.exp (2 * δ * y 1)) := by
      intro y
      have hcs : (∑ cd ∈ chartMultiIndices m, |G i cd y|) ^ 2 ≤
          ((chartMultiIndices m).card : ℝ) * ∑ cd ∈ chartMultiIndices m, (G i cd y) ^ 2 := by
        have := sq_sum_le_card_mul_sum_sq (s := chartMultiIndices m) (f := fun cd => |G i cd y|)
        simpa only [sq_abs] using this
      have hmul : (2 ^ m * (K * ∑ cd ∈ chartMultiIndices m, |G i cd y|)) ^ 2 *
          Real.exp (2 * δ * y 1) ≤
          c * ∑ cd ∈ chartMultiIndices m, ((G i cd y) ^ 2 * Real.exp (2 * δ * y 1)) := by
        rw [← Finset.sum_mul]
        have h1 : (2 ^ m * (K * ∑ cd ∈ chartMultiIndices m, |G i cd y|)) ^ 2 =
            (2 ^ m * K) ^ 2 * (∑ cd ∈ chartMultiIndices m, |G i cd y|) ^ 2 := by ring
        rw [h1]
        have he := (Real.exp_pos (2 * δ * y 1)).le
        have h2 : (2 ^ m * K) ^ 2 * (∑ cd ∈ chartMultiIndices m, |G i cd y|) ^ 2 ≤
            c * ∑ cd ∈ chartMultiIndices m, (G i cd y) ^ 2 := by
          dsimp only [c]
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_right h2 he
      refine (ENNReal.ofReal_le_ofReal hmul).trans ?_
      rw [ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_sum_of_nonneg fun cd _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le]
    refine lt_of_le_of_lt (lintegral_mono hle_pt) ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finset_sum']
    · refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
      exact lt_of_le_of_lt
        (Finset.single_le_sum (f := fun j => ∑ ab ∈ chartMultiIndices m,
          ∫⁻ y in endPeriod N, ENNReal.ofReal ((G j ab y) ^ 2 * Real.exp (2 * δ * y 1)))
          (fun _ _ => zero_le _) (Finset.mem_univ i)) hfin
    · intro cd hcd
      have hmeas := ((hG i cd hcd).2.2.mono_measure hstrip_le).aemeasurable
      exact ((hmeas.pow_const 2).mul
        ((Real.continuous_exp.comp (continuous_const.mul (EuclideanSpace.proj (1 : Fin 2)).continuous)
          ).measurable.aemeasurable)).ennreal_ofReal
  -- Uniform domination bound for every `(i, ab, R)`
  have hbound : ∀ (i : Fin n) (ab : ℕ × ℕ), ab ∈ chartMultiIndices m → ∀ R : ℕ, ∀ᵐ y ∂μ,
      ENNReal.ofReal ((H R i ab y) ^ 2 * Real.exp (2 * δ * y 1)) ≤
      ENNReal.ofReal ((2 ^ m * (K * ∑ cd ∈ chartMultiIndices m, |G i cd y|)) ^ 2 *
        Real.exp (2 * δ * y 1)) := by
    intro i ab hab R
    filter_upwards [endPeriod_ae_mem_endStrip N] with y hyS
    have hu := productJet_uniform hSo (hsm (R : ℝ)) hK
      (fun r hr x _ => hder (R : ℝ) r hr x (mem_univ _)) hab (G i) hyS
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    have hsq : (H R i ab y) ^ 2 ≤ (2 ^ m * (K * ∑ cd ∈ chartMultiIndices m, |G i cd y|)) ^ 2 := by
      rw [← sq_abs (H R i ab y)]
      exact pow_le_pow_left₀ (abs_nonneg _) hu 2
    exact hsq
  -- Dominated convergence for each `(i, ab)`
  have hterm_tendsto : ∀ (i : Fin n) (ab : ℕ × ℕ), ab ∈ chartMultiIndices m →
      Tendsto (fun R : ℕ => ∫⁻ y in endPeriod N,
        ENNReal.ofReal ((H R i ab y) ^ 2 * Real.exp (2 * δ * y 1))) atTop (𝓝 0) := by
    intro i ab hab
    have hmeas_H : ∀ R : ℕ, AEMeasurable
        (fun y => ENNReal.ofReal ((H R i ab y) ^ 2 * Real.exp (2 * δ * y 1))) μ := fun R =>
      (((hjet R i ab hab).2.2.mono_measure hstrip_le
        ).aemeasurable.pow_const 2 |>.mul
        ((Real.continuous_exp.comp (continuous_const.mul (EuclideanSpace.proj (1 : Fin 2)).continuous)
          ).measurable.aemeasurable)).ennreal_ofReal
    have hpt_zero : ∀ᵐ y ∂μ,
        Tendsto (fun R : ℕ => ENNReal.ofReal ((H R i ab y) ^ 2 * Real.exp (2 * δ * y 1)))
          atTop (𝓝 0) := by
      filter_upwards [endPeriod_ae_mem_endStrip N] with y _
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨M, hM⟩ := exists_nat_gt (y 1)
      filter_upwards [eventually_ge_atTop M] with R hR
      have hyR : y 1 < (R : ℝ) := lt_of_lt_of_le hM (by exact_mod_cast hR)
      set V : Set PlaneCoord := {z | z 1 < (R : ℝ)}
      have hVo : IsOpen V := isOpen_lt (EuclideanSpace.proj (1 : Fin 2)).continuous continuous_const
      have hV0 : ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Inclusion.DerK V m 0
          (tailFn EndDirection.positive 0 (R : ℝ)) := by
        intro r _ x hx
        have hz : tailFn EndDirection.positive 0 (R : ℝ) =ᶠ[𝓝 x] 0 := by
          filter_upwards [hVo.mem_nhds hx] with z hz
          rw [tailFn_pos_zero]
          exact Real.smoothTransition.zero_of_nonpos (by linarith [show z 1 < (R : ℝ) from hz])
        have hn : x ∉ tsupport (tailFn EndDirection.positive 0 (R : ℝ)) :=
          not_mem_tsupport_iff_eventuallyEq.2 hz
        have h0 : iteratedFDeriv ℝ r (tailFn EndDirection.positive 0 (R : ℝ)) x = 0 := by
          by_contra h
          exact hn (support_iteratedFDeriv_subset r h)
        rw [h0, norm_zero]
      have hle := productJet_uniform hVo
        (fun r => ((contDiff_tailFn EndDirection.positive 0 (R : ℝ)).of_le (by exact_mod_cast le_top)).contDiffOn)
        le_rfl hV0 hab (G i) (x := y) hyR
      rw [zero_mul, mul_zero] at hle
      have hHz : H R i ab y = 0 := abs_nonpos_iff.1 hle
      simp [hHz]
    simpa only [lintegral_zero] using
      tendsto_lintegral_of_dominated_convergence' (μ := μ)
        (F := fun R y => ENNReal.ofReal ((H R i ab y) ^ 2 * Real.exp (2 * δ * y 1)))
        (f := fun _ => 0)
        (fun y => ENNReal.ofReal ((2 ^ m * (K * ∑ cd ∈ chartMultiIndices m, |G i cd y|)) ^ 2 *
          Real.exp (2 * δ * y 1)))
        hmeas_H (hbound i ab hab) (hdom_fin i).ne hpt_zero
  -- Sum over `i` and `ab`, take `rpow (1/2)` and `toReal`
  have hpow_tendsto : Tendsto (fun R : ℕ => floerTailJetPow m δ N (H R)) atTop (𝓝 0) := by
    unfold floerTailJetPow
    simpa only [Finset.sum_const_zero] using
      tendsto_finset_sum Finset.univ fun i _ =>
        tendsto_finset_sum (chartMultiIndices m) fun ab hab => hterm_tendsto i ab hab
  have hrpow : Tendsto (fun R : ℕ => ((floerTailJetPow m δ N (H R)) ^ (1 / 2 : ℝ)).toReal)
      atTop (𝓝 0) := by
    have h1 := ((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0).comp hpow_tendsto
    rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h1
    simpa only [ENNReal.zero_toReal] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
  refine squeeze_zero (fun R => ENNReal.toReal_nonneg) (fun R => ?_) hrpow
  unfold floerTailNorm
  have hle_inf : (⨅ G', ⨅ (_ : FloerTailJet m N
      (fun y => (Real.smoothTransition (y 1 - (R : ℝ))) • f y) G'),
      floerTailJetPow m δ N G') ≤ floerTailJetPow m δ N (H R) :=
    iInf₂_le (H R) (hjet R)
  have htop : (floerTailJetPow m δ N (H R)) ^ (1 / 2 : ℝ) ≠ ⊤ := by
    refine ENNReal.rpow_ne_top_of_nonneg (by positivity) ?_
    unfold floerTailJetPow
    refine (ENNReal.sum_lt_top.mpr fun i _ => ENNReal.sum_lt_top.mpr fun ab hab => ?_).ne
    exact lt_of_le_of_lt (lintegral_mono_ae (hbound i ab hab R)) (hdom_fin i)
  exact ENNReal.toReal_mono htop (ENNReal.rpow_le_rpow hle_inf (by positivity))

end AxialCutoff

section CompactSupportDensity

variable {x : FloerOperatorDatum} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Elements of `Y` represented by compactly-supported `(0,1)`-forms (vanishing for `|y 1| ≥ R`). -/
def compactSupportTarget (m : FloerTargetModel x Y) : Submodule ℝ Y where
  carrier := {v : Y | ∃ η : FloerForms x.raw, m.rel v η ∧
    ∃ R : ℝ, ∀ y : PlaneCoord, R ≤ |y 1| → η y = 0}
  zero_mem' := by
    refine ⟨0, ?_, 0, fun _ _ => rfl⟩
    have h0 := m.isRealization.rel_smul 0 (0 : Y)
    obtain ⟨η₀, hη₀⟩ := m.isRealization.exists_rep (0 : Y)
    simpa only [zero_smul] using h0 η₀ hη₀
  add_mem' := by
    rintro v₁ v₂ ⟨η₁, hη₁, R₁, hR₁⟩ ⟨η₂, hη₂, R₂, hR₂⟩
    refine ⟨η₁ + η₂, m.isRealization.rel_add v₁ v₂ η₁ η₂ hη₁ hη₂, max R₁ R₂, fun y hy => ?_⟩
    rw [Pi.add_apply, hR₁ y ((le_max_left R₁ R₂).trans hy),
      hR₂ y ((le_max_right R₁ R₂).trans hy), add_zero]
  smul_mem' := by
    rintro r v ⟨η, hη, R, hR⟩
    refine ⟨r • η, m.isRealization.rel_smul r v η hη, R, fun y hy => ?_⟩
    rw [Pi.smul_apply, hR y hy, smul_zero]

/-- Smooth axial cutoff preserves `targetCarrier`. -/
private theorem targetCarrier_axialCut (c : FloerNormChoice x.raw) {η : FloerForms x.raw}
    (hη : η ∈ c.targetCarrier) (R : ℝ) (hR : c.cut ≤ R) :
    (fun y => axialCut R y • η y) ∈ c.targetCarrier := by
  have hm := mem_targetCarrier_iff.mp hη
  refine mem_targetCarrier_iff.mpr ⟨?_, ?_, fun d => ⟨?_, ?_, ?_⟩⟩
  · filter_upwards [hm.1] with y hy
    simp only [axialCut_periodic, hy]
  · filter_upwards [hm.2.1] with y hy v
    simp only [ContinuousLinearMap.smul_apply, hy v, _root_.map_smul, smul_neg]
  · filter_upwards [hm.1] with y hy
    show (axialCut R (y + planeDir 0) • η (y + planeDir 0)) (planeDir d) = _
    rw [axialCut_periodic, hy]
    rfl
  · -- Local `W^{k-1,2}` on every patch `P` via `matrixMultiplier`
    intro P
    have hP := (hm.2.2 d).2.1 P
    obtain ⟨C, -, hmult⟩ := matrixMultiplier (Fin P.dim) Set.univ isOpen_univ
      (fun y => axialCut R y • (1 : Matrix (Fin P.dim) (Fin P.dim) ℝ))
      (fun r => contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j => by
        by_cases hij : i = j
        · subst hij
          simpa using ((contDiff_axialCut R).of_le (by exact_mod_cast le_top)).contDiffOn
        · simp [hij, contDiffOn_const])
      (x.raw.k - 1) 2 two_exp' P.region P.isOpen_region ⟨P.isCompact_closure, subset_univ _⟩
    have hres := (hmult (P.expr (component x d η)) hP).1
    have heq : (fun y => (axialCut R y • (1 : Matrix (Fin P.dim) (Fin P.dim) ℝ)).mulVec
        (P.expr (component x d η) y)) =
        P.expr (component x d (fun y => axialCut R y • η y)) := by
      funext y; funext i
      simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      unfold FloerPatch.expr
      dsimp only [component, LinearMap.coe_mk, AddHom.coe_mk]
      simp only [ContinuousLinearMap.smul_apply, _root_.map_smul, Pi.smul_apply, smul_eq_mul]
    rwa [heq] at hres
  · -- Tail vanishes beyond `R + 1`, so `η_R = η - (1 - χ_R) • η` is in `IsFloerTail`
    intro b
    have htb : IsFloerTail (x.raw.k - 1) x.raw.δ c.cut
        (x.raw.tubeExpr b (c.tube b) (component x d η)) := (hm.2.2 d).2.2 b
    obtain ⟨G, hG, hfin⟩ := htb
    have hSo : IsOpen (endStrip c.cut) :=
      isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous
    have hsm : ∀ r : ℕ, ContDiffOn ℝ r (fun y => 1 - tailFn EndDirection.positive 0 R y) (endStrip c.cut) :=
      fun r => contDiffOn_const.sub
        (((contDiff_tailFn EndDirection.positive 0 R).of_le (by exact_mod_cast le_top)).contDiffOn)
    obtain ⟨K, hK, hder⟩ := exists_derK_tail EndDirection.positive 0 (x.raw.k - 1)
    let a : PlaneCoord → ℝ := fun y => 1 - tailFn EndDirection.positive 0 R y
    let H : Fin (c.tube b).n → ℕ × ℕ → PlaneCoord → ℝ := fun i ab =>
      evalTerms (termsXY a ab.2 ab.1) (G i)
    have ha_eq : ∀ y ∈ endStrip c.cut,
        x.raw.tubeExpr b (c.tube b) (component x d (fun z => axialCut R z • η z)) y =
        a y • x.raw.tubeExpr b (c.tube b) (component x d η) y := by
      intro y hy
      have h1 := one_sub_axialCut_reflect b c.zero_le_cut hR (le_of_lt hy)
      have ha_y : axialCut R (reflectAt b y) = a y := by
        dsimp only [a]
        rw [tailFn_pos_zero]
        linarith
      unfold FloerCylinderInput.tubeExpr
      dsimp only [component, LinearMap.coe_mk, AddHom.coe_mk]
      simp only [ContinuousLinearMap.smul_apply, _root_.map_smul, ha_y]
    -- Show `H` is a `FloerTailJet` with finite `floerTailJetPow`
    have hder_a : ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Inclusion.DerK
        (endStrip c.cut) (x.raw.k - 1) (1 + K) a := by
      intro r hr y _
      cases r with
      | zero =>
        rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
        have h0 := hder R 0 (Nat.zero_le _) y (mem_univ _)
        rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h0
        have : |1 - tailFn EndDirection.positive 0 R y| ≤ 1 + |tailFn EndDirection.positive 0 R y| := by
          simpa [abs_one] using abs_sub (1 : ℝ) (tailFn EndDirection.positive 0 R y)
        linarith
      | succ r =>
        have hsub : iteratedFDeriv ℝ (r + 1) a y =
            -iteratedFDeriv ℝ (r + 1) (tailFn EndDirection.positive 0 R) y := by
          have ha_eq' : a = (fun _ => (1 : ℝ)) + (-tailFn EndDirection.positive 0 R) := by
            funext z; exact sub_eq_add_neg _ _
          have hcd1 : ContDiff ℝ ((r + 1 : ℕ) : WithTop ℕ∞) (fun _ : PlaneCoord => (1 : ℝ)) := contDiff_const
          have hcd2 : ContDiff ℝ ((r + 1 : ℕ) : WithTop ℕ∞) (-tailFn EndDirection.positive 0 R) :=
            (contDiff_tailFn EndDirection.positive 0 R).neg.of_le (by exact_mod_cast le_top)
          rw [ha_eq', iteratedFDeriv_add_apply hcd1 hcd2,
            iteratedFDeriv_const_of_ne (Nat.succ_ne_zero r), Pi.zero_apply, zero_add,
            iteratedFDeriv_neg_apply]
        rw [hsub, norm_neg]
        exact (hder R (r + 1) hr y (mem_univ _)).trans (by linarith)
    have hjet : FloerTailJet (x.raw.k - 1) c.cut
        (x.raw.tubeExpr b (c.tube b) (component x d (fun z => axialCut R z • η z))) H := by
      intro i ab hab
      have hword : IsWordJet (endStrip c.cut) (x.raw.k - 1)
          (fun y => x.raw.tubeExpr b (c.tube b) (component x d η) y i) (G i) :=
        fun ab' hab' => (hG i ab' hab').1
      have hmul := IsWordJet.mul hSo hword hsm ab hab
      have hae_fn : (fun y => a y * x.raw.tubeExpr b (c.tube b) (component x d η) y i) =ᵐ[volume.restrict (endStrip c.cut)]
          fun y => x.raw.tubeExpr b (c.tube b) (component x d (fun z => axialCut R z • η z)) y i := by
        filter_upwards [ae_restrict_mem hSo.measurableSet] with y hy
        rw [ha_eq y hy, Pi.smul_apply, smul_eq_mul]
      refine ⟨(chartWeakDerivWord_congr _ _ hae_fn _).mp hmul, ?_, ?_⟩
      · intro y
        have hper_a : Function.Periodic a (planeDir 0) := by
          intro z
          simp only [a, tailFn_pos_zero]
          have : (z + planeDir 0 : PlaneCoord) 1 = z 1 := by simp [planeDir]
          rw [this]
        have hper_step : ∀ (f : PlaneCoord → ℝ), Function.Periodic f (planeDir 0) →
            ∀ v : PlaneCoord, Function.Periodic (fun z => fderiv ℝ f z v) (planeDir 0) := by
          intro f hf v z
          have heq : (fun w => f (w + planeDir 0)) = f := funext hf
          have h1 := fderiv_comp_add_right (𝕜 := ℝ) (f := f) (x := z) (planeDir 0)
          rw [heq] at h1
          exact congrArg (fun L : PlaneCoord →L[ℝ] ℝ => L v) h1.symm
        have hY : ∀ j, ∀ t ∈ termsY a j,
            Function.Periodic t.1 (planeDir 0) := by
          intro j; induction j with
          | zero =>
            intro t ht; simp only [termsY, List.mem_singleton] at ht; subst ht; exact hper_a
          | succ j ih =>
            intro t ht; simp only [termsY, stepTerms, List.mem_append, List.mem_map] at ht
            rcases ht with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
            · exact ih s hs
            · exact hper_step s.1 (ih s hs) _
        have hXY : ∀ i' j', ∀ t ∈ termsXY a j' i', Function.Periodic t.1 (planeDir 0) := by
          intro i' j'; induction i' with
          | zero => exact hY j'
          | succ i' ih =>
            intro t ht; simp only [termsXY, stepTerms, List.mem_append, List.mem_map] at ht
            rcases ht with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
            · exact ih s hs
            · exact hper_step s.1 (ih s hs) _
        unfold H evalTerms
        congr 1
        refine List.map_congr_left fun t ht => ?_
        have hi := index_termsXY a ab.2 ab.1 t ht
        have hmem : t.2 ∈ chartMultiIndices (x.raw.k - 1) := by
          rw [ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization.extMem_idx] at hab ⊢
          omega
        rw [hXY ab.1 ab.2 t ht y, (hG i t.2 hmem).2.1 y]
      · refine evalTerms_aemeasurable
          hSo.measurableSet _ (fun t ht => (smooth_termsXY hSo hsm ab.2 ab.1 t ht 0).continuousOn)
          (G i) fun t ht => ?_
        have hi := index_termsXY a ab.2 ab.1 t ht
        have hmem : t.2 ∈ chartMultiIndices (x.raw.k - 1) := by
          rw [ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization.extMem_idx] at hab ⊢
          omega
        exact (hG i t.2 hmem).2.2
    refine ⟨H, hjet, ?_⟩
    unfold floerTailJetPow
    refine ENNReal.sum_lt_top.mpr fun i _ => ENNReal.sum_lt_top.mpr fun ab hab => ?_
    set cK : ℝ := (2 ^ (x.raw.k - 1) * (1 + K)) ^ 2 * ((chartMultiIndices (x.raw.k - 1)).card : ℝ)
    have hle_pt : ∀ᵐ y ∂(volume.restrict (endPeriod c.cut)),
        ENNReal.ofReal ((H i ab y) ^ 2 * Real.exp (2 * x.raw.δ * y 1)) ≤
        ENNReal.ofReal cK * ∑ cd ∈ chartMultiIndices (x.raw.k - 1),
          ENNReal.ofReal ((G i cd y) ^ 2 * Real.exp (2 * x.raw.δ * y 1)) := by
      filter_upwards [endPeriod_ae_mem_endStrip c.cut] with y hy
      have hu := productJet_uniform hSo hsm (by linarith) hder_a hab (G i) hy
      have hcs : (∑ cd ∈ chartMultiIndices (x.raw.k - 1), |G i cd y|) ^ 2 ≤
          ((chartMultiIndices (x.raw.k - 1)).card : ℝ) *
            ∑ cd ∈ chartMultiIndices (x.raw.k - 1), (G i cd y) ^ 2 := by
        simpa only [sq_abs] using
          sq_sum_le_card_mul_sum_sq (s := chartMultiIndices (x.raw.k - 1)) (f := fun cd => |G i cd y|)
      have hsq : (H i ab y) ^ 2 ≤ cK * ∑ cd ∈ chartMultiIndices (x.raw.k - 1), (G i cd y) ^ 2 := by
        rw [← sq_abs (H i ab y)]
        refine (pow_le_pow_left₀ (abs_nonneg _) hu 2).trans ?_
        have h1 : (2 ^ (x.raw.k - 1) * ((1 + K) * ∑ cd ∈ chartMultiIndices (x.raw.k - 1), |G i cd y|)) ^ 2 =
            (2 ^ (x.raw.k - 1) * (1 + K)) ^ 2 *
              (∑ cd ∈ chartMultiIndices (x.raw.k - 1), |G i cd y|) ^ 2 := by ring
        rw [h1]
        dsimp only [cK]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le)).trans ?_
      rw [mul_assoc, Finset.sum_mul, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_sum_of_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le]
    refine lt_of_le_of_lt (lintegral_mono_ae hle_pt) ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finset_sum']
    · refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
      exact lt_of_le_of_lt
        (Finset.single_le_sum (f := fun j => ∑ cd ∈ chartMultiIndices (x.raw.k - 1),
          ∫⁻ y in endPeriod c.cut, ENNReal.ofReal ((G j cd y) ^ 2 * Real.exp (2 * x.raw.δ * y 1)))
          (fun _ _ => zero_le _) (Finset.mem_univ i)) hfin
    · intro cd hcd
      have hmeas := ((hG i cd hcd).2.2.mono_measure (restrict_endPeriod_le_endStrip c.cut)).aemeasurable
      exact ((hmeas.pow_const 2).mul
        ((Real.continuous_exp.comp (continuous_const.mul (EuclideanSpace.proj (1 : Fin 2)).continuous)
          ).measurable.aemeasurable)).ennreal_ofReal

/-- Compactly supported `(0,1)`-forms are dense in `Y`. -/
theorem dense_compactSupportTarget (m : FloerTargetModel x Y) :
    Dense (compactSupportTarget m : Set Y) := by
  rw [Metric.dense_iff]
  intro v ε hε
  obtain ⟨η, hη⟩ := m.isRealization.exists_rep v
  have hηmem : η ∈ m.choice.targetCarrier := m.isRealization.rep_mem v η hη
  -- Choose `R₀ ≥ m.choice.cut` bounding `|y 1|` on all patches of `m.choice`
  have hpatch_bdd : ∃ R₀ : ℝ, m.choice.cut ≤ R₀ ∧
      ∀ j : Fin m.choice.m, ∀ y ∈ (m.choice.patch j).region, |y 1| ≤ R₀ := by
    have hex : ∀ j : Fin m.choice.m, ∃ Rj : ℝ, ∀ y ∈ (m.choice.patch j).region, |y 1| ≤ Rj := by
      intro j
      obtain ⟨M, hM⟩ := (m.choice.patch j).isCompact_closure.exists_bound_of_continuousOn
        ((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.continuousOn)
      exact ⟨M, fun y hy => by simpa only [Real.norm_eq_abs] using hM y (subset_closure hy)⟩
    choose Rj hRj using hex
    refine ⟨m.choice.cut + ∑ j : Fin m.choice.m, |Rj j|, by
        have : 0 ≤ ∑ j : Fin m.choice.m, |Rj j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
        linarith,
      fun j y hy => ?_⟩
    have h1 : |y 1| ≤ |Rj j| := (hRj j y hy).trans (le_abs_self _)
    have h2 : |Rj j| ≤ ∑ i : Fin m.choice.m, |Rj i| :=
      Finset.single_le_sum (f := fun i => |Rj i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    linarith [m.choice.zero_le_cut]
  obtain ⟨R₀, hR₀cut, hR₀patch⟩ := hpatch_bdd
  -- For each `(d, b)`, the weighted tail norm of `(1 - axialCut R) • η` tends to 0 as `R → ∞`
  have hm1 : 1 ≤ x.raw.k - 1 := by have := x.raw.small.1; omega
  have htail_lim : ∀ (d : Fin 2) (b : Bool),
      Tendsto (fun R : ℕ => floerTailNorm (x.raw.k - 1) x.raw.δ m.choice.cut
        (fun y => (Real.smoothTransition (y 1 - (R : ℝ))) •
          x.raw.tubeExpr b (m.choice.tube b) (component x d η) y)) atTop (𝓝 0) :=
    fun d b => floerTailNorm_cutoff_tendsto hm1 (((mem_targetCarrier_iff.mp hηmem).2.2 d).2.2 b)
  have hsum_lim : Tendsto (fun R : ℕ => ∑ d : Fin 2, ∑ b : Bool,
      floerTailNorm (x.raw.k - 1) x.raw.δ m.choice.cut
        (fun y => (Real.smoothTransition (y 1 - (R : ℝ))) •
          x.raw.tubeExpr b (m.choice.tube b) (component x d η) y)) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finset_sum Finset.univ fun d _ =>
        tendsto_finset_sum Finset.univ fun b _ => htail_lim d b
  obtain ⟨N₁, hN₁⟩ := exists_nat_ge R₀
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hsum_lim ε hε)
  let R : ℕ := max N₁ N₂
  have hRR₀ : R₀ ≤ (R : ℝ) := hN₁.trans (by exact_mod_cast le_max_left N₁ N₂)
  have hRcut : m.choice.cut ≤ (R : ℝ) := hR₀cut.trans hRR₀
  let ηR : FloerForms x.raw := fun y => axialCut (R : ℝ) y • η y
  have hηR_mem : ηR ∈ m.choice.targetCarrier := targetCarrier_axialCut m.choice hηmem (R : ℝ) hRcut
  obtain ⟨vR, hvR⟩ := m.isRealization.surj ηR hηR_mem
  refine ⟨vR, ?_, ⟨ηR, hvR, (R : ℝ) + 1, fun y hy => by
      simp only [ηR, axialCut_eq_zero hy, zero_smul]⟩⟩
  -- Bound `dist vR v = ‖v - vR‖ = m.choice.targetNorm (η - ηR)`
  rw [Metric.mem_ball, dist_comm, dist_eq_norm]
  have hsub_rel : m.rel (v - vR) (η - ηR) := by
    rw [sub_eq_add_neg, ← neg_one_smul ℝ vR]
    have hneg : η - ηR = η + (-1 : ℝ) • ηR := by rw [neg_one_smul, sub_eq_add_neg]
    rw [hneg]
    exact m.isRealization.rel_add v ((-1 : ℝ) • vR) η ((-1 : ℝ) • ηR) hη
      (m.isRealization.rel_smul (-1) vR ηR hvR)
  rw [m.isRealization.norm_rep (v - vR) (η - ηR) hsub_rel]
  unfold FloerNormChoice.targetNorm FloerNormChoice.alongNorm
  have hpatch_zero : ∀ (d : Fin 2) (j : Fin m.choice.m),
      chartSobolevNormVec (m.choice.patch j).region (x.raw.k - 1) 2
        ((m.choice.patch j).expr (fun y => (η - ηR) y (planeDir d))) = 0 := by
    intro d j
    refine Finset.sum_eq_zero fun i _ => ?_
    have hae : (fun y => (m.choice.patch j).expr (fun z => (η - ηR) z (planeDir d)) y i) =ᵐ[volume.restrict (m.choice.patch j).region]
        fun _ => (0 : ℝ) := by
      filter_upwards [ae_restrict_mem (m.choice.patch j).isOpen_region.measurableSet] with y hy
      have hcut1 : axialCut (R : ℝ) y = 1 := axialCut_eq_one ((hR₀patch j y hy).trans hRR₀)
      have h0 : (η - ηR) y = 0 := by
        simp [ηR, hcut1]
      simp [FloerPatch.expr, h0]
    unfold chartSobolevNorm
    rw [Topo.enorm_congr hae, Topo.enorm_zero, ENNReal.zero_toReal]
  have htail_eq : ∀ (d : Fin 2) (b : Bool),
      floerTailNorm (x.raw.k - 1) x.raw.δ m.choice.cut
        (x.raw.tubeExpr b (m.choice.tube b) (fun y => (η - ηR) y (planeDir d))) =
      floerTailNorm (x.raw.k - 1) x.raw.δ m.choice.cut
        (fun y => (Real.smoothTransition (y 1 - (R : ℝ))) •
          x.raw.tubeExpr b (m.choice.tube b) (component x d η) y) := by
    intro d b
    have hae : ∀ i, (fun y => x.raw.tubeExpr b (m.choice.tube b) (fun z => (η - ηR) z (planeDir d)) y i)
        =ᵐ[volume.restrict (endStrip m.choice.cut)]
        fun y => ((Real.smoothTransition (y 1 - (R : ℝ))) •
          x.raw.tubeExpr b (m.choice.tube b) (component x d η) y) i := by
      intro i
      filter_upwards [ae_restrict_mem
        (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).measurableSet]
        with y hy
      have h1 := one_sub_axialCut_reflect b m.choice.zero_le_cut hRcut (le_of_lt hy)
      have hform : (η - ηR) (reflectAt b y) (planeDir d) =
          (1 - axialCut (R : ℝ) (reflectAt b y)) • η (reflectAt b y) (planeDir d) := by
        simp only [Pi.sub_apply, ηR, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
          sub_smul, one_smul]
      unfold FloerCylinderInput.tubeExpr
      dsimp only [component, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hform, h1, _root_.map_smul]
    unfold floerTailNorm
    congr 2
    refine le_antisymm (le_iInf₂ fun G hG => iInf₂_le G fun i ab hab => ?_)
      (le_iInf₂ fun G hG => iInf₂_le G fun i ab hab => ?_)
    · exact ⟨(chartWeakDerivWord_congr _ _ (hae i) _).mpr (hG i ab hab).1, (hG i ab hab).2⟩
    · exact ⟨(chartWeakDerivWord_congr _ _ (hae i) _).mp (hG i ab hab).1, (hG i ab hab).2⟩
  have hsum_eq : ∑ d : Fin 2, ((∑ j : Fin m.choice.m,
        chartSobolevNormVec (m.choice.patch j).region (x.raw.k - 1) 2
          ((m.choice.patch j).expr (fun y => (η - ηR) y (planeDir d)))) +
      ∑ b : Bool, floerTailNorm (x.raw.k - 1) x.raw.δ m.choice.cut
        (x.raw.tubeExpr b (m.choice.tube b) (fun y => (η - ηR) y (planeDir d)))) =
      ∑ d : Fin 2, ∑ b : Bool, floerTailNorm (x.raw.k - 1) x.raw.δ m.choice.cut
        (fun y => (Real.smoothTransition (y 1 - (R : ℝ))) •
          x.raw.tubeExpr b (m.choice.tube b) (component x d η) y) := by
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_eq_zero fun j _ => hpatch_zero d j, zero_add]
    exact Finset.sum_congr rfl fun b _ => htail_eq d b
  rw [hsum_eq]
  have hbd := hN₂ R (le_max_right N₁ N₂)
  have hnn_sum : 0 ≤ ∑ d : Fin 2, ∑ b : Bool,
      floerTailNorm (x.raw.k - 1) x.raw.δ m.choice.cut
        (fun y => (Real.smoothTransition (y 1 - (R : ℝ))) •
          x.raw.tubeExpr b (m.choice.tube b) (component x d η) y) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn_sum] at hbd
  exact hbd

/-- Every Fredholm operator `D : W →L[ℝ] Y` into a `FloerTargetModel` admits a surjective
stabilization `L : Aux n →ₗ[ℝ] Y` whose range consists of compactly-supported forms. -/
theorem exists_compactSupport_stabilization
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] [CompleteSpace Y]
    (m : FloerTargetModel x Y) (D : W →L[ℝ] Y) (hD : fredholmCondition D) :
    ∃ (n : ℕ) (L : Aux n →ₗ[ℝ] Y),
      Function.Surjective (stabilizedValue D L) ∧
      ∀ i : Fin n, L (Pi.single i 1) ∈ compactSupportTarget m := by
  obtain ⟨n, L, hLrange, hLsurj⟩ := uniform_auxiliary (fun _ : Interval => D) continuous_const
    (fun _ => hD) (compactSupportTarget m) (dense_compactSupportTarget m)
  exact ⟨n, L, hLsurj 0, fun i => hLrange ⟨Pi.single i 1, rfl⟩⟩

/-- Construct a `FloerNormChoice` with cut at least `R`. -/
theorem exists_largeCut_choice (c : FloerNormChoice x.raw) (R : ℝ) :
    ∃ c' : FloerNormChoice x.raw, max c.cut R ≤ c'.cut := by
  let M : ℝ := max c.cut R
  have hM0 : 0 ≤ M := c.zero_le_cut.trans (le_max_left _ _)
  let K : Set PlaneCoord := {y : PlaneCoord | 0 ≤ y 0 ∧ y 0 ≤ 1 ∧ |y 1| ≤ M}
  have hKc : IsCompact K := by
    let e : PlaneCoord ≃L[ℝ] (ℝ × ℝ) :=
      { toFun := fun y => (y 0, y 1)
        invFun := fun p => p.1 • planeDir 0 + p.2 • planeDir 1
        left_inv := fun y => by
          ext i; fin_cases i <;> simp [planeDir]
        right_inv := fun p => by
          ext <;> simp [planeDir]
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        continuous_toFun := (EuclideanSpace.proj (0 : Fin 2)).continuous.prod_mk
          (EuclideanSpace.proj (1 : Fin 2)).continuous
        continuous_invFun := (continuous_fst.smul continuous_const).add
          (continuous_snd.smul continuous_const) }
    have hKeq : K = e.symm '' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (-M) M) := by
      ext y
      constructor
      · intro hy
        refine ⟨(y 0, y 1), ⟨⟨hy.1, hy.2.1⟩, abs_le.mp hy.2.2⟩, ?_⟩
        exact e.symm_apply_apply y
      · rintro ⟨⟨a, b⟩, ⟨⟨ha0, ha1⟩, ⟨hb0, hb1⟩⟩, rfl⟩
        have h0 : (e.symm (a, b)) 0 = a := by
          show (a • planeDir 0 + b • planeDir 1 : PlaneCoord) 0 = a
          simp [planeDir]
        have h1 : (e.symm (a, b)) 1 = b := by
          show (a • planeDir 0 + b • planeDir 1 : PlaneCoord) 1 = b
          simp [planeDir]
        exact ⟨h0.symm ▸ ha0, h0.symm ▸ ha1, h1.symm ▸ abs_le.mpr ⟨hb0, hb1⟩⟩
    rw [hKeq]
    exact (isCompact_Icc.prod isCompact_Icc).image e.symm.continuous
  obtain ⟨t, ht⟩ := hKc.elim_finite_subcover (fun y : PlaneCoord => (canonicalPatch x y).1.region)
    (fun y => (canonicalPatch x y).1.isOpen_region)
    (fun y _ => Set.mem_iUnion.mpr ⟨y, (canonicalPatch x y).2⟩)
  let eqv := t.equivFin
  let c' : FloerNormChoice x.raw :=
    { cut := M
      zero_le_cut := hM0
      tube := c.tube
      inTube := fun b y hy => c.inTube b y ((le_max_left c.cut R).trans hy)
      m := t.card
      patch := fun j => (canonicalPatch x (eqv.symm j).val).1
      covers := fun y hy => by
        obtain ⟨z, hz, hyz⟩ := Set.mem_iUnion₂.mp (ht hy)
        refine Set.mem_iUnion.mpr ⟨eqv ⟨z, hz⟩, ?_⟩
        have hsub : (eqv.symm (eqv ⟨z, hz⟩)).val = z := congrArg Subtype.val (eqv.symm_apply_apply ⟨z, hz⟩)
        change y ∈ (canonicalPatch x (eqv.symm (eqv ⟨z, hz⟩)).val).1.region
        rw [hsub]
        exact hyz }
  exact ⟨c', le_rfl⟩

/-- Matrix representation of a fibre endomorphism `σ` in a `FloerPatch P`. -/
def patchFibreMatrix {X : FloerCylinderInput} (P : FloerPatch X)
    (σ : PlaneCoord → (X.target.E →L[ℝ] X.target.E)) (y : PlaneCoord) :
    (Fin P.dim → ℝ) →L[ℝ] (Fin P.dim → ℝ) :=
  P.frame.toContinuousLinearMap.comp
    ((floerFibreCoord P.base P.base (X.liftMap y) (X.liftMap y) (σ y)).comp
      P.frame.symm.toContinuousLinearMap)

/-- Enlarge a `FloerPatch` slightly while keeping `base`, `dim`, `frame` definitionally equal. -/
def enlargePatch {X : FloerCylinderInput} (P : FloerPatch X) : FloerPatch X :=
  let hcont : Continuous X.liftMap := Tube.outward_cont X.map true
  let hopen : IsOpen {y : PlaneCoord | X.liftMap y ∈ (extChartAt X.target.I P.base).source} :=
    (isOpen_extChartAt_source P.base).preimage hcont
  let hrad := P.isCompact_closure.exists_cthickening_subset_open hopen P.inPatch
  let r := Classical.choose hrad
  let hr := (Classical.choose_spec hrad).1
  let hsub := (Classical.choose_spec hrad).2
  { base := P.base
    dim := P.dim
    frame := P.frame
    region := thickening (r / 2) (closure P.region)
    isOpen_region := isOpen_thickening
    isCompact_closure := (P.isCompact_closure.cthickening (r := r / 2)).of_isClosed_subset
      isClosed_closure (closure_thickening_subset_cthickening _ _)
    inPatch := fun _ hy => hsub (cthickening_mono (half_le_self hr.le) _
      (closure_thickening_subset_cthickening _ _ hy)) }

theorem enlargePatch_relCompact {X : FloerCylinderInput} (P : FloerPatch X) :
    IsChartRelCompact P.region (enlargePatch P).region := by
  let hcont : Continuous X.liftMap := Tube.outward_cont X.map true
  let hopen : IsOpen {y : PlaneCoord | X.liftMap y ∈ (extChartAt X.target.I P.base).source} :=
    (isOpen_extChartAt_source P.base).preimage hcont
  let hrad := P.isCompact_closure.exists_cthickening_subset_open hopen P.inPatch
  exact ⟨P.isCompact_closure, self_subset_thickening (half_pos (Classical.choose_spec hrad).1) _⟩

/-- If a family of target fibre automorphisms `b s` converges to `id` in `W^{k-1,2}` on every
`FloerPatch`, then its induced action `B s v → v` in `Y` for every compactly-supported `v`. -/
theorem tendsto_target_of_local_matrix_tendsto
    (m : FloerTargetModel x Y) {s₀ : Interval}
    (B : Interval → (Y ≃L[ℝ] Y))
    (b : Interval → PlaneCoord → (x.raw.target.E ≃L[ℝ] x.raw.target.E))
    (hBrep : ∀ (s : Interval) (v : Y) (η : FloerForms x.raw), m.rel v η →
      m.rel (B s v) (fun y => (b s y : x.raw.target.E →L[ℝ] x.raw.target.E).comp (η y)))
    (hb_cont : ∀ (P : FloerPatch x.raw) (s : Interval),
      ContinuousOn (fun y => entries P.dim P.dim (patchFibreMatrix P (fun z => (b s z : x.raw.target.E →L[ℝ] x.raw.target.E)) y)) P.region)
    (hb_tendsto : ∀ P : FloerPatch x.raw,
      Tendsto (fun s => ∑ p : Fin (P.dim * P.dim),
        chartSobolevENorm P.region (x.raw.k - 1) 2
          (fun y => entries P.dim P.dim (patchFibreMatrix P (fun z => (b s z : x.raw.target.E →L[ℝ] x.raw.target.E)) y) p -
            entries P.dim P.dim (ContinuousLinearMap.id ℝ (Fin P.dim → ℝ)) p))
        (𝓝 s₀) (𝓝 0))
    {v : Y} (hv : v ∈ compactSupportTarget m) :
    Tendsto (fun s => B s v) (𝓝 s₀) (𝓝 v) := by
  obtain ⟨η, hη, R, hR⟩ := hv
  obtain ⟨c', hc'⟩ := exists_largeCut_choice m.choice (R + 1)
  have hsec : FloerSectionAnalysis := FloerLinearization.proved.2.2.2.2.1
  obtain ⟨Y', _, _, _, m', hm'⟩ := hsec.2.2.1 x c'
  obtain ⟨e, he, _⟩ := hsec.2.2.2.2.1 x Y Y' m m'
  -- Suffices `‖e (B s v - v)‖ = c'.targetNorm ((b s - id) ∘ η) → 0`
  have hnorm_le : ∀ s : Interval,
      ‖B s v - v‖ ≤ ‖e.symm.toContinuousLinearMap‖ *
        c'.targetNorm (fun y => ((b s y : x.raw.target.E →L[ℝ] x.raw.target.E) -
          ContinuousLinearMap.id ℝ x.raw.target.E).comp (η y)) := by
    intro s
    have hrel_s : m.rel (B s v - v)
        (fun y => ((b s y : x.raw.target.E →L[ℝ] x.raw.target.E) -
          ContinuousLinearMap.id ℝ x.raw.target.E).comp (η y)) := by
      have h1 := m.isRealization.rel_add (B s v) ((-1 : ℝ) • v)
        (fun y => (b s y : x.raw.target.E →L[ℝ] x.raw.target.E).comp (η y))
        ((-1 : ℝ) • η) (hBrep s v η hη) (m.isRealization.rel_smul (-1) v η hη)
      have hsub1 : B s v + (-1 : ℝ) • v = B s v - v := by rw [neg_one_smul, sub_eq_add_neg]
      have hsub2 : (fun y => (b s y : x.raw.target.E →L[ℝ] x.raw.target.E).comp (η y)) + (-1 : ℝ) • η =
          fun y => ((b s y : x.raw.target.E →L[ℝ] x.raw.target.E) -
            ContinuousLinearMap.id ℝ x.raw.target.E).comp (η y) := by
        funext y; ext u
        simp [sub_eq_add_neg]
      rwa [hsub1, hsub2] at h1
    have hrel' := he _ _ hrel_s
    have hn' := m'.isRealization.norm_rep _ _ hrel'
    rw [hm'] at hn'
    calc ‖B s v - v‖ = ‖e.symm (e (B s v - v))‖ := by rw [e.symm_apply_apply]
      _ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖e (B s v - v)‖ := e.symm.toContinuousLinearMap.le_opNorm _
      _ = ‖e.symm.toContinuousLinearMap‖ * _ := by rw [hn']
  -- Show each term of `c'.targetNorm` tends to 0
  have htarget_zero : Tendsto (fun s =>
      c'.targetNorm (fun y => ((b s y : x.raw.target.E →L[ℝ] x.raw.target.E) -
        ContinuousLinearMap.id ℝ x.raw.target.E).comp (η y))) (𝓝 s₀) (𝓝 0) := by
    unfold FloerNormChoice.targetNorm FloerNormChoice.alongNorm
    have htail0 : ∀ (s : Interval) (d : Fin 2) (b' : Bool),
        floerTailNorm (x.raw.k - 1) x.raw.δ c'.cut
          (x.raw.tubeExpr b' (c'.tube b') (fun y => (((b s y : x.raw.target.E →L[ℝ] x.raw.target.E) -
            ContinuousLinearMap.id ℝ x.raw.target.E).comp (η y)) (planeDir d))) = 0 := by
      intro s d b'
      have hae : ∀ i, (fun y => x.raw.tubeExpr b' (c'.tube b')
          (fun z => (((b s z : x.raw.target.E →L[ℝ] x.raw.target.E) -
            ContinuousLinearMap.id ℝ x.raw.target.E).comp (η z)) (planeDir d)) y i) =ᵐ[volume.restrict (endStrip c'.cut)]
          fun _ => (0 : ℝ) := by
        intro i
        filter_upwards [ae_restrict_mem
          (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).measurableSet]
          with y hy
        have hRle : R ≤ |(reflectAt b' y) 1| := by
          have hy1 : R + 1 ≤ y 1 := ((le_max_right m.choice.cut (R + 1)).trans hc').trans (le_of_lt hy)
          cases b' with
          | true =>
            change R ≤ |y 1|
            exact (by linarith : R ≤ y 1).trans (le_abs_self _)
          | false =>
            have h1 : (reflectAt false y) 1 = -(y 1) := by simp [reflectAt, planeDir]; ring
            rw [h1, abs_neg]
            exact (by linarith : R ≤ y 1).trans (le_abs_self _)
        simp [FloerCylinderInput.tubeExpr, hR _ hRle]
        rfl
      have hjet0 : FloerTailJet (x.raw.k - 1) c'.cut
          (x.raw.tubeExpr b' (c'.tube b') (fun y => (((b s y : x.raw.target.E →L[ℝ] x.raw.target.E) -
            ContinuousLinearMap.id ℝ x.raw.target.E).comp (η y)) (planeDir d)))
          (fun _ _ _ => 0) := fun i ab hab =>
        ⟨(chartWeakDerivWord_congr _ _ (hae i) _).mpr
          (ImplicitAtlas.Full.EL.Impl.SobolevChartBanach.zeroJet (endStrip c'.cut) (x.raw.k - 1) 2 ab hab).1,
          fun _ => rfl, aestronglyMeasurable_const⟩
      suffices hle : floerTailNorm (x.raw.k - 1) x.raw.δ c'.cut
          (x.raw.tubeExpr b' (c'.tube b') (fun y => (((b s y : x.raw.target.E →L[ℝ] x.raw.target.E) -
            ContinuousLinearMap.id ℝ x.raw.target.E).comp (η y)) (planeDir d))) ≤ 0 from
        le_antisymm hle ENNReal.toReal_nonneg
      unfold floerTailNorm
      have hpow0 : floerTailJetPow (x.raw.k - 1) x.raw.δ c'.cut
          (fun (_ : Fin (c'.tube b').n) (_ : ℕ × ℕ) (_ : PlaneCoord) => (0 : ℝ)) = 0 := by
        unfold floerTailJetPow
        simp only [sq, mul_zero, zero_mul, ENNReal.ofReal_zero, lintegral_zero, Finset.sum_const_zero]
      have hinf : (⨅ G, ⨅ (_ : FloerTailJet (x.raw.k - 1) c'.cut
          (x.raw.tubeExpr b' (c'.tube b') (fun y => (((b s y : x.raw.target.E →L[ℝ] x.raw.target.E) -
            ContinuousLinearMap.id ℝ x.raw.target.E).comp (η y)) (planeDir d))) G),
          floerTailJetPow (x.raw.k - 1) x.raw.δ c'.cut G) = 0 :=
        nonpos_iff_eq_zero.mp ((iInf₂_le _ hjet0).trans_eq hpow0)
      rw [hinf, ENNReal.zero_rpow_of_pos (by norm_num), ENNReal.zero_toReal]
    -- Patch norms tend to 0 via `local_continuity` on an enlarged patch `P'`
    have hpatch_zero : ∀ (d : Fin 2) (j : Fin c'.m),
        Tendsto (fun s => chartSobolevNormVec (c'.patch j).region (x.raw.k - 1) 2
          ((c'.patch j).expr (fun y => (((b s y : x.raw.target.E →L[ℝ] x.raw.target.E) -
            ContinuousLinearMap.id ℝ x.raw.target.E).comp (η y)) (planeDir d))))
          (𝓝 s₀) (𝓝 0) := by
      intro d j
      let P := c'.patch j
      let P' := enlargePatch P
      have hPP' : IsChartRelCompact P.region P'.region := enlargePatch_relCompact P
      have hk4 : 4 ≤ x.raw.k - 1 := by have := x.raw.small.1; omega
      -- Use `local_continuity` with `Φ(t, w) = matLin P.dim P.dim w` on `P'.region ⋑ P.region`
      let f₀ : PlaneCoord → Fin (P.dim * P.dim) → ℝ :=
        fun _ => entries P.dim P.dim (ContinuousLinearMap.id ℝ (Fin P.dim → ℝ))
      let f : Interval → PlaneCoord → Fin (P.dim * P.dim) → ℝ := fun s y =>
        entries P.dim P.dim (patchFibreMatrix P (fun z => (b s z : x.raw.target.E →L[ℝ] x.raw.target.E)) y)
      let g : PlaneCoord → Fin P.dim → ℝ := P.expr (component x d η)
      have hg_sob : ∀ i, IsChartSobolev P'.region (x.raw.k - 1) 2 (fun y => g y i) :=
        ((mem_targetCarrier_iff.mp (m.isRealization.rep_mem v η hη)).2.2 d).2.1 P'
      have hsum_g_ne_top : (∑ i : Fin P.dim, chartSobolevENorm P'.region (x.raw.k - 1) 2
          (fun y => g y i)) ≠ ⊤ := by
        refine (ENNReal.sum_lt_top.mpr fun i _ => lt_top_iff_ne_top.mpr ?_).ne
        exact (ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.aeInvariant P'.region P'.isOpen_region
          (x.raw.k - 1) 2 two_exp' _ _ EventuallyEq.rfl (hg_sob i)).2.1
      set Ng : ℝ := (∑ i : Fin P.dim, chartSobolevENorm P'.region (x.raw.k - 1) 2 (fun y => g y i)).toReal
      have hNg0 : 0 ≤ Ng := ENNReal.toReal_nonneg
      -- Express `P.expr ((b s - id) ∘ η d)` via `matLin`
      have hexpr_eq : ∀ (s : Interval) (y : PlaneCoord), y ∈ P.region →
          P.expr (fun z => (((b s z : x.raw.target.E →L[ℝ] x.raw.target.E) -
            ContinuousLinearMap.id ℝ x.raw.target.E).comp (η z)) (planeDir d)) y =
          (matLin P.dim P.dim (f s y) - matLin P.dim P.dim (f₀ y)) (g y) := by
        intro s y hy
        have hysrc : x.raw.liftMap y ∈ (extChartAt x.raw.target.I P.base).source :=
          P.inPatch (subset_closure hy)
        rw [ContinuousLinearMap.sub_apply, matLin_entries, matLin_entries, ContinuousLinearMap.id_apply]
        dsimp only [g, component, LinearMap.coe_mk, AddHom.coe_mk]
        unfold FloerPatch.expr patchFibreMatrix floerFibreCoord
        dsimp only
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply,
          ContinuousLinearMap.id_apply, map_sub, ContinuousLinearEquiv.coe_coe,
          P.frame.symm_apply_apply]
        have hid : (mfderiv 𝓘(ℝ, x.raw.target.E) x.raw.target.I (extChartAt x.raw.target.I P.base).symm
            (extChartAt x.raw.target.I P.base (x.raw.liftMap y)))
            ((mfderiv x.raw.target.I 𝓘(ℝ, x.raw.target.E) (extChartAt x.raw.target.I P.base)
              (x.raw.liftMap y)) (η y (planeDir d))) = η y (planeDir d) :=
          DFunLike.congr_fun
            (mfderiv_extChartAt_symm_comp' (T := x.raw.target) P.base (x.raw.liftMap y) hysrc)
            (η y (planeDir d))
        exact congrArg (fun v => P.frame ((mfderiv x.raw.target.I 𝓘(ℝ, x.raw.target.E)
            (extChartAt x.raw.target.I P.base) (x.raw.liftMap y)) ((b s y) v)) -
          P.frame ((mfderiv x.raw.target.I 𝓘(ℝ, x.raw.target.E)
            (extChartAt x.raw.target.I P.base) (x.raw.liftMap y)) (η y (planeDir d)))) hid.symm
      -- Apply `local_continuity`
      haveI : T2Space (Fin (P.dim * P.dim) → ℝ) := t2Space_of_normed
      rw [Metric.tendsto_nhds]
      intro ε hε
      let K_t : Set ℝ := (fun y : PlaneCoord => y 0) '' closure P'.region
      have hKt : IsCompact K_t := P'.isCompact_closure.image (EuclideanSpace.proj (0 : Fin 2)).continuous
      let K_m : Set (Fin (P.dim * P.dim) → ℝ) := closedBall (f₀ 0) 1
      let K : Set (ℝ × (Fin (P.dim * P.dim) → ℝ)) := K_t ×ˢ K_m
      have hKc : IsCompact K := hKt.prod (isCompact_closedBall _ _)
      let Φ : ℝ × (Fin (P.dim * P.dim) → ℝ) → (Fin P.dim → ℝ) →L[ℝ] (Fin P.dim → ℝ) :=
        fun z => matLin P.dim P.dim z.2
      have hΦ : ContDiffOn ℝ (∞ : WithTop ℕ∞) Φ Set.univ :=
        ((LinearMap.toContinuousLinearMap (matLin P.dim P.dim)).contDiff.comp contDiff_snd).contDiffOn
      set R₀ : ℝ≥0∞ := (∑ p : Fin (P.dim * P.dim),
        chartSobolevENorm P'.region (x.raw.k - 1) 2 (fun y => f₀ y p)) + 1
      have hf₀_sob : ∀ p, IsChartSobolev P'.region (x.raw.k - 1) 2 (fun y => f₀ y p) := fun p =>
        ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Evaluations.isChartSobolev_of_smoothOn
          P'.isOpen_region isOpen_univ P'.isCompact_closure subset_closure (subset_univ _)
          (fun _ => contDiffOn_const) _
      have hR₀_ne : R₀ ≠ ⊤ := by
        refine ENNReal.add_ne_top.mpr ⟨(ENNReal.sum_lt_top.mpr fun p _ => lt_top_iff_ne_top.mpr ?_).ne,
          ENNReal.one_ne_top⟩
        exact (ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.aeInvariant P'.region P'.isOpen_region
          (x.raw.k - 1) 2 two_exp' _ _ EventuallyEq.rfl (hf₀_sob p)).2.1
      set ε' : ℝ := ε / (2 * (Ng + 1)) with hε'def
      have hε' : 0 < ε' := div_pos hε (by positivity)
      obtain ⟨δm, hδm, hloc⟩ := local_continuity (P.dim * P.dim) P.dim P.dim (x.raw.k - 1) hk4
        P'.region P.region P'.isOpen_region P.isOpen_region hPP'
        Set.univ K isOpen_univ hKc (subset_univ _) Φ hΦ R₀ hR₀_ne ε' hε'
      -- Also get C⁰ embedding bound from `P''` enclosing `P'` so `f s y ∈ K_m` for `s` near `s₀`
      let P'' := enlargePatch P'
      have hP'P'' : IsChartRelCompact P'.region P''.region := enlargePatch_relCompact P'
      obtain ⟨Ce, hCe, hemb⟩ := Topo.embed P''.isOpen_region P'.isOpen_region hP'P'' hk4
      set η_bd : ℝ := min δm (min 1 (1 / (2 * Ce))) with hηbd
      have hη_pos : 0 < η_bd := lt_min hδm (lt_min zero_lt_one (div_pos zero_lt_one (by positivity)))
      have htend_P'' := hb_tendsto P''
      have hev_s : ∀ᶠ s in 𝓝 s₀,
          (∑ p : Fin (P.dim * P.dim),
            chartSobolevENorm P''.region (x.raw.k - 1) 2 (fun y => f s y p - f₀ y p)) <
            ENNReal.ofReal η_bd := by
        have hopen_Iio : Set.Iio (ENNReal.ofReal η_bd) ∈ 𝓝 (0 : ℝ≥0∞) :=
          isOpen_Iio.mem_nhds (ENNReal.ofReal_pos.mpr hη_pos)
        exact htend_P''.eventually hopen_Iio
      filter_upwards [hev_s] with s hs
      have hdiff_P' : (∑ p : Fin (P.dim * P.dim),
          chartSobolevENorm P'.region (x.raw.k - 1) 2 (fun y => f s y p - f₀ y p)) ≤
          ENNReal.ofReal η_bd := by
        refine (Finset.sum_le_sum fun p _ => ?_).trans hs.le
        have hsub : P'.region ⊆ P''.region := subset_closure.trans hP'P''.2
        have hp_ne : chartSobolevENorm P''.region (x.raw.k - 1) 2 (fun y => f s y p - f₀ y p) ≠ ⊤ :=
          ne_top_of_le_ne_top ENNReal.ofReal_ne_top
            ((Finset.single_le_sum (fun _ _ => zero_le _) (Finset.mem_univ p)).trans hs.le)
        have hpsob := Topo.exists_jet hp_ne
        have hle := ImplicitAtlas.Full.EL.Impl.SobolevSectionsBanach.Algebra.chartSobolevNorm_restrict
          hsub hpsob
        have h1 := (ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.aeInvariant P''.region P''.isOpen_region
          (x.raw.k - 1) 2 two_exp' _ _ EventuallyEq.rfl hpsob).2.1
        have hpsob' := ImplicitAtlas.Full.EL.Impl.SobolevSectionsBanach.Algebra.isChartSobolevVec_restrict
          (ι := Unit) P''.region P'.region P'.isOpen_region hsub (x.raw.k - 1) 2
          (f := fun y _ => f s y p - f₀ y p) (fun _ => hpsob) ()
        have h2 := (ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.aeInvariant P'.region P'.isOpen_region
          (x.raw.k - 1) 2 two_exp' _ _ EventuallyEq.rfl hpsob').2.1
        rw [← ENNReal.ofReal_toReal h1, ← ENNReal.ofReal_toReal h2]
        exact ENNReal.ofReal_le_ofReal hle
      have hfs_cont : ContinuousOn (f s) P'.region :=
        (hb_cont P'' s).mono (subset_closure.trans hP'P''.2)
      have hfs_K : ∀ y ∈ P'.region, (y 0, f s y) ∈ K := by
        intro y hy
        refine ⟨⟨y, subset_closure hy, rfl⟩, ?_⟩
        rw [mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg zero_le_one]
        intro p
        have hc_diff : ContinuousOn (fun z => f s z p - f₀ z p) P''.region :=
          ((continuous_apply p).comp_continuousOn (hb_cont P'' s)).sub continuousOn_const
        have hp_le : chartSobolevENorm P''.region (x.raw.k - 1) 2 (fun z => f s z p - f₀ z p) ≤
            ENNReal.ofReal η_bd :=
          (Finset.single_le_sum (fun _ _ => zero_le _) (Finset.mem_univ p)).trans hs.le
        have hpt := hemb _ hc_diff η_bd hη_pos.le hp_le y hy
        rw [Real.norm_eq_abs]
        have hCe_le : Ce * η_bd ≤ 1 := by
          calc Ce * η_bd ≤ Ce * (1 / (2 * Ce)) :=
              mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) hCe.le
            _ = 1 / 2 := by field_simp [hCe.ne']; ring
            _ ≤ 1 := by norm_num
        exact hpt.trans hCe_le
      have hres := (hloc (f s) f₀ g hfs_cont continuousOn_const hfs_K
        (fun y hy => ⟨⟨y, subset_closure hy, rfl⟩, mem_closedBall_self zero_le_one⟩)
        (le_add_right le_rfl)
        (hdiff_P'.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))) hg_sob).2
      have hnn_vec : 0 ≤ chartSobolevNormVec P.region (x.raw.k - 1) 2
          (P.expr (fun z => (((b s z : x.raw.target.E →L[ℝ] x.raw.target.E) -
            ContinuousLinearMap.id ℝ x.raw.target.E).comp (η z)) (planeDir d))) :=
        Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn_vec]
      have hvec_eq : chartSobolevNormVec P.region (x.raw.k - 1) 2
          (P.expr (fun z => (((b s z : x.raw.target.E →L[ℝ] x.raw.target.E) -
            ContinuousLinearMap.id ℝ x.raw.target.E).comp (η z)) (planeDir d))) =
          (∑ i : Fin P.dim, chartSobolevENorm P.region (x.raw.k - 1) 2
            (fun y => (Φ (y 0, f s y) - Φ (y 0, f₀ y)) (g y) i)).toReal := by
        have hcongr : ∀ i : Fin P.dim,
            chartSobolevENorm P.region (x.raw.k - 1) 2
              (fun y => P.expr (fun z => (((b s z : x.raw.target.E →L[ℝ] x.raw.target.E) -
                ContinuousLinearMap.id ℝ x.raw.target.E).comp (η z)) (planeDir d)) y i) =
            chartSobolevENorm P.region (x.raw.k - 1) 2
              (fun y => (Φ (y 0, f s y) - Φ (y 0, f₀ y)) (g y) i) := by
          intro i
          refine Topo.enorm_congr ?_
          filter_upwards [ae_restrict_mem P.isOpen_region.measurableSet] with y hy
          exact congrFun (hexpr_eq s y hy) i
        unfold chartSobolevNormVec chartSobolevNorm
        have hfin_i : ∀ i : Fin P.dim, chartSobolevENorm P.region (x.raw.k - 1) 2
            (fun y => (Φ (y 0, f s y) - Φ (y 0, f₀ y)) (g y) i) ≠ ⊤ := fun i =>
          ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hsum_g_ne_top)
            ((Finset.single_le_sum (fun _ _ => zero_le _) (Finset.mem_univ i)).trans hres)
        rw [ENNReal.toReal_sum fun i _ => hfin_i i]
        exact Finset.sum_congr rfl fun i _ => congrArg ENNReal.toReal (hcongr i)
      rw [hvec_eq]
      have hle_real : (∑ i : Fin P.dim, chartSobolevENorm P.region (x.raw.k - 1) 2
          (fun y => (Φ (y 0, f s y) - Φ (y 0, f₀ y)) (g y) i)).toReal ≤ ε' * Ng := by
        have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hsum_g_ne_top) hres
        rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hε'.le] at this
      calc (∑ i : Fin P.dim, chartSobolevENorm P.region (x.raw.k - 1) 2
            (fun y => (Φ (y 0, f s y) - Φ (y 0, f₀ y)) (g y) i)).toReal
          ≤ ε' * Ng := hle_real
        _ < ε' * (Ng + 1) := mul_lt_mul_of_pos_left (by linarith) hε'
        _ = ε / 2 := by rw [hε'def]; field_simp [show Ng + 1 ≠ 0 by positivity]; ring
        _ < ε := half_lt_self hε
    have hsum := tendsto_finset_sum Finset.univ fun d (_ : d ∈ Finset.univ) =>
      tendsto_finset_sum Finset.univ fun j (_ : j ∈ Finset.univ) => hpatch_zero d j
    simp only [Finset.sum_const_zero] at hsum
    refine hsum.congr fun s => ?_
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_eq_zero fun b' _ => htail0 s d b', add_zero]
  -- Conclude `Tendsto (fun s => B s v) (𝓝 s₀) (𝓝 v)`
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) hnorm_le ?_
  simpa only [mul_zero] using htarget_zero.const_mul ‖e.symm.toContinuousLinearMap‖

end CompactSupportDensity

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.SameStage
end

