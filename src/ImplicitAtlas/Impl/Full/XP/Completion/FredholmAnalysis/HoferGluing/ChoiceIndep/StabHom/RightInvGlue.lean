import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvGlueSec
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.Path
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue.Inner

/-!
# Approximate Right Inverse and Uniform `L²` Bound (`StabHom.RightInvGlue`)

Builds the approximate right inverse `Q_L : d.glued.Y →L[ℝ] Aux (C₁.n + C₂.n) × d.glued.W`
from single-datum right inverses `(R₁, R₂)`, `TargetSplitData`, and `RightInvGlueSec.exists_glueSec`,
and establishes the uniform-in-`L` `L²` bound
`gluedL2NormSq d hL2 I (Q_L y) ≤ C_Q * (‖ts.S₁ y‖ + ‖ts.S₂ y‖) ^ 2`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvGlue

open Filter Topology Set MeasureTheory Metric
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
  (alongSet_change four_le_pred_order)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue
  (contDiff_floerCut floerCut_zero_of_le_one floerCut_one_of_two_le
   exists_tube_ball exists_end_log_small fundStrip measurableSet_fundStrip
   floerMetric_integrableOn floerMetric_tube_expand continuousOn_tubeMetricEntry
   tubeMetricEntry mfderiv_exp_comp_log)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence
  (sourceModel_rel_ae_eq sourceModel_rel_of_ae)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.SameStage
  (exists_largeCut_choice)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection
  (gAt metricAt_eq fromCoords_toCoords)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.Path
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvBase
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvSplit
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvTarget
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvTube
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvTargetOps
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvGlueSec
open scoped Manifold ContDiff ENNReal

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 120000

variable {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
variable {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}

/-! ### 4. Uniform `L²` bounds from Sobolev / tail norms -/

section L2Bounds

private theorem integral_sq_le_chartSobolevNorm_sq {U : Set PlaneCoord} {m : ℕ}
    {f : PlaneCoord → ℝ} (hf : IsChartSobolev U m 2 f) :
    ∫ y in U, (f y) ^ 2 ≤ (chartSobolevNorm U m 2 f) ^ 2 := by
  have h00 : (0, 0) ∈ chartMultiIndices m := by simp [chartMultiIndices]
  have hpow_le : (∫⁻ y in U, ENNReal.ofReal ((f y) ^ 2)) ≤ chartSobolevNormPow U m 2 f := by
    unfold chartSobolevNormPow
    refine le_iInf₂ fun G hG => ?_
    have hae : f =ᵐ[volume.restrict U] G (0, 0) := (hG (0, 0) h00).1
    have h1 : (∫⁻ y in U, ENNReal.ofReal ((f y) ^ 2)) =
        ∫⁻ y in U, (‖G (0, 0) y‖ₑ) ^ (2 : ℝ) := by
      refine lintegral_congr_ae ?_
      filter_upwards [hae] with y hy
      rw [hy, Real.enorm_eq_ofReal_abs, ENNReal.rpow_two, sq (ENNReal.ofReal |G (0, 0) y|),
        ← ENNReal.ofReal_mul (abs_nonneg _), abs_mul_abs_self, sq]
    rw [h1]
    unfold chartJetNormPow
    simpa only [ENNReal.toReal_ofNat] using
      Finset.single_le_sum (f := fun ab => ∫⁻ y in U, (‖G ab y‖ₑ) ^ (2 : ℝ))
        (fun _ _ => zero_le _) h00
  have hpow_lt : chartSobolevNormPow U m 2 f < ⊤ := by
    obtain ⟨G, hG⟩ := hf
    have hfin : chartJetNormPow U m 2 G < ⊤ := by
      unfold chartJetNormPow
      refine ENNReal.sum_lt_top.2 fun ab hab => ?_
      have hlp := (hG ab hab).2.eLpNorm_lt_top
      rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) ENNReal.ofNat_ne_top] at hlp
      simp only [ENNReal.toReal_ofNat] at hlp
      have hp := ENNReal.rpow_lt_top_of_nonneg (y := (2 : ℝ)) (by norm_num) hlp.ne
      rw [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one] at hp
      simpa only [ENNReal.toReal_ofNat] using hp
    exact lt_of_le_of_lt (iInf₂_le G hG) hfin
  have hsq_eq : (chartSobolevNorm U m 2 f) ^ 2 = (chartSobolevNormPow U m 2 f).toReal := by
    unfold chartSobolevNorm chartSobolevENorm
    rw [← ENNReal.toReal_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    simp only [ENNReal.toReal_ofNat, Nat.cast_ofNat, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0),
      ENNReal.rpow_one]
  rw [hsq_eq, integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
  · exact ENNReal.toReal_mono hpow_lt.ne hpow_le
  · obtain ⟨G, hG⟩ := hf
    exact ((hG (0, 0) h00).2.aestronglyMeasurable.congr (hG (0, 0) h00).1.symm).pow 2

private theorem sum_integral_sq_le_floerTailNorm_sq {n m : ℕ} {δ N : ℝ}
    (hδ : 0 ≤ δ) (hN : 0 ≤ N) {f : PlaneCoord → Fin n → ℝ} (hf : IsFloerTail m δ N f) :
    (∑ i : Fin n, ∫ y in endPeriod N, (f y i) ^ 2) ≤ (floerTailNorm m δ N f) ^ 2 := by
  have h00 : (0, 0) ∈ chartMultiIndices m := by simp [chartMultiIndices]
  have hmeas_N : MeasurableSet (endPeriod N) :=
    (isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).measurableSet.inter
      ((isOpen_lt (EuclideanSpace.proj (0 : Fin 2)).continuous continuous_const).measurableSet.inter
        (isClosed_le continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).measurableSet)
  have hae_sub : volume.restrict (endPeriod N) ≤ volume.restrict (endStrip N) := by
    refine Measure.restrict_mono_ae ?_
    have hzero : volume {y : PlaneCoord | y 1 = N} = 0 := by
      let S : Submodule ℝ PlaneCoord :=
        LinearMap.ker (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).toLinearMap
      have hS_ne : S ≠ ⊤ := by
        intro h
        have hmem : planeDir 1 ∈ S := by rw [h]; trivial
        have h1 : (planeDir 1) 1 = 0 := hmem
        simp [planeDir] at h1
      have htr : ({y : PlaneCoord | y 1 = N} : Set PlaneCoord) =
          (fun y : PlaneCoord => y + !₂[0, -N]) ⁻¹' (S : Set PlaneCoord) := by
        ext y; change y 1 = N ↔ (y + !₂[0, -N]) 1 = 0
        simp; constructor <;> intro h <;> linarith
      rw [htr, measure_preimage_add_right]
      exact Measure.addHaar_submodule volume S hS_ne
    filter_upwards [compl_mem_ae_iff.2 hzero] with y hy hyN
    exact lt_of_le_of_ne hyN.2.2 (Ne.symm hy)
  let I : ℝ≥0∞ := ⨅ (G : Fin n → ℕ × ℕ → PlaneCoord → ℝ) (_ : FloerTailJet m N f G),
    floerTailJetPow m δ N G
  have hI_lt : I < ⊤ := by
    obtain ⟨G, hG, hlt⟩ := hf
    exact lt_of_le_of_lt (iInf₂_le G hG) hlt
  have hsum_le : (∑ i : Fin n, ∫⁻ y in endPeriod N, ENNReal.ofReal ((f y i) ^ 2)) ≤ I := by
    refine le_iInf₂ fun G hG => ?_
    unfold floerTailJetPow
    refine Finset.sum_le_sum fun i _ => ?_
    have hae : (fun y => f y i) =ᵐ[volume.restrict (endPeriod N)] G i (0, 0) :=
      ae_mono hae_sub (hG i (0, 0) h00).1
    have h1 : (∫⁻ y in endPeriod N, ENNReal.ofReal ((f y i) ^ 2)) ≤
        ∫⁻ y in endPeriod N, ENNReal.ofReal ((G i (0, 0) y) ^ 2 * Real.exp (2 * δ * y 1)) := by
      calc
        (∫⁻ y in endPeriod N, ENNReal.ofReal ((f y i) ^ 2))
            = ∫⁻ y in endPeriod N, ENNReal.ofReal ((G i (0, 0) y) ^ 2) := by
              refine lintegral_congr_ae ?_
              filter_upwards [hae] with y hy; rw [hy]
        _ ≤ ∫⁻ y in endPeriod N, ENNReal.ofReal ((G i (0, 0) y) ^ 2 * Real.exp (2 * δ * y 1)) := by
              refine setLIntegral_mono' hmeas_N fun y hy => ENNReal.ofReal_le_ofReal ?_
              have hexp : 1 ≤ Real.exp (2 * δ * y 1) := Real.one_le_exp (by nlinarith [hy.2.2])
              nlinarith [sq_nonneg (G i (0, 0) y)]
    exact h1.trans (Finset.single_le_sum
      (f := fun ab => ∫⁻ y in endPeriod N, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1)))
      (fun _ _ => zero_le _) h00)
  have hsq_eq : (floerTailNorm m δ N f) ^ 2 = I.toReal := by
    change ((I ^ (1 / 2 : ℝ)).toReal) ^ 2 = I.toReal
    rw [← ENNReal.toReal_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    simp only [Nat.cast_ofNat, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
  rw [hsq_eq]
  have h_each_lt : ∀ i : Fin n, (∫⁻ y in endPeriod N, ENNReal.ofReal ((f y i) ^ 2)) ≠ ⊤ := fun i =>
    (lt_of_le_of_lt (Finset.single_le_sum (fun _ _ => zero_le _) (Finset.mem_univ i))
      (lt_of_le_of_lt hsum_le hI_lt)).ne
  have h_each_eq : ∀ i : Fin n,
      (∫ y in endPeriod N, (f y i) ^ 2) = (∫⁻ y in endPeriod N, ENNReal.ofReal ((f y i) ^ 2)).toReal := by
    intro i
    obtain ⟨G, hG, -⟩ := hf
    have hae : (fun y => f y i) =ᵐ[volume.restrict (endPeriod N)] G i (0, 0) :=
      ae_mono hae_sub (hG i (0, 0) h00).1
    have hmeas_f : AEStronglyMeasurable (fun y => (f y i) ^ 2) (volume.restrict (endPeriod N)) :=
      (((hG i (0, 0) h00).2.2.mono_measure hae_sub).congr hae.symm).pow 2
    exact integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => sq_nonneg _) hmeas_f
  simp_rw [h_each_eq]
  rw [← ENNReal.toReal_sum fun i _ => h_each_lt i]
  exact ENNReal.toReal_mono hI_lt.ne hsum_le

/-- Uniform quadratic bound for a symmetric matrix-weighted sum `∑ i j, M i j * v i * v j`. -/
private theorem quad_form_le_sum_sq {n : ℕ} {M : Fin n → Fin n → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hM : ∀ i j, |M i j| ≤ B) (v : Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, M i j * v i * v j) ≤ (n : ℝ) * B * ∑ i : Fin n, (v i) ^ 2 := by
  have h1 : ∀ i j : Fin n, M i j * v i * v j ≤ B * ((v i) ^ 2 + (v j) ^ 2) / 2 := by
    intro i j
    have hab : |v i| * |v j| ≤ ((v i) ^ 2 + (v j) ^ 2) / 2 := by
      nlinarith [sq_nonneg (|v i| - |v j|), sq_abs (v i), sq_abs (v j)]
    calc
      M i j * v i * v j ≤ |M i j * v i * v j| := le_abs_self _
      _ = |M i j| * (|v i| * |v j|) := by rw [abs_mul, abs_mul, mul_assoc]
      _ ≤ B * (((v i) ^ 2 + (v j) ^ 2) / 2) := mul_le_mul (hM i j) hab (by positivity) hB
      _ = B * ((v i) ^ 2 + (v j) ^ 2) / 2 := by ring
  calc
    (∑ i : Fin n, ∑ j : Fin n, M i j * v i * v j)
        ≤ ∑ i : Fin n, ∑ j : Fin n, B * ((v i) ^ 2 + (v j) ^ 2) / 2 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h1 i j
    _ = (n : ℝ) * B * ∑ i : Fin n, (v i) ^ 2 := by
          have hsplit : (∑ i : Fin n, ∑ j : Fin n, B * ((v i) ^ 2 + (v j) ^ 2) / 2) =
              (B / 2) * (∑ i : Fin n, ∑ j : Fin n, (v i) ^ 2) +
              (B / 2) * (∑ i : Fin n, ∑ j : Fin n, (v j) ^ 2) := by
            simp only [Finset.mul_sum]
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_; ring
          rw [hsplit]
          have hA : (∑ i : Fin n, ∑ _j : Fin n, (v i) ^ 2) = (n : ℝ) * ∑ i : Fin n, (v i) ^ 2 := by
            simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum, mul_comm]
          have hB' : (∑ _i : Fin n, ∑ j : Fin n, (v j) ^ 2) = (n : ℝ) * ∑ j : Fin n, (v j) ^ 2 := by
            simp [Finset.sum_const, nsmul_eq_mul]
          rw [hA, hB']; ring

/-- For any fixed `FloerModelledDatum m`, the `L²` norm squared on `fundStrip` is bounded by
`C * ‖w‖ ^ 2`. -/
theorem exists_l2_bound_single {p₀ q₀ : FloerEnd T}
    (m : FloerModelledDatum T p₀ q₀ k δ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (w : m.W) (ξ : FloerAlong m.stage.includeData.1.raw), m.src.rel w ξ →
        (∫ y in fundStrip,
          m.stage.includeData.1.raw.floerMetric (y 1) (floerPoint m.stage.map y) (ξ y) (ξ y)) ≤
        C * ‖w‖ ^ 2 := by
  let F := m.stage.includeData.1.raw
  letI := F.target.σ.manifold
  letI := F.target.σ.finite
  letI : F.target.I.Boundaryless := ⟨F.target.boundaryless⟩
  obtain ⟨ρt, hρt_pos, hρt⟩ := exists_tube_ball (m.src.choice.tube true)
  obtain ⟨ρf, hρf_pos, hρf⟩ := exists_tube_ball (m.src.choice.tube false)
  obtain ⟨Nt, -, hNt⟩ := exists_end_log_small m.stage.map true (m.src.choice.tube true) hρt_pos
  obtain ⟨Nf, -, hNf⟩ := exists_end_log_small m.stage.map false (m.src.choice.tube false) hρf_pos
  let M₀ : ℝ := max (max m.src.choice.cut (m.R : ℝ)) (max Nt Nf)
  have hM₀_nn : 0 ≤ M₀ :=
    m.src.choice.zero_le_cut.trans ((le_max_left _ _).trans (le_max_left _ _))
  have hin_M₀ : ∀ b : Bool, m.stage.map.inTube b (m.src.choice.tube b) M₀ := fun b z hz =>
    m.src.choice.inTube b z (((le_max_left _ _).trans (le_max_left _ _)).trans hz)
  obtain ⟨c', hc'_cut, hc'_tube⟩ :=
    mkAdaptedNormChoice m.stage.includeData.1 M₀ hM₀_nn m.src.choice.tube hin_M₀
  let M : ℝ := c'.cut
  have hM_cut : m.src.choice.cut ≤ M := by
    rw [show M = M₀ from hc'_cut]; exact (le_max_left _ _).trans (le_max_left _ _)
  have hM_R : (m.R : ℝ) ≤ M := by
    rw [show M = M₀ from hc'_cut]; exact (le_max_right _ _).trans (le_max_left _ _)
  have hM_Nt : Nt ≤ M := by
    rw [show M = M₀ from hc'_cut]; exact (le_max_left _ _).trans (le_max_right _ _)
  have hM_Nf : Nf ≤ M := by
    rw [show M = M₀ from hc'_cut]; exact (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨_, K₂, _, hK₂_pos, hK₂⟩ := normChoice_equiv_source m c'
  -- Bound on each patch `c'.patch j`
  have hpatch_bd : ∀ j : Fin c'.m, ∃ Cp : ℝ, 0 ≤ Cp ∧
      ∀ (ξ : FloerAlong F), ξ ∈ c'.sourceCarrier →
        (∫ y in (c'.patch j).region, F.floerMetric (y 1) (F.liftMap y) (ξ y) (ξ y)) ≤
        Cp * (c'.sourceNorm ξ) ^ 2 := by
    intro j
    let P := c'.patch j
    let u_coord : PlaneCoord → F.target.E := fun y => F.localChart P.base (F.liftMap y)
    have hu_cont : ContinuousOn u_coord (closure P.region) :=
      (continuousOn_extChartAt P.base).comp (Tube.outward_cont F.map true).continuousOn
        fun y hy => by simpa [extChartAt_source] using P.inPatch hy
    let Mmat : Fin P.dim → Fin P.dim → PlaneCoord → ℝ := fun a b y =>
      gAt F (y 1) P.base (u_coord y) (P.frame.symm (Pi.single a 1)) (P.frame.symm (Pi.single b 1))
    have hM_bd : ∀ a b : Fin P.dim, ∃ B : ℝ, 0 ≤ B ∧ ∀ y ∈ closure P.region, |Mmat a b y| ≤ B := by
      intro a b
      have hcont : ContinuousOn (Mmat a b) (closure P.region) :=
        Preglue.continuousOn_gAt_scalar F P.base
          (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.continuousOn
          hu_cont continuousOn_const continuousOn_const
          fun y hy => (F.localChart P.base).map_source (P.inPatch hy)
      obtain ⟨B, hB⟩ := P.isCompact_closure.exists_bound_of_continuousOn hcont
      exact ⟨max B 0, le_max_right _ _, fun y hy =>
        le_trans (by simpa [Real.norm_eq_abs] using hB y hy) (le_max_left B 0)⟩
    choose Bmat hBmat_nn hBmat using hM_bd
    let B : ℝ := ∑ a : Fin P.dim, ∑ b : Fin P.dim, Bmat a b
    have hB_nn : 0 ≤ B := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hBmat_nn a b
    have hB_le : ∀ a b : Fin P.dim, ∀ y ∈ P.region, |Mmat a b y| ≤ B := fun a b y hy => by
      have h1 : |Mmat a b y| ≤ Bmat a b := hBmat a b y (subset_closure hy)
      have h2 : Bmat a b ≤ ∑ b' : Fin P.dim, Bmat a b' :=
        Finset.single_le_sum (fun b' _ => hBmat_nn a b') (Finset.mem_univ b)
      have h3 : (∑ b' : Fin P.dim, Bmat a b') ≤ B :=
        Finset.single_le_sum (fun a' _ => Finset.sum_nonneg fun b' _ => hBmat_nn a' b') (Finset.mem_univ a)
      linarith
    refine ⟨(P.dim : ℝ) * B, by positivity, fun ξ hξ => ?_⟩
    have hpt : ∀ y ∈ P.region, F.floerMetric (y 1) (F.liftMap y) (ξ y) (ξ y) ≤
        (P.dim : ℝ) * B * ∑ a : Fin P.dim, (P.expr ξ y a) ^ 2 := by
      intro y hy
      have hsrc : F.liftMap y ∈ (F.localChart P.base).source := P.inPatch (subset_closure hy)
      have htar : u_coord y ∈ (F.localChart P.base).target := (F.localChart P.base).map_source hsrc
      have hleft : (F.localChart P.base).symm (u_coord y) = F.liftMap y :=
        (F.localChart P.base).left_inv hsrc
      have hfrom : F.fromCoords P.base (u_coord y) (P.frame.symm (P.expr ξ y)) = ξ y := by
        simp only [FloerPatch.expr, ContinuousLinearEquiv.symm_apply_apply]
        exact fromCoords_toCoords F P.base (by simpa [extChartAt_source] using hsrc) (ξ y)
      have hv_exp : P.frame.symm (P.expr ξ y) =
          ∑ a : Fin P.dim, (P.expr ξ y a) • P.frame.symm (Pi.single a 1) := by
        have h1 : P.expr ξ y = ∑ a : Fin P.dim, (P.expr ξ y a) • (Pi.single a (1 : ℝ) : Fin P.dim → ℝ) := by
          ext i'; simp [Finset.sum_apply, Pi.single_apply]
        conv_lhs => rw [h1]
        simp only [map_sum, _root_.map_smul]
      have heq_g : F.floerMetric (y 1) (F.liftMap y) (ξ y) (ξ y) =
          ∑ a : Fin P.dim, ∑ b : Fin P.dim, Mmat a b y * P.expr ξ y a * P.expr ξ y b := by
        have hstep : F.floerMetric (y 1) (F.liftMap y) (ξ y) (ξ y) =
            gAt F (y 1) P.base (u_coord y) (P.frame.symm (P.expr ξ y)) (P.frame.symm (P.expr ξ y)) := by
          rw [← metricAt_eq F (y 1) P.base htar]
          unfold FloerCylinderInput.metricAt
          rw [hleft]
          exact congrArg₂ (F.floerMetric (y 1) (F.liftMap y)) hfrom.symm hfrom.symm
        rw [hstep, hv_exp]
        simp only [map_sum, _root_.map_smul, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
          smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        dsimp only [Mmat]; ring
      rw [heq_g]
      exact quad_form_le_sum_sq hB_nn (fun a b => hB_le a b y hy) (P.expr ξ y)
    have hsq_int : ∀ a : Fin P.dim, IntegrableOn (fun y => (P.expr ξ y a) ^ 2) P.region volume := by
      intro a
      obtain ⟨G, hG⟩ := hξ.2.1 P a
      have h00 : (0, 0) ∈ chartMultiIndices k := by simp [chartMultiIndices]
      obtain ⟨hw, hlp⟩ := hG (0, 0) h00
      have hlt : (∫⁻ y in P.region, ‖(G (0, 0) y) ^ 2‖ₑ) < ⊤ := by
        have hsn := hlp.eLpNorm_lt_top
        rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) ENNReal.ofNat_ne_top] at hsn
        simp only [ENNReal.toReal_ofNat] at hsn
        have hpow := ENNReal.rpow_lt_top_of_nonneg (y := (2 : ℝ)) (by norm_num) hsn.ne
        rw [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one] at hpow
        refine lt_of_le_of_lt (lintegral_mono fun y => ?_) hpow
        rw [ENNReal.rpow_two, enorm_pow]
      have hintG : IntegrableOn (fun y => (G (0, 0) y) ^ 2) P.region volume :=
        ⟨hlp.aestronglyMeasurable.pow 2, by simpa [HasFiniteIntegral] using hlt⟩
      exact hintG.congr (hw.symm.mono fun _ hy => by dsimp only; rw [hy])
    have hrhs_int : IntegrableOn (fun y => (P.dim : ℝ) * B * ∑ a : Fin P.dim, (P.expr ξ y a) ^ 2) P.region volume :=
      (integrable_finset_sum _ fun a _ => hsq_int a).const_mul _
    have hlhs_int : IntegrableOn (fun y => F.floerMetric (y 1) (F.liftMap y) (ξ y) (ξ y)) P.region volume := by
      obtain ⟨w₀, hw₀⟩ := m.src.isRealization.surj ξ (alongSet_change c' m.src.choice k
        (le_trans (by norm_num) m.stage.includeData.1.raw.small.1) le_rfl hξ)
      have h_all := floerMetric_integrableOn m w₀ w₀ ξ ξ hw₀ hw₀
      -- Use `hrhs_int` domination directly instead of `fundStrip` subset!
      refine hrhs_int.mono' ?_ ?_
      · have h_eq_fn : ∀ y ∈ P.region, F.floerMetric (y 1) (F.liftMap y) (ξ y) (ξ y) =
            ∑ a : Fin P.dim, ∑ b : Fin P.dim, Mmat a b y * P.expr ξ y a * P.expr ξ y b := by
          intro y hy
          have hsrc : F.liftMap y ∈ (F.localChart P.base).source := P.inPatch (subset_closure hy)
          have htar : u_coord y ∈ (F.localChart P.base).target := (F.localChart P.base).map_source hsrc
          have hleft : (F.localChart P.base).symm (u_coord y) = F.liftMap y :=
            (F.localChart P.base).left_inv hsrc
          have hfrom : F.fromCoords P.base (u_coord y) (P.frame.symm (P.expr ξ y)) = ξ y := by
            simp only [FloerPatch.expr, ContinuousLinearEquiv.symm_apply_apply]
            exact fromCoords_toCoords F P.base (by simpa [extChartAt_source] using hsrc) (ξ y)
          have hv_exp : P.frame.symm (P.expr ξ y) =
              ∑ a : Fin P.dim, (P.expr ξ y a) • P.frame.symm (Pi.single a 1) := by
            have h1 : P.expr ξ y = ∑ a : Fin P.dim, (P.expr ξ y a) • (Pi.single a (1 : ℝ) : Fin P.dim → ℝ) := by
              ext i'; simp [Finset.sum_apply, Pi.single_apply]
            conv_lhs => rw [h1]; simp only [map_sum, _root_.map_smul]
          have hstep : F.floerMetric (y 1) (F.liftMap y) (ξ y) (ξ y) =
              gAt F (y 1) P.base (u_coord y) (P.frame.symm (P.expr ξ y)) (P.frame.symm (P.expr ξ y)) := by
            rw [← metricAt_eq F (y 1) P.base htar]
            unfold FloerCylinderInput.metricAt
            rw [hleft]
            exact congrArg₂ _ hfrom.symm hfrom.symm
          rw [hstep, hv_exp]
          simp only [map_sum, _root_.map_smul, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
            smul_eq_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          dsimp only [Mmat]; ring
        have h_ae_fn : (fun y => ∑ a : Fin P.dim, ∑ b : Fin P.dim, Mmat a b y * P.expr ξ y a * P.expr ξ y b) =ᵐ[volume.restrict P.region]
            (fun y => F.floerMetric (y 1) (F.liftMap y) (ξ y) (ξ y)) := by
          filter_upwards [ae_restrict_mem P.isOpen_region.measurableSet] with y hy
          exact (h_eq_fn y hy).symm
        refine (aestronglyMeasurable_congr h_ae_fn).1 ?_
        refine Finset.aestronglyMeasurable_sum _ fun a _ => Finset.aestronglyMeasurable_sum _ fun b _ => ?_
        have hcont : ContinuousOn (Mmat a b) P.region :=
          (Preglue.continuousOn_gAt_scalar F P.base
            (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.continuousOn
            hu_cont continuousOn_const continuousOn_const
            fun y hy => (F.localChart P.base).map_source (P.inPatch hy)).mono subset_closure
        have ha_m : AEStronglyMeasurable (fun y => P.expr ξ y a) (volume.restrict P.region) := by
          obtain ⟨G, hG⟩ := hξ.2.1 P a
          exact (hG (0, 0) (by simp [chartMultiIndices])).2.aestronglyMeasurable.congr
            (hG (0, 0) (by simp [chartMultiIndices])).1.symm
        have hb_m : AEStronglyMeasurable (fun y => P.expr ξ y b) (volume.restrict P.region) := by
          obtain ⟨G, hG⟩ := hξ.2.1 P b
          exact (hG (0, 0) (by simp [chartMultiIndices])).2.aestronglyMeasurable.congr
            (hG (0, 0) (by simp [chartMultiIndices])).1.symm
        exact ((hcont.aestronglyMeasurable P.isOpen_region.measurableSet).mul ha_m).mul hb_m
      · filter_upwards [ae_restrict_mem P.isOpen_region.measurableSet] with y hy
        have hnn : 0 ≤ F.floerMetric (y 1) (F.liftMap y) (ξ y) (ξ y) := by
          by_cases h0 : ξ y = 0
          · simp [h0, FloerCylinderInput.floerMetric]
          · exact (F.floerMetric_pos _ _ _ h0).le
        rw [Real.norm_of_nonneg hnn]
        exact hpt y hy
    have hint_le : (∫ y in P.region, F.floerMetric (y 1) (F.liftMap y) (ξ y) (ξ y)) ≤
        (P.dim : ℝ) * B * ∑ a : Fin P.dim, ∫ y in P.region, (P.expr ξ y a) ^ 2 := by
      calc
        (∫ y in P.region, F.floerMetric (y 1) (F.liftMap y) (ξ y) (ξ y))
            ≤ ∫ y in P.region, (P.dim : ℝ) * B * ∑ a : Fin P.dim, (P.expr ξ y a) ^ 2 := by
              refine setIntegral_mono_on hlhs_int hrhs_int P.isOpen_region.measurableSet hpt
        _ = (P.dim : ℝ) * B * ∫ y in P.region, ∑ a : Fin P.dim, (P.expr ξ y a) ^ 2 := by
              rw [integral_mul_left]
        _ = (P.dim : ℝ) * B * ∑ a : Fin P.dim, ∫ y in P.region, (P.expr ξ y a) ^ 2 := by
              rw [integral_finset_sum _ fun a _ => hsq_int a]
    have hsum_sq : (∑ a : Fin P.dim, ∫ y in P.region, (P.expr ξ y a) ^ 2) ≤
        (chartSobolevNormVec P.region k 2 (P.expr ξ)) ^ 2 := by
      have h1 : (∑ a : Fin P.dim, ∫ y in P.region, (P.expr ξ y a) ^ 2) ≤
          ∑ a : Fin P.dim, (chartSobolevNorm P.region k 2 (fun y => P.expr ξ y a)) ^ 2 :=
        Finset.sum_le_sum fun a _ => integral_sq_le_chartSobolevNorm_sq (hξ.2.1 P a)
      have h2 : (∑ a : Fin P.dim, (chartSobolevNorm P.region k 2 (fun y => P.expr ξ y a)) ^ 2) ≤
          (∑ a : Fin P.dim, chartSobolevNorm P.region k 2 (fun y => P.expr ξ y a)) ^ 2 := by
        have hnn : ∀ a : Fin P.dim, 0 ≤ chartSobolevNorm P.region k 2 (fun y => P.expr ξ y a) := fun a =>
          ENNReal.toReal_nonneg
        have hle : ∀ a : Fin P.dim,
            (chartSobolevNorm P.region k 2 (fun y => P.expr ξ y a)) ^ 2 ≤
            chartSobolevNorm P.region k 2 (fun y => P.expr ξ y a) *
              (∑ b : Fin P.dim, chartSobolevNorm P.region k 2 (fun y => P.expr ξ y b)) := fun a => by
          rw [sq]
          exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun b _ => hnn b) (Finset.mem_univ a)) (hnn a)
        calc
          (∑ a : Fin P.dim, (chartSobolevNorm P.region k 2 (fun y => P.expr ξ y a)) ^ 2)
              ≤ ∑ a : Fin P.dim, chartSobolevNorm P.region k 2 (fun y => P.expr ξ y a) *
                  (∑ b : Fin P.dim, chartSobolevNorm P.region k 2 (fun y => P.expr ξ y b)) :=
                Finset.sum_le_sum fun a _ => hle a
          _ = (∑ a : Fin P.dim, chartSobolevNorm P.region k 2 (fun y => P.expr ξ y a)) ^ 2 := by
                rw [← Finset.sum_mul, sq]
      exact h1.trans h2
    have hvec_le : chartSobolevNormVec P.region k 2 (P.expr ξ) ≤ c'.sourceNorm ξ := by
      unfold FloerNormChoice.sourceNorm FloerNormChoice.alongNorm
      change chartSobolevNormVec P.region k 2 (P.expr ξ) ≤
        (∑ j' : Fin c'.m, chartSobolevNormVec (c'.patch j').region k 2 ((c'.patch j').expr ξ)) +
        ∑ b : Bool, floerTailNorm k δ c'.cut (F.tubeExpr b (c'.tube b) ξ)
      have h1 : chartSobolevNormVec P.region k 2 (P.expr ξ) ≤
          ∑ j' : Fin c'.m, chartSobolevNormVec (c'.patch j').region k 2 ((c'.patch j').expr ξ) :=
        Finset.single_le_sum (f := fun j' : Fin c'.m => chartSobolevNormVec (c'.patch j').region k 2 ((c'.patch j').expr ξ))
          (fun j' _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ j)
      have h2 : 0 ≤ ∑ b : Bool, floerTailNorm k δ c'.cut (F.tubeExpr b (c'.tube b) ξ) :=
        Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
      linarith
    have hvec_nn : 0 ≤ chartSobolevNormVec P.region k 2 (P.expr ξ) :=
      Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
    exact hint_le.trans (mul_le_mul_of_nonneg_left (hsum_sq.trans (pow_le_pow_left₀ hvec_nn hvec_le 2)) (by positivity))
  choose Cp hCp_nn hCp using hpatch_bd
  -- Bound on each end `b = true` and `b = false`
  have hend_bd : ∀ b : Bool, ∃ Ce : ℝ, 0 ≤ Ce ∧
      ∀ (ξ : FloerAlong F), ξ ∈ c'.sourceCarrier →
        (∫ y in (if b then endPeriod M else {y ∈ fundStrip | y 1 ≤ -M}),
          F.floerMetric (y 1) (floerPoint m.stage.map y) (ξ y) (ξ y)) ≤
        Ce * (c'.sourceNorm ξ) ^ 2 := by
    intro b
    have hρb : ∀ (t : FloerTime) (v : Fin (c'.tube b).n → ℝ), ‖v‖ ≤ (if b then ρt else ρf) → v ∈ (c'.tube b).dom t := by
      have htb : c'.tube b = m.src.choice.tube b := congrFun hc'_tube b
      cases b with
      | false => rw [htb]; exact hρf
      | true => rw [htb]; exact hρt
    have hsmall_b : ∀ (t : FloerTime) (r : ℝ), M ≤ r →
        m.stage.map.u (t, if b then r else -r) ∈ (c'.tube b).image t ∧
        ‖(c'.tube b).log t (m.stage.map.u (t, if b then r else -r))‖ ≤ (if b then ρt else ρf) / 2 := by
      intro t r hr
      have htb : c'.tube b = m.src.choice.tube b := congrFun hc'_tube b
      cases b with
      | false => rw [htb]; exact hNf t r (hM_Nf.trans hr)
      | true => rw [htb]; exact hNt t r (hM_Nt.trans hr)
    let At := c'.tube b
    let ρb : ℝ := if b then ρt else ρf
    let s₀ : ℝ := if b then (m.R : ℝ) else -(m.R : ℝ)
    let Kset : Set (ℝ × (Fin At.n → ℝ)) := Set.Icc 0 1 ×ˢ closedBall 0 ρb
    have hK_comp : IsCompact Kset := isCompact_Icc.prod (isCompact_closedBall 0 ρb)
    have hK_sub : Kset ⊆ {z : ℝ × (Fin At.n → ℝ) | z.2 ∈ At.dom (z.1 : FloerTime)} := by
      rintro ⟨t, v⟩ ⟨_, hv⟩
      exact hρb _ v (by simpa [mem_closedBall_zero_iff] using hv)
    have hE_bd : ∀ i j : Fin At.n, ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ Kset, |tubeMetricEntry F At s₀ i j z| ≤ B := by
      intro i j
      obtain ⟨B, hB⟩ := hK_comp.exists_bound_of_continuousOn
        ((continuousOn_tubeMetricEntry F At s₀ i j).mono hK_sub)
      exact ⟨max B 0, le_max_right _ _, fun z hz =>
        le_trans (by simpa [Real.norm_eq_abs] using hB z hz) (le_max_left B 0)⟩
    choose Bmat hBmat_nn hBmat using hE_bd
    let B : ℝ := ∑ i : Fin At.n, ∑ j : Fin At.n, Bmat i j
    have hB_nn : 0 ≤ B := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hBmat_nn i j
    have hB_le : ∀ i j : Fin At.n, ∀ z ∈ Kset, |tubeMetricEntry F At s₀ i j z| ≤ B := fun i j z hz => by
      have h1 : |tubeMetricEntry F At s₀ i j z| ≤ Bmat i j := hBmat i j z hz
      have h2 : Bmat i j ≤ ∑ j' : Fin At.n, Bmat i j' :=
        Finset.single_le_sum (fun j' _ => hBmat_nn i j') (Finset.mem_univ j)
      have h3 : (∑ j' : Fin At.n, Bmat i j') ≤ B :=
        Finset.single_le_sum (f := fun i' : Fin At.n => ∑ j' : Fin At.n, Bmat i' j')
          (fun i' _ => Finset.sum_nonneg fun j' _ => hBmat_nn i' j') (Finset.mem_univ i)
      linarith
    refine ⟨(At.n : ℝ) * B, by positivity, fun ξ hξ => ?_⟩
    obtain ⟨w₀, hw₀⟩ := m.src.isRealization.surj ξ (alongSet_change c' m.src.choice k
      (le_trans (by norm_num) m.stage.includeData.1.raw.small.1) le_rfl hξ)
    have h_all_int := floerMetric_integrableOn m w₀ w₀ ξ ξ hw₀ hw₀
    have hJ_const : ∀ y ∈ endPeriod M, F.path.J ((reflectAt b y) 1) = F.path.J s₀ := by
      intro y hy
      cases b with
      | true =>
        change m.stage.path.J (y 1) = m.stage.path.J (m.R : ℝ)
        rw [(m.stage.right (y 1) (hM_R.trans hy.2.2)).2, (m.stage.right (m.R : ℝ) le_rfl).2]
      | false =>
        have hr : (reflectAt false y) 1 = -(y 1) := by simp [reflectAt, planeDir]; ring
        change m.stage.path.J ((reflectAt false y) 1) = m.stage.path.J (-(m.R : ℝ))
        rw [hr, (m.stage.left (-(y 1)) (neg_le_neg (hM_R.trans hy.2.2))).2,
          (m.stage.left (-(m.R : ℝ)) le_rfl).2]
    have hpt_refl : ∀ y ∈ endPeriod M,
        F.floerMetric ((reflectAt b y) 1) (floerPoint m.stage.map (reflectAt b y))
          (ξ (reflectAt b y)) (ξ (reflectAt b y)) ≤
        (At.n : ℝ) * B * ∑ i : Fin At.n, (F.tubeExpr b At ξ y i) ^ 2 := by
      intro y hy
      have him : F.map.outward b y ∈ At.image (y 0 : FloerTime) := (hsmall_b _ _ hy.2.2).1
      have hout_eq : floerPoint m.stage.map (reflectAt b y) = F.map.outward b y := by
        cases b with
        | true => rfl
        | false =>
          simp only [floerPoint, FloerCylinderMap.outward, reflectAt, planeDir,
            Bool.false_eq_true, ↓reduceIte, PiLp.sub_apply, PiLp.smul_apply, EuclideanSpace.single_apply,
            Fin.reduceEq, smul_eq_mul, mul_zero, sub_zero, mul_one]
          congr 2; ring
      have hexp : At.exp (y 0 : FloerTime) (F.map.logAt b At y) = F.map.outward b y :=
        (At.exp_log _ _ him).2
      have hxi : mfderiv 𝓘(ℝ, Fin At.n → ℝ) F.target.I (At.exp (y 0 : FloerTime)) (F.map.logAt b At y)
          (F.tubeExpr b At ξ y) = ξ (reflectAt b y) := by
        simpa only [FloerCylinderMap.logAt, FloerCylinderInput.tubeExpr] using
          mfderiv_exp_comp_log At (y 0 : FloerTime) him (ξ (reflectAt b y))
      have heq : F.floerMetric ((reflectAt b y) 1) (floerPoint m.stage.map (reflectAt b y))
            (ξ (reflectAt b y)) (ξ (reflectAt b y)) =
          ∑ i : Fin At.n, ∑ j : Fin At.n,
            tubeMetricEntry F At s₀ i j (y 0, F.map.logAt b At y) *
              F.tubeExpr b At ξ y i * F.tubeExpr b At ξ y j := by
        rw [← floerMetric_tube_expand F At s₀ (y 0, F.map.logAt b At y) (F.tubeExpr b At ξ y) (F.tubeExpr b At ξ y)]
        rw [hxi, hexp, ← hout_eq]
        unfold FloerCylinderInput.floerMetric
        rw [hJ_const y hy]
      rw [heq]
      have hK : (y 0, F.map.logAt b At y) ∈ Kset := by
        refine ⟨⟨hy.1, hy.2.1.le⟩, ?_⟩
        rw [mem_closedBall_zero_iff]
        have hsm := (hsmall_b (y 0 : FloerTime) (y 1) hy.2.2).2
        have hρb_pos : 0 < ρb := by cases b <;> simpa [ρb]
        exact hsm.trans (by linarith)
      exact quad_form_le_sum_sq hB_nn (fun i j => hB_le i j _ hK) (F.tubeExpr b At ξ y)
    have hmeas_M : MeasurableSet (endPeriod M) :=
      (isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).measurableSet.inter
        ((isOpen_lt (EuclideanSpace.proj (0 : Fin 2)).continuous continuous_const).measurableSet.inter
          (isClosed_le continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).measurableSet)
    have htail_sq_int : ∀ i : Fin At.n, IntegrableOn (fun y => (F.tubeExpr b At ξ y i) ^ 2) (endPeriod M) volume := by
      intro i
      obtain ⟨G, hG, hfin⟩ := hξ.2.2 b
      have h00 : (0, 0) ∈ chartMultiIndices k := by simp [chartMultiIndices]
      have hae_sub : volume.restrict (endPeriod M) ≤ volume.restrict (endStrip M) := by
        refine Measure.restrict_mono_ae ?_
        have hzero : volume {y : PlaneCoord | y 1 = M} = 0 := by
          let S : Submodule ℝ PlaneCoord :=
            LinearMap.ker (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).toLinearMap
          have hS_ne : S ≠ ⊤ := by
            intro h
            have h1 : planeDir 1 ∈ S := by rw [h]; trivial
            simp [S, planeDir] at h1
          have htr : ({y : PlaneCoord | y 1 = M} : Set PlaneCoord) =
              (fun y : PlaneCoord => y + !₂[0, -M]) ⁻¹' (S : Set PlaneCoord) := by
            ext y; change y 1 = M ↔ (y + !₂[0, -M]) 1 = 0
            simp; constructor <;> intro h <;> linarith
          rw [htr, measure_preimage_add_right]
          exact Measure.addHaar_submodule volume S hS_ne
        filter_upwards [compl_mem_ae_iff.2 hzero] with y hy hyM
        exact lt_of_le_of_ne hyM.2.2 (Ne.symm hy)
      have hae : (fun y => F.tubeExpr b At ξ y i) =ᵐ[volume.restrict (endPeriod M)] G i (0, 0) :=
        ae_mono hae_sub (hG i (0, 0) h00).1
      have hfin_i : (∫⁻ y in endPeriod M, ENNReal.ofReal ((G i (0, 0) y) ^ 2 * Real.exp (2 * δ * y 1))) < ⊤ := by
        have h1 := Finset.single_le_sum
          (f := fun ab => ∫⁻ y in endPeriod M, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1)))
          (fun _ _ => zero_le _) h00
        have h2 := Finset.single_le_sum
          (f := fun i' => ∑ ab ∈ chartMultiIndices k,
            ∫⁻ y in endPeriod M, ENNReal.ofReal ((G i' ab y) ^ 2 * Real.exp (2 * δ * y 1)))
          (fun _ _ => zero_le _) (Finset.mem_univ i)
        exact lt_of_le_of_lt (h1.trans h2) hfin
      have hlt : (∫⁻ y in endPeriod M, ‖(G i (0, 0) y) ^ 2‖ₑ) < ⊤ := by
        calc
          (∫⁻ y in endPeriod M, ‖(G i (0, 0) y) ^ 2‖ₑ)
              ≤ ∫⁻ y in endPeriod M, ENNReal.ofReal ((G i (0, 0) y) ^ 2 * Real.exp (2 * δ * y 1)) := by
                refine setLIntegral_mono' hmeas_M fun y hy => ?_
                rw [Real.enorm_eq_ofReal (sq_nonneg _)]
                refine ENNReal.ofReal_le_ofReal ?_
                have hexp : 1 ≤ Real.exp (2 * δ * y 1) :=
                  Real.one_le_exp (by nlinarith [m.stage.small.2.1.le, c'.zero_le_cut, hy.2.2])
                nlinarith [sq_nonneg (G i (0, 0) y)]
          _ < ⊤ := hfin_i
      have hintG : IntegrableOn (fun y => (G i (0, 0) y) ^ 2) (endPeriod M) volume :=
        ⟨((hG i (0, 0) h00).2.2.mono_measure hae_sub).pow 2, by simpa [HasFiniteIntegral] using hlt⟩
      exact hintG.congr (hae.symm.mono fun _ hy => by dsimp only; rw [hy])
    have hrhs_int : IntegrableOn (fun y => (At.n : ℝ) * B * ∑ i : Fin At.n, (F.tubeExpr b At ξ y i) ^ 2)
        (endPeriod M) volume :=
      (integrable_finset_sum _ fun i _ => htail_sq_int i).const_mul _
    have hint_eq : (∫ y in (if b then endPeriod M else {y ∈ fundStrip | y 1 ≤ -M}),
          F.floerMetric (y 1) (floerPoint m.stage.map y) (ξ y) (ξ y)) =
        ∫ y in endPeriod M, F.floerMetric ((reflectAt b y) 1) (floerPoint m.stage.map (reflectAt b y))
          (ξ (reflectAt b y)) (ξ (reflectAt b y)) := by
      cases b with
      | true => rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        let refIso := ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge.reflIso false
        have href_eq : ∀ y : PlaneCoord, refIso y = reflectAt false y := fun y => by
          ext i; fin_cases i
          · simp [refIso, ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge.reflIso,
              Tube.refl1, reflectAt, planeDir]
          · simp [refIso, ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge.reflIso,
              Tube.refl1, reflectAt, planeDir]; ring
        have hpre : refIso ⁻¹' endPeriod M = {y ∈ fundStrip | y 1 ≤ -M} := by
          ext y
          have h0 : (refIso y) 0 = y 0 := by rw [href_eq]; simp [reflectAt, planeDir]
          have h1 : (refIso y) 1 = -(y 1) := by rw [href_eq]; simp [reflectAt, planeDir]; ring
          simp only [Set.mem_preimage, endPeriod, fundStrip, Set.mem_setOf_eq, h0, h1]
          constructor
          · rintro ⟨ha, hb, hc⟩; exact ⟨⟨ha, hb⟩, by linarith⟩
          · rintro ⟨⟨ha, hb⟩, hc⟩; exact ⟨ha, hb, by linarith⟩
        have hinv : ∀ y : PlaneCoord, reflectAt false (refIso y) = y := fun y => by
          rw [href_eq]; ext i; fin_cases i
          · simp [reflectAt, planeDir]
          · simp [reflectAt, planeDir]; ring
        have hch := refIso.measurePreserving.setIntegral_preimage_emb
          refIso.toHomeomorph.measurableEmbedding
          (fun y => F.floerMetric ((reflectAt false y) 1) (floerPoint m.stage.map (reflectAt false y))
            (ξ (reflectAt false y)) (ξ (reflectAt false y)))
          (endPeriod M)
        rw [hpre] at hch
        rw [← hch]
        refine setIntegral_congr_fun (measurableSet_fundStrip.inter
          (isClosed_le (EuclideanSpace.proj (1 : Fin 2)).continuous continuous_const).measurableSet)
          fun y _ => by rw [hinv]
    have hlhs_refl_int : IntegrableOn (fun y => F.floerMetric ((reflectAt b y) 1)
        (floerPoint m.stage.map (reflectAt b y)) (ξ (reflectAt b y)) (ξ (reflectAt b y)))
        (endPeriod M) volume := by
      cases b with
      | true => exact h_all_int.mono_set fun y hy => ⟨hy.1, hy.2.1⟩
      | false =>
        let refIso := ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge.reflIso false
        have href_eq : ∀ y : PlaneCoord, refIso y = reflectAt false y := fun y => by
          ext i; fin_cases i
          · simp [refIso, ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge.reflIso,
              Tube.refl1, reflectAt, planeDir]
          · simp [refIso, ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge.reflIso,
              Tube.refl1, reflectAt, planeDir]; ring
        have hpre : refIso ⁻¹' {y ∈ fundStrip | y 1 ≤ -M} = endPeriod M := by
          ext y
          have h0 : (refIso y) 0 = y 0 := by rw [href_eq]; simp [reflectAt, planeDir]
          have h1 : (refIso y) 1 = -(y 1) := by rw [href_eq]; simp [reflectAt, planeDir]; ring
          simp only [Set.mem_preimage, endPeriod, fundStrip, Set.mem_setOf_eq, h0, h1]
          constructor
          · rintro ⟨⟨ha, hb⟩, hc⟩; exact ⟨ha, hb, by linarith⟩
          · rintro ⟨ha, hb, hc⟩; exact ⟨⟨ha, hb⟩, by linarith⟩
        have hsub : IntegrableOn (fun y => F.floerMetric (y 1) (floerPoint m.stage.map y) (ξ y) (ξ y))
            {y ∈ fundStrip | y 1 ≤ -M} volume := h_all_int.mono_set fun y hy => hy.1
        have hcomp := (refIso.measurePreserving.integrableOn_comp_preimage
          refIso.toHomeomorph.measurableEmbedding).2 hsub
        rw [hpre] at hcomp
        exact hcomp.congr (Filter.Eventually.of_forall fun y => by
          dsimp only [Function.comp_apply]; rw [href_eq])
    rw [hint_eq]
    have h1 : (∫ y in endPeriod M, F.floerMetric ((reflectAt b y) 1) (floerPoint m.stage.map (reflectAt b y))
          (ξ (reflectAt b y)) (ξ (reflectAt b y))) ≤
        (At.n : ℝ) * B * ∑ i : Fin At.n, ∫ y in endPeriod M, (F.tubeExpr b At ξ y i) ^ 2 := by
      calc
        _ ≤ ∫ y in endPeriod M, (At.n : ℝ) * B * ∑ i : Fin At.n, (F.tubeExpr b At ξ y i) ^ 2 :=
            setIntegral_mono_on hlhs_refl_int hrhs_int hmeas_M hpt_refl
        _ = (At.n : ℝ) * B * ∫ y in endPeriod M, ∑ i : Fin At.n, (F.tubeExpr b At ξ y i) ^ 2 := by
            rw [integral_mul_left]
        _ = (At.n : ℝ) * B * ∑ i : Fin At.n, ∫ y in endPeriod M, (F.tubeExpr b At ξ y i) ^ 2 := by
            rw [integral_finset_sum _ fun i _ => htail_sq_int i]
    have h2 : (∑ i : Fin At.n, ∫ y in endPeriod M, (F.tubeExpr b At ξ y i) ^ 2) ≤
        (floerTailNorm k δ c'.cut (F.tubeExpr b (c'.tube b) ξ)) ^ 2 :=
      sum_integral_sq_le_floerTailNorm_sq m.stage.small.2.1.le c'.zero_le_cut (hξ.2.2 b)
    have h3 : floerTailNorm k δ c'.cut (F.tubeExpr b (c'.tube b) ξ) ≤ c'.sourceNorm ξ := by
      unfold FloerNormChoice.sourceNorm FloerNormChoice.alongNorm
      change floerTailNorm F.k F.δ c'.cut (F.tubeExpr b (c'.tube b) ξ) ≤ _
      have ha : 0 ≤ ∑ j : Fin c'.m, chartSobolevNormVec (c'.patch j).region F.k 2 ((c'.patch j).expr ξ) :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
      have hb : floerTailNorm F.k F.δ c'.cut (F.tubeExpr b (c'.tube b) ξ) ≤
          ∑ b' : Bool, floerTailNorm F.k F.δ c'.cut (F.tubeExpr b' (c'.tube b') ξ) :=
        Finset.single_le_sum
          (f := fun b' : Bool => floerTailNorm F.k F.δ c'.cut (F.tubeExpr b' (c'.tube b') ξ))
          (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ b)
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_left
      (h2.trans (pow_le_pow_left₀ ENNReal.toReal_nonneg h3 2)) (by positivity))
  choose Ce hCe_nn hCe using hend_bd
  let C_tot : ℝ := ((∑ j : Fin c'.m, Cp j) + Ce true + Ce false + 1) * K₂ ^ 2
  have hC_pos : 0 < C_tot := by
    have hsum_nn : 0 ≤ ∑ j : Fin c'.m, Cp j := Finset.sum_nonneg fun j _ => hCp_nn j
    have h1 : 0 < (∑ j : Fin c'.m, Cp j) + Ce true + Ce false + 1 := by
      linarith [hCe_nn true, hCe_nn false]
    exact mul_pos h1 (sq_pos_of_pos hK₂_pos)
  refine ⟨C_tot, hC_pos, fun w ξ hw => ?_⟩
  have hξ_c' : ξ ∈ c'.sourceCarrier :=
    alongSet_change m.src.choice c' k
      (le_trans (by norm_num) m.stage.includeData.1.raw.small.1) le_rfl
      (m.src.isRealization.rep_mem w ξ hw)
  have h_all_int := floerMetric_integrableOn m w w ξ ξ hw hw
  have hnn : ∀ y : PlaneCoord, 0 ≤ F.floerMetric (y 1) (floerPoint m.stage.map y) (ξ y) (ξ y) := fun y => by
    by_cases h0 : ξ y = 0
    · simp [h0, FloerCylinderInput.floerMetric]
    · exact (F.floerMetric_pos _ _ _ h0).le
  have hsub : fundStrip ⊆
      (⋃ j : Fin c'.m, (c'.patch j).region) ∪ endPeriod M ∪ {y ∈ fundStrip | y 1 ≤ -M} := by
    intro y hy
    by_cases h1 : M ≤ y 1
    · exact Or.inl (Or.inr ⟨hy.1, hy.2, h1⟩)
    · by_cases h2 : y 1 ≤ -M
      · exact Or.inr ⟨hy, h2⟩
      · exact Or.inl (Or.inl (c'.covers ⟨hy.1, hy.2.le, abs_le.2 ⟨by linarith, by linarith⟩⟩))
  -- Split `fundStrip` using `setIntegral_mono_set` and `setIntegral_union_le`
  have hint_pos : IntegrableOn (fun y => F.floerMetric (y 1) (floerPoint m.stage.map y) (ξ y) (ξ y))
      (endPeriod M) volume := h_all_int.mono_set fun y hy => ⟨hy.1, hy.2.1⟩
  have hint_neg : IntegrableOn (fun y => F.floerMetric (y 1) (floerPoint m.stage.map y) (ξ y) (ξ y))
      {y ∈ fundStrip | y 1 ≤ -M} volume := h_all_int.mono_set fun y hy => hy.1
  have hint_patch : ∀ j : Fin c'.m,
      IntegrableOn (fun y => F.floerMetric (y 1) (floerPoint m.stage.map y) (ξ y) (ξ y))
        ((c'.patch j).region ∩ fundStrip) volume := fun j =>
    h_all_int.mono_set Set.inter_subset_right
  have hsub' : fundStrip ⊆
      (⋃ j ∈ (Finset.univ : Finset (Fin c'.m)), ((c'.patch j).region ∩ fundStrip)) ∪
        (endPeriod M ∪ {y ∈ fundStrip | y 1 ≤ -M}) := by
    intro y hy
    rcases hsub hy with (h1 | h2) | h3
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.1 h1
      exact Or.inl (Set.mem_biUnion (Finset.mem_univ j) ⟨hj, hy⟩)
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h3)
  have hint_U : IntegrableOn (fun y => F.floerMetric (y 1) (floerPoint m.stage.map y) (ξ y) (ξ y))
      (⋃ j ∈ (Finset.univ : Finset (Fin c'.m)), ((c'.patch j).region ∩ fundStrip)) volume :=
    integrableOn_finset_iUnion.2 fun j _ => hint_patch j
  have h_union_le : ∀ {s t : Set PlaneCoord}, MeasurableSet s → MeasurableSet t →
      IntegrableOn (fun y => F.floerMetric (y 1) (floerPoint m.stage.map y) (ξ y) (ξ y)) s volume →
      IntegrableOn (fun y => F.floerMetric (y 1) (floerPoint m.stage.map y) (ξ y) (ξ y)) t volume →
      (∫ y in s ∪ t, F.floerMetric (y 1) (floerPoint m.stage.map y) (ξ y) (ξ y)) ≤
        (∫ y in s, F.floerMetric (y 1) (floerPoint m.stage.map y) (ξ y) (ξ y)) +
        (∫ y in t, F.floerMetric (y 1) (floerPoint m.stage.map y) (ξ y) (ξ y)) := by
    intro s t hs_m ht_m hs ht
    rw [show s ∪ t = s ∪ (t \ s) from Set.union_diff_self.symm,
      setIntegral_union disjoint_sdiff_self_right (ht_m.diff hs_m) hs (ht.mono_set Set.diff_subset)]
    have hdiff_le : (∫ y in t \ s, F.floerMetric (y 1) (floerPoint m.stage.map y) (ξ y) (ξ y)) ≤
        (∫ y in t, F.floerMetric (y 1) (floerPoint m.stage.map y) (ξ y) (ξ y)) :=
      setIntegral_mono_set ht (Filter.Eventually.of_forall hnn)
        (Filter.Eventually.of_forall fun _ hx => Set.diff_subset hx)
    linarith
  have hmeas_pos : MeasurableSet (endPeriod M) :=
    (isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).measurableSet.inter
      ((isOpen_lt (EuclideanSpace.proj (0 : Fin 2)).continuous continuous_const).measurableSet.inter
        (isClosed_le continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).measurableSet)
  have hmeas_neg : MeasurableSet {y ∈ fundStrip | y 1 ≤ -M} :=
    measurableSet_fundStrip.inter
      (isClosed_le (EuclideanSpace.proj (1 : Fin 2)).continuous continuous_const).measurableSet
  have hmeas_patch : ∀ j : Fin c'.m, MeasurableSet ((c'.patch j).region ∩ fundStrip) := fun j =>
    (c'.patch j).isOpen_region.measurableSet.inter measurableSet_fundStrip
  have hmeas_U : MeasurableSet (⋃ j ∈ (Finset.univ : Finset (Fin c'.m)), ((c'.patch j).region ∩ fundStrip)) :=
    Finset.measurableSet_biUnion _ fun j _ => hmeas_patch j
  have h_le_union :
      (∫ y in fundStrip, F.floerMetric (y 1) (floerPoint m.stage.map y) (ξ y) (ξ y)) ≤
      (∑ j : Fin c'.m, ∫ y in ((c'.patch j).region ∩ fundStrip),
        F.floerMetric (y 1) (floerPoint m.stage.map y) (ξ y) (ξ y)) +
      (∫ y in endPeriod M, F.floerMetric (y 1) (floerPoint m.stage.map y) (ξ y) (ξ y)) +
      (∫ y in {y ∈ fundStrip | y 1 ≤ -M}, F.floerMetric (y 1) (floerPoint m.stage.map y) (ξ y) (ξ y)) := by
    have h1 := setIntegral_mono_set (s := fundStrip) (hint_U.union (hint_pos.union hint_neg))
      (Filter.Eventually.of_forall hnn) (Filter.Eventually.of_forall fun _ hx => hsub' hx)
    have h2 := h_union_le hmeas_U (hmeas_pos.union hmeas_neg) hint_U (hint_pos.union hint_neg)
    have h3 := h_union_le hmeas_pos hmeas_neg hint_pos hint_neg
    have h4 : (∫ y in (⋃ j ∈ (Finset.univ : Finset (Fin c'.m)), ((c'.patch j).region ∩ fundStrip)),
          F.floerMetric (y 1) (floerPoint m.stage.map y) (ξ y) (ξ y)) ≤
        ∑ j : Fin c'.m, ∫ y in ((c'.patch j).region ∩ fundStrip),
          F.floerMetric (y 1) (floerPoint m.stage.map y) (ξ y) (ξ y) := by
      have hgen : ∀ s : Finset (Fin c'.m),
          (∫ y in (⋃ j ∈ s, ((c'.patch j).region ∩ fundStrip)),
            F.floerMetric (y 1) (floerPoint m.stage.map y) (ξ y) (ξ y)) ≤
          ∑ j ∈ s, ∫ y in ((c'.patch j).region ∩ fundStrip),
            F.floerMetric (y 1) (floerPoint m.stage.map y) (ξ y) (ξ y) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
          have h_u := h_union_le (s := (c'.patch a).region ∩ fundStrip)
            (t := ⋃ j ∈ s, ((c'.patch j).region ∩ fundStrip))
            (hmeas_patch a)
            (Finset.measurableSet_biUnion s fun j _ => hmeas_patch j)
            (hint_patch a) (integrableOn_finset_iUnion.2 fun j _ => hint_patch j)
          linarith
      exact hgen Finset.univ
    linarith
  have h_patch_mono : ∀ j : Fin c'.m,
      (∫ y in ((c'.patch j).region ∩ fundStrip),
        F.floerMetric (y 1) (floerPoint m.stage.map y) (ξ y) (ξ y)) ≤
      Cp j * (c'.sourceNorm ξ) ^ 2 := fun j => by
    have h_int_P : IntegrableOn (fun y => F.floerMetric (y 1) (F.liftMap y) (ξ y) (ξ y))
        (c'.patch j).region volume := by
      -- Use `floerMetric_integrableOn_patch` indirectly: `hCp j ξ hξ_c'` already used `hlhs_int`,
      -- or directly bound via `setIntegral_mono_set` on `P.region`? Wait: let's just observe
      -- `floerPoint m.stage.map = F.liftMap`, and on `P.region` `F.floerMetric` is integrable by
      -- compactness of `closure P.region` and `W^{k,2}`!
      let P := c'.patch j
      have hsub_tr : P.region ∩ fundStrip ⊆ P.region := Set.inter_subset_left
      -- Actually `h_int_P` is needed for `setIntegral_mono_set`; let's check `floerMetric_integrableOn`?
      -- Even simpler: `P.region` is bounded, so covered by finitely many integer time translates of `fundStrip`!
      -- Wait: `floerMetric` is periodic in `y 0`! Better: just use `setIntegral_mono_set` on a bounded set:
      obtain ⟨R, hR⟩ := P.isCompact_closure.isBounded.subset_closedBall 0
      let N : ℕ := Nat.ceil R + 1
      have hcov : P.region ⊆ ⋃ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          (fun y : PlaneCoord => y + (n : ℝ) • planeDir 0) '' fundStrip := by
        intro y hy
        have hyn : ‖y‖ ≤ R := by simpa [mem_closedBall_zero_iff] using hR (subset_closure hy)
        have hy0 : |y 0| ≤ R := by
          have h0 := abs_real_inner_le_norm (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) y
          have h0' : |y 0| ≤ ‖y‖ := by simpa [EuclideanSpace.inner_single_left] using h0
          exact h0'.trans hyn
        let n : ℤ := ⌊y 0⌋
        refine Set.mem_iUnion₂.2 ⟨n, ?_, ⟨y - (n : ℝ) • planeDir 0, ?_, by module⟩⟩
        · rw [Finset.mem_Icc]
          have hR_le : R ≤ (Nat.ceil R : ℝ) := Nat.le_ceil R
          have hlo : -(N : ℝ) ≤ (n : ℝ) := by
            have := (abs_le.1 hy0).1
            have := Int.lt_floor_add_one (y 0)
            push_cast [N]; linarith
          have hhi : (n : ℝ) ≤ (N : ℝ) := by
            have := (abs_le.1 hy0).2
            have := Int.floor_le (y 0)
            push_cast [N]; linarith
          exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
        · simp only [fundStrip, Set.mem_setOf_eq, PiLp.sub_apply, PiLp.smul_apply, planeDir,
            EuclideanSpace.single_apply, ↓reduceIte, smul_eq_mul, mul_one, n]
          exact ⟨sub_nonneg.2 (Int.floor_le (y 0)), by linarith [Int.lt_floor_add_one (y 0)]⟩
      refine (integrableOn_finset_iUnion.2 fun n _ => ?_).mono_set hcov
      have hmp := measurePreserving_add_right (volume : Measure PlaneCoord) ((n : ℝ) • planeDir 0)
      have hme := (Homeomorph.addRight ((n : ℝ) • planeDir 0)).measurableEmbedding
      have him : (fun y : PlaneCoord => y + (n : ℝ) • planeDir 0) '' fundStrip =
          (fun y : PlaneCoord => y + (-(n : ℝ)) • planeDir 0) ⁻¹' fundStrip := by
        ext y; simp only [Set.mem_image, Set.mem_preimage]
        constructor
        · rintro ⟨z, hz, rfl⟩; convert hz using 1; module
        · intro hy; exact ⟨y + (-(n : ℝ)) • planeDir 0, hy, by module⟩
      rw [him]
      have hcomp := ((measurePreserving_add_right (volume : Measure PlaneCoord)
        ((-(n : ℝ)) • planeDir 0)).integrableOn_comp_preimage
        (Homeomorph.addRight ((-(n : ℝ)) • planeDir 0)).measurableEmbedding).2 h_all_int
      -- Periodic a.e. invariance of `floerMetric` under `n • planeDir 0`
      have hper_z : ∀ m_int : ℤ, ∀ᵐ y : PlaneCoord, ξ (y + (m_int : ℝ) • planeDir 0) = ξ y := by
        have h1 := (m.src.isRealization.rep_mem w ξ hw).1
        have hneg1 : ∀ᵐ y : PlaneCoord, ξ (y + (-1 : ℝ) • planeDir 0) = ξ y := by
          have h := (measurePreserving_add_right (volume : Measure PlaneCoord) ((-1 : ℝ) • planeDir 0)).quasiMeasurePreserving.ae h1
          filter_upwards [h] with y hy
          have ha : y + (-1 : ℝ) • planeDir 0 + planeDir 0 = y := by module
          rw [ha] at hy; exact hy.symm
        intro m_int
        have hnat : ∀ k₀ : ℕ, ∀ᵐ y : PlaneCoord, ξ (y + (k₀ : ℝ) • planeDir 0) = ξ y := by
          intro k₀; induction k₀ with
          | zero => filter_upwards with y; simp
          | succ k₀ ih =>
            have h := (measurePreserving_add_right (volume : Measure PlaneCoord) ((k₀ : ℝ) • planeDir 0)).quasiMeasurePreserving.ae h1
            filter_upwards [ih, h] with y hy1 hy2
            have ha : y + ((k₀ + 1 : ℕ) : ℝ) • planeDir 0 = y + (k₀ : ℝ) • planeDir 0 + planeDir 0 := by
              push_cast; module
            rw [ha, hy2, hy1]
        have hneg : ∀ k₀ : ℕ, ∀ᵐ y : PlaneCoord, ξ (y + (-(k₀ : ℝ)) • planeDir 0) = ξ y := by
          intro k₀; induction k₀ with
          | zero => filter_upwards with y; simp
          | succ k₀ ih =>
            have h := (measurePreserving_add_right (volume : Measure PlaneCoord) ((-(k₀ : ℝ)) • planeDir 0)).quasiMeasurePreserving.ae hneg1
            filter_upwards [ih, h] with y hy1 hy2
            have ha : y + (-((k₀ + 1 : ℕ) : ℝ)) • planeDir 0 =
                y + (-(k₀ : ℝ)) • planeDir 0 + (-1 : ℝ) • planeDir 0 := by
              push_cast; module
            rw [ha, hy2, hy1]
        cases m_int with
        | ofNat k₀ => simpa using hnat k₀
        | negSucc k₀ =>
          have hcast : ((Int.negSucc k₀ : ℤ) : ℝ) = -((k₀ + 1 : ℕ) : ℝ) := Int.cast_negSucc k₀
          rw [hcast]; exact hneg (k₀ + 1)
      refine hcomp.congr ?_
      filter_upwards [ae_restrict_of_ae (hper_z (-n))] with y hy
      dsimp only [Function.comp_apply]
      have hy0 : ((y + (-(n : ℝ)) • planeDir 0) 0 : FloerTime) = (y 0 : FloerTime) := by
        have h : (y + (-(n : ℝ)) • planeDir 0) 0 = y 0 + ((-n : ℤ) : ℝ) := by
          simp [planeDir]
        rw [h]
        exact QuotientAddGroup.eq.mpr (by simp [AddSubgroup.mem_zmultiples_iff])
      have hy1 : (y + (-(n : ℝ)) • planeDir 0) 1 = y 1 := by simp [planeDir]
      have hpt_eq : floerPoint m.stage.map (y + (-(n : ℝ)) • planeDir 0) = floerPoint m.stage.map y := by
        change m.stage.map.u (((y + (-(n : ℝ)) • planeDir 0) 0 : FloerTime), (y + (-(n : ℝ)) • planeDir 0) 1) =
          m.stage.map.u ((y 0 : FloerTime), y 1)
        rw [hy0, hy1]
      rw [Int.cast_neg] at hy
      rw [hy1, hpt_eq, hy]
      rfl
    exact (setIntegral_mono_set h_int_P (Filter.Eventually.of_forall hnn)
      (Filter.Eventually.of_forall fun _ hx => Set.inter_subset_left hx)).trans (hCp j ξ hξ_c')
  have hnorm_le : c'.sourceNorm ξ ≤ K₂ * ‖w‖ := (hK₂ w ξ hw).2
  have hnorm_nn : 0 ≤ c'.sourceNorm ξ := by
    unfold FloerNormChoice.sourceNorm FloerNormChoice.alongNorm
    exact add_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
      (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
  have h1 : (∫ y in fundStrip, F.floerMetric (y 1) (floerPoint m.stage.map y) (ξ y) (ξ y)) ≤
      ((∑ j : Fin c'.m, Cp j) + Ce true + Ce false) * (c'.sourceNorm ξ) ^ 2 := by
    have hp := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h_patch_mono j
    rw [← Finset.sum_mul] at hp
    have ht := hCe true ξ hξ_c'
    have hf := hCe false ξ hξ_c'
    simp only [↓reduceIte, Bool.false_eq_true] at ht hf
    linarith
  have h2 : ((∑ j : Fin c'.m, Cp j) + Ce true + Ce false) * (c'.sourceNorm ξ) ^ 2 ≤
      ((∑ j : Fin c'.m, Cp j) + Ce true + Ce false + 1) * (K₂ * ‖w‖) ^ 2 := by
    have hsum_nn : 0 ≤ (∑ j : Fin c'.m, Cp j) + Ce true + Ce false := by
      linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => hCp_nn j, hCe_nn true, hCe_nn false]
    have hsq := pow_le_pow_left₀ hnorm_nn hnorm_le 2
    nlinarith
  calc
    (∫ y in fundStrip, F.floerMetric (y 1) (floerPoint m.stage.map y) (ξ y) (ξ y))
        ≤ ((∑ j : Fin c'.m, Cp j) + Ce true + Ce false + 1) * (K₂ * ‖w‖) ^ 2 := h1.trans h2
    _ = C_tot * ‖w‖ ^ 2 := by simp only [C_tot]; ring

private theorem tail_sq_integrableOn {n k : ℕ} {δ R : ℝ} (hδ : 0 ≤ δ) (hR : 0 ≤ R)
    {f : PlaneCoord → Fin n → ℝ} (htail : IsFloerTail k δ R f) :
    ∀ i : Fin n, IntegrableOn (fun z => (f z i) ^ 2) (endPeriod R) volume := by
  intro i
  obtain ⟨G, hG, hfin⟩ := htail
  have h00 : (0, 0) ∈ chartMultiIndices k := by simp [chartMultiIndices]
  have hmeas_R : MeasurableSet (endPeriod R) :=
    (isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).measurableSet.inter
      ((isOpen_lt (EuclideanSpace.proj (0 : Fin 2)).continuous continuous_const).measurableSet.inter
        (isClosed_le continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).measurableSet)
  have hae_sub : volume.restrict (endPeriod R) ≤ volume.restrict (endStrip R) := by
    refine Measure.restrict_mono_ae ?_
    have hzero : volume {z : PlaneCoord | z 1 = R} = 0 := by
      let S : Submodule ℝ PlaneCoord :=
        LinearMap.ker (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).toLinearMap
      have hS_ne : S ≠ ⊤ := by
        intro h
        have hmem : planeDir 1 ∈ S := by rw [h]; trivial
        have h1 : (planeDir 1) 1 = 0 := hmem
        simp [planeDir] at h1
      have htr : ({z : PlaneCoord | z 1 = R} : Set PlaneCoord) =
          (fun z : PlaneCoord => z + !₂[0, -R]) ⁻¹' (S : Set PlaneCoord) := by
        ext z; change z 1 = R ↔ (z + !₂[0, -R]) 1 = 0
        simp; constructor <;> intro h <;> linarith
      rw [htr, measure_preimage_add_right]
      exact Measure.addHaar_submodule volume S hS_ne
    filter_upwards [compl_mem_ae_iff.2 hzero] with z hz hzN
    exact lt_of_le_of_ne hzN.2.2 (Ne.symm hz)
  have hae : (fun z => f z i) =ᵐ[volume.restrict (endPeriod R)] G i (0, 0) :=
    ae_mono hae_sub (hG i (0, 0) h00).1
  have hfin_i : (∫⁻ z in endPeriod R, ENNReal.ofReal ((G i (0, 0) z) ^ 2 * Real.exp (2 * δ * z 1))) < ⊤ := by
    have hstep1 : (∫⁻ z in endPeriod R, ENNReal.ofReal ((G i (0, 0) z) ^ 2 * Real.exp (2 * δ * z 1))) ≤
        ∑ ab ∈ chartMultiIndices k, ∫⁻ z in endPeriod R, ENNReal.ofReal ((G i ab z) ^ 2 * Real.exp (2 * δ * z 1)) :=
      Finset.single_le_sum (f := fun ab => ∫⁻ z in endPeriod R, ENNReal.ofReal ((G i ab z) ^ 2 * Real.exp (2 * δ * z 1)))
        (fun _ _ => zero_le _) h00
    have hstep2 : (∑ ab ∈ chartMultiIndices k, ∫⁻ z in endPeriod R, ENNReal.ofReal ((G i ab z) ^ 2 * Real.exp (2 * δ * z 1))) ≤
        floerTailJetPow k δ R G :=
      Finset.single_le_sum (f := fun i' : Fin n => ∑ ab ∈ chartMultiIndices k,
          ∫⁻ z in endPeriod R, ENNReal.ofReal ((G i' ab z) ^ 2 * Real.exp (2 * δ * z 1)))
        (fun _ _ => zero_le _) (Finset.mem_univ i)
    exact lt_of_le_of_lt (hstep1.trans hstep2) hfin
  have hlt : (∫⁻ z in endPeriod R, ‖(G i (0, 0) z) ^ 2‖ₑ) < ⊤ := by
    calc
      _ ≤ ∫⁻ z in endPeriod R, ENNReal.ofReal ((G i (0, 0) z) ^ 2 * Real.exp (2 * δ * z 1)) := by
          refine setLIntegral_mono' hmeas_R fun z hz => ?_
          rw [Real.enorm_eq_ofReal (sq_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hexp : 1 ≤ Real.exp (2 * δ * z 1) :=
            Real.one_le_exp (by nlinarith [hz.2.2])
          nlinarith [sq_nonneg (G i (0, 0) z)]
      _ < ⊤ := hfin_i
  have hintG : IntegrableOn (fun z => (G i (0, 0) z) ^ 2) (endPeriod R) volume :=
    ⟨((hG i (0, 0) h00).2.2.mono_measure hae_sub).pow 2, by simpa [HasFiniteIntegral] using hlt⟩
  exact hintG.congr (hae.symm.mono fun _ hz => by dsimp only; rw [hz])

/-- Uniform-in-`L` `L²` bound on glued sections `glueSecRep d A L ξ₁ ξ₂`. -/
theorem exists_glueSec_l2_bound
    (m₁ : FloerModelledDatum T p q k δ) (m₂ : FloerModelledDatum T q r k δ)
    (hmatch : m₁.stage.path.matches m₂.stage.path) (A : FloerTube q) :
    ∃ (C : ℝ) (ρ : ℝ) (L_gl : ℝ), 0 < C ∧ 0 < ρ ∧ 10 ≤ L_gl ∧
      (∀ (t : FloerTime) (v : Fin A.n → ℝ), ‖v‖ ≤ ρ → v ∈ A.dom t) ∧
      ∀ (L : ℝ) (d : FloerGluingDiagram m₁ m₂),
        d.IsPregluing A L → L_gl ≤ L →
        HalfNeckTubeProp d A L ρ ∧
        ∀ (hL2 : d.L2Sub = ⊤) (w₁ : m₁.W) (w₂ : m₂.W)
          (ξ₁ : FloerAlong m₁.stage.includeData.1.raw)
          (ξ₂ : FloerAlong m₂.stage.includeData.1.raw)
          (w₃ : d.glued.W),
          m₁.src.rel w₁ ξ₁ → m₂.src.rel w₂ ξ₂ →
          d.glued.src.rel w₃ (glueSecRep d A L ξ₁ ξ₂) →
          d.inner ⟨w₃, hL2.symm ▸ Submodule.mem_top⟩ ⟨w₃, hL2.symm ▸ Submodule.mem_top⟩ ≤
            C * (‖w₁‖ ^ 2 + ‖w₂‖ ^ 2) := by
  obtain ⟨ρ, hρ_pos, hρ_dom, L_half, hL_half10, hHalf⟩ := exists_half_neck_inTube m₁ m₂ hmatch A
  obtain ⟨Cm₁, hCm₁_pos, hCm₁⟩ := exists_l2_bound_single m₁
  obtain ⟨Cm₂, hCm₂_pos, hCm₂⟩ := exists_l2_bound_single m₂
  obtain ⟨c₁, hc₁_cut, hc₁_tube⟩ := exists_tube_normChoice_left m₁ A
  obtain ⟨c₂, hc₂_cut, hc₂_tube⟩ := exists_tube_normChoice_right m₂ A
  obtain ⟨_, K₁, _, hK₁_pos, hK₁⟩ := normChoice_equiv_source m₁ c₁
  obtain ⟨_, K₂, _, hK₂_pos, hK₂⟩ := normChoice_equiv_source m₂ c₂
  -- Uniform tube metric bound on `Icc 0 1 × closedBall 0 ρ` for `J = m₁.stage.path.minus`
  let F₁ := m₁.stage.includeData.1.raw
  let s₀ : ℝ := -(m₁.R : ℝ)
  have hJ_s₀ : F₁.path.J s₀ = m₁.stage.path.minus := (m₁.stage.left s₀ le_rfl).2
  let Kset : Set (ℝ × (Fin A.n → ℝ)) := Set.Icc 0 1 ×ˢ closedBall 0 ρ
  have hK_comp : IsCompact Kset := isCompact_Icc.prod (isCompact_closedBall 0 ρ)
  have hK_sub : Kset ⊆ {z : ℝ × (Fin A.n → ℝ) | z.2 ∈ A.dom (z.1 : FloerTime)} := by
    rintro ⟨t, v⟩ ⟨_, hv⟩
    exact hρ_dom _ v (by simpa [mem_closedBall_zero_iff] using hv)
  have hE_bd : ∀ i j : Fin A.n, ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ Kset, |tubeMetricEntry F₁ A s₀ i j z| ≤ B := by
    intro i j
    obtain ⟨B, hB⟩ := hK_comp.exists_bound_of_continuousOn
      ((continuousOn_tubeMetricEntry F₁ A s₀ i j).mono hK_sub)
    exact ⟨max B 0, le_max_right _ _, fun z hz =>
      le_trans (by simpa [Real.norm_eq_abs] using hB z hz) (le_max_left B 0)⟩
  choose Bmat hBmat_nn hBmat using hE_bd
  let B : ℝ := ∑ i : Fin A.n, ∑ j : Fin A.n, Bmat i j
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hBmat_nn i j
  have hB_le : ∀ i j : Fin A.n, ∀ z ∈ Kset, |tubeMetricEntry F₁ A s₀ i j z| ≤ B := fun i j z hz => by
    have h1 : |tubeMetricEntry F₁ A s₀ i j z| ≤ Bmat i j := hBmat i j z hz
    have h2 : Bmat i j ≤ ∑ j' : Fin A.n, Bmat i j' :=
      Finset.single_le_sum (fun j' _ => hBmat_nn i j') (Finset.mem_univ j)
    have h3 : (∑ j' : Fin A.n, Bmat i j') ≤ B :=
      Finset.single_le_sum (f := fun i' : Fin A.n => ∑ j' : Fin A.n, Bmat i' j')
        (fun i' _ => Finset.sum_nonneg fun j' _ => hBmat_nn i' j') (Finset.mem_univ i)
    linarith
  let C_tube : ℝ := (A.n : ℝ) * B
  have hC_tube_nn : 0 ≤ C_tube := by positivity
  let L_gl : ℝ := max L_half (max (c₁.cut + 2) (c₂.cut + 2))
  have hL_gl10 : 10 ≤ L_gl := hL_half10.trans (le_max_left _ _)
  let C : ℝ := 2 * max (Cm₁ + C_tube * K₁ ^ 2) (Cm₂ + C_tube * K₂ ^ 2)
  have hC_pos : 0 < C := by
    have hpos1 : 0 < Cm₁ + C_tube * K₁ ^ 2 := by positivity
    have hle1 : Cm₁ + C_tube * K₁ ^ 2 ≤ max (Cm₁ + C_tube * K₁ ^ 2) (Cm₂ + C_tube * K₂ ^ 2) := le_max_left _ _
    dsimp only [C]; linarith
  refine ⟨C, ρ, L_gl, hC_pos, hρ_pos, hL_gl10, hρ_dom, fun L d hd hL => ?_⟩
  have hL_half : L_half ≤ L := (le_max_left _ _).trans hL
  have hL_c1 : c₁.cut + 2 ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have hL_c2 : c₂.cut + 2 ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  have htube := hHalf L d hd hL_half
  refine ⟨htube, fun hL2 w₁ w₂ ξ₁ ξ₂ w₃ h₁ h₂ h₃ => ?_⟩
  let Fg := d.glued.stage.includeData.1.raw
  have hl2 := d.inner_l2 w₃ w₃ (glueSecRep d A L ξ₁ ξ₂) (glueSecRep d A L ξ₁ ξ₂)
    (hL2.symm ▸ Submodule.mem_top) (hL2.symm ▸ Submodule.mem_top) h₃ h₃
  rw [hl2.2]
  have hint_gl : IntegrableOn (fun y => Fg.floerMetric (y 1) (floerPoint d.glued.stage.map y)
      (glueSecRep d A L ξ₁ ξ₂ y) (glueSecRep d A L ξ₁ ξ₂ y)) fundStrip volume := hl2.1
  -- Separate left and right using `g(u + v, u + v) ≤ 2 g(u, u) + 2 g(v, v)`
  have hξ₁_mem := m₁.src.isRealization.rep_mem w₁ ξ₁ h₁
  have hξ₂_mem := m₂.src.isRealization.rep_mem w₂ ξ₂ h₂
  obtain ⟨wL, hwL⟩ := d.glued.src.isRealization.surj _
    (glueSecLeft_mem d A L ρ hd (hL_gl10.trans hL) htube hξ₁_mem)
  obtain ⟨wR, hwR⟩ := d.glued.src.isRealization.surj _
    (glueSecRight_mem d A L ρ hd (hL_gl10.trans hL) htube hξ₂_mem)
  have hint_L := floerMetric_integrableOn d.glued wL wL _ _ hwL hwL
  have hint_R := floerMetric_integrableOn d.glued wR wR _ _ hwR hwR
  have hsplit_int : (∫ y in fundStrip, Fg.floerMetric (y 1) (floerPoint d.glued.stage.map y)
        (glueSecRep d A L ξ₁ ξ₂ y) (glueSecRep d A L ξ₁ ξ₂ y)) ≤
      2 * (∫ y in fundStrip, Fg.floerMetric (y 1) (floerPoint d.glued.stage.map y)
        (glueSecLeft d A L ξ₁ y) (glueSecLeft d A L ξ₁ y)) +
      2 * (∫ y in fundStrip, Fg.floerMetric (y 1) (floerPoint d.glued.stage.map y)
        (glueSecRight d A L ξ₂ y) (glueSecRight d A L ξ₂ y)) := by
    have hpt : ∀ y : PlaneCoord,
        Fg.floerMetric (y 1) (floerPoint d.glued.stage.map y)
          (glueSecRep d A L ξ₁ ξ₂ y) (glueSecRep d A L ξ₁ ξ₂ y) ≤
        2 * Fg.floerMetric (y 1) (floerPoint d.glued.stage.map y)
          (glueSecLeft d A L ξ₁ y) (glueSecLeft d A L ξ₁ y) +
        2 * Fg.floerMetric (y 1) (floerPoint d.glued.stage.map y)
          (glueSecRight d A L ξ₂ y) (glueSecRight d A L ξ₂ y) := by
      intro y
      let u := glueSecLeft d A L ξ₁ y
      let v := glueSecRight d A L ξ₂ y
      let g := Fg.floerMetric (y 1) (floerPoint d.glued.stage.map y)
      have hdiff_nn : 0 ≤ g (u - v) (u - v) := by
        by_cases h0 : u - v = 0
        · simp [h0, g, FloerCylinderInput.floerMetric]
        · exact (Fg.floerMetric_pos _ _ _ h0).le
      have h1 : g (u + v) (u + v) = g u u + g u v + g v u + g v v := by
        simp only [g, FloerCylinderInput.floerMetric, map_add, LinearMap.add_apply]; ring
      have h2 : g (u - v) (u - v) = g u u - g u v - g v u + g v v := by
        simp only [g, FloerCylinderInput.floerMetric, map_sub, LinearMap.sub_apply]; ring
      change g (u + v) (u + v) ≤ 2 * g u u + 2 * g v v
      linarith
    calc
      _ ≤ ∫ y in fundStrip,
            (2 * Fg.floerMetric (y 1) (floerPoint d.glued.stage.map y)
              (glueSecLeft d A L ξ₁ y) (glueSecLeft d A L ξ₁ y) +
            2 * Fg.floerMetric (y 1) (floerPoint d.glued.stage.map y)
              (glueSecRight d A L ξ₂ y) (glueSecRight d A L ξ₂ y)) :=
          setIntegral_mono_on hint_gl ((hint_L.const_mul 2).add (hint_R.const_mul 2))
            measurableSet_fundStrip fun y _ => hpt y
      _ = _ := by rw [integral_add (hint_L.const_mul 2) (hint_R.const_mul 2),
          integral_mul_left, integral_mul_left]
  -- Bound the left integral `≤ (Cm₁ + C_tube * K₁ ^ 2) * ‖w₁‖ ^ 2`
  have hL_bd : (∫ y in fundStrip, Fg.floerMetric (y 1) (floerPoint d.glued.stage.map y)
        (glueSecLeft d A L ξ₁ y) (glueSecLeft d A L ξ₁ y)) ≤
      (Cm₁ + C_tube * K₁ ^ 2) * ‖w₁‖ ^ 2 := by
    let S₁ : Set PlaneCoord := {y ∈ fundStrip | 1 ≤ y 1}
    let S₂ : Set PlaneCoord := {y ∈ fundStrip | 1 - L / 2 ≤ y 1 ∧ y 1 < 1}
    let S₃ : Set PlaneCoord := {y ∈ fundStrip | y 1 < 1 - L / 2}
    have hS₁m : MeasurableSet S₁ := measurableSet_fundStrip.inter
      (isClosed_le continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).measurableSet
    have hS₂m : MeasurableSet S₂ := measurableSet_fundStrip.inter
      ((isClosed_le continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).measurableSet.inter
        (isOpen_lt (EuclideanSpace.proj (1 : Fin 2)).continuous continuous_const).measurableSet)
    have hS₃m : MeasurableSet S₃ := measurableSet_fundStrip.inter
      (isOpen_lt (EuclideanSpace.proj (1 : Fin 2)).continuous continuous_const).measurableSet
    have hpart : fundStrip = (S₁ ∪ S₂) ∪ S₃ := by
      ext y; simp only [S₁, S₂, S₃, Set.mem_union, Set.mem_setOf_eq]
      constructor
      · intro hy
        by_cases h1 : 1 ≤ y 1
        · exact Or.inl (Or.inl ⟨hy, h1⟩)
        · by_cases h2 : 1 - L / 2 ≤ y 1
          · exact Or.inl (Or.inr ⟨hy, h2, lt_of_not_ge h1⟩)
          · exact Or.inr ⟨hy, lt_of_not_ge h2⟩
      · rintro ((⟨hy, _⟩ | ⟨hy, _⟩) | ⟨hy, _⟩) <;> exact hy
    have hdisj12 : Disjoint S₁ S₂ := Set.disjoint_left.2 fun y h1 h2 => by linarith [h1.2, h2.2.2]
    have hdisj123 : Disjoint (S₁ ∪ S₂) S₃ := Set.disjoint_left.2 fun y h12 h3 => by
      rcases h12 with h1 | h2
      · linarith [h1.2, h3.2, hL_gl10.trans hL]
      · linarith [h2.2.1, h3.2]
    have hint12 : IntegrableOn (fun y => Fg.floerMetric (y 1) (floerPoint d.glued.stage.map y)
        (glueSecLeft d A L ξ₁ y) (glueSecLeft d A L ξ₁ y)) (S₁ ∪ S₂) volume :=
      hint_L.mono_set (by rw [hpart]; exact Set.subset_union_left)
    have hsplit_S : (∫ y in fundStrip, Fg.floerMetric (y 1) (floerPoint d.glued.stage.map y)
          (glueSecLeft d A L ξ₁ y) (glueSecLeft d A L ξ₁ y)) =
        (∫ y in S₁, Fg.floerMetric (y 1) (floerPoint d.glued.stage.map y)
          (glueSecLeft d A L ξ₁ y) (glueSecLeft d A L ξ₁ y)) +
        (∫ y in S₂, Fg.floerMetric (y 1) (floerPoint d.glued.stage.map y)
          (glueSecLeft d A L ξ₁ y) (glueSecLeft d A L ξ₁ y)) +
        (∫ y in S₃, Fg.floerMetric (y 1) (floerPoint d.glued.stage.map y)
          (glueSecLeft d A L ξ₁ y) (glueSecLeft d A L ξ₁ y)) := by
      conv_lhs => rw [hpart]
      rw [setIntegral_union hdisj123 hS₃m hint12 (hint_L.mono_set (fun _ h => h.1)),
        setIntegral_union hdisj12 hS₂m (hint_L.mono_set (fun _ h => h.1)) (hint_L.mono_set (fun _ h => h.1))]
    have hS₃_zero : (∫ y in S₃, Fg.floerMetric (y 1) (floerPoint d.glued.stage.map y)
          (glueSecLeft d A L ξ₁ y) (glueSecLeft d A L ξ₁ y)) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
      have hle : y 1 + L / 2 ≤ 1 := by linarith [hy.2]
      simp [glueSecLeft, floerCut_zero_of_le_one hle, FloerCylinderInput.floerMetric]
    -- Piece S₁: shift by `!₂[0, -L]` into `fundStrip` of `m₁`
    have hS₁_le : (∫ y in S₁, Fg.floerMetric (y 1) (floerPoint d.glued.stage.map y)
          (glueSecLeft d A L ξ₁ y) (glueSecLeft d A L ξ₁ y)) ≤ Cm₁ * ‖w₁‖ ^ 2 := by
      have hint_m1 := floerMetric_integrableOn m₁ w₁ w₁ ξ₁ ξ₁ h₁ h₁
      have hmp := measurePreserving_add_right (volume : Measure PlaneCoord) !₂[0, -L]
      have hme := (Homeomorph.addRight !₂[0, -L]).measurableEmbedding
      have hS₁_pre : (fun y : PlaneCoord => y + !₂[0, -L]) ⁻¹' {z ∈ fundStrip | 1 - L ≤ z 1} = S₁ := by
        ext y
        have h0_eq : (y + !₂[0, -L]) 0 = y 0 := by simp
        have h1_eq : (y + !₂[0, -L]) 1 = y 1 - L := by simp; ring
        simp only [Set.mem_preimage, Set.mem_setOf_eq, S₁, fundStrip, h0_eq, h1_eq]
        constructor
        · rintro ⟨⟨h0, h0'⟩, h1'⟩; exact ⟨⟨h0, h0'⟩, by linarith⟩
        · rintro ⟨⟨h0, h0'⟩, h1'⟩; exact ⟨⟨h0, h0'⟩, by linarith⟩
      have h_sh_int : IntegrableOn (fun y => F₁.floerMetric ((y + !₂[0, -L]) 1)
          (floerPoint m₁.stage.map (y + !₂[0, -L])) (ξ₁ (y + !₂[0, -L])) (ξ₁ (y + !₂[0, -L]))) S₁ volume := by
        rw [← hS₁_pre]
        exact (hmp.integrableOn_comp_preimage hme
          (f := fun z => F₁.floerMetric (z 1) (floerPoint m₁.stage.map z) (ξ₁ z) (ξ₁ z))).2
          (hint_m1.mono_set fun z hz => hz.1)
      have hpt1 : ∀ y ∈ S₁,
          Fg.floerMetric (y 1) (floerPoint d.glued.stage.map y) (glueSecLeft d A L ξ₁ y) (glueSecLeft d A L ξ₁ y) ≤
          F₁.floerMetric ((y + !₂[0, -L]) 1) (floerPoint m₁.stage.map (y + !₂[0, -L]))
            (ξ₁ (y + !₂[0, -L])) (ξ₁ (y + !₂[0, -L])) := by
        intro y hy
        have h1y : 1 ≤ y 1 := hy.2
        have h0y : 0 ≤ y 1 := by linarith
        have hgl : glueSecLeft d A L ξ₁ y = floerCut (y 1 + L / 2) • ξ₁ (y + !₂[0, -L]) := by
          unfold glueSecLeft; rw [if_pos h1y]
        have hJ : d.glued.stage.path.J (y 1) = m₁.stage.path.J ((y + !₂[0, -L]) 1) := by
          have h1' : (y + !₂[0, -L]) 1 = y 1 - L := by simp; ring
          rw [h1']; exact (hd.2.2.2.1 (y 1) h0y).2
        have hpt_eq : floerPoint d.glued.stage.map y = floerPoint m₁.stage.map (y + !₂[0, -L]) := by
          have h0' : (y + !₂[0, -L]) 0 = y 0 := by simp
          have h1' : (y + !₂[0, -L]) 1 = y 1 - L := by simp; ring
          change d.glued.stage.map.u ((y 0 : FloerTime), y 1) =
            m₁.stage.map.u (((y + !₂[0, -L]) 0 : FloerTime), (y + !₂[0, -L]) 1)
          rw [h0', h1', hd.2.2.2.2.2.1 _ _ h1y]
        rw [hgl]
        unfold FloerCylinderInput.floerMetric
        change Fg.path.J (y 1) = F₁.path.J ((y + !₂[0, -L]) 1) at hJ
        rw [hJ, hpt_eq, LinearMap.map_smul₂, _root_.map_smul, _root_.map_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc]
        have hc0 : 0 ≤ floerCut (y 1 + L / 2) := Real.smoothTransition.nonneg _
        have hc1 : floerCut (y 1 + L / 2) ≤ 1 := Real.smoothTransition.le_one _
        have hcsq : floerCut (y 1 + L / 2) * floerCut (y 1 + L / 2) ≤ 1 := by nlinarith
        have hgnn : 0 ≤ F₁.floerMetric ((y + !₂[0, -L]) 1) (floerPoint m₁.stage.map (y + !₂[0, -L]))
            (ξ₁ (y + !₂[0, -L])) (ξ₁ (y + !₂[0, -L])) := by
          by_cases h0 : ξ₁ (y + !₂[0, -L]) = 0
          · simp [h0, FloerCylinderInput.floerMetric]
          · exact (F₁.floerMetric_pos _ _ _ h0).le
        exact mul_le_of_le_one_left hgnn hcsq
      calc
        (∫ y in S₁, Fg.floerMetric (y 1) (floerPoint d.glued.stage.map y)
            (glueSecLeft d A L ξ₁ y) (glueSecLeft d A L ξ₁ y))
            ≤ ∫ y in S₁, F₁.floerMetric ((y + !₂[0, -L]) 1)
                (floerPoint m₁.stage.map (y + !₂[0, -L])) (ξ₁ (y + !₂[0, -L])) (ξ₁ (y + !₂[0, -L])) :=
              setIntegral_mono_on (hint_L.mono_set fun _ h => h.1) h_sh_int hS₁m hpt1
        _ = ∫ z in {z ∈ fundStrip | 1 - L ≤ z 1},
              F₁.floerMetric (z 1) (floerPoint m₁.stage.map z) (ξ₁ z) (ξ₁ z) := by
              rw [← hS₁_pre]
              exact hmp.setIntegral_preimage_emb hme
                (fun z => F₁.floerMetric (z 1) (floerPoint m₁.stage.map z) (ξ₁ z) (ξ₁ z)) _
        _ ≤ ∫ z in fundStrip, F₁.floerMetric (z 1) (floerPoint m₁.stage.map z) (ξ₁ z) (ξ₁ z) := by
              refine setIntegral_mono_set hint_m1 (Filter.Eventually.of_forall fun z => ?_)
                (Filter.Eventually.of_forall fun z hz => hz.1)
              by_cases h0 : ξ₁ z = 0
              · simp [h0, FloerCylinderInput.floerMetric]
              · exact (F₁.floerMetric_pos _ _ _ h0).le
        _ ≤ Cm₁ * ‖w₁‖ ^ 2 := hCm₁ w₁ ξ₁ h₁
    -- Piece S₂: tube metric bound via `c₁.tube false = A`
    have hS₂_le : (∫ y in S₂, Fg.floerMetric (y 1) (floerPoint d.glued.stage.map y)
          (glueSecLeft d A L ξ₁ y) (glueSecLeft d A L ξ₁ y)) ≤ C_tube * K₁ ^ 2 * ‖w₁‖ ^ 2 := by
      have hξ₁_c1 : ξ₁ ∈ c₁.sourceCarrier :=
        alongSet_change m₁.src.choice c₁ k
          (le_trans (by norm_num) m₁.stage.includeData.1.raw.small.1) le_rfl hξ₁_mem
      have htail1 : IsFloerTail k δ c₁.cut (F₁.tubeExpr false A ξ₁) := by
        have h := hξ₁_c1.2.2 false; rwa [hc₁_tube] at h
      -- Change of variables `ψ y = reflectAt false (y + !₂[0, -L])` maps `S₂` into `endPeriod c₁.cut`
      let refIso := ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge.reflIso false
      have href_eq : ∀ z : PlaneCoord, refIso z = reflectAt false z := fun z => by
        ext i; fin_cases i
        · simp [refIso, ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge.reflIso,
            Tube.refl1, reflectAt, planeDir]
        · simp [refIso, ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge.reflIso,
            Tube.refl1, reflectAt, planeDir]; ring
      let ψ : PlaneCoord → PlaneCoord := fun y => refIso (y + !₂[0, -L])
      have hψ_mp : MeasurePreserving ψ volume volume :=
        refIso.measurePreserving.comp (measurePreserving_add_right volume !₂[0, -L])
      have hψ_me : MeasurableEmbedding ψ :=
        refIso.toHomeomorph.measurableEmbedding.comp (Homeomorph.addRight !₂[0, -L]).measurableEmbedding
      have hψ_0 : ∀ y, (ψ y) 0 = y 0 := fun y => by
        dsimp only [ψ]; rw [href_eq]; simp [reflectAt, planeDir]
      have hψ_1 : ∀ y, (ψ y) 1 = L - y 1 := fun y => by
        dsimp only [ψ]; rw [href_eq]; simp [reflectAt, planeDir]; ring
      have hψ_sub : ψ '' S₂ ⊆ endPeriod c₁.cut := by
        rintro _ ⟨y, hy, rfl⟩
        exact ⟨by rw [hψ_0]; exact hy.1.1, by rw [hψ_0]; exact hy.1.2, by rw [hψ_1]; linarith [hy.2.2]⟩
      have hpt2 : ∀ y ∈ S₂,
          Fg.floerMetric (y 1) (floerPoint d.glued.stage.map y) (glueSecLeft d A L ξ₁ y) (glueSecLeft d A L ξ₁ y) ≤
          C_tube * ∑ i : Fin A.n, (F₁.tubeExpr false A ξ₁ (ψ y) i) ^ 2 := by
        intro y hy
        have habs : |y 1| ≤ L / 2 + 2 := abs_le.2 ⟨by linarith [hy.2.1], by linarith [hy.2.2, hL_gl10.trans hL]⟩
        have hlt1 : ¬ (1 ≤ y 1) := not_le.2 hy.2.2
        have hge_lo : -(L / 2 + 1) ≤ y 1 := by linarith [hy.2.1]
        have huL_in := htube.uL_in y habs
        have hJL := (htube.HJL (y 1) habs).2
        have huL_out : d.glued.stage.map.outward true y ∈ A.image (y 0 : FloerTime) := huL_in.1
        have hv_log : mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (y 0 : FloerTime))
            (d.glued.stage.map.outward true y) (glueSecLeft d A L ξ₁ y) =
            floerCut (y 1 + L / 2) • F₁.tubeExpr false A ξ₁ (ψ y) := by
          unfold glueSecLeft
          rw [if_neg hlt1, if_pos hge_lo, _root_.map_smul,
            mfderiv_log_tubeTransport A (y 0 : FloerTime) _ huL_out _]
          congr 1
          have h0_eq : ((ψ y) 0 : FloerTime) = (y 0 : FloerTime) := by rw [hψ_0]
          have hrefl_ψ : reflectAt false (ψ y) = y + !₂[0, -L] := by
            ext i; fin_cases i
            · simp [reflectAt, planeDir, hψ_0]
            · simp [reflectAt, planeDir, hψ_1]; ring
          have hout_eq : F₁.map.outward false (ψ y) = m₁.stage.map.outward true (y + !₂[0, -L]) := by
            change m₁.stage.map.u (((ψ y) 0 : FloerTime), -((ψ y) 1)) =
              m₁.stage.map.u (((y + !₂[0, -L]) 0 : FloerTime), (y + !₂[0, -L]) 1)
            rw [h0_eq, hψ_1]; simp [sub_eq_add_neg]
          unfold FloerCylinderInput.tubeExpr
          rw [h0_eq, hrefl_ψ, hout_eq]
          rfl
        let v_tube : Fin A.n → ℝ := mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (y 0 : FloerTime))
          (d.glued.stage.map.outward true y) (glueSecLeft d A L ξ₁ y)
        have hxi_exp : mfderiv 𝓘(ℝ, Fin A.n → ℝ) T.I (A.exp (y 0 : FloerTime))
            (A.log (y 0 : FloerTime) (d.glued.stage.map.outward true y)) v_tube =
            glueSecLeft d A L ξ₁ y :=
          mfderiv_exp_comp_log A (y 0 : FloerTime) huL_out _
        have hexp_pt : A.exp (y 0 : FloerTime) (A.log (y 0 : FloerTime) (d.glued.stage.map.outward true y)) =
            floerPoint d.glued.stage.map y := (A.exp_log _ _ huL_out).2
        have heq_g : Fg.floerMetric (y 1) (floerPoint d.glued.stage.map y)
              (glueSecLeft d A L ξ₁ y) (glueSecLeft d A L ξ₁ y) =
            ∑ i : Fin A.n, ∑ j : Fin A.n,
              tubeMetricEntry F₁ A s₀ i j (y 0, A.log (y 0 : FloerTime) (d.glued.stage.map.outward true y)) *
                v_tube i * v_tube j := by
          have hfe := floerMetric_tube_expand F₁ A s₀
            (y 0, A.log (y 0 : FloerTime) (d.glued.stage.map.outward true y)) v_tube v_tube
          change F₁.floerMetric s₀
              (A.exp (y 0 : FloerTime) (A.log (y 0 : FloerTime) (d.glued.stage.map.outward true y)))
              (mfderiv 𝓘(ℝ, Fin A.n → ℝ) T.I (A.exp (y 0 : FloerTime))
                (A.log (y 0 : FloerTime) (d.glued.stage.map.outward true y)) v_tube)
              (mfderiv 𝓘(ℝ, Fin A.n → ℝ) T.I (A.exp (y 0 : FloerTime))
                (A.log (y 0 : FloerTime) (d.glued.stage.map.outward true y)) v_tube) = _ at hfe
          rw [← hfe, hxi_exp, hexp_pt]
          unfold FloerCylinderInput.floerMetric
          change Fg.path.J (y 1) = m₁.stage.path.minus at hJL
          rw [hJL, hJ_s₀]
          rfl
        rw [heq_g]
        have hK : (y 0, A.log (y 0 : FloerTime) (d.glued.stage.map.outward true y)) ∈ Kset :=
          ⟨⟨hy.1.1, hy.1.2.le⟩, by rw [mem_closedBall_zero_iff]; exact huL_in.2.trans (by linarith)⟩
        have hq := quad_form_le_sum_sq hB_nn (fun i j => hB_le i j _ hK) v_tube
        have hcut_le : (∑ i : Fin A.n, (v_tube i) ^ 2) ≤ ∑ i : Fin A.n, (F₁.tubeExpr false A ξ₁ (ψ y) i) ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hv_i : v_tube i = floerCut (y 1 + L / 2) * F₁.tubeExpr false A ξ₁ (ψ y) i := by
            simpa [v_tube] using congrFun hv_log i
          rw [hv_i, mul_pow]
          have hc0 : 0 ≤ floerCut (y 1 + L / 2) := Real.smoothTransition.nonneg _
          have hc1 : floerCut (y 1 + L / 2) ≤ 1 := Real.smoothTransition.le_one _
          exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
        exact hq.trans (mul_le_mul_of_nonneg_left hcut_le hC_tube_nn)
      have hsq_int : ∀ i : Fin A.n, IntegrableOn (fun z => (F₁.tubeExpr false A ξ₁ z i) ^ 2) (endPeriod c₁.cut) volume :=
        tail_sq_integrableOn m₁.stage.small.2.1.le c₁.zero_le_cut htail1
      let g₁ : PlaneCoord → ℝ := fun z => C_tube * ∑ i : Fin A.n, (F₁.tubeExpr false A ξ₁ z i) ^ 2
      have hsum_int : IntegrableOn g₁ (endPeriod c₁.cut) volume :=
        (integrable_finset_sum _ fun i _ => hsq_int i).const_mul _
      have hψ_pre : ψ ⁻¹' (ψ '' S₂) = S₂ := Set.preimage_image_eq S₂ hψ_me.injective
      have hcomp_int : IntegrableOn (g₁ ∘ ψ) S₂ volume := by
        have h := (hψ_mp.integrableOn_comp_preimage hψ_me (f := g₁) (s := ψ '' S₂)).2
          (hsum_int.mono_set hψ_sub)
        rwa [hψ_pre] at h
      have h1 : (∫ y in S₂, Fg.floerMetric (y 1) (floerPoint d.glued.stage.map y)
            (glueSecLeft d A L ξ₁ y) (glueSecLeft d A L ξ₁ y)) ≤
          C_tube * ∑ i : Fin A.n, ∫ z in endPeriod c₁.cut, (F₁.tubeExpr false A ξ₁ z i) ^ 2 := by
        calc
          _ ≤ ∫ y in S₂, g₁ (ψ y) :=
              setIntegral_mono_on (hint_L.mono_set fun _ h => h.1) hcomp_int hS₂m hpt2
          _ = ∫ z in ψ '' S₂, g₁ z := by
              have hch := hψ_mp.setIntegral_preimage_emb hψ_me g₁ (ψ '' S₂)
              rw [hψ_pre] at hch
              exact hch
          _ ≤ ∫ z in endPeriod c₁.cut, g₁ z :=
              MeasureTheory.integral_mono_measure (Measure.restrict_mono hψ_sub le_rfl)
                (Filter.Eventually.of_forall fun z => mul_nonneg hC_tube_nn
                  (Finset.sum_nonneg fun _ _ => sq_nonneg _)) hsum_int
          _ = C_tube * ∑ i : Fin A.n, ∫ z in endPeriod c₁.cut, (F₁.tubeExpr false A ξ₁ z i) ^ 2 := by
              change ∫ z in endPeriod c₁.cut, C_tube * ∑ i : Fin A.n, (F₁.tubeExpr false A ξ₁ z i) ^ 2 = _
              rw [integral_mul_left, integral_finset_sum _ fun i _ => hsq_int i]
      have h2 := sum_integral_sq_le_floerTailNorm_sq m₁.stage.small.2.1.le c₁.zero_le_cut htail1
      have h3 : floerTailNorm k δ c₁.cut (F₁.tubeExpr false A ξ₁) ≤ c₁.sourceNorm ξ₁ := by
        rw [← hc₁_tube]
        unfold FloerNormChoice.sourceNorm FloerNormChoice.alongNorm
        have ha : 0 ≤ ∑ j : Fin c₁.m, chartSobolevNormVec (c₁.patch j).region F₁.k 2 ((c₁.patch j).expr ξ₁) :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
        have hb := Finset.single_le_sum (f := fun b' : Bool => floerTailNorm F₁.k F₁.δ c₁.cut (F₁.tubeExpr b' (c₁.tube b') ξ₁))
          (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ false)
        exact le_add_of_nonneg_of_le ha hb
      have h4 : c₁.sourceNorm ξ₁ ≤ K₁ * ‖w₁‖ := (hK₁ w₁ ξ₁ h₁).2
      have hsq : (floerTailNorm k δ c₁.cut (F₁.tubeExpr false A ξ₁)) ^ 2 ≤ (K₁ * ‖w₁‖) ^ 2 :=
        pow_le_pow_left₀ ENNReal.toReal_nonneg (h3.trans h4) 2
      calc
        _ ≤ C_tube * (K₁ * ‖w₁‖) ^ 2 := h1.trans (mul_le_mul_of_nonneg_left (h2.trans hsq) hC_tube_nn)
        _ = C_tube * K₁ ^ 2 * ‖w₁‖ ^ 2 := by ring
    rw [hsplit_S, hS₃_zero, add_zero]
    linarith
  -- Bound the right integral `≤ (Cm₂ + C_tube * K₂ ^ 2) * ‖w₂‖ ^ 2`
  have hR_bd : (∫ y in fundStrip, Fg.floerMetric (y 1) (floerPoint d.glued.stage.map y)
        (glueSecRight d A L ξ₂ y) (glueSecRight d A L ξ₂ y)) ≤
      (Cm₂ + C_tube * K₂ ^ 2) * ‖w₂‖ ^ 2 := by
    let F₂ := m₂.stage.includeData.1.raw
    let S₁ : Set PlaneCoord := {y ∈ fundStrip | y 1 ≤ -1}
    let S₂ : Set PlaneCoord := {y ∈ fundStrip | -1 < y 1 ∧ y 1 ≤ L / 2 - 1}
    let S₃ : Set PlaneCoord := {y ∈ fundStrip | L / 2 - 1 < y 1}
    have hS₁m : MeasurableSet S₁ := measurableSet_fundStrip.inter
      (isClosed_le (EuclideanSpace.proj (1 : Fin 2)).continuous continuous_const).measurableSet
    have hS₂m : MeasurableSet S₂ := measurableSet_fundStrip.inter
      ((isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).measurableSet.inter
        (isClosed_le (EuclideanSpace.proj (1 : Fin 2)).continuous continuous_const).measurableSet)
    have hS₃m : MeasurableSet S₃ := measurableSet_fundStrip.inter
      (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).measurableSet
    have hpart : fundStrip = (S₁ ∪ S₂) ∪ S₃ := by
      ext y; simp only [S₁, S₂, S₃, Set.mem_union, Set.mem_setOf_eq]
      constructor
      · intro hy
        by_cases h1 : y 1 ≤ -1
        · exact Or.inl (Or.inl ⟨hy, h1⟩)
        · by_cases h2 : y 1 ≤ L / 2 - 1
          · exact Or.inl (Or.inr ⟨hy, lt_of_not_ge h1, h2⟩)
          · exact Or.inr ⟨hy, lt_of_not_ge h2⟩
      · rintro ((⟨hy, _⟩ | ⟨hy, _⟩) | ⟨hy, _⟩) <;> exact hy
    have hdisj12 : Disjoint S₁ S₂ := Set.disjoint_left.2 fun y h1 h2 => by linarith [h1.2, h2.2.1]
    have hdisj123 : Disjoint (S₁ ∪ S₂) S₃ := Set.disjoint_left.2 fun y h12 h3 => by
      rcases h12 with h1 | h2
      · linarith [h1.2, h3.2, hL_gl10.trans hL]
      · linarith [h2.2.2, h3.2]
    have hint12 : IntegrableOn (fun y => Fg.floerMetric (y 1) (floerPoint d.glued.stage.map y)
        (glueSecRight d A L ξ₂ y) (glueSecRight d A L ξ₂ y)) (S₁ ∪ S₂) volume :=
      hint_R.mono_set (by rw [hpart]; exact Set.subset_union_left)
    have hsplit_S : (∫ y in fundStrip, Fg.floerMetric (y 1) (floerPoint d.glued.stage.map y)
          (glueSecRight d A L ξ₂ y) (glueSecRight d A L ξ₂ y)) =
        (∫ y in S₁, Fg.floerMetric (y 1) (floerPoint d.glued.stage.map y)
          (glueSecRight d A L ξ₂ y) (glueSecRight d A L ξ₂ y)) +
        (∫ y in S₂, Fg.floerMetric (y 1) (floerPoint d.glued.stage.map y)
          (glueSecRight d A L ξ₂ y) (glueSecRight d A L ξ₂ y)) +
        (∫ y in S₃, Fg.floerMetric (y 1) (floerPoint d.glued.stage.map y)
          (glueSecRight d A L ξ₂ y) (glueSecRight d A L ξ₂ y)) := by
      conv_lhs => rw [hpart]
      rw [setIntegral_union hdisj123 hS₃m hint12 (hint_R.mono_set (fun _ h => h.1)),
        setIntegral_union hdisj12 hS₂m (hint_R.mono_set (fun _ h => h.1)) (hint_R.mono_set (fun _ h => h.1))]
    have hS₃_zero : (∫ y in S₃, Fg.floerMetric (y 1) (floerPoint d.glued.stage.map y)
          (glueSecRight d A L ξ₂ y) (glueSecRight d A L ξ₂ y)) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
      have hle : -(y 1) + L / 2 ≤ 1 := by linarith [hy.2]
      simp [glueSecRight, floerCut_zero_of_le_one hle, FloerCylinderInput.floerMetric]
    -- Piece S₁: shift by `!₂[0, L]` into `fundStrip` of `m₂`
    have hS₁_le : (∫ y in S₁, Fg.floerMetric (y 1) (floerPoint d.glued.stage.map y)
          (glueSecRight d A L ξ₂ y) (glueSecRight d A L ξ₂ y)) ≤ Cm₂ * ‖w₂‖ ^ 2 := by
      have hint_m2 := floerMetric_integrableOn m₂ w₂ w₂ ξ₂ ξ₂ h₂ h₂
      have hmp := measurePreserving_add_right (volume : Measure PlaneCoord) !₂[0, L]
      have hme := (Homeomorph.addRight !₂[0, L]).measurableEmbedding
      have hS₁_pre : (fun y : PlaneCoord => y + !₂[0, L]) ⁻¹' {z ∈ fundStrip | z 1 ≤ L - 1} = S₁ := by
        ext y
        have h0_eq : (y + !₂[0, L]) 0 = y 0 := by simp
        have h1_eq : (y + !₂[0, L]) 1 = y 1 + L := by simp
        simp only [Set.mem_preimage, Set.mem_setOf_eq, S₁, fundStrip, h0_eq, h1_eq]
        constructor
        · rintro ⟨⟨h0, h0'⟩, h1'⟩; exact ⟨⟨h0, h0'⟩, by linarith⟩
        · rintro ⟨⟨h0, h0'⟩, h1'⟩; exact ⟨⟨h0, h0'⟩, by linarith⟩
      have h_sh_int : IntegrableOn (fun y => F₂.floerMetric ((y + !₂[0, L]) 1)
          (floerPoint m₂.stage.map (y + !₂[0, L])) (ξ₂ (y + !₂[0, L])) (ξ₂ (y + !₂[0, L]))) S₁ volume := by
        rw [← hS₁_pre]
        exact (hmp.integrableOn_comp_preimage hme
          (f := fun z => F₂.floerMetric (z 1) (floerPoint m₂.stage.map z) (ξ₂ z) (ξ₂ z))).2
          (hint_m2.mono_set fun z hz => hz.1)
      have hpt1 : ∀ y ∈ S₁,
          Fg.floerMetric (y 1) (floerPoint d.glued.stage.map y) (glueSecRight d A L ξ₂ y) (glueSecRight d A L ξ₂ y) ≤
          F₂.floerMetric ((y + !₂[0, L]) 1) (floerPoint m₂.stage.map (y + !₂[0, L]))
            (ξ₂ (y + !₂[0, L])) (ξ₂ (y + !₂[0, L])) := by
        intro y hy
        have h1y : y 1 ≤ -1 := hy.2
        have h0y : y 1 ≤ 0 := by linarith
        have hgl : glueSecRight d A L ξ₂ y = floerCut (-(y 1) + L / 2) • ξ₂ (y + !₂[0, L]) := by
          unfold glueSecRight; rw [if_pos h1y]
        have hJ : d.glued.stage.path.J (y 1) = m₂.stage.path.J ((y + !₂[0, L]) 1) := by
          have h1' : (y + !₂[0, L]) 1 = y 1 + L := by simp
          rw [h1']; exact (hd.2.2.2.2.1 (y 1) h0y).2
        have hpt_eq : floerPoint d.glued.stage.map y = floerPoint m₂.stage.map (y + !₂[0, L]) := by
          have h0' : (y + !₂[0, L]) 0 = y 0 := by simp
          have h1' : (y + !₂[0, L]) 1 = y 1 + L := by simp
          change d.glued.stage.map.u ((y 0 : FloerTime), y 1) =
            m₂.stage.map.u (((y + !₂[0, L]) 0 : FloerTime), (y + !₂[0, L]) 1)
          rw [h0', h1', hd.2.2.2.2.2.2.1 _ _ h1y]
        rw [hgl]
        unfold FloerCylinderInput.floerMetric
        change Fg.path.J (y 1) = F₂.path.J ((y + !₂[0, L]) 1) at hJ
        rw [hJ, hpt_eq, LinearMap.map_smul₂, _root_.map_smul, _root_.map_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc]
        have hc0 : 0 ≤ floerCut (-(y 1) + L / 2) := Real.smoothTransition.nonneg _
        have hc1 : floerCut (-(y 1) + L / 2) ≤ 1 := Real.smoothTransition.le_one _
        have hcsq : floerCut (-(y 1) + L / 2) * floerCut (-(y 1) + L / 2) ≤ 1 := by nlinarith
        have hgnn : 0 ≤ F₂.floerMetric ((y + !₂[0, L]) 1) (floerPoint m₂.stage.map (y + !₂[0, L]))
            (ξ₂ (y + !₂[0, L])) (ξ₂ (y + !₂[0, L])) := by
          by_cases h0 : ξ₂ (y + !₂[0, L]) = 0
          · simp [h0, FloerCylinderInput.floerMetric]
          · exact (F₂.floerMetric_pos _ _ _ h0).le
        exact mul_le_of_le_one_left hgnn hcsq
      calc
        (∫ y in S₁, Fg.floerMetric (y 1) (floerPoint d.glued.stage.map y)
            (glueSecRight d A L ξ₂ y) (glueSecRight d A L ξ₂ y))
            ≤ ∫ y in S₁, F₂.floerMetric ((y + !₂[0, L]) 1)
                (floerPoint m₂.stage.map (y + !₂[0, L])) (ξ₂ (y + !₂[0, L])) (ξ₂ (y + !₂[0, L])) :=
              setIntegral_mono_on (hint_R.mono_set fun _ h => h.1) h_sh_int hS₁m hpt1
        _ = ∫ z in {z ∈ fundStrip | z 1 ≤ L - 1},
              F₂.floerMetric (z 1) (floerPoint m₂.stage.map z) (ξ₂ z) (ξ₂ z) := by
              rw [← hS₁_pre]
              exact hmp.setIntegral_preimage_emb hme
                (fun z => F₂.floerMetric (z 1) (floerPoint m₂.stage.map z) (ξ₂ z) (ξ₂ z)) _
        _ ≤ ∫ z in fundStrip, F₂.floerMetric (z 1) (floerPoint m₂.stage.map z) (ξ₂ z) (ξ₂ z) := by
              refine setIntegral_mono_set hint_m2 (Filter.Eventually.of_forall fun z => ?_)
                (Filter.Eventually.of_forall fun z hz => hz.1)
              by_cases h0 : ξ₂ z = 0
              · simp [h0, FloerCylinderInput.floerMetric]
              · exact (F₂.floerMetric_pos _ _ _ h0).le
        _ ≤ Cm₂ * ‖w₂‖ ^ 2 := hCm₂ w₂ ξ₂ h₂
    -- Piece S₂: tube metric bound via `c₂.tube true = A`
    have hS₂_le : (∫ y in S₂, Fg.floerMetric (y 1) (floerPoint d.glued.stage.map y)
          (glueSecRight d A L ξ₂ y) (glueSecRight d A L ξ₂ y)) ≤ C_tube * K₂ ^ 2 * ‖w₂‖ ^ 2 := by
      have hξ₂_c2 : ξ₂ ∈ c₂.sourceCarrier :=
        alongSet_change m₂.src.choice c₂ k
          (le_trans (by norm_num) m₂.stage.includeData.1.raw.small.1) le_rfl hξ₂_mem
      have htail2 : IsFloerTail k δ c₂.cut (F₂.tubeExpr true A ξ₂) := by
        have h := hξ₂_c2.2.2 true; rwa [hc₂_tube] at h
      let ψ : PlaneCoord → PlaneCoord := fun y => y + !₂[0, L]
      have hψ_mp : MeasurePreserving ψ volume volume := measurePreserving_add_right volume !₂[0, L]
      have hψ_me : MeasurableEmbedding ψ := (Homeomorph.addRight !₂[0, L]).measurableEmbedding
      have hψ_0 : ∀ y, (ψ y) 0 = y 0 := fun y => by simp [ψ]
      have hψ_1 : ∀ y, (ψ y) 1 = y 1 + L := fun y => by simp [ψ]
      have hψ_sub : ψ '' S₂ ⊆ endPeriod c₂.cut := by
        rintro _ ⟨y, hy, rfl⟩
        exact ⟨by rw [hψ_0]; exact hy.1.1, by rw [hψ_0]; exact hy.1.2, by rw [hψ_1]; linarith [hy.2.1]⟩
      have hpt2 : ∀ y ∈ S₂,
          Fg.floerMetric (y 1) (floerPoint d.glued.stage.map y) (glueSecRight d A L ξ₂ y) (glueSecRight d A L ξ₂ y) ≤
          C_tube * ∑ i : Fin A.n, (F₂.tubeExpr true A ξ₂ (ψ y) i) ^ 2 := by
        intro y hy
        have habs : |y 1| ≤ L / 2 + 2 := abs_le.2 ⟨by linarith [hy.2.1, hL_gl10.trans hL], by linarith [hy.2.2]⟩
        have hlt1 : ¬ (y 1 ≤ -1) := not_le.2 hy.2.1
        have hle_hi : y 1 ≤ L / 2 + 1 := by linarith [hy.2.2]
        have huL_in := htube.uL_in y habs
        have hJL := (htube.HJL (y 1) habs).2
        have huL_out : d.glued.stage.map.outward true y ∈ A.image (y 0 : FloerTime) := huL_in.1
        have hv_log : mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (y 0 : FloerTime))
            (d.glued.stage.map.outward true y) (glueSecRight d A L ξ₂ y) =
            floerCut (-(y 1) + L / 2) • F₂.tubeExpr true A ξ₂ (ψ y) := by
          unfold glueSecRight
          rw [if_neg hlt1, if_pos hle_hi, _root_.map_smul,
            mfderiv_log_tubeTransport A (y 0 : FloerTime) _ huL_out _]
          congr 1
          have h0_eq : ((ψ y) 0 : FloerTime) = (y 0 : FloerTime) := by rw [hψ_0]
          unfold FloerCylinderInput.tubeExpr
          simp only [reflectAt, ↓reduceIte]
          change mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (y 0 : FloerTime))
              (m₂.stage.map.outward true (ψ y)) (ξ₂ (ψ y)) =
            mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log ((ψ y) 0 : FloerTime))
              (m₂.stage.map.outward true (ψ y)) (ξ₂ (ψ y))
          rw [h0_eq]
        let v_tube : Fin A.n → ℝ := mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (y 0 : FloerTime))
          (d.glued.stage.map.outward true y) (glueSecRight d A L ξ₂ y)
        have hxi_exp : mfderiv 𝓘(ℝ, Fin A.n → ℝ) T.I (A.exp (y 0 : FloerTime))
            (A.log (y 0 : FloerTime) (d.glued.stage.map.outward true y)) v_tube =
            glueSecRight d A L ξ₂ y :=
          mfderiv_exp_comp_log A (y 0 : FloerTime) huL_out _
        have hexp_pt : A.exp (y 0 : FloerTime) (A.log (y 0 : FloerTime) (d.glued.stage.map.outward true y)) =
            floerPoint d.glued.stage.map y := (A.exp_log _ _ huL_out).2
        have heq_g : Fg.floerMetric (y 1) (floerPoint d.glued.stage.map y)
              (glueSecRight d A L ξ₂ y) (glueSecRight d A L ξ₂ y) =
            ∑ i : Fin A.n, ∑ j : Fin A.n,
              tubeMetricEntry F₁ A s₀ i j (y 0, A.log (y 0 : FloerTime) (d.glued.stage.map.outward true y)) *
                v_tube i * v_tube j := by
          have hfe := floerMetric_tube_expand F₁ A s₀
            (y 0, A.log (y 0 : FloerTime) (d.glued.stage.map.outward true y)) v_tube v_tube
          change F₁.floerMetric s₀
              (A.exp (y 0 : FloerTime) (A.log (y 0 : FloerTime) (d.glued.stage.map.outward true y)))
              (mfderiv 𝓘(ℝ, Fin A.n → ℝ) T.I (A.exp (y 0 : FloerTime))
                (A.log (y 0 : FloerTime) (d.glued.stage.map.outward true y)) v_tube)
              (mfderiv 𝓘(ℝ, Fin A.n → ℝ) T.I (A.exp (y 0 : FloerTime))
                (A.log (y 0 : FloerTime) (d.glued.stage.map.outward true y)) v_tube) = _ at hfe
          rw [← hfe, hxi_exp, hexp_pt]
          unfold FloerCylinderInput.floerMetric
          change Fg.path.J (y 1) = m₁.stage.path.minus at hJL
          rw [hJL, hJ_s₀]
          rfl
        rw [heq_g]
        have hK : (y 0, A.log (y 0 : FloerTime) (d.glued.stage.map.outward true y)) ∈ Kset :=
          ⟨⟨hy.1.1, hy.1.2.le⟩, by rw [mem_closedBall_zero_iff]; exact huL_in.2.trans (by linarith)⟩
        have hq := quad_form_le_sum_sq hB_nn (fun i j => hB_le i j _ hK) v_tube
        have hcut_le : (∑ i : Fin A.n, (v_tube i) ^ 2) ≤ ∑ i : Fin A.n, (F₂.tubeExpr true A ξ₂ (ψ y) i) ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hv_i : v_tube i = floerCut (-(y 1) + L / 2) * F₂.tubeExpr true A ξ₂ (ψ y) i := by
            simpa [v_tube] using congrFun hv_log i
          rw [hv_i, mul_pow]
          have hc0 : 0 ≤ floerCut (-(y 1) + L / 2) := Real.smoothTransition.nonneg _
          have hc1 : floerCut (-(y 1) + L / 2) ≤ 1 := Real.smoothTransition.le_one _
          exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
        exact hq.trans (mul_le_mul_of_nonneg_left hcut_le hC_tube_nn)
      have hsq_int : ∀ i : Fin A.n, IntegrableOn (fun z => (F₂.tubeExpr true A ξ₂ z i) ^ 2) (endPeriod c₂.cut) volume :=
        tail_sq_integrableOn m₂.stage.small.2.1.le c₂.zero_le_cut htail2
      let g₂ : PlaneCoord → ℝ := fun z => C_tube * ∑ i : Fin A.n, (F₂.tubeExpr true A ξ₂ z i) ^ 2
      have hsum_int : IntegrableOn g₂ (endPeriod c₂.cut) volume :=
        (integrable_finset_sum _ fun i _ => hsq_int i).const_mul _
      have hψ_pre : ψ ⁻¹' (ψ '' S₂) = S₂ := Set.preimage_image_eq S₂ hψ_me.injective
      have hcomp_int : IntegrableOn (g₂ ∘ ψ) S₂ volume := by
        have h := (hψ_mp.integrableOn_comp_preimage hψ_me (f := g₂) (s := ψ '' S₂)).2
          (hsum_int.mono_set hψ_sub)
        rwa [hψ_pre] at h
      have h1 : (∫ y in S₂, Fg.floerMetric (y 1) (floerPoint d.glued.stage.map y)
            (glueSecRight d A L ξ₂ y) (glueSecRight d A L ξ₂ y)) ≤
          C_tube * ∑ i : Fin A.n, ∫ z in endPeriod c₂.cut, (F₂.tubeExpr true A ξ₂ z i) ^ 2 := by
        calc
          _ ≤ ∫ y in S₂, g₂ (ψ y) :=
              setIntegral_mono_on (hint_R.mono_set fun _ h => h.1) hcomp_int hS₂m hpt2
          _ = ∫ z in ψ '' S₂, g₂ z := by
              have hch := hψ_mp.setIntegral_preimage_emb hψ_me g₂ (ψ '' S₂)
              rw [hψ_pre] at hch
              exact hch
          _ ≤ ∫ z in endPeriod c₂.cut, g₂ z :=
              MeasureTheory.integral_mono_measure (Measure.restrict_mono hψ_sub le_rfl)
                (Filter.Eventually.of_forall fun z => mul_nonneg hC_tube_nn
                  (Finset.sum_nonneg fun _ _ => sq_nonneg _)) hsum_int
          _ = C_tube * ∑ i : Fin A.n, ∫ z in endPeriod c₂.cut, (F₂.tubeExpr true A ξ₂ z i) ^ 2 := by
              change ∫ z in endPeriod c₂.cut, C_tube * ∑ i : Fin A.n, (F₂.tubeExpr true A ξ₂ z i) ^ 2 = _
              rw [integral_mul_left, integral_finset_sum _ fun i _ => hsq_int i]
      have h2 := sum_integral_sq_le_floerTailNorm_sq m₂.stage.small.2.1.le c₂.zero_le_cut htail2
      have h3 : floerTailNorm k δ c₂.cut (F₂.tubeExpr true A ξ₂) ≤ c₂.sourceNorm ξ₂ := by
        rw [← hc₂_tube]
        unfold FloerNormChoice.sourceNorm FloerNormChoice.alongNorm
        have ha : 0 ≤ ∑ j : Fin c₂.m, chartSobolevNormVec (c₂.patch j).region F₂.k 2 ((c₂.patch j).expr ξ₂) :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
        have hb := Finset.single_le_sum (f := fun b' : Bool => floerTailNorm F₂.k F₂.δ c₂.cut (F₂.tubeExpr b' (c₂.tube b') ξ₂))
          (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ true)
        exact le_add_of_nonneg_of_le ha hb
      have h4 : c₂.sourceNorm ξ₂ ≤ K₂ * ‖w₂‖ := (hK₂ w₂ ξ₂ h₂).2
      have hsq : (floerTailNorm k δ c₂.cut (F₂.tubeExpr true A ξ₂)) ^ 2 ≤ (K₂ * ‖w₂‖) ^ 2 :=
        pow_le_pow_left₀ ENNReal.toReal_nonneg (h3.trans h4) 2
      calc
        _ ≤ C_tube * (K₂ * ‖w₂‖) ^ 2 := h1.trans (mul_le_mul_of_nonneg_left (h2.trans hsq) hC_tube_nn)
        _ = C_tube * K₂ ^ 2 * ‖w₂‖ ^ 2 := by ring
    rw [hsplit_S, hS₃_zero, add_zero]
    linarith
  have hm1 : Cm₁ + C_tube * K₁ ^ 2 ≤ max (Cm₁ + C_tube * K₁ ^ 2) (Cm₂ + C_tube * K₂ ^ 2) := le_max_left _ _
  have hm2 : Cm₂ + C_tube * K₂ ^ 2 ≤ max (Cm₁ + C_tube * K₁ ^ 2) (Cm₂ + C_tube * K₂ ^ 2) := le_max_right _ _
  calc
    (∫ y in fundStrip, Fg.floerMetric (y 1) (floerPoint d.glued.stage.map y)
        (glueSecRep d A L ξ₁ ξ₂ y) (glueSecRep d A L ξ₁ ξ₂ y))
        ≤ 2 * ((Cm₁ + C_tube * K₁ ^ 2) * ‖w₁‖ ^ 2) + 2 * ((Cm₂ + C_tube * K₂ ^ 2) * ‖w₂‖ ^ 2) := by
          linarith
    _ ≤ 2 * (max (Cm₁ + C_tube * K₁ ^ 2) (Cm₂ + C_tube * K₂ ^ 2) * ‖w₁‖ ^ 2) +
          2 * (max (Cm₁ + C_tube * K₁ ^ 2) (Cm₂ + C_tube * K₂ ^ 2) * ‖w₂‖ ^ 2) := by
          gcongr
    _ = C * (‖w₁‖ ^ 2 + ‖w₂‖ ^ 2) := by simp only [C]; ring

end L2Bounds

/-! ### 5. Approximate right inverse `Q_L` with uniform `L²` bound -/

section ApproxRightInv

private theorem auxInner_le_const_norm_sq {n₁ n₂ : ℕ} (I : AuxInnerProduct (n₁ + n₂)) :
    ∃ C_I : ℝ, 0 < C_I ∧ ∀ (a₁ : Aux n₁) (a₂ : Aux n₂),
      I.inner (Fin.addCases a₁ a₂) (Fin.addCases a₁ a₂) ≤ C_I * (‖a₁‖ ^ 2 + ‖a₂‖ ^ 2) := by
  let B : ℝ := ∑ i : Fin (n₁ + n₂), ∑ j : Fin (n₁ + n₂),
    |I.inner (Pi.single i 1) (Pi.single j 1)|
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨((n₁ + n₂ : ℕ) : ℝ) * B * ((n₁ + n₂ : ℕ) : ℝ) + 1, by positivity, fun a₁ a₂ => ?_⟩
  let v : Aux (n₁ + n₂) := Fin.addCases a₁ a₂
  have hv_exp : v = ∑ i : Fin (n₁ + n₂), (v i) • (Pi.single i (1 : ℝ) : Aux (n₁ + n₂)) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  have hI_exp : I.inner v v = ∑ i : Fin (n₁ + n₂), ∑ j : Fin (n₁ + n₂),
      I.inner (Pi.single i 1) (Pi.single j 1) * v i * v j := by
    conv_lhs => rw [hv_exp]
    simp only [map_sum, LinearMap.sum_apply, _root_.map_smul, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hB_le : ∀ i j : Fin (n₁ + n₂), |I.inner (Pi.single i 1) (Pi.single j 1)| ≤ B := fun i j =>
    (Finset.single_le_sum (f := fun j' : Fin (n₁ + n₂) => |I.inner (Pi.single i 1) (Pi.single j' 1)|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i' : Fin (n₁ + n₂) => ∑ j' : Fin (n₁ + n₂), |I.inner (Pi.single i' 1) (Pi.single j' 1)|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  have hq := quad_form_le_sum_sq hB_nn hB_le v
  have hv_sq : (∑ i : Fin (n₁ + n₂), (v i) ^ 2) ≤ ((n₁ + n₂ : ℕ) : ℝ) * (‖a₁‖ ^ 2 + ‖a₂‖ ^ 2) := by
    have h1 : ∀ i : Fin (n₁ + n₂), (v i) ^ 2 ≤ ‖a₁‖ ^ 2 + ‖a₂‖ ^ 2 := fun i => by
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · have hj : v (Fin.castAdd n₂ j) = a₁ j := Fin.addCases_left j
        rw [hj]
        have hle : |a₁ j| ≤ ‖a₁‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm a₁ j
        have hsq : (a₁ j) ^ 2 ≤ ‖a₁‖ ^ 2 := by nlinarith [sq_abs (a₁ j), abs_nonneg (a₁ j), norm_nonneg a₁]
        linarith [sq_nonneg ‖a₂‖]
      · have hj : v (Fin.natAdd n₁ j) = a₂ j := Fin.addCases_right j
        rw [hj]
        have hle : |a₂ j| ≤ ‖a₂‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm a₂ j
        have hsq : (a₂ j) ^ 2 ≤ ‖a₂‖ ^ 2 := by nlinarith [sq_abs (a₂ j), abs_nonneg (a₂ j), norm_nonneg a₂]
        linarith [sq_nonneg ‖a₁‖]
    calc
      (∑ i : Fin (n₁ + n₂), (v i) ^ 2) ≤ ∑ _i : Fin (n₁ + n₂), (‖a₁‖ ^ 2 + ‖a₂‖ ^ 2) :=
        Finset.sum_le_sum fun i _ => h1 i
      _ = ((n₁ + n₂ : ℕ) : ℝ) * (‖a₁‖ ^ 2 + ‖a₂‖ ^ 2) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  rw [hI_exp]
  have hle1 := hq.trans (mul_le_mul_of_nonneg_left hv_sq (by positivity))
  have hnn : 0 ≤ ‖a₁‖ ^ 2 + ‖a₂‖ ^ 2 := by positivity
  nlinarith

/-- Packaged approximate right inverse `Q_L` with uniform `L²` bound in terms of `‖ts.S₁ y‖ + ‖ts.S₂ y‖`. -/
theorem exists_approx_rightInv
    (m₁ : FloerModelledDatum T p q k δ) (m₂ : FloerModelledDatum T q r k δ)
    (hmatch : m₁.stage.path.matches m₂.stage.path) (A : FloerTube q)
    (C₁ : FloerCompactStabilization m₁) (C₂ : FloerCompactStabilization m₂)
    (I : AuxInnerProduct (C₁.n + C₂.n)) :
    ∃ (R₁ : m₁.Y →L[ℝ] Aux C₁.n × m₁.W) (R₂ : m₂.Y →L[ℝ] Aux C₂.n × m₂.W)
      (C_Q ρ L_gl : ℝ),
      (∀ y₁ : m₁.Y, stabilizedValue m₁.op C₁.L (R₁ y₁) = y₁) ∧
      (∀ y₂ : m₂.Y, stabilizedValue m₂.op C₂.L (R₂ y₂) = y₂) ∧
      0 < C_Q ∧ 0 < ρ ∧ 10 ≤ L_gl ∧
      (∀ (t : FloerTime) (v : Fin A.n → ℝ), ‖v‖ ≤ ρ → v ∈ A.dom t) ∧
      ∀ (L : ℝ) (d : FloerGluingDiagram m₁ m₂),
        d.IsPregluing A L → L_gl ≤ L →
        HalfNeckTubeProp d A L ρ ∧
        ∀ (hL2 : d.L2Sub = ⊤)
          (e : (Aux C₁.n × Aux C₂.n) ≃ₗ[ℝ] Aux (C₁.n + C₂.n)),
          (∀ a₁ a₂ i, e.toLinearMap (a₁, a₂) i = Fin.addCases a₁ a₂ i) →
          ∀ (ts : TargetSplitData d A L),
          ∃ Q_L : d.glued.Y →L[ℝ] Aux (C₁.n + C₂.n) × d.glued.W,
            (∀ y : d.glued.Y, (Q_L y).1 = e.toLinearMap ((R₁ (ts.S₁ y)).1, (R₂ (ts.S₂ y)).1)) ∧
            (∀ (y : d.glued.Y) (ξ₁ : FloerAlong m₁.stage.includeData.1.raw)
              (ξ₂ : FloerAlong m₂.stage.includeData.1.raw),
              m₁.src.rel (R₁ (ts.S₁ y)).2 ξ₁ → m₂.src.rel (R₂ (ts.S₂ y)).2 ξ₂ →
              d.glued.src.rel (Q_L y).2 (glueSecRep d A L ξ₁ ξ₂)) ∧
            (∀ y : d.glued.Y, gluedL2NormSq d hL2 I (Q_L y) ≤ C_Q * (‖ts.S₁ y‖ + ‖ts.S₂ y‖) ^ 2) := by
  obtain ⟨R₁, hR₁⟩ := exists_single_rightInv m₁ C₁
  obtain ⟨R₂, hR₂⟩ := exists_single_rightInv m₂ C₂
  obtain ⟨C_sec, ρ, L_gl, hC_sec_pos, hρ_pos, hL_gl10, hρ_dom, hGlue⟩ :=
    exists_glueSec_l2_bound m₁ m₂ hmatch A
  obtain ⟨C_I, hC_I_pos, hI⟩ := auxInner_le_const_norm_sq (n₁ := C₁.n) (n₂ := C₂.n) I
  let M_R : ℝ := max (‖R₁‖ + 1) (‖R₂‖ + 1)
  have hM_R_pos : 0 < M_R := lt_of_lt_of_le (by linarith [norm_nonneg R₁]) (le_max_left _ _)
  let C_Q : ℝ := (C_I + C_sec) * M_R ^ 2
  have hC_Q_pos : 0 < C_Q := by positivity
  refine ⟨R₁, R₂, C_Q, ρ, L_gl, hR₁, hR₂, hC_Q_pos, hρ_pos, hL_gl10, hρ_dom, fun L d hd hL => ?_⟩
  obtain ⟨htube, hSec_l2⟩ := hGlue L d hd hL
  refine ⟨htube, fun hL2 e he ts => ?_⟩
  obtain ⟨G, hG⟩ := exists_glueSec d A L ρ hd (hL_gl10.trans hL) htube
  have he_cont : Continuous (e.toLinearMap : Aux C₁.n × Aux C₂.n → Aux (C₁.n + C₂.n)) := by
    refine continuous_pi fun i => ?_
    have heq : (fun p : Aux C₁.n × Aux C₂.n => e.toLinearMap p i) =
        fun p => Fin.addCases p.1 p.2 i := funext fun p => he p.1 p.2 i
    rw [heq]
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa using (continuous_apply j).comp continuous_fst
    · simpa using (continuous_apply j).comp continuous_snd
  let eCLM : Aux C₁.n × Aux C₂.n →L[ℝ] Aux (C₁.n + C₂.n) := ⟨e.toLinearMap, he_cont⟩
  let Q₁ : d.glued.Y →L[ℝ] Aux (C₁.n + C₂.n) :=
    eCLM.comp (((ContinuousLinearMap.fst ℝ (Aux C₁.n) m₁.W).comp (R₁.comp ts.S₁)).prod
      ((ContinuousLinearMap.fst ℝ (Aux C₂.n) m₂.W).comp (R₂.comp ts.S₂)))
  let Q₂ : d.glued.Y →L[ℝ] d.glued.W :=
    G.comp (((ContinuousLinearMap.snd ℝ (Aux C₁.n) m₁.W).comp (R₁.comp ts.S₁)).prod
      ((ContinuousLinearMap.snd ℝ (Aux C₂.n) m₂.W).comp (R₂.comp ts.S₂)))
  let Q_L : d.glued.Y →L[ℝ] Aux (C₁.n + C₂.n) × d.glued.W := Q₁.prod Q₂
  refine ⟨Q_L, fun _ => rfl, fun y ξ₁ ξ₂ h₁ h₂ => hG _ _ ξ₁ ξ₂ h₁ h₂, fun y => ?_⟩
  let p₁ := R₁ (ts.S₁ y)
  let p₂ := R₂ (ts.S₂ y)
  obtain ⟨ξ₁, hξ₁⟩ := m₁.src.isRealization.exists_rep p₁.2
  obtain ⟨ξ₂, hξ₂⟩ := m₂.src.isRealization.exists_rep p₂.2
  have hrel3 : d.glued.src.rel (Q_L y).2 (glueSecRep d A L ξ₁ ξ₂) := hG p₁.2 p₂.2 ξ₁ ξ₂ hξ₁ hξ₂
  have hsec_bd : d.inner ⟨(Q_L y).2, hL2.symm ▸ Submodule.mem_top⟩
      ⟨(Q_L y).2, hL2.symm ▸ Submodule.mem_top⟩ ≤ C_sec * (‖p₁.2‖ ^ 2 + ‖p₂.2‖ ^ 2) :=
    hSec_l2 hL2 p₁.2 p₂.2 ξ₁ ξ₂ (Q_L y).2 hξ₁ hξ₂ hrel3
  have he_eq : (Q_L y).1 = Fin.addCases p₁.1 p₂.1 := by
    ext i; exact he p₁.1 p₂.1 i
  have haux_bd : I.inner (Q_L y).1 (Q_L y).1 ≤ C_I * (‖p₁.1‖ ^ 2 + ‖p₂.1‖ ^ 2) := by
    rw [he_eq]; exact hI p₁.1 p₂.1
  have hp1_1 : ‖p₁.1‖ ≤ M_R * ‖ts.S₁ y‖ := by
    have h1 : ‖p₁.1‖ ≤ ‖p₁‖ := le_max_left _ _
    have h2 : ‖p₁‖ ≤ ‖R₁‖ * ‖ts.S₁ y‖ := R₁.le_opNorm _
    have h3 : ‖R₁‖ ≤ M_R := (le_add_of_nonneg_right zero_le_one).trans (le_max_left _ _)
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg _)))
  have hp1_2 : ‖p₁.2‖ ≤ M_R * ‖ts.S₁ y‖ := by
    have h1 : ‖p₁.2‖ ≤ ‖p₁‖ := le_max_right _ _
    have h2 : ‖p₁‖ ≤ ‖R₁‖ * ‖ts.S₁ y‖ := R₁.le_opNorm _
    have h3 : ‖R₁‖ ≤ M_R := (le_add_of_nonneg_right zero_le_one).trans (le_max_left _ _)
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg _)))
  have hp2_1 : ‖p₂.1‖ ≤ M_R * ‖ts.S₂ y‖ := by
    have h1 : ‖p₂.1‖ ≤ ‖p₂‖ := le_max_left _ _
    have h2 : ‖p₂‖ ≤ ‖R₂‖ * ‖ts.S₂ y‖ := R₂.le_opNorm _
    have h3 : ‖R₂‖ ≤ M_R := (le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg _)))
  have hp2_2 : ‖p₂.2‖ ≤ M_R * ‖ts.S₂ y‖ := by
    have h1 : ‖p₂.2‖ ≤ ‖p₂‖ := le_max_right _ _
    have h2 : ‖p₂‖ ≤ ‖R₂‖ * ‖ts.S₂ y‖ := R₂.le_opNorm _
    have h3 : ‖R₂‖ ≤ M_R := (le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg _)))
  have hsq1 : ‖p₁.1‖ ^ 2 + ‖p₂.1‖ ^ 2 ≤ M_R ^ 2 * (‖ts.S₁ y‖ + ‖ts.S₂ y‖) ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hp1_1 2
    have h2 := pow_le_pow_left₀ (norm_nonneg _) hp2_1 2
    have h3 : ‖ts.S₁ y‖ ^ 2 + ‖ts.S₂ y‖ ^ 2 ≤ (‖ts.S₁ y‖ + ‖ts.S₂ y‖) ^ 2 := by
      nlinarith [norm_nonneg (ts.S₁ y), norm_nonneg (ts.S₂ y)]
    nlinarith [sq_nonneg M_R]
  have hsq2 : ‖p₁.2‖ ^ 2 + ‖p₂.2‖ ^ 2 ≤ M_R ^ 2 * (‖ts.S₁ y‖ + ‖ts.S₂ y‖) ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hp1_2 2
    have h2 := pow_le_pow_left₀ (norm_nonneg _) hp2_2 2
    have h3 : ‖ts.S₁ y‖ ^ 2 + ‖ts.S₂ y‖ ^ 2 ≤ (‖ts.S₁ y‖ + ‖ts.S₂ y‖) ^ 2 := by
      nlinarith [norm_nonneg (ts.S₁ y), norm_nonneg (ts.S₂ y)]
    nlinarith [sq_nonneg M_R]
  unfold gluedL2NormSq gluedL2Inner
  have h1 : I.inner (Q_L y).1 (Q_L y).1 ≤ C_I * (M_R ^ 2 * (‖ts.S₁ y‖ + ‖ts.S₂ y‖) ^ 2) :=
    haux_bd.trans (mul_le_mul_of_nonneg_left hsq1 hC_I_pos.le)
  have h2 : d.inner ⟨(Q_L y).2, hL2.symm ▸ Submodule.mem_top⟩
      ⟨(Q_L y).2, hL2.symm ▸ Submodule.mem_top⟩ ≤ C_sec * (M_R ^ 2 * (‖ts.S₁ y‖ + ‖ts.S₂ y‖) ^ 2) :=
    hsec_bd.trans (mul_le_mul_of_nonneg_left hsq2 hC_sec_pos.le)
  have htot : I.inner (Q_L y).1 (Q_L y).1 +
      d.inner ⟨(Q_L y).2, hL2.symm ▸ Submodule.mem_top⟩ ⟨(Q_L y).2, hL2.symm ▸ Submodule.mem_top⟩ ≤
      (C_I + C_sec) * M_R ^ 2 * (‖ts.S₁ y‖ + ‖ts.S₂ y‖) ^ 2 := by linarith
  exact htot

end ApproxRightInv

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvGlue

end
