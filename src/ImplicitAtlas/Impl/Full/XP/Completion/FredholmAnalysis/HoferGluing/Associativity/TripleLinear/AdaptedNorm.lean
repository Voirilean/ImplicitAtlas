import ImplicitAtlas.Specs.Full.EL.FloerGluingAssocSplit
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue.Inner
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue.MetricCont
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Correction.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear.TailEst

/-!
# Adapted `FloerNormChoice`, `L²`-norm dominance, and smooth tube complex-structure matrices

For any smooth end-constant Floer datum `m : FloerModelledDatum T p q k δ` with `m.R ≤ R₀` and
`IsSmoothEndConstantAt m R₀`, and any prescribed end tubes `(A_pos, A_neg)`:
1. Constructs an adapted `FloerNormChoice` `c` with `c.cut = (R₀ : ℝ) + 1`, `c.tube true = A_pos`,
   `c.tube false = A_neg`, and every patch region contained in `{y | |y 1| < (R₀ : ℝ) + 2}`.
2. Builds complete Banach models `(W, ms)` and `(Y, mt)` realizing `c`, transfers `m.op` and
   `C.L`, and extracts a bounded right inverse `Q : Y →L[ℝ] Aux C.n × W`.
3. Proves `floerL2NormSq` is dominated by `C_L2 * ‖w‖ ^ 2` on `W`.
4. Constructs the smooth `1`-periodic matrix `tubeJMatrix A J t` representing `-(1 / 2) • J`
   in the tube frame `A.frame t`.
-/

noncomputable section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear

open MeasureTheory Set Filter Topology Metric
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.EL.FloerGluingAssoc
open ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Correction
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection
  (gAt metricAt_eq fromCoords_toCoords)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open scoped Manifold ContDiff ENNReal

section EndConstChoice

variable {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}

/-- Construct an adapted `FloerNormChoice` with prescribed tubes `(A_pos, A_neg)`,
`cut = (R₀ : ℝ) + 1`, and every patch contained in `{y | |y 1| < (R₀ : ℝ) + 2}`. -/
def mkEndConstNormChoice (m : FloerModelledDatum T p q k δ) (R₀ : ℕ)
    (hSmooth : IsSmoothEndConstantAt m R₀)
    (A_pos : FloerTube p) (A_neg : FloerTube q) :
    { c : FloerNormChoice m.stage.includeData.1.raw //
      c.cut = (R₀ : ℝ) + 1 ∧
      c.tube true = A_pos ∧
      c.tube false = A_neg ∧
      ∀ j : Fin c.m, ∀ y ∈ (c.patch j).region, |y 1| < (R₀ : ℝ) + 2 } := by
  let x := m.stage.includeData.1
  let M : ℝ := (R₀ : ℝ) + 1
  have hM0 : 0 ≤ M := by positivity
  let K : Set PlaneCoord := {y : PlaneCoord | 0 ≤ y 0 ∧ y 0 ≤ 1 ∧ |y 1| ≤ M}
  have hKc : IsCompact K := by
    let g : ℝ × ℝ → PlaneCoord := fun z => z.1 • planeDir 0 + z.2 • planeDir 1
    have hg_cont : Continuous g :=
      (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)
    have hKeq : K = g '' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (-M) M) := by
      ext y
      constructor
      · intro hy
        refine ⟨(y 0, y 1), ⟨⟨hy.1, hy.2.1⟩, abs_le.mp hy.2.2⟩, ?_⟩
        ext i; fin_cases i <;> simp [g, planeDir]
      · rintro ⟨z, ⟨hz0, hz1⟩, rfl⟩
        have h0 : g z 0 = z.1 := by simp [g, planeDir]
        have h1 : g z 1 = z.2 := by simp [g, planeDir]
        exact ⟨by rw [h0]; exact hz0.1, by rw [h0]; exact hz0.2, by rw [h1]; exact abs_le.mpr hz1⟩
    rw [hKeq]
    exact (isCompact_Icc.prod isCompact_Icc).image hg_cont
  letI := T.σ.manifold
  letI := T.σ.finite
  let dimE : ℕ := A_pos.n
  let frE : T.E ≃L[ℝ] (Fin dimE → ℝ) := (A_pos.frame (0 : FloerTime)).symm
  have hcov : ∀ y₀ ∈ K, ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 2 ∧
      x.raw.map.inPatch (x.raw.map.outward true y₀) (ball y₀ r) := by
    intro y₀ _
    let base : T.M := x.raw.map.outward true y₀
    have hopen : IsOpen ((x.raw.map.outward true) ⁻¹' (extChartAt T.I base).source) :=
      (isOpen_extChartAt_source base).preimage (Tube.outward_cont x.raw.map true)
    have hmem : y₀ ∈ (x.raw.map.outward true) ⁻¹' (extChartAt T.I base).source :=
      mem_extChartAt_source base
    obtain ⟨r₁, hr₁, hball⟩ := Metric.isOpen_iff.mp hopen y₀ hmem
    let r : ℝ := min (r₁ / 2) (1 / 2)
    refine ⟨r, lt_min (by positivity) (by norm_num), min_le_right _ _, fun y hy => ?_⟩
    have hyb : y ∈ ball y₀ r₁ := by
      have hcl : closure (ball y₀ r) ⊆ closedBall y₀ r := closure_ball_subset_closedBall
      have hdist : dist y y₀ ≤ r := mem_closedBall.mp (hcl hy)
      exact mem_ball.mpr (lt_of_le_of_lt (hdist.trans (min_le_left _ _)) (by linarith))
    exact hball hyb
  choose rad hrad_pos hrad_le hrad_in using hcov
  have hKcov : K ⊆ ⋃ (y₀ : K), ball y₀.1 (rad y₀.1 y₀.2) := fun y₀ hy₀ =>
    Set.mem_iUnion.mpr ⟨⟨y₀, hy₀⟩, mem_ball_self (hrad_pos y₀ hy₀)⟩
  have hcov_ex := hKc.elim_finite_subcover (fun y₀ : K => ball y₀.1 (rad y₀.1 y₀.2))
    (fun _ => isOpen_ball) hKcov
  let s : Finset K := Classical.choose hcov_ex
  have hs : K ⊆ ⋃ i ∈ s, ball i.1 (rad i.1 i.2) := Classical.choose_spec hcov_ex
  let eFin : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let patches : Fin s.card → FloerPatch x.raw := fun j =>
    let y₀ := (eFin j).1
    { base := x.raw.map.outward true y₀.1
      dim := dimE
      frame := frE
      region := ball y₀.1 (rad y₀.1 y₀.2)
      isOpen_region := isOpen_ball
      isCompact_closure :=
        (isCompact_closedBall y₀.1 (rad y₀.1 y₀.2)).of_isClosed_subset isClosed_closure
          closure_ball_subset_closedBall
      inPatch := hrad_in y₀.1 y₀.2 }
  let tubes : ∀ b : Bool, FloerTube (floerOrbitAt p q b) := fun b =>
    match b with
    | true => A_pos
    | false => A_neg
  have hinTube : ∀ b : Bool, x.raw.map.inTube b (tubes b) M := by
    intro b y hy
    cases b with
    | true =>
      have heq : x.raw.map.outward true y = p.loop (y 0 : FloerTime) := by
        have h1 := hSmooth.2 y (by
          rw [abs_of_nonneg (le_trans hM0 hy)]
          dsimp only [M] at hy; linarith)
        rw [if_pos (le_trans hM0 hy)] at h1
        exact h1
      rw [heq]
      simpa only [tubes, A_pos.center] using (A_pos.log_exp (y 0 : FloerTime) 0 (A_pos.zero _)).1
    | false =>
      let y' : PlaneCoord := reflectAt false y
      have hy'0 : y' 0 = y 0 := by simp [y', reflectAt, planeDir]
      have hy'1 : y' 1 = -(y 1) := by simp [y', reflectAt, planeDir]; ring
      have heq : x.raw.map.outward false y = q.loop (y 0 : FloerTime) := by
        have h1 := hSmooth.2 y' (by
          rw [hy'1, abs_neg, abs_of_nonneg (le_trans hM0 hy)]
          dsimp only [M] at hy; linarith)
        have hneg : ¬ (0 ≤ y' 1) := by rw [hy'1]; dsimp only [M] at hy; linarith
        rw [if_neg hneg, hy'0] at h1
        have hout : x.raw.map.outward false y = m.stage.map.outward true y' := by
          change m.stage.map.u ((y 0 : FloerTime), -(y 1)) = m.stage.map.u ((y' 0 : FloerTime), y' 1)
          rw [hy'0, hy'1]
        rw [hout]
        exact h1
      rw [heq]
      simpa only [tubes, A_neg.center] using (A_neg.log_exp (y 0 : FloerTime) 0 (A_neg.zero _)).1
  let c : FloerNormChoice x.raw :=
    { cut := M
      zero_le_cut := hM0
      tube := tubes
      inTube := hinTube
      m := s.card
      patch := patches
      covers := fun y hy => by
        obtain ⟨y₀, hy₀s, hyb⟩ := Set.mem_iUnion₂.mp (hs hy)
        exact Set.mem_iUnion.mpr ⟨eFin.symm ⟨y₀, hy₀s⟩, by simpa [patches] using hyb⟩ }
  refine ⟨c, rfl, rfl, rfl, fun j y hy => ?_⟩
  let y₀ := (eFin j).1
  have hyb : dist y y₀.1 < rad y₀.1 y₀.2 := mem_ball.mp hy
  have h1 : |y 1 - y₀.1 1| ≤ dist y y₀.1 := by
    rw [← Real.dist_eq]
    have hcomp := (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).lipschitz.dist_le_mul y y₀.1
    have hnorm : ‖(EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ)‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
      rw [one_mul, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      have hsq : ‖z 1‖ ^ 2 ≤ ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 := le_add_of_nonneg_left (sq_nonneg _)
      exact (Real.sqrt_sq (norm_nonneg (z 1))).symm.trans_le (Real.sqrt_le_sqrt hsq)
    exact hcomp.trans (mul_le_of_le_one_left dist_nonneg hnorm)
  have h2 : |y₀.1 1| ≤ M := y₀.2.2.2
  have h3 : rad y₀.1 y₀.2 ≤ 1 / 2 := hrad_le y₀.1 y₀.2
  have habs : |y 1| ≤ |y 1 - y₀.1 1| + |y₀.1 1| := by
    have := abs_add_le (y 1 - y₀.1 1) (y₀.1 1)
    rwa [sub_add_cancel] at this
  dsimp only [M] at h2
  linarith

end EndConstChoice

section L2Domination

variable {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}

/-- On any `FloerPatch`, the `L²` integral of each coordinate squared is bounded by
`(chartSobolevNormVec P.region k 2 (P.expr ξ)) ^ 2`. -/
private theorem l2_patch_coord_le {X : FloerCylinderInput} (P : FloerPatch X)
    {ξ : FloerAlong X} (hξ : IsChartSobolevVec P.region X.k 2 (P.expr ξ)) (i : Fin P.dim) :
    (∫ y in P.region, (P.expr ξ y i) ^ 2) ≤
      (chartSobolevNormVec P.region X.k 2 (P.expr ξ)) ^ 2 := by
  have h00 : (0, 0) ∈ chartMultiIndices X.k := by
    simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega
  have hle_i : (∫ y in P.region, (P.expr ξ y i) ^ 2) ≤
      (chartSobolevNorm P.region X.k 2 (fun y => P.expr ξ y i)) ^ 2 := by
    obtain ⟨G0, hG0⟩ := hξ i
    have h_enorm : ∀ G, HasChartWeakJet P.region X.k 2 (fun y => P.expr ξ y i) G →
        (∫⁻ y in P.region, ENNReal.ofReal ((P.expr ξ y i) ^ 2)) ≤
          chartJetNormPow P.region X.k 2 G := by
      intro G hG
      have hweak : (fun y => P.expr ξ y i) =ᵐ[volume.restrict P.region] G (0, 0) :=
        (hG (0, 0) h00).1
      have hcongr : (∫⁻ y in P.region, ENNReal.ofReal ((P.expr ξ y i) ^ 2)) =
          ∫⁻ y in P.region, (‖G (0, 0) y‖₊ : ℝ≥0∞) ^ (2 : ℝ≥0∞).toReal := by
        refine lintegral_congr_ae ?_
        filter_upwards [hweak] with y hy
        rw [hy, ENNReal.toReal_ofNat, ENNReal.rpow_two,
          ENNReal.ofReal_eq_coe_nnreal (sq_nonneg _), ← ENNReal.coe_pow]
        congr 1
        ext
        simp only [NNReal.coe_pow, coe_nnnorm, Real.norm_eq_abs, sq_abs]
        rfl
      rw [hcongr]
      exact Finset.single_le_sum
        (f := fun ab => ∫⁻ y in P.region, (‖G ab y‖₊ : ℝ≥0∞) ^ (2 : ℝ≥0∞).toReal)
        (fun _ _ => zero_le _) h00
    have hinf : (∫⁻ y in P.region, ENNReal.ofReal ((P.expr ξ y i) ^ 2)) ≤
        chartSobolevNormPow P.region X.k 2 (fun y => P.expr ξ y i) :=
      le_iInf₂ h_enorm
    have hfin_pow : chartSobolevNormPow P.region X.k 2 (fun y => P.expr ξ y i) < ⊤ := by
      refine lt_of_le_of_lt (iInf₂_le G0 hG0) ?_
      unfold chartJetNormPow
      refine ENNReal.sum_lt_top.mpr fun ab hab => ?_
      have hmem := (hG0 ab hab).2
      have hlt := hmem.eLpNorm_lt_top
      rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)] at hlt
      simp only [ENNReal.toReal_ofNat] at hlt ⊢
      have h1 : (∫⁻ x in P.region, (‖G0 ab x‖₊ : ℝ≥0∞) ^ (2 : ℝ)) ≠ ⊤ := by
        intro htop
        have htop' : (∫⁻ x in P.region, ‖G0 ab x‖ₑ ^ (2 : ℝ)) = ⊤ := htop
        rw [htop', ENNReal.top_rpow_of_pos (by norm_num)] at hlt
        exact lt_irrefl ⊤ hlt
      exact h1.lt_top
    have hnn_int : IntegrableOn (fun y => (P.expr ξ y i) ^ 2) P.region volume := by
      have hmem := (hG0 (0, 0) h00).2
      have hweak : (fun y => P.expr ξ y i) =ᵐ[volume.restrict P.region] G0 (0, 0) :=
        (hG0 (0, 0) h00).1
      have hmem' : Memℒp (fun y => P.expr ξ y i) 2 (volume.restrict P.region) :=
        hmem.ae_eq hweak.symm
      exact hmem'.integrable_sq
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _)
      hnn_int.aestronglyMeasurable]
    have hto := ENNReal.toReal_mono hfin_pow.ne hinf
    have hrpow : (chartSobolevNormPow P.region X.k 2 (fun y => P.expr ξ y i)).toReal =
        (chartSobolevNorm P.region X.k 2 (fun y => P.expr ξ y i)) ^ 2 := by
      unfold chartSobolevNorm chartSobolevENorm
      rw [← ENNReal.toReal_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      simp only [ENNReal.toReal_ofNat]
      norm_num
    rwa [hrpow] at hto
  have hsingle : chartSobolevNorm P.region X.k 2 (fun y => P.expr ξ y i) ≤
      chartSobolevNormVec P.region X.k 2 (P.expr ξ) :=
    Finset.single_le_sum
      (f := fun j => chartSobolevNorm P.region X.k 2 (fun y => P.expr ξ y j))
      (fun j _ => ENNReal.toReal_nonneg) (Finset.mem_univ i)
  exact hle_i.trans (pow_le_pow_left₀ ENNReal.toReal_nonneg hsingle 2)

private theorem measurableSet_endPeriod' (N : ℝ) : MeasurableSet (endPeriod N) :=
  (isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).measurableSet.inter
    ((isOpen_lt (EuclideanSpace.proj (0 : Fin 2)).continuous continuous_const).measurableSet.inter
      (isClosed_le continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).measurableSet)

private theorem restrict_endPeriod_le_endStrip' (N : ℝ) :
    volume.restrict (endPeriod N) ≤ volume.restrict (endStrip N) := by
  have hnull : volume {y : PlaneCoord | y 1 = N} = 0 := by
    let K : Submodule ℝ PlaneCoord :=
      LinearMap.ker (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).toLinearMap
    have hKne : K ≠ ⊤ := by
      intro h
      have hmem : planeDir 1 ∈ K := by rw [h]; trivial
      change (planeDir 1) 1 = 0 at hmem
      simp [planeDir] at hmem
    have hK0 : volume (K : Set PlaneCoord) = 0 := Measure.addHaar_submodule volume K hKne
    have hpre : {y : PlaneCoord | y 1 = N} =
        (fun y : PlaneCoord => y + !₂[0, -N]) ⁻¹' (K : Set PlaneCoord) := by
      ext y
      change y 1 = N ↔ (y + !₂[0, -N]) 1 = 0
      have h1 : (y + !₂[0, -N]) 1 = y 1 + (-N) := rfl
      rw [h1]; constructor <;> intro h <;> linarith
    have hmeas : MeasurableSet (K : Set PlaneCoord) := by
      have heq : (K : Set PlaneCoord) = (EuclideanSpace.proj (1 : Fin 2)) ⁻¹' {0} := by ext y; rfl
      rw [heq]
      exact isClosed_singleton.measurableSet.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable
    rw [hpre, (measurePreserving_add_right volume !₂[0, -N]).measure_preimage hmeas.nullMeasurableSet, hK0]
  refine Measure.le_iff.mpr fun s hs => ?_
  have hdiff : endPeriod N \ endStrip N ⊆ {y : PlaneCoord | y 1 = N} := by
    intro y ⟨hy1, hy2⟩; change ¬ N < y 1 at hy2
    exact le_antisymm (not_lt.mp hy2) hy1.2.2
  have hmeas0 : volume (s ∩ (endPeriod N \ endStrip N)) = 0 :=
    measure_mono_null (Set.inter_subset_right.trans hdiff) hnull
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs]
  calc volume (s ∩ endPeriod N)
      ≤ volume ((s ∩ endStrip N) ∪ (s ∩ (endPeriod N \ endStrip N))) :=
        measure_mono fun y ⟨hys, hyp⟩ => by
          by_cases hst : y ∈ endStrip N
          · exact Or.inl ⟨hys, hst⟩
          · exact Or.inr ⟨hys, hyp, hst⟩
    _ ≤ volume (s ∩ endStrip N) + volume (s ∩ (endPeriod N \ endStrip N)) :=
        measure_union_le _ _
    _ = volume (s ∩ endStrip N) := by rw [hmeas0, add_zero]

/-- On an end `endPeriod N` (`0 ≤ N`, `0 ≤ δ`), the unweighted `L²` integral of each tube
coordinate squared is bounded by `(floerTailNorm k δ N f) ^ 2`. -/
private theorem l2_tail_coord_le {n m : ℕ} {δ N : ℝ} (hδ : 0 ≤ δ) (hN : 0 ≤ N)
    {f : PlaneCoord → Fin n → ℝ} (hf : IsFloerTail m δ N f) (i : Fin n) :
    (∫ y in endPeriod N, (f y i) ^ 2) ≤ (floerTailNorm m δ N f) ^ 2 := by
  have h00 : (0, 0) ∈ chartMultiIndices m := by
    simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega
  obtain ⟨G0, hG0, hfin0⟩ := hf
  have hsub_meas : volume.restrict (endPeriod N) ≤ volume.restrict (endStrip N) :=
    restrict_endPeriod_le_endStrip' N
  have hle_G : ∀ G, FloerTailJet m N f G →
      (∫⁻ y in endPeriod N, ENNReal.ofReal ((f y i) ^ 2)) ≤ floerTailJetPow m δ N G := by
    intro G hG
    have hweak : (fun y => f y i) =ᵐ[volume.restrict (endPeriod N)] G i (0, 0) :=
      ae_mono hsub_meas (hG i (0, 0) h00).1
    have hle_pt : (fun y => ENNReal.ofReal ((f y i) ^ 2)) ≤ᵐ[volume.restrict (endPeriod N)]
        fun y => ENNReal.ofReal ((G i (0, 0) y) ^ 2 * Real.exp (2 * δ * y 1)) := by
      filter_upwards [hweak, ae_restrict_mem (measurableSet_endPeriod' N)] with y hy hyP
      rw [hy]
      refine ENNReal.ofReal_le_ofReal ?_
      have hexp : 1 ≤ Real.exp (2 * δ * y 1) := Real.one_le_exp (by nlinarith [hyP.2.2])
      nlinarith [sq_nonneg (G i (0, 0) y)]
    refine (lintegral_mono_ae hle_pt).trans ?_
    unfold floerTailJetPow
    have h1 : (∫⁻ y in endPeriod N, ENNReal.ofReal ((G i (0, 0) y) ^ 2 * Real.exp (2 * δ * y 1))) ≤
        ∑ ab ∈ chartMultiIndices m,
          ∫⁻ y in endPeriod N, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1)) :=
      Finset.single_le_sum
        (f := fun ab => ∫⁻ y in endPeriod N, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1)))
        (fun _ _ => zero_le _) h00
    have h2 : (∑ ab ∈ chartMultiIndices m,
          ∫⁻ y in endPeriod N, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1))) ≤
        ∑ i' : Fin n, ∑ ab ∈ chartMultiIndices m,
          ∫⁻ y in endPeriod N, ENNReal.ofReal ((G i' ab y) ^ 2 * Real.exp (2 * δ * y 1)) :=
      Finset.single_le_sum
        (f := fun i' => ∑ ab ∈ chartMultiIndices m,
          ∫⁻ y in endPeriod N, ENNReal.ofReal ((G i' ab y) ^ 2 * Real.exp (2 * δ * y 1)))
        (fun _ _ => zero_le _) (Finset.mem_univ i)
    exact h1.trans h2
  set I : ℝ≥0∞ := ⨅ (G : Fin n → ℕ × ℕ → PlaneCoord → ℝ) (_ : FloerTailJet m N f G),
    floerTailJetPow m δ N G
  have hinf : (∫⁻ y in endPeriod N, ENNReal.ofReal ((f y i) ^ 2)) ≤ I := le_iInf₂ hle_G
  have hfin_inf : I < ⊤ := lt_of_le_of_lt (iInf₂_le G0 hG0) hfin0
  have hmeas_f : AEStronglyMeasurable (fun y => (f y i) ^ 2) (volume.restrict (endPeriod N)) := by
    have hweak : (fun y => f y i) =ᵐ[volume.restrict (endPeriod N)] G0 i (0, 0) :=
      ae_mono hsub_meas (hG0 i (0, 0) h00).1
    exact (((hG0 i (0, 0) h00).2.2.mono_measure hsub_meas).congr hweak.symm).pow 2
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _) hmeas_f]
  have hto := ENNReal.toReal_mono hfin_inf.ne hinf
  have hrpow : I.toReal = (floerTailNorm m δ N f) ^ 2 := by
    have hfl : floerTailNorm m δ N f = (I ^ ((1 : ℝ) / 2)).toReal := rfl
    rw [hfl, ← ENNReal.toReal_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  rwa [hrpow] at hto

/-- The `L²` metric integral on `fundStrip` is uniformly dominated by `C_L2 * ‖w‖ ^ 2` for any
smooth end-constant datum `m` and complete model `(W, ms)` with `R₀ + 1 ≤ ms.choice.cut`. -/
theorem exists_l2_le_normSq (m : FloerModelledDatum T p q k δ) (R₀ : ℕ)
    (hR : m.R ≤ R₀) (hSmooth : IsSmoothEndConstantAt m R₀)
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (ms : FloerSourceModel m.stage.includeData.1 W)
    (hcut : (R₀ : ℝ) + 1 ≤ ms.choice.cut) :
    ∃ C_L2 : ℝ, 0 ≤ C_L2 ∧ ∀ (w : W) (ξ : PlaneCoord → T.E), ms.rel w ξ →
      (∫ y in fundStrip, m.stage.includeData.1.raw.floerMetric (y 1)
        (floerPoint m.stage.map y) (ξ y) (ξ y)) ≤ C_L2 * ‖w‖ ^ 2 := by
  let x := m.stage.includeData.1
  let c := ms.choice
  letI := T.σ.manifold
  letI := T.σ.finite
  letI : T.I.Boundaryless := ⟨T.boundaryless⟩
  -- 1. Patch bounds
  have hpatch_bd : ∀ j : Fin c.m, ∃ Cj : ℝ, 0 ≤ Cj ∧
      ∀ (ξ : FloerAlong x.raw), IsChartSobolevVec (c.patch j).region x.raw.k 2 ((c.patch j).expr ξ) →
        IntegrableOn (fun y => x.raw.floerMetric (y 1) (x.raw.liftMap y) (ξ y) (ξ y))
          (c.patch j).region volume ∧
        (∫ y in (c.patch j).region, x.raw.floerMetric (y 1) (x.raw.liftMap y) (ξ y) (ξ y)) ≤
          Cj * (chartSobolevNormVec (c.patch j).region x.raw.k 2 ((c.patch j).expr ξ)) ^ 2 := by
    intro j
    let P := c.patch j
    let u_coord : PlaneCoord → T.E := fun y => x.raw.localChart P.base (x.raw.liftMap y)
    have hu_cont : ContinuousOn u_coord (closure P.region) :=
      (continuousOn_extChartAt P.base).comp (Tube.outward_cont x.raw.map true).continuousOn
        (fun y hy => by simpa only [extChartAt_source] using P.inPatch hy)
    let M : Fin P.dim → Fin P.dim → PlaneCoord → ℝ := fun a b y =>
      gAt x.raw (y 1) P.base (u_coord y) (P.frame.symm (Pi.single a 1)) (P.frame.symm (Pi.single b 1))
    have hM_cont : ∀ a b, ContinuousOn (M a b) (closure P.region) := fun a b =>
      continuousOn_gAt_scalar x.raw P.base
        (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.continuousOn
        hu_cont continuousOn_const continuousOn_const
        fun y hy => (x.raw.localChart P.base).map_source (P.inPatch hy)
    choose B hB using fun a b => P.isCompact_closure.exists_bound_of_continuousOn (hM_cont a b)
    let Bmax : ℝ := ∑ a : Fin P.dim, ∑ b : Fin P.dim, max (B a b) 0
    refine ⟨2 * Bmax, by positivity, fun ξ hξ => ?_⟩
    have hpt : ∀ y ∈ P.region,
        x.raw.floerMetric (y 1) (x.raw.liftMap y) (ξ y) (ξ y) ≤
          ∑ a : Fin P.dim, ∑ b : Fin P.dim,
            max (B a b) 0 * ((P.expr ξ y a) ^ 2 + (P.expr ξ y b) ^ 2) := by
      intro y hy
      have hsrc : x.raw.liftMap y ∈ (x.raw.localChart P.base).source := P.inPatch (subset_closure hy)
      have htar : u_coord y ∈ (x.raw.localChart P.base).target :=
        (x.raw.localChart P.base).map_source hsrc
      have hleft : (x.raw.localChart P.base).symm (u_coord y) = x.raw.liftMap y :=
        (x.raw.localChart P.base).left_inv hsrc
      have hfc : x.raw.fromCoords P.base (u_coord y) (P.frame.symm (P.expr ξ y)) = ξ y := by
        show x.raw.fromCoords P.base (u_coord y)
          (P.frame.symm (P.frame (x.raw.toCoords P.base (x.raw.liftMap y) (ξ y)))) = ξ y
        rw [P.frame.symm_apply_apply]
        exact fromCoords_toCoords x.raw P.base
          (by simpa only [FloerCylinderInput.localChart, extChartAt_source] using hsrc) (ξ y)
      have hexp : x.raw.floerMetric (y 1) (x.raw.liftMap y) (ξ y) (ξ y) =
          ∑ a : Fin P.dim, ∑ b : Fin P.dim, M a b y * P.expr ξ y a * P.expr ξ y b := by
        rw [← hfc, ← hleft]
        change x.raw.metricAt (y 1) P.base (u_coord y) (P.frame.symm (P.expr ξ y))
            (P.frame.symm (P.expr ξ y)) = _
        rw [metricAt_eq x.raw (y 1) P.base htar]
        have hdecomp : P.frame.symm (P.expr ξ y) =
            ∑ a : Fin P.dim, P.expr ξ y a • P.frame.symm (Pi.single a 1) := by
          conv_lhs => rw [← Finset.univ_sum_single (P.expr ξ y)]
          rw [map_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          have hs : Pi.single a (P.expr ξ y a) = P.expr ξ y a • (Pi.single a 1 : Fin P.dim → ℝ) := by
            ext b; by_cases hba : b = a
            · subst hba; simp
            · simp [hba]
          rw [hs, _root_.map_smul]
        rw [hdecomp]
        simp only [gAt, map_sum, _root_.map_smul, ContinuousLinearMap.coe_sum', Finset.sum_apply,
          ContinuousLinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        dsimp only [M, gAt]; ring
      rw [hexp]
      refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
      have hBa : |M a b y| ≤ max (B a b) 0 :=
        (hB a b y (subset_closure hy)).trans (le_max_left _ _)
      have h1 : M a b y * P.expr ξ y a * P.expr ξ y b ≤
          |M a b y| * (|P.expr ξ y a| * |P.expr ξ y b|) := by
        have hle := le_abs_self (M a b y * P.expr ξ y a * P.expr ξ y b)
        rw [abs_mul, abs_mul] at hle
        linarith [mul_assoc |M a b y| |P.expr ξ y a| |P.expr ξ y b|]
      have h2 : |P.expr ξ y a| * |P.expr ξ y b| ≤ (P.expr ξ y a) ^ 2 + (P.expr ξ y b) ^ 2 := by
        nlinarith [sq_nonneg (|P.expr ξ y a| - |P.expr ξ y b|), sq_abs (P.expr ξ y a),
          sq_abs (P.expr ξ y b)]
      exact h1.trans (mul_le_mul hBa h2 (by positivity) (le_max_right _ _))
    have hint_rhs : ∀ a b : Fin P.dim,
        IntegrableOn (fun y => max (B a b) 0 * ((P.expr ξ y a) ^ 2 + (P.expr ξ y b) ^ 2))
          P.region volume := by
      intro a b
      have hL2 : ∀ i : Fin P.dim, IntegrableOn (fun y => (P.expr ξ y i) ^ 2) P.region volume := by
        intro i
        obtain ⟨G, hG⟩ := hξ i
        have h00 : (0, 0) ∈ chartMultiIndices x.raw.k := by
          simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
          omega
        exact ((hG (0, 0) h00).2.ae_eq (hG (0, 0) h00).1.symm).integrable_sq
      exact ((hL2 a).add (hL2 b)).const_mul _
    have hint_lhs : IntegrableOn (fun y => x.raw.floerMetric (y 1) (x.raw.liftMap y) (ξ y) (ξ y))
        P.region volume := by
      have hdom : IntegrableOn (fun y => ∑ a : Fin P.dim, ∑ b : Fin P.dim,
          max (B a b) 0 * ((P.expr ξ y a) ^ 2 + (P.expr ξ y b) ^ 2)) P.region volume :=
        integrable_finset_sum _ fun a _ => integrable_finset_sum _ fun b _ => hint_rhs a b
      refine hdom.mono' ?_ ?_
      · -- Measurability via coordinate expansion
        have hL2 : ∀ i : Fin P.dim, AEStronglyMeasurable (fun y => P.expr ξ y i)
            (volume.restrict P.region) := by
          intro i
          obtain ⟨G, hG⟩ := hξ i
          have h00 : (0, 0) ∈ chartMultiIndices x.raw.k := by
            simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
            omega
          exact (hG (0, 0) h00).2.aestronglyMeasurable.congr (hG (0, 0) h00).1.symm
        have hsum_m : AEStronglyMeasurable
            (fun y => ∑ a : Fin P.dim, ∑ b : Fin P.dim, M a b y * P.expr ξ y a * P.expr ξ y b)
            (volume.restrict P.region) :=
          Finset.aestronglyMeasurable_sum _ fun a _ => Finset.aestronglyMeasurable_sum _ fun b _ =>
            (((hM_cont a b).mono subset_closure).aestronglyMeasurable
              P.isOpen_region.measurableSet |>.mul (hL2 a)).mul (hL2 b)
        refine hsum_m.congr ?_
        filter_upwards [ae_restrict_mem P.isOpen_region.measurableSet] with y hy
        have hsrc : x.raw.liftMap y ∈ (x.raw.localChart P.base).source := P.inPatch (subset_closure hy)
        have htar : u_coord y ∈ (x.raw.localChart P.base).target :=
          (x.raw.localChart P.base).map_source hsrc
        have hleft : (x.raw.localChart P.base).symm (u_coord y) = x.raw.liftMap y :=
          (x.raw.localChart P.base).left_inv hsrc
        have hfc : x.raw.fromCoords P.base (u_coord y) (P.frame.symm (P.expr ξ y)) = ξ y := by
          show x.raw.fromCoords P.base (u_coord y)
            (P.frame.symm (P.frame (x.raw.toCoords P.base (x.raw.liftMap y) (ξ y)))) = ξ y
          rw [P.frame.symm_apply_apply]
          exact fromCoords_toCoords x.raw P.base
            (by simpa only [FloerCylinderInput.localChart, extChartAt_source] using hsrc) (ξ y)
        symm
        rw [← hfc, ← hleft]
        change x.raw.metricAt (y 1) P.base (u_coord y) (P.frame.symm (P.expr ξ y))
            (P.frame.symm (P.expr ξ y)) = _
        rw [metricAt_eq x.raw (y 1) P.base htar]
        have hdecomp : P.frame.symm (P.expr ξ y) =
            ∑ a : Fin P.dim, P.expr ξ y a • P.frame.symm (Pi.single a 1) := by
          conv_lhs => rw [← Finset.univ_sum_single (P.expr ξ y)]
          rw [map_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          have hs : Pi.single a (P.expr ξ y a) = P.expr ξ y a • (Pi.single a 1 : Fin P.dim → ℝ) := by
            ext b; by_cases hba : b = a
            · subst hba; simp
            · simp [hba]
          rw [hs, _root_.map_smul]
        rw [hdecomp]
        simp only [gAt, map_sum, _root_.map_smul, ContinuousLinearMap.coe_sum', Finset.sum_apply,
          ContinuousLinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        dsimp only [M, gAt]; ring
      · filter_upwards [ae_restrict_mem P.isOpen_region.measurableSet] with y hy
        rw [Real.norm_of_nonneg (by
          by_cases h0 : ξ y = 0
          · simp [h0, FloerCylinderInput.floerMetric]
          · exact (x.raw.floerMetric_pos _ _ _ h0).le)]
        exact hpt y hy
    refine ⟨hint_lhs, ?_⟩
    calc (∫ y in P.region, x.raw.floerMetric (y 1) (x.raw.liftMap y) (ξ y) (ξ y))
        ≤ ∫ y in P.region, ∑ a : Fin P.dim, ∑ b : Fin P.dim,
            max (B a b) 0 * ((P.expr ξ y a) ^ 2 + (P.expr ξ y b) ^ 2) :=
          setIntegral_mono_ae_restrict hint_lhs
            (integrable_finset_sum _ fun a _ => integrable_finset_sum _ fun b _ => hint_rhs a b)
            (by filter_upwards [ae_restrict_mem P.isOpen_region.measurableSet] with y hy; exact hpt y hy)
      _ = ∑ a : Fin P.dim, ∑ b : Fin P.dim, max (B a b) 0 *
            ((∫ y in P.region, (P.expr ξ y a) ^ 2) + (∫ y in P.region, (P.expr ξ y b) ^ 2)) := by
          rw [integral_finset_sum _ fun a _ => integrable_finset_sum _ fun b _ => hint_rhs a b]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [integral_finset_sum _ fun b _ => hint_rhs a b]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [integral_mul_left]
          congr 1
          have hL2 : ∀ i : Fin P.dim, IntegrableOn (fun y => (P.expr ξ y i) ^ 2) P.region volume := by
            intro i; obtain ⟨G, hG⟩ := hξ i
            have h00 : (0, 0) ∈ chartMultiIndices x.raw.k := by
              simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
            exact ((hG (0, 0) h00).2.ae_eq (hG (0, 0) h00).1.symm).integrable_sq
          exact integral_add (hL2 a) (hL2 b)
      _ ≤ ∑ a : Fin P.dim, ∑ b : Fin P.dim, max (B a b) 0 *
            ((chartSobolevNormVec P.region x.raw.k 2 (P.expr ξ)) ^ 2 +
              (chartSobolevNormVec P.region x.raw.k 2 (P.expr ξ)) ^ 2) :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
            mul_le_mul_of_nonneg_left (add_le_add (l2_patch_coord_le P hξ a)
              (l2_patch_coord_le P hξ b)) (le_max_right _ _)
      _ = 2 * Bmax * (chartSobolevNormVec P.region x.raw.k 2 (P.expr ξ)) ^ 2 := by
          simp_rw [← two_mul, ← mul_assoc, ← Finset.sum_mul]
          dsimp only [Bmax]
          ring
  choose Cj hCj0 hCj using hpatch_bd
  -- 2. End bounds (using constant asymptotic orbit and `A.frame`)
  have hend_bd : ∀ b : Bool, ∃ Cb : ℝ, 0 ≤ Cb ∧
      ∀ (ξ : FloerAlong x.raw), IsFloerTail x.raw.k x.raw.δ c.cut (x.raw.tubeExpr b (c.tube b) ξ) →
        (∫ y in endPeriod c.cut,
          x.raw.floerMetric ((reflectAt b y) 1) (floerPoint m.stage.map (reflectAt b y))
            (ξ (reflectAt b y)) (ξ (reflectAt b y))) ≤
          Cb * (floerTailNorm x.raw.k x.raw.δ c.cut (x.raw.tubeExpr b (c.tube b) ξ)) ^ 2 := by
    intro b
    let A := c.tube b
    let s₀ : ℝ := if b then (m.R : ℝ) else -(m.R : ℝ)
    let M : Fin A.n → Fin A.n → ℝ → ℝ := fun i j t =>
      tubeMetricEntry x.raw A s₀ i j (t, 0)
    have hM_cont : ∀ i j, Continuous (M i j) := fun i j =>
      (continuousOn_tubeMetricEntry x.raw A s₀ i j).comp_continuous
        (continuous_id.prod_mk continuous_const) (fun t => A.zero (t : FloerTime))
    choose Bij hBij using fun i j =>
      (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1)).exists_bound_of_continuousOn
        (hM_cont i j).continuousOn
    let Bmax : ℝ := ∑ i : Fin A.n, ∑ j : Fin A.n, max (Bij i j) 0
    refine ⟨2 * Bmax, by positivity, fun ξ htail => ?_⟩
    have hJ_eq : ∀ y ∈ endPeriod c.cut, x.raw.path.J ((reflectAt b y) 1) = x.raw.path.J s₀ := by
      intro y hy
      cases b with
      | true =>
        have h1 : (m.R : ℝ) ≤ y 1 := by
          have hR' : (m.R : ℝ) ≤ (R₀ : ℝ) := by exact_mod_cast hR
          have hy' : c.cut ≤ y 1 := hy.2.2
          linarith
        have h2 : (m.stage.path.J (y 1)) = m.stage.path.plus := (m.stage.right (y 1) h1).2
        have h3 : (m.stage.path.J (m.R : ℝ)) = m.stage.path.plus := (m.stage.right (m.R : ℝ) le_rfl).2
        exact h2.trans h3.symm
      | false =>
        have hr1 : (reflectAt false y) 1 = -(y 1) := by simp [reflectAt, planeDir]; ring
        rw [hr1]
        have h1 : -(y 1) ≤ -(m.R : ℝ) := by
          have hR' : (m.R : ℝ) ≤ (R₀ : ℝ) := by exact_mod_cast hR
          have hy' : c.cut ≤ y 1 := hy.2.2
          linarith
        have h2 := (m.stage.left (-(y 1)) h1).2
        have h3 := (m.stage.left (-(m.R : ℝ)) le_rfl).2
        exact h2.trans h3.symm
    have hu_eq : ∀ y ∈ endPeriod c.cut,
        floerPoint m.stage.map (reflectAt b y) = (floerOrbitAt p q b).loop (y 0 : FloerTime) := by
      intro y hy
      cases b with
      | true =>
        have h1 : (R₀ : ℝ) + 1 ≤ y 1 := le_trans hcut hy.2.2
        have hy_nn : 0 ≤ y 1 := by linarith [Nat.cast_nonneg (α := ℝ) R₀]
        have h2 := hSmooth.2 y (by rw [abs_of_nonneg hy_nn]; linarith)
        rw [if_pos hy_nn] at h2
        exact h2
      | false =>
        have hr0 : (reflectAt false y) 0 = y 0 := by simp [reflectAt, planeDir]
        have hr1 : (reflectAt false y) 1 = -(y 1) := by simp [reflectAt, planeDir]; ring
        have h1 : (R₀ : ℝ) + 1 ≤ y 1 := le_trans hcut hy.2.2
        have hy_nn : 0 ≤ y 1 := by linarith [Nat.cast_nonneg (α := ℝ) R₀]
        have h2 := hSmooth.2 (reflectAt false y) (by
          rw [hr1, abs_neg, abs_of_nonneg hy_nn]; linarith)
        have hneg : ¬ (0 ≤ (reflectAt false y) 1) := by
          rw [hr1]; linarith [Nat.cast_nonneg (α := ℝ) R₀]
        rw [if_neg hneg, hr0] at h2
        exact h2
    have hpt_eq : ∀ y ∈ endPeriod c.cut,
        x.raw.floerMetric ((reflectAt b y) 1) (floerPoint m.stage.map (reflectAt b y))
          (ξ (reflectAt b y)) (ξ (reflectAt b y)) =
        ∑ i : Fin A.n, ∑ j : Fin A.n,
          M i j (y 0) * x.raw.tubeExpr b A ξ y i * x.raw.tubeExpr b A ξ y j := by
      intro y hy
      have hu := hu_eq y hy
      have hout : x.raw.map.outward b y = (floerOrbitAt p q b).loop (y 0 : FloerTime) := by
        have h1 : x.raw.map.outward b y = floerPoint m.stage.map (reflectAt b y) := by
          cases b with
          | true => rfl
          | false =>
            change m.stage.map.u ((y 0 : FloerTime), -(y 1)) =
              m.stage.map.u (((reflectAt false y) 0 : FloerTime), (reflectAt false y) 1)
            have hr0 : (reflectAt false y) 0 = y 0 := by simp [reflectAt, planeDir]
            have hr1 : (reflectAt false y) 1 = -(y 1) := by simp [reflectAt, planeDir]; ring
            rw [hr0, hr1]
        exact h1.trans hu
      have hlog : x.raw.map.logAt b A y = 0 := by
        change A.log (y 0 : FloerTime) (x.raw.map.outward b y) = 0
        rw [hout]
        have hc : A.exp (y 0 : FloerTime) 0 = (floerOrbitAt p q b).loop (y 0 : FloerTime) := A.center _
        rw [← hc]
        exact (A.log_exp (y 0 : FloerTime) 0 (A.zero _)).2
      have him : x.raw.map.outward b y ∈ A.image (y 0 : FloerTime) := c.inTube b y hy.2.2
      have hxi := mfderiv_exp_comp_log (T := x.raw.target) A (y 0 : FloerTime) him (ξ (reflectAt b y))
      change (mfderiv 𝓘(ℝ, Fin A.n → ℝ) x.raw.target.I (A.exp (y 0 : FloerTime)) (x.raw.map.logAt b A y))
          (x.raw.tubeExpr b A ξ y) = ξ (reflectAt b y) at hxi
      rw [hlog] at hxi
      have hexp := floerMetric_tube_expand x.raw A s₀ (y 0, 0)
        (x.raw.tubeExpr b A ξ y) (x.raw.tubeExpr b A ξ y)
      dsimp only at hexp
      have hhexp : x.raw.floerMetric s₀ ((floerOrbitAt p q b).loop (y 0 : FloerTime))
          (ξ (reflectAt b y)) (ξ (reflectAt b y)) =
          ∑ i : Fin A.n, ∑ j : Fin A.n, M i j (y 0) * x.raw.tubeExpr b A ξ y i * x.raw.tubeExpr b A ξ y j := by
        convert hexp using 2
        · exact (A.center _).symm
        · exact hxi.symm
        · exact hxi.symm
      rw [← hhexp, hu]
      unfold FloerCylinderInput.floerMetric
      rw [hJ_eq y hy]
    have hpt_le : ∀ y ∈ endPeriod c.cut,
        x.raw.floerMetric ((reflectAt b y) 1) (floerPoint m.stage.map (reflectAt b y))
          (ξ (reflectAt b y)) (ξ (reflectAt b y)) ≤
        ∑ i : Fin A.n, ∑ j : Fin A.n, max (Bij i j) 0 *
          ((x.raw.tubeExpr b A ξ y i) ^ 2 + (x.raw.tubeExpr b A ξ y j) ^ 2) := by
      intro y hy
      rw [hpt_eq y hy]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      have hBi : |M i j (y 0)| ≤ max (Bij i j) 0 :=
        (hBij i j (y 0) ⟨hy.1, hy.2.1.le⟩).trans (le_max_left _ _)
      have h1 : M i j (y 0) * x.raw.tubeExpr b A ξ y i * x.raw.tubeExpr b A ξ y j ≤
          |M i j (y 0)| * (|x.raw.tubeExpr b A ξ y i| * |x.raw.tubeExpr b A ξ y j|) := by
        have hle := le_abs_self (M i j (y 0) * x.raw.tubeExpr b A ξ y i * x.raw.tubeExpr b A ξ y j)
        rw [abs_mul, abs_mul] at hle
        linarith [mul_assoc |M i j (y 0)| |x.raw.tubeExpr b A ξ y i| |x.raw.tubeExpr b A ξ y j|]
      have h2 : |x.raw.tubeExpr b A ξ y i| * |x.raw.tubeExpr b A ξ y j| ≤
          (x.raw.tubeExpr b A ξ y i) ^ 2 + (x.raw.tubeExpr b A ξ y j) ^ 2 := by
        nlinarith [sq_nonneg (|x.raw.tubeExpr b A ξ y i| - |x.raw.tubeExpr b A ξ y j|),
          sq_abs (x.raw.tubeExpr b A ξ y i), sq_abs (x.raw.tubeExpr b A ξ y j)]
      exact h1.trans (mul_le_mul hBi h2 (by positivity) (le_max_right _ _))
    have hL2_tube : ∀ i : Fin A.n,
        IntegrableOn (fun y => (x.raw.tubeExpr b A ξ y i) ^ 2) (endPeriod c.cut) volume := by
      intro i
      obtain ⟨G0, hG0, hfin0⟩ := htail
      have h00 : (0, 0) ∈ chartMultiIndices x.raw.k := by
        simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
      have hsub_meas : volume.restrict (endPeriod c.cut) ≤ volume.restrict (endStrip c.cut) :=
        restrict_endPeriod_le_endStrip' c.cut
      have hweak : (fun y => x.raw.tubeExpr b A ξ y i) =ᵐ[volume.restrict (endPeriod c.cut)]
          G0 i (0, 0) := ae_mono hsub_meas (hG0 i (0, 0) h00).1
      have hmeas : AEStronglyMeasurable (fun y => (x.raw.tubeExpr b A ξ y i) ^ 2)
          (volume.restrict (endPeriod c.cut)) :=
        (((hG0 i (0, 0) h00).2.2.mono_measure hsub_meas).congr hweak.symm).pow 2
      refine ⟨hmeas, ?_⟩
      change (∫⁻ y in endPeriod c.cut, ‖(x.raw.tubeExpr b A ξ y i) ^ 2‖ₑ) < ⊤
      have hlt : (∫⁻ y in endPeriod c.cut, ENNReal.ofReal ((x.raw.tubeExpr b A ξ y i) ^ 2)) < ⊤ := by
        refine lt_of_le_of_lt ?_ hfin0
        have hle_pt : (fun y => ENNReal.ofReal ((x.raw.tubeExpr b A ξ y i) ^ 2))
            ≤ᵐ[volume.restrict (endPeriod c.cut)]
            fun y => ENNReal.ofReal ((G0 i (0, 0) y) ^ 2 * Real.exp (2 * x.raw.δ * y 1)) := by
          filter_upwards [hweak, ae_restrict_mem (measurableSet_endPeriod' c.cut)] with y hy hyP
          rw [hy]
          refine ENNReal.ofReal_le_ofReal ?_
          have hexp : 1 ≤ Real.exp (2 * x.raw.δ * y 1) :=
            Real.one_le_exp (by nlinarith [x.raw.small.2.1, c.zero_le_cut, hyP.2.2])
          nlinarith [sq_nonneg (G0 i (0, 0) y)]
        have h1 : (∫⁻ y in endPeriod c.cut,
              ENNReal.ofReal ((G0 i (0, 0) y) ^ 2 * Real.exp (2 * x.raw.δ * y 1))) ≤
            ∑ ab ∈ chartMultiIndices x.raw.k,
              ∫⁻ y in endPeriod c.cut,
                ENNReal.ofReal ((G0 i ab y) ^ 2 * Real.exp (2 * x.raw.δ * y 1)) :=
          Finset.single_le_sum
            (f := fun ab => ∫⁻ y in endPeriod c.cut,
              ENNReal.ofReal ((G0 i ab y) ^ 2 * Real.exp (2 * x.raw.δ * y 1)))
            (fun _ _ => zero_le _) h00
        have h2 : (∑ ab ∈ chartMultiIndices x.raw.k,
              ∫⁻ y in endPeriod c.cut,
                ENNReal.ofReal ((G0 i ab y) ^ 2 * Real.exp (2 * x.raw.δ * y 1))) ≤
            floerTailJetPow x.raw.k x.raw.δ c.cut G0 :=
          Finset.single_le_sum
            (f := fun i' => ∑ ab ∈ chartMultiIndices x.raw.k,
              ∫⁻ y in endPeriod c.cut,
                ENNReal.ofReal ((G0 i' ab y) ^ 2 * Real.exp (2 * x.raw.δ * y 1)))
            (fun _ _ => zero_le _) (Finset.mem_univ i)
        exact (lintegral_mono_ae hle_pt).trans (h1.trans h2)
      simpa only [Real.enorm_eq_ofReal (sq_nonneg _)] using hlt
    have hint_rhs : ∀ i j : Fin A.n,
        IntegrableOn (fun y => max (Bij i j) 0 *
          ((x.raw.tubeExpr b A ξ y i) ^ 2 + (x.raw.tubeExpr b A ξ y j) ^ 2))
          (endPeriod c.cut) volume := fun i j => ((hL2_tube i).add (hL2_tube j)).const_mul _
    have hint_lhs : IntegrableOn (fun y =>
        x.raw.floerMetric ((reflectAt b y) 1) (floerPoint m.stage.map (reflectAt b y))
          (ξ (reflectAt b y)) (ξ (reflectAt b y))) (endPeriod c.cut) volume := by
      have hdom := integrable_finset_sum (Finset.univ : Finset (Fin A.n)) fun i _ =>
        integrable_finset_sum (Finset.univ : Finset (Fin A.n)) fun j _ => hint_rhs i j
      refine hdom.mono' ?_ ?_
      · have hmeas_tube : ∀ i : Fin A.n, AEStronglyMeasurable (fun y => x.raw.tubeExpr b A ξ y i)
            (volume.restrict (endPeriod c.cut)) := by
          intro i; obtain ⟨G0, hG0, _⟩ := htail
          have h00 : (0, 0) ∈ chartMultiIndices x.raw.k := by
            simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
          have hsub_meas : volume.restrict (endPeriod c.cut) ≤ volume.restrict (endStrip c.cut) :=
            restrict_endPeriod_le_endStrip' c.cut
          have hweak : (fun y => x.raw.tubeExpr b A ξ y i) =ᵐ[volume.restrict (endPeriod c.cut)]
              G0 i (0, 0) := ae_mono hsub_meas (hG0 i (0, 0) h00).1
          exact ((hG0 i (0, 0) h00).2.2.mono_measure hsub_meas).congr hweak.symm
        have hsum_m : AEStronglyMeasurable
            (fun y => ∑ i : Fin A.n, ∑ j : Fin A.n,
              M i j (y 0) * x.raw.tubeExpr b A ξ y i * x.raw.tubeExpr b A ξ y j)
            (volume.restrict (endPeriod c.cut)) :=
          Finset.aestronglyMeasurable_sum _ fun i _ => Finset.aestronglyMeasurable_sum _ fun j _ =>
            (((hM_cont i j).comp (EuclideanSpace.proj (0 : Fin 2)).continuous).aestronglyMeasurable.mul
              (hmeas_tube i)).mul (hmeas_tube j)
        refine hsum_m.congr ?_
        filter_upwards [ae_restrict_mem (measurableSet_endPeriod' c.cut)] with y hy
        exact (hpt_eq y hy).symm
      · filter_upwards [ae_restrict_mem (measurableSet_endPeriod' c.cut)] with y hy
        rw [Real.norm_of_nonneg (by
          by_cases h0 : ξ (reflectAt b y) = 0
          · simp [h0, FloerCylinderInput.floerMetric]
          · exact (x.raw.floerMetric_pos _ _ _ h0).le)]
        exact hpt_le y hy
    calc (∫ y in endPeriod c.cut,
          x.raw.floerMetric ((reflectAt b y) 1) (floerPoint m.stage.map (reflectAt b y))
            (ξ (reflectAt b y)) (ξ (reflectAt b y)))
        ≤ ∫ y in endPeriod c.cut, ∑ i : Fin A.n, ∑ j : Fin A.n, max (Bij i j) 0 *
            ((x.raw.tubeExpr b A ξ y i) ^ 2 + (x.raw.tubeExpr b A ξ y j) ^ 2) :=
          setIntegral_mono_ae_restrict hint_lhs
            (integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => hint_rhs i j)
            (by filter_upwards [ae_restrict_mem (measurableSet_endPeriod' c.cut)] with y hy
                exact hpt_le y hy)
      _ = ∑ i : Fin A.n, ∑ j : Fin A.n, max (Bij i j) 0 *
            ((∫ y in endPeriod c.cut, (x.raw.tubeExpr b A ξ y i) ^ 2) +
              (∫ y in endPeriod c.cut, (x.raw.tubeExpr b A ξ y j) ^ 2)) := by
          rw [integral_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => hint_rhs i j]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [integral_finset_sum _ fun j _ => hint_rhs i j]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [integral_mul_left, integral_add (hL2_tube i) (hL2_tube j)]
      _ ≤ ∑ i : Fin A.n, ∑ j : Fin A.n, max (Bij i j) 0 *
            ((floerTailNorm x.raw.k x.raw.δ c.cut (x.raw.tubeExpr b A ξ)) ^ 2 +
              (floerTailNorm x.raw.k x.raw.δ c.cut (x.raw.tubeExpr b A ξ)) ^ 2) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left
              (add_le_add (l2_tail_coord_le x.raw.small.2.1.le c.zero_le_cut htail i)
                (l2_tail_coord_le x.raw.small.2.1.le c.zero_le_cut htail j))
              (le_max_right _ _)
      _ = 2 * Bmax * (floerTailNorm x.raw.k x.raw.δ c.cut (x.raw.tubeExpr b A ξ)) ^ 2 := by
          simp_rw [← two_mul, ← mul_assoc, ← Finset.sum_mul]
          dsimp only [Bmax]; ring
  choose Cb hCb0 hCb using hend_bd
  -- 3. Combine patches and both ends over `fundStrip`
  refine ⟨(∑ j : Fin c.m, Cj j) + Cb true + Cb false,
    add_nonneg (add_nonneg (Finset.sum_nonneg fun j _ => hCj0 j) (hCb0 true)) (hCb0 false), ?_⟩
  intro w ξ hξ
  have hmem : ξ ∈ c.sourceCarrier := ms.isRealization.rep_mem w ξ hξ
  have hnorm : ‖w‖ = c.sourceNorm ξ := ms.isRealization.norm_rep w ξ hξ
  let g : PlaneCoord → ℝ := fun y =>
    x.raw.floerMetric (y 1) (floerPoint m.stage.map y) (ξ y) (ξ y)
  have hg_nn : ∀ y, 0 ≤ g y := fun y => by
    by_cases h0 : ξ y = 0
    · simp [g, h0, FloerCylinderInput.floerMetric]
    · exact (x.raw.floerMetric_pos _ _ _ h0).le
  -- Transfer `ms.rel w ξ` to `m.src.rel` to get `IntegrableOn g fundStrip`
  obtain ⟨eW, heW, _⟩ := FloerModels.proved.2.2.1 x W m.W ms m.src
  have hInt_strip : IntegrableOn g fundStrip volume :=
    floerMetric_integrableOn m (eW w) (eW w) ξ ξ (heW w ξ hξ) (heW w ξ hξ)
  -- Cover `fundStrip` by the patches and the two ends
  let S_neg : Set PlaneCoord := {y ∈ fundStrip | y 1 ≤ -c.cut}
  have hsub : fundStrip ⊆ (⋃ j : Fin c.m, (c.patch j).region) ∪ endPeriod c.cut ∪ S_neg := by
    intro y hy
    by_cases h1 : c.cut ≤ y 1
    · exact Or.inl (Or.inr ⟨hy.1, hy.2, h1⟩)
    · by_cases h2 : y 1 ≤ -c.cut
      · exact Or.inr ⟨hy, h2⟩
      · exact Or.inl (Or.inl (c.covers ⟨hy.1, hy.2.le, abs_le.mpr ⟨by linarith, by linarith⟩⟩))
  have hInt_p : ∀ j : Fin c.m, IntegrableOn g (c.patch j).region volume := fun j =>
    (hCj j ξ (hmem.2.1 (c.patch j))).1
  have hInt_pos : IntegrableOn g (endPeriod c.cut) volume :=
    hInt_strip.mono_set fun y hy => ⟨hy.1, hy.2.1⟩
  have hInt_neg : IntegrableOn g S_neg volume :=
    hInt_strip.mono_set fun y hy => hy.1
  have hInt_union_p : IntegrableOn g (⋃ j : Fin c.m, (c.patch j).region) volume := by
    have hU : (⋃ j : Fin c.m, (c.patch j).region) =
        ⋃ j ∈ (Finset.univ : Finset (Fin c.m)), (c.patch j).region := by ext y; simp
    rw [hU]
    exact integrableOn_finset_iUnion.mpr fun j _ => hInt_p j
  have hle_union : ∀ {A B : Set PlaneCoord}, MeasurableSet A → MeasurableSet B →
      IntegrableOn g A volume → IntegrableOn g B volume →
      (∫ y in A ∪ B, g y) ≤ (∫ y in A, g y) + (∫ y in B, g y) := by
    intro A B hAm hBm hA hB
    have hdiff : IntegrableOn g (B \ A) volume := hB.mono_set Set.diff_subset
    have hdisj : Disjoint A (B \ A) := Set.disjoint_left.mpr fun _ ha hb => hb.2 ha
    have hun : A ∪ B = A ∪ (B \ A) := by ext y; simp only [Set.mem_union, Set.mem_diff]; tauto
    rw [hun, setIntegral_union hdisj (hBm.diff hAm) hA hdiff]
    exact add_le_add_left (setIntegral_mono_set hB (Eventually.of_forall hg_nn)
      (Eventually.of_forall Set.diff_subset)) _
  have hle_finset_union : ∀ (s : Finset (Fin c.m)),
      (∫ y in ⋃ j ∈ s, (c.patch j).region, g y) ≤ ∑ j ∈ s, ∫ y in (c.patch j).region, g y := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
      exact (hle_union (c.patch a).isOpen_region.measurableSet
        (Finset.measurableSet_biUnion s fun j _ => (c.patch j).isOpen_region.measurableSet)
        (hInt_p a) (integrableOn_finset_iUnion.mpr fun j _ => hInt_p j)).trans
        (add_le_add_left ih _)
  have hU_eq : (⋃ j : Fin c.m, (c.patch j).region) =
      ⋃ j ∈ (Finset.univ : Finset (Fin c.m)), (c.patch j).region := by ext y; simp
  have hmU : MeasurableSet (⋃ j : Fin c.m, (c.patch j).region) :=
    MeasurableSet.iUnion fun j => (c.patch j).isOpen_region.measurableSet
  have hmPos : MeasurableSet (endPeriod c.cut) :=
    (isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).measurableSet.inter
      ((isOpen_lt (EuclideanSpace.proj (0 : Fin 2)).continuous continuous_const).measurableSet.inter
        (isClosed_le continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).measurableSet)
  have hmNeg : MeasurableSet S_neg :=
    measurableSet_fundStrip.inter
      (isClosed_le (EuclideanSpace.proj (1 : Fin 2)).continuous continuous_const).measurableSet
  have hstrip_le : (∫ y in fundStrip, g y) ≤
      (∑ j : Fin c.m, ∫ y in (c.patch j).region, g y) +
      (∫ y in endPeriod c.cut, g y) + (∫ y in S_neg, g y) := by
    have h1 : (∫ y in fundStrip, g y) ≤
        ∫ y in (⋃ j, (c.patch j).region) ∪ endPeriod c.cut ∪ S_neg, g y :=
      setIntegral_mono_set ((hInt_union_p.union hInt_pos).union hInt_neg)
        (Eventually.of_forall hg_nn) (Eventually.of_forall hsub)
    have h2 := hle_union (hmU.union hmPos) hmNeg (hInt_union_p.union hInt_pos) hInt_neg
    have h3 := hle_union hmU hmPos hInt_union_p hInt_pos
    have h4 : (∫ y in ⋃ j : Fin c.m, (c.patch j).region, g y) ≤
        ∑ j : Fin c.m, ∫ y in (c.patch j).region, g y := by
      rw [hU_eq]; exact hle_finset_union Finset.univ
    linarith
  have hneg_eq : (∫ y in S_neg, g y) =
      ∫ y in endPeriod c.cut,
        x.raw.floerMetric ((reflectAt false y) 1) (floerPoint m.stage.map (reflectAt false y))
          (ξ (reflectAt false y)) (ξ (reflectAt false y)) := by
    let refIso := ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge.reflIso false
    have href_eq : ∀ y : PlaneCoord, refIso y = reflectAt false y := fun y => by
      ext i; fin_cases i
      · simp [refIso, ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge.reflIso,
          Tube.refl1, reflectAt, planeDir]
      · simp [refIso, ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge.reflIso,
          Tube.refl1, reflectAt, planeDir]; ring
    have hpre : refIso ⁻¹' endPeriod c.cut = S_neg := by
      ext y
      have h0 : (refIso y) 0 = y 0 := by rw [href_eq]; simp [reflectAt, planeDir]
      have h1 : (refIso y) 1 = -(y 1) := by rw [href_eq]; simp [reflectAt, planeDir]; ring
      simp only [Set.mem_preimage, endPeriod, S_neg, fundStrip, Set.mem_setOf_eq, h0, h1]
      constructor
      · rintro ⟨ha, hb, hc⟩; exact ⟨⟨ha, hb⟩, by linarith⟩
      · rintro ⟨⟨ha, hb⟩, hc⟩; exact ⟨ha, hb, by linarith⟩
    have hinv : ∀ y, reflectAt false (refIso y) = y := fun y => by
      rw [href_eq]; ext i; fin_cases i
      · simp [reflectAt, planeDir]
      · simp [reflectAt, planeDir]; ring
    rw [← refIso.measurePreserving.setIntegral_preimage_emb refIso.toHomeomorph.measurableEmbedding
      (fun y => g (reflectAt false y)) (endPeriod c.cut), hpre]
    refine setIntegral_congr_fun ?_ fun y _ => by rw [hinv y]
    exact measurableSet_fundStrip.inter
      (isClosed_le (EuclideanSpace.proj (1 : Fin 2)).continuous continuous_const).measurableSet
  -- Each component of `c.sourceNorm ξ = ‖w‖` is nonnegative and `≤ ‖w‖`
  have hnorm_p : ∀ j : Fin c.m,
      chartSobolevNormVec (c.patch j).region x.raw.k 2 ((c.patch j).expr ξ) ≤ ‖w‖ := by
    intro j
    rw [hnorm]
    unfold FloerNormChoice.sourceNorm FloerNormChoice.alongNorm
    have h1 : chartSobolevNormVec (c.patch j).region x.raw.k 2 ((c.patch j).expr ξ) ≤
        ∑ j' : Fin c.m, chartSobolevNormVec (c.patch j').region x.raw.k 2 ((c.patch j').expr ξ) :=
      Finset.single_le_sum
        (f := fun j' => chartSobolevNormVec (c.patch j').region x.raw.k 2 ((c.patch j').expr ξ))
        (fun j' _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
        (Finset.mem_univ j)
    have h2 : 0 ≤ ∑ b : Bool, floerTailNorm x.raw.k x.raw.δ c.cut (x.raw.tubeExpr b (c.tube b) ξ) :=
      Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
    linarith
  have hnorm_t : ∀ b : Bool,
      floerTailNorm x.raw.k x.raw.δ c.cut (x.raw.tubeExpr b (c.tube b) ξ) ≤ ‖w‖ := by
    intro b
    rw [hnorm]
    unfold FloerNormChoice.sourceNorm FloerNormChoice.alongNorm
    have h1 : 0 ≤ ∑ j' : Fin c.m,
        chartSobolevNormVec (c.patch j').region x.raw.k 2 ((c.patch j').expr ξ) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
    have h2 : floerTailNorm x.raw.k x.raw.δ c.cut (x.raw.tubeExpr b (c.tube b) ξ) ≤
        ∑ b' : Bool, floerTailNorm x.raw.k x.raw.δ c.cut (x.raw.tubeExpr b' (c.tube b') ξ) :=
      Finset.single_le_sum
        (f := fun b' => floerTailNorm x.raw.k x.raw.δ c.cut (x.raw.tubeExpr b' (c.tube b') ξ))
        (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ b)
    linarith
  have hp_le : ∑ j : Fin c.m, (∫ y in (c.patch j).region, g y) ≤ (∑ j : Fin c.m, Cj j) * ‖w‖ ^ 2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    refine (hCj j ξ (hmem.2.1 (c.patch j))).2.trans ?_
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) (hnorm_p j) 2) (hCj0 j)
  have hpos_le : (∫ y in endPeriod c.cut, g y) ≤ Cb true * ‖w‖ ^ 2 :=
    (hCb true ξ (hmem.2.2 true)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ENNReal.toReal_nonneg (hnorm_t true) 2) (hCb0 true))
  have hneg_le : (∫ y in S_neg, g y) ≤ Cb false * ‖w‖ ^ 2 := by
    rw [hneg_eq]
    exact (hCb false ξ (hmem.2.2 false)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ENNReal.toReal_nonneg (hnorm_t false) 2) (hCb0 false))
  calc (∫ y in fundStrip, g y)
      ≤ (∑ j : Fin c.m, ∫ y in (c.patch j).region, g y) +
          (∫ y in endPeriod c.cut, g y) + (∫ y in S_neg, g y) := hstrip_le
    _ ≤ (∑ j : Fin c.m, Cj j) * ‖w‖ ^ 2 + Cb true * ‖w‖ ^ 2 + Cb false * ‖w‖ ^ 2 := by linarith
    _ = ((∑ j : Fin c.m, Cj j) + Cb true + Cb false) * ‖w‖ ^ 2 := by ring

end L2Domination

section AdaptedPieceBundle

variable {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}

/-- Bundled adapted Banach model, right inverse, and `L²`-norm dominance for one smooth end-constant
piece `m` with compactly supported stabilization `C` and prescribed tubes `(A_pos, A_neg)`. -/
structure AdaptedPiece (m : FloerModelledDatum T p q k δ) (C : FloerCompactStabilization m)
    (R₀ : ℕ) (A_pos : FloerTube p) (A_neg : FloerTube q) : Type 1 where
  c : FloerNormChoice m.stage.includeData.1.raw
  cut_eq : c.cut = (R₀ : ℝ) + 1
  tube_true : c.tube true = A_pos
  tube_false : c.tube false = A_neg
  patch_bound : ∀ j : Fin c.m, ∀ y ∈ (c.patch j).region, |y 1| < (R₀ : ℝ) + 2
  W : Type
  Y : Type
  instW : NormedAddCommGroup W
  instSW : NormedSpace ℝ W
  instY : NormedAddCommGroup Y
  instSY : NormedSpace ℝ Y
  completeW : CompleteSpace W
  completeY : CompleteSpace Y
  ms : FloerSourceModel m.stage.includeData.1 W
  mt : FloerTargetModel m.stage.includeData.1 Y
  ms_choice : ms.choice = c
  mt_choice : mt.choice = c
  eW : m.W ≃L[ℝ] W
  eY : m.Y ≃L[ℝ] Y
  eW_comp : m.src.Compares ms eW
  eY_comp : m.tgt.Compares mt eY
  op : W →L[ℝ] Y
  models : IsFloerLinearizationOn ms mt op
  L : Aux C.n →ₗ[ℝ] Y
  L_eq : ∀ a, L a = eY (C.L a)
  Q : Y →L[ℝ] Aux C.n × W
  Q_split : SplitBy (augmented op L) Q
  C_L2 : ℝ
  C_L2_nonneg : 0 ≤ C_L2
  l2_le : ∀ (w : W) (ξ : PlaneCoord → T.E), ms.rel w ξ →
    (∫ y in fundStrip, m.stage.includeData.1.raw.floerMetric (y 1)
      (floerPoint m.stage.map y) (ξ y) (ξ y)) ≤ C_L2 * ‖w‖ ^ 2

attribute [instance] AdaptedPiece.instW AdaptedPiece.instSW AdaptedPiece.instY
  AdaptedPiece.instSY AdaptedPiece.completeW AdaptedPiece.completeY

/-- Construct an `AdaptedPiece` for any smooth end-constant datum `m` with `m.R ≤ R₀`. -/
def mkAdaptedPiece (m : FloerModelledDatum T p q k δ) (C : FloerCompactStabilization m)
    (R₀ : ℕ) (hR : m.R ≤ R₀) (hSmooth : IsSmoothEndConstantAt m R₀)
    (A_pos : FloerTube p) (A_neg : FloerTube q) :
    AdaptedPiece m C R₀ A_pos A_neg := by
  let x := m.stage.includeData.1
  obtain ⟨c, hcut, ht1, ht0, hpbd⟩ := mkEndConstNormChoice m R₀ hSmooth A_pos A_neg
  have hW := FloerModels.proved.1 x c
  let W := Classical.choose hW
  let instW : NormedAddCommGroup W := Classical.choose (Classical.choose_spec hW)
  let instSW : NormedSpace ℝ W := Classical.choose (Classical.choose_spec (Classical.choose_spec hW))
  let hW_rest := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hW))
  letI : NormedAddCommGroup W := instW
  letI : NormedSpace ℝ W := instSW
  haveI : CompleteSpace W := hW_rest.1
  let ms : FloerSourceModel x W := Classical.choose hW_rest.2
  have hms : ms.choice = c := Classical.choose_spec hW_rest.2
  have hY := FloerModels.proved.2.1 x c
  let Y := Classical.choose hY
  let instY : NormedAddCommGroup Y := Classical.choose (Classical.choose_spec hY)
  let instSY : NormedSpace ℝ Y := Classical.choose (Classical.choose_spec (Classical.choose_spec hY))
  let hY_rest := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hY))
  letI : NormedAddCommGroup Y := instY
  letI : NormedSpace ℝ Y := instSY
  haveI : CompleteSpace Y := hY_rest.1
  let mt : FloerTargetModel x Y := Classical.choose hY_rest.2
  have hmt : mt.choice = c := Classical.choose_spec hY_rest.2
  have heW_ex := FloerModels.proved.2.2.1 x m.W W m.src ms
  let eW : m.W ≃L[ℝ] W := Classical.choose heW_ex
  have heW : m.src.Compares ms eW := (Classical.choose_spec heW_ex).1
  have heY_ex := FloerModels.proved.2.2.2 x m.Y Y m.tgt mt
  let eY : m.Y ≃L[ℝ] Y := Classical.choose heY_ex
  have heY : m.tgt.Compares mt eY := (Classical.choose_spec heY_ex).1
  let op : W →L[ℝ] Y := conjugated m.op eW eY
  have hmodels : IsFloerLinearizationOn ms mt op := by
    refine ⟨m.models.1, fun Cconn w ξ hw η hη => ?_⟩
    have hw0 : m.src.rel (eW.symm w) ξ := by
      obtain ⟨ξ₀, hξ₀⟩ := m.src.isRealization.exists_rep (eW.symm w)
      have hcomp := heW (eW.symm w) ξ₀ hξ₀
      rw [eW.apply_symm_apply] at hcomp
      have hae := ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence.sourceModel_rel_ae_eq
        ms hcomp hw
      have hmem0 : ξ ∈ m.src.choice.sourceCarrier := by
        change ξ ∈ (FloerModels.sourceSpace m.src.choice).sub
        rw [← FloerModels.sourceSpace_sub ms.choice m.src.choice]
        exact ms.isRealization.rep_mem w ξ hw
      exact m.src.ae_rep (eW.symm w) ξ₀ ξ hξ₀ hae hmem0
    have hη0 : η ∈ m.tgt.choice.targetCarrier := by
      change η ∈ (FloerModels.targetSpace m.tgt.choice).sub
      rw [← FloerModels.targetSpace_sub mt.choice m.tgt.choice]
      exact hη
    have hrel_iff : mt.rel (op w) η ↔ m.tgt.rel (m.op (eW.symm w)) η := by
      constructor
      · intro h
        obtain ⟨η₀, hη₀⟩ := m.tgt.isRealization.exists_rep (m.op (eW.symm w))
        have hcomp : mt.rel (op w) η₀ := heY (m.op (eW.symm w)) η₀ hη₀
        have hae := ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence.targetModel_rel_ae_eq
          mt hcomp h
        exact m.tgt.ae_rep _ η₀ η hη₀ hae hη0
      · intro h
        exact heY (m.op (eW.symm w)) η h
    exact hrel_iff.trans (m.models.2 Cconn (eW.symm w) ξ hw0 η hη0)
  let L : Aux C.n →ₗ[ℝ] Y := eY.toLinearMap.comp C.L
  have hfred : fredholmCondition op := by
    have hrange : IsClosed (Set.range op) := by
      have hr : Set.range op = eY '' Set.range m.op := by
        ext y; constructor
        · rintro ⟨w, rfl⟩; exact ⟨m.op (eW.symm w), ⟨eW.symm w, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨w, rfl⟩, rfl⟩; exact ⟨eW w, by simp [op, conjugated]⟩
      rw [hr]
      exact eY.toHomeomorph.isClosedMap _ m.fredholm.1
    have hker : FiniteDimensional ℝ (operatorKernel op) := by
      haveI := m.fredholm.2.1
      let ek : operatorKernel m.op ≃ₗ[ℝ] operatorKernel op :=
        { toFun := fun z => ⟨eW z.1, by
            change eY (m.op (eW.symm (eW z.1))) = 0
            have hz : m.op z.1 = 0 := z.2
            rw [eW.symm_apply_apply, hz, map_zero]⟩
          invFun := fun z => ⟨eW.symm z.1, by
            apply eY.injective
            rw [map_zero]; exact z.2⟩
          left_inv := fun z => Subtype.ext (eW.symm_apply_apply z.1)
          right_inv := fun z => Subtype.ext (eW.apply_symm_apply z.1)
          map_add' := fun _ _ => Subtype.ext (map_add eW _ _)
          map_smul' := fun _ _ => Subtype.ext (_root_.map_smul eW _ _) }
      exact ek.finiteDimensional
    have hcoker : FiniteDimensional ℝ (operatorCokernel op) := by
      haveI := m.fredholm.2.2
      have hmap : ∀ y ∈ LinearMap.range m.op.toLinearMap, eY y ∈ LinearMap.range op.toLinearMap := by
        rintro _ ⟨w, rfl⟩; exact ⟨eW w, by simp [op, conjugated]⟩
      have hmap' : ∀ y ∈ LinearMap.range op.toLinearMap, eY.symm y ∈ LinearMap.range m.op.toLinearMap := by
        rintro _ ⟨w, rfl⟩; exact ⟨eW.symm w, by simp [op, conjugated]⟩
      let fwd : operatorCokernel m.op →ₗ[ℝ] operatorCokernel op :=
        Submodule.mapQ (LinearMap.range m.op.toLinearMap) (LinearMap.range op.toLinearMap)
          eY.toLinearMap (fun y hy => hmap y hy)
      let bwd : operatorCokernel op →ₗ[ℝ] operatorCokernel m.op :=
        Submodule.mapQ (LinearMap.range op.toLinearMap) (LinearMap.range m.op.toLinearMap)
          eY.symm.toLinearMap (fun y hy => hmap' y hy)
      let ec : operatorCokernel m.op ≃ₗ[ℝ] operatorCokernel op :=
        LinearEquiv.ofLinear fwd bwd
          (Submodule.linearMap_qext _ <| LinearMap.ext fun y => by
            simp only [LinearMap.comp_apply, LinearMap.id_apply, Submodule.mkQ_apply,
              fwd, bwd, Submodule.mapQ_apply]
            exact congrArg Submodule.Quotient.mk (eY.apply_symm_apply y))
          (Submodule.linearMap_qext _ <| LinearMap.ext fun y => by
            simp only [LinearMap.comp_apply, LinearMap.id_apply, Submodule.mkQ_apply,
              fwd, bwd, Submodule.mapQ_apply]
            exact congrArg Submodule.Quotient.mk (eY.symm_apply_apply y))
      exact ec.finiteDimensional
    exact ⟨hrange, hker, hcoker⟩
  have hsurj : Function.Surjective (stabilizedValue op L) := by
    intro y
    obtain ⟨⟨a, w⟩, haw⟩ := C.surj (eY.symm y)
    refine ⟨(a, eW w), ?_⟩
    change eY (C.L a) + eY (m.op (eW.symm (eW w))) = y
    rw [eW.symm_apply_apply, ← map_add]
    have haw' : C.L a + m.op w = eY.symm y := haw
    rw [haw', eY.apply_symm_apply]
  have hQ_ex := exists_right_inverse op hfred L hsurj
  let Q := Classical.choose hQ_ex
  have hQ : SplitBy (augmented op L) Q := Classical.choose_spec hQ_ex
  have hl2_ex := exists_l2_le_normSq m R₀ hR hSmooth ms (by rw [hms, hcut])
  let C_L2 := Classical.choose hl2_ex
  have hC_L2 := Classical.choose_spec hl2_ex
  exact
    { c := c
      cut_eq := hcut
      tube_true := ht1
      tube_false := ht0
      patch_bound := hpbd
      W := W
      Y := Y
      instW := instW
      instSW := instSW
      instY := instY
      instSY := instSY
      completeW := hW_rest.1
      completeY := hY_rest.1
      ms := ms
      mt := mt
      ms_choice := hms
      mt_choice := hmt
      eW := eW
      eY := eY
      eW_comp := heW
      eY_comp := heY
      op := op
      models := hmodels
      L := L
      L_eq := fun _ => rfl
      Q := Q
      Q_split := hQ
      C_L2 := C_L2
      C_L2_nonneg := hC_L2.1
      l2_le := hC_L2.2 }

end AdaptedPieceBundle

section TubeJMatrix

variable {T : FloerTarget}

/-- The smooth `1`-periodic matrix representing `-(1 / 2) • J` in the tube frame `A.frame t` along
the orbit `o`. -/
def tubeJMatrix {o : FloerEnd T} (A : FloerTube o)
    (J : AlmostComplexStructure T.I T.M) (t : ℝ) : Matrix (Fin A.n) (Fin A.n) ℝ :=
  Matrix.of fun i j =>
    -(1 / 2 : ℝ) *
      ((A.frame (t : FloerTime)).symm
        (J.endo (o.loop (t : FloerTime)) (A.frame (t : FloerTime) (Pi.single j 1))) i)

theorem tubeJMatrix_mulVec {o : FloerEnd T} (A : FloerTube o)
    (J : AlmostComplexStructure T.I T.M) (t : ℝ) (v : Fin A.n → ℝ) :
    (tubeJMatrix A J t).mulVec v =
      -(1 / 2 : ℝ) • (A.frame (t : FloerTime)).symm
        (J.endo (o.loop (t : FloerTime)) (A.frame (t : FloerTime) v)) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, tubeJMatrix, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
  have hdecomp : v = ∑ j : Fin A.n, v j • (Pi.single j 1 : Fin A.n → ℝ) := by
    conv_lhs => rw [← Finset.univ_sum_single v]
    refine Finset.sum_congr rfl fun j _ => ?_
    ext k; by_cases hkj : k = j
    · subst hkj; simp
    · simp [hkj]
  conv_rhs => rw [hdecomp]
  simp only [map_sum, _root_.map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

theorem tubeJMatrix_periodic {o : FloerEnd T} (A : FloerTube o)
    (J : AlmostComplexStructure T.I T.M) (i j : Fin A.n) :
    Function.Periodic (fun t => tubeJMatrix A J t i j) 1 := by
  intro t
  have h1 : ((t + 1 : ℝ) : FloerTime) = (t : FloerTime) := by
    rw [QuotientAddGroup.eq]
    refine ⟨-1, ?_⟩
    simp only [zsmul_eq_mul, Int.cast_neg, Int.cast_one, neg_one_mul]
    ring
  change -(1 / 2 : ℝ) * ((A.frame ((t + 1 : ℝ) : FloerTime)).symm
      (J.endo (o.loop ((t + 1 : ℝ) : FloerTime))
        (A.frame ((t + 1 : ℝ) : FloerTime) (Pi.single j 1))) i) =
    -(1 / 2 : ℝ) * ((A.frame (t : FloerTime)).symm
      (J.endo (o.loop (t : FloerTime))
        (A.frame (t : FloerTime) (Pi.single j 1))) i)
  rw [h1]

/-- At an end-constant point `u.outward b y = o.loop (y 0)`, `tubeExpr` reduces to `(A.frame t).symm`. -/
theorem tubeExpr_eq_frame_symm {X : FloerCylinderInput} (b : Bool)
    (A : FloerTube (floerOrbitAt X.p X.q b)) (ξ : FloerAlong X) (y : PlaneCoord)
    (hu : X.map.outward b y = (floerOrbitAt X.p X.q b).loop (y 0 : FloerTime)) :
    X.tubeExpr b A ξ y = (A.frame (y 0 : FloerTime)).symm (ξ (reflectAt b y)) := by
  unfold FloerCylinderInput.tubeExpr
  rw [hu]
  set t : FloerTime := (y 0 : FloerTime)
  set w : Fin A.n → ℝ := (A.frame t).symm (ξ (reflectAt b y))
  have hfw : A.frame t w = ξ (reflectAt b y) := (A.frame t).apply_symm_apply _
  rw [← hfw]
  exact A.derivative t w

/-- Smoothness of `tubeJMatrix A (path.J s₀)` in `t : ℝ`. -/
theorem tubeJMatrix_contDiff {p q : FloerEnd T} (path : FloerCylinderPath T p q)
    (s₀ : ℝ) {o : FloerEnd T} (A : FloerTube o) (i j : Fin A.n) :
    ContDiff ℝ ∞ (fun t => tubeJMatrix A (path.J s₀) t i j) := by
  letI := T.σ.manifold
  letI := T.σ.finite
  rw [contDiff_iff_contDiffAt]
  intro t₀
  let p₀ : T.M := o.loop (t₀ : FloerTime)
  let baseTB : TangentBundle T.I T.M := ⟨p₀, 0⟩
  have hp₀_base : p₀ ∈ (trivializationAt T.E (TangentSpace T.I) p₀).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]; exact mem_chart_source T.B p₀
  let L₀ : TangentSpace T.I p₀ ≃L[ℝ] T.E :=
    (trivializationAt T.E (TangentSpace T.I) p₀).continuousLinearEquivAt ℝ p₀ hp₀_base
  let e : T.E ≃L[ℝ] (Fin A.n → ℝ) := L₀.symm.trans (A.frame (t₀ : FloerTime)).symm
  let γ : Fin A.n → ℝ → TangentBundle T.I T.M := fun k t =>
    ⟨o.loop (t : FloerTime), A.frame (t : FloerTime) (Pi.single k 1)⟩
  let η : Fin A.n → ℝ → TangentBundle T.I T.M := fun k t =>
    ⟨o.loop (t : FloerTime), (path.J s₀).endo (o.loop (t : FloerTime))
      (A.frame (t : FloerTime) (Pi.single k 1))⟩
  have hγ_sm : ∀ k, ContMDiff 𝓘(ℝ, ℝ) T.I.tangent ∞ (γ k) := fun k =>
    A.smoothFrame.comp (contMDiff_id.prod_mk contMDiff_const)
  have hη_sm : ∀ k, ContMDiff 𝓘(ℝ, ℝ) T.I.tangent ∞ (η k) := fun k =>
    path.smoothJ.comp (contMDiff_const.prod_mk (hγ_sm k))
  let F : ℝ → Matrix (Fin A.n) (Fin A.n) ℝ := fun t =>
    Matrix.of fun a k => e ((extChartAt T.I.tangent baseTB (γ k t)).2) a
  let H : ℝ → Matrix (Fin A.n) (Fin A.n) ℝ := fun t =>
    Matrix.of fun a k => e ((extChartAt T.I.tangent baseTB (η k t)).2) a
  have hloop_cont : Continuous (fun t : ℝ => o.loop (t : FloerTime)) := o.smooth.continuous
  let U : Set ℝ := (fun t : ℝ => o.loop (t : FloerTime)) ⁻¹' (chartAt T.B p₀).source
  have hU_open : IsOpen U := (chartAt T.B p₀).open_source.preimage hloop_cont
  have ht₀U : t₀ ∈ U := mem_chart_source T.B p₀
  have hmem_tb : ∀ (t : ℝ) (v : TangentSpace T.I (o.loop (t : FloerTime))),
      t ∈ U → (⟨o.loop (t : FloerTime), v⟩ : TangentBundle T.I T.M) ∈
        (chartAt (ModelProd T.B T.E) baseTB).source := by
    intro t v ht
    rw [TangentBundle.chartAt, PartialHomeomorph.trans_source]
    refine ⟨?_, ?_⟩
    · change o.loop (t : FloerTime) ∈ (trivializationAt T.E (TangentSpace T.I) p₀).baseSet
      rw [TangentBundle.trivializationAt_baseSet]; exact ht
    · have hbase : o.loop (t : FloerTime) ∈ (trivializationAt T.E (TangentSpace T.I) p₀).baseSet := by
        rw [TangentBundle.trivializationAt_baseSet]; exact ht
      change ((trivializationAt T.E (TangentSpace T.I) p₀) ⟨o.loop (t : FloerTime), v⟩) ∈
        (chartAt T.B p₀).source ×ˢ Set.univ
      exact ⟨by rw [Trivialization.coe_fst _ hbase]; exact ht, Set.mem_univ _⟩
  have hF_cd : ∀ a k, ContDiffAt ℝ ∞ (fun t => F t a k) t₀ := by
    intro a k
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, T.E × T.E) ∞
        (fun t => extChartAt T.I.tangent baseTB (γ k t)) t₀ :=
      (contMDiffAt_extChartAt' (I := T.I.tangent) (hmem_tb t₀ _ ht₀U)).comp t₀ ((hγ_sm k).contMDiffAt)
    have h1' : ContDiffAt ℝ ∞ (fun t => extChartAt T.I.tangent baseTB (γ k t)) t₀ :=
      contMDiffAt_iff_contDiffAt.mp h1
    exact (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin A.n => ℝ) a).comp
      (e.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ T.E T.E))).contDiff.contDiffAt).comp t₀ h1'
  have hH_cd : ∀ a k, ContDiffAt ℝ ∞ (fun t => H t a k) t₀ := by
    intro a k
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, T.E × T.E) ∞
        (fun t => extChartAt T.I.tangent baseTB (η k t)) t₀ :=
      (contMDiffAt_extChartAt' (I := T.I.tangent) (hmem_tb t₀ _ ht₀U)).comp t₀ ((hη_sm k).contMDiffAt)
    have h1' : ContDiffAt ℝ ∞ (fun t => extChartAt T.I.tangent baseTB (η k t)) t₀ :=
      contMDiffAt_iff_contDiffAt.mp h1
    exact (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin A.n => ℝ) a).comp
      (e.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ T.E T.E))).contDiff.contDiffAt).comp t₀ h1'
  -- In the tangent bundle chart, the fiber coordinate is linear in the tangent vector
  have hlin : ∀ t ∈ U, ∀ (v : TangentSpace T.I (o.loop (t : FloerTime))),
      (extChartAt T.I.tangent baseTB ⟨o.loop (t : FloerTime), v⟩).2 =
        (trivializationAt T.E (TangentSpace T.I) p₀).linearMapAt ℝ (o.loop (t : FloerTime)) v := by
    intro t ht v
    have hsrc : o.loop (t : FloerTime) ∈ (trivializationAt T.E (TangentSpace T.I) p₀).baseSet := by
      rw [TangentBundle.trivializationAt_baseSet]; exact ht
    rw [Trivialization.linearMapAt_apply, if_pos hsrc]
    rfl
  -- At `t₀`, `F t₀ = 1`
  have hFt₀ : F t₀ = 1 := by
    ext a k
    dsimp only [F, Matrix.of_apply, e]
    have hL0 : (extChartAt T.I.tangent baseTB (γ k t₀)).2 =
        L₀ (A.frame (t₀ : FloerTime) (Pi.single k 1)) := by
      change (trivializationAt T.E (TangentSpace T.I) p₀ ⟨p₀, A.frame (t₀ : FloerTime) (Pi.single k 1)⟩).2 = _
      exact congrFun ((trivializationAt T.E (TangentSpace T.I) p₀).continuousLinearEquivAt_apply ℝ p₀ hp₀_base).symm _
    change (A.frame (t₀ : FloerTime)).symm (L₀.symm (extChartAt T.I.tangent baseTB (γ k t₀)).2) a = _
    rw [hL0, L₀.symm_apply_apply, (A.frame (t₀ : FloerTime)).symm_apply_apply, Matrix.one_apply]
    by_cases hak : a = k
    · subst hak; simp
    · simp [hak]
  -- On `U`, `F t * U_mat t = H t`
  let Umat : ℝ → Matrix (Fin A.n) (Fin A.n) ℝ := fun t =>
    Matrix.of fun a k =>
      ((A.frame (t : FloerTime)).symm
        ((path.J s₀).endo (o.loop (t : FloerTime)) (A.frame (t : FloerTime) (Pi.single k 1))) a)
  have hFU : ∀ t ∈ U, F t * Umat t = H t := by
    intro t ht
    ext a k
    rw [Matrix.mul_apply]
    dsimp only [F, H, Umat, Matrix.of_apply]
    have hvec : (path.J s₀).endo (o.loop (t : FloerTime)) (A.frame (t : FloerTime) (Pi.single k 1)) =
        ∑ r : Fin A.n, ((A.frame (t : FloerTime)).symm
          ((path.J s₀).endo (o.loop (t : FloerTime)) (A.frame (t : FloerTime) (Pi.single k 1))) r) •
            A.frame (t : FloerTime) (Pi.single r 1) := by
      set v := (A.frame (t : FloerTime)).symm
        ((path.J s₀).endo (o.loop (t : FloerTime)) (A.frame (t : FloerTime) (Pi.single k 1)))
      have hv : A.frame (t : FloerTime) v =
          (path.J s₀).endo (o.loop (t : FloerTime)) (A.frame (t : FloerTime) (Pi.single k 1)) :=
        (A.frame (t : FloerTime)).apply_symm_apply _
      rw [← hv]
      conv_lhs => rw [← Finset.univ_sum_single v]
      rw [map_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hs : Pi.single r (v r) = v r • (Pi.single r 1 : Fin A.n → ℝ) := by
        ext m; by_cases hmr : m = r
        · subst hmr; simp
        · simp [hmr]
      rw [hs, _root_.map_smul]
    conv_rhs => rw [hlin t ht, hvec, map_sum, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [_root_.map_smul, _root_.map_smul, Pi.smul_apply, smul_eq_mul, ← hlin t ht]
    ring
  have hcd_prod : ∀ (s : Finset (Fin A.n)) (g : Fin A.n → ℝ → ℝ),
      (∀ b ∈ s, ContDiffAt ℝ ∞ (g b) t₀) →
      ContDiffAt ℝ ∞ (fun t => ∏ b ∈ s, g b t) t₀ := by
    intro s g hg
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using contDiffAt_const
    | @insert b s hbs ih =>
      have heq : (fun t => ∏ c ∈ insert b s, g c t) = fun t => g b t * ∏ c ∈ s, g c t :=
        funext fun t => Finset.prod_insert hbs
      rw [heq]
      exact (hg b (Finset.mem_insert_self b s)).mul
        (ih fun c hc => hg c (Finset.mem_insert_of_mem hc))
  have hdet_cd : ContDiffAt ℝ ∞ (fun t => (F t).det) t₀ := by
    have hdet_eq : (fun t => (F t).det) = fun t =>
        ∑ π : Equiv.Perm (Fin A.n), (Equiv.Perm.sign π : ℝ) * ∏ a : Fin A.n, F t (π a) a := by
      funext t; rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun π _ => ?_
      rw [Units.smul_def, zsmul_eq_mul]
    rw [hdet_eq]
    refine ContDiffAt.sum fun π _ => contDiffAt_const.mul (hcd_prod Finset.univ _ fun a _ => hF_cd (π a) a)
  have hdet0 : (F t₀).det ≠ 0 := by rw [hFt₀, Matrix.det_one]; exact one_ne_zero
  have hadj_cd : ∀ a k, ContDiffAt ℝ ∞ (fun t => (F t).adjugate a k) t₀ := by
    intro a k
    have hadj_eq : (fun t => (F t).adjugate a k) = fun t =>
        ∑ π : Equiv.Perm (Fin A.n), (Equiv.Perm.sign π : ℝ) *
          ∏ b : Fin A.n, if π b = k then (if b = a then 1 else 0) else F t (π b) b := by
      funext t
      rw [Matrix.adjugate_apply, Matrix.det_apply]
      refine Finset.sum_congr rfl fun π _ => ?_
      rw [Units.smul_def, zsmul_eq_mul]
      congr 1
      refine Finset.prod_congr rfl fun b _ => ?_
      by_cases hbk : π b = k
      · simp only [hbk, ↓reduceIte, Matrix.updateRow_self, Pi.single_apply]
      · simp only [hbk, ↓reduceIte, Matrix.updateRow_ne hbk]
    rw [hadj_eq]
    refine ContDiffAt.sum fun π _ => contDiffAt_const.mul (hcd_prod Finset.univ _ fun b _ => ?_)
    by_cases hbk : π b = k
    · simp only [hbk, ↓reduceIte]; exact contDiffAt_const
    · simp only [hbk, ↓reduceIte]; exact hF_cd (π b) b
  have hinv_cd : ∀ a k, ContDiffAt ℝ ∞ (fun t => (F t)⁻¹ a k) t₀ := by
    intro a k
    have h1 : ContDiffAt ℝ ∞ (fun t => (F t).det⁻¹ * (F t).adjugate a k) t₀ :=
      (hdet_cd.inv hdet0).mul (hadj_cd a k)
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  have hprod_cd : ContDiffAt ℝ ∞ (fun t => -(1 / 2 : ℝ) * ((F t)⁻¹ * H t) i j) t₀ := by
    have h1 : ContDiffAt ℝ ∞ (fun t => ∑ r : Fin A.n, (F t)⁻¹ i r * H t r j) t₀ :=
      ContDiffAt.sum fun r _ => (hinv_cd i r).mul (hH_cd r j)
    exact contDiffAt_const.mul h1
  have hdet_open : {t : ℝ | (F t).det ≠ 0} ∈ 𝓝 t₀ :=
    hdet_cd.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds hdet0)
  refine hprod_cd.congr_of_eventuallyEq ?_
  filter_upwards [hU_open.mem_nhds ht₀U, hdet_open] with t htU htdet
  have hinvF : (F t)⁻¹ * F t = 1 := Matrix.nonsing_inv_mul (F t) (isUnit_iff_ne_zero.mpr htdet)
  have hUeq : (F t)⁻¹ * H t = Umat t := by
    rw [← hFU t htU, ← Matrix.mul_assoc, hinvF, Matrix.one_mul]
  rw [hUeq]
  rfl

end TubeJMatrix

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear

end

