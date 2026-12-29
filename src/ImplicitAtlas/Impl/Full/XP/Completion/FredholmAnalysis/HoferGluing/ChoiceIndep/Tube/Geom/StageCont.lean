import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Geom.TubeGeomMap
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Existence.Smooth.Gluing
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Topology.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Seminorm.Basic

/-!
# Continuity of the tube deformation stage curve `deformStage`

Proves that `τ ↦ deformStage P hm L hL τ` is continuous into
`(FloerStage T p r k δ _, FloerStage.standard T p r k δ _)`.
Because `H`, `J`, and the cylinder map outside `|s| ≤ 1` are constant in `τ`, the `h`, `j`, and
`tail` basic open preimages are trivial; the `core` preimages follow from affine `W^{k,2}`
dependence of `deformLogVec` in `τ` combined with `comp_enorm_tendsto`.
-/

noncomputable section

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Geom

open Filter Topology Set MeasureTheory Metric
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Existence.Smooth
  (enorm_le_sum_cover comp_enorm_tendsto)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Seminorm
  (word_smul)
open scoped Manifold ContDiff ENNReal

section SobolevHelpers

private theorem isChartSobolev_sub_2 {V : Set PlaneCoord} (hV : IsOpen V) {k : ℕ}
    {f g : PlaneCoord → ℝ} (hf : IsChartSobolev V k 2 f) (hg : IsChartSobolev V k 2 g) :
    IsChartSobolev V k 2 (fun z => f z - g z) := by
  obtain ⟨Gf, hGf⟩ := hf
  obtain ⟨Gg, hGg⟩ := hg
  exact ⟨fun ab z => Gf ab z - Gg ab z, fun ab hab =>
    ⟨Topo.word_sub hV _ _ _ _ _ (hGf ab hab).1 (hGg ab hab).1, (hGf ab hab).2.sub (hGg ab hab).2⟩⟩

private theorem enorm_add_le_2 {V : Set PlaneCoord} (hV : IsOpen V) {k : ℕ}
    {f g : PlaneCoord → ℝ} (hf : IsChartSobolev V k 2 f) (hg : IsChartSobolev V k 2 g) :
    chartSobolevENorm V k 2 (fun z => f z + g z) ≤
      chartSobolevENorm V k 2 f + chartSobolevENorm V k 2 g := by
  have hf_ne : chartSobolevENorm V k 2 f ≠ ⊤ :=
    FloerLinearization.Continuity.Norms.TgtPatch.enorm_ne hV hf
  have hg_ne : chartSobolevENorm V k 2 g ≠ ⊤ :=
    FloerLinearization.Continuity.Norms.TgtPatch.enorm_ne hV hg
  have hle_eps : ∀ ε : ℝ, 0 < ε →
      chartSobolevENorm V k 2 (fun z => f z + g z) ≤
        chartSobolevENorm V k 2 f + chartSobolevENorm V k 2 g + ENNReal.ofReal (2 * ε) := by
    intro ε hε
    set a : ℝ := (chartSobolevENorm V k 2 f).toReal + ε
    set b : ℝ := (chartSobolevENorm V k 2 g).toReal + ε
    have ha : 0 < a := by dsimp [a]; linarith [ENNReal.toReal_nonneg (a := chartSobolevENorm V k 2 f)]
    have hb : 0 < b := by dsimp [b]; linarith [ENNReal.toReal_nonneg (a := chartSobolevENorm V k 2 g)]
    have hpow_f_lt : chartSobolevNormPow V k 2 f < ENNReal.ofReal (a ^ 2) := by
      have h1 : chartSobolevENorm V k 2 f < ENNReal.ofReal a := by
        rw [← ENNReal.ofReal_toReal hf_ne]
        exact (ENNReal.ofReal_lt_ofReal_iff ha).2 (by dsimp [a]; linarith)
      have h2 := ENNReal.rpow_lt_rpow h1 (show (0 : ℝ) < 2 by norm_num)
      have h3 : (chartSobolevENorm V k 2 f) ^ (2 : ℝ) = chartSobolevNormPow V k 2 f := by
        unfold chartSobolevENorm
        rw [← ENNReal.rpow_mul]; norm_num
      rw [h3, ENNReal.ofReal_rpow_of_pos ha] at h2
      simpa only [Real.rpow_two] using h2
    have hpow_g_lt : chartSobolevNormPow V k 2 g < ENNReal.ofReal (b ^ 2) := by
      have h1 : chartSobolevENorm V k 2 g < ENNReal.ofReal b := by
        rw [← ENNReal.ofReal_toReal hg_ne]
        exact (ENNReal.ofReal_lt_ofReal_iff hb).2 (by dsimp [b]; linarith)
      have h2 := ENNReal.rpow_lt_rpow h1 (show (0 : ℝ) < 2 by norm_num)
      have h3 : (chartSobolevENorm V k 2 g) ^ (2 : ℝ) = chartSobolevNormPow V k 2 g := by
        unfold chartSobolevENorm
        rw [← ENNReal.rpow_mul]; norm_num
      rw [h3, ENNReal.ofReal_rpow_of_pos hb] at h2
      simpa only [Real.rpow_two] using h2
    obtain ⟨Gf, hGf, hJf⟩ : ∃ Gf, ∃ _ : HasChartWeakJet V k 2 f Gf, chartJetNormPow V k 2 Gf < ENNReal.ofReal (a ^ 2) := by
      simpa only [chartSobolevNormPow, iInf_lt_iff] using hpow_f_lt
    obtain ⟨Gg, hGg, hJg⟩ : ∃ Gg, ∃ _ : HasChartWeakJet V k 2 g Gg, chartJetNormPow V k 2 Gg < ENNReal.ofReal (b ^ 2) := by
      simpa only [chartSobolevNormPow, iInf_lt_iff] using hpow_g_lt
    have hjet : HasChartWeakJet V k 2 (fun z => f z + g z) (fun ab z => Gf ab z + Gg ab z) :=
      fun ab hab => ⟨Topo.word_add hV _ _ _ _ _ (hGf ab hab).1 (hGg ab hab).1,
        (hGf ab hab).2.add (hGg ab hab).2⟩
    set c₁ : ℝ := 1 + b / a
    set c₂ : ℝ := 1 + a / b
    have hc₁ : 0 < c₁ := by dsimp [c₁]; positivity
    have hc₂ : 0 < c₂ := by dsimp [c₂]; positivity
    have hpw : ∀ ab y, ENNReal.ofReal ((Gf ab y + Gg ab y) ^ 2) ≤
        ENNReal.ofReal c₁ * ENNReal.ofReal ((Gf ab y) ^ 2) +
        ENNReal.ofReal c₂ * ENNReal.ofReal ((Gg ab y) ^ 2) := fun ab y => by
      rw [← ENNReal.ofReal_mul hc₁.le, ← ENNReal.ofReal_mul hc₂.le,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsq : 0 ≤ (Real.sqrt (b / a) * Gf ab y - Real.sqrt (a / b) * Gg ab y) ^ 2 := sq_nonneg _
      have hmul : Real.sqrt (b / a) * Real.sqrt (a / b) = 1 := by
        rw [← Real.sqrt_mul (by positivity), div_mul_div_cancel₀ ha.ne', div_self hb.ne', Real.sqrt_one]
      have ha' := Real.sq_sqrt (show 0 ≤ b / a by positivity)
      have hb' := Real.sq_sqrt (show 0 ≤ a / b by positivity)
      have h1 : (Real.sqrt (b / a) * Gf ab y - Real.sqrt (a / b) * Gg ab y) ^ 2 =
          (b / a) * (Gf ab y) ^ 2 - 2 * Gf ab y * Gg ab y + (a / b) * (Gg ab y) ^ 2 := by
        calc (Real.sqrt (b / a) * Gf ab y - Real.sqrt (a / b) * Gg ab y) ^ 2
            = (Real.sqrt (b / a)) ^ 2 * (Gf ab y) ^ 2 -
              2 * (Real.sqrt (b / a) * Real.sqrt (a / b)) * Gf ab y * Gg ab y +
              (Real.sqrt (a / b)) ^ 2 * (Gg ab y) ^ 2 := by ring
          _ = (b / a) * (Gf ab y) ^ 2 - 2 * Gf ab y * Gg ab y + (a / b) * (Gg ab y) ^ 2 := by
              rw [ha', hb', hmul]; ring
      dsimp [c₁, c₂]; linarith
    have hpow_le : chartJetNormPow V k 2 (fun ab z => Gf ab z + Gg ab z) ≤ ENNReal.ofReal ((a + b) ^ 2) := by
      rw [Tube.jetPow_eq]
      have hsum : (∑ ab ∈ chartMultiIndices k, ∫⁻ y in V, ENNReal.ofReal ((Gf ab y + Gg ab y) ^ 2)) ≤
          ENNReal.ofReal c₁ * chartJetNormPow V k 2 Gf + ENNReal.ofReal c₂ * chartJetNormPow V k 2 Gg := by
        rw [Tube.jetPow_eq, Tube.jetPow_eq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun ab hab => ?_
        have hmf : AEMeasurable (fun y => ENNReal.ofReal c₁ * ENNReal.ofReal ((Gf ab y) ^ 2))
            (volume.restrict V) := by
          have heq : (fun y => ENNReal.ofReal c₁ * ENNReal.ofReal ((Gf ab y) ^ 2)) =
              fun y => ENNReal.ofReal (c₁ * (Gf ab y) ^ 2) := by
            funext y; exact (ENNReal.ofReal_mul hc₁.le).symm
          rw [heq]
          exact (((hGf ab hab).2.aestronglyMeasurable.pow 2).const_mul c₁).aemeasurable.ennreal_ofReal
        refine (lintegral_mono (hpw ab)).trans ?_
        rw [lintegral_add_left' hmf,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine hsum.trans ((add_le_add (mul_le_mul_left' hJf.le _) (mul_le_mul_left' hJg.le _)).trans_eq ?_)
      rw [← ENNReal.ofReal_mul hc₁.le, ← ENNReal.ofReal_mul hc₂.le,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; dsimp [c₁, c₂]; field_simp [ha.ne', hb.ne']; ring
    have hnn : 0 ≤ a + b := by positivity
    refine (Tube.enorm_le_jet hjet).trans ((ENNReal.rpow_le_rpow hpow_le (by norm_num)).trans_eq ?_)
    have hsq_half : (ENNReal.ofReal ((a + b) ^ 2)) ^ (1 / (2 : ℝ)) = ENNReal.ofReal (a + b) := by
      rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num), ← Real.rpow_two (a + b),
        ← Real.rpow_mul hnn]
      norm_num
    rw [hsq_half]
    have hab_eq : a + b = (chartSobolevENorm V k 2 f).toReal + (chartSobolevENorm V k 2 g).toReal + 2 * ε := by
      dsimp [a, b]; ring
    have hnn_sum : 0 ≤ (chartSobolevENorm V k 2 f).toReal + (chartSobolevENorm V k 2 g).toReal :=
      add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    rw [hab_eq, ENNReal.ofReal_add hnn_sum (by positivity),
      ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hf_ne, ENNReal.ofReal_toReal hg_ne]
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
  have hδr : 0 < (δ : ℝ) / 2 := half_pos (NNReal.coe_pos.2 hδ)
  refine (hle_eps ((δ : ℝ) / 2) hδr).trans ?_
  have h2 : 2 * ((δ : ℝ) / 2) = (δ : ℝ) := by ring
  rw [h2, ENNReal.ofReal_coe_nnreal]

private theorem chartSobolevENorm_eq_zero_of_eq_zeroOn {V : Set PlaneCoord} (hV : IsOpen V) {k : ℕ}
    {f : PlaneCoord → ℝ} (hf : ∀ y ∈ V, f y = 0) :
    chartSobolevENorm V k 2 f = 0 := by
  have hloc0 : LocallyIntegrableOn (fun _ : PlaneCoord => (0 : ℝ)) V volume :=
    (integrable_zero PlaneCoord ℝ volume).locallyIntegrable.locallyIntegrableOn V
  have h0_word : ∀ w : List PlaneCoord, chartWeakDerivWord V w (fun _ => (0 : ℝ)) (fun _ => (0 : ℝ)) := by
    intro w
    induction w with
    | nil => exact Filter.EventuallyEq.rfl
    | cons d rest ih =>
      refine ⟨fun _ => 0, ih, hloc0, hloc0, fun φ _ => ?_⟩
      simp only [zero_mul, integral_zero, neg_zero]
  have hjet : HasChartWeakJet V k 2 f (fun _ _ => 0) := fun ab _ =>
    ⟨(chartWeakDerivWord_congr _ _
      (by filter_upwards [ae_restrict_mem hV.measurableSet] with y hy; exact hf y hy) _).2
        (h0_word (chartDirectionWord ab)),
      Memℒp.zero⟩
  have hpow : chartJetNormPow V k 2 (fun _ _ => 0) = 0 := by
    rw [Tube.jetPow_eq]
    simp only [zero_pow (by norm_num : 2 ≠ 0), ENNReal.ofReal_zero, lintegral_zero,
      Finset.sum_const_zero]
  have hle := Tube.enorm_le_jet hjet
  rw [hpow, ENNReal.zero_rpow_of_pos (by norm_num)] at hle
  exact le_antisymm hle (zero_le _)

private theorem chartSobolevENorm_congr_on {V : Set PlaneCoord} (hV : IsOpen V) {k : ℕ}
    {f g : PlaneCoord → ℝ} (hfg : ∀ y ∈ V, f y = g y) :
    chartSobolevENorm V k 2 f = chartSobolevENorm V k 2 g := by
  unfold chartSobolevENorm chartSobolevNormPow
  congr 1
  refine iInf_congr fun G => ?_
  have hiff : HasChartWeakJet V k 2 f G ↔ HasChartWeakJet V k 2 g G := by
    constructor <;> intro h ab hab
    · refine ⟨(chartWeakDerivWord_congr _ _ ?_ _).1 (h ab hab).1, (h ab hab).2⟩
      filter_upwards [ae_restrict_mem hV.measurableSet] with y hy; exact hfg y hy
    · refine ⟨(chartWeakDerivWord_congr _ _ ?_ _).2 (h ab hab).1, (h ab hab).2⟩
      filter_upwards [ae_restrict_mem hV.measurableSet] with y hy; exact hfg y hy
  simp only [hiff]

private theorem enorm_const_mul_le_jet {U : Set PlaneCoord} {k : ℕ}
    {f : PlaneCoord → ℝ} {G : ℕ × ℕ → PlaneCoord → ℝ}
    (hG : HasChartWeakJet U k 2 f G) (c : ℝ) :
    chartSobolevENorm U k 2 (fun y => c * f y) ≤
      ENNReal.ofReal |c| * (chartJetNormPow U k 2 G) ^ (1 / 2 : ℝ) := by
  have hjet : HasChartWeakJet U k 2 (fun y => c * f y) (fun ab y => c * G ab y) := fun ab hab =>
    ⟨word_smul (chartDirectionWord ab) c (hG ab hab).1, (hG ab hab).2.const_mul c⟩
  have hpow : chartJetNormPow U k 2 (fun ab y => c * G ab y) =
      ENNReal.ofReal (c ^ 2) * chartJetNormPow U k 2 G := by
    rw [Tube.jetPow_eq, Tube.jetPow_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ab _ => ?_
    have hfun : (fun y => ENNReal.ofReal ((c * G ab y) ^ 2)) =
        fun y => ENNReal.ofReal (c ^ 2) * ENNReal.ofReal ((G ab y) ^ 2) := by
      funext y
      rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg c)]
    rw [hfun, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (Tube.enorm_le_jet hjet).trans_eq ?_
  rw [hpow, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  congr 1
  rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg c) (by norm_num), ← sq_abs c,
    ← Real.rpow_two |c|, ← Real.rpow_mul (abs_nonneg c)]
  norm_num

private theorem jetNormPow_ne_top_of_jet {U : Set PlaneCoord} {k : ℕ}
    {f : PlaneCoord → ℝ} {G : ℕ × ℕ → PlaneCoord → ℝ}
    (hG : HasChartWeakJet U k 2 f G) :
    (chartJetNormPow U k 2 G) ^ (1 / 2 : ℝ) ≠ ⊤ := by
  have hlt : chartJetNormPow U k 2 G < ⊤ := by
    rw [Tube.jetPow_eq]
    refine ENNReal.sum_lt_top.2 fun ab hab => ?_
    have hmem := (hG ab hab).2
    have hsn := hmem.2
    rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)] at hsn
    simp only [ENNReal.toReal_ofNat] at hsn
    have hpow_lt : (∫⁻ y in U, ‖G ab y‖ₑ ^ (2 : ℝ)) < ⊤ := by
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at hsn
      exact lt_irrefl ⊤ hsn
    have heq : (fun y => ENNReal.ofReal ((G ab y) ^ 2)) = fun y => ‖G ab y‖ₑ ^ (2 : ℝ) := by
      funext y
      rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
        Real.rpow_two, sq_abs]
    rwa [heq]
  exact ne_of_lt (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hlt.ne)

end SobolevHelpers

section StageContinuity

variable {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
  {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
  {A₁ A₂ : FloerTube q}

private theorem core_ball_tendsto
    (P : TubeDeformThreshold m₁ m₂ A₁ A₂) {L : ℝ} (hL : P.L₀ ≤ L)
    (x : T.M) {n : ℕ} (e : T.E ≃L[ℝ] (Fin n → ℝ))
    (τ₀ : unitInterval) {y₀ : PlaneCoord}
    (hy₀_src : (deformMap P L hL τ₀).outward true y₀ ∈ (extChartAt T.I x).source) :
    ∃ rad : ℝ, 0 < rad ∧ ∀ i : Fin n,
      Tendsto (fun τ : unitInterval =>
        chartSobolevENorm (ball y₀ rad) k 2
          (fun y => (deformMap P L hL τ).coord x e y i - (deformMap P L hL τ₀).coord x e y i))
        (𝓝 τ₀) (𝓝 0) := by
  by_cases h1 : 1 < |y₀ 1|
  · -- Outside `|y 1| ≤ 1`: `deformMap` is constant in `τ`, so the difference vanishes on a ball
    have hopen1 : IsOpen {y : PlaneCoord | 1 < |y 1|} :=
      isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous.abs
    obtain ⟨rad, hrad, hball⟩ := Metric.isOpen_iff.1 hopen1 y₀ h1
    refine ⟨rad, hrad, fun i => ?_⟩
    have hzero : ∀ τ : unitInterval,
        chartSobolevENorm (ball y₀ rad) k 2
          (fun y => (deformMap P L hL τ).coord x e y i - (deformMap P L hL τ₀).coord x e y i) = 0 := by
      intro τ
      refine chartSobolevENorm_eq_zero_of_eq_zeroOn isOpen_ball fun y hy => ?_
      have hy1 : 1 < |y 1| := hball hy
      simp only [FloerCylinderMap.coord, FloerCylinderMap.outward, ↓reduceIte]
      rw [deformMap_outside P hL τ _ hy1.le, deformMap_outside P hL τ₀ _ hy1.le, sub_self]
    simp_rw [hzero]
    exact tendsto_const_nhds
  · -- Neck region `|y₀ 1| ≤ 1`: use `comp_enorm_tendsto` on `deformLogVec`
    letI := T.σ.manifold
    letI := T.σ.finite
    have hk4 : 4 ≤ k := le_trans (by norm_num) m₁.stage.small.1
    have hmid : |y₀ 1| < 2 := lt_of_le_of_lt (not_lt.1 h1) (by norm_num)
    let W : Set (ℝ × (Fin A₁.n → ℝ)) :=
      {z | z.2 ∈ A₁.dom (z.1 : FloerTime) ∧ A₁.exp (z.1 : FloerTime) z.2 ∈ (extChartAt T.I x).source}
    have hW : IsOpen W :=
      A₁.smoothExp.continuousOn.isOpen_inter_preimage A₁.openDom (isOpen_extChartAt_source x)
    let Φ : ℝ × (Fin A₁.n → ℝ) → Fin n → ℝ :=
      fun z => e (extChartAt T.I x (A₁.exp (z.1 : FloerTime) z.2))
    have hΦ : ContDiffOn ℝ ∞ Φ W := by
      have h1' : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin A₁.n → ℝ)) T.I ∞
          (fun z : ℝ × (Fin A₁.n → ℝ) => A₁.exp (z.1 : FloerTime) z.2) W :=
        A₁.smoothExp.mono fun _ hz => hz.1
      have h2' : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin A₁.n → ℝ)) 𝓘(ℝ, T.E) ∞
          (fun z : ℝ × (Fin A₁.n → ℝ) => extChartAt T.I x (A₁.exp (z.1 : FloerTime) z.2)) W :=
        (contMDiffOn_extChartAt (I := T.I) (x := x)).comp h1'
          (fun _ hz => by simpa [extChartAt_source] using hz.2)
      exact e.contDiff.comp_contDiffOn (by
        have h3 := (contMDiffOn_iff.1 h2').2 (0, 0) 0
        simpa [extChartAt_prod, extChartAt_model_space_eq_id] using h3)
    let O : Set PlaneCoord := {y : PlaneCoord | |y 1| < 2}
    have hO : IsOpen O := isOpen_lt (EuclideanSpace.proj (1 : Fin 2)).continuous.abs continuous_const
    let u₁L := preglueMap P.P₁ L (P.le_P₁ hL)
    let u₂L := preglueMap P.P₂ L (P.le_P₂ hL)
    let F_log : unitInterval × PlaneCoord → ℝ × (Fin A₁.n → ℝ) :=
      fun p => (p.2 0, deformLogVec P L hL p.1 p.2)
    have hF_cont : ContinuousOn F_log (univ ×ˢ O) := by
      have hlog1 : ContinuousOn
          (fun p : unitInterval × PlaneCoord => A₁.log (p.2 0 : FloerTime) (u₁L.outward true p.2))
          (univ ×ˢ O) :=
        A₁.smoothLog.continuousOn.comp
          (((EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_snd).prod_mk
            ((Tube.outward_cont u₁L true).comp continuous_snd)).continuousOn
          fun p hp => (preglue₁_in_A₁ P hL (p.2 0 : FloerTime) hp.2).1
      have hlog2 : ContinuousOn
          (fun p : unitInterval × PlaneCoord => A₁.log (p.2 0 : FloerTime) (u₂L.outward true p.2))
          (univ ×ˢ O) :=
        A₁.smoothLog.continuousOn.comp
          (((EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_snd).prod_mk
            ((Tube.outward_cont u₂L true).comp continuous_snd)).continuousOn
          fun p hp => (preglue₂_in_A₁ P hL (p.2 0 : FloerTime) hp.2).2.1
      have hτ : Continuous (fun p : unitInterval × PlaneCoord => (p.1 : ℝ)) :=
        continuous_subtype_val.comp continuous_fst
      exact ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_snd).continuousOn.prod
        (((continuous_const.sub hτ).continuousOn.smul hlog1).add (hτ.continuousOn.smul hlog2))
    have hmemW0 : F_log (τ₀, y₀) ∈ W := by
      refine ⟨P.P₁.hρ_dom _ _ ((deformLogVec_norm_le P hL τ₀ (y₀ 0 : FloerTime) hmid).trans
        (by linarith [P.P₁.hρ_pos])), ?_⟩
      have heq : A₁.exp (y₀ 0 : FloerTime) (deformLogVec P L hL τ₀ y₀) =
          (deformMap P L hL τ₀).outward true y₀ :=
        (deformMapFun_eq_neck P hL τ₀ (y₀ 0 : FloerTime) hmid).symm
      rw [heq]
      exact hy₀_src
    have hpreW : IsOpen ((univ ×ˢ O) ∩ F_log ⁻¹' W) :=
      hF_cont.isOpen_inter_preimage (isOpen_univ.prod hO) hW
    obtain ⟨r₁, hr₁, hball⟩ := Metric.isOpen_iff.1 hpreW (τ₀, y₀) ⟨⟨mem_univ _, hmid⟩, hmemW0⟩
    let δτ : ℝ := r₁ / 2
    let U₁ : Set PlaneCoord := ball y₀ (3 * r₁ / 4)
    let U₀ : Set PlaneCoord := ball y₀ (r₁ / 2)
    let B₀ : Set PlaneCoord := ball y₀ (r₁ / 4)
    have hδτ : 0 < δτ := by positivity
    have hclU₁_O : closure U₁ ⊆ O := fun y hy => by
      rw [closure_ball y₀ (by positivity)] at hy
      have hdist : dist (τ₀, y) (τ₀, y₀) < r₁ := by
        rw [Prod.dist_eq, dist_self]
        exact max_lt hr₁ ((mem_closedBall.1 hy).trans_lt (by linarith))
      exact (hball (mem_ball.2 hdist)).1.2
    have hU₁c : IsCompact (closure U₁) := by
      rw [closure_ball y₀ (by positivity)]; exact isCompact_closedBall _ _
    have hU₀c : IsCompact (closure U₀) := by
      rw [closure_ball y₀ (by positivity)]; exact isCompact_closedBall _ _
    have hU₀U₁ : IsChartRelCompact U₀ U₁ :=
      ⟨hU₀c, fun y hy => by
        rw [closure_ball y₀ (by positivity)] at hy
        exact mem_ball.2 ((mem_closedBall.1 hy).trans_lt (by linarith))⟩
    have hBU : IsChartRelCompact B₀ U₀ :=
      ⟨by rw [closure_ball y₀ (by positivity)]; exact isCompact_closedBall _ _,
        fun y hy => by
          rw [closure_ball y₀ (by positivity)] at hy
          exact mem_ball.2 ((mem_closedBall.1 hy).trans_lt (by linarith))⟩
    have hprod_sub : closedBall τ₀ δτ ×ˢ closure U₀ ⊆ (univ ×ˢ O) ∩ F_log ⁻¹' W := by
      rintro ⟨τ, y⟩ ⟨hτ, hy⟩
      rw [closure_ball y₀ (by positivity)] at hy
      have hdist : dist (τ, y) (τ₀, y₀) < r₁ := by
        rw [Prod.dist_eq]
        exact max_lt ((mem_closedBall.1 hτ).trans_lt (by dsimp [δτ]; linarith))
          ((mem_closedBall.1 hy).trans_lt (by linarith))
      exact hball (mem_ball.2 hdist)
    let K : Set (ℝ × (Fin A₁.n → ℝ)) := F_log '' (closedBall τ₀ δτ ×ˢ closure U₀)
    have hK_comp : IsCompact K :=
      ((isCompact_closedBall τ₀ δτ).prod hU₀c).image_of_continuousOn
        (hF_cont.mono fun p hp => (hprod_sub hp).1)
    have hKW : K ⊆ W := by
      rintro _ ⟨p, hp, rfl⟩
      exact (hprod_sub hp).2
    obtain ⟨hlog1_sob, hlog2_sob⟩ := isChartSobolevVec_endpoint_logs P hL
      isOpen_ball hU₁c isOpen_ball hU₀U₁ hclU₁_O
    have hv₀_sob : ∀ j, IsChartSobolev U₀ k 2 (fun y => deformLogVec P L hL τ₀ y j) := fun j =>
      isChartSobolev_add_2 isOpen_ball
        (isChartSobolevVec_smul_smooth isOpen_ball hU₀c contDiff_const hlog1_sob j)
        (isChartSobolevVec_smul_smooth isOpen_ball hU₀c contDiff_const hlog2_sob j)
    have hdiff_sob : ∀ j, IsChartSobolev U₀ k 2
        (fun y => A₁.log (y 0 : FloerTime) (u₂L.outward true y) j -
          A₁.log (y 0 : FloerTime) (u₁L.outward true y) j) := fun j =>
      isChartSobolev_sub_2 isOpen_ball (hlog2_sob j) (hlog1_sob j)
    choose Gdiff hGdiff using hdiff_sob
    let Csum : ℝ≥0∞ := ∑ j : Fin A₁.n, (chartJetNormPow U₀ k 2 (Gdiff j)) ^ (1 / 2 : ℝ)
    have hCsum_ne : Csum ≠ ⊤ :=
      ENNReal.sum_ne_top.2 fun j _ => jetNormPow_ne_top_of_jet (hGdiff j)
    have hv_cont : ∀ τ : unitInterval, ContinuousOn (deformLogVec P L hL τ) U₀ := fun τ => by
      have h1' : ContinuousOn (fun y : PlaneCoord => F_log (τ, y)) U₀ :=
        hF_cont.comp (continuous_const.prod_mk continuous_id).continuousOn
          fun y hy => ⟨mem_univ _, hclU₁_O (subset_closure (hU₀U₁.2 (subset_closure hy)))⟩
      exact continuous_snd.comp_continuousOn h1'
    refine ⟨r₁ / 4, by positivity, fun i => ?_⟩
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    let εr : ℝ := if ε = ⊤ then 1 else ε.toReal
    have hεr_pos : 0 < εr := by
      dsimp [εr]
      split_ifs with htop
      · exact zero_lt_one
      · exact ENNReal.toReal_pos hε.ne' htop
    have hεr_le : ENNReal.ofReal εr ≤ ε := by
      dsimp [εr]
      split_ifs with htop
      · rw [htop]; exact le_top
      · rw [ENNReal.ofReal_toReal htop]
    obtain ⟨η, hη, hcomp⟩ := comp_enorm_tendsto hk4 isOpen_ball hU₀c isOpen_ball hBU
      hW hK_comp hKW Φ hΦ (deformLogVec P L hL τ₀) (hv_cont τ₀)
      (fun y hy => ⟨(τ₀, y), ⟨mem_closedBall_self hδτ.le, subset_closure hy⟩, rfl⟩)
      hv₀_sob hεr_pos
    let rτ : ℝ := min δτ (η / (Csum.toReal + 1))
    have hrτ : 0 < rτ := lt_min hδτ (div_pos hη (by linarith [ENNReal.toReal_nonneg (a := Csum)]))
    filter_upwards [Metric.ball_mem_nhds τ₀ hrτ] with τ hτ
    have hdist_lt : |(τ : ℝ) - (τ₀ : ℝ)| < rτ := by
      simpa [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] using hτ
    have hτ_cb : τ ∈ closedBall τ₀ δτ := by
      rw [mem_closedBall, Subtype.dist_eq, Real.dist_eq]
      exact (hdist_lt.trans_le (min_le_left _ _)).le
    have hclose : (∑ j : Fin A₁.n,
        chartSobolevENorm U₀ k 2 (fun y => deformLogVec P L hL τ y j - deformLogVec P L hL τ₀ y j)) ≤
        ENNReal.ofReal η := by
      have hterm : ∀ j : Fin A₁.n,
          chartSobolevENorm U₀ k 2 (fun y => deformLogVec P L hL τ y j - deformLogVec P L hL τ₀ y j) ≤
            ENNReal.ofReal |(τ : ℝ) - (τ₀ : ℝ)| * (chartJetNormPow U₀ k 2 (Gdiff j)) ^ (1 / 2 : ℝ) := by
        intro j
        have heq : (fun y => deformLogVec P L hL τ y j - deformLogVec P L hL τ₀ y j) =
            fun y => ((τ : ℝ) - (τ₀ : ℝ)) *
              (A₁.log (y 0 : FloerTime) (u₂L.outward true y) j -
                A₁.log (y 0 : FloerTime) (u₁L.outward true y) j) := by
          funext y
          simp only [deformLogVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
        rw [heq]
        exact enorm_const_mul_le_jet (hGdiff j) ((τ : ℝ) - (τ₀ : ℝ))
      calc (∑ j : Fin A₁.n,
              chartSobolevENorm U₀ k 2
                (fun y => deformLogVec P L hL τ y j - deformLogVec P L hL τ₀ y j))
          ≤ ∑ j : Fin A₁.n,
              ENNReal.ofReal |(τ : ℝ) - (τ₀ : ℝ)| * (chartJetNormPow U₀ k 2 (Gdiff j)) ^ (1 / 2 : ℝ) :=
            Finset.sum_le_sum fun j _ => hterm j
        _ = ENNReal.ofReal |(τ : ℝ) - (τ₀ : ℝ)| * Csum := (Finset.mul_sum _ _ _).symm
        _ ≤ ENNReal.ofReal (η / (Csum.toReal + 1)) * ENNReal.ofReal (Csum.toReal + 1) := by
            refine mul_le_mul' (ENNReal.ofReal_le_ofReal (hdist_lt.trans_le (min_le_right _ _)).le) ?_
            exact (ENNReal.ofReal_toReal hCsum_ne).symm.trans_le
              (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one))
        _ = ENNReal.ofReal ((η / (Csum.toReal + 1)) * (Csum.toReal + 1)) :=
            (ENNReal.ofReal_mul (div_nonneg hη.le (by linarith [ENNReal.toReal_nonneg (a := Csum)]))).symm
        _ = ENNReal.ofReal η := by
            congr 1
            have hne : Csum.toReal + 1 ≠ 0 := by linarith [ENNReal.toReal_nonneg (a := Csum)]
            field_simp [hne]
    have hbd := (hcomp (deformLogVec P L hL τ) (hv_cont τ)
      (fun y hy => ⟨(τ, y), ⟨hτ_cb, subset_closure hy⟩, rfl⟩) hclose).2
    have hcongr : chartSobolevENorm B₀ k 2
        (fun y => (deformMap P L hL τ).coord x e y i - (deformMap P L hL τ₀).coord x e y i) =
        chartSobolevENorm B₀ k 2
          (fun y => Φ (y 0, deformLogVec P L hL τ y) i - Φ (y 0, deformLogVec P L hL τ₀ y) i) := by
      refine chartSobolevENorm_congr_on isOpen_ball fun y hy => ?_
      have hyO : |y 1| < 2 :=
        hclU₁_O (subset_closure (hU₀U₁.2 (subset_closure (hBU.2 (subset_closure hy)))))
      simp only [FloerCylinderMap.coord, Φ]
      have h1' : (deformMap P L hL τ).outward true y =
          A₁.exp (y 0 : FloerTime) (deformLogVec P L hL τ y) :=
        deformMapFun_eq_neck P hL τ (y 0 : FloerTime) hyO
      have h2' : (deformMap P L hL τ₀).outward true y =
          A₁.exp (y 0 : FloerTime) (deformLogVec P L hL τ₀ y) :=
        deformMapFun_eq_neck P hL τ₀ (y 0 : FloerTime) hyO
      rw [h1', h2']
    rw [hcongr]
    have hle_sum : chartSobolevENorm B₀ k 2
        (fun y => Φ (y 0, deformLogVec P L hL τ y) i - Φ (y 0, deformLogVec P L hL τ₀ y) i) ≤
        ∑ j : Fin n, chartSobolevENorm B₀ k 2
          (fun y => Φ (y 0, deformLogVec P L hL τ y) j - Φ (y 0, deformLogVec P L hL τ₀ y) j) :=
      Finset.single_le_sum
        (f := fun j : Fin n => chartSobolevENorm B₀ k 2
          (fun y => Φ (y 0, deformLogVec P L hL τ y) j - Φ (y 0, deformLogVec P L hL τ₀ y) j))
        (fun _ _ => zero_le _) (Finset.mem_univ i)
    exact (hle_sum.trans hbd.le).trans hεr_le

private theorem isOpen_preimage_core
    (P : TubeDeformThreshold m₁ m₂ A₁ A₂)
    {L : ℝ} (hL : P.L₀ ≤ L)
    (a : FloerCylinderMap T p r) (ha : a.weighted k δ) (x : T.M)
    (V : Set PlaneCoord) (hV : IsOpen V) (hVc : IsCompact (closure V)) (haV : a.inPatch x V)
    (n : ℕ) (e : T.E ≃L[ℝ] (Fin n → ℝ)) (ε : ℝ) (_hε : 0 < ε) :
    IsOpen {τ : unitInterval | (deformMap P L hL τ).inPatch x V ∧
      ∀ i, chartSobolevENorm V k 2
        (fun y => (deformMap P L hL τ).coord x e y i - a.coord x e y i) < ENNReal.ofReal ε} := by
  rw [isOpen_iff_mem_nhds]
  intro τ₀ ⟨hpatch₀, hnorm₀⟩
  have hev_patch : ∀ᶠ τ : unitInterval in 𝓝 τ₀, (deformMap P L hL τ).inPatch x V := by
    refine hVc.eventually_forall_of_forall_eventually fun y hy => ?_
    exact ((isOpen_extChartAt_source x).preimage (continuous_deformMap_outward_joint P hL)).mem_nhds
      (hpatch₀ hy)
  have hball_ex : ∀ y ∈ closure V, ∃ rad : ℝ, 0 < rad ∧ ∀ i : Fin n,
      Tendsto (fun τ : unitInterval =>
        chartSobolevENorm (ball y rad) k 2
          (fun z => (deformMap P L hL τ).coord x e z i - (deformMap P L hL τ₀).coord x e z i))
        (𝓝 τ₀) (𝓝 0) :=
    fun y hy => core_ball_tendsto P hL x e τ₀ (hpatch₀ hy)
  choose rad hrad hrad_tend using hball_ex
  have hcov : closure V ⊆ ⋃ y : closure V, ball y.1 (rad y.1 y.2) := fun y hy =>
    Set.mem_iUnion.2 ⟨⟨y, hy⟩, mem_ball_self (hrad y hy)⟩
  obtain ⟨s, hs⟩ := hVc.elim_finite_subcover (fun y : closure V => ball y.1 (rad y.1 y.2))
    (fun _ => isOpen_ball) hcov
  have hV_cov : V ⊆ ⋃ j ∈ s, ball j.1 (rad j.1 j.2) := subset_closure.trans hs
  letI : Fintype s := Finset.fintypeCoeSort s
  have hV_cov' : V ⊆ ⋃ j : s, ball j.1.1 (rad j.1.1 j.1.2) := by
    intro y hy
    obtain ⟨j, hj, hmem⟩ := Set.mem_iUnion₂.1 (hV_cov hy)
    exact Set.mem_iUnion.2 ⟨⟨j, hj⟩, hmem⟩
  have hdiff_tend : ∀ i : Fin n,
      Tendsto (fun τ : unitInterval =>
        chartSobolevENorm V k 2
          (fun z => (deformMap P L hL τ).coord x e z i - (deformMap P L hL τ₀).coord x e z i))
        (𝓝 τ₀) (𝓝 0) := by
    intro i
    have hsum_tend : Tendsto (fun τ : unitInterval =>
        ((chartMultiIndices k).card : ℝ≥0∞) *
          ∑ j : s, chartSobolevENorm (ball j.1.1 (rad j.1.1 j.1.2)) k 2
            (fun z => (deformMap P L hL τ).coord x e z i - (deformMap P L hL τ₀).coord x e z i))
        (𝓝 τ₀) (𝓝 0) := by
      have h1 : Tendsto (fun τ : unitInterval =>
          ∑ j : s, chartSobolevENorm (ball j.1.1 (rad j.1.1 j.1.2)) k 2
            (fun z => (deformMap P L hL τ).coord x e z i - (deformMap P L hL τ₀).coord x e z i))
          (𝓝 τ₀) (𝓝 0) := by
        simpa only [Finset.sum_const_zero] using
          tendsto_finset_sum Finset.univ fun (j : s) _ => hrad_tend j.1.1 j.1.2 i
      simpa only [mul_zero] using (ENNReal.Tendsto.const_mul h1 (Or.inr (ENNReal.natCast_ne_top _)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_tend
      (Eventually.of_forall fun _ => zero_le _) ?_
    filter_upwards [hev_patch] with τ hτp
    have hsobτ := (deformMap_weighted P hL τ).1 x V hV hVc hτp n e i
    have hsob0 := (deformMap_weighted P hL τ₀).1 x V hV hVc hpatch₀ n e i
    exact enorm_le_sum_cover hV (fun _ => isOpen_ball) hV_cov' (isChartSobolev_sub_2 hV hsobτ hsob0)
  have hev_all : ∀ᶠ τ : unitInterval in 𝓝 τ₀,
      ∀ i : Fin n, chartSobolevENorm V k 2
        (fun z => (deformMap P L hL τ).coord x e z i - a.coord x e z i) < ENNReal.ofReal ε := by
    rw [Filter.eventually_all]
    intro i
    have hgap_pos : 0 < ENNReal.ofReal ε - chartSobolevENorm V k 2
        (fun z => (deformMap P L hL τ₀).coord x e z i - a.coord x e z i) :=
      tsub_pos_of_lt (hnorm₀ i)
    have hev_i := (hdiff_tend i).eventually (isOpen_Iio.mem_nhds hgap_pos)
    filter_upwards [hev_patch, hev_i] with τ hτp hτi
    have hsobτ := (deformMap_weighted P hL τ).1 x V hV hVc hτp n e i
    have hsob0 := (deformMap_weighted P hL τ₀).1 x V hV hVc hpatch₀ n e i
    have hsoba := ha.1 x V hV hVc haV n e i
    have htri := enorm_add_le_2 hV (isChartSobolev_sub_2 hV hsobτ hsob0)
      (isChartSobolev_sub_2 hV hsob0 hsoba)
    have heq_f : (fun z => ((deformMap P L hL τ).coord x e z i - (deformMap P L hL τ₀).coord x e z i) +
        ((deformMap P L hL τ₀).coord x e z i - a.coord x e z i)) =
        fun z => (deformMap P L hL τ).coord x e z i - a.coord x e z i := by
      funext z; ring
    rw [heq_f] at htri
    exact lt_of_le_of_lt htri (lt_tsub_iff_right.1 hτi)
  filter_upwards [hev_patch, hev_all] with τ hτp hτa
  exact ⟨hτp, hτa⟩

private theorem isOpen_preimage_tail
    (P : TubeDeformThreshold m₁ m₂ A₁ A₂) {L : ℝ} (hL : P.L₀ ≤ L)
    (a : FloerCylinderMap T p r) (b : Bool) (B : FloerTube (floerOrbitAt p r b))
    {N : ℝ} (hN : 1 ≤ N) (ε : ℝ) :
    IsOpen {τ : unitInterval | (deformMap P L hL τ).inTube b B N ∧
      FloerTailBound k δ N (fun y => (deformMap P L hL τ).logAt b B y - a.logAt b B y)
        (ENNReal.ofReal (ε ^ 2))} := by
  let u₁L := preglueMap P.P₁ L (P.le_P₁ hL)
  have heq_pred : ∀ τ : unitInterval,
      ((deformMap P L hL τ).inTube b B N ∧
        FloerTailBound k δ N (fun y => (deformMap P L hL τ).logAt b B y - a.logAt b B y)
          (ENNReal.ofReal (ε ^ 2))) ↔
      (u₁L.inTube b B N ∧
        FloerTailBound k δ N (fun y => u₁L.logAt b B y - a.logAt b B y)
          (ENNReal.ofReal (ε ^ 2))) := by
    intro τ
    have hin_iff : (deformMap P L hL τ).inTube b B N ↔ u₁L.inTube b B N := by
      constructor <;> intro h y hy
      · have hy1 : 1 ≤ |if b then y 1 else -(y 1)| := by
          have h1 : 1 ≤ y 1 := hN.trans hy
          cases b <;> simp [abs_of_nonneg (by linarith : 0 ≤ y 1), h1]
        have heq : (deformMap P L hL τ).outward b y = u₁L.outward b y :=
          deformMap_outside P hL τ (y 0 : FloerTime) hy1
        change u₁L.outward b y ∈ B.image (y 0 : FloerTime)
        rw [← heq]
        exact h y hy
      · have hy1 : 1 ≤ |if b then y 1 else -(y 1)| := by
          have h1 : 1 ≤ y 1 := hN.trans hy
          cases b <;> simp [abs_of_nonneg (by linarith : 0 ≤ y 1), h1]
        have heq : (deformMap P L hL τ).outward b y = u₁L.outward b y :=
          deformMap_outside P hL τ (y 0 : FloerTime) hy1
        change (deformMap P L hL τ).outward b y ∈ B.image (y 0 : FloerTime)
        rw [heq]
        exact h y hy
    have htail_iff :
        FloerTailBound k δ N (fun y => (deformMap P L hL τ).logAt b B y - a.logAt b B y)
          (ENNReal.ofReal (ε ^ 2)) ↔
        FloerTailBound k δ N (fun y => u₁L.logAt b B y - a.logAt b B y)
          (ENNReal.ofReal (ε ^ 2)) := by
      have hae : ∀ j : Fin B.n,
          (fun y => ((deformMap P L hL τ).logAt b B y - a.logAt b B y) j) =ᵐ[volume.restrict (endStrip N)]
          (fun y => (u₁L.logAt b B y - a.logAt b B y) j) := fun j => by
        filter_upwards [ae_restrict_mem
          (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).measurableSet] with y hy
        have hy1 : 1 ≤ |if b then y 1 else -(y 1)| := by
          have h1 : 1 ≤ y 1 := hN.trans (show N < y 1 from hy).le
          cases b <;> simp [abs_of_nonneg (by linarith : 0 ≤ y 1), h1]
        simp only [Pi.sub_apply, FloerCylinderMap.logAt, FloerCylinderMap.outward]
        rw [deformMap_outside P hL τ (y 0 : FloerTime) hy1]
      constructor <;> rintro ⟨G, hG, hlt⟩ <;> refine ⟨G, fun j ab hab => ?_, hlt⟩
      · exact ⟨(chartWeakDerivWord_congr _ _ (hae j) _).1 (hG j ab hab).1, (hG j ab hab).2⟩
      · exact ⟨(chartWeakDerivWord_congr _ _ (hae j) _).2 (hG j ab hab).1, (hG j ab hab).2⟩
    exact and_congr hin_iff htail_iff
  simp_rw [heq_pred]
  rcases Classical.em (u₁L.inTube b B N ∧
      FloerTailBound k δ N (fun y => u₁L.logAt b B y - a.logAt b B y)
        (ENNReal.ofReal (ε ^ 2))) with h | h
  · convert isOpen_univ; ext _; exact iff_true_intro h
  · convert isOpen_empty; ext _; exact iff_false_intro h

/-- The tube deformation curve `τ ↦ deformStage P hm L hL τ` is continuous into
`(FloerStage T p r k δ _, FloerStage.standard T p r k δ _)`. -/
theorem continuous_deformStage
    (P : TubeDeformThreshold m₁ m₂ A₁ A₂) (hm : m₁.stage.path.matches m₂.stage.path)
    {L : ℝ} (hL : P.L₀ ≤ L) :
    @Continuous unitInterval (FloerStage T p r k δ (Nat.ceil L + max m₁.R m₂.R))
      inferInstance (FloerStage.standard T p r k δ (Nat.ceil L + max m₁.R m₂.R))
      (deformStage P hm L hL) := by
  obtain ⟨Bp, Np, _hNp, _hp_end⟩ := m₁.stage.weighted.2 true
  obtain ⟨Br, Nr, _hNr, _hr_end⟩ := m₂.stage.weighted.2 false
  let B_ends : ∀ b : Bool, FloerTube (floerOrbitAt p r b) := fun b =>
    match b with
    | true => Bp
    | false => Br
  set cut : ℝ := max (max Np Nr) 0 + max L 0 + 3
  have hcut_nn : 0 ≤ cut := by
    dsimp [cut]
    linarith [le_max_right (max Np Nr) 0, le_max_right L 0]
  have hcut_ge1 : 1 ≤ cut := by
    dsimp [cut]
    linarith [le_max_right (max Np Nr) 0, le_max_right L 0]
  have htop_eq := (floerTopologyAnalysis T p r k δ).2 (Nat.ceil L + max m₁.R m₂.R)
    B_ends cut hcut_nn
  rw [← htop_eq, FloerStage.topology, continuous_induced_rng, continuous_generateFrom_iff]
  rintro _ hb
  cases hb with
  | h a x j K _ _ ε _ =>
    rcases Classical.em (∀ y ∈ K,
        ‖iteratedFDeriv ℝ j ((deformStage P hm L hL 0).path.hCoord x) y -
          iteratedFDeriv ℝ j (a.hCoord x) y‖ < ε) with hp | hp
    · convert isOpen_univ; ext _; exact iff_true_intro hp
    · convert isOpen_empty; ext _; exact iff_false_intro hp
  | j a x v j K _ _ ε _ =>
    rcases Classical.em (∀ y ∈ K,
        ‖iteratedFDeriv ℝ j ((deformStage P hm L hL 0).path.jCoord x v) y -
          iteratedFDeriv ℝ j (a.jCoord x v) y‖ < ε) with hp | hp
    · convert isOpen_univ; ext _; exact iff_true_intro hp
    · convert isOpen_empty; ext _; exact iff_false_intro hp
  | core a ha x V hV hVc haV n e ε hε =>
    exact isOpen_preimage_core P hL a ha x V hV hVc haV n e ε hε
  | tail a _ b B _ N hN _ ε _ =>
    exact isOpen_preimage_tail P hL a b B (hcut_ge1.trans hN) ε

end StageContinuity

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Geom

end
