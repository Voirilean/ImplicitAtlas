import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Lifting.Chart
import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.KernelRange.Probes
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Representative.Basic
import ImplicitAtlas.Impl.Full.EL.SobolevChartEmbedding.InteriorEstimate

/-! Pardon, arXiv:1309.2370v6, B.4 and B.1.6: a `W^{k,2}` function on a half infinite end has a
periodic `C¹` representative which is bounded away from the start of the end. -/

noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Lifting

open ImplicitAtlas.Full.EL MeasureTheory Set Metric Filter
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded
  (exponentTwo redPeriod ae_eq_redPeriod memLp_of_lintegral_sq)
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op
  (IsWordJet jet_aesm ae_translate)
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.KernelRange
  (end_local word_restrict abs_coord_le)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Regularity (norm_eq_jet)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Representative
  (representativeEmbedding)
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.InteriorEstimate (interiorChartEstimate)
open scoped ENNReal Topology ContDiff

variable {dir : EndDirection} {N : ℝ}

theorem strip_shift (x : PlaneCoord) (c : ℝ) :
    x + c • planeDir 0 ∈ (dir.region N).strip ↔ x ∈ (dir.region N).strip := by
  rw [mem_strip_iff, mem_strip_iff, (dir.region N).distance_add_period]

/-- Integrals over a part of four periods of the strip are controlled by one period. -/
theorem lintegral_box_le {h : PlaneCoord → ℝ≥0∞}
    (hh : ∀ᵐ y ∂volume.restrict (dir.region N).strip, h (redPeriod y) = h y)
    {A : Set PlaneCoord} (hA : A ⊆ (dir.region N).strip) (hb : ∀ y ∈ A, -2 ≤ y 0 ∧ y 0 < 2) :
    ∫⁻ y in A, h y ≤ 4 * ∫⁻ y in (dir.region N).period, h y := by
  set T : ℤ → Set PlaneCoord := fun n => (dir.region N).strip ∩ {y | ⌊y 0⌋ = n} with hT
  have h0 : Measurable fun y : PlaneCoord => y 0 := (continuous_apply 0).measurable
  have hTm : ∀ n, MeasurableSet (T n) := fun n =>
    (dir.region N).isOpen_strip.measurableSet.inter
      ((Int.measurable_floor.comp h0) (measurableSet_singleton n))
  have hcover : A ⊆ ⋃ n ∈ Finset.Icc (-2 : ℤ) 1, T n := by
    intro y hy
    refine mem_iUnion₂.2 ⟨⌊y 0⌋, ?_, hA hy, rfl⟩
    rw [Finset.mem_Icc]
    obtain ⟨h1, h2⟩ := hb y hy
    constructor
    · exact Int.le_floor.2 (by exact_mod_cast h1)
    · have : ⌊y 0⌋ < 2 := Int.floor_lt.2 (by exact_mod_cast h2)
      omega
  have hslab : ∀ n : ℤ, ∫⁻ y in T n, h (redPeriod y) ≤ ∫⁻ y in (dir.region N).period, h y := by
    intro n
    have e : ∫⁻ y in T n, h (redPeriod y) = ∫⁻ x in T 0, h x := by
      rw [← lintegral_indicator (hTm n), ← lintegral_indicator (hTm 0),
        ← lintegral_add_right_eq_self ((T n).indicator fun y => h (redPeriod y))
          ((n : ℝ) • planeDir 0)]
      refine lintegral_congr fun x => ?_
      have h1 : (x + (n : ℝ) • planeDir 0 : PlaneCoord) 0 = x 0 + n := by simp [planeDir]
      have hmem : x + (n : ℝ) • planeDir 0 ∈ T n ↔ x ∈ T 0 := by
        simp only [hT, mem_inter_iff, mem_setOf_eq, h1, Int.floor_add_int, strip_shift]
        constructor <;> rintro ⟨a, b⟩ <;> exact ⟨a, by omega⟩
      by_cases hx : x ∈ T 0
      · rw [indicator_of_mem (hmem.2 hx), indicator_of_mem hx]
        congr 1
        have h2 : ⌊x 0⌋ = 0 := hx.2
        rw [redPeriod, h1, Int.floor_add_int, h2, zero_add, add_sub_cancel_right]
      · rw [indicator_of_not_mem (mt hmem.1 hx), indicator_of_not_mem hx]
    rw [e]
    refine lintegral_mono_set fun x hx => ?_
    have h2 : ⌊x 0⌋ = 0 := hx.2
    rw [Int.floor_eq_iff] at h2
    have h3 := (mem_strip_iff dir N x).1 hx.1
    refine ⟨by simpa using h2.1, by simpa using h2.2, ?_⟩
    cases dir
    · simp only [EndDirection.region, CylinderRegion.distance] at h3 ⊢
      linarith
    · simp only [EndDirection.region, CylinderRegion.distance] at h3 ⊢
      linarith
  have hd : Set.PairwiseDisjoint (↑(Finset.Icc (-2 : ℤ) 1)) T := fun a _ b _ hab =>
    Set.disjoint_left.2 fun y h1 h2 => hab (h1.2.symm.trans h2.2)
  calc ∫⁻ y in A, h y = ∫⁻ y in A, h (redPeriod y) :=
        lintegral_congr_ae ((ae_restrict_of_ae_restrict_of_subset hA hh).mono fun y hy => hy.symm)
    _ ≤ ∫⁻ y in ⋃ n ∈ Finset.Icc (-2 : ℤ) 1, T n, h (redPeriod y) := lintegral_mono_set hcover
    _ = ∑ n ∈ Finset.Icc (-2 : ℤ) 1, ∫⁻ y in T n, h (redPeriod y) :=
        lintegral_biUnion_finset hd (fun n _ => hTm n) _
    _ ≤ ∑ _n ∈ Finset.Icc (-2 : ℤ) 1, ∫⁻ y in (dir.region N).period, h y :=
        Finset.sum_le_sum fun n _ => hslab n
    _ = 4 * ∫⁻ y in (dir.region N).period, h y := by
        rw [Finset.sum_const, show (Finset.Icc (-2 : ℤ) 1).card = 4 by decide, nsmul_eq_mul]
        norm_num

/-! ### Translation of weak derivatives between open sets -/

theorem setIntegral_shift {U V : Set PlaneCoord} (c : PlaneCoord)
    (h : ∀ x, x + c ∈ V ↔ x ∈ U) (F : PlaneCoord → ℝ) :
    ∫ x in U, F (x + c) = ∫ y in V, F y := by
  have e : (fun x : PlaneCoord => x + c) ⁻¹' V = U := Set.ext h
  rw [← e]
  exact (measurePreserving_add_right (volume : Measure PlaneCoord) c).setIntegral_preimage_emb
    (MeasurableEquiv.addRight c).measurableEmbedding F V

theorem weakDeriv_shift {U V : Set PlaneCoord} (hU : IsOpen U) (c : PlaneCoord)
    (h : ∀ x, x + c ∈ V ↔ x ∈ U) {v : PlaneCoord} {f g : PlaneCoord → ℝ}
    (hfg : chartWeakDeriv V v f g) :
    chartWeakDeriv U v (fun x => f (x + c)) (fun x => g (x + c)) := by
  have hloc : ∀ w : PlaneCoord → ℝ, LocallyIntegrableOn w V volume →
      LocallyIntegrableOn (fun x => w (x + c)) U volume := fun w hw =>
    (locallyIntegrableOn_iff hU.isLocallyClosed).2 fun K hK hKc => by
      have hKc' : IsCompact ((fun x => x + c) '' K) := hKc.image (continuous_add_right c)
      have hsub : (fun x => x + c) '' K ⊆ V := by
        rintro _ ⟨x, hx, rfl⟩
        exact (h x).2 (hK hx)
      have hi := hw.integrableOn_compact_subset hsub hKc'
      have hp : (fun x : PlaneCoord => x + c) ⁻¹' ((fun x => x + c) '' K) = K :=
        preimage_image_eq _ (add_left_injective c)
      have := ((measurePreserving_add_right (volume : Measure PlaneCoord) c).integrableOn_comp_preimage
        (MeasurableEquiv.addRight c).measurableEmbedding (f := w)
        (s := (fun x => x + c) '' K)).2 hi
      rw [hp] at this
      exact this
  refine ⟨hloc f hfg.1, hloc g hfg.2.1, fun φ hφ => ?_⟩
  set ψ : PlaneCoord → ℝ := fun x => φ (x - c) with hψ
  have hKi : IsCompact ((fun x => x + c) '' tsupport φ) := hφ.2.1.image (continuous_add_right c)
  have hsψ : tsupport ψ ⊆ (fun x => x + c) '' tsupport φ :=
    closure_minimal (fun x hx => ⟨x - c, subset_tsupport _ hx, sub_add_cancel x c⟩) hKi.isClosed
  have hψt : IsChartTestFunction V ψ := by
    refine ⟨fun m => (hφ.1 m).comp (contDiff_id.sub contDiff_const),
      hKi.of_isClosed_subset (isClosed_tsupport _) hsψ, hsψ.trans ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact (h x).2 (hφ.2.2 hx)
  have hd : ∀ x, fderiv ℝ ψ (x + c) v = fderiv ℝ φ x v := by
    intro x
    have h0 : DifferentiableAt ℝ φ (x + c - c) := (hφ.1 1).differentiable le_rfl _
    have h1 := h0.hasFDerivAt.comp (x + c) ((hasFDerivAt_id (x + c)).sub_const c)
    rw [show ψ = φ ∘ fun y => id y - c from rfl, h1.fderiv, ContinuousLinearMap.comp_id,
      add_sub_cancel_right]
  have e1 : ∫ x in U, f (x + c) * fderiv ℝ φ x v = ∫ y in V, f y * fderiv ℝ ψ y v := by
    rw [← setIntegral_shift c h (fun y => f y * fderiv ℝ ψ y v)]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only [hd])
  have e2 : ∫ x in U, g (x + c) * φ x = ∫ y in V, g y * ψ y := by
    rw [← setIntegral_shift c h (fun y => g y * ψ y)]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only [hψ, add_sub_cancel_right])
  rw [e1, e2]
  exact hfg.2.2 ψ hψt

theorem word_shift_set {U V : Set PlaneCoord} (hU : IsOpen U) (hV : IsOpen V) (c : PlaneCoord)
    (h : ∀ x, x + c ∈ V ↔ x ∈ U) :
    ∀ (w : List PlaneCoord) (f g : PlaneCoord → ℝ), chartWeakDerivWord V w f g →
      chartWeakDerivWord U w (fun x => f (x + c)) (fun x => g (x + c))
  | [], f, g, hfg => by
      have e : (fun x : PlaneCoord => x + c) ⁻¹' V = U := Set.ext h
      have hm := (measurePreserving_add_right (volume : Measure PlaneCoord) c).restrict_preimage
        hV.measurableSet
      rw [e] at hm
      exact hm.quasiMeasurePreserving.ae_eq_comp hfg
  | _ :: w, f, _, ⟨m, h1, h2⟩ =>
      ⟨_, word_shift_set hU hV c h w f m h1, weakDeriv_shift hU c h h2⟩

/-! ### The representative -/

/-- A periodic `C¹` representative of an end Sobolev function, with its weak jet. -/
structure EndRep (dir : EndDirection) (N : ℝ) (k : ℕ) (g : PlaneCoord → ℝ) where
  F : PlaneCoord → ℝ
  G : ℕ × ℕ → PlaneCoord → ℝ
  smooth : ContDiffOn ℝ 1 F (dir.region N).strip
  ae : g =ᵐ[volume.restrict (dir.region N).strip] F
  periodic : ∀ y ∈ (dir.region N).strip, ∀ m : ℤ, F (y + (m : ℝ) • planeDir 0) = F y
  jet : IsWordJet (dir.region N).strip k F G
  reduce : ∀ ab ∈ chartMultiIndices k, ∀ᵐ y ∂volume.restrict (dir.region N).strip,
    G ab (redPeriod y) = G ab y
  sq : ∀ ab ∈ chartMultiIndices k,
    ∫⁻ y in (dir.region N).period, (‖G ab y‖₊ : ℝ≥0∞) ^ (2 : ℝ) < ⊤
  bounded : ∃ M : ℝ, ∀ y, 1 ≤ (dir.region N).distance y → |F y| ≤ M

theorem exists_endRep {k : ℕ} (hk : 6 ≤ k) {g : PlaneCoord → ℝ}
    (hg : IsEndSobolev (dir.region N) k g) : Nonempty (EndRep dir N k g) := by
  have hg' := hg
  obtain ⟨hper, G, hG⟩ := hg'
  have hk1 : 1 ≤ k := by omega
  have hcond : ChartSobolevPointwiseCondition k 1 2 := by
    have : (6 : ℝ) ≤ k := by exact_mod_cast hk
    unfold ChartSobolevPointwiseCondition
    norm_num
    linarith
  have hSo := (dir.region N).isOpen_strip
  have hr : ∀ y ∈ (dir.region N).strip, 0 < (dir.region N).distance y / 2 := fun y hy =>
    half_pos ((mem_strip_iff dir N y).1 hy)
  have hcoord : ∀ (z y : PlaneCoord) (i : Fin 2), |z i - y i| ≤ ‖z - y‖ := fun z y i => by
    have h := abs_coord_le (z - y) i
    rwa [PiLp.sub_apply] at h
  have hdist : ∀ z y : PlaneCoord,
      (dir.region N).distance y - ‖z - y‖ ≤ (dir.region N).distance z := by
    intro z y
    have h1 : |dir.outwardSign * (z 1 - y 1)| ≤ ‖z - y‖ := by
      rw [abs_mul, abs_sigma, one_mul]
      exact hcoord z y 1
    have h2 := (abs_le.1 h1).1
    rw [distance_eq, distance_eq]
    nlinarith
  have hball : ∀ y ∈ (dir.region N).strip,
      closedBall y ((dir.region N).distance y / 2) ⊆ (dir.region N).strip := by
    intro y hy z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    have h1 := hdist z y
    have h2 := hr y hy
    exact (mem_strip_iff dir N z).2 (by linarith)
  have hex : ∀ y ∈ (dir.region N).strip, ∃ F : PlaneCoord → ℝ,
      ContDiffOn ℝ 1 F (ball y ((dir.region N).distance y / 2)) ∧
        g =ᵐ[volume.restrict (ball y ((dir.region N).distance y / 2))] F := by
    intro y hy
    obtain ⟨M, -, hM⟩ := end_local dir N hk1 (isCompact_closedBall y _) (hball y hy)
      (isOpen_ball (x := y) (ε := (dir.region N).distance y / 2)) ball_subset_closedBall
    exact representativeEmbedding _ isOpen_ball k 1 2 exponentTwo hcond g (hM g hg).1
  choose Fl hFl using hex
  classical
  set F : PlaneCoord → ℝ := fun y =>
    if h : y ∈ (dir.region N).strip then Fl y h y else 0 with hF
  have agree : ∀ y (hy : y ∈ (dir.region N).strip),
      EqOn F (Fl y hy) (ball y ((dir.region N).distance y / 2)) := by
    intro y hy z hz
    have hzS : z ∈ (dir.region N).strip := hball y hy (ball_subset_closedBall hz)
    have e : EqOn (Fl z hzS) (Fl y hy)
        (ball y ((dir.region N).distance y / 2) ∩ ball z ((dir.region N).distance z / 2)) := by
      refine Measure.eqOn_open_of_ae_eq (μ := (volume : Measure PlaneCoord)) ?_ (isOpen_ball.inter isOpen_ball)
        ((hFl z hzS).1.continuousOn.mono inter_subset_right)
        ((hFl y hy).1.continuousOn.mono inter_subset_left)
      have a : g =ᵐ[volume.restrict (ball y ((dir.region N).distance y / 2) ∩
          ball z ((dir.region N).distance z / 2))] Fl z hzS :=
        ae_restrict_of_ae_restrict_of_subset inter_subset_right (hFl z hzS).2
      have b : g =ᵐ[volume.restrict (ball y ((dir.region N).distance y / 2) ∩
          ball z ((dir.region N).distance z / 2))] Fl y hy :=
        ae_restrict_of_ae_restrict_of_subset inter_subset_left (hFl y hy).2
      exact a.symm.trans b
    simp only [hF, dif_pos hzS]
    exact e ⟨hz, mem_ball_self (hr z hzS)⟩
  have hsm : ContDiffOn ℝ 1 F (dir.region N).strip := by
    intro y hy
    refine (((hFl y hy).1.contDiffAt (ball_mem_nhds y (hr y hy))).congr_of_eventuallyEq
      ?_).contDiffWithinAt
    filter_upwards [ball_mem_nhds y (hr y hy)] with z hz using agree y hy hz
  have hae : g =ᵐ[volume.restrict (dir.region N).strip] F := by
    rw [Filter.EventuallyEq, ae_restrict_iff' hSo.measurableSet, ae_iff]
    refine measure_null_of_locally_null _ fun x hx => ?_
    rw [mem_setOf_eq, Classical.not_imp] at hx
    obtain ⟨hxS, -⟩ := hx
    refine ⟨_, inter_mem_nhdsWithin _ (ball_mem_nhds x (hr x hxS)), ?_⟩
    have h := (hFl x hxS).2
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_ball, ae_iff] at h
    refine measure_mono_null ?_ h
    rintro z ⟨hz, hzb⟩
    rw [mem_setOf_eq, Classical.not_imp] at hz ⊢
    exact ⟨hzb, fun e => hz.2 (e.trans (agree x hxS hzb).symm)⟩
  have hinv : ∀ x : PlaneCoord, x + planeDir 0 ∈ (dir.region N).strip ↔
      x ∈ (dir.region N).strip := fun x => by
    have h := strip_shift (dir := dir) (N := N) x 1
    rwa [one_smul] at h
  have h1 : EqOn (fun y => F (y + planeDir 0)) F (dir.region N).strip := by
    refine Measure.eqOn_open_of_ae_eq (μ := (volume : Measure PlaneCoord)) ?_ hSo
      (hsm.continuousOn.comp (continuous_add_right _).continuousOn fun y hy => (hinv y).2 hy)
      hsm.continuousOn
    have a := ae_translate (planeDir 0) hinv hae hSo.measurableSet
    exact a.symm.trans (Filter.EventuallyEq.trans hper hae)
  have hperiodic : ∀ y ∈ (dir.region N).strip, ∀ m : ℤ,
      F (y + (m : ℝ) • planeDir 0) = F y := by
    intro y hy m
    induction m using Int.induction_on with
    | hz => simp
    | hp i ih =>
      have hy' : y + ((i : ℤ) : ℝ) • planeDir 0 ∈ (dir.region N).strip :=
        (strip_shift y _).2 hy
      have e : y + (((i : ℤ) + 1 : ℤ) : ℝ) • planeDir 0 =
          (y + ((i : ℤ) : ℝ) • planeDir 0) + planeDir 0 := by
        rw [Int.cast_add, Int.cast_one, add_smul, one_smul, add_assoc]
      rw [e]
      exact (h1 hy').trans ih
    | hn i ih =>
      have hz : y + ((-(i : ℤ) - 1 : ℤ) : ℝ) • planeDir 0 ∈ (dir.region N).strip :=
        (strip_shift y _).2 hy
      have e : (y + ((-(i : ℤ) - 1 : ℤ) : ℝ) • planeDir 0) + planeDir 0 =
          y + ((-(i : ℤ) : ℤ) : ℝ) • planeDir 0 := by
        rw [Int.cast_sub, Int.cast_one, sub_smul, one_smul, add_assoc, sub_add_cancel]
      have h2 := h1 hz
      simp only [e] at h2
      exact h2.symm.trans ih
  have hword : IsWordJet (dir.region N).strip k g G := fun ab hab => (hG ab hab).1
  have hjetF : IsWordJet (dir.region N).strip k F G := hword.congr_fun hae
  have hreduce : ∀ ab ∈ chartMultiIndices k, ∀ᵐ y ∂volume.restrict (dir.region N).strip,
      G ab (redPeriod y) = G ab y := fun ab hab =>
    ae_eq_redPeriod (hword.periodic hSo (planeDir 0) hinv hper hab)
  have hsq : ∀ ab ∈ chartMultiIndices k,
      ∫⁻ y in (dir.region N).period, (‖G ab y‖₊ : ℝ≥0∞) ^ (2 : ℝ) < ⊤ :=
    fun ab hab => (hG ab hab).2
  refine ⟨⟨F, G, hsm, hae, hperiodic, hjetF, hreduce, hsq, ?_⟩⟩
  set ys : PlaneCoord := !₂[1 / 2, N + dir.outwardSign] with hys
  have hys0 : ys 0 = 1 / 2 := rfl
  have hys1 : ys 1 = N + dir.outwardSign := rfl
  have hVU : IsChartRelCompact (ball ys (5 / 8)) (ball ys (3 / 4)) := by
    refine ⟨?_, ?_⟩
    · rw [closure_ball ys (by norm_num : (5 / 8 : ℝ) ≠ 0)]
      exact isCompact_closedBall _ _
    · rw [closure_ball ys (by norm_num : (5 / 8 : ℝ) ≠ 0)]
      exact closedBall_subset_ball (by norm_num)
  obtain ⟨C, hC, hest⟩ := interiorChartEstimate (ball ys (3 / 4)) isOpen_ball k 1 2 exponentTwo
    hcond (ball ys (5 / 8)) isOpen_ball hVU
  set B : ℝ≥0∞ := ∑ ab ∈ chartMultiIndices k,
    4 * ∫⁻ y in (dir.region N).period, (‖G ab y‖₊ : ℝ≥0∞) ^ (2 : ℝ) with hBdef
  have hB : B ≠ ⊤ := (ENNReal.sum_lt_top.2 fun ab hab =>
    ENNReal.mul_lt_top (by norm_num) (hsq ab hab)).ne
  refine ⟨C * (B ^ (1 / (2 : ℝ≥0∞).toReal)).toReal, fun y hy => ?_⟩
  set T : ℝ := (dir.region N).distance y - 1 with hTdef
  have hT : 0 ≤ T := by linarith
  set c : PlaneCoord := (T * dir.outwardSign) • planeDir 1 with hc
  have hc0 : c 0 = 0 := by simp [hc, planeDir]
  have hc1 : c 1 = T * dir.outwardSign := by simp [hc, planeDir]
  set y' : PlaneCoord := y + ((-⌊y 0⌋ : ℤ) : ℝ) • planeDir 0 with hy'
  have hyS : y ∈ (dir.region N).strip := (mem_strip_iff dir N y).2 (by linarith)
  have hFy : F y' = F y := hperiodic y hyS _
  have hy'0 : y' 0 = Int.fract (y 0) := by
    rw [← Int.self_sub_floor]
    simp [hy', planeDir, sub_eq_add_neg]
  have hy'1 : y' 1 = y 1 := by simp [hy', planeDir]
  set x : PlaneCoord := y' - c with hx
  have hxc : x + c = y' := sub_add_cancel _ _
  have hxV : x ∈ closure (ball ys (5 / 8)) := by
    rw [closure_ball ys (by norm_num : (5 / 8 : ℝ) ≠ 0), mem_closedBall, dist_eq_norm]
    have e0 : (x - ys) 0 = Int.fract (y 0) - 1 / 2 := by
      rw [PiLp.sub_apply, hx, PiLp.sub_apply, hy'0, hc0, hys0, sub_zero]
    have e1 : (x - ys) 1 = 0 := by
      rw [PiLp.sub_apply, hx, PiLp.sub_apply, hy'1, hc1, hys1, hTdef, distance_eq]
      linear_combination (-(y 1 - N)) * sigma_sq dir
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, e0, e1, norm_zero, zero_pow two_ne_zero,
      add_zero, Real.sqrt_sq (norm_nonneg _), Real.norm_eq_abs, abs_le]
    have a := Int.fract_nonneg (y 0)
    have b := Int.fract_lt_one (y 0)
    constructor <;> linarith
  have hcen0 : (ys + c) 0 = 1 / 2 := by rw [PiLp.add_apply, hys0, hc0, add_zero]
  have hcen : (dir.region N).distance (ys + c) = 1 + T := by
    rw [distance_eq, PiLp.add_apply, hys1, hc1]
    linear_combination (1 + T) * sigma_sq dir
  set V' : Set PlaneCoord := ball (ys + c) (3 / 4) with hV'
  have hV'S : V' ⊆ (dir.region N).strip := by
    intro z hz
    rw [hV', mem_ball, dist_eq_norm] at hz
    have h := hdist z (ys + c)
    exact (mem_strip_iff dir N z).2 (by linarith)
  have hmem : ∀ z, z + c ∈ V' ↔ z ∈ ball ys (3 / 4) := fun z => by
    simp only [hV', mem_ball, dist_add_right]
  have hpre : (fun z : PlaneCoord => z + c) ⁻¹' V' = ball ys (3 / 4) := Set.ext hmem
  have hjetV : ∀ ab ∈ chartMultiIndices k, Memℒp (G ab) 2 (volume.restrict V') ∧
      ∫⁻ z in V', (‖G ab z‖₊ : ℝ≥0∞) ^ (2 : ℝ) ≤
        4 * ∫⁻ z in (dir.region N).period, (‖G ab z‖₊ : ℝ≥0∞) ^ (2 : ℝ) := by
    intro ab hab
    have hb : ∀ z ∈ V', -2 ≤ z 0 ∧ z 0 < 2 := by
      intro z hz
      rw [hV', mem_ball, dist_eq_norm] at hz
      have h := (abs_le.1 (hcoord z (ys + c) 0))
      rw [hcen0] at h
      constructor <;> linarith [h.1, h.2]
    have hle := lintegral_box_le (h := fun z => (‖G ab z‖₊ : ℝ≥0∞) ^ (2 : ℝ))
      ((hreduce ab hab).mono fun z hz => by simp only [hz]) hV'S hb
    refine ⟨memLp_of_lintegral_sq ((jet_aesm hSo hjetF hk1 hab).mono_measure
      (Measure.restrict_mono hV'S le_rfl)) (lt_of_le_of_lt hle
        (ENNReal.mul_lt_top (by norm_num) (hsq ab hab))), hle⟩
  have hjet : HasChartWeakJet (ball ys (3 / 4)) k 2 (fun z => F (z + c))
      (fun ab z => G ab (z + c)) := by
    intro ab hab
    refine ⟨word_shift_set isOpen_ball isOpen_ball c hmem _ _ _
      (word_restrict hSo isOpen_ball hV'S _ _ _ (hjetF ab hab)), ?_⟩
    have hp := (measurePreserving_add_right (volume : Measure PlaneCoord) c).restrict_preimage
      (measurableSet_ball (x := ys + c) (ε := 3 / 4))
    rw [← hV', hpre] at hp
    exact (hjetV ab hab).1.comp_measurePreserving hp
  have hnorm : chartSobolevNorm (ball ys (3 / 4)) k 2 (fun z => F (z + c)) ≤
      (B ^ (1 / (2 : ℝ≥0∞).toReal)).toReal := by
    rw [norm_eq_jet isOpen_ball hjet]
    refine ENNReal.toReal_mono (ENNReal.rpow_ne_top_of_nonneg (by positivity) hB)
      (ENNReal.rpow_le_rpow ?_ (by positivity))
    unfold chartJetNormPow
    refine Finset.sum_le_sum fun ab hab => ?_
    rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num]
    have hp := (measurePreserving_add_right (volume : Measure PlaneCoord) c).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.addRight c).measurableEmbedding
      (fun z => (‖G ab z‖₊ : ℝ≥0∞) ^ (2 : ℝ)) V'
    rw [hpre] at hp
    exact hp.trans_le (hjetV ab hab).2
  have hsmT : ContDiffOn ℝ 1 (fun z => F (z + c)) (ball ys (3 / 4)) :=
    hsm.comp (contDiff_id.add contDiff_const).contDiffOn fun z hz => hV'S ((hmem z).2 hz)
  have h := (hest _ ⟨_, hjet⟩ hsmT x hxV).1
  rw [hxc, hFy, Real.norm_eq_abs] at h
  exact h.trans (mul_le_mul_of_nonneg_left hnorm hC.le)

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Lifting
