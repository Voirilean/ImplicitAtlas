import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Compact.Tail
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Compact.Series

/-!
The data far out and on the compact part used in the assembly: the constants of the path and of
the transport on each end, the fact that the second map is the orbit there, the weighted tail of
the first jet of the tube coordinates of the first map and its smallness, and a finite cover of
the compact part by discs on which both maps lie in fixed charts.
-/

noncomputable section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Compact

open MeasureTheory Set Filter Metric ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
  (WeightedL2 WeightedSob isOpen_endStrip tail_sob sob_congr)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube
  (box isOpen_box band box_relCompact wsq pt add_pt_zero add_pt_one outward_cont logAt_periodic)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorBound.RegularityTail
  (tail_weighted contDiffOn_logAt weak_ae_fderiv fderiv_periodic)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge
  (reflIso reflIso_apply isFloerTail_iff_sob)
open scoped ContDiff Topology Manifold ENNReal

theorem remote_const {x : FloerOperatorDatum} (τ : FloerPullbackTransport x.raw) (b : Bool) :
    ∃ (s0 σ R : ℝ) (I : Set ℝ), (∀ y : PlaneCoord, (reflectAt b y) 1 = σ * y 1) ∧
      reflIso b (planeDir 0) = planeDir 0 ∧ reflIso b (planeDir 1) = σ • planeDir 1 ∧
      IsOpen I ∧ s0 ∈ I ∧ (∀ s ∈ I, x.raw.path.J s = x.raw.path.J s0) ∧
      (∀ s ∈ I, x.raw.path.H s = x.raw.path.H s0) ∧ (∀ s ∈ I, τ.map s = τ.map s0) ∧
      ∀ y : PlaneCoord, R < y 1 → σ * y 1 ∈ I := by
  obtain ⟨Rτ, hτp, hτm⟩ := τ.stationary
  have e0 : (planeDir 0 : PlaneCoord) 1 = 0 := by simp [planeDir]
  have e1 : (planeDir 1 : PlaneCoord) 1 = 1 := by simp [planeDir]
  cases b with
  | true =>
    obtain ⟨S, hS⟩ := eventually_atTop.1 x.raw.path.atPlus
    set T := max S Rτ with hT
    have hST : S ≤ T := le_max_left _ _
    have hRT : Rτ ≤ T := le_max_right _ _
    have key : ∀ s, T < s → x.raw.path.J s = x.raw.path.J (T + 1) ∧
        x.raw.path.H s = x.raw.path.H (T + 1) ∧ τ.map s = τ.map (T + 1) := by
      intro s hs
      have h1 : S ≤ s := hST.trans hs.le
      have h2 : S ≤ T + 1 := hST.trans (by linarith)
      have h3 : Rτ ≤ s := hRT.trans hs.le
      have h4 : Rτ ≤ T + 1 := hRT.trans (by linarith)
      exact ⟨(hS _ h1).2.trans (hS _ h2).2.symm, (hS _ h1).1.trans (hS _ h2).1.symm,
        (hτp _ h3).1.trans (hτp _ h4).1.symm⟩
    refine ⟨T + 1, 1, T, Ioi T, fun y => by simp [reflectAt], ?_, ?_, isOpen_Ioi, lt_add_one T,
      fun s hs => (key s hs).1, fun s hs => (key s hs).2.1, fun s hs => (key s hs).2.2,
      fun y hy => by rw [one_mul]; exact hy⟩
    · rw [reflIso_apply]
      simp [reflectAt]
    · rw [reflIso_apply]
      simp [reflectAt]
  | false =>
    obtain ⟨S, hS⟩ := eventually_atBot.1 x.raw.path.atMinus
    set T := min S (-Rτ) with hT
    have hST : T ≤ S := min_le_left _ _
    have hRT : T ≤ -Rτ := min_le_right _ _
    have key : ∀ s, s < T → x.raw.path.J s = x.raw.path.J (T - 1) ∧
        x.raw.path.H s = x.raw.path.H (T - 1) ∧ τ.map s = τ.map (T - 1) := by
      intro s hs
      have h1 : s ≤ S := hs.le.trans hST
      have h2 : T - 1 ≤ S := le_trans (by linarith) hST
      have h3 : s ≤ -Rτ := hs.le.trans hRT
      have h4 : T - 1 ≤ -Rτ := le_trans (by linarith) hRT
      exact ⟨(hS _ h1).2.trans (hS _ h2).2.symm, (hS _ h1).1.trans (hS _ h2).1.symm,
        (hτm _ h3).1.trans (hτm _ h4).1.symm⟩
    refine ⟨T - 1, -1, -T, Iio T, fun y => ?_, ?_, ?_, isOpen_Iio, sub_one_lt T,
      fun s hs => (key s hs).1, fun s hs => (key s hs).2.1, fun s hs => (key s hs).2.2,
      fun y hy => show -1 * y 1 < T by linarith⟩
    · show (y - (2 * y 1) • planeDir 1 : PlaneCoord) 1 = -1 * y 1
      rw [PiLp.sub_apply, PiLp.smul_apply, e1, smul_eq_mul]
      ring
    · rw [reflIso_apply]
      show planeDir 0 - (2 * (planeDir 0 : PlaneCoord) 1) • planeDir 1 = planeDir 0
      rw [e0, mul_zero, zero_smul, sub_zero]
    · rw [reflIso_apply]
      show planeDir 1 - (2 * (planeDir 1 : PlaneCoord) 1) • planeDir 1 = (-1 : ℝ) • planeDir 1
      rw [e1]
      module

theorem orbit_far {x : FloerOperatorDatum} (U : FloerCylinderMap x.raw.target x.raw.p x.raw.q)
    (hfar : ∃ R : ℝ, ∀ y : PlaneCoord, R ≤ |y 1| →
      U.outward true y = if 0 ≤ y 1 then x.raw.p.loop (y 0 : ImplicitAtlas.Full.AN.FloerTime)
        else x.raw.q.loop (y 0 : ImplicitAtlas.Full.AN.FloerTime)) (b : Bool) :
    ∃ R : ℝ, ∀ y : PlaneCoord, R < y 1 →
      U.outward b y = (floerOrbitAt x.raw.p x.raw.q b).loop (y 0 : FloerTime) := by
  obtain ⟨R, hR⟩ := hfar
  refine ⟨max R 0, fun y hy => ?_⟩
  have h1 : R ≤ y 1 := (le_max_left _ _).trans hy.le
  have h0 : 0 < y 1 := (le_max_right _ _).trans_lt hy
  rw [← outward_reflect U b y]
  cases b
  · have e1 : (reflectAt false y) 1 = -(y 1) := by
      have e : (planeDir 1 : PlaneCoord) 1 = 1 := by simp [planeDir]
      show (y - (2 * y 1) • planeDir 1 : PlaneCoord) 1 = -(y 1)
      rw [PiLp.sub_apply, PiLp.smul_apply, e, smul_eq_mul]
      ring
    rw [hR _ (by rw [e1, abs_neg, abs_of_pos h0]; exact h1), if_neg (by rw [e1]; linarith),
      reflect_zero]
    rfl
  · show U.outward true y = x.raw.p.loop (y 0 : FloerTime)
    rw [hR y (by rw [abs_of_pos h0]; exact h1), if_pos h0.le]

theorem inTube_of_orbit {x : FloerOperatorDatum}
    (U : FloerCylinderMap x.raw.target x.raw.p x.raw.q) (b : Bool)
    (A : FloerTube (floerOrbitAt x.raw.p x.raw.q b)) (R M : ℝ)
    (h : ∀ y : PlaneCoord, R < y 1 →
      U.outward b y = (floerOrbitAt x.raw.p x.raw.q b).loop (y 0 : FloerTime)) (hM : R < M) :
    U.inTube b A M := by
  intro y hy
  rw [h y (hM.trans_le hy), ← A.center]
  exact (A.log_exp _ 0 (A.zero _)).1

/-! ### The first jet of the tube coordinates of the first map -/

theorem tjet_periodic {n : ℕ} {w : PlaneCoord → Fin n → ℝ}
    (hw : Function.Periodic w (planeDir 0)) : Function.Periodic (tjet w) (planeDir 0) := by
  intro y
  unfold tjet
  rw [hw y, fderiv_periodic hw y]

theorem tjet_continuousOn {n : ℕ} {w : PlaneCoord → Fin n → ℝ} {N : ℝ}
    (hw : ContDiffOn ℝ 2 w (endStrip N)) : ContinuousOn (tjet w) (endStrip N) := by
  have hO : IsOpen (endStrip N) := isOpen_endStrip N
  have hd : ∀ q : PlaneCoord, ContinuousOn (fun y => fderiv ℝ w y q) (endStrip N) := fun q =>
    (hw.continuousOn_fderiv_of_isOpen hO (by norm_num)).clm_apply continuousOn_const
  refine continuousOn_pi.2 fun j => ?_
  induction j using Fin.addCases with
  | left i =>
    have e : (fun y => tjet w y (Fin.castAdd _ i)) = fun y => w y i :=
      funext fun y => Fin.append_left _ _ i
    rw [e]
    exact (continuous_apply i).comp_continuousOn hw.continuousOn
  | right j =>
    induction j using Fin.addCases with
    | left i =>
      have e : (fun y => tjet w y (Fin.natAdd _ (Fin.castAdd _ i))) =
          fun y => fderiv ℝ w y (planeDir 0) i := funext fun y => by
        simp only [tjet, Fin.append_right, Fin.append_left]
      rw [e]
      exact (continuous_apply i).comp_continuousOn (hd _)
    | right i =>
      have e : (fun y => tjet w y (Fin.natAdd _ (Fin.natAdd _ i))) =
          fun y => fderiv ℝ w y (planeDir 1) i := funext fun y => by
        simp only [tjet, Fin.append_right]
      rw [e]
      exact (continuous_apply i).comp_continuousOn (hd _)

theorem logAt_periodic' {x : FloerOperatorDatum} (b : Bool)
    (A : FloerTube (floerOrbitAt x.raw.p x.raw.q b)) :
    Function.Periodic (x.raw.map.logAt b A) (planeDir 0) := fun y =>
  funext fun i => logAt_periodic x.raw b A i y

/-- The first jet of the tube coordinates has a weighted tail of one order less. -/
theorem tjet_tail (x : FloerOperatorDatum) (c : FloerNormChoice x.raw) (b : Bool) :
    IsFloerTail (x.raw.k - 1) x.raw.δ c.cut (tjet (x.raw.map.logAt b (c.tube b))) := by
  have hk : 6 ≤ x.raw.k := x.raw.small.1
  set w := x.raw.map.logAt b (c.tube b) with hwdef
  obtain ⟨R, -, -, -, hcR, -, -, -, -, -, htail, -, -, -, -⟩ :=
    Model.Bound.farGeometry x c c x.raw.k (by omega) le_rfl b
  obtain ⟨Gw, hGw⟩ := tail_weighted htail
  have hwC : ContDiffOn ℝ 2 w (endStrip c.cut) := contDiffOn_logAt x c b
  have hwpv : Function.Periodic w (planeDir 0) := logAt_periodic' b (c.tube b)
  have hwp : ∀ i, Function.Periodic (fun y => w y i) (planeDir 0) := fun i y =>
    congrFun (hwpv y) i
  have hwC1 : ∀ i, ContDiffOn ℝ 1 (fun y => w y i) (endStrip c.cut) := fun i =>
    (contDiffOn_pi.1 hwC i).of_le (by norm_num)
  have hdw : ∀ i (v : PlaneCoord), ∀ y ∈ endStrip c.cut,
      fderiv ℝ w y v i = fderiv ℝ (fun z => w z i) y v := by
    intro i v y hy
    have hd : ∀ j, DifferentiableAt ℝ (fun z => w z j) y := fun j =>
      ((hwC1 j).contDiffAt ((isOpen_endStrip c.cut).mem_nhds hy)).differentiableAt le_rfl
    have e : fderiv ℝ w y = ContinuousLinearMap.pi fun j => fderiv ℝ (fun z => w z j) y :=
      fderiv_pi hd
    rw [e]
    rfl
  have h00 : ((0, 0) : ℕ × ℕ) ∈ chartMultiIndices x.raw.k := by simp [chartMultiIndices]
  have h10 : ((1, 0) : ℕ × ℕ) ∈ chartMultiIndices x.raw.k := by
    simp [chartMultiIndices]; omega
  have h01 : ((0, 1) : ℕ × ℕ) ∈ chartMultiIndices x.raw.k := by
    simp [chartMultiIndices]; omega
  rw [isFloerTail_iff_sob (tjet_periodic hwpv)]
  have h0 : ∀ i, WeightedSob x.raw.δ c.cut (x.raw.k - 1) (fun y => w y i) := fun i => by
    have hS := tail_sob (hGw i) (x.raw.k - 1) 0 0 (by omega)
    have e : (fun y => w y i) =ᵐ[volume.restrict (endStrip c.cut)] Gw i (0, 0) :=
      (hGw i (0, 0) h00).1
    exact sob_congr hS (hwp i) e.symm
  have h1 : ∀ (d' : Fin 2) (a1 a2 : ℕ), chartDirectionWord (a1, a2) = [planeDir d'] →
      a1 + a2 + (x.raw.k - 1) ≤ x.raw.k → (a1, a2) ∈ chartMultiIndices x.raw.k →
      ∀ i, WeightedSob x.raw.δ c.cut (x.raw.k - 1) (fun y => fderiv ℝ w y (planeDir d') i) := by
    intro d' a1 a2 hword hab hmem i
    have hS := tail_sob (hGw i) (x.raw.k - 1) a1 a2 hab
    have e := weak_ae_fderiv (hwC1 i) hword (hGw i (a1, a2) hmem).1
    refine sob_congr hS (fun y => ?_) ?_
    · show fderiv ℝ w (y + planeDir 0) (planeDir d') i = fderiv ℝ w y (planeDir d') i
      rw [fderiv_periodic hwpv y]
    · filter_upwards [e, ae_restrict_mem (isOpen_endStrip c.cut).measurableSet] with y hy hyS
      rw [hdw i _ y hyS]
      exact hy
  intro j
  induction j using Fin.addCases with
  | left i =>
    have e : (fun y => tjet w y (Fin.castAdd _ i)) = fun y => w y i :=
      funext fun y => Fin.append_left _ _ i
    rw [e]
    exact h0 i
  | right j =>
    induction j using Fin.addCases with
    | left i =>
      have e : (fun y => tjet w y (Fin.natAdd _ (Fin.castAdd _ i))) =
          fun y => fderiv ℝ w y (planeDir 0) i := funext fun y => by
        simp only [tjet, Fin.append_right, Fin.append_left]
      rw [e]
      exact h1 0 1 0 (by simp [chartDirectionWord]) (by omega) h10 i
    | right i =>
      have e : (fun y => tjet w y (Fin.natAdd _ (Fin.natAdd _ i))) =
          fun y => fderiv ℝ w y (planeDir 1) i := funext fun y => by
        simp only [tjet, Fin.append_right]
      rw [e]
      exact h1 1 0 1 (by simp [chartDirectionWord]) (by omega) h01 i

/-! ### Windows of functions with a weighted tail -/

theorem jetPow_ne_top {n k : ℕ} {δ N : ℝ} {G : Fin n → ℕ × ℕ → PlaneCoord → ℝ}
    (hG : ∀ i, ∀ ab ∈ chartMultiIndices k, WeightedL2 δ N (G i ab)) :
    floerTailJetPow k δ N G ≠ ⊤ := by
  unfold floerTailJetPow
  refine (ENNReal.sum_lt_top.2 fun i _ => ?_).ne
  exact ENNReal.sum_lt_top.2 fun ab hab => (hG i ab hab).2.2

theorem band_le_jetPow {n k : ℕ} {δ M0 c : ℝ} (hc : M0 ≤ c)
    (G : Fin n → ℕ × ℕ → PlaneCoord → ℝ) (i : Fin n) :
    ∑ ab ∈ chartMultiIndices k, ∫⁻ y in band c (c + 3), wsq δ (G i ab) y ≤
      floerTailJetPow k δ M0 G := by
  refine le_trans (Finset.sum_le_sum fun ab _ => ?_)
    (Finset.single_le_sum (f := fun i => ∑ ab ∈ chartMultiIndices k,
      ∫⁻ y in endPeriod M0, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1)))
      (fun _ _ => zero_le _) (Finset.mem_univ i))
  exact lintegral_mono_set (show band c (c + 3) ⊆ endPeriod M0 from fun y hy =>
    ⟨hy.1, hy.2.1, hc.trans hy.2.2.1⟩)

/-- The window norm of a component in terms of the whole weighted jet. -/
theorem window_enorm {n m : ℕ} {δ M0 c : ℝ} (hδ : 0 ≤ δ) (hc : M0 ≤ c)
    {f : PlaneCoord → Fin n → ℝ} {F : Fin n → ℕ × ℕ → PlaneCoord → ℝ}
    (hF : ∀ i, ∀ ab ∈ chartMultiIndices m,
      chartWeakDerivMulti (endStrip M0) ab (fun y => f y i) (F i ab) ∧ WeightedL2 δ M0 (F i ab))
    {P : ℝ≥0∞} (hP : P ≠ ⊤) (hle : floerTailJetPow m δ M0 F ≤ P) (i : Fin n) :
    IsChartSobolev winU m 2 (fun z => f (z + pt 0 c) i) ∧
      chartSobolevENorm winU m 2 (fun z => f (z + pt 0 c) i) ≤
        ENNReal.ofReal (Real.exp (-(δ * c)) * Real.sqrt (3 * P.toReal)) := by
  have hw := window_jet hδ hc (hF i)
  refine ⟨hw.1, ?_⟩
  have h2 : chartSobolevENorm winU m 2 (fun z => f (z + pt 0 c) i) ^ 2 ≤
      ENNReal.ofReal (Real.exp (-(δ * c)) * Real.sqrt (3 * P.toReal)) ^ 2 := by
    refine hw.2.trans ((mul_le_mul_left' (mul_le_mul_left'
      ((band_le_jetPow hc F i).trans hle) _) _).trans (le_of_eq ?_))
    have e1 : (3 : ℝ≥0∞) * P = ENNReal.ofReal (3 * P.toReal) := by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_toReal hP]
      norm_num
    have e2 : Real.exp (-(2 * δ * c)) = Real.exp (-(δ * c)) ^ 2 := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    rw [e1, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_pow
      (mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)), mul_pow,
      Real.sq_sqrt (mul_nonneg (by norm_num) ENNReal.toReal_nonneg), e2]
  exact le_of_sq_le h2

/-- A periodic function with a weighted tail of order at least four is small far out. -/
theorem small_of_tail {n m : ℕ} (hm : 4 ≤ m) {δ M0 : ℝ} (hδ : 0 < δ)
    {h : PlaneCoord → Fin n → ℝ} (hper : Function.Periodic h (planeDir 0))
    (hcont : ContinuousOn h (endStrip M0)) (htail : IsFloerTail m δ M0 h) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ T : ℝ, ∀ y : PlaneCoord, T < y 1 → ‖h y‖ ≤ ρ := by
  obtain ⟨G, hG⟩ := tail_weighted htail
  have hfin : floerTailJetPow m δ M0 G ≠ ⊤ := jetPow_ne_top fun i ab hab => (hG i ab hab).2
  set P := floerTailJetPow m δ M0 G with hP
  set B1 : Set PlaneCoord := box (-(7 / 8)) (15 / 8) (1 / 8) (23 / 8) with hB1
  have hB1o : IsOpen B1 := isOpen_box _ _ _ _
  have r1 : IsChartRelCompact B1 winU :=
    box_relCompact (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨Ce, hCe, hemb⟩ :=
    ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Topo.embed
      (k := m) isOpen_winU hB1o r1 hm
  have htend : Tendsto (fun c : ℝ => Ce * (Real.exp (-(δ * c)) * Real.sqrt (3 * P.toReal)))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun c : ℝ => Real.exp (-(δ * c))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hδ)
    have h2 := (h1.mul_const (Real.sqrt (3 * P.toReal))).const_mul Ce
    rwa [zero_mul, mul_zero] at h2
  obtain ⟨c0, hc0⟩ := eventually_atTop.1 (htend.eventually_le_const hρ)
  refine ⟨max c0 M0 + 3 / 2, fun y hy => ?_⟩
  set c := y 1 - 3 / 2 with hc
  have hcc : c0 ≤ c := by
    have := le_max_left c0 M0
    rw [hc]
    linarith
  have hcM : M0 ≤ c := by
    have := le_max_right c0 M0
    rw [hc]
    linarith
  set z : PlaneCoord := y - (⌊y 0⌋ : ℤ) • planeDir 0 - pt 0 c with hz
  have hzc : z + pt 0 c = y - (⌊y 0⌋ : ℤ) • planeDir 0 := by rw [hz, sub_add_cancel]
  have e00 : (planeDir 0 : PlaneCoord) 0 = 1 := by simp [planeDir]
  have e01 : (planeDir 0 : PlaneCoord) 1 = 0 := by simp [planeDir]
  have hz0 : z 0 = Int.fract (y 0) := by
    have h1 := add_pt_zero z 0 c
    rw [hzc, add_zero] at h1
    rw [← h1, PiLp.sub_apply, PiLp.smul_apply, e00, zsmul_eq_mul, mul_one, Int.fract]
  have hz1 : z 1 = 3 / 2 := by
    have h1 := add_pt_one z 0 c
    rw [hzc, PiLp.sub_apply, PiLp.smul_apply, e01, smul_zero, sub_zero] at h1
    rw [hc] at h1
    linarith
  have hzB : z ∈ B1 := by
    refine ⟨?_, ?_⟩
    · rw [hz0]
      exact ⟨lt_of_lt_of_le (by norm_num) (Int.fract_nonneg _),
        (Int.fract_lt_one _).trans (by norm_num)⟩
    · rw [hz1]
      exact ⟨by norm_num, by norm_num⟩
  have hhy : h y = h (z + pt 0 c) := by
    rw [hzc]
    exact (hper.sub_zsmul_eq _).symm
  rw [hhy, pi_norm_le_iff_of_nonneg hρ.le]
  intro i
  have hw := window_enorm hδ.le hcM hG hfin le_rfl i
  have hsubU : winU ⊆ (fun z => z + pt 0 c) ⁻¹' endStrip M0 := fun z hz =>
    show M0 < (z + pt 0 c) 1 from lt_of_le_of_lt hcM (mem_winU_shift hz).1
  have hcw : ContinuousOn (fun z => h (z + pt 0 c) i) winU :=
    (continuous_apply i).comp_continuousOn
      (hcont.comp (continuous_id.add continuous_const).continuousOn hsubU)
  have h2 := hemb (fun z => h (z + pt 0 c) i) hcw
    (Real.exp (-(δ * c)) * Real.sqrt (3 * P.toReal))
    (mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)) hw.2 z hzB
  rw [Real.norm_eq_abs]
  exact h2.trans (hc0 c hcc)

/-! ### Discs on the compact part -/

theorem isCompact_rect (M : ℝ) :
    IsCompact {y : PlaneCoord | 0 ≤ y 0 ∧ y 0 ≤ 1 ∧ |y 1| ≤ M} := by
  have e00 : (planeDir 0 : PlaneCoord) 0 = 1 := by simp [planeDir]
  have e01 : (planeDir 0 : PlaneCoord) 1 = 0 := by simp [planeDir]
  have e10 : (planeDir 1 : PlaneCoord) 0 = 0 := by simp [planeDir]
  have e11 : (planeDir 1 : PlaneCoord) 1 = 1 := by simp [planeDir]
  set f : ℝ × ℝ → PlaneCoord := fun p => p.1 • planeDir 0 + p.2 • planeDir 1 with hf
  have hf0 : ∀ p, f p 0 = p.1 := fun p => by
    rw [hf]
    simp only [PiLp.add_apply, PiLp.smul_apply, e00, e10, smul_eq_mul, mul_one, mul_zero,
      add_zero]
  have hf1 : ∀ p, f p 1 = p.2 := fun p => by
    rw [hf]
    simp only [PiLp.add_apply, PiLp.smul_apply, e01, e11, smul_eq_mul, mul_one, mul_zero,
      zero_add]
  have hfc : Continuous f :=
    (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)
  have e : {y : PlaneCoord | 0 ≤ y 0 ∧ y 0 ≤ 1 ∧ |y 1| ≤ M} =
      f '' (Icc (0 : ℝ) 1 ×ˢ Icc (-M) M) := by
    ext y
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨(y 0, y 1), ⟨⟨h1, h2⟩, abs_le.1 h3⟩, ?_⟩
      ext i
      fin_cases i
      · exact hf0 _
      · exact hf1 _
    · rintro ⟨p, ⟨h1, h2⟩, rfl⟩
      refine ⟨?_, ?_, ?_⟩
      · rw [hf0]
        exact h1.1
      · rw [hf0]
        exact h1.2
      · rw [hf1]
        exact abs_le.2 h2
  rw [e]
  exact (isCompact_Icc.prod isCompact_Icc).image hfc

/-- The compact part of one period is covered by finitely many discs on whose doubles both maps
stay in fixed charts. -/
theorem exists_disc_cover {x : FloerOperatorDatum}
    (U : FloerCylinderMap x.raw.target x.raw.p x.raw.q) (M : ℝ) :
    ∃ (m : ℕ) (z : Fin m → PlaneCoord) (r : Fin m → ℝ), (∀ j, 0 < r j) ∧
      (∀ j, closedBall (z j) (r j) ⊆
        x.raw.liftMap ⁻¹' (x.raw.localChart (x.raw.liftMap (z j))).source) ∧
      (∀ j, closedBall (z j) (r j) ⊆
        U.outward true ⁻¹' (x.raw.localChart (U.outward true (z j))).source) ∧
      {y : PlaneCoord | 0 ≤ y 0 ∧ y 0 ≤ 1 ∧ |y 1| ≤ M} ⊆ ⋃ j, ball (z j) (r j / 4) := by
  classical
  haveI := x.raw.target.σ.manifold
  set Z := {y : PlaneCoord | 0 ≤ y 0 ∧ y 0 ≤ 1 ∧ |y 1| ≤ M} with hZ
  have hr : ∀ z : PlaneCoord, ∃ r > 0, closedBall z r ⊆
      x.raw.liftMap ⁻¹' (x.raw.localChart (x.raw.liftMap z)).source ∩
        U.outward true ⁻¹' (x.raw.localChart (U.outward true z)).source := by
    intro z
    have h1 : IsOpen (x.raw.liftMap ⁻¹' (x.raw.localChart (x.raw.liftMap z)).source) :=
      (isOpen_extChartAt_source (I := x.raw.target.I) (x.raw.liftMap z)).preimage
        (outward_cont x.raw.map true)
    have h2 : IsOpen (U.outward true ⁻¹' (x.raw.localChart (U.outward true z)).source) :=
      (isOpen_extChartAt_source (I := x.raw.target.I) (U.outward true z)).preimage
        (outward_cont U true)
    have hz : z ∈ x.raw.liftMap ⁻¹' (x.raw.localChart (x.raw.liftMap z)).source ∩
        U.outward true ⁻¹' (x.raw.localChart (U.outward true z)).source :=
      ⟨mem_extChartAt_source (I := x.raw.target.I) (x.raw.liftMap z),
        mem_extChartAt_source (I := x.raw.target.I) (U.outward true z)⟩
    exact nhds_basis_closedBall.mem_iff.1 ((h1.inter h2).mem_nhds hz)
  choose r hr0 hrs using hr
  obtain ⟨t, ht⟩ := (isCompact_rect M).elim_finite_subcover
    (fun z : PlaneCoord => ball z (r z / 4)) (fun _ => isOpen_ball)
    (fun y _ => mem_iUnion.2 ⟨y, mem_ball_self (by have := hr0 y; positivity)⟩)
  set e := t.equivFin with he
  refine ⟨t.card, fun j => (e.symm j : PlaneCoord), fun j => r (e.symm j : PlaneCoord),
    fun j => hr0 _, fun j => (hrs _).trans inter_subset_left,
    fun j => (hrs _).trans inter_subset_right, fun y hy => ?_⟩
  obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.1 (ht hy)
  refine mem_iUnion.2 ⟨e ⟨i, hi⟩, ?_⟩
  simpa only [Equiv.symm_apply_apply] using hyi

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Compact
