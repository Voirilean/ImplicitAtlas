import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Cokernel.Partition

/-!
# The global sources of the parametrix

The three kinds of local solutions (in a disc of the compact part, in a disc of an end near the
collar, in a disc of an end far from the collar) give elements of the weighted source, and their
images under the operator are computed on all charts and all ends.
-/

noncomputable section
namespace ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Cokernel
open ImplicitAtlas.Full.EL MeasureTheory Filter Set Matrix Metric KernelRange
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization
open scoped ENNReal Topology ContDiff Manifold Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {D : CylindricalEllipticData ι} {k : ℕ} {δb δm : ℝ}

/-! ### Weak equations -/

theorem weak_zero (P : ChartFirstOrder ι) {U : Set PlaneCoord} (hU : IsOpen U)
    (hP : P.SmoothEllipticOn U) {u η : PlaneCoord → ι → ℝ} (h : P.WeakEquation U u η)
    (hu : u =ᵐ[volume.restrict U] 0) : η =ᵐ[volume.restrict U] 0 := by
  have h2 := ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.weakEquation_congr
    P hU h (u' := 0) (η' := η) hu EventuallyEq.rfl
  have h3 := ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.weakEquation_smul P 0 h2
  rw [zero_smul, zero_smul] at h3
  exact ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.weakEquation_unique P hU h2 h3

theorem weak_of_jet (P : ChartFirstOrder ι) {U : Set PlaneCoord} (hU : IsOpen U)
    (hP : P.SmoothEllipticOn U) {v h : PlaneCoord → ι → ℝ} {G : ι → ℕ × ℕ → PlaneCoord → ℝ}
    {m : ℕ} (hm : 1 ≤ m) (hG : ∀ i, IsWordJet univ m (fun y => v y i) (G i))
    (heq : ∀ᵐ y ∂volume.restrict U,
      P.onJet y (v y) (fun d i => G i (if d = 0 then (1, 0) else (0, 1)) y) = h y) :
    P.WeakEquation U v h := by
  refine weakEquation_of_weakDeriv P hU hP v
    (fun d y i => G i (if d = 0 then (1, 0) else (0, 1)) y) h (fun d i => ?_)
    (heq.mono fun y hy => hy.symm)
  have h1 := jet_first hU (jet_restrict_set isOpen_univ hU (subset_univ _) (hG i)) hm
  fin_cases d
  · exact h1.1
  · exact h1.2

/-! ### Periodization -/

theorem shift_unique {x y : PlaneCoord} {r : ℝ} (hr8 : r ≤ 1 / 8) {n m : ℤ}
    (h : |(y + (n : ℝ) • planeDir 0 - x : PlaneCoord) 0| < 3 / 4)
    (h' : y + (m : ℝ) • planeDir 0 ∈ closedBall x (3 * r / 4)) : m = n := by
  have e : ∀ c : ℝ, (y + c • planeDir 0 - x : PlaneCoord) 0 = y 0 + c - x 0 := fun c => by
    have : (y + c • planeDir 0 - x : PlaneCoord) 0 = (y + c • planeDir 0 : PlaneCoord) 0 - x 0 :=
      rfl
    rw [this, shift_coord]
  rw [mem_closedBall, dist_eq_norm] at h'
  have h1 := (abs_coord_le (y + (m : ℝ) • planeDir 0 - x) 0).trans h'
  rw [e] at h h1
  obtain ⟨h2, h3⟩ := abs_lt.1 h
  obtain ⟨h4, h5⟩ := abs_le.1 h1
  have k1 : ((m - n : ℤ) : ℝ) < 1 := by
    push_cast
    linarith
  have k2 : (-1 : ℝ) < ((m - n : ℤ) : ℝ) := by
    push_cast
    linarith
  have k3 : m - n < 1 := by exact_mod_cast k1
  have k4 : -1 < m - n := by exact_mod_cast k2
  omega

theorem per_eq_shift {f : PlaneCoord → ι → ℝ} {x y : PlaneCoord} {r : ℝ} (hr8 : r ≤ 1 / 8)
    (hf : ∀ z ∉ closedBall x (3 * r / 4), f z = 0) {n : ℤ}
    (h : |(y + (n : ℝ) • planeDir 0 - x : PlaneCoord) 0| < 3 / 4) :
    per f y = f (y + (n : ℝ) • planeDir 0) := by
  funext i
  unfold per
  refine tsum_eq_single n fun m hm => ?_
  rw [hf _ (fun h' => hm (shift_unique hr8 h h')), Pi.zero_apply]

theorem per_zero {f : PlaneCoord → ι → ℝ} {y : PlaneCoord}
    (h : ∀ n : ℤ, f (y + (n : ℝ) • planeDir 0) = 0) : per f y = 0 := by
  funext i
  have h0 : ∀ n : ℤ, f (y + (n : ℝ) • planeDir 0) i = 0 := fun n => by rw [h n]; rfl
  unfold per
  simp only [h0, tsum_zero]
  rfl

theorem near_of_ball {x z : PlaneCoord} {r : ℝ} (hr8 : r ≤ 1 / 8) (hr : 0 < r)
    (h : z ∈ closedBall x r) : |(z - x : PlaneCoord) 0| < 3 / 4 := by
  rw [mem_closedBall, dist_eq_norm] at h
  exact lt_of_le_of_lt ((abs_coord_le _ 0).trans h) (by linarith)

theorem per_weight (e : D.E) (ρ : ℝ) (v : PlaneCoord → ι → ℝ) (y : PlaneCoord) :
    per (fun y => Real.exp (ρ * (D.endData e).region.distance y) • v y) y =
      Real.exp (ρ * (D.endData e).region.distance y) • per v y := by
  funext i
  unfold per
  simp only [Pi.smul_apply, smul_eq_mul, distance_int]
  exact tsum_mul_left

theorem per_jet {x : PlaneCoord} {r : ℝ} (hr : 0 < r) (hr8 : r ≤ 1 / 8)
    {v : PlaneCoord → ι → ℝ} (hv : ∀ y ∉ closedBall x (3 * r / 4), v y = 0)
    {G : ι → ℕ × ℕ → PlaneCoord → ℝ}
    (hG0 : ∀ i ab, ∀ y ∉ closedBall x (3 * r / 4), G i ab y = 0) {m : ℕ}
    (hj : ∀ i, IsWordJet univ m (fun y => v y i) (G i)) (i : ι) :
    IsWordJet univ m (fun y => per v y i)
      (fun ab y => per (fun z j => G j ab z) y i) := by
  intro ab hab
  set V : ℤ → Set PlaneCoord := fun n => {z | |z 0 + n - x 0| < 3 / 4} with hV
  have hVo : ∀ n, IsOpen (V n) := fun n =>
    isOpen_lt (((continuous_coord 0).add continuous_const).sub continuous_const).abs
      continuous_const
  have hcov : ∀ z : PlaneCoord, ∃ n, z ∈ V n := by
    intro z
    refine ⟨round (x 0 - z 0), ?_⟩
    have h1 := abs_sub_round (x 0 - z 0)
    show |z 0 + (round (x 0 - z 0) : ℝ) - x 0| < 3 / 4
    rw [abs_sub_comm] at h1
    have e : z 0 + (round (x 0 - z 0) : ℝ) - x 0 = (round (x 0 - z 0) : ℝ) - (x 0 - z 0) := by
      ring
    rw [e]
    exact lt_of_le_of_lt h1 (by norm_num)
  have hVn : ∀ n : ℤ, ∀ z ∈ V n, |(z + (n : ℝ) • planeDir 0 - x : PlaneCoord) 0| < 3 / 4 := by
    intro n z hz
    have : (z + (n : ℝ) • planeDir 0 - x : PlaneCoord) 0 =
        (z + (n : ℝ) • planeDir 0 : PlaneCoord) 0 - x 0 := rfl
    rw [this, shift_coord]
    exact hz
  have h : ∀ n : ℤ, chartWeakDerivWord (V n) (chartDirectionWord ab) (fun y => per v y i)
      (fun y => G i ab (y + (n : ℝ) • planeDir 0)) := by
    intro n
    have h0 := word_translate isOpen_univ ((n : ℝ) • planeDir 0) (fun _ => by simp) _
      (hj i ab hab)
    have h1 := word_restrict isOpen_univ (hVo n) (subset_univ _) _ _ _ h0
    have heq : (fun z => v (z + (n : ℝ) • planeDir 0) i) =ᵐ[volume.restrict (V n)]
        fun z => per v z i :=
      (ae_restrict_mem (hVo n).measurableSet).mono fun z hz =>
        (congrFun (per_eq_shift hr8 hv (hVn n z hz)) i).symm
    exact (chartWeakDerivWord_congr (V n) _ heq _).1 h1
  obtain ⟨H, hH, hHV⟩ := glue_word V hVo hcov (fun y => per v y i) (chartDirectionWord ab)
    (fun n y => G i ab (y + (n : ℝ) • planeDir 0)) h
  refine word_target hH ?_
  rw [Measure.restrict_univ]
  have h1 : ∀ᵐ y : PlaneCoord, ∀ n : ℤ, y ∈ V n → H y = G i ab (y + (n : ℝ) • planeDir 0) :=
    ae_all_iff.2 fun n => (ae_restrict_iff' (hVo n).measurableSet).1 (hHV n)
  filter_upwards [h1] with y hy
  obtain ⟨n, hn⟩ := hcov y
  rw [hy n hn]
  have h2 := per_eq_shift (f := fun z j => G j ab z) hr8
    (fun z hz => funext fun j => hG0 j ab z hz) (hVn n y hn)
  exact (congrFun h2 i).symm

/-! ### Periodicity on the strip -/

theorem strip_shift (e : D.E) (y : PlaneCoord) (c : ℝ) :
    y + c • planeDir 0 ∈ (D.endData e).region.strip ↔ y ∈ (D.endData e).region.strip := by
  rw [strip_eq]
  show 0 < (D.endData e).region.distance (y + c • planeDir 0) ↔
    0 < (D.endData e).region.distance y
  rw [distance_shift]

theorem ext_shift (e : D.E) {w ε : ℝ} {y : PlaneCoord}
    (hy : y ∈ (D.endData e).region.extCollarStrip w ε) (c : ℝ) :
    y + c • planeDir 0 ∈ (D.endData e).region.extCollarStrip w ε := by
  refine ⟨?_, ?_⟩ <;> rw [distance_shift]
  exacts [hy.1, hy.2]

theorem int_periodic {α : Type*} {S : Set PlaneCoord}
    (hS : ∀ y ∈ S, ∀ c : ℝ, y + c • planeDir 0 ∈ S) {f : PlaneCoord → α}
    (hp : ∀ y ∈ S, f (y + planeDir 0) = f y) {y : PlaneCoord} (hy : y ∈ S) (n : ℤ) :
    f (y + (n : ℝ) • planeDir 0) = f y := by
  refine Int.induction_on n ?_ (fun i ih => ?_) (fun i ih => ?_)
  · rw [Int.cast_zero, zero_smul, add_zero]
  · have h1 := hp _ (hS y hy ((i : ℤ) : ℝ))
    have e1 : y + (((i : ℤ) + 1 : ℤ) : ℝ) • planeDir 0 =
        y + ((i : ℤ) : ℝ) • planeDir 0 + planeDir 0 := by
      rw [Int.cast_add, Int.cast_one, add_smul, one_smul, add_assoc]
    rw [e1, h1]
    exact ih
  · have h1 := hp _ (hS y hy ((-(i : ℤ) - 1 : ℤ) : ℝ))
    have e1 : y + ((-(i : ℤ) - 1 : ℤ) : ℝ) • planeDir 0 + planeDir 0 =
        y + ((-(i : ℤ) : ℤ) : ℝ) • planeDir 0 := by
      rw [Int.cast_sub, Int.cast_one, sub_smul, one_smul]
      abel
    rw [e1] at h1
    rw [← h1]
    exact ih

theorem frame_int (e : D.E) {w ε : ℝ} {α : Type*} {Fr : PlaneCoord → α}
    (hp : ∀ y ∈ (D.endData e).region.extCollarStrip w ε, Fr (y + planeDir 0) = Fr y)
    {y : PlaneCoord} (hy : y ∈ (D.endData e).region.extCollarStrip w ε) (n : ℤ) :
    Fr (y + (n : ℝ) • planeDir 0) = Fr y :=
  int_periodic (fun _ h c => ext_shift e h c) hp hy n

theorem op_int (hD : D.Admissible k δb δm) (e : D.E) {y : PlaneCoord}
    (hy : y ∈ (D.endData e).region.strip) (n : ℤ) :
    (∀ d, (D.endData e).op.A (y + (n : ℝ) • planeDir 0) d = (D.endData e).op.A y d) ∧
      (D.endData e).op.B (y + (n : ℝ) • planeDir 0) = (D.endData e).op.B y :=
  ⟨fun d => int_periodic (fun _ h c => (strip_shift e _ c).2 h)
    (f := fun y => (D.endData e).op.A y d) (fun z hz => (hD.ends e).periodic_A z hz d) hy n,
  int_periodic (fun _ h c => (strip_shift e _ c).2 h) (hD.ends e).periodic_B hy n⟩

theorem ae_periodic_int (e : D.E) {f : PlaneCoord → ℝ}
    (h : IsEndPeriodic (D.endData e).region f) :
    ∀ᵐ y ∂volume.restrict (D.endData e).region.strip,
      ∀ n : ℤ, f (y + (n : ℝ) • planeDir 0) = f y := by
  set S : Set PlaneCoord := (D.endData e).region.strip with hS
  have hSo : IsOpen S := (D.endData e).region.isOpen_strip
  have hinv : ∀ (y : PlaneCoord) (c : ℝ), y + c • planeDir 0 ∈ S ↔ y ∈ S := strip_shift e
  have hind : (fun y => S.indicator f (y + planeDir 0)) =ᵐ[volume] S.indicator f := by
    have h1 := (ae_restrict_iff' hSo.measurableSet).1 h
    filter_upwards [h1] with y hy
    have h2 := hinv y 1
    rw [one_smul] at h2
    by_cases hy' : y ∈ S
    · rw [indicator_of_mem hy', indicator_of_mem (h2.2 hy')]
      exact hy hy'
    · rw [indicator_of_not_mem hy', indicator_of_not_mem (fun h => hy' (h2.1 h))]
  have h3 : ∀ᵐ y : PlaneCoord, ∀ n : ℤ,
      S.indicator f (y + (n : ℝ) • planeDir 0) = S.indicator f y :=
    ae_all_iff.2 fun n => ae_shift_int hind n
  filter_upwards [ae_restrict_of_ae h3, ae_restrict_mem hSo.measurableSet] with y h4 h5 n
  have h6 := h4 n
  rwa [indicator_of_mem ((hinv y _).2 h5), indicator_of_mem h5] at h6

/-! ### Norm bounds -/

theorem smooth_cut {U K : Set PlaneCoord} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (m : ℕ) (hm : 1 ≤ m) {om : PlaneCoord → ℝ} (hom : ContDiff ℝ ∞ om)
    (h0 : ∀ y ∉ K, om y = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : PlaneCoord → ι → ℝ, IsChartSobolevVec U m 2 h →
      IsChartSobolevVec univ m 2 (fun y => om y • h y) ∧
        chartSobolevNormVec univ m 2 (fun y => om y • h y) ≤
          C * chartSobolevNormVec U m 2 h := by
  obtain ⟨Kb, Kb0, hKb⟩ := derBound_test (fun r => contDiff_infty.1 hom r)
    (HasCompactSupport.intro hK h0) m
  have om_s : SmoothOnAll U om := fun r => (contDiff_infty.1 hom r).contDiffOn
  set I : ℝ := ((chartMultiIndices m).card : ℝ) with hI
  have I0 : 0 ≤ I := Nat.cast_nonneg _
  have K0 : 0 ≤ 2 ^ m * Kb := mul_nonneg (pow_nonneg zero_le_two _) Kb0
  refine ⟨I * (2 ^ m * Kb * I), mul_nonneg I0 (mul_nonneg K0 I0), fun h hh => ?_⟩
  have key : ∀ i, IsChartSobolev univ m 2 (fun y => om y * h y i) ∧
      chartSobolevNorm univ m 2 (fun y => om y * h y i) ≤
        I * (2 ^ m * Kb * I) * chartSobolevNorm U m 2 (fun y => h y i) := by
    intro i
    obtain ⟨G, hG⟩ := hh i
    have hj : IsWordJet U m (fun y => h y i) G := fun ab hab => (hG ab hab).1
    have hjm := hj.mul hU om_s
    set N : ℝ := chartSobolevNorm U m 2 (fun y => h y i) with hN
    have N0 : 0 ≤ N := ENNReal.toReal_nonneg
    have hF : ∀ ab ∈ chartMultiIndices m,
        Memℒp (evalTerms (termsXY om ab.2 ab.1) G) 2 (volume.restrict U) ∧
          (eLpNorm (evalTerms (termsXY om ab.2 ab.1) G) 2 (volume.restrict U)).toReal ≤
            2 ^ m * Kb * I * N := by
      intro ab hab
      have habm : ab.1 + ab.2 ≤ m := extMem_idx.mp hab
      have h1 := lp_le_sum (chartMultiIndices m) G (volume.restrict U)
        (fun cd hcd => (hG cd hcd).2) (K := 2 ^ m * Kb) K0
        (E := evalTerms (termsXY om ab.2 ab.1) G)
        (jet_meas hU hm hjm ab habm)
        ((ae_restrict_mem hU.measurableSet).mono fun y hy =>
          terms_bound hU om_s habm hy Kb0 (fun r hr => hKb r hr y) G)
      refine ⟨h1.1, h1.2.trans ?_⟩
      rw [mul_assoc (2 ^ m * Kb) I N]
      refine mul_le_mul_of_nonneg_left ?_ K0
      refine (Finset.sum_le_sum (g := fun _ => N) fun cd hcd =>
        (le_cnorm hU (hh i) hj hcd).2).trans (le_of_eq ?_)
      rw [Finset.sum_const, nsmul_eq_mul]
    have hmem : HasChartWeakJet U m 2 (fun y => om y * h y i)
        (fun ab => evalTerms (termsXY om ab.2 ab.1) G) := fun ab hab =>
      ⟨hjm ab hab, (hF ab hab).1⟩
    have hu := jet_univ hU hK.isClosed hKU hmem fun y hy => by
      show om y * h y i = 0
      rw [h0 y hy, zero_mul]
    refine ⟨⟨_, hu⟩, (cnorm_le_sum isOpen_univ hu).trans ?_⟩
    have h2 : ∀ ab ∈ chartMultiIndices m,
        (eLpNorm (K.indicator (evalTerms (termsXY om ab.2 ab.1) G)) 2
          (volume.restrict univ)).toReal ≤ 2 ^ m * Kb * I * N := by
      intro ab hab
      refine le_trans (ENNReal.toReal_mono (hF ab hab).1.eLpNorm_ne_top ?_) (hF ab hab).2
      rw [Measure.restrict_univ, eLpNorm_indicator_eq_eLpNorm_restrict hK.measurableSet]
      exact eLpNorm_mono_measure _ (Measure.restrict_mono hKU le_rfl)
    refine (Finset.sum_le_sum h2).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul, hI]
    ring
  refine ⟨fun i => (key i).1, ?_⟩
  unfold chartSobolevNormVec
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => (key i).2

theorem end_ball (e : D.E) {m : ℕ} (hm : 1 ≤ m) {x : PlaneCoord} {r : ℝ}
    (hsub : closedBall x r ⊆ (D.endData e).region.strip) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ w : PlaneCoord → ι → ℝ,
      IsEndSobolevVec (D.endData e).region m w →
      IsChartSobolevVec (ball x r) m 2 w ∧
        chartSobolevNormVec (ball x r) m 2 w ≤
          M * endSobolevNormVec (D.endData e).region m w := by
  obtain ⟨M, M0, h⟩ := end_local (D.endData e).direction (D.endData e).start hm
    (isCompact_closedBall x r) hsub isOpen_ball ball_subset_closedBall
  refine ⟨M, M0, fun w hw => ⟨fun i => (h _ (hw i)).1, ?_⟩⟩
  unfold chartSobolevNormVec endSobolevNormVec
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => (h _ (hw i)).2

/-! ### Pull back of almost everywhere statements to a disc of the collar -/

theorem ae_push (hD : D.Admissible k δb δm) (e : D.E) {w ε : ℝ} (hg : Gluing D e w ε) {y₀ : PlaneCoord} {r : ℝ}
    {τ : PlaneCoord → PlaneCoord} (hb : BallChart D e y₀ r τ)
    (hball : ball y₀ r ⊆ (D.endData e).region.extCollarStrip w ε)
    (hpos : ∀ y ∈ ball y₀ r, 0 < (D.endData e).region.distance y) {Q : PlaneCoord → Prop}
    (h : ∀ᵐ y ∂volume.restrict (D.endData e).collar, Q y) :
    ∀ᵐ z ∂volume.restrict (D.puncturedTarget (D.endData e).chartIdx),
      z ∈ (D.endData e).change '' ball y₀ r →
        τ z ∈ ball y₀ r ∧ τ z ∈ (D.endData e).collar ∧ (D.endData e).change (τ z) = z ∧
          Q (τ z) := by
  set N : Set PlaneCoord := {y | (y ∈ ball y₀ r ∧ y ∈ (D.endData e).collar) ∧ ¬Q y} with hNd
  have hN : volume N = 0 := by
    have h1 := (ae_restrict_iff' (D.endData e).isOpen_collar.measurableSet).1 h
    refine measure_mono_null ?_ (ae_iff.1 h1)
    intro y hy hh
    exact hy.2 (hh hy.1.2)
  have himg : volume ((D.endData e).change '' N) = 0 := by
    refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume ?_ hN
    refine ((hg.smooth 1).differentiableOn le_rfl).mono fun y hy => hball hy.1.1
  rw [ae_restrict_iff' (isOpen_punctured hD _).measurableSet]
  filter_upwards [compl_mem_ae_iff.2 himg] with z hz hzP hzi
  obtain ⟨y, hy, rfl⟩ := hzi
  rw [hb.left y hy]
  have hyd : (D.endData e).region.distance y < w := by
    by_contra hc
    exact hzP.2 (mem_iUnion.2 ⟨e, _, (hg.excised y (hball hy)).2 (not_lt.1 hc), rfl⟩)
  have hyc : y ∈ (D.endData e).collar := by
    rw [hg.collar_eq]
    exact ⟨hpos y hy, hyd⟩
  refine ⟨hy, hyc, rfl, ?_⟩
  by_contra hq
  exact hz ⟨y, ⟨⟨hy, hyc⟩, hq⟩, rfl⟩

/-! ### The three kinds of sources -/

theorem pull_weight (e : D.E) (w ε : ℝ) (a : D.A) (T : BundleCocycle D.S ι)
    (Fr : PlaneCoord → Matrix ι ι ℝ) (ρ ρ' : ℝ) (h : PlaneCoord → ι → ℝ) (y : PlaneCoord) :
    Real.exp (ρ' * (D.endData e).region.distance y) • pull D e w ε a T Fr ρ h y =
      pull D e w ε a T Fr (ρ' + ρ) h y := by
  unfold pull
  split_ifs
  · rw [smul_smul, ← Real.exp_add, add_mul]
  · rw [smul_zero]

theorem pull_zero (e : D.E) (w ε : ℝ) (a : D.A) (T : BundleCocycle D.S ι)
    (Fr : PlaneCoord → Matrix ι ι ℝ) (ρ : ℝ) {h : PlaneCoord → ι → ℝ} {K : Set PlaneCoord}
    (h0 : ∀ z ∉ K, h z = 0) {b : ℝ}
    (hav : ∀ y, b ≤ (D.endData e).region.distance y → (D.endData e).region.distance y < w →
      (D.S.chart (D.endData e).chartIdx).symm ((D.endData e).change y) ∉
        (D.S.chart a).symm '' K) {y : PlaneCoord} (hy : b ≤ (D.endData e).region.distance y) :
    pull D e w ε a T Fr ρ h y = 0 := by
  unfold pull
  split_ifs with h1
  · rw [section_zero a _ T h0 (hav y hy h1.2), Matrix.mulVec_zero, smul_zero]
  · rfl

theorem avoid_of_core {w : D.E → ℝ} {a : D.A} {x : PlaneCoord} {r : ℝ} (hr : 0 < r)
    (hav : ∀ y ∈ closedBall x r, ∀ e,
      (D.S.chart a).symm y ∉ capSupp D e (w e) (3 * w e / 4)) (e : D.E) :
    ∀ y, 3 * w e / 4 ≤ (D.endData e).region.distance y →
      (D.endData e).region.distance y < w e →
      (D.S.chart (D.endData e).chartIdx).symm ((D.endData e).change y) ∉
        (D.S.chart a).symm '' closedBall x (3 * r / 4) := by
  rintro y h1 h2 ⟨z, hz, hzy⟩
  have h3 := hav z (closedBall_subset_closedBall (by linarith) hz) e
  rw [hzy] at h3
  exact h3 ⟨(D.endData e).change y, Or.inr ⟨y, ⟨h1, h2.le⟩, rfl⟩, rfl⟩

theorem section_self (a : D.A) (T : BundleCocycle D.S ι) (v : PlaneCoord → ι → ℝ)
    {z : PlaneCoord} (hz : z ∈ (D.S.chart a).target) : chartSection D a T v a z = v z := by
  unfold chartSection
  rw [if_pos ((D.S.chart a).map_target hz), T.trans_self a _ ((D.S.chart a).map_target hz),
    Matrix.one_mulVec, (D.S.chart a).right_inv hz]

theorem core_source (hD : D.Admissible k δb δm) {w ε : D.E → ℝ}
    (hg : ∀ e, Gluing D e (w e) (ε e)) (a : D.A) {x : PlaneCoord} {r : ℝ} (hr : 0 < r)
    (hsub : closedBall x r ⊆ D.puncturedCore a)
    (hav : ∀ y ∈ closedBall x r, ∀ e,
      (D.S.chart a).symm y ∉ capSupp D e (w e) (3 * w e / 4))
    {v : PlaneCoord → ι → ℝ} (v0 : ∀ y ∉ closedBall x (3 * r / 4), v y = 0)
    (hv : IsChartSobolevVec univ k 2 v) {s : SrcTuple D}
    (hs : s = (chartSection D a D.src v, 0, fun e => pull D e (w e) (ε e) a D.src
      (D.endData e).srcFrame (D.endWeight δb δm e) v)) :
    s ∈ srcSections D k δb δm ∧ ∀ e, srcEndExpr D δb δm s e =
      pull D e (w e) (ε e) a D.src (D.endData e).srcFrame 0 v := by
  subst hs
  have hsub' : closedBall x (3 * r / 4) ⊆ closedBall x r :=
    closedBall_subset_closedBall (by linarith)
  have hKa : closedBall x (3 * r / 4) ⊆ (D.S.chart a).target := fun y hy =>
    (D.S.relCompact_core a).2 (subset_closure (hsub (hsub' hy)).1)
  have h1 : ∀ e, srcEndExpr D δb δm (chartSection D a D.src v, 0,
      fun e => pull D e (w e) (ε e) a D.src (D.endData e).srcFrame (D.endWeight δb δm e) v) e =
      pull D e (w e) (ε e) a D.src (D.endData e).srcFrame 0 v := by
    intro e
    funext y
    unfold srcEndExpr
    dsimp only
    rw [pull_weight, neg_add_cancel, Pi.zero_apply, zero_add]
  refine ⟨⟨⟨chartSection_compatible hD a D.src v, fun c => ?_⟩, fun _ _ => rfl, fun e => ?_,
    fun e => ?_⟩, h1⟩
  · obtain ⟨C, -, h⟩ := section_push hD hD.smoothSrc a c k (isCompact_closedBall _ _) hKa
    exact (h v v0 hv).1
  · have hw := (hg e).w_pos
    obtain ⟨C, -, h⟩ := pull_bound hD e (hg e) a hD.smoothSrc (D.endData e).srcFrame
      (hg e).src_smooth (hg e).src_unit (hg e).src_per (D.endWeight δb δm e) k
      (isCompact_closedBall _ _) hKa (3 * w e / 4) (by linarith) (by linarith)
      (avoid_of_core hr hav e)
    exact (h v v0 hv).1
  · refine ae_restrict_of_forall_mem (D.endData e).isOpen_collar.measurableSet fun y hy => ?_
    rw [h1 e]
    rw [(hg e).collar_eq] at hy
    have hε := (hg e).ε_pos
    have hc : -ε e < (D.endData e).region.distance y ∧ (D.endData e).region.distance y < w e :=
      ⟨by linarith [hy.1], hy.2⟩
    have hext : y ∈ (D.endData e).region.extCollarStrip (w e) (ε e) :=
      ⟨hc.1, by linarith [hy.2]⟩
    unfold pull
    rw [if_pos hc, zero_mul, Real.exp_zero, one_smul, Matrix.mulVec_mulVec,
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 ((hg e).src_unit y hext)), one_mulVec]

theorem core_identify (hD : D.Admissible k δb δm) {w ε : D.E → ℝ}
    (hg : ∀ e, Gluing D e (w e) (ε e)) (a : D.A) {x : PlaneCoord} {r : ℝ} (hr : 0 < r)
    (hsub : closedBall x r ⊆ D.puncturedCore a)
    (hav : ∀ y ∈ closedBall x r, ∀ e,
      (D.S.chart a).symm y ∉ capSupp D e (w e) (3 * w e / 4))
    {v h : PlaneCoord → ι → ℝ} (v0 : ∀ y ∉ closedBall x (3 * r / 4), v y = 0)
    (h0 : ∀ y ∉ closedBall x (3 * r / 4), h y = 0) {G : ι → ℕ × ℕ → PlaneCoord → ℝ}
    (hG : ∀ i, HasChartWeakJet univ k 2 (fun y => v y i) (G i))
    (heq : ∀ᵐ y : PlaneCoord, (D.op a).onJet y (v y)
      (fun d i => G i (if d = 0 then (1, 0) else (0, 1)) y) = h y)
    {s : SrcTuple D}
    (hs : s = (chartSection D a D.src v, 0, fun e => pull D e (w e) (ε e) a D.src
      (D.endData e).srcFrame (D.endWeight δb δm e) v))
    {θ : TgtTuple D} (hθm : θ ∈ tgtSections D k δb δm) (hθ : IsWeakImage D δb δm s θ) :
    (∀ b, θ.1 b =ᵐ[volume.restrict (D.puncturedTarget b)] chartSection D a D.tgt h b) ∧
      ∀ e, θ.2 e =ᵐ[volume.restrict (D.endData e).region.strip]
        pull D e (w e) (ε e) a D.tgt (D.endData e).tgtFrame 0 h := by
  have hk6 : 6 ≤ k := hD.order
  have hsub' : closedBall x (3 * r / 4) ⊆ closedBall x r :=
    closedBall_subset_closedBall (by linarith)
  have hKa : closedBall x (3 * r / 4) ⊆ (D.S.chart a).target := fun y hy =>
    (D.S.relCompact_core a).2 (subset_closure (hsub (hsub' hy)).1)
  have hv : IsChartSobolevVec univ k 2 v := fun i => ⟨G i, hG i⟩
  obtain ⟨-, hexpr⟩ := core_source hD hg a hr hsub hav v0 hv hs
  have hs1 : s.1 = chartSection D a D.src v := by rw [hs]
  have hUo := isOpen_punctured hD a
  have ha : θ.1 a =ᵐ[volume.restrict (D.puncturedTarget a)] h := by
    have w1 : (D.op a).WeakEquation (D.puncturedTarget a) v h :=
      weak_of_jet (D.op a) hUo
        (ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.core_smooth hD a)
        (m := k) (by omega) (fun i ab hab => (hG i ab hab).1) (ae_restrict_of_ae heq)
    have hu : s.1 a =ᵐ[volume.restrict (D.puncturedTarget a)] v := by
      refine (ae_restrict_mem hUo.measurableSet).mono fun z hz => ?_
      rw [hs1]
      exact section_self a D.src v hz.1
    have w2 := ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.weakEquation_congr
      (D.op a) hUo (hθ.1 a) hu EventuallyEq.rfl
    exact ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.weakEquation_unique
      (D.op a) hUo w2 w1
  have first : ∀ b, θ.1 b =ᵐ[volume.restrict (D.puncturedTarget b)]
      chartSection D a D.tgt h b := fun b =>
    identify hD a (isCompact_closedBall _ _) hKa v0 h0 hs1 hθm hθ ha b
  refine ⟨first, fun e => ?_⟩
  have hw := (hg e).w_pos
  have hε := (hg e).ε_pos
  set A : Set PlaneCoord := (D.endData e).collar with hA
  set B : Set PlaneCoord := {y | 3 * w e / 4 < (D.endData e).region.distance y} with hB
  have dc := (contDiff_distance (D := D) e).continuous
  have hBo : IsOpen B := isOpen_lt continuous_const dc
  have hBs : B ⊆ (D.endData e).region.strip := by
    intro y hy
    rw [strip_eq]
    exact lt_trans (show (0:ℝ) < 3 * w e / 4 by linarith) hy
  have hcov : (D.endData e).region.strip ⊆ A ∪ B := by
    intro y hy
    rw [strip_eq] at hy
    by_cases h : (D.endData e).region.distance y < w e
    · refine Or.inl ?_
      show y ∈ (D.endData e).collar
      rw [(hg e).collar_eq]
      exact ⟨hy, h⟩
    · exact Or.inr (show 3 * w e / 4 < (D.endData e).region.distance y by
        linarith [not_lt.1 h])
  have eA : θ.2 e =ᵐ[volume.restrict A] pull D e (w e) (ε e) a D.tgt (D.endData e).tgtFrame 0 h := by
    have h1 := ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.ae_pullback_collar hD e
      (first (D.endData e).chartIdx)
    have h2 := hθm.2.2 e
    filter_upwards [h1, h2, ae_restrict_mem (D.endData e).isOpen_collar.measurableSet]
      with y k1 k2 hy'
    have hy : y ∈ (D.endData e).collar := hy'
    rw [(hg e).collar_eq] at hy
    have hc : -ε e < (D.endData e).region.distance y ∧ (D.endData e).region.distance y < w e :=
      ⟨by linarith [hy.1], hy.2⟩
    have hext : y ∈ (D.endData e).region.extCollarStrip (w e) (ε e) :=
      ⟨hc.1, by linarith [hy.2]⟩
    unfold pull
    rw [if_pos hc, zero_mul, Real.exp_zero, one_smul, ← k1, k2, Matrix.mulVec_mulVec,
      nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 ((hg e).tgt_unit y hext)), one_mulVec]
  have eB : θ.2 e =ᵐ[volume.restrict B] pull D e (w e) (ε e) a D.tgt (D.endData e).tgtFrame 0 h := by
    have h1 := weakEquation_mono (D.endData e).op (D.endData e).region.isOpen_strip hBs
      (hθ.2 e)
    have hz : ∀ (T : BundleCocycle D.S ι) (Fr : PlaneCoord → Matrix ι ι ℝ)
        (f : PlaneCoord → ι → ℝ), (∀ y ∉ closedBall x (3 * r / 4), f y = 0) →
        ∀ y ∈ B, pull D e (w e) (ε e) a T Fr 0 f y = 0 := by
      intro T Fr f f0 y hy
      exact pull_zero e (w e) (ε e) a T Fr 0 f0 (avoid_of_core hr hav e)
        (show 3 * w e / 4 ≤ (D.endData e).region.distance y from le_of_lt hy)
    have h2 := weak_zero (D.endData e).op hBo
      (ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.smoothElliptic_mono
        (ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.end_smooth hD e) hBs) h1
      ((ae_restrict_mem hBo.measurableSet).mono fun y hy => by
        rw [hexpr e]
        exact hz _ _ v v0 y hy)
    filter_upwards [h2, ae_restrict_mem hBo.measurableSet] with y k1 hy
    rw [k1, hz _ _ h h0 y hy]
    rfl
  have h3 := (ae_restrict_union_iff A B (fun y => θ.2 e y =
    pull D e (w e) (ε e) a D.tgt (D.endData e).tgtFrame 0 h y)).2 ⟨eA, eB⟩
  exact ae_restrict_of_ae_restrict_of_subset hcov h3

/-- The image on an end of a source whose expression there is a periodized function. -/
theorem end_image (hD : D.Admissible k δb δm) (e : D.E) {y₀ : PlaneCoord} {r : ℝ} (hr : 0 < r)
    (hr8 : r ≤ 1 / 8) {v h : PlaneCoord → ι → ℝ}
    (v0 : ∀ y ∉ closedBall y₀ (3 * r / 4), v y = 0)
    (h0 : ∀ y ∉ closedBall y₀ (3 * r / 4), h y = 0) {G : ι → ℕ × ℕ → PlaneCoord → ℝ}
    (hG : ∀ i, HasChartWeakJet univ k 2 (fun y => v y i) (G i))
    (G0 : ∀ i ab, ∀ y ∉ closedBall y₀ (3 * r / 4), G i ab y = 0)
    (heq : ∀ᵐ y : PlaneCoord, (D.endData e).op.onJet y (v y)
      (fun d i => G i (if d = 0 then (1, 0) else (0, 1)) y) = h y)
    {s : SrcTuple D} (hexpr : srcEndExpr D δb δm s e = per v)
    {θ : TgtTuple D} (hθ : IsWeakImage D δb δm s θ) :
    θ.2 e =ᵐ[volume.restrict (D.endData e).region.strip] per h := by
  have hk6 : 6 ≤ k := hD.order
  have hSo := (D.endData e).region.isOpen_strip
  have hj := fun i => per_jet hr hr8 v0 G0 (m := k) (fun i ab hab => (hG i ab hab).1) i
  have hae : ∀ᵐ y : PlaneCoord, ∀ n : ℤ,
      (D.endData e).op.onJet (y + (n : ℝ) • planeDir 0) (v (y + (n : ℝ) • planeDir 0))
        (fun d i => G i (if d = 0 then (1, 0) else (0, 1)) (y + (n : ℝ) • planeDir 0)) =
      h (y + (n : ℝ) • planeDir 0) :=
    ae_all_iff.2 fun n => ae_comp_add (f := fun y => (D.endData e).op.onJet y (v y)
      (fun d i => G i (if d = 0 then (1, 0) else (0, 1)) y)) (g := h) heq _
  have w1 : (D.endData e).op.WeakEquation (D.endData e).region.strip (per v) (per h) := by
    refine weak_of_jet (D.endData e).op hSo
      (ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.end_smooth hD e) (m := k)
      (by omega) (G := fun i ab y => per (fun z j => G j ab z) y i) hj ?_
    filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem hSo.measurableSet] with y hy hyS
    show (D.endData e).op.onJet y (per v y)
      (fun d => per (fun z j => G j (if d = 0 then (1, 0) else (0, 1)) z) y) = per h y
    by_cases hex : ∃ n : ℤ, y + (n : ℝ) • planeDir 0 ∈ closedBall y₀ (3 * r / 4)
    · obtain ⟨n, hn⟩ := hex
      have h1 : |(y + (n : ℝ) • planeDir 0 - y₀ : PlaneCoord) 0| < 3 / 4 := by
        rw [mem_closedBall, dist_eq_norm] at hn
        exact lt_of_le_of_lt ((abs_coord_le _ 0).trans hn) (by linarith)
      have e1 := per_eq_shift hr8 v0 h1
      have e2 := per_eq_shift hr8 h0 h1
      have e3 : ∀ ab, per (fun z j => G j ab z) y =
          fun j => G j ab (y + (n : ℝ) • planeDir 0) := fun ab =>
        per_eq_shift (f := fun z j => G j ab z) hr8
          (fun z hz => funext fun j => G0 j ab z hz) h1
      simp only [e1, e2, e3]
      rw [← hy n]
      obtain ⟨hA, hB⟩ := op_int hD e hyS n
      unfold ChartFirstOrder.onJet
      simp only [hA, hB]
    · have z1 : ∀ n : ℤ, y + (n : ℝ) • planeDir 0 ∉ closedBall y₀ (3 * r / 4) :=
        fun n hn => hex ⟨n, hn⟩
      have e1 : per v y = 0 := per_zero fun n => v0 _ (z1 n)
      have e2 : per h y = 0 := per_zero fun n => h0 _ (z1 n)
      have e3 : ∀ ab, per (fun z j => G j ab z) y = 0 := fun ab =>
        per_zero fun n => funext fun j => G0 j ab _ (z1 n)
      simp only [e1, e2, e3]
      unfold ChartFirstOrder.onJet
      simp only [Matrix.mulVec_zero, Finset.sum_const_zero, add_zero]
  have w2 := hθ.2 e
  rw [hexpr] at w2
  exact ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.weakEquation_unique
    (D.endData e).op hSo w2 w1

theorem other_image (hD : D.Admissible k δb δm) (e : D.E) {s : SrcTuple D}
    (hexpr : srcEndExpr D δb δm s e = 0) {θ : TgtTuple D} (hθ : IsWeakImage D δb δm s θ) :
    θ.2 e =ᵐ[volume.restrict (D.endData e).region.strip] 0 := by
  refine weak_zero (D.endData e).op (D.endData e).region.isOpen_strip
    (ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.end_smooth hD e) (hθ.2 e) ?_
  rw [hexpr]

theorem per_near (e : D.E) {w ε : ℝ} (hg : Gluing D e w ε) {y₀ : PlaneCoord} {r : ℝ}
    (hr : 0 < r) (hr8 : r ≤ 1 / 8) {τ : PlaneCoord → PlaneCoord} (hb : BallChart D e y₀ r τ)
    (hball : ball y₀ r ⊆ (D.endData e).region.extCollarStrip w ε) {v : PlaneCoord → ι → ℝ}
    (v0 : ∀ y ∉ closedBall y₀ (3 * r / 4), v y = 0) {Fr : PlaneCoord → Matrix ι ι ℝ}
    (hp : ∀ y ∈ (D.endData e).region.extCollarStrip w ε, Fr (y + planeDir 0) = Fr y)
    {y : PlaneCoord} (hy : y ∈ (D.endData e).region.extCollarStrip w ε) :
    push D e y₀ r τ Fr v ((D.endData e).change y) = Fr y *ᵥ per v y := by
  by_cases h : ∃ n : ℤ, y + (n : ℝ) • planeDir 0 ∈ ball y₀ r
  · obtain ⟨n, hn⟩ := h
    have h1 : |(y + (n : ℝ) • planeDir 0 - y₀ : PlaneCoord) 0| < 3 / 4 :=
      near_of_ball hr8 hr (ball_subset_closedBall hn)
    rw [per_eq_shift hr8 v0 h1]
    have hext := ext_shift e hy (n : ℝ)
    have e1 : (D.endData e).change y =
        (D.endData e).change (y + (n : ℝ) • planeDir 0) :=
      (hg.inj _ hy _ hext).2 ⟨-n, by rw [Int.cast_neg, neg_smul]; abel⟩
    rw [e1, push_apply e hb Fr v hn, frame_int e hp hy n]
  · have p0 : per v y = 0 := per_zero fun n => v0 _ fun h' =>
      h ⟨n, closedBall_subset_ball (by linarith) h'⟩
    rw [p0, Matrix.mulVec_zero]
    unfold push
    rw [if_neg]
    rintro ⟨y', hy', e'⟩
    obtain ⟨m, hm⟩ := (hg.inj _ (hball hy') _ hy).1 e'
    exact h ⟨m, hm ▸ hy'⟩

/-- The image in the surface of the support of a function pushed from a disc of an end. -/
theorem near_support (e : D.E) {w ε : ℝ} (hg : Gluing D e w ε) {y₀ : PlaneCoord} {r : ℝ}
    (hr : 0 < r) (hball : ball y₀ r ⊆ (D.endData e).region.extCollarStrip w ε)
    (hpos : ∀ y ∈ ball y₀ r, 0 < (D.endData e).region.distance y) :
    IsCompact ((D.endData e).change '' closedBall y₀ (3 * r / 4)) ∧
      (D.endData e).change '' closedBall y₀ (3 * r / 4) ⊆
        (D.S.chart (D.endData e).chartIdx).target ∧
      (D.S.chart (D.endData e).chartIdx).symm ''
          ((D.endData e).change '' closedBall y₀ (3 * r / 4)) ⊆
        (D.endData e).filledDiscSurf := by
  have hsub : closedBall y₀ (3 * r / 4) ⊆ ball y₀ r := closedBall_subset_ball (by linarith)
  refine ⟨(isCompact_closedBall _ _).image_of_continuousOn
    ((hg.smooth 0).continuousOn.mono (hsub.trans hball)), ?_, ?_⟩
  · rintro z ⟨y, hy, rfl⟩
    exact hg.mem y (hball (hsub hy))
  · rintro p ⟨z, ⟨y, hy, rfl⟩, rfl⟩
    refine ⟨_, ?_, rfl⟩
    by_cases h : (D.endData e).region.distance y < w
    · refine Or.inr ⟨y, ?_, rfl⟩
      rw [hg.collar_eq]
      exact ⟨hpos y (hsub hy), h⟩
    · exact Or.inl ((hg.excised y (hball (hsub hy))).2 (not_lt.1 h))

theorem near_source (hD : D.Admissible k δb δm) {w ε : D.E → ℝ}
    (hg : ∀ e, Gluing D e (w e) (ε e)) (e : D.E) {y₀ : PlaneCoord} {r : ℝ} (hr : 0 < r)
    (hr8 : r ≤ 1 / 8) {τ : PlaneCoord → PlaneCoord} (hb : BallChart D e y₀ r τ)
    (hball : ball y₀ r ⊆ (D.endData e).region.extCollarStrip (w e) (ε e))
    (hpos : ∀ y ∈ ball y₀ r, 0 < (D.endData e).region.distance y)
    {v : PlaneCoord → ι → ℝ} (v0 : ∀ y ∉ closedBall y₀ (3 * r / 4), v y = 0)
    (hv : IsChartSobolevVec univ k 2 v) {s : SrcTuple D}
    (hs : s = (chartSection D (D.endData e).chartIdx D.src
      (push D e y₀ r τ (D.endData e).srcFrame v), 0,
      Pi.single e (per fun y =>
        Real.exp (D.endWeight δb δm e * (D.endData e).region.distance y) • v y))) :
    s ∈ srcSections D k δb δm ∧ srcEndExpr D δb δm s e = per v ∧
      ∀ e', e' ≠ e → srcEndExpr D δb δm s e' = 0 := by
  have hk6 : 6 ≤ k := hD.order
  obtain ⟨hK, hKt, hKf⟩ := near_support e (hg e) hr hball hpos
  have he1 : srcEndExpr D δb δm s e = per v := by
    funext y
    unfold srcEndExpr
    rw [hs]
    dsimp only
    rw [Pi.single_eq_same, per_weight, smul_smul, ← Real.exp_add, neg_mul, neg_add_cancel,
      Real.exp_zero, one_smul, Pi.zero_apply, zero_add]
  have he2 : ∀ e', e' ≠ e → srcEndExpr D δb δm s e' = 0 := by
    intro e' h
    funext y
    unfold srcEndExpr
    rw [hs]
    dsimp only
    rw [Pi.single_eq_of_ne h]
    simp only [Pi.zero_apply, smul_zero, add_zero]
  have hs1 : s.1 = chartSection D (D.endData e).chartIdx D.src
      (push D e y₀ r τ (D.endData e).srcFrame v) := by rw [hs]
  refine ⟨⟨⟨?_, fun c => ?_⟩, fun e' _ => by rw [hs]; rfl, fun e' => ?_, fun e' => ?_⟩, he1,
    he2⟩
  · rw [hs1]
    exact chartSection_compatible hD _ D.src _
  · rw [hs1]
    obtain ⟨C1, -, h1⟩ := push_bound e (hg e) hr hb hball (D.endData e).srcFrame
      (hg e).src_smooth k
    obtain ⟨C2, -, h2⟩ := section_push hD hD.smoothSrc (D.endData e).chartIdx c k hK hKt
    exact (h2 _ (push_zero e hb _ v0) (h1 v v0 hv).1).1
  · have h22 : s.2.2 e' = Pi.single (f := fun _ => PlaneCoord → ι → ℝ) e (per fun y =>
        Real.exp (D.endWeight δb δm e * (D.endData e).region.distance y) • v y) e' := by rw [hs]
    rw [h22]
    by_cases h : e' = e
    · subst h
      rw [Pi.single_eq_same]
      obtain ⟨C1, -, h1⟩ := smul_bound (ι := ι) k (wf := fun y =>
        Real.exp (D.endWeight δb δm e' * (D.endData e').region.distance y))
        (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_distance e')))
        (x := y₀) (ρ := 3 * r / 4)
      obtain ⟨C2, -, h2⟩ := per_bound (ι := ι) (D := D) e' k
      refine (h2 y₀ (3 * r / 4) (by linarith) _ (fun y hy => ?_) (h1 v v0 hv).1).1
      rw [v0 y hy, smul_zero]
    · rw [Pi.single_eq_of_ne h]
      exact ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.endVec_zero
  · refine ae_restrict_of_forall_mem (D.endData e').isOpen_collar.measurableSet fun y hy => ?_
    rw [hs1]
    rw [(hg e').collar_eq] at hy
    have hε := (hg e').ε_pos
    by_cases h : e' = e
    · subst h
      have hext : y ∈ (D.endData e').region.extCollarStrip (w e') (ε e') :=
        ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have hcol : y ∈ (D.endData e').collar := by
        rw [(hg e').collar_eq]
        exact hy
      rw [section_self _ _ _ ((hg e').mem y hext), he1]
      exact per_near e' (hg e') hr hr8 hb hball v0 (hg e').src_per hext
    · have hcol : y ∈ (D.endData e').collar := by
        rw [(hg e').collar_eq]
        exact hy
      rw [he2 e' h, Pi.zero_apply, Matrix.mulVec_zero]
      refine section_zero _ _ D.src (push_zero e hb _ v0) fun hc => ?_
      exact Set.disjoint_left.1 (hD.ends_disjoint h)
        ⟨_, Or.inr ⟨y, hcol, rfl⟩, rfl⟩ (hKf hc)

theorem near_identify (hD : D.Admissible k δb δm) {w ε : D.E → ℝ}
    (hg : ∀ e, Gluing D e (w e) (ε e)) (e : D.E) {y₀ : PlaneCoord} {r : ℝ} (hr : 0 < r)
    (hr8 : r ≤ 1 / 8) {τ : PlaneCoord → PlaneCoord} (hb : BallChart D e y₀ r τ)
    (hball : ball y₀ r ⊆ (D.endData e).region.extCollarStrip (w e) (ε e))
    (hpos : ∀ y ∈ ball y₀ r, 0 < (D.endData e).region.distance y)
    {v h : PlaneCoord → ι → ℝ} (v0 : ∀ y ∉ closedBall y₀ (3 * r / 4), v y = 0)
    (h0 : ∀ y ∉ closedBall y₀ (3 * r / 4), h y = 0) {G : ι → ℕ × ℕ → PlaneCoord → ℝ}
    (hG : ∀ i, HasChartWeakJet univ k 2 (fun y => v y i) (G i))
    (G0 : ∀ i ab, ∀ y ∉ closedBall y₀ (3 * r / 4), G i ab y = 0)
    (heq : ∀ᵐ y : PlaneCoord, (D.endData e).op.onJet y (v y)
      (fun d i => G i (if d = 0 then (1, 0) else (0, 1)) y) = h y)
    {s : SrcTuple D}
    (hs : s = (chartSection D (D.endData e).chartIdx D.src
      (push D e y₀ r τ (D.endData e).srcFrame v), 0,
      Pi.single e (per fun y =>
        Real.exp (D.endWeight δb δm e * (D.endData e).region.distance y) • v y)))
    {θ : TgtTuple D} (hθm : θ ∈ tgtSections D k δb δm) (hθ : IsWeakImage D δb δm s θ) :
    (∀ b, θ.1 b =ᵐ[volume.restrict (D.puncturedTarget b)]
        chartSection D (D.endData e).chartIdx D.tgt
          (push D e y₀ r τ (D.endData e).tgtFrame h) b) ∧
      θ.2 e =ᵐ[volume.restrict (D.endData e).region.strip] per h ∧
      ∀ e', e' ≠ e → θ.2 e' =ᵐ[volume.restrict (D.endData e').region.strip] 0 := by
  have hk6 : 6 ≤ k := hD.order
  have hv : IsChartSobolevVec univ k 2 v := fun i => ⟨G i, hG i⟩
  obtain ⟨hsm, he1, he2⟩ := near_source hD hg e hr hr8 hb hball hpos v0 hv hs
  obtain ⟨hK, hKt, -⟩ := near_support e (hg e) hr hball hpos
  have he3 := end_image hD e hr hr8 v0 h0 hG G0 heq he1 hθ
  have hs1 : s.1 = chartSection D (D.endData e).chartIdx D.src
      (push D e y₀ r τ (D.endData e).srcFrame v) := by rw [hs]
  refine ⟨fun b => ?_, he3, fun e' h => other_image hD e' (he2 e' h) hθ⟩
  set a := (D.endData e).chartIdx with ha_def
  set K' : Set PlaneCoord := (D.endData e).change '' closedBall y₀ (3 * r / 4) with hK'
  have hUo := isOpen_punctured hD a
  refine identify hD a hK hKt (push_zero e hb _ v0) (push_zero e hb _ h0) hs1 hθm hθ ?_ b
  set P1 : Set PlaneCoord := D.puncturedTarget a ∩ K'ᶜ with hP1
  set P2 : Set PlaneCoord := D.puncturedTarget a ∩ (D.endData e).change '' ball y₀ r with hP2
  have o1 : IsOpen P1 := hUo.inter hK.isClosed.isOpen_compl
  have o2 : IsOpen P2 := hUo.inter (hb.open_image r le_rfl)
  have hcover : D.puncturedTarget a ⊆ P1 ∪ P2 := by
    intro z hz
    by_cases h : z ∈ K'
    · exact Or.inr ⟨hz, image_subset _ (closedBall_subset_ball (by linarith)) h⟩
    · exact Or.inl ⟨hz, h⟩
  have e1 : θ.1 a =ᵐ[volume.restrict P1] push D e y₀ r τ (D.endData e).tgtFrame h := by
    have m1 := weakEquation_mono (D.op a) hUo (W := P1) (fun z hz => hz.1) (hθ.1 a)
    have m2 := weak_zero (D.op a) o1
      (ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.smoothElliptic_mono
        (ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.core_smooth hD a)
        (fun z hz => hz.1)) m1
      ((ae_restrict_mem o1.measurableSet).mono fun z hz => by
        rw [hs1, section_self a D.src _ hz.1.1]
        exact push_zero e hb _ v0 z hz.2)
    filter_upwards [m2, ae_restrict_mem o1.measurableSet] with z k1 hz
    rw [k1]
    exact (push_zero e hb _ h0 z hz.2).symm
  have e2 : θ.1 a =ᵐ[volume.restrict P2] push D e y₀ r τ (D.endData e).tgtFrame h := by
    have hdex : ∀ b d, ∃ du : PlaneCoord → ι → ℝ, ∀ i, chartWeakDeriv (D.puncturedTarget b)
        (planeDir d) (fun y => s.1 b y i) (fun y => du y i) := by
      intro b d
      have h := fun i => exists_weakDeriv hD hsm.1 b d i
      choose g hg' using h
      exact ⟨fun y i => g i y, hg'⟩
    choose du hdu using hdex
    have w3 : (D.op a).WeakEquation (D.puncturedTarget a) (s.1 a)
        (fun z => (D.op a).onJet z (s.1 a z) (fun d => du a d z)) :=
      weakEquation_of_weakDeriv (D.op a) hUo
        (ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.core_smooth hD a) (s.1 a)
        (du a) _ (hdu a) (Eventually.of_forall fun _ => rfl)
    have w4 := ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.weakEquation_unique
      (D.op a) hUo (hθ.1 a) w3
    have hSo := (D.endData e).region.isOpen_strip
    have hj := fun i => per_jet hr hr8 v0 G0 (m := k) (fun i ab hab => (hG i ab hab).1) i
    set ue : Fin 2 → PlaneCoord → ι → ℝ := fun d y =>
      per (fun z j => G j (if d = 0 then (1, 0) else (0, 1)) z) y with hue
    have hued : ∀ d i, chartWeakDeriv (D.endData e).region.strip (planeDir d)
        (fun y => per v y i) (fun y => ue d y i) := by
      intro d i
      have h1 := jet_first hSo (jet_restrict_set isOpen_univ hSo (subset_univ _) (hj i))
        (by omega)
      fin_cases d
      · exact h1.1
      · exact h1.2
    have hcol : ∀ᵐ y ∂volume.restrict (D.endData e).collar,
        s.1 a ((D.endData e).change y) = (D.endData e).srcFrame y *ᵥ per v y := by
      filter_upwards [hsm.2.2.2 e] with y hy
      rwa [he1] at hy
    have h5 := collar_compat hD hsm.1 (du := du) hdu e (per v) ue hued hcol
    have h6 : ∀ᵐ y ∂volume.restrict (D.endData e).collar,
        (D.endData e).op.onJet y (per v y) (fun d => ue d y) = per h y := by
      have hae : ∀ᵐ y : PlaneCoord, ∀ n : ℤ,
          (D.endData e).op.onJet (y + (n : ℝ) • planeDir 0) (v (y + (n : ℝ) • planeDir 0))
            (fun d i => G i (if d = 0 then (1, 0) else (0, 1)) (y + (n : ℝ) • planeDir 0)) =
          h (y + (n : ℝ) • planeDir 0) :=
        ae_all_iff.2 fun n => ae_comp_add (f := fun y => (D.endData e).op.onJet y (v y)
          (fun d i => G i (if d = 0 then (1, 0) else (0, 1)) y)) (g := h) heq _
      filter_upwards [ae_restrict_of_ae hae,
        ae_restrict_mem (D.endData e).isOpen_collar.measurableSet] with y hy hyc
      have hyS : y ∈ (D.endData e).region.strip := (D.endData e).collar_sub hyc
      by_cases hex : ∃ n : ℤ, y + (n : ℝ) • planeDir 0 ∈ closedBall y₀ (3 * r / 4)
      · obtain ⟨n, hn⟩ := hex
        have h1 : |(y + (n : ℝ) • planeDir 0 - y₀ : PlaneCoord) 0| < 3 / 4 := by
          rw [mem_closedBall, dist_eq_norm] at hn
          exact lt_of_le_of_lt ((abs_coord_le _ 0).trans hn) (by linarith)
        have k1 := per_eq_shift hr8 v0 h1
        have k2 := per_eq_shift hr8 h0 h1
        have k3 : ∀ ab, per (fun z j => G j ab z) y =
            fun j => G j ab (y + (n : ℝ) • planeDir 0) := fun ab =>
          per_eq_shift (f := fun z j => G j ab z) hr8
            (fun z hz => funext fun j => G0 j ab z hz) h1
        simp only [hue, k1, k2, k3]
        rw [← hy n]
        obtain ⟨hA, hB⟩ := op_int hD e hyS n
        unfold ChartFirstOrder.onJet
        simp only [hA, hB]
      · have z1 : ∀ n : ℤ, y + (n : ℝ) • planeDir 0 ∉ closedBall y₀ (3 * r / 4) :=
          fun n hn => hex ⟨n, hn⟩
        have k1 : per v y = 0 := per_zero fun n => v0 _ (z1 n)
        have k2 : per h y = 0 := per_zero fun n => h0 _ (z1 n)
        have k3 : ∀ ab, per (fun z j => G j ab z) y = 0 := fun ab =>
          per_zero fun n => funext fun j => G0 j ab _ (z1 n)
        simp only [hue, k1, k2, k3]
        unfold ChartFirstOrder.onJet
        simp only [Matrix.mulVec_zero, Finset.sum_const_zero, add_zero]
    have h7 : ∀ᵐ y ∂volume.restrict (D.endData e).collar,
        (D.op a).onJet ((D.endData e).change y) (s.1 a ((D.endData e).change y))
          (fun d => du a d ((D.endData e).change y)) =
        (D.endData e).tgtFrame y *ᵥ per h y := by
      filter_upwards [h5, h6] with y k1 k2
      rw [k1, k2]
    have h8 := ae_push hD e (hg e) hb hball hpos h7
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (s := P2) (t := D.puncturedTarget a)
        (fun z hz => hz.1) w4,
      ae_restrict_of_ae_restrict_of_subset (s := P2) (t := D.puncturedTarget a)
        (fun z hz => hz.1) h8, ae_restrict_mem o2.measurableSet] with z k1 k2 hz
    obtain ⟨hτb, -, hτ, hq⟩ := k2 hz.2
    rw [hτ] at hq
    rw [k1, hq]
    have hper : per h (τ z) = h (τ z) := by
      have h1 : |(τ z + ((0 : ℤ) : ℝ) • planeDir 0 - y₀ : PlaneCoord) 0| < 3 / 4 := by
        rw [Int.cast_zero, zero_smul, add_zero]
        exact near_of_ball hr8 hr (ball_subset_closedBall hτb)
      have h2 := per_eq_shift hr8 h0 h1
      rwa [Int.cast_zero, zero_smul, add_zero] at h2
    rw [hper]
    unfold push
    rw [if_pos hz.2]
  have h3 := (ae_restrict_union_iff P1 P2 (fun z => θ.1 a z =
    push D e y₀ r τ (D.endData e).tgtFrame h z)).2 ⟨e1, e2⟩
  exact ae_restrict_of_ae_restrict_of_subset hcover h3

theorem far_source (hD : D.Admissible k δb δm) {w ε : D.E → ℝ}
    (hg : ∀ e, Gluing D e (w e) (ε e)) (e : D.E) {y₀ : PlaneCoord} {r : ℝ} (hr : 0 < r)
    (hr8 : r ≤ 1 / 8)
    (hfar : ∀ y ∈ closedBall y₀ (3 * r / 4), w e < (D.endData e).region.distance y)
    {v : PlaneCoord → ι → ℝ} (v0 : ∀ y ∉ closedBall y₀ (3 * r / 4), v y = 0)
    (hv : IsChartSobolevVec univ k 2 v) {s : SrcTuple D}
    (hs : s = (0, 0, Pi.single e (per fun y =>
      Real.exp (D.endWeight δb δm e * (D.endData e).region.distance y) • v y))) :
    s ∈ srcSections D k δb δm ∧ srcEndExpr D δb δm s e = per v ∧
      ∀ e', e' ≠ e → srcEndExpr D δb δm s e' = 0 := by
  have hk6 : 6 ≤ k := hD.order
  have he1 : srcEndExpr D δb δm s e = per v := by
    funext y
    unfold srcEndExpr
    rw [hs]
    dsimp only
    rw [Pi.single_eq_same, per_weight, smul_smul, ← Real.exp_add, neg_mul, neg_add_cancel,
      Real.exp_zero, one_smul, Pi.zero_apply, zero_add]
  have he2 : ∀ e', e' ≠ e → srcEndExpr D δb δm s e' = 0 := by
    intro e' h
    funext y
    unfold srcEndExpr
    rw [hs]
    dsimp only
    rw [Pi.single_eq_of_ne h]
    simp only [Pi.zero_apply, smul_zero, add_zero]
  have hs1 : s.1 = 0 := by rw [hs]
  refine ⟨⟨?_, fun e' _ => by rw [hs]; rfl, fun e' => ?_, fun e' => ?_⟩, he1, he2⟩
  · rw [hs1]
    exact ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.core_mem_zero D.src k
  · have h22 : s.2.2 e' = Pi.single (f := fun _ => PlaneCoord → ι → ℝ) e (per fun y =>
        Real.exp (D.endWeight δb δm e * (D.endData e).region.distance y) • v y) e' := by rw [hs]
    rw [h22]
    by_cases h : e' = e
    · subst h
      rw [Pi.single_eq_same]
      obtain ⟨C1, -, h1⟩ := smul_bound (ι := ι) k (wf := fun y =>
        Real.exp (D.endWeight δb δm e' * (D.endData e').region.distance y))
        (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_distance e')))
        (x := y₀) (ρ := 3 * r / 4)
      obtain ⟨C2, -, h2⟩ := per_bound (ι := ι) (D := D) e' k
      refine (h2 y₀ (3 * r / 4) (by linarith) _ (fun y hy => ?_) (h1 v v0 hv).1).1
      rw [v0 y hy, smul_zero]
    · rw [Pi.single_eq_of_ne h]
      exact ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.endVec_zero
  · refine ae_restrict_of_forall_mem (D.endData e').isOpen_collar.measurableSet fun y hy => ?_
    rw [hs1]
    show (0 : ι → ℝ) = _
    by_cases h : e' = e
    · subst h
      rw [(hg e').collar_eq] at hy
      have p0 : per v y = 0 := per_zero fun n => v0 _ fun h' => by
        have h1 := hfar _ h'
        rw [distance_int] at h1
        exact absurd (h1.trans hy.2) (lt_irrefl _)
      rw [he1, p0, Matrix.mulVec_zero]
    · rw [he2 e' h, Pi.zero_apply, Matrix.mulVec_zero]

theorem far_identify (hD : D.Admissible k δb δm) {w ε : D.E → ℝ}
    (hg : ∀ e, Gluing D e (w e) (ε e)) (e : D.E) {y₀ : PlaneCoord} {r : ℝ} (hr : 0 < r)
    (hr8 : r ≤ 1 / 8)
    (hfar : ∀ y ∈ closedBall y₀ (3 * r / 4), w e < (D.endData e).region.distance y)
    {v h : PlaneCoord → ι → ℝ} (v0 : ∀ y ∉ closedBall y₀ (3 * r / 4), v y = 0)
    (h0 : ∀ y ∉ closedBall y₀ (3 * r / 4), h y = 0) {G : ι → ℕ × ℕ → PlaneCoord → ℝ}
    (hG : ∀ i, HasChartWeakJet univ k 2 (fun y => v y i) (G i))
    (G0 : ∀ i ab, ∀ y ∉ closedBall y₀ (3 * r / 4), G i ab y = 0)
    (heq : ∀ᵐ y : PlaneCoord, (D.endData e).op.onJet y (v y)
      (fun d i => G i (if d = 0 then (1, 0) else (0, 1)) y) = h y)
    {s : SrcTuple D}
    (hs : s = (0, 0, Pi.single e (per fun y =>
      Real.exp (D.endWeight δb δm e * (D.endData e).region.distance y) • v y)))
    {θ : TgtTuple D} (hθ : IsWeakImage D δb δm s θ) :
    (∀ b, θ.1 b =ᵐ[volume.restrict (D.puncturedTarget b)] 0) ∧
      θ.2 e =ᵐ[volume.restrict (D.endData e).region.strip] per h ∧
      ∀ e', e' ≠ e → θ.2 e' =ᵐ[volume.restrict (D.endData e').region.strip] 0 := by
  have hv : IsChartSobolevVec univ k 2 v := fun i => ⟨G i, hG i⟩
  obtain ⟨-, he1, he2⟩ := far_source hD hg e hr hr8 hfar v0 hv hs
  have hs1 : s.1 = 0 := by rw [hs]
  refine ⟨fun b => ?_, end_image hD e hr hr8 v0 h0 hG G0 heq he1 hθ,
    fun e' h => other_image hD e' (he2 e' h) hθ⟩
  refine weak_zero (D.op b) (isOpen_punctured hD b)
    (ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.core_smooth hD b) (hθ.1 b) ?_
  rw [hs1]
  exact EventuallyEq.rfl

end ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Cokernel
end
