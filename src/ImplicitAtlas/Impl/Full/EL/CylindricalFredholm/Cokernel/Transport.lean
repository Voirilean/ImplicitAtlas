import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Cokernel.Cylinder
import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Regularity.Glue
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.Rellich.CompactLp
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Glue

/-!
# Transport, periodic windows and compactness for the cylindrical cokernel

Three tools of the parametrix: bounds for a function which is locally a smooth frame change of a
smooth pullback of `W^{m,2}` functions, the norm of a periodic function on an end which is compactly
supported in the longitudinal direction, and the compactness of `c u` for bounded jets `u`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Cokernel

open ImplicitAtlas.Full.EL MeasureTheory Set Filter Metric Matrix
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus (HasSmoothChartInverse)
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.KernelRange
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded (exists_common_subseq)
open ImplicitAtlas.Full.EL.Impl.SobolevChartBanach (jetNorm_eq)
open scoped ENNReal Topology ContDiff Manifold

variable {ι : Type} [Fintype ι]

/-! ### Chart norms of jets -/

theorem cnorm_nonneg (U : Set PlaneCoord) (m : ℕ) (f : PlaneCoord → ι → ℝ) :
    0 ≤ chartSobolevNormVec U m 2 f :=
  Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg

theorem cnorm_le_sum {U : Set PlaneCoord} (hU : IsOpen U) {m : ℕ} {f : PlaneCoord → ℝ}
    {G : ℕ × ℕ → PlaneCoord → ℝ} (hG : HasChartWeakJet U m 2 f G) :
    chartSobolevNorm U m 2 f ≤
      ∑ ab ∈ chartMultiIndices m, (eLpNorm (G ab) 2 (volume.restrict U)).toReal := by
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have h := jetNorm_eq U m exponent_two G (fun ab hab => (hG ab hab).2)
  rw [h2] at h
  rw [XP.Completion.FredholmAnalysis.CompactFredholm.Regularity.norm_eq_jet hU hG, h2, h,
    ← Real.sqrt_eq_rpow]
  simp only [Real.rpow_two]
  exact Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg,
    Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => ENNReal.toReal_nonneg⟩

theorem le_cnorm {U : Set PlaneCoord} (hU : IsOpen U) {m : ℕ} {f : PlaneCoord → ℝ}
    {G : ℕ × ℕ → PlaneCoord → ℝ} (hf : IsChartSobolev U m 2 f) (hG : IsWordJet U m f G)
    {ab : ℕ × ℕ} (hab : ab ∈ chartMultiIndices m) :
    Memℒp (G ab) 2 (volume.restrict U) ∧
      (eLpNorm (G ab) 2 (volume.restrict U)).toReal ≤ chartSobolevNorm U m 2 f := by
  have h := jet_le_norm hU hf hab (hG ab hab)
  obtain ⟨H, hH⟩ := hf
  have e : G ab =ᵐ[volume.restrict U] H ab :=
    weakWordUnique_ae U hU _ _ _ _ _ EventuallyEq.rfl (hG ab hab) (hH ab hab).1
  refine ⟨(hH ab hab).2.ae_eq e.symm, ?_⟩
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq ?_
  exact ENNReal.toReal_ofReal ENNReal.toReal_nonneg

theorem jet_memℒp {U : Set PlaneCoord} (hU : IsOpen U) {m : ℕ} {f : PlaneCoord → ℝ}
    {G : ℕ × ℕ → PlaneCoord → ℝ} (hf : IsChartSobolev U m 2 f) (hG : IsWordJet U m f G) :
    HasChartWeakJet U m 2 f G := fun ab hab => ⟨hG ab hab, (le_cnorm hU hf hG hab).1⟩

theorem l2_le_sum {α β : Type*} [MeasurableSpace β] {μ : Measure β} (s : Finset α)
    (f : α → β → ℝ) {C : ℝ} (hC : 0 ≤ C) (hf : ∀ i ∈ s, Memℒp (f i) 2 μ) :
    eLpNorm (fun x => C * ∑ i ∈ s, f i x) 2 μ ≤
      ENNReal.ofReal (C * ∑ i ∈ s, (eLpNorm (f i) 2 μ).toReal) := by
  have e : (fun x => C * ∑ i ∈ s, f i x) = C • (∑ i ∈ s, f i) := by
    funext x
    simp [Finset.sum_apply]
  rw [e, eLpNorm_const_smul, ENNReal.ofReal_mul hC,
    ENNReal.ofReal_sum_of_nonneg fun _ _ => ENNReal.toReal_nonneg, Real.enorm_eq_ofReal hC]
  refine mul_le_mul_left' ((eLpNorm_sum_le (fun i hi => (hf i hi).1) (by norm_num)).trans
    (Finset.sum_le_sum fun i hi => ?_)) _
  rw [ENNReal.ofReal_toReal (hf i hi).eLpNorm_ne_top]

/-! ### Transport -/

/-- A function which is locally a smooth frame change of a smooth pullback of `W^{m,2}` functions is
in `W^{m,2}` of every relatively compact set, with a bound independent of the functions. -/
theorem transport {κ : Type} [Fintype κ] (m : ℕ) (U : Set PlaneCoord) (hU : IsOpen U)
    (hUc : IsCompact (closure U)) (Ω : κ → Set PlaneCoord) (hΩ : ∀ j, IsOpen (Ω j))
    (hcov : closure U ⊆ ⋃ j, Ω j) (Φ : κ → PlaneCoord → PlaneCoord)
    (hΦ : ∀ j (r : ℕ), ContDiffOn ℝ r (Φ j) (Ω j))
    (hinv : ∀ j, HasSmoothChartInverse (Ω j) (Φ j)) (V' : κ → Set PlaneCoord)
    (hV' : ∀ j, IsOpen (V' j)) (hm : ∀ j, MapsTo (Φ j) (Ω j) (V' j))
    (M : κ → PlaneCoord → Matrix ι ι ℝ)
    (hM : ∀ j (r : ℕ), ContDiffOn ℝ r (fun z i i' => M j z i i') (Ω j)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : κ → PlaneCoord → ι → ℝ, (∀ j, IsChartSobolevVec (V' j) m 2 (f j)) →
      ∀ g : PlaneCoord → ι → ℝ, (∀ j, ∀ᵐ z ∂volume.restrict (Ω j), g z = M j z *ᵥ f j (Φ j z)) →
      IsChartSobolevVec U m 2 g ∧
        chartSobolevNormVec U m 2 g ≤ C * ∑ j, chartSobolevNormVec (V' j) m 2 (f j) := by
  classical
  have h : ∀ x : closure U, ∃ j : κ, ∃ ρ : ℝ, 0 < ρ ∧ closedBall (x : PlaneCoord) ρ ⊆ Ω j := by
    intro x
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov x.2)
    obtain ⟨ρ, hρ, hb⟩ := nhds_basis_closedBall.mem_iff.1 ((hΩ j).mem_nhds hj)
    exact ⟨j, ρ, hρ, hb⟩
  choose J ρ hρ hsub using h
  obtain ⟨t, ht⟩ := hUc.elim_finite_subcover (fun x : closure U => ball (x : PlaneCoord) (ρ x))
    (fun _ => isOpen_ball) (fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, mem_ball_self (hρ _)⟩)
  have hrc : ∀ x : t, IsOpen (ball (x.1.1 : PlaneCoord) (ρ x.1)) ∧
      IsChartRelCompact (ball (x.1.1 : PlaneCoord) (ρ x.1)) (Ω (J x.1)) := fun x =>
    ⟨isOpen_ball, (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
      closure_ball_subset_closedBall, closure_ball_subset_closedBall.trans (hsub x.1)⟩
  have hc : U ⊆ ⋃ x : t, ball (x.1.1 : PlaneCoord) (ρ x.1) := by
    intro z hz
    obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 (ht (subset_closure hz))
    exact mem_iUnion.2 ⟨⟨x, hx⟩, hzx⟩
  have hp : IsSobolevExponent 2 := exponent_two
  obtain ⟨C, hC, hb⟩ :=
    XP.Completion.FredholmAnalysis.CompactFredholm.Regularity.localPieces_uniform (ι := ι)
      (κ := t) m 2 hp U hU (fun x => Ω (J x.1)) (fun x => hΩ _) (fun x => Φ (J x.1))
      (fun x => hΦ _) (fun x => hinv _) (fun x => V' (J x.1)) (fun x => hV' _) (fun x => hm _)
      (fun x => ball (x.1.1 : PlaneCoord) (ρ x.1)) hrc (fun x => M (J x.1)) (fun x => hM _) hc
  refine ⟨C * Fintype.card t, mul_nonneg hC.le (Nat.cast_nonneg _), fun f hf g hg => ?_⟩
  have hag : ∀ (x : t) (i : ι), (fun z => g z i)
      =ᵐ[volume.restrict (ball (x.1.1 : PlaneCoord) (ρ x.1))]
      (fun z => (M (J x.1) z).mulVec (f (J x.1) (Φ (J x.1) z)) i) := by
    intro x i
    have hle : ball (x.1.1 : PlaneCoord) (ρ x.1) ⊆ Ω (J x.1) :=
      ball_subset_closedBall.trans (hsub x.1)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hle (hg (J x.1))] with z hz
    rw [hz]
  refine ⟨(XP.TerminalAnalysis.RecoveredFredholm.SectionAtlas.LocalTargets.localPieces (ι := ι)
    (κ := t) m 2 hp U hU (fun x => Ω (J x.1)) (fun x => hΩ _) (fun x => Φ (J x.1))
      (fun x => hΦ _) (fun x => hinv _) (fun x => V' (J x.1)) (fun x => hV' _) (fun x => hm _)
      (fun x => ball (x.1.1 : PlaneCoord) (ρ x.1)) hrc (fun x => M (J x.1)) (fun x => hM _)
      (fun x => f (J x.1)) (fun x => hf _) g hag hc).1, ?_⟩
  refine (hb (fun x => f (J x.1)) (fun x => hf _) g hag).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  have : ∀ x : t, chartSobolevNormVec (V' (J x.1)) m 2 (f (J x.1)) ≤
      ∑ j, chartSobolevNormVec (V' j) m 2 (f j) := fun x =>
    Finset.single_le_sum (f := fun j => chartSobolevNormVec (V' j) m 2 (f j))
      (fun _ _ => cnorm_nonneg _ _ _) (Finset.mem_univ _)
  refine (Finset.sum_le_sum fun x _ => this x).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-! ### Word derivatives are local -/

theorem word_of_local {U : Set PlaneCoord} (hU : IsOpen U) :
    ∀ (w : List PlaneCoord) (f : PlaneCoord → ℝ),
      (∀ x ∈ U, ∃ W : Set PlaneCoord, IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧
        ∃ g, chartWeakDerivWord W w f g) → ∃ g, chartWeakDerivWord U w f g
  | [], f, _ => ⟨f, EventuallyEq.rfl⟩
  | v :: w, f, h => by
    obtain ⟨g', hg'⟩ := word_of_local hU w f fun x hx => by
      obtain ⟨W, hW, hxW, hWU, g, m, hm, -⟩ := h x hx
      exact ⟨W, hW, hxW, hWU, m, hm⟩
    obtain ⟨g, hg⟩ := weakDeriv_of_local hU (v := v) (f := g') fun x hx => by
      obtain ⟨W, hW, hxW, hWU, g, m, hm, hd⟩ := h x hx
      have e : m =ᵐ[volume.restrict W] g' :=
        weakWordUnique_ae W hW _ _ _ _ _ EventuallyEq.rfl hm (word_restrict hU hW hWU _ _ _ hg')
      exact ⟨W, hW, hxW, hWU, g, locInt_congr' hd.1 e, hd.2.1, fun φ hφ => by
        rw [← hd.2.2 φ hφ]
        refine integral_congr_ae (e.mono fun y hy => ?_)
        simp only [hy]⟩
    exact ⟨g, g', hg', hg⟩

/-! ### Periodic functions supported near the start of an end -/

/-- One period of an end together with its neighbours, up to distance `b + 1`. -/
def window (σ N b : ℝ) : Set PlaneCoord :=
  {y | y 0 ∈ Ioo (-1) 2 ∧ σ * (y 1 - N) ∈ Ioo 0 (b + 1)}

theorem isOpen_window (σ N b : ℝ) : IsOpen (window σ N b) :=
  (isOpen_Ioo.preimage (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).inter
    (isOpen_Ioo.preimage (continuous_dist σ N))

theorem isCompact_closure_window (σ N b : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    IsCompact (closure (window σ N b)) := by
  refine Bornology.IsBounded.isCompact_closure ?_
  refine (isBounded_closedBall (x := (0 : PlaneCoord)) (r := 4 + |N| + |b|)).subset fun y hy => ?_
  rw [mem_closedBall_zero_iff]
  have h0 : |y 0| ≤ 2 := abs_le.2 ⟨by linarith [hy.1.1], hy.1.2.le⟩
  have h1 : |y 1| ≤ |N| + |b| + 1 := by
    have h2 : |σ * (y 1 - N)| ≤ |b| + 1 := by
      rw [abs_of_pos hy.2.1]
      linarith [hy.2.2, le_abs_self b]
    have h3 : |σ| = 1 := by rcases hσ with h | h <;> simp [h]
    rw [abs_mul, h3, one_mul] at h2
    have := abs_sub_abs_le_abs_sub (y 1) N
    linarith
  have h : ‖y‖ ≤ |y 0| + |y 1| := by
    have e : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
    have h4 : ‖y‖ ^ 2 ≤ (|y 0| + |y 1|) ^ 2 := by
      rw [e, add_sq, sq_abs, sq_abs]
      have := mul_nonneg (abs_nonneg (y 0)) (abs_nonneg (y 1))
      linarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h4
  linarith

theorem shift_dist (σ N : ℝ) (y : PlaneCoord) (t : ℝ) :
    σ * ((y + t • planeDir 0) 1 - N) = σ * (y 1 - N) := by
  have : (y + t • planeDir 0 : PlaneCoord) 1 = y 1 := by
    simp [planeDir, EuclideanSpace.single_apply]
  rw [this]

theorem periodic_int' {α : Type*} {f : PlaneCoord → α}
    (h : ∀ y, f (y + planeDir 0) = f y) (n : ℤ) (y : PlaneCoord) :
    f (y + (n : ℝ) • planeDir 0) = f y := by
  have p : Function.Periodic (fun t : ℝ => f (y + t • planeDir 0)) 1 := fun t => by
    show f (y + (t + 1) • planeDir 0) = f (y + t • planeDir 0)
    rw [add_smul, one_smul, ← add_assoc, h]
  have h2 := p.int_mul n 0
  simp only [mul_one, zero_add, zero_smul, add_zero] at h2
  exact h2

theorem fract_shift (x : PlaneCoord) :
    (x + (-(⌊x 0⌋ : ℝ)) • planeDir 0 : PlaneCoord) 0 = Int.fract (x 0) := by
  have h1 : (planeDir 0 : PlaneCoord) 0 = 1 := by simp [planeDir]
  show x 0 + (-(⌊x 0⌋ : ℝ)) * (planeDir 0 : PlaneCoord) 0 = x 0 - ⌊x 0⌋
  rw [h1]
  ring

/-- A periodic function which vanishes beyond distance `b` is in `W^{m,2}` of the end as soon as it
is in `W^{m,2}` of the window, with the same norm bound. -/
theorem end_of_window (dir : EndDirection) (N σ : ℝ)
    (hstrip : (dir.region N).strip = {y | 0 < σ * (y 1 - N)})
    (hperiod : ∀ y : PlaneCoord, y ∈ (dir.region N).period → y 0 ∈ Ico (0:ℝ) 1) (m : ℕ)
    {f : PlaneCoord → ℝ} (hf : ∀ y, f (y + planeDir 0) = f y) (b : ℝ) (hb0 : 0 < b)
    (hb : ∀ y : PlaneCoord, b ≤ σ * (y 1 - N) → f y = 0)
    (h : IsChartSobolev (window σ N b) m 2 f) :
    IsEndSobolev (dir.region N) m f ∧
      endSobolevNorm (dir.region N) m f ≤
        ∑ _ab ∈ chartMultiIndices m, chartSobolevNorm (window σ N b) m 2 f := by
  classical
  have hSo : IsOpen (dir.region N).strip := (dir.region N).isOpen_strip
  have hWo : IsOpen (window σ N b) := isOpen_window σ N b
  have h' := h
  obtain ⟨G, hG⟩ := h'
  set far : Set PlaneCoord := {y | b < σ * (y 1 - N)} with hfar
  have hfaro : IsOpen far := isOpen_lt continuous_const (continuous_dist σ N)
  have hfarS : far ⊆ (dir.region N).strip := by
    intro y hy
    rw [hstrip]
    exact lt_trans hb0 hy
  have hfar0 : f =ᵐ[volume.restrict far] fun _ => 0 := by
    refine (ae_restrict_mem hfaro.measurableSet).mono fun y hy => ?_
    exact hb y (le_of_lt hy)
  have hex : ∀ ab ∈ chartMultiIndices m, ∃ g,
      chartWeakDerivWord (dir.region N).strip (chartDirectionWord ab) f g := by
    intro ab hab
    refine word_of_local hSo _ _ fun x hx => ?_
    by_cases hx' : σ * (x 1 - N) < b + 1
    · set c : PlaneCoord := (-(⌊x 0⌋ : ℝ)) • planeDir 0 with hc
      set W : Set PlaneCoord := {y | y + c ∈ window σ N b} with hW
      have hWopen : IsOpen W := hWo.preimage (continuous_id.add continuous_const)
      refine ⟨W, hWopen, ?_, ?_, fun y => G ab (y + c), ?_⟩
      · have h0 : (x + c) 0 = Int.fract (x 0) := fract_shift x
        refine ⟨?_, ?_⟩
        · rw [h0]
          exact ⟨lt_of_lt_of_le (by norm_num) (Int.fract_nonneg _),
            lt_trans (Int.fract_lt_one _) (by norm_num)⟩
        · rw [hc, shift_dist]
          exact ⟨by rw [hstrip] at hx; exact hx, hx'⟩
      · intro y hy
        have h1 := hy.2.1
        rw [hc, shift_dist] at h1
        rw [hstrip]
        exact h1
      · have h1 := ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.word_translate hWo c
          (chartDirectionWord ab) f (G ab) (hG ab hab).1
        have e : (fun y => f (y + c)) = f := by
          funext y
          have := periodic_int' hf (-⌊x 0⌋) y
          rwa [Int.cast_neg] at this
        rw [e] at h1
        exact h1
    · refine ⟨far, hfaro, ?_, hfarS, fun _ => 0, ?_⟩
      · exact lt_of_lt_of_le (by linarith) (not_lt.1 hx')
      · exact (chartWeakDerivWord_congr far _ hfar0 _).2 (word_zero far _)
  choose! H hH using hex
  have hHf : ∀ ab ∈ chartMultiIndices m,
      ∀ᵐ y ∂volume.restrict (dir.region N).period, ‖H ab y‖ₑ ^ (2:ℝ) ≤
        (window σ N b).indicator (fun z => ‖G ab z‖ₑ ^ (2:ℝ)) y := by
    intro ab hab
    have hWS : window σ N b ⊆ (dir.region N).strip := by
      intro y hy
      rw [hstrip]
      exact hy.2.1
    have e1 : H ab =ᵐ[volume.restrict (window σ N b)] G ab :=
      weakWordUnique_ae _ hWo _ _ _ _ _ EventuallyEq.rfl
        (word_restrict hSo hWo hWS _ _ _ (hH ab hab)) (hG ab hab).1
    have e2 : H ab =ᵐ[volume.restrict far] fun _ => 0 :=
      weakWordUnique_ae _ hfaro _ _ _ _ _ hfar0 (word_restrict hSo hfaro hfarS _ _ _ (hH ab hab))
        (word_zero far _)
    have e1' := (ae_restrict_iff' hWo.measurableSet).1 e1
    have e2' := (ae_restrict_iff' hfaro.measurableSet).1 e2
    have hper : ∀ᵐ y ∂volume.restrict (dir.region N).period, y ∈ (dir.region N).strip := by
      have h1 : ∀ᵐ y ∂volume.restrict (dir.region N).strip, y ∈ (dir.region N).strip :=
        ae_restrict_mem hSo.measurableSet
      exact h1.filter_mono (ae_mono (period_le_strip dir N))
    have hper0 : ∀ᵐ y ∂volume.restrict (dir.region N).period, y 0 ∈ Ico (0:ℝ) 1 := by
      have h1 : MeasurableSet {y : PlaneCoord | y 0 ∈ Ico (0:ℝ) 1} :=
        measurableSet_Ico.preimage
          (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.measurable
      refine ae_restrict_of_ae_restrict_of_subset (t := {y : PlaneCoord | y 0 ∈ Ico (0:ℝ) 1})
        (fun y hy => hperiod y hy) (ae_restrict_mem h1)
    filter_upwards [ae_restrict_of_ae e1', ae_restrict_of_ae e2', hper, hper0] with y h1 h2 h3 h4
    by_cases hy : y ∈ window σ N b
    · rw [indicator_of_mem hy, h1 hy]
    · have hd : b < σ * (y 1 - N) := by
        have h5 : 0 < σ * (y 1 - N) := by
          rw [hstrip] at h3
          exact h3
        by_contra hcon
        exact hy ⟨⟨lt_of_lt_of_le (by norm_num) h4.1, lt_trans h4.2 (by norm_num)⟩, h5,
          lt_of_le_of_lt (not_lt.1 hcon) (by linarith)⟩
      rw [h2 hd]
      simp
  have hfin : ∀ ab ∈ chartMultiIndices m,
      ∫⁻ y in (dir.region N).period, ‖H ab y‖ₑ ^ (2:ℝ) ≤
        ∫⁻ y in window σ N b, ‖G ab y‖ₑ ^ (2:ℝ) := by
    intro ab hab
    refine (lintegral_mono_ae (hHf ab hab)).trans ?_
    rw [← lintegral_indicator hWo.measurableSet]
    exact lintegral_mono' Measure.restrict_le_self le_rfl
  have hrpow : ∀ ab ∈ chartMultiIndices m,
      eLpNorm (G ab) 2 (volume.restrict (window σ N b)) =
        (∫⁻ y in window σ N b, ‖G ab y‖ₑ ^ (2:ℝ)) ^ (1 / 2 : ℝ) := by
    intro ab _
    rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
    norm_num
  have htop : ∀ ab ∈ chartMultiIndices m, ∫⁻ y in window σ N b, ‖G ab y‖ₑ ^ (2:ℝ) < ⊤ := by
    intro ab hab
    have h1 := (hG ab hab).2.2
    rw [hrpow ab hab] at h1
    exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).1 h1
  have hjet : HasEndWeakJet (dir.region N) m f H := fun ab hab =>
    ⟨hH ab hab, lt_of_le_of_lt (hfin ab hab) (htop ab hab)⟩
  have hper : IsEndPeriodic (dir.region N) f := Eventually.of_forall hf
  refine ⟨⟨hper, H, hjet⟩, ?_⟩
  have hHm : ∀ ab ∈ chartMultiIndices m,
      AEStronglyMeasurable (H ab) (volume.restrict (dir.region N).period) := by
    intro ab hab
    have h1 : AEStronglyMeasurable (H ab) (volume.restrict (dir.region N).strip) := by
      cases w : chartDirectionWord ab with
      | nil =>
        have h2 := hH ab hab
        rw [w] at h2
        have h3 : AEStronglyMeasurable f (volume.restrict (dir.region N).strip) := by
          have h4 : ∀ x ∈ (dir.region N).strip, ∃ W : Set PlaneCoord, IsOpen W ∧ x ∈ W ∧
              AEStronglyMeasurable f (volume.restrict W) := by
            intro x hx
            by_cases hx' : σ * (x 1 - N) < b + 1
            · set c : PlaneCoord := (-(⌊x 0⌋ : ℝ)) • planeDir 0 with hc
              have h00 : ((0:ℕ), (0:ℕ)) ∈ chartMultiIndices m :=
                XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization.extMem_idx.mpr
                  (Nat.zero_le _)
              have h5 : AEStronglyMeasurable f (volume.restrict (window σ N b)) := by
                have h6 : f =ᵐ[volume.restrict (window σ N b)] G (0, 0) := (hG (0, 0) h00).1
                exact (hG (0, 0) h00).2.1.congr h6.symm
              refine ⟨{y | y + c ∈ window σ N b},
                hWo.preimage (continuous_id.add continuous_const), ?_, ?_⟩
              · refine ⟨?_, ?_⟩
                · have h0 : (x + c) 0 = Int.fract (x 0) := fract_shift x
                  rw [h0]
                  exact ⟨lt_of_lt_of_le (by norm_num) (Int.fract_nonneg _),
                    lt_trans (Int.fract_lt_one _) (by norm_num)⟩
                · rw [hc, shift_dist]
                  exact ⟨by rw [hstrip] at hx; exact hx, hx'⟩
              · have h7 := h5.comp_measurePreserving
                  ((measurePreserving_add_right volume c).restrict_preimage hWo.measurableSet)
                have e : (f ∘ fun y => y + c) = f := by
                  funext y
                  have := periodic_int' hf (-⌊x 0⌋) y
                  rwa [Int.cast_neg] at this
                rwa [e] at h7
            · refine ⟨far, hfaro, lt_of_lt_of_le (by linarith) (not_lt.1 hx'),
                (aestronglyMeasurable_const (b := (0:ℝ))).congr hfar0.symm⟩
          choose W hWo' hxW hWm using h4
          obtain ⟨T, hT, hU⟩ := TopologicalSpace.isOpen_iUnion_countable
            (fun x : (dir.region N).strip => W x.1 x.2) (fun x => hWo' x.1 x.2)
          have hsub : (dir.region N).strip ⊆ ⋃ x ∈ T, W x.1 x.2 := by
            rw [hU]
            exact fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hxW x hx⟩
          haveI := hT.to_subtype
          have h8 : AEStronglyMeasurable f (volume.restrict (⋃ x : T, W x.1.1 x.1.2)) :=
            aestronglyMeasurable_iUnion_iff.2 fun x => hWm _ _
          rw [biUnion_eq_iUnion] at hsub
          exact h8.mono_measure (Measure.restrict_mono hsub le_rfl)
        exact h3.congr h2
      | cons v w' =>
        have h2 := hH ab hab
        rw [w] at h2
        obtain ⟨g', -, hd⟩ := h2
        exact hd.2.1.aestronglyMeasurable
    exact h1.mono_measure (period_le_strip dir N)
  refine (endNorm_jet hjet hHm).2.trans (Finset.sum_le_sum fun ab hab => ?_)
  have h1 : eLpNorm (H ab) 2 (volume.restrict (dir.region N).period) ≤
      eLpNorm (G ab) 2 (volume.restrict (window σ N b)) := by
    rw [hrpow ab hab, eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
    norm_num
    refine ENNReal.rpow_le_rpow ?_ (by norm_num)
    have := hfin ab hab
    simpa only [ENNReal.rpow_two] using this
  refine (ENNReal.toReal_mono (hG ab hab).2.eLpNorm_ne_top h1).trans ?_
  exact (le_cnorm hWo h (fun cd hcd => (hG cd hcd).1) hab).2

/-! ### Compactness -/

theorem derBound_test {c : PlaneCoord → ℝ} (hc : ∀ m : ℕ, ContDiff ℝ m c)
    (hs : HasCompactSupport c) (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ m ≤ n, ∀ x, ‖iteratedFDeriv ℝ m c x‖ ≤ B := by
  have h : ∀ m : ℕ, ∃ B : ℝ, ∀ x, ‖iteratedFDeriv ℝ m c x‖ ≤ B := fun m =>
    (hs.iteratedFDeriv m).exists_bound_of_continuous ((hc m).continuous_iteratedFDeriv le_rfl)
  choose B hB using h
  have hB0 : ∀ m, 0 ≤ B m := fun m => (norm_nonneg _).trans (hB m 0)
  refine ⟨∑ m ∈ Finset.range (n + 1), B m, Finset.sum_nonneg fun _ _ => hB0 _, fun m hm x => ?_⟩
  exact (hB m x).trans (Finset.single_le_sum (f := B) (fun _ _ => hB0 _)
    (Finset.mem_range.2 (by omega)))

theorem jet_shifts {U : Set PlaneCoord} (hU : IsOpen U) {f : PlaneCoord → ℝ}
    {G : ℕ × ℕ → PlaneCoord → ℝ} {n : ℕ} (hG : IsWordJet U n f G) :
    ∀ (s : ℕ) (ab : ℕ × ℕ), ab.1 + ab.2 = s → s ≤ n →
      IsWordJet U (n - s) (s.casesOn f fun _ => G ab) (fun cd => G (cd + ab))
  | 0, ab, h, _ => by
    have e : ab = (0, 0) := by
      ext <;> simp <;> omega
    subst e
    simpa using hG
  | s + 1, ab, h, hs => by
    obtain ⟨d, ab', h', e⟩ : ∃ (d : Fin 2) (ab' : ℕ × ℕ), ab'.1 + ab'.2 = s ∧
        ab = ab' + if d = 0 then (1, 0) else (0, 1) := by
      by_cases h0 : ab.1 = 0
      · refine ⟨1, (ab.1, ab.2 - 1), ?_, ?_⟩
        · show ab.1 + (ab.2 - 1) = s
          omega
        · ext <;> simp <;> omega
      · refine ⟨0, (ab.1 - 1, ab.2), ?_, ?_⟩
        · show ab.1 - 1 + ab.2 = s
          omega
        · ext <;> simp <;> omega
    have ih := jet_shifts hU hG s ab' h' (by omega)
    have en : n - s = n - (s + 1) + 1 := by omega
    rw [en] at ih
    have h1 := IsWordJet.shift hU ih d
    have e1 : (fun cd => G (cd + (if d = 0 then (1, 0) else (0, 1)) + ab')) =
        fun cd => G (cd + ab) := by
      funext cd
      rw [e, add_assoc, add_comm ab']
    have e2 : G ((if d = 0 then (1, 0) else (0, 1)) + ab') = G ab := by
      rw [e, add_comm]
    simp only [e1, e2] at h1
    exact h1

/-- Bounded jets of order `m` are precompact of order `m - 1` after multiplication by a test
function. -/
theorem rellich {U : Set PlaneCoord} (hU : IsOpen U) {m : ℕ} (hm : 1 ≤ m) {c : PlaneCoord → ℝ}
    (hc : IsChartTestFunction U c) (u : ℕ → PlaneCoord → ℝ) (G : ℕ → ℕ × ℕ → PlaneCoord → ℝ)
    (hG : ∀ n, IsWordJet U m (u n) (G n))
    (hL : ∀ n, ∀ ab ∈ chartMultiIndices m, Memℒp (G n ab) 2 (volume.restrict U))
    (M : ℝ) (hM : ∀ n, ∀ ab ∈ chartMultiIndices m,
      (eLpNorm (G n ab) 2 (volume.restrict U)).toReal ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ i j : ℕ, N ≤ i → N ≤ j →
      IsChartSobolev U (m - 1) 2 (fun x => c x * (u (φ i) x - u (φ j) x)) ∧
      chartSobolevNorm U (m - 1) 2 (fun x => c x * (u (φ i) x - u (φ j) x)) < ε := by
  classical
  have h00 : ((0:ℕ), (0:ℕ)) ∈ chartMultiIndices m :=
    XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization.extMem_idx.mpr (Nat.zero_le _)
  have M0 : 0 ≤ M := ENNReal.toReal_nonneg.trans (hM 0 _ h00)
  obtain ⟨L, hLc, hKL, hLU⟩ := exists_compact_between hc.2.1 hU hc.2.2
  have hdisj : Disjoint (interior L)ᶜ (tsupport c) := by
    rw [disjoint_compl_left_iff_subset]
    exact hKL
  obtain ⟨χm, hχ0, hχ1, -⟩ := exists_smooth_zero_one_of_isClosed 𝓘(ℝ, PlaneCoord)
    isOpen_interior.isClosed_compl (isClosed_tsupport c) hdisj
  set χ : PlaneCoord → ℝ := fun x => χm x with hχdef
  have hχs : ∀ r : ℕ, ContDiff ℝ r χ := fun r =>
    (contMDiff_iff_contDiff.1 χm.contMDiff).of_le (by exact_mod_cast le_top)
  have hχsupp : tsupport χ ⊆ L := by
    refine closure_minimal (fun x hx => ?_) hLc.isClosed
    by_contra h
    exact hx (hχ0 (fun h' => h (interior_subset h')))
  have hχt : IsChartTestFunction U χ :=
    ⟨hχs, hLc.of_isClosed_subset (isClosed_tsupport χ) hχsupp, hχsupp.trans hLU⟩
  obtain ⟨Bχ, hBχ0, hBχ⟩ := derBound_test hχs hχt.2.1 1
  obtain ⟨Bc, hBc0, hBc⟩ := derBound_test hc.1 hc.2.1 (m - 1)
  -- the derivatives of order at most `m - 1` are in `W^{1,2}`
  have hw : ∀ (ab : ℕ × ℕ), ab ∈ chartMultiIndices (m - 1) → ∀ n,
      IsWordJet U 1 (G n ab) (fun cd => G n (cd + ab)) := by
    intro ab hab n
    have habm : ab.1 + ab.2 ≤ m - 1 :=
      XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization.extMem_idx.mp hab
    have h1 := jet_shifts hU (hG n) (ab.1 + ab.2) ab rfl (by omega)
    have h2 := h1.mono (show 1 ≤ m - (ab.1 + ab.2) by omega)
    cases hs : ab.1 + ab.2 with
    | zero =>
      have e : ab = (0, 0) := by
        ext <;> simp <;> omega
      subst e
      intro cd hcd
      have h3 := h2 cd hcd
      rw [hs] at h3
      have h4 : u n =ᵐ[volume.restrict U] G n (0, 0) := hG n (0, 0) h00
      exact (chartWeakDerivWord_congr U _ h4 _).1 h3
    | succ s =>
      rw [hs] at h2
      exact h2
  have hidx : ∀ ab ∈ chartMultiIndices (m - 1), ∀ cd ∈ chartMultiIndices 1,
      cd + ab ∈ chartMultiIndices m := by
    intro ab hab cd hcd
    rw [XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization.extMem_idx] at hab hcd ⊢
    simp only [Prod.fst_add, Prod.snd_add]
    omega
  have hsob : ∀ ab ∈ chartMultiIndices (m - 1), ∀ n,
      HasChartWeakJet U 1 2 (G n ab) (fun cd => G n (cd + ab)) := fun ab hab n cd hcd =>
    ⟨hw ab hab n cd hcd, hL n _ (hidx ab hab cd hcd)⟩
  have hbound : ∀ ab ∈ chartMultiIndices (m - 1), ∃ B : ℝ, ∀ n,
      chartSobolevNorm U 1 2 (fun x => χ x * G n ab x) ≤ B := by
    intro ab hab
    refine ⟨∑ _e ∈ chartMultiIndices 1, 2 ^ 1 * Bχ * ∑ _cd ∈ chartMultiIndices 1, M,
      fun n => ?_⟩
    have hjet := (hw ab hab n).mul hU (a := χ) (fun r => (hχs r).contDiffOn)
    have hpt : ∀ e ∈ chartMultiIndices 1, ∀ᵐ x ∂volume.restrict U,
        ‖evalTerms (termsXY χ e.2 e.1) (fun cd => G n (cd + ab)) x‖ ≤
          2 ^ 1 * Bχ * ∑ cd ∈ chartMultiIndices 1, ‖G n (cd + ab) x‖ := by
      intro e he
      refine (ae_restrict_mem hU.measurableSet).mono fun x hx => ?_
      have := terms_bound hU (α := χ) (fun r => (hχs r).contDiffOn)
        (XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization.extMem_idx.mp he) hx hBχ0
        (fun r hr => hBχ r hr x) (fun cd => G n (cd + ab))
      simpa only [Real.norm_eq_abs] using this
    have hmem : ∀ cd ∈ chartMultiIndices 1,
        Memℒp (fun x => ‖G n (cd + ab) x‖) 2 (volume.restrict U) := fun cd hcd =>
      (hL n _ (hidx ab hab cd hcd)).norm
    have hsum : Memℒp (fun x => 2 ^ 1 * Bχ * ∑ cd ∈ chartMultiIndices 1, ‖G n (cd + ab) x‖) 2
        (volume.restrict U) := (memℒp_finset_sum _ hmem).const_mul _
    have hsm : eLpNorm (fun x => 2 ^ 1 * Bχ * ∑ cd ∈ chartMultiIndices 1, ‖G n (cd + ab) x‖) 2
        (volume.restrict U) ≤
        ENNReal.ofReal (2 ^ 1 * Bχ * ∑ _cd ∈ chartMultiIndices 1, M) := by
      have h1 := l2_le_sum (μ := volume.restrict U) (s := chartMultiIndices 1)
        (f := fun cd x => ‖G n (cd + ab) x‖) (C := 2 ^ 1 * Bχ) (by positivity) hmem
      refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun cd hcd => ?_) (by positivity)
      rw [eLpNorm_norm]
      exact hM n _ (hidx ab hab cd hcd)
    have hm2 : ∀ e ∈ chartMultiIndices 1,
        AEStronglyMeasurable (evalTerms (termsXY χ e.2 e.1) (fun cd => G n (cd + ab)))
          (volume.restrict U) := fun e he =>
      terms_meas hU (fun r => (hχs r).contDiffOn)
        (XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization.extMem_idx.mp he)
        (fun cd hcd => (hL n _ (hidx ab hab cd
          (XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization.extMem_idx.mpr
            hcd))).aestronglyMeasurable)
    have hjet2 : HasChartWeakJet U 1 2 (fun x => χ x * G n ab x)
        (fun e => evalTerms (termsXY χ e.2 e.1) (fun cd => G n (cd + ab))) := fun e he =>
      ⟨hjet e he, hsum.mono' (hm2 e he) (hpt e he)⟩
    refine (cnorm_le_sum hU hjet2).trans (Finset.sum_le_sum fun e he => ?_)
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      ((eLpNorm_mono_ae_real (hpt e he)).trans hsm)).trans_eq (ENNReal.toReal_ofReal ?_)
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => M0)
  -- a common subsequence
  set P : chartMultiIndices (m - 1) → (ℕ → ℕ) → Prop := fun ab ns =>
    ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ i j : ℕ, N ≤ i → N ≤ j →
      eLpNorm (fun x => χ x * (G (ns i) ab.1 x - G (ns j) ab.1 x)) 2 (volume.restrict U) <
        ENNReal.ofReal δ with hP
  obtain ⟨φ, hφ, hall⟩ := exists_common_subseq (J := chartMultiIndices (m - 1)) P
    (fun ab ns _ => by
      obtain ⟨B, hB⟩ := hbound ab.1 ab.2
      obtain ⟨v, hv, h⟩ := XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.Rellich.lp_compact_cutoff
        hU χ hχt exponent_two (fun n => G (ns n) ab.1)
        (fun n => ⟨_, hsob ab.1 ab.2 (ns n)⟩) ⟨B, fun n => hB (ns n)⟩
      exact ⟨v, hv, h⟩)
    (fun ab ns ms hms h δ hδ => by
      obtain ⟨N, hN⟩ := h δ hδ
      exact ⟨N, fun i j hi hj => hN _ _ (hi.trans (hms.id_le i)) (hj.trans (hms.id_le j))⟩)
  refine ⟨φ, hφ, fun ε hε => ?_⟩
  set T : ℝ := ((chartMultiIndices (m - 1)).card : ℝ) with hT
  have T0 : 0 ≤ T := Nat.cast_nonneg _
  set K : ℝ := T * (2 ^ (m - 1) * Bc * T) with hK
  have K0 : 0 ≤ K := mul_nonneg T0 (mul_nonneg (mul_nonneg (by positivity) hBc0) T0)
  set δ : ℝ := ε / (K + 1) with hδdef
  have hδ : 0 < δ := div_pos hε (by linarith)
  have hev : ∀ ab : chartMultiIndices (m - 1), ∀ᶠ N : ℕ in atTop, ∀ i j : ℕ, N ≤ i → N ≤ j →
      eLpNorm (fun x => χ x * (G (φ i) ab.1 x - G (φ j) ab.1 x)) 2 (volume.restrict U) <
        ENNReal.ofReal δ := by
    intro ab
    obtain ⟨N, hN⟩ := hall ab δ hδ
    exact eventually_atTop.2 ⟨N, fun N' hN' i j hi hj => hN i j (hN'.trans hi) (hN'.trans hj)⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_all.2 hev)
  refine ⟨N, fun i j hi hj => ?_⟩
  have hsub : m - 1 ≤ m := Nat.sub_le _ _
  set D : ℕ × ℕ → PlaneCoord → ℝ := fun ab x => G (φ i) ab x - G (φ j) ab x with hD
  have hDjet : IsWordJet U (m - 1) (fun x => u (φ i) x - u (φ j) x) D :=
    (jet_sub hU (hG (φ i)) (hG (φ j))).mono hsub
  have hjet := hDjet.mul hU (a := c) (fun r => (hc.1 r).contDiffOn)
  have hDm : ∀ ab ∈ chartMultiIndices (m - 1), Memℒp (D ab) 2 (volume.restrict U) := by
    intro ab hab
    have h1 : ab ∈ chartMultiIndices m := by
      rw [XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization.extMem_idx] at hab ⊢
      omega
    exact (hL (φ i) ab h1).sub (hL (φ j) ab h1)
  have hχD : ∀ ab ∈ chartMultiIndices (m - 1),
      Memℒp (fun x => ‖χ x * D ab x‖) 2 (volume.restrict U) ∧
        eLpNorm (fun x => χ x * D ab x) 2 (volume.restrict U) ≤ ENNReal.ofReal δ := by
    intro ab hab
    have h1 := (hN N le_rfl ⟨ab, hab⟩ i j hi hj).le
    refine ⟨Memℒp.norm ⟨(hχs 0).continuous.aestronglyMeasurable.mul (hDm ab hab).1,
      lt_of_le_of_lt h1 ENNReal.ofReal_lt_top⟩, h1⟩
  have hpt : ∀ e ∈ chartMultiIndices (m - 1), ∀ᵐ x ∂volume.restrict U,
      ‖evalTerms (termsXY c e.2 e.1) D x‖ ≤
        2 ^ (m - 1) * Bc * ∑ cd ∈ chartMultiIndices (m - 1), ‖χ x * D cd x‖ := by
    intro e he
    refine (ae_restrict_mem hU.measurableSet).mono fun x hx => ?_
    by_cases hxs : x ∈ tsupport c
    · have h1 : χ x = 1 := hχ1 hxs
      have := terms_bound hU (α := c) (fun r => (hc.1 r).contDiffOn)
        (XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization.extMem_idx.mp he) hx hBc0
        (fun r hr => hBc r hr x) D
      simpa only [Real.norm_eq_abs, h1, one_mul] using this
    · have h1 : EqOn c (fun _ => 0) (U ∩ (tsupport c)ᶜ) := fun y hy =>
        image_eq_zero_of_nmem_tsupport hy.2
      rw [eval_zero_open (hU.inter (isClosed_tsupport c).isOpen_compl) h1 ⟨hx, hxs⟩ e D,
        norm_zero]
      exact mul_nonneg (mul_nonneg (by positivity) hBc0)
        (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hsum : Memℒp (fun x => 2 ^ (m - 1) * Bc *
      ∑ cd ∈ chartMultiIndices (m - 1), ‖χ x * D cd x‖) 2 (volume.restrict U) :=
    (memℒp_finset_sum _ fun cd hcd => (hχD cd hcd).1).const_mul _
  have hsm : eLpNorm (fun x => 2 ^ (m - 1) * Bc *
      ∑ cd ∈ chartMultiIndices (m - 1), ‖χ x * D cd x‖) 2 (volume.restrict U) ≤
      ENNReal.ofReal (2 ^ (m - 1) * Bc * ∑ _cd ∈ chartMultiIndices (m - 1), δ) := by
    have h1 := l2_le_sum (μ := volume.restrict U) (s := chartMultiIndices (m - 1))
      (f := fun cd x => ‖χ x * D cd x‖) (C := 2 ^ (m - 1) * Bc) (mul_nonneg (by positivity) hBc0)
      (fun cd hcd => (hχD cd hcd).1)
    refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun cd hcd => ?_)
      (mul_nonneg (by positivity) hBc0)
    rw [eLpNorm_norm]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hχD cd hcd).2).trans_eq
      (ENNReal.toReal_ofReal hδ.le)
  have hm2 : ∀ e ∈ chartMultiIndices (m - 1),
      AEStronglyMeasurable (evalTerms (termsXY c e.2 e.1) D) (volume.restrict U) := fun e he =>
    terms_meas hU (fun r => (hc.1 r).contDiffOn)
      (XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization.extMem_idx.mp he)
      (fun cd hcd => (hDm cd
        (XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization.extMem_idx.mpr
          hcd)).aestronglyMeasurable)
  have hjet2 : HasChartWeakJet U (m - 1) 2 (fun x => c x * (u (φ i) x - u (φ j) x))
      (fun e => evalTerms (termsXY c e.2 e.1) D) := fun e he =>
    ⟨hjet e he, hsum.mono' (hm2 e he) (hpt e he)⟩
  refine ⟨⟨_, hjet2⟩, ?_⟩
  have h2 : ∀ e ∈ chartMultiIndices (m - 1),
      (eLpNorm (evalTerms (termsXY c e.2 e.1) D) 2 (volume.restrict U)).toReal ≤
        2 ^ (m - 1) * Bc * (T * δ) := by
    intro e he
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      ((eLpNorm_mono_ae_real (hpt e he)).trans hsm)).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_ofReal]
    exact mul_nonneg (mul_nonneg (by positivity) hBc0) (mul_nonneg T0 hδ.le)
  refine lt_of_le_of_lt ((cnorm_le_sum hU hjet2).trans (Finset.sum_le_sum h2)) ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have e : T * (2 ^ (m - 1) * Bc * (T * δ)) = K * δ := by
    rw [hK]
    ring
  rw [e, hδdef, mul_div_assoc', div_lt_iff₀ (by linarith : (0:ℝ) < K + 1)]
  nlinarith

end ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Cokernel
end
