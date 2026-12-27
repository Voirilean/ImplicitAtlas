import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.KernelRange.Charts
import ImplicitAtlas.Specs.Full.EL.CylindricalRealization
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.SemiFredholm.Proof

/-!
# Finite dimensional kernel and closed range of the weighted cylindrical operator

Pardon, arXiv:1309.2370v6, Lemma B.5.2 (p. 145) and C.4; Lockhart–McOwen.  The source norm is
controlled by the target norm and finitely many compact quantities: on the chart cores by interior
estimates and transport between charts, at the far ends by the estimate of the translation
invariant limit operator, and on the remaining compact part of every end by interior estimates and
the estimate at the start edge.  Peetre's lemma then gives the two properties.
-/

noncomputable section
namespace ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.KernelRange
open ImplicitAtlas.Full.EL MeasureTheory Filter Set Matrix Metric
open ImplicitAtlas.Full.EL.Impl.SobolevSectionsBanach.Algebra
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op
  (isOpen_punctured isOpen_puncturedCore order_pos endNorm_jet period_le_strip)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Regularity
  (glue_uniform norm_eq_jet eLpNorm_le_sum_cover)
open scoped ENNReal Topology ContDiff

variable {ι : Type} [Fintype ι] [DecidableEq ι] {D : CylindricalEllipticData ι} {k : ℕ}
  {δb δm : ℝ}

/-- A quantity of the source controlled by the target norm of the weak image and a probe. -/
def Ctrl (D : CylindricalEllipticData ι) (k : ℕ) (δb δm : ℝ) (g : SrcTuple D → ℝ) : Prop :=
  ∃ q : SrcTuple D → ℝ, IsProbe D k δb δm q ∧ ∃ C : ℝ, 0 ≤ C ∧
    ∀ s ∈ srcSections D k δb δm, ∀ η ∈ tgtSections D k δb δm, IsWeakImage D δb δm s η →
      g s ≤ C * (tgtNorm D k δb δm η + q s)

theorem ctrl_probe {q : SrcTuple D → ℝ} (hq : IsProbe D k δb δm q) : Ctrl D k δb δm q :=
  ⟨q, hq, 1, zero_le_one, fun s _ η _ _ => by
    rw [one_mul]
    exact le_add_of_nonneg_left (tgtNorm_nonneg η)⟩

theorem Ctrl.add {g h : SrcTuple D → ℝ} (hg : Ctrl D k δb δm g) (hh : Ctrl D k δb δm h) :
    Ctrl D k δb δm (fun s => g s + h s) := by
  obtain ⟨q, hq, C, hC, hg⟩ := hg
  obtain ⟨r, hr, C', hC', hh⟩ := hh
  refine ⟨fun s => q s + r s, hq.add hr, C + C', add_nonneg hC hC', fun s hs η hη hw => ?_⟩
  have a := hg s hs η hη hw
  have b := hh s hs η hη hw
  have t := tgtNorm_nonneg (D := D) (k := k) (δb := δb) (δm := δm) η
  have q0 := hq.nonneg s
  have r0 := hr.nonneg s
  show g s + h s ≤ (C + C') * (tgtNorm D k δb δm η + (q s + r s))
  nlinarith [mul_nonneg hC r0, mul_nonneg hC' q0]

theorem Ctrl.mono {g h : SrcTuple D → ℝ} (hh : Ctrl D k δb δm h)
    (hle : ∀ s ∈ srcSections D k δb δm, ∀ η ∈ tgtSections D k δb δm, IsWeakImage D δb δm s η →
      g s ≤ h s) : Ctrl D k δb δm g := by
  obtain ⟨q, hq, C, hC, hh⟩ := hh
  exact ⟨q, hq, C, hC, fun s hs η hη hw => (hle s hs η hη hw).trans (hh s hs η hη hw)⟩

theorem ctrl_sum {α : Type*} (t : Finset α) {g : α → SrcTuple D → ℝ}
    (h : ∀ j ∈ t, Ctrl D k δb δm (g j)) : Ctrl D k δb δm (fun s => ∑ j ∈ t, g j s) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using ctrl_probe (isProbe_zero (D := D) (k := k) (δb := δb) (δm := δm))
  | @insert a t ha ih =>
    have e : (fun s => ∑ j ∈ insert a t, g j s) = fun s => g a s + ∑ j ∈ t, g j s := by
      funext s
      rw [Finset.sum_insert ha]
    rw [e]
    exact (h a (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Loc.uniform {α : Type*} (t : Finset α) (f : α → SrcTuple D → PlaneCoord → ι → ℝ)
    (V : α → Set PlaneCoord) (h : ∀ j ∈ t, Loc D k δb δm (f j) (V j)) :
    ∃ q : SrcTuple D → ℝ, IsProbe D k δb δm q ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ s ∈ srcSections D k δb δm, ∀ η ∈ tgtSections D k δb δm, IsWeakImage D δb δm s η →
        ∀ j ∈ t, IsChartSobolevVec (V j) k 2 (f j s) ∧
          chartSobolevNormVec (V j) k 2 (f j s) ≤ C * (tgtNorm D k δb δm η + q s) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, isProbe_zero, 0, le_rfl, fun _ _ _ _ _ j hj => by simp at hj⟩
  | @insert a t ha ih =>
    obtain ⟨q, hq, C, hC, hu⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    obtain ⟨r, hr, C', hC', hv⟩ := h a (Finset.mem_insert_self _ _)
    refine ⟨fun s => q s + r s, hq.add hr, C + C', add_nonneg hC hC',
      fun s hs η hη hw j hj => ?_⟩
    have t0 := tgtNorm_nonneg (D := D) (k := k) (δb := δb) (δm := δm) η
    have q0 := hq.nonneg s
    have r0 := hr.nonneg s
    rcases Finset.mem_insert.1 hj with rfl | hj
    · obtain ⟨m, n⟩ := hv s hs η hη hw
      refine ⟨m, n.trans ?_⟩
      show C' * (tgtNorm D k δb δm η + r s) ≤
        (C + C') * (tgtNorm D k δb δm η + (q s + r s))
      nlinarith [mul_nonneg hC (add_nonneg t0 (add_nonneg q0 r0)), mul_nonneg hC' q0]
    · obtain ⟨m, n⟩ := hu s hs η hη hw j hj
      refine ⟨m, n.trans ?_⟩
      show C * (tgtNorm D k δb δm η + q s) ≤
        (C + C') * (tgtNorm D k δb δm η + (q s + r s))
      nlinarith [mul_nonneg hC' (add_nonneg t0 (add_nonneg q0 r0)), mul_nonneg hC r0]

/-! ### The chart cores -/

theorem core_estimate (hD : D.Admissible k δb δm) (a : D.A) :
    Ctrl D k δb δm (fun s => chartSobolevNormVec (D.puncturedCore a) k 2 (s.1 a)) := by
  have hsub : D.puncturedCore a ⊆ D.puncturedTarget a := fun y hy =>
    ⟨(D.S.relCompact_core a).2 (subset_closure hy.1), hy.2⟩
  have hK : IsCompact (closure (D.puncturedCore a)) :=
    (D.S.relCompact_core a).1.of_isClosed_subset isClosed_closure
      (closure_mono fun y hy => hy.1)
  have data : ∀ z : closure (D.puncturedCore a), ∃ ρ : ℝ, 0 < ρ ∧
      Loc D k δb δm (fun s => s.1 a) (ball (z : PlaneCoord) ρ ∩ D.puncturedTarget a) := by
    intro z
    have hzt : (z : PlaneCoord) ∈ (D.S.chart a).target :=
      (D.S.relCompact_core a).2 (closure_mono (fun y hy => hy.1) z.2)
    by_cases hex : (D.S.chart a).symm z ∈ D.excisedSurf
    · exact excised_point hD a z.2 hex
    · obtain ⟨ρ, hρ, hb, h⟩ := chart_point hD a (z := z) ⟨hzt, hex⟩
      refine ⟨ρ, hρ, ?_⟩
      rwa [inter_eq_left.2 hb]
  choose ρ hρ hloc using data
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover
    (fun z : closure (D.puncturedCore a) => ball (z : PlaneCoord) (ρ z)) (fun _ => isOpen_ball)
    (fun z hz => mem_iUnion.2 ⟨⟨z, hz⟩, mem_ball_self (hρ _)⟩)
  obtain ⟨q, hq, C, hC, hu⟩ := Loc.uniform t (fun _ s => s.1 a)
    (fun z => ball (z : PlaneCoord) (ρ z) ∩ D.puncturedTarget a) (fun z _ => hloc z)
  set W : t → Set PlaneCoord := fun j =>
    ball ((j : closure (D.puncturedCore a)) : PlaneCoord) (ρ j) ∩ D.puncturedCore a with hW
  have hWo : ∀ j, IsOpen (W j) := fun j => isOpen_ball.inter (isOpen_puncturedCore hD a)
  have hcov : D.puncturedCore a ⊆ ⋃ j, W j := by
    intro y hy
    obtain ⟨z, hz⟩ := mem_iUnion.1 (ht (subset_closure hy))
    obtain ⟨hzt, hyz⟩ := mem_iUnion.1 hz
    exact mem_iUnion.2 ⟨⟨z, hzt⟩, hyz, hy⟩
  obtain ⟨Cg, hCg, hglue⟩ := glue_uniform t (D.puncturedCore a) (isOpen_puncturedCore hD a) W
    hWo hcov k 2 exponentTwo
  refine ⟨q, hq, Fintype.card ι * (Cg * (Fintype.card t * C)), by positivity,
    fun s hs η hη hw => ?_⟩
  set B := tgtNorm D k δb δm η + q s with hB
  have h1 : ∀ i, chartSobolevNorm (D.puncturedCore a) k 2 (fun y => s.1 a y i) ≤
      Cg * (Fintype.card t * (C * B)) := by
    intro i
    have hsubW : ∀ j : t, W j ⊆
        ball ((j : closure (D.puncturedCore a)) : PlaneCoord) (ρ j) ∩ D.puncturedTarget a :=
      fun j => inter_subset_inter_right _ hsub
    have hj : ∀ j : t, IsChartSobolev (W j) k 2 (fun y => s.1 a y i) ∧
        chartSobolevNorm (W j) k 2 (fun y => s.1 a y i) ≤ C * B := by
      intro j
      obtain ⟨m, n⟩ := hu s hs η hη hw j j.2
      refine ⟨isChartSobolevVec_restrict _ (W j) (hWo j) (hsubW j) k 2 m i,
        (chartSobolevNorm_restrict (hsubW j) (m i)).trans (le_trans ?_ n)⟩
      exact Finset.single_le_sum (f := fun i => chartSobolevNorm
        (ball ((j : closure (D.puncturedCore a)) : PlaneCoord) (ρ j) ∩ D.puncturedTarget a) k 2
        (fun y => s.1 a y i)) (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ i)
    refine (hglue (fun y => s.1 a y i) (fun _ y => s.1 a y i) (fun j => (hj j).1)
      (fun _ => EventuallyEq.rfl)).trans (mul_le_mul_of_nonneg_left ?_ hCg.le)
    refine (Finset.sum_le_sum fun j _ => (hj j).2).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  refine (Finset.sum_le_sum fun i _ => h1 i).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-! ### The ends -/

theorem period_le (e : D.E) :
    volume.restrict (D.endData e).region.period ≤
      volume.restrict ((D.endData e).region.strip ∩ strip01) := by
  have hm : MeasurableSet strip01 :=
    (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.measurable
      measurableSet_Ico
  have hsub : (D.endData e).region.period ⊆ strip01 := fun y hy => ⟨hy.1, hy.2.1⟩
  have h : volume.restrict (D.endData e).region.period ≤
      volume.restrict (D.endData e).region.strip :=
    period_le_strip (D.endData e).direction (D.endData e).start
  have h' := Measure.restrict_mono_measure h strip01
  rw [Measure.restrict_restrict hm, Measure.restrict_restrict hm,
    inter_eq_right.2 hsub, inter_comm] at h'
  exact h'

theorem strip_period (e : D.E) :
    (D.endData e).region.strip ∩ strip01 ⊆ (D.endData e).region.period := by
  intro y hy
  have h := (mem_strip_iff e y).1 hy.1
  rw [distance_eq] at h
  exact end_period (D.endData e).direction (D.endData e).start y hy.2 h

theorem jet_le_norm {W : Set PlaneCoord} (hW : IsOpen W) {m : ℕ} {f : PlaneCoord → ℝ}
    {G : ℕ × ℕ → PlaneCoord → ℝ} (hf : IsChartSobolev W m 2 f) {ab : ℕ × ℕ}
    (hab : ab ∈ chartMultiIndices m)
    (hG : chartWeakDerivWord W (chartDirectionWord ab) f (G ab)) :
    eLpNorm (G ab) 2 (volume.restrict W) ≤ ENNReal.ofReal (chartSobolevNorm W m 2 f) := by
  obtain ⟨H, hH⟩ := hf
  have e : G ab =ᵐ[volume.restrict W] H ab :=
    weakWordUnique_ae W hW _ _ _ _ _ EventuallyEq.rfl hG (hH ab hab).1
  have hfin : chartJetNormPow W m 2 H ≠ ⊤ := by
    refine (ENNReal.sum_lt_top.2 fun c hc => ?_).ne
    exact (eLpNorm_lt_top_iff_lintegral_rpow_nnnorm_lt_top (by norm_num) (by norm_num)).1
      (hH c hc).2.2
  rw [eLpNorm_congr_ae e, norm_eq_jet hW hH,
    ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hfin),
    eLpNorm_eq_lintegral_rpow_nnnorm (by norm_num) (by norm_num)]
  refine ENNReal.rpow_le_rpow ?_ (by norm_num)
  unfold chartJetNormPow
  exact Finset.single_le_sum
    (f := fun c => ∫⁻ x in W, (‖H c x‖₊ : ℝ≥0∞) ^ (2 : ℝ≥0∞).toReal)
    (fun _ _ => zero_le _) hab

/-- The estimate on the compact part of an end. -/
theorem near_estimate (hD : D.Admissible k δb δm) (e : D.E) (T : ℝ) :
    ∃ q : SrcTuple D → ℝ, IsProbe D k δb δm q ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ s ∈ srcSections D k δb δm, ∀ η ∈ tgtSections D k δb δm, IsWeakImage D δb δm s η →
        ∀ (i : ι) (G : ℕ × ℕ → PlaneCoord → ℝ),
          HasEndWeakJet (D.endData e).region k (fun y => s.2.2 e y i) G →
          ∀ ab ∈ chartMultiIndices k,
            l2 (Set.indicator {y | 0 < sg (D.endData e).direction * (y 1 - (D.endData e).start) ∧
              sg (D.endData e).direction * (y 1 - (D.endData e).start) ≤ T + 1} (G ab)) ≤
              C * (tgtNorm D k δb δm η + q s) := by
  set S := (D.endData e).region.strip with hS
  have hSo : IsOpen S := (D.endData e).region.isOpen_strip
  set d : PlaneCoord → ℝ := fun y =>
    sg (D.endData e).direction * (y 1 - (D.endData e).start) with hd
  have hdc : Continuous d := continuous_dist _ _
  set K : Set PlaneCoord := {y | (0 ≤ y 0 ∧ y 0 ≤ 1) ∧ 0 ≤ d y ∧ d y ≤ T + 1} with hKd
  have h0 : Continuous fun y : PlaneCoord => y 0 :=
    (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
  have hK : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · exact ((isClosed_le continuous_const h0).inter (isClosed_le h0 continuous_const)).inter
        ((isClosed_le continuous_const hdc).inter (isClosed_le hdc continuous_const))
    · refine isBounded_iff_forall_norm_le.2
        ⟨Real.sqrt (1 + (|T + 1| + |(D.endData e).start|) ^ 2), fun y hy => ?_⟩
      rw [EuclideanSpace.norm_eq]
      refine Real.sqrt_le_sqrt ?_
      rw [Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      have a : y 0 ^ 2 ≤ 1 := by nlinarith [hy.1.1, hy.1.2]
      have b : |y 1 - (D.endData e).start| = d y := by
        rw [← abs_of_nonneg hy.2.1, hd]
        simp only
        rw [abs_mul, abs_sg, one_mul]
      have c : |y 1| ≤ |T + 1| + |(D.endData e).start| := by
        have h1 := abs_sub_abs_le_abs_sub (y 1) (D.endData e).start
        rw [b] at h1
        linarith [hy.2.2, le_abs_self (T + 1)]
      have c' : y 1 ^ 2 ≤ (|T + 1| + |(D.endData e).start|) ^ 2 := by
        rw [← sq_abs (y 1)]
        exact pow_le_pow_left₀ (abs_nonneg _) c 2
      linarith
  have data : ∀ y : K, ∃ r : ℝ, 0 < r ∧
      Loc D k δb δm (fun s => s.2.2 e) (ball (y : PlaneCoord) r ∩ S) := by
    intro y
    have hdy : (D.endData e).region.distance y = d y := distance_eq e y
    rcases eq_or_lt_of_le y.2.2.1 with h | h
    · have hy0 : (D.endData e).region.distance y = 0 := by rw [hdy, ← h]
      obtain ⟨r, hr, hl⟩ := collar_start hD e hy0
      refine ⟨r, hr, rho_of_expr e (isOpen_ball.inter hSo) ?_ hl⟩
      exact (isCompact_closedBall (y : PlaneCoord) r).of_isClosed_subset isClosed_closure
        ((closure_mono inter_subset_left).trans closure_ball_subset_closedBall)
    · set R := d y / 2 with hRd
      have hR : 0 < R := by positivity
      have hRS : closedBall (y : PlaneCoord) R ⊆ S := by
        intro z hz
        rw [hS, mem_strip_iff]
        have h1 := distance_lip (D := D) e z y
        have h2 : dist z (y : PlaneCoord) ≤ R := hz
        rw [hdy] at h1
        linarith [(abs_le.1 h1).1]
      have hsub : ball (y : PlaneCoord) (R / 3) ⊆ S :=
        (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans hRS
      refine ⟨R / 3, by positivity, ?_⟩
      rw [inter_eq_left.2 hsub]
      refine rho_of_expr e isOpen_ball ?_ (end_interior hD e hR hRS)
      exact (isCompact_closedBall (y : PlaneCoord) (R / 3)).of_isClosed_subset isClosed_closure
        closure_ball_subset_closedBall
  choose r hr hloc using data
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun y : K => ball (y : PlaneCoord) (r y))
    (fun _ => isOpen_ball) (fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, mem_ball_self (hr _)⟩)
  obtain ⟨q, hq, C, hC, hu⟩ := Loc.uniform t (fun _ s => s.2.2 e)
    (fun y => ball (y : PlaneCoord) (r y) ∩ S) (fun y _ => hloc y)
  refine ⟨q, hq, Fintype.card t * C, by positivity, fun s hs η hη hw i G hG ab hab => ?_⟩
  set B := tgtNorm D k δb δm η + q s with hB
  have hB0 : 0 ≤ B := add_nonneg (tgtNorm_nonneg η) (hq.nonneg s)
  set A : Set PlaneCoord := {y | 0 < d y ∧ d y ≤ T + 1} with hA
  have hAm : MeasurableSet A :=
    (measurableSet_lt measurable_const hdc.measurable).inter
      (measurableSet_le hdc.measurable measurable_const)
  have h01m : MeasurableSet strip01 := h0.measurable measurableSet_Ico
  set U : Set PlaneCoord := A ∩ strip01 with hU
  have hUm : MeasurableSet U := hAm.inter h01m
  have hUS : U ⊆ S := by
    intro y hy
    rw [hS, mem_strip_iff, distance_eq]
    exact hy.1.1
  set V' : t → Set PlaneCoord := fun j =>
    U ∩ ball ((j : K) : PlaneCoord) (r j) with hV'
  have hcov : U ⊆ ⋃ j, V' j := by
    intro y hy
    have hyK : y ∈ K := ⟨⟨hy.2.1, hy.2.2.le⟩, hy.1.1.le, hy.1.2⟩
    obtain ⟨z, hz⟩ := mem_iUnion.1 (ht hyK)
    obtain ⟨hzt, hyz⟩ := mem_iUnion.1 hz
    exact mem_iUnion.2 ⟨⟨z, hzt⟩, hy, hyz⟩
  have hmeas : AEStronglyMeasurable (G ab) (volume.restrict U) :=
    (ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op.jet_aesm hSo
      (fun c hc => (hG c hc).1) (order_pos hD) hab).mono_measure
      (Measure.restrict_mono hUS le_rfl)
  have hsum := eLpNorm_le_sum_cover (p := 2) (by norm_num) hUm V'
    (fun j => hUm.inter measurableSet_ball) (fun j => inter_subset_left) hcov (G ab) hmeas
  have hj : ∀ j : t, eLpNorm (G ab) 2 (volume.restrict (V' j)) ≤ ENNReal.ofReal (C * B) := by
    intro j
    set Wj := ball ((j : K) : PlaneCoord) (r j) ∩ S with hWj
    have hWo : IsOpen Wj := isOpen_ball.inter hSo
    obtain ⟨m, n⟩ := hu s hs η hη hw j j.2
    have hword : chartWeakDerivWord Wj (chartDirectionWord ab) (fun y => s.2.2 e y i) (G ab) :=
      word_restrict hSo hWo inter_subset_right _ _ _ (hG ab hab).1
    have h1 := jet_le_norm hWo (m i) hab hword
    refine (eLpNorm_mono_measure _ (Measure.restrict_mono
      (show V' j ⊆ Wj from fun y hy => ⟨hy.2, hUS hy.1⟩) le_rfl)).trans
      (h1.trans (ENNReal.ofReal_le_ofReal (le_trans ?_ n)))
    exact Finset.single_le_sum (f := fun i => chartSobolevNorm Wj k 2 (fun y => s.2.2 e y i))
      (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ i)
  rw [l2_indicator hAm]
  have h2 : eLpNorm (G ab) 2 (volume.restrict U) ≤
      ENNReal.ofReal (Fintype.card t * C * B) := by
    refine hsum.trans ((Finset.sum_le_sum fun j _ => hj j).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc,
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have h3 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h2
  rwa [ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hC) hB0)] at h3

theorem end_part_estimate (hD : D.Admissible k δb δm) (e : D.E) :
    Ctrl D k δb δm (fun s => endSobolevNormVec (D.endData e).region k (s.2.2 e)) := by
  obtain ⟨T, Ce, hT, hCe, hfar⟩ := end_estimate hD e
  obtain ⟨q, hq, C, hC, hnear⟩ := near_estimate hD e T
  have hk : 1 ≤ k := order_pos hD
  have hk1 := order_sub hD
  set q' : SrcTuple D → ℝ := fun s => q s + ∑ i, |s.2.1 e i| with hq'
  have hprobe : IsProbe D k δb δm q' :=
    hq.add (isProbe_sum Finset.univ fun i _ => isProbe_const e i)
  set N : ℝ := Fintype.card ι * (chartMultiIndices k).card with hN
  set N' : ℝ := Fintype.card ι * (chartMultiIndices (k - 1)).card with hN'
  have hN0 : 0 ≤ N := by positivity
  have hN'0 : 0 ≤ N' := by positivity
  refine ⟨q', hprobe, Ce * (N' + 1 + N' * C) + N * C, by positivity,
    fun s hs η hη hw => ?_⟩
  set S := (D.endData e).region.strip with hS
  have hSo : IsOpen S := (D.endData e).region.isOpen_strip
  set d : PlaneCoord → ℝ := fun y =>
    sg (D.endData e).direction * (y 1 - (D.endData e).start) with hd
  have hdc : Continuous d := continuous_dist _ _
  have h01m : MeasurableSet strip01 :=
    (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.measurable
      measurableSet_Ico
  have hSd : S = {y | 0 < d y} := end_strip (D.endData e).direction (D.endData e).start
  have hGex : ∀ i, ∃ G, HasEndWeakJet (D.endData e).region k (fun y => s.2.2 e y i) G :=
    fun i => (hs.2.2.1 e i).2
  choose G hG using hGex
  have hEex : ∀ i, ∃ E, HasEndWeakJet (D.endData e).region (k - 1)
      (fun y => tgtWeighted D δb δm η e y i) E := fun i => (hη.2.1 e i).2
  choose E hE using hEex
  set t0 := tgtNorm D k δb δm η with ht0
  set c0 := ∑ i, |s.2.1 e i| with hc0
  have ht00 : 0 ≤ t0 := tgtNorm_nonneg η
  have hc00 : 0 ≤ c0 := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hq0 := hq.nonneg s
  set B := t0 + q s with hB
  have hB0 : 0 ≤ B := add_nonneg ht00 hq0
  -- the three kinds of terms
  have hnb : ∀ i, ∀ ab ∈ chartMultiIndices k,
      l2 (Set.indicator {y | 0 < d y ∧ d y ≤ T + 1} (G i ab)) ≤ C * B := fun i ab hab =>
    hnear s hs η hη hw i (G i) (hG i) ab hab
  have hGmem : ∀ i, ∀ ab ∈ chartMultiIndices k,
      Memℒp (G i ab) 2 (volume.restrict (D.endData e).region.period) := fun i ab hab =>
    endJet_memLp (dir := (D.endData e).direction) (N := (D.endData e).start) hk (hG i) hab
  have hEb : ∀ i, ∀ ab ∈ chartMultiIndices (k - 1),
      l2 (Set.indicator S (E i ab)) ≤ t0 := by
    intro i ab hab
    have hm : ∀ c ∈ chartMultiIndices (k - 1),
        AEStronglyMeasurable (E i c) (volume.restrict (D.endData e).region.period) :=
      fun c hc => (endJet_memLp (dir := (D.endData e).direction) (N := (D.endData e).start) hk1
        (hE i) hc).aestronglyMeasurable
    have h1 := (endNorm_jet (dir := (D.endData e).direction) (N := (D.endData e).start)
      (hE i) hm).1 ab hab
    have h2 : endSobolevNorm (D.endData e).region (k - 1)
        (fun y => tgtWeighted D δb δm η e y i) ≤ t0 := by
      refine le_trans ?_ (end_le_tgtNorm η e)
      exact Finset.single_le_sum (f := fun i => endSobolevNorm (D.endData e).region (k - 1)
        (fun y => tgtWeighted D δb δm η e y i)) (fun _ _ => ENNReal.toReal_nonneg)
        (Finset.mem_univ i)
    refine le_trans ?_ (h1.trans h2)
    rw [l2_indicator hSo.measurableSet]
    exact ENNReal.toReal_mono
      (endJet_memLp (dir := (D.endData e).direction) (N := (D.endData e).start) hk1
        (hE i) hab).eLpNorm_ne_top
      (eLpNorm_mono_measure _ (Measure.restrict_mono (strip_period e) le_rfl))
  have hwin : ∀ i, ∀ ab ∈ chartMultiIndices (k - 1),
      l2 (Set.indicator {y | T ≤ d y ∧ d y ≤ T + 1} (G i ab)) ≤ C * B := by
    intro i ab hab
    have hab' : ab ∈ chartMultiIndices k :=
      ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.Rellich.chartMultiIndices_subset_of_le
        (Nat.sub_le k 1) hab
    have hAm : MeasurableSet {y | 0 < d y ∧ d y ≤ T + 1} :=
      (measurableSet_lt measurable_const hdc.measurable).inter
        (measurableSet_le hdc.measurable measurable_const)
    have hm : Memℒp (Set.indicator {y | 0 < d y ∧ d y ≤ T + 1} (G i ab)) 2
        (volume.restrict strip01) := by
      refine memℒp_indicator hAm (hGmem i ab hab') fun y hy => ?_
      have hys : y ∈ S := by
        rw [hSd]
        exact hy.1.1
      exact strip_period e (Set.mem_inter hys hy.2)
    refine (l2_indicator_mono (A := {y | T ≤ d y ∧ d y ≤ T + 1})
      (B := {y | 0 < d y ∧ d y ≤ T + 1})
      (fun y hy => ⟨lt_of_lt_of_le hT hy.1, hy.2⟩) hm ?_).trans (hnb i ab hab')
    exact (measurableSet_le measurable_const hdc.measurable).inter
      (measurableSet_le hdc.measurable measurable_const)
  have hfar' := hfar (s.2.1 e) (hs.2.1 e) (s.2.2 e) (η.2 e) (hs.2.2.1 e) (hw.2 e) G
    (fun i => hG i) E (fun i => hE i)
  have hsumE : (∑ i, ∑ ab ∈ chartMultiIndices (k - 1),
      l2 (Set.indicator S (E i ab))) ≤ N' * t0 := by
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun ab hab => hEb i ab hab).trans
      (le_of_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN']
    ring
  have hsumW : (∑ i, ∑ ab ∈ chartMultiIndices (k - 1),
      l2 (Set.indicator {y | T ≤ d y ∧ d y ≤ T + 1} (G i ab))) ≤ N' * (C * B) := by
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun ab hab => hwin i ab hab).trans
      (le_of_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN']
    ring
  have hfarB : (∑ i, ∑ ab ∈ chartMultiIndices k,
      l2 (Set.indicator {y | T + 1 < d y} (G i ab))) ≤ Ce * (N' * t0 + c0 + N' * (C * B)) :=
    hfar'.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hsumE le_rfl) hsumW) hCe)
  have hsplit : ∀ i, ∀ ab ∈ chartMultiIndices k,
      (eLpNorm (G i ab) 2 (volume.restrict (D.endData e).region.period)).toReal ≤
        l2 (Set.indicator {y | T + 1 < d y} (G i ab)) + C * B := by
    intro i ab hab
    have hAm : MeasurableSet {y | 0 < d y ∧ d y ≤ T + 1} :=
      (measurableSet_lt measurable_const hdc.measurable).inter
        (measurableSet_le hdc.measurable measurable_const)
    have hFm : MeasurableSet {y | T + 1 < d y} :=
      measurableSet_lt measurable_const hdc.measurable
    have hsubS : ∀ A : Set PlaneCoord, A ⊆ {y | 0 < d y} →
        A ∩ strip01 ⊆ (D.endData e).region.period := fun A hA y hy => by
      have hys : y ∈ S := by
        rw [hSd]
        exact hA hy.1
      exact strip_period e (Set.mem_inter hys hy.2)
    have hm1 : Memℒp (Set.indicator {y | T + 1 < d y} (G i ab)) 2 (volume.restrict strip01) :=
      memℒp_indicator hFm (hGmem i ab hab)
        (hsubS _ fun y hy => show 0 < d y from lt_trans (by linarith) hy)
    have hm2 : Memℒp (Set.indicator {y | 0 < d y ∧ d y ≤ T + 1} (G i ab)) 2
        (volume.restrict strip01) :=
      memℒp_indicator hAm (hGmem i ab hab) (hsubS _ fun y hy => hy.1)
    have e1 : Set.indicator S (G i ab) = fun y =>
        Set.indicator {y | T + 1 < d y} (G i ab) y +
          Set.indicator {y | 0 < d y ∧ d y ≤ T + 1} (G i ab) y := by
      funext y
      rw [hSd]
      by_cases h1 : T + 1 < d y
      · have a : y ∈ {y | 0 < d y} := show 0 < d y by linarith
        have b : y ∈ {y | T + 1 < d y} := h1
        have c : y ∉ {y | 0 < d y ∧ d y ≤ T + 1} := fun h => absurd h.2 (not_le.2 h1)
        rw [indicator_of_mem a, indicator_of_mem b, indicator_of_not_mem c, add_zero]
      · have b : y ∉ {y | T + 1 < d y} := h1
        rw [indicator_of_not_mem b, zero_add]
        by_cases h2 : 0 < d y
        · have a : y ∈ {y | 0 < d y} := h2
          have c : y ∈ {y | 0 < d y ∧ d y ≤ T + 1} := ⟨h2, not_lt.1 h1⟩
          rw [indicator_of_mem a, indicator_of_mem c]
        · have a : y ∉ {y | 0 < d y} := h2
          have c : y ∉ {y | 0 < d y ∧ d y ≤ T + 1} := fun h => h2 h.1
          rw [indicator_of_not_mem a, indicator_of_not_mem c]
    have h1 : (eLpNorm (G i ab) 2 (volume.restrict (D.endData e).region.period)).toReal ≤
        l2 (Set.indicator S (G i ab)) := by
      rw [l2_indicator hSo.measurableSet]
      have hfin : eLpNorm (G i ab) 2 (volume.restrict (S ∩ strip01)) ≠ ⊤ :=
        ((hGmem i ab hab).mono_measure
          (Measure.restrict_mono (strip_period e) le_rfl)).eLpNorm_ne_top
      exact ENNReal.toReal_mono hfin (eLpNorm_mono_measure _ (period_le e))
    refine h1.trans ?_
    rw [e1]
    exact (l2_add_le hm1 hm2).trans (add_le_add le_rfl (hnb i ab hab))
  have hnorm : ∀ i, endSobolevNorm (D.endData e).region k (fun y => s.2.2 e y i) ≤
      ∑ ab ∈ chartMultiIndices k,
        (l2 (Set.indicator {y | T + 1 < d y} (G i ab)) + C * B) := by
    intro i
    have h := (endNorm_jet (dir := (D.endData e).direction) (N := (D.endData e).start) (hG i)
      (fun c hc => (hGmem i c hc).aestronglyMeasurable)).2
    exact h.trans (Finset.sum_le_sum fun ab hab => hsplit i ab hab)
  have htotal : endSobolevNormVec (D.endData e).region k (s.2.2 e) ≤
      Ce * (N' * t0 + c0 + N' * (C * B)) + N * (C * B) := by
    refine (Finset.sum_le_sum fun i _ => hnorm i).trans ?_
    simp only [Finset.sum_add_distrib]
    refine add_le_add hfarB (le_of_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN]
    ring
  refine htotal.trans ?_
  have eq' : t0 + q' s = B + c0 := by
    simp only [hq', hB, hc0]
    ring
  rw [eq']
  have h1 : N' * t0 + c0 + N' * (C * B) ≤ (N' + 1 + N' * C) * (B + c0) := by
    have h2 : t0 ≤ B := le_add_of_nonneg_right hq0
    nlinarith [mul_le_mul_of_nonneg_left h2 hN'0, mul_nonneg hN'0 hc00, mul_nonneg hN'0 hC,
      mul_nonneg (mul_nonneg hN'0 hC) hc00]
  have h3 : N * (C * B) ≤ N * C * (B + c0) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hc00) (mul_nonneg hN0 hC)
  calc Ce * (N' * t0 + c0 + N' * (C * B)) + N * (C * B)
      ≤ Ce * ((N' + 1 + N' * C) * (B + c0)) + N * C * (B + c0) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 hCe) h3
    _ = (Ce * (N' + 1 + N' * C) + N * C) * (B + c0) := by ring

/-! ### The a priori estimate -/

theorem ctrl_srcNorm (hD : D.Admissible k δb δm) : Ctrl D k δb δm (fun s => srcNorm D k s) := by
  have h1 : Ctrl D k δb δm (fun s => ∑ a : D.A,
      chartSobolevNormVec (D.puncturedCore a) k 2 (s.1 a)) :=
    ctrl_sum Finset.univ fun a _ => core_estimate hD a
  have h2 : Ctrl D k δb δm (fun s => ∑ e : D.E, ((∑ i, |s.2.1 e i|) +
      endSobolevNormVec (D.endData e).region k (s.2.2 e))) :=
    ctrl_sum Finset.univ fun e _ =>
      (ctrl_probe (isProbe_sum Finset.univ fun i _ => isProbe_const e i)).add
        (end_part_estimate hD e)
  exact h1.add h2

end ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.KernelRange

namespace ImplicitAtlas.Impl.Full.EL.CylindricalFredholm

open ImplicitAtlas.Full.EL KernelRange

/-- **The weighted cylindrical operator has a finite dimensional kernel and a closed range**, for
every bounded realization of it (Pardon, Lemma B.5.2 and C.4). -/
theorem isClosed_range_and_finiteDimensional_ker :
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (D : CylindricalEllipticData ι) (k : ℕ) (δb δm : ℝ),
      D.Admissible k δb δm → ∀ X : CylindricalBoundedRealization D k δb δm,
        IsClosed (Set.range X.op) ∧ FiniteDimensional ℝ ↥(LinearMap.ker X.op.toLinearMap) := by
  intro ι _ _ D k δb δm hD X
  obtain ⟨q, hq, C, hC, h⟩ := ctrl_srcNorm (D := D) hD
  choose rep hrep using X.isRealizationS.exists_rep
  have hmem : ∀ x, rep x ∈ srcSections D k δb δm := fun x =>
    X.isRealizationS.rep_mem x _ (hrep x)
  have hnorm : ∀ x, ‖x‖ = srcNorm D k (rep x) := fun x =>
    X.isRealizationS.norm_rep x _ (hrep x)
  refine ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.SemiFredholm.peetre
    X.op (fun x => q (rep x)) (C + 1) (by linarith) (fun x => ?_) (fun ξ hξ => ?_)
  · obtain ⟨t, ht⟩ := X.isRealizationT.exists_rep (X.op x)
    have htm := X.isRealizationT.rep_mem _ _ ht
    have hn : ‖X.op x‖ = tgtNorm D k δb δm t := X.isRealizationT.norm_rep _ _ ht
    have hw := X.realizes x (rep x) t (hrep x) ht
    have h1 := h (rep x) (hmem x) t htm hw
    rw [hnorm x, hn]
    refine h1.trans ?_
    rw [add_comm (tgtNorm D k δb δm t)]
    refine mul_le_mul_of_nonneg_right (by linarith) (add_nonneg (hq.nonneg _) ?_)
    rw [← hn]
    exact norm_nonneg _
  · obtain ⟨R, hR⟩ := hξ
    obtain ⟨v, hv, hc⟩ := hq.compact (fun n => rep (ξ n)) (fun n => hmem _)
      ⟨R, fun n => by rw [← hnorm]; exact hR n⟩
    refine ⟨v, hv, fun ε hε => ?_⟩
    obtain ⟨N, hN⟩ := hc ε hε
    refine ⟨N, fun i j hi hj => lt_of_le_of_lt ?_ (hN i j hi hj)⟩
    have hrel : X.relS (ξ (v i) - ξ (v j)) (rep (ξ (v i)) - rep (ξ (v j))) := by
      have h1 := X.isRealizationS.rel_add _ _ _ _ (hrep (ξ (v i)))
        (X.isRealizationS.rel_smul (-1) _ _ (hrep (ξ (v j))))
      simpa only [neg_one_smul, ← sub_eq_add_neg] using h1
    set z := ξ (v i) - ξ (v j) with hz
    set w := rep (ξ (v i)) - rep (ξ (v j)) with hw
    have hwm := X.isRealizationS.rep_mem _ _ hrel
    have h0 : srcNorm D k (rep z - w) = 0 := by
      have h1 := X.isRealizationS.rel_add _ _ _ _ (hrep z)
        (X.isRealizationS.rel_smul (-1) _ _ hrel)
      have h2 : X.relS (0 : X.Xs) (rep z - w) := by
        simpa only [neg_one_smul, ← sub_eq_add_neg, sub_self] using h1
      rw [← X.isRealizationS.norm_rep _ _ h2, norm_zero]
    have h3 := hq.sub (rep z) (hmem z) w hwm
    obtain ⟨Cq, -, hb⟩ := hq.bound
    have hzm : rep z - w ∈ srcSections D k δb δm := by
      have h1 := X.isRealizationS.rel_add _ _ _ _ (hrep z)
        (X.isRealizationS.rel_smul (-1) _ _ hrel)
      have h2 : X.relS (z + (-1 : ℝ) • z) (rep z - w) := by
        simpa only [neg_one_smul, ← sub_eq_add_neg] using h1
      exact X.isRealizationS.rep_mem _ _ h2
    have h4 := hb _ hzm
    rw [h0, mul_zero] at h4
    show q (rep z) ≤ q w
    linarith

end ImplicitAtlas.Impl.Full.EL.CylindricalFredholm
end
