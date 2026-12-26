import ImplicitAtlas.Specs.Full.EL.FredholmDeterminant
import ImplicitAtlas.Impl.Full.EL.WeightedInclusion.Compatibility
import ImplicitAtlas.Impl.Full.EL.CylindricalElliptic.OrdinaryComparisonRegression
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Cokernel.Glue
import Batteries.Tactic.OpenPrivate

/-!
Obstruction evidence for card `XT3_FREDHOLM_ANALYSIS` (checked only, not submitted).
`IsFiniteTermImage` prescribes the core form on the whole chart target, including the excised
closed disc, while `tgtSections`/`tgtNorm` only see the punctured surface.  Changing a
representative on the excised disc does not change the class, so no `FiniteTermMap` into the
weighted target exists: `EllipticFredholmComparison` is false, hence `FredholmAnalysis` is false.
-/

noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Obstruction

open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.PuncturedCoreRegression MeasureTheory Filter
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Cokernel
  (isChartSobolevVec_zero chartSobolevNormVec_zero)

open private torusChart_change_locally_add from
  ImplicitAtlas.Impl.Full.EL.CylindricalElliptic.PuncturedCoreRegression

/-- No finite term map into the weighted target exists once an end excises a set of positive
measure, whatever the crossing evaluations are. -/
theorem finiteTermMap_false {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (L : LinearizedDatum ι) (k : ℕ) (δb δm : ℝ) (hD : L.data.Admissible k δb δm)
    (R : ComparisonRealization L.data k δb δm) (e : L.data.E) (K : Set PlaneCoord)
    (hK : volume K ≠ 0) (hKm : MeasurableSet K) (hKe : K ⊆ (L.data.endData e).excised)
    (cross : Fin L.r → R.XsW →L[ℝ] (ι → ℝ)) :
    ¬ Nonempty (FiniteTermMap L R.relTW (fun η => η) cross) := by
  classical
  rintro ⟨F⟩
  let v : ι → ℝ := fun _ => 1
  let bump : TgtTuple L.data :=
    (fun a y => if a = (L.data.endData e).chartIdx ∧ y ∈ K then v else 0, 0)
  have hz : ∀ a y, (L.data.S.chart a).symm y ∉ L.data.excisedSurf → bump.1 a y = 0 := by
    intro a y hy
    refine if_neg ?_
    rintro ⟨rfl, hyK⟩
    exact hy (Set.mem_iUnion.2 ⟨e, y, hKe hyK, rfl⟩)
  have hae : ∀ a, bump.1 a =ᵐ[volume.restrict (L.data.puncturedCore a)]
      (fun _ => (0 : ι → ℝ)) := fun a =>
    (ae_restrict_iff' (hD.isOpen_puncturedCore a).measurableSet).2
      (Eventually.of_forall fun y hy => hz a y hy.2)
  have hcomp : L.data.IsPuncturedCompatible L.data.tgt bump.1 := by
    intro a b
    refine (ae_restrict_iff' (hD.isOpen_puncturedOverlap a b).measurableSet).2
      (Eventually.of_forall fun y hy => ?_)
    have hsrc : (L.data.S.chart a).symm y ∈ (L.data.S.chart b).source := hy.1.2
    rw [hz a y hy.2, hz b _ (by rw [(L.data.S.chart b).left_inv hsrc]; exact hy.2),
      Matrix.mulVec_zero]
  have hsob : ∀ a, IsChartSobolevVec (L.data.puncturedCore a) (k - 1) 2 (bump.1 a) := by
    intro a i
    obtain ⟨G, hG⟩ := isChartSobolevVec_zero (ι := ι) (L.data.puncturedCore a) (k - 1) i
    exact ⟨G, (hasChartWeakJet_congr ((hae a).mono fun y hy => congrFun hy i) G).2 hG⟩
  obtain ⟨t0, ht0⟩ := R.classTW.exists_rep 0
  have h00 : R.relTW 0 0 := by
    have h := R.classTW.rel_smul 0 0 t0 ht0
    rwa [zero_smul, zero_smul] at h
  have h0mem := R.classTW.rep_mem _ _ h00
  have h0norm : tgtNorm L.data k δb δm 0 = 0 := by
    rw [← R.classTW.norm_rep _ _ h00, norm_zero]
  have hmem : bump ∈ tgtSections L.data k δb δm := by
    refine ⟨⟨hcomp, hsob⟩, h0mem.2.1, fun e' => ?_⟩
    refine (ae_restrict_iff' (L.data.endData e').isOpen_collar.measurableSet).2
      (Eventually.of_forall fun y hy => ?_)
    have hm := hD.change_collar_mem_puncturedTarget e' hy
    rw [hz _ _ hm.2]
    exact (Matrix.mulVec_zero _).symm
  have hn : tgtNorm L.data k δb δm bump = tgtNorm L.data k δb δm 0 := by
    have h1 : L.data.puncturedSobolevNorm (k - 1) 2 bump.1 =
        L.data.puncturedSobolevNorm (k - 1) 2 (0 : TgtTuple L.data).1 := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => ?_
      exact chartSobolevNorm_congr_ae ((hae a).mono fun y hy => congrFun hy i)
    exact congrArg (· + ∑ e', endSobolevNormVec (L.data.endData e').region (k - 1)
      (tgtWeighted L.data δb δm (0 : TgtTuple L.data) e')) h1
  obtain ⟨w, hw⟩ := R.classTW.surj bump hmem
  have hw0 : w = 0 := by
    rw [← norm_eq_zero, R.classTW.norm_rep w bump hw, hn, h0norm]
  subst hw0
  obtain ⟨η, hη⟩ := R.classTW.exists_rep (F.toFun (0, 0))
  have hη' : R.relTW (F.toFun (0, 0)) (η + bump) := by
    have h := R.classTW.rel_add _ 0 η bump hη hw
    rwa [add_zero] at h
  have h1 := (F.spec 0 0 η hη).1 (L.data.endData e).chartIdx
  have h2 := (F.spec 0 0 (η + bump) hη').1 (L.data.endData e).chartIdx
  have h3 : ∀ᵐ y ∂(volume.restrict (L.data.S.chart (L.data.endData e).chartIdx).target),
      bump.1 (L.data.endData e).chartIdx y = 0 := by
    filter_upwards [h1, h2] with y h1 h2
    have h : η.1 (L.data.endData e).chartIdx y + bump.1 (L.data.endData e).chartIdx y =
        η.1 (L.data.endData e).chartIdx y := h2.trans h1.symm
    exact add_right_eq_self.mp h
  have h4 := ae_restrict_of_ae_restrict_of_subset (hKe.trans (L.data.endData e).excised_sub) h3
  have h5 : ∀ᵐ y ∂(volume.restrict K), False := by
    filter_upwards [h4, ae_restrict_mem hKm] with y hy hyK
    have hv : bump.1 (L.data.endData e).chartIdx y = v := if_pos ⟨rfl, hyK⟩
    exact one_ne_zero (congrFun (hv.symm.trans hy) (Classical.arbitrary ι))
  rw [eventually_false_iff_eq_bot, ae_eq_bot, Measure.restrict_eq_zero] at h5
  exact hK h5

/-- The torus chart changes are locally translations. -/
theorem torus_holomorphic : torusChartSystem.IsHolomorphicAtlas := by
  intro a b y hy
  obtain ⟨v, U, hUopen, hyU, _, hEq⟩ := torusChart_change_locally_add a b hy
  have h : torusChartSystem.change a b =ᶠ[nhds y] fun z => z + v := by
    filter_upwards [hUopen.mem_nhds hyU] with z hz
    exact hEq z hz
  have hf : fderiv ℝ (torusChartSystem.change a b) y = ContinuousLinearMap.id ℝ PlaneCoord := by
    rw [h.fderiv_eq]
    exact ((hasFDerivAt_id y).add_const v).fderiv
  rw [hf]
  simp [planeDir]

private theorem cylinderJet_eq_fderiv {Surf A : Type} {S : ChartSystem Surf A}
    (e : CylindricalEnd (Fin 2) S) (u : PlaneCoord → Fin 2 → ℝ) (y : PlaneCoord)
    (hu : DifferentiableAt ℝ u (bubbleParam e.direction e.start y)) :
    (fun d => fderiv ℝ (u ∘ bubbleParam e.direction e.start) y (planeDir d)) =
      cylinderJet e y (fun i => fderiv ℝ u (bubbleParam e.direction e.start y) (planeDir i)) := by
  have hb : DifferentiableAt ℝ (bubbleParam e.direction e.start) y :=
    (hasFDerivAt_bubbleParam e.direction e.start y).differentiableAt
  funext d
  rw [fderiv_comp y hu hb]
  have hsum : ∀ w : PlaneCoord, w = ∑ i, w i • planeDir i := by
    intro w
    ext j
    fin_cases j <;> simp [Fin.sum_univ_two, planeDir]
  simp only [cylinderJet, ContinuousLinearMap.comp_apply]
  conv_lhs => rw [hsum (fderiv ℝ (bubbleParam e.direction e.start) y (planeDir d))]
  rw [map_sum]
  simp only [ContinuousLinearMap.map_smul]

/-- Zero order perturbation on the torus bubble end. -/
def torusEnds (cIdx : Bool × Bool) : EndLinearization (torusBubbleEnd cIdx) where
  scale := (2 * Real.pi)⁻¹
  positive := by positivity
  J _ := stdJ
  sq _ _ := stdJ_sq
  Γs _ := 0
  Γt _ := 0
  Z _ := 0
  formula := rfl
  smoothZ _ _ _ := contDiffOn_const
  periodicZ _ _ := rfl
  filled J₀ A₀ h := by
    have hJ : J₀ = stdJ := by
      simp only [torusBubbleEnd, EndSpectralData.bubble.injEq] at h
      exact h.1.symm
    subst hJ
    have H : coreDbar.SmoothEllipticOn bubbleDisc ∧
        ∀ y ∈ (torusBubbleEnd cIdx).region.strip, ∀ (v : Fin 2 → ℝ) (dv : Fin 2 → Fin 2 → ℝ),
          (torusBubbleEnd cIdx).op.onJet y v (cylinderJet (torusBubbleEnd cIdx) y dv) =
            bubbleTargetPull (torusBubbleEnd cIdx).direction (torusBubbleEnd cIdx).start stdJ
              (fun _ => coreDbar.onJet (bubbleParam (torusBubbleEnd cIdx).direction
                (torusBubbleEnd cIdx).start y) v dv) y :=
      torusBubbleEnd_hasBubbleDiscOperator cIdx
    refine ⟨coreDbar, fun _ => 0, H.1, fun _ _ _ => contDiffOn_const, fun y _ v => ?_,
      fun u hu y hy => ?_⟩
    · simp [bubbleTargetPull, Matrix.zero_mulVec, Matrix.mulVec_zero]
    have hmem := (bubbleParam_mem (torusBubbleEnd cIdx).direction (torusBubbleEnd cIdx).start
      y hy).1
    have hu1 : DifferentiableAt ℝ u
        (bubbleParam (torusBubbleEnd cIdx).direction (torusBubbleEnd cIdx).start y) :=
      ((hu 1).differentiableOn (by norm_num)).differentiableAt
        (Metric.isOpen_ball.mem_nhds hmem)
    show (torusBubbleEnd cIdx).op.onJet y _ (fun d => fderiv ℝ
      (u ∘ bubbleParam (torusBubbleEnd cIdx).direction (torusBubbleEnd cIdx).start) y
        (planeDir d)) = _
    rw [cylinderJet_eq_fderiv (torusBubbleEnd cIdx) u y hu1]
    exact H.2 y hy _ _

/-- The linearized datum with zero perturbation on the once punctured torus. -/
def torusDatum : LinearizedDatum (Fin 2) where
  data := puncturedTorusData
  openOverlaps := torusChartSystem_hasOpenOverlaps
  atlas := torusChartSystem_isSmoothAtlas
  holomorphic := torus_holomorphic
  separated := torusChartSystem_isSeparatedAtlas
  bundle := trivialCocycle_isSmooth
  fibre :=
    { J := fun _ _ => stdJ
      sq := fun _ _ _ => stdJ_sq
      smooth := fun _ _ => contDiffOn_const
      commute := fun a b y _ => by
        show (1 : Matrix (Fin 2) (Fin 2) ℝ) * stdJ = stdJ * 1
        rw [one_mul, mul_one] }
  zeroOne a b y hy := by
    have hf : fderiv ℝ (torusChartSystem.change a b) y =
        ContinuousLinearMap.id ℝ PlaneCoord := by
      obtain ⟨v, U, hUopen, hyU, _, hEq⟩ := torusChart_change_locally_add a b hy
      have h : torusChartSystem.change a b =ᶠ[nhds y] fun z => z + v := by
        filter_upwards [hUopen.mem_nhds hyU] with z hz
        exact hEq z hz
      rw [h.fderiv_eq]
      exact ((hasFDerivAt_id y).add_const v).fderiv
    show ((fderiv ℝ (torusChartSystem.change a b) y (planeDir 0)) 0 •
          (1 : Matrix (Fin 2) (Fin 2) ℝ) -
        (fderiv ℝ (torusChartSystem.change a b) y (planeDir 0)) 1 • stdJ) * 1 = 1
    rw [hf]
    simp [planeDir]
  connection :=
    { gamma := fun _ _ _ => 0
      contDiffOn_gamma := fun _ => contDiffOn_const
      transformation := fun a b y _ v => by
        show (∑ d : Fin 2, (fderiv ℝ (fun z => torusChartSystem.chart b
              ((torusChartSystem.chart a).symm z)) y v) d • (0 : Matrix (Fin 2) (Fin 2) ℝ)) * 1 =
          1 * (∑ d : Fin 2, v d • (0 : Matrix (Fin 2) (Fin 2) ℝ)) -
            Matrix.of (fderiv ℝ (fun _ : PlaneCoord => fun i j =>
              (1 : Matrix (Fin 2) (Fin 2) ℝ) i j) y v)
        rw [fderiv_const_apply]
        simp }
  smoothConnection m a := by
    show ContDiffOn ℝ m (fun _ : PlaneCoord => fun (_ : Fin 2) (_ _ : Fin 2) => (0 : ℝ))
      (torusChartSystem.chart a).target
    exact contDiffOn_const
  coreZ _ _ := 0
  coreFormula a := by
    show coreDbar = _
    unfold coreDbar ChartFirstOrder.fromConnection
    congr 1
    funext x
    simp
  naturalZ a b y _ := by
    rw [Matrix.zero_mul, Matrix.mul_zero]
  ends _ := torusEnds (false, false)
  collarZ _ y _ := by
    show (0 : Matrix (Fin 2) (Fin 2) ℝ) * _ = _ * (0 : Matrix (Fin 2) (Fin 2) ℝ)
    rw [Matrix.zero_mul, Matrix.mul_zero]
  E := Unit → ℝ
  lam := 0
  lam_support _ := ⟨fun a b => Eventually.of_forall fun _ => by simp,
    fun _ _ _ => contDiffOn_const, fun _ _ _ => rfl⟩
  r := 0
  crossing := Fin.elim0
  proj := Fin.elim0
  dLam := Fin.elim0
  dLam_support i := Fin.elim0 i
  nD := 0
  nH := 0
  mark := Sum.elim Fin.elim0 Fin.elim0
  tangent := Sum.elim Fin.elim0 Fin.elim0

theorem torusDatum_endDecay : torusDatum.endDecay :=
  fun _ _ _ _ _ => Or.inl fun _ _ => rfl

/-- The rows required by `EllipticFredholmComparison` do not exist on the punctured torus. -/
theorem rowsExist_false (R : ComparisonRealization torusDatum.data 6 (1 / 2) (1 / 2)) :
    ¬ ConstrainedRowsExist torusDatum 6 (1 / 2) (1 / 2) R := by
  intro h
  have hrow := (h (Fin 0) Fin.elim0).2.2.2 (fun _ => 0)
  have hr : (0 : ℝ) < (1 / 5 : ℝ) * Real.exp (-1) := by positivity
  exact finiteTermMap_false torusDatum 6 (1 / 2) (1 / 2) puncturedTorusData_admissible R ()
    (Metric.ball 0 ((1 / 5 : ℝ) * Real.exp (-1)))
    (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.2 hr)).ne'
    Metric.isOpen_ball.measurableSet Metric.ball_subset_closedBall _ hrow

theorem ellipticFredholm_false : ¬ EllipticFredholmAnalysis := by
  intro h
  obtain ⟨-, -, -, hw, -, -, -, -, hc⟩ := h
  obtain ⟨R⟩ := hw (Fin 2) puncturedTorusData 6 (1 / 2) (1 / 2) puncturedTorusData_admissible
    (fun _ => ⟨coreDbar, torusBubbleEnd_hasBubbleDiscOperator (false, false)⟩)
  exact rowsExist_false R
    (hc (Fin 2) torusDatum 6 (1 / 2) (1 / 2) puncturedTorusData_admissible
      torusDatum_endDecay R).1

/-- The same defect in `IsZeroOrderImage`: no order zero splitting of the ordinary row exists on
the punctured torus, so `LinearizedPerturbationAnalysis` is false as well. -/
theorem linearizedPerturbation_false_of_inclusion (hw : WeightedInclusionStatement) :
    ¬ LinearizedPerturbationAnalysis := by
  classical
  intro h
  obtain ⟨R⟩ := hw (Fin 2) puncturedTorusData 6 (1 / 2) (1 / 2) puncturedTorusData_admissible
    (fun _ => ⟨coreDbar, torusBubbleEnd_hasBubbleDiscOperator (false, false)⟩)
  have hD : torusDatum.data.Admissible 6 (1 / 2) (1 / 2) := puncturedTorusData_admissible
  obtain ⟨⟨Z, -⟩, -⟩ := h (Fin 2) torusDatum 6 (1 / 2) (1 / 2) hD torusDatum_endDecay R
  let R' : ComparisonRealization torusDatum.data 6 (1 / 2) (1 / 2) := R
  let c : torusDatum.data.A := (false, false)
  let K : Set PlaneCoord := Metric.ball 0 ((1 / 5 : ℝ) * Real.exp (-1))
  have hr : (0 : ℝ) < (1 / 5 : ℝ) * Real.exp (-1) := by positivity
  have hK : volume K ≠ 0 :=
    (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.2 hr)).ne'
  have hKt : K ⊆ (torusDatum.data.S.chart c).target :=
    Metric.ball_subset_closedBall.trans (torusDatum.data.endData ()).excised_sub
  let v : Fin 2 → ℝ := fun _ => 1
  let bump : OrdinaryTuple torusDatum.data := (fun a y => if a = c ∧ y ∈ K then v else 0, 0)
  have hz : ∀ a y, (torusDatum.data.S.chart a).symm y ∉ torusDatum.data.excisedSurf →
      bump.1 a y = 0 := by
    intro a y hy
    refine if_neg ?_
    rintro ⟨rfl, hyK⟩
    exact hy (Set.mem_iUnion.2 ⟨(), y, Metric.ball_subset_closedBall hyK, rfl⟩)
  have hae : ∀ a, bump.1 a =ᵐ[volume.restrict (torusDatum.data.puncturedCore a)]
      (fun _ => (0 : Fin 2 → ℝ)) := fun a =>
    (ae_restrict_iff' (hD.isOpen_puncturedCore a).measurableSet).2
      (Eventually.of_forall fun y hy => hz a y hy.2)
  have hcomp : torusDatum.data.IsPuncturedCompatible torusDatum.data.tgt bump.1 := by
    intro a b
    refine (ae_restrict_iff' (hD.isOpen_puncturedOverlap a b).measurableSet).2
      (Eventually.of_forall fun y hy => ?_)
    have hsrc : (torusDatum.data.S.chart a).symm y ∈ (torusDatum.data.S.chart b).source :=
      hy.1.2
    rw [hz a y hy.2, hz b _ (by rw [(torusDatum.data.S.chart b).left_inv hsrc]; exact hy.2),
      Matrix.mulVec_zero]
  have hsob : ∀ a, IsChartSobolevVec (torusDatum.data.puncturedCore a) (6 - 1) 2 (bump.1 a) := by
    intro a i
    obtain ⟨G, hG⟩ :=
      isChartSobolevVec_zero (ι := Fin 2) (torusDatum.data.puncturedCore a) (6 - 1) i
    exact ⟨G, (hasChartWeakJet_congr ((hae a).mono fun y hy => congrFun hy i) G).2 hG⟩
  obtain ⟨t0, ht0⟩ := R'.classTOrd.exists_rep 0
  have h00 : R'.relTOrd 0 0 := by
    have h := R'.classTOrd.rel_smul 0 0 t0 ht0
    rwa [zero_smul, zero_smul] at h
  have h0mem := R'.classTOrd.rep_mem _ _ h00
  have h0norm : ordinaryTgtNorm torusDatum.data 6 (1 / 2) (1 / 2) 0 = 0 := by
    rw [← R'.classTOrd.norm_rep _ _ h00, norm_zero]
  have hmem : bump ∈ ordinaryTgtSections torusDatum.data 6 (1 / 2) (1 / 2) := by
    refine ⟨⟨hcomp, hsob⟩, h0mem.2.1, fun e' => ?_⟩
    refine (ae_restrict_iff' (torusDatum.data.endData e').isOpen_collar.measurableSet).2
      (Eventually.of_forall fun y hy => ?_)
    have hm := hD.change_collar_mem_puncturedTarget e' hy
    rw [hz _ _ hm.2]
    have h2 : (incTgtRep torusDatum.data bump).2 e' y = 0 := by
      show bubbleTargetPull _ _ stdJ (fun _ => (0 : Fin 2 → ℝ)) y = 0
      simp [bubbleTargetPull]
    rw [h2, Matrix.mulVec_zero]
  have hn : ordinaryTgtNorm torusDatum.data 6 (1 / 2) (1 / 2) bump =
      ordinaryTgtNorm torusDatum.data 6 (1 / 2) (1 / 2) 0 := by
    have h1 : torusDatum.data.puncturedSobolevNorm (6 - 1) 2 bump.1 =
        torusDatum.data.puncturedSobolevNorm (6 - 1) 2 (0 : OrdinaryTuple torusDatum.data).1 := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => ?_
      exact chartSobolevNorm_congr_ae ((hae a).mono fun y hy => congrFun hy i)
    unfold ordinaryTgtNorm
    rw [h1]
    rfl
  obtain ⟨w, hw'⟩ := R'.classTOrd.surj bump hmem
  have hw0 : w = 0 := by
    rw [← norm_eq_zero, R'.classTOrd.norm_rep w bump hw', hn, h0norm]
  subst hw0
  obtain ⟨u, hu⟩ := R'.classSOrd.exists_rep 0
  have himg := Z.actsOnRepresentatives.1 0 u bump hu (by rw [map_zero]; exact hw')
  have h3 : ∀ᵐ y ∂(volume.restrict (torusDatum.data.S.chart c).target), bump.1 c y = 0 := by
    filter_upwards [himg.1 c] with y hy
    exact hy.trans (Matrix.zero_mulVec _)
  have h4 := ae_restrict_of_ae_restrict_of_subset hKt h3
  have h5 : ∀ᵐ y ∂(volume.restrict K), False := by
    filter_upwards [h4, ae_restrict_mem Metric.isOpen_ball.measurableSet] with y hy hyK
    have hv : bump.1 c y = v := if_pos ⟨rfl, hyK⟩
    exact one_ne_zero (congrFun (hv.symm.trans hy) (0 : Fin 2))
  rw [eventually_false_iff_eq_bot, ae_eq_bot, Measure.restrict_eq_zero] at h5
  exact hK h5

/-- **The target of the card is false.** -/
theorem fredholmAnalysis_false : ¬ FredholmAnalysis :=
  fun h => ellipticFredholm_false h.2.2.1

#print axioms finiteTermMap_false
#print axioms ellipticFredholm_false
#print axioms linearizedPerturbation_false_of_inclusion
#print axioms fredholmAnalysis_false

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Obstruction
end
