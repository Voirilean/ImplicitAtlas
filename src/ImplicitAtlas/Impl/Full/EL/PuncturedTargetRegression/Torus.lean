import ImplicitAtlas.Impl.Full.EL.PuncturedTargetRegression.Vanishing
import ImplicitAtlas.Impl.Full.EL.CylindricalElliptic.OrdinaryComparisonRegression
import Batteries.Tactic.OpenPrivate

/-!
# Regression: finite dimensional terms on the punctured torus

The once punctured torus (`puncturedTorusData`) with zero perturbation carries `FiniteTermMap`s
into both rows of every comparison realization: the zero operator.  Before the finite dimensional
terms were prescribed only on the punctured chart targets this was impossible, since a chart
target also contains the excised disc, on which the target classes see nothing.
-/

noncomputable section
namespace ImplicitAtlas.Impl.Full.EL.PuncturedTargetRegression

open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.PuncturedCoreRegression MeasureTheory Filter

open private torusChart_change_locally_add from
  ImplicitAtlas.Impl.Full.EL.CylindricalElliptic.PuncturedCoreRegression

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
  mark_mem_core j := by rcases j with j | j <;> exact j.elim0
  crossing_mem_core i := i.elim0

theorem torusDatum_endDecay : torusDatum.endDecay :=
  fun _ _ _ _ _ => Or.inl fun _ _ => rfl

theorem torusDatum_finiteTerms (v : Fin torusDatum.r → Fin 2 → ℝ) (b : torusDatum.E) :
    torusDatum.finiteTerms v b = 0 := by
  have h1 : torusDatum.lam b = 0 := rfl
  have h2 : (∑ i, torusDatum.dLam i (-(torusDatum.proj i (v i)))) = 0 :=
    Finset.sum_eq_zero fun i _ => i.elim0
  show torusDatum.lam b + ∑ i, torusDatum.dLam i (-(torusDatum.proj i (v i))) = 0
  rw [h1, h2, add_zero]

/-- A weighted class representative of the zero class vanishes on the punctured domains. -/
theorem torus_isFiniteTermImage_of_relTW_zero
    (R : ComparisonRealization torusDatum.data 6 (1 / 2) (1 / 2))
    (v : Fin torusDatum.r → Fin 2 → ℝ) (b : torusDatum.E) {η : TgtTuple torusDatum.data}
    (h : R.relTW 0 η) : IsFiniteTermImage torusDatum v b η := by
  have hD : torusDatum.data.Admissible 6 (1 / 2) (1 / 2) := puncturedTorusData_admissible
  have hz := tgtSections_ae_zero_of_tgtNorm_eq_zero hD (R.classTW.rep_mem _ _ h)
    (by rw [← R.classTW.norm_rep _ _ h, norm_zero])
  refine ⟨fun a => ?_, hz.2⟩
  rw [torusDatum_finiteTerms]
  exact hz.1 a

/-- The finite dimensional terms of the weighted row on the punctured torus. -/
def torusFiniteTermW (R : ComparisonRealization torusDatum.data 6 (1 / 2) (1 / 2))
    (cross : Fin torusDatum.r → R.XsW →L[ℝ] (Fin 2 → ℝ)) :
    FiniteTermMap torusDatum R.relTW (fun η => η) cross where
  toFun := 0
  spec x b η h := torus_isFiniteTermImage_of_relTW_zero R _ b
    (by simpa only [ContinuousLinearMap.zero_apply] using h)

/-- The finite dimensional terms of the ordinary row on the punctured torus. -/
def torusFiniteTermOrd (R : ComparisonRealization torusDatum.data 6 (1 / 2) (1 / 2))
    (cross : Fin torusDatum.r → R.XsOrd →L[ℝ] (Fin 2 → ℝ)) :
    FiniteTermMap torusDatum R.relTOrd (incTgtRep torusDatum.data) cross where
  toFun := 0
  spec x b η h := by
    have h0 : R.relTOrd 0 η := by simpa only [ContinuousLinearMap.zero_apply] using h
    have hW : R.relTW 0 (incTgtRep torusDatum.data η) := by
      simpa only [map_zero] using R.incT_rep 0 η h0
    exact torus_isFiniteTermImage_of_relTW_zero R _ b hW

end ImplicitAtlas.Impl.Full.EL.PuncturedTargetRegression
end
