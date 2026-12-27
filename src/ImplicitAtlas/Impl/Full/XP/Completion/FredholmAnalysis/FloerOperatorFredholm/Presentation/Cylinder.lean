import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Presentation.Ends
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorBound.Solve.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorBound.RegularityLocal.Basic

/-! The zero-order term of the linearised operator in a unitary frame of the cylinder. -/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Presentation

open Set Filter
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerThickening.Bridge
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorBound
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Transport
open scoped ContDiff Manifold Topology

variable {X : FloerCylinderInput} {R : ℝ}

def uC (X : FloerCylinderInput) (a : X.target.M) (y : PlaneCoord) : X.target.E :=
  extChartAt X.target.I a (X.liftMap y)

def dom (X : FloerCylinderInput) (a : X.target.M) : Set PlaneCoord :=
  X.liftMap ⁻¹' (extChartAt X.target.I a).source

theorem mem_dom_self (y : PlaneCoord) : y ∈ dom X (X.liftMap y) := mem_extChartAt_source _

theorem tsE_symm_time : (tsE : PlaneCoord ≃L[ℝ] ℝ × ℝ).symm (1, 0) = planeDir 0 := by
  rw [← floerTS_time, ← tsE_apply, ContinuousLinearEquiv.symm_apply_apply]

theorem tsE_symm_axis : (tsE : PlaneCoord ≃L[ℝ] ℝ × ℝ).symm (0, 1) = planeDir 1 := by
  rw [← floerTS_axis, ← tsE_apply, ContinuousLinearEquiv.symm_apply_apply]

theorem tsE_symm_ts (y : PlaneCoord) :
    (tsE : PlaneCoord ≃L[ℝ] ℝ × ℝ).symm (floerTS y) = y := by
  rw [← tsE_apply, ContinuousLinearEquiv.symm_apply_apply]

theorem localMap_eq (a : X.target.M) :
    X.localMap a = uC X a ∘ (tsE : PlaneCoord ≃L[ℝ] ℝ × ℝ).symm := by
  funext p
  have h : floerTS ((tsE : PlaneCoord ≃L[ℝ] ℝ × ℝ).symm p) = p := by
    rw [← tsE_apply, ContinuousLinearEquiv.apply_symm_apply]
  show X.localMap a p = X.localMap a (floerTS ((tsE : PlaneCoord ≃L[ℝ] ℝ × ℝ).symm p))
  rw [h]

def du (X : FloerCylinderInput) (a : X.target.M) (y : PlaneCoord) :
    (ℝ × ℝ) →L[ℝ] X.target.E :=
  (fderiv ℝ (uC X a) y).comp
    ((tsE : PlaneCoord ≃L[ℝ] ℝ × ℝ).symm : ℝ × ℝ →L[ℝ] PlaneCoord)

theorem fderiv_localMap (a : X.target.M) (y : PlaneCoord) :
    fderiv ℝ (X.localMap a) (floerTS y) = du X a y := by
  rw [localMap_eq, ContinuousLinearEquiv.comp_right_fderiv, tsE_symm_ts]
  rfl

section Smooth

variable (hu : ContMDiff 𝓘(ℝ, PlaneCoord) X.target.I ∞ X.liftMap)
include hu

theorem isOpen_dom (a : X.target.M) : IsOpen (dom X a) :=
  (isOpen_extChartAt_source a).preimage hu.continuous

theorem contDiffOn_uC (a : X.target.M) : ContDiffOn ℝ ∞ (uC X a) (dom X a) := by
  haveI : X.target.I.Boundaryless := ⟨X.target.boundaryless⟩
  haveI := X.target.σ.manifold
  exact fun y hy => (contDiffAt_chart hu hy).contDiffWithinAt

end Smooth

/-- The frame read in the chart `a`. -/
def Psi (C : CylFrame X R) (a : X.target.M) (y : PlaneCoord) :
    EuclideanSpace ℝ (Fin (2 * C.d)) →L[ℝ] X.target.E :=
  (toC X a (X.liftMap y)).comp
    (efr C y : EuclideanSpace ℝ (Fin (2 * C.d)) →L[ℝ] X.target.E)

theorem Psi_apply (C : CylFrame X R) (a : X.target.M) (y : PlaneCoord)
    (v : EuclideanSpace ℝ (Fin (2 * C.d))) :
    Psi C a y v = toC X a (X.liftMap y) (efr C y v) := rfl

theorem contDiffOn_Psi (C : CylFrame X R) (a : X.target.M) :
    ContDiffOn ℝ ∞ (Psi C a) (dom X a) :=
  contDiffOn_clm_apply.2 fun v y hy => (efr_smooth C a v y hy).contDiffWithinAt

def chartCLE {a x : X.target.M} (hx : x ∈ (extChartAt X.target.I a).source) :
    X.target.E ≃L[ℝ] X.target.E :=
  ContinuousLinearEquiv.equivOfInverse (toC X a x) (fromC X a (extChartAt X.target.I a x))
    (fromC_toC hx) (toC_fromC hx)

def psiE (C : CylFrame X R) (a : X.target.M) (y : PlaneCoord) (hy : y ∈ dom X a) :
    EuclideanSpace ℝ (Fin (2 * C.d)) ≃L[ℝ] X.target.E :=
  (efr C y).trans (chartCLE (X := X) hy)

theorem coe_psiE (C : CylFrame X R) (a : X.target.M) (y : PlaneCoord) (hy : y ∈ dom X a) :
    (psiE C a y hy : EuclideanSpace ℝ (Fin (2 * C.d)) →L[ℝ] X.target.E) = Psi C a y := rfl

theorem inv_Psi (C : CylFrame X R) (a : X.target.M) (y : PlaneCoord) (hy : y ∈ dom X a) :
    (Psi C a y).inverse =
      ((psiE C a y hy).symm : X.target.E →L[ℝ] EuclideanSpace ℝ (Fin (2 * C.d))) := by
  rw [← coe_psiE C a y hy, ContinuousLinearMap.inverse_equiv]

theorem Psi_inv_apply (C : CylFrame X R) (a : X.target.M) (y : PlaneCoord) (hy : y ∈ dom X a)
    (v : EuclideanSpace ℝ (Fin (2 * C.d))) : (Psi C a y).inverse (Psi C a y v) = v := by
  rw [inv_Psi C a y hy]
  exact (psiE C a y hy).symm_apply_apply v

theorem Psi_apply_inv (C : CylFrame X R) (a : X.target.M) (y : PlaneCoord) (hy : y ∈ dom X a)
    (w : X.target.E) : Psi C a y ((Psi C a y).inverse w) = w := by
  rw [inv_Psi C a y hy]
  exact (psiE C a y hy).apply_symm_apply w

theorem contDiffOn_invPsi (C : CylFrame X R)
    (hu : ContMDiff 𝓘(ℝ, PlaneCoord) X.target.I ∞ X.liftMap) (a : X.target.M) :
    ContDiffOn ℝ ∞ (fun y => (Psi C a y).inverse) (dom X a) := by
  haveI := X.target.σ.finite
  haveI : CompleteSpace X.target.E := FiniteDimensional.complete ℝ X.target.E
  intro y hy
  have h1 : ContDiffAt ℝ ∞ (ContinuousLinearMap.inverse :
      (EuclideanSpace ℝ (Fin (2 * C.d)) →L[ℝ] X.target.E) →
        (X.target.E →L[ℝ] EuclideanSpace ℝ (Fin (2 * C.d)))) (Psi C a y) := by
    rw [← coe_psiE C a y hy]
    exact contDiffAt_map_inverse _
  exact (h1.comp y ((contDiffOn_Psi C a).contDiffAt
    ((isOpen_dom hu a).mem_nhds hy))).contDiffWithinAt

/-! ### The terms of the covariant derivative -/

def gam (Cn : FloerConnectionData X) (a : X.target.M) (y : PlaneCoord) :
    X.target.E →L[ℝ] X.target.E →L[ℝ] X.target.E :=
  Cn.corrected (y 1) a (uC X a y)

def fld (X : FloerCylinderInput) (a : X.target.M) (y : PlaneCoord) : X.target.E :=
  X.fieldAt (floerTS y) a (uC X a y)

def dfld (X : FloerCylinderInput) (a : X.target.M) (y : PlaneCoord) :
    X.target.E →L[ℝ] X.target.E :=
  fderiv ℝ (X.fieldAt (floerTS y) a) (uC X a y)

def jj (X : FloerCylinderInput) (a : X.target.M) (y : PlaneCoord) :
    X.target.E →L[ℝ] X.target.E :=
  X.complexAt (y 1) a (uC X a y)

/-- The part of the operator without derivatives of the coefficient functions. -/
def Rc (C : CylFrame X R) (Cn : FloerConnectionData X) (a : X.target.M) (y : PlaneCoord) :
    EuclideanSpace ℝ (Fin (2 * C.d)) →L[ℝ] X.target.E :=
  (1 / 2 : ℝ) •
    ((fderiv ℝ (Psi C a) y (planeDir 0) +
        ((gam Cn a y).flip (fderiv ℝ (uC X a) y (planeDir 0)) -
          (dfld X a y + (gam Cn a y).flip (fld X a y))).comp (Psi C a y)) -
      (jj X a y).comp (fderiv ℝ (Psi C a) y (planeDir 1) +
        ((gam Cn a y).flip (fderiv ℝ (uC X a) y (planeDir 1))).comp (Psi C a y)))

/-- The principal value of the section with coefficient functions `V`. -/
def valP (C : CylFrame X R) (Cn : FloerConnectionData X) (a : X.target.M) (y : PlaneCoord)
    (V : PlaneCoord → EuclideanSpace ℝ (Fin (2 * C.d))) : (ℝ × ℝ) →L[ℝ] X.target.E :=
  floerPrincipalValue Cn .trajectory a (floerTS y) (Psi C a y (V y)) (du X a y)
    ((fderiv ℝ (fun w => Psi C a w (V w)) y).comp
      ((tsE : PlaneCoord ≃L[ℝ] ℝ × ℝ).symm : ℝ × ℝ →L[ℝ] PlaneCoord))

theorem valP_time (C : CylFrame X R) (Cn : FloerConnectionData X)
    (hu : ContMDiff 𝓘(ℝ, PlaneCoord) X.target.I ∞ X.liftMap) (a : X.target.M)
    (y : PlaneCoord) (hy : y ∈ dom X a)
    (V : PlaneCoord → EuclideanSpace ℝ (Fin (2 * C.d))) (hV : DifferentiableAt ℝ V y) :
    valP C Cn a y V (1, 0) = Rc C Cn a y (V y) +
      (1 / 2 : ℝ) • (Psi C a y (fderiv ℝ V y (planeDir 0)) -
        jj X a y (Psi C a y (fderiv ℝ V y (planeDir 1)))) := by
  have hP : DifferentiableAt ℝ (Psi C a) y :=
    ((contDiffOn_Psi C a).contDiffAt ((isOpen_dom hu a).mem_nhds hy)).differentiableAt
      (by exact_mod_cast le_top)
  have hd : fderiv ℝ (fun w => Psi C a w (V w)) y =
      (Psi C a y).comp (fderiv ℝ V y) + (fderiv ℝ (Psi C a) y).flip (V y) :=
    fderiv_clm_apply hP hV
  have hl : X.localMap a (floerTS y) = uC X a y := rfl
  have h2 : (floerTS y).2 = y 1 := rfl
  unfold valP
  rw [RegularityLocal.value_time]
  simp only [du, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    tsE_symm_time, tsE_symm_axis, hd, hl, h2]
  simp only [Rc, gam, fld, dfld, jj, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    FloerConnectionData.torsion_apply, map_add, map_sub]
  module

theorem complexAt_toC (s : ℝ) {a x : X.target.M} (hx : x ∈ (extChartAt X.target.I a).source)
    (u : X.target.E) :
    X.complexAt s a (extChartAt X.target.I a x) (toC X a x u) =
      toC X a x (show X.target.E from (X.path.J s).endo x u) := by
  have e : X.complexAt s a (extChartAt X.target.I a x) (toC X a x u) =
      toC X a ((extChartAt X.target.I a).symm (extChartAt X.target.I a x))
        (show X.target.E from (X.path.J s).endo
          ((extChartAt X.target.I a).symm (extChartAt X.target.I a x))
          (fromC X a (extChartAt X.target.I a x) (toC X a x u))) := rfl
  rw [e, fromC_toC hx]
  have e2 : ∀ p : X.target.M, p = x →
      toC X a p (show X.target.E from (X.path.J s).endo p u) =
      toC X a x (show X.target.E from (X.path.J s).endo x u) := by
    rintro p rfl
    rfl
  exact e2 _ ((extChartAt X.target.I a).left_inv hx)

def JmL (d : ℕ) : EuclideanSpace ℝ (Fin (2 * d)) →L[ℝ] EuclideanSpace ℝ (Fin (2 * d)) :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (Jm d))

theorem JmL_apply (d : ℕ) (v : EuclideanSpace ℝ (Fin (2 * d))) :
    JmL d v = eucMulVec (Jm d) v := rfl

theorem JmL_JmL (d : ℕ) (v : EuclideanSpace ℝ (Fin (2 * d))) : JmL d (JmL d v) = -v := by
  rw [JmL_apply, JmL_apply, ← emv_mul, Jm_sq,
    show (-1 : Matrix (Fin (2 * d)) (Fin (2 * d)) ℝ) = (-1 : ℝ) • 1 by simp,
    emv_smul, emv_one, neg_one_smul]

theorem jj_Psi (C : CylFrame X R) (a : X.target.M) (y : PlaneCoord) (hy : y ∈ dom X a)
    (v : EuclideanSpace ℝ (Fin (2 * C.d))) :
    jj X a y (Psi C a y v) = Psi C a y (JmL C.d v) := by
  show X.complexAt (y 1) a (extChartAt X.target.I a (X.liftMap y))
    (toC X a (X.liftMap y) (efr C y v)) = _
  rw [complexAt_toC (y 1) hy]
  exact congrArg (toC X a (X.liftMap y)) (efr_cplx C y v)

/-- The zero-order coefficient computed in the chart `a`. -/
def Bca (C : CylFrame X R) (Cn : FloerConnectionData X) (a : X.target.M) (y : PlaneCoord) :
    EuclideanSpace ℝ (Fin (2 * C.d)) →L[ℝ] EuclideanSpace ℝ (Fin (2 * C.d)) :=
  (JmL C.d).comp ((Psi C a y).inverse.comp (Rc C Cn a y))

/-- The zero-order coefficient on the whole cylinder. -/
def Bc (C : CylFrame X R) (Cn : FloerConnectionData X) (y : PlaneCoord) :
    EuclideanSpace ℝ (Fin (2 * C.d)) →L[ℝ] EuclideanSpace ℝ (Fin (2 * C.d)) :=
  Bca C Cn (X.liftMap y) y

set_option maxHeartbeats 800000 in
theorem Rc_change (C : CylFrame X R) (Cn : FloerConnectionData X)
    (hu : ContMDiff 𝓘(ℝ, PlaneCoord) X.target.I ∞ X.liftMap) {a b : X.target.M}
    {y : PlaneCoord} (ha : y ∈ dom X a) (hb : y ∈ dom X b)
    (v : EuclideanSpace ℝ (Fin (2 * C.d))) :
    Rc C Cn b y v = fderiv ℝ (correctedChartMap X a b) (uC X a y) (Rc C Cn a y v) := by
  have hval : ∀ c, y ∈ dom X c → valP C Cn c y (fun _ => v) (1, 0) = Rc C Cn c y v := by
    intro c hc
    rw [valP_time C Cn hu c y hc _ (differentiableAt_const v)]
    simp
  rw [← hval a ha, ← hval b hb]
  set f := correctedChartMap X a b with hfd
  obtain ⟨hopen, hsmooth, -, -⟩ := corrected_complex_geometry.2 X a b
  have h1le : (1 : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have h2le : (1 : WithTop ℕ∞) + 1 ≤ ∞ := by norm_cast
  have hov : uC X a y ∈ correctedOverlap X a b := by
    refine ⟨(extChartAt X.target.I a).map_source ha, ?_⟩
    show (extChartAt X.target.I a).symm (extChartAt X.target.I a (X.liftMap y)) ∈ _
    rw [(extChartAt X.target.I a).left_inv ha]
    exact hb
  have hf : ContDiffAt ℝ ∞ f (uC X a y) := hsmooth.contDiffAt (hopen.mem_nhds hov)
  have hua : HasFDerivAt (uC X a) (fderiv ℝ (uC X a) y) y :=
    (((contDiffOn_uC hu a).contDiffAt ((isOpen_dom hu a).mem_nhds ha)).differentiableAt
      h1le).hasFDerivAt
  have hub : fderiv ℝ (uC X b) y = (fderiv ℝ f (uC X a y)).comp (fderiv ℝ (uC X a) y) := by
    have e : uC X b =ᶠ[𝓝 y] fun w => f (uC X a w) := by
      filter_upwards [(isOpen_dom hu a).mem_nhds ha] with w hw
      show extChartAt X.target.I b (X.liftMap w) = extChartAt X.target.I b
        ((extChartAt X.target.I a).symm (extChartAt X.target.I a (X.liftMap w)))
      rw [(extChartAt X.target.I a).left_inv hw]
    rw [e.fderiv_eq]
    exact ((hf.differentiableAt h1le).hasFDerivAt.comp y hua).fderiv
  have hpa : HasFDerivAt (fun w => Psi C a w v) (fderiv ℝ (fun w => Psi C a w v) y) y :=
    ((((contDiffOn_Psi C a).contDiffAt ((isOpen_dom hu a).mem_nhds ha)).differentiableAt
      h1le).clm_apply (differentiableAt_const v)).hasFDerivAt
  have hpb : fderiv ℝ (fun w => Psi C b w v) y =
      (fderiv ℝ f (uC X a y)).comp (fderiv ℝ (fun w => Psi C a w v) y) +
        ((fderiv ℝ (fderiv ℝ f) (uC X a y)).comp (fderiv ℝ (uC X a) y)).flip (Psi C a y v) := by
    have e : (fun w => Psi C b w v) =ᶠ[𝓝 y] fun w => fderiv ℝ f (uC X a w) (Psi C a w v) := by
      filter_upwards [(isOpen_dom hu a).mem_nhds ha, (isOpen_dom hu b).mem_nhds hb]
        with w hwa hwb
      exact (Solve.fderiv_trans a b (X.liftMap w) hwa hwb (efr C w v)).symm
    have hdA : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) (uC X a y)) (uC X a y) :=
      ((hf.fderiv_right (m := 1) h2le).differentiableAt le_rfl).hasFDerivAt
    have h1 : HasFDerivAt (fun w => fderiv ℝ f (uC X a w))
        ((fderiv ℝ (fderiv ℝ f) (uC X a y)).comp (fderiv ℝ (uC X a) y)) y := hdA.comp y hua
    rw [e.fderiv_eq]
    exact (h1.clm_apply hpa).fderiv
  unfold valP
  refine Solve.pv_change Cn a b (floerTS y) hov ?_ (Psi C a y v) (Psi C b y v) _ _ _ _
    ?_ (fun u => ?_) (fun u => ?_) (1, 0)
  · show extChartAt X.target.I b (X.liftMap y) = extChartAt X.target.I b
      ((extChartAt X.target.I a).symm (extChartAt X.target.I a (X.liftMap y)))
    rw [(extChartAt X.target.I a).left_inv ha]
  · exact (Solve.fderiv_trans a b (X.liftMap y) ha hb (efr C y v)).symm
  · show fderiv ℝ (uC X b) y ((tsE : PlaneCoord ≃L[ℝ] ℝ × ℝ).symm u) = _
    rw [hub]
    rfl
  · show fderiv ℝ (fun w => Psi C b w v) y ((tsE : PlaneCoord ≃L[ℝ] ℝ × ℝ).symm u) = _
    rw [hpb]
    rfl

theorem Bca_change (C : CylFrame X R) (Cn : FloerConnectionData X)
    (hu : ContMDiff 𝓘(ℝ, PlaneCoord) X.target.I ∞ X.liftMap) {a b : X.target.M}
    {y : PlaneCoord} (ha : y ∈ dom X a) (hb : y ∈ dom X b) :
    Bca C Cn b y = Bca C Cn a y := by
  refine ContinuousLinearMap.ext fun v => ?_
  unfold Bca
  simp only [ContinuousLinearMap.comp_apply]
  refine congrArg (JmL C.d) ?_
  obtain ⟨z, hz⟩ : ∃ z, Rc C Cn a y v = Psi C a y z :=
    ⟨_, (Psi_apply_inv C a y ha _).symm⟩
  have h : fderiv ℝ (correctedChartMap X a b) (uC X a y) (Psi C a y z) = Psi C b y z :=
    Solve.fderiv_trans a b (X.liftMap y) ha hb (efr C y z)
  rw [Rc_change C Cn hu ha hb, hz, h, Psi_inv_apply C b y hb, Psi_inv_apply C a y ha]

set_option maxHeartbeats 1600000 in
theorem contDiffOn_Rc (C : CylFrame X R) (Cn : FloerConnectionData X)
    (hu : ContMDiff 𝓘(ℝ, PlaneCoord) X.target.I ∞ X.liftMap) (a : X.target.M) :
    ContDiffOn ℝ ∞ (Rc C Cn a) (dom X a) := by
  haveI := X.target.σ.finite
  haveI := X.target.σ.manifold
  haveI : X.target.I.Boundaryless := ⟨X.target.boundaryless⟩
  have hO := isOpen_dom hu a
  have hP := contDiffOn_Psi C a
  have hdP : ∀ e, ContDiffOn ℝ ∞ (fun y => fderiv ℝ (Psi C a) y e) (dom X a) := fun e =>
    (hP.fderiv_of_isOpen (m := ∞) hO (by exact_mod_cast le_top)).clm_apply contDiffOn_const
  have hu' := contDiffOn_uC hu a
  have hdu : ∀ e, ContDiffOn ℝ ∞ (fun y => fderiv ℝ (uC X a) y e) (dom X a) := fun e =>
    (hu'.fderiv_of_isOpen (m := ∞) hO (by exact_mod_cast le_top)).clm_apply contDiffOn_const
  have hpt : ContDiffOn ℝ ∞ (fun y : PlaneCoord => (y 1, uC X a y)) (dom X a) :=
    ((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff.contDiffOn).prod hu'
  have hmp : MapsTo (fun y : PlaneCoord => (y 1, uC X a y)) (dom X a)
      (univ ×ˢ (X.localChart a).target) :=
    fun y hy => ⟨mem_univ _, (extChartAt X.target.I a).map_source hy⟩
  have hg : ContDiffOn ℝ ∞ (gam Cn a) (dom X a) :=
    ((corrected_smooth_changes X Cn).1 a).comp hpt hmp
  have hJ : ContDiffOn ℝ ∞ (jj X a) (dom X a) :=
    (show ContDiffOn ℝ ∞ (fun p : ℝ × X.target.E => X.complexAt p.1 a p.2)
        (univ ×ˢ (X.localChart a).target) from
      contDiffOn_clm_apply.2 fun w => contDiffOn_complexAt_apply X a w).comp hpt hmp
  have hfp : ContDiffOn ℝ ∞ (fun y : PlaneCoord => (floerTS y, uC X a y)) (dom X a) := by
    have h : (fun y : PlaneCoord => (floerTS y, uC X a y)) =
        fun y => ((tsE : PlaneCoord ≃L[ℝ] ℝ × ℝ) y, uC X a y) := by
      funext y
      rw [tsE_apply]
    rw [h]
    exact ((tsE : PlaneCoord ≃L[ℝ] ℝ × ℝ).contDiff.contDiffOn).prod hu'
  have hfm : MapsTo (fun y : PlaneCoord => (floerTS y, uC X a y)) (dom X a)
      (univ ×ˢ (X.localChart a).target) :=
    fun y hy => ⟨mem_univ _, (extChartAt X.target.I a).map_source hy⟩
  have hX : ContDiffOn ℝ ∞ (fld X a) (dom X a) :=
    (RegularityLocal.contDiffOn_fieldAt X a).comp hfp hfm
  have hDX : ContDiffOn ℝ ∞ (dfld X a) (dom X a) :=
    (RegularityLocal.contDiffOn_fderiv_fieldAt X a).comp hfp hfm
  have hflip : ∀ w : PlaneCoord → X.target.E, ContDiffOn ℝ ∞ w (dom X a) →
      ContDiffOn ℝ ∞ (fun y => (gam Cn a y).flip (w y)) (dom X a) := fun w hw =>
    contDiffOn_clm_apply.2 fun χ => (hg.clm_apply contDiffOn_const).clm_apply hw
  have h0 : ContDiffOn ℝ ∞ (fun y => fderiv ℝ (Psi C a) y (planeDir 0) +
      ((gam Cn a y).flip (fderiv ℝ (uC X a) y (planeDir 0)) -
        (dfld X a y + (gam Cn a y).flip (fld X a y))).comp (Psi C a y)) (dom X a) :=
    (hdP (planeDir 0)).add (((hflip (fun y => fderiv ℝ (uC X a) y (planeDir 0))
      (hdu (planeDir 0))).sub (hDX.add (hflip (fld X a) hX))).clm_comp hP)
  have h1 : ContDiffOn ℝ ∞ (fun y => fderiv ℝ (Psi C a) y (planeDir 1) +
      ((gam Cn a y).flip (fderiv ℝ (uC X a) y (planeDir 1))).comp (Psi C a y)) (dom X a) :=
    (hdP (planeDir 1)).add ((hflip (fun y => fderiv ℝ (uC X a) y (planeDir 1))
      (hdu (planeDir 1))).clm_comp hP)
  exact (h0.sub (hJ.clm_comp h1)).const_smul (1 / 2 : ℝ)

theorem contDiff_Bc (C : CylFrame X R) (Cn : FloerConnectionData X)
    (hu : ContMDiff 𝓘(ℝ, PlaneCoord) X.target.I ∞ X.liftMap) :
    ContDiff ℝ ∞ (Bc C Cn) := by
  rw [contDiff_iff_contDiffAt]
  intro y0
  have h0 := mem_dom_self (X := X) y0
  have hO := (isOpen_dom hu (X.liftMap y0)).mem_nhds h0
  have h : ContDiffOn ℝ ∞ (Bca C Cn (X.liftMap y0)) (dom X (X.liftMap y0)) :=
    contDiffOn_const.clm_comp
      ((contDiffOn_invPsi C hu _).clm_comp (contDiffOn_Rc C Cn hu _))
  refine (h.contDiffAt hO).congr_of_eventuallyEq ?_
  filter_upwards [hO] with w hw
  exact Bca_change C Cn hu hw (mem_dom_self w)

/-- The operator of the cylinder in the frame is the linearised Floer operator. -/
theorem cyl_identity (C : CylFrame X R) (Cn : FloerConnectionData X)
    (hu : ContMDiff 𝓘(ℝ, PlaneCoord) X.target.I ∞ X.liftMap) (a : X.target.M)
    (y : PlaneCoord) (hy : y ∈ dom X a)
    (V : PlaneCoord → EuclideanSpace ℝ (Fin (2 * C.d))) (hV : DifferentiableAt ℝ V y) :
    toC X a (X.liftMap y) (efr C y (-(JmL C.d ((1 / 2 : ℝ) •
      (fderiv ℝ V y (planeDir 1) + JmL C.d (fderiv ℝ V y (planeDir 0))) +
        Bc C Cn y (V y))))) = valP C Cn a y V (1, 0) := by
  have hB : Bc C Cn y = Bca C Cn a y := Bca_change C Cn hu hy (mem_dom_self y)
  rw [valP_time C Cn hu a y hy V hV, jj_Psi C a y hy, hB]
  show Psi C a y _ = _
  unfold Bca
  simp only [ContinuousLinearMap.comp_apply, map_add, _root_.map_smul, JmL_JmL, map_neg,
    Psi_apply_inv C a y hy, smul_add, smul_neg, neg_add_rev, neg_neg]
  module

/-- On a region where the cylinder follows an end, the coefficient is given by the asymptotic
data of that end. -/
theorem Bc_end (C : CylFrame X R) (Cn : FloerConnectionData X)
    (hu : ContMDiff 𝓘(ℝ, PlaneCoord) X.target.I ∞ X.liftMap)
    {p : FloerEnd X.target} {J : AlmostComplexStructure X.target.I X.target.M} {sref δ : ℝ}
    (P : EndPack C p J sref δ) {U : Set PlaneCoord} (hU : IsOpen U)
    (hl : ∀ w ∈ U, X.liftMap w = p.loop (w 0 : FloerTime))
    (hF : ∀ w ∈ U, efr C w = efr C (pt (w 0) sref))
    (hH : ∀ w ∈ U, X.path.H (w 1) = p.H) (y : PlaneCoord) (hy : y ∈ U)
    (v : EuclideanSpace ℝ (Fin (2 * C.d))) :
    Bc C Cn y v = -((1 / 2 : ℝ) • JmL C.d (P.S (y 0) v)) := by
  haveI := X.target.σ.finite
  haveI := X.target.σ.manifold
  haveI : X.target.I.Boundaryless := ⟨X.target.boundaryless⟩
  set a := X.liftMap y with had
  have ha : y ∈ dom X a := mem_dom_self y
  have h1le : (1 : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have hxa : p.loop (y 0 : FloerTime) ∈ (extChartAt X.target.I a).source := by
    rw [← hl y hy]
    exact ha
  set g : ℝ → X.target.E := fun t => toC X a (p.loop (t : FloerTime)) (efr C (pt t sref) v)
    with hgd
  have hg := P.variational a (y 0) hxa v
  set g' := fderiv ℝ (fieldCoord X.target.σ (fun t x => p.H x (t : FloerTime)) a (y 0))
      (extChartAt X.target.I a (p.loop (y 0 : FloerTime)))
      (toC X a (p.loop (y 0 : FloerTime)) (efr C (pt (y 0) sref) v)) -
    toC X a (p.loop (y 0 : FloerTime)) (efr C (pt (y 0) sref) (P.S (y 0) v)) with hg'd
  set proj0 : PlaneCoord →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2) with hproj
  have h00 : proj0 (planeDir 0) = 1 := by simp [hproj, planeDir]
  have h01 : proj0 (planeDir 1) = 0 := by simp [hproj, planeDir]
  have hPsi : (fun w => Psi C a w v) =ᶠ[𝓝 y] fun w => g (proj0 w) := by
    filter_upwards [hU.mem_nhds hy] with w hw
    show toC X a (X.liftMap w) (efr C w v) = _
    rw [hl w hw, hF w hw]
    rfl
  have hfPsi : HasFDerivAt (fun w => g (proj0 w))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) g').comp proj0) y :=
    (show HasDerivAt g g' (proj0 y) from hg).hasFDerivAt.comp y proj0.hasFDerivAt
  have hP : DifferentiableAt ℝ (Psi C a) y :=
    ((contDiffOn_Psi C a).contDiffAt ((isOpen_dom hu a).mem_nhds ha)).differentiableAt h1le
  have hDP : ∀ e, fderiv ℝ (Psi C a) y e v = proj0 e • g' := by
    intro e
    have h1 : fderiv ℝ (fun w => Psi C a w v) y e = fderiv ℝ (Psi C a) y e v := by
      rw [fderiv_clm_apply hP (differentiableAt_const v)]
      simp
    rw [← h1, hPsi.fderiv_eq, hfPsi.fderiv]
    simp
  set xc : X.target.E := toC X a (p.loop (y 0 : FloerTime))
    (hamiltonianField X.target.σ (fun x => p.H x (y 0 : FloerTime))
      (p.loop (y 0 : FloerTime))) with hxc
  have hchart : HasDerivAt (fun t : ℝ => extChartAt X.target.I a (p.loop (t : FloerTime))) xc
      (y 0) := by
    obtain ⟨hd, hm⟩ := p.ode (y 0)
    have hc : MDifferentiableAt X.target.I 𝓘(ℝ, X.target.E) (extChartAt X.target.I a)
        (p.loop (y 0 : FloerTime)) :=
      mdifferentiableAt_extChartAt (by rwa [extChartAt_source] at hxa)
    have h := hc.hasMFDerivAt.comp (y 0) hd.hasMFDerivAt
    rw [hasMFDerivAt_iff_hasFDerivAt] at h
    refine h.hasDerivAt.congr_deriv ?_
    exact congrArg (toC X a (p.loop (y 0 : FloerTime))) hm
  have hDu : ∀ e, fderiv ℝ (uC X a) y e = proj0 e • xc := by
    intro e
    have h1 : uC X a =ᶠ[𝓝 y] fun w =>
        extChartAt X.target.I a (p.loop (proj0 w : FloerTime)) := by
      filter_upwards [hU.mem_nhds hy] with w hw
      show extChartAt X.target.I a (X.liftMap w) = _
      rw [hl w hw]
      rfl
    have h2 : HasFDerivAt (fun w => extChartAt X.target.I a (p.loop (proj0 w : FloerTime)))
        ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) xc).comp proj0) y :=
      (show HasDerivAt (fun t : ℝ => extChartAt X.target.I a (p.loop (t : FloerTime))) xc
        (proj0 y) from hchart).hasFDerivAt.comp y proj0.hasFDerivAt
    rw [h1.fderiv_eq, h2.fderiv]
    simp
  have hx : (extChartAt X.target.I a).symm (uC X a y) = p.loop (y 0 : FloerTime) := by
    rw [uC, (extChartAt X.target.I a).left_inv ha, hl y hy]
  have hfl : fld X a y = xc := by
    have e : fld X a y = toC X a ((extChartAt X.target.I a).symm (uC X a y))
        (hamiltonianField X.target.σ (fun m => X.path.H (y 1) m (y 0 : FloerTime))
          ((extChartAt X.target.I a).symm (uC X a y))) := rfl
    rw [e, hH y hy]
    have e2 : ∀ q : X.target.M, q = p.loop (y 0 : FloerTime) →
        toC X a q (hamiltonianField X.target.σ (fun m => p.H m (y 0 : FloerTime)) q) = xc := by
      rintro q rfl
      rfl
    exact e2 _ hx
  have hHs : ∀ s : ℝ, ContMDiff X.target.I 𝓘(ℝ, ℝ) ∞ (fun x => p.H x (s : FloerTime)) :=
    fun s => p.smoothH.comp (contMDiff_const.prod_mk contMDiff_id)
  have hDX : dfld X a y =
      fderiv ℝ (fieldCoord X.target.σ (fun t x => p.H x (t : FloerTime)) a (y 0))
        (extChartAt X.target.I a (p.loop (y 0 : FloerTime))) := by
    have h1 : X.fieldAt (floerTS y) a =ᶠ[𝓝 (uC X a y)]
        fieldCoord X.target.σ (fun t x => p.H x (t : FloerTime)) a (y 0) := by
      filter_upwards [(isOpen_extChartAt_target a).mem_nhds
        ((extChartAt X.target.I a).map_source ha)] with q hq
      have hqs : (extChartAt X.target.I a).symm q ∈ (extChartAt X.target.I a).source :=
        (extChartAt X.target.I a).map_target hq
      have h := fieldCoord_eq X.target.σ (fun t x => p.H x (t : FloerTime)) a hHs (y 0) hqs
      rw [(extChartAt X.target.I a).right_inv hq] at h
      rw [h]
      have e : X.fieldAt (floerTS y) a q = toC X a ((extChartAt X.target.I a).symm q)
          (hamiltonianField X.target.σ (fun m => X.path.H (y 1) m (y 0 : FloerTime))
            ((extChartAt X.target.I a).symm q)) := rfl
      rw [e, hH y hy]
      rfl
    rw [dfld, h1.fderiv_eq, uC, hl y hy]
  have hPv : Psi C a y v = g (y 0) := by
    show toC X a (X.liftMap y) (efr C y v) = _
    rw [hl y hy, hF y hy]
  have hSv : Psi C a y (P.S (y 0) v) =
      toC X a (p.loop (y 0 : FloerTime)) (efr C (pt (y 0) sref) (P.S (y 0) v)) := by
    show toC X a (X.liftMap y) (efr C y (P.S (y 0) v)) = _
    rw [hl y hy, hF y hy]
  have hR : Rc C Cn a y v = -((1 / 2 : ℝ) • Psi C a y (P.S (y 0) v)) := by
    simp only [Rc, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, hDP, hDu, h00, h01, one_smul, zero_smul, map_zero,
      zero_add, add_zero, hfl, hDX, hPv, hSv, ContinuousLinearMap.zero_apply]
    rw [hg'd]
    simp only [hgd]
    module
  show Bca C Cn a y v = _
  unfold Bca
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hR, map_neg,
    _root_.map_smul, Psi_inv_apply C a y ha, map_neg, _root_.map_smul]

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Presentation
end
