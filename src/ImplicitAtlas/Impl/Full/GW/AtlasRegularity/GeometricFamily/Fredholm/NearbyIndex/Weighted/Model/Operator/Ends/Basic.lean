import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Operator.Ends.Glue
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Exist.FieldReg
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Lifting.Weak

/-! Admissible end operators which glue and satisfy the weak equations on the bubble ends.

On an end the source expression is the section of the neck, which is classically differentiable.
The weak equation is therefore the pointwise equation.  It is the equation of the node disk, read in
the cylinder coordinate and the constant target frame of the node.

Pardon, arXiv:1309.2370v6, §B.7 and Appendix C.4 (cylindrical ends). -/

noncomputable section
namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Operator.Ends

open scoped Manifold ContDiff Topology Matrix
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted.Model
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted.Model.OperatorParts
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas.Basic
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Pointwise
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Exist
  (neckField_contDiffAt_valid)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Lifting (weak_of_classical)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Angular
open Set Metric Filter

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4000

variable {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)

/-- The frame of the node disk applied to an antilinear form is the target frame of the end applied
to the form in the cylinder coordinate. -/
lemma nodeTgtTriv_eq (e : NodeEnd g p) {y : PlaneCoord} (hy1 : 0 < y 1) (h : ℂ →ₗ[ℝ] I.V)
    (hanti : ∀ v : ℂ, h (Complex.I * v) = -I.J.ac.endo (g.u p (g.c.endPt p e.1.1 e.1.2 y)) (h v)) :
    modelTgtTriv hg hp (.inr (.inl e)) (g.c.cyl p e.1.1 e.1.2 y)
        (h (modelTgtVec hg hp (.inr (.inl e)) (g.c.cyl p e.1.1 e.1.2 y))) =
      (nodeTgtFrame g e.1.1 y).mulVec
        (g.anchored p e.1.1 e.1.2 y (h (g.deriv p (g.c.cyl p e.1.1 e.1.2) y (planeDir 1)))) := by
  have hz_disk : endToDisc y ∈ disk 1 := by
    simp only [disk, Metric.mem_ball, dist_zero_right, norm_endToDisc]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  have hν : (g.D.norm p).ν (g.c.cyl p e.1.1 e.1.2 y) = g.c.endPt p e.1.1 e.1.2 y := rfl
  have hcyl_eq : g.c.cyl p e.1.1 e.1.2 y = nodeDiscMap hg hp e (endToDisc y) :=
    (nodeDiscMap_endToDisc hg hp e hy1).symm
  have hopen_pos : IsOpen {w : PlaneCoord | (0 : ℝ) < w 1} :=
    isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous
  have hev : g.c.cyl p e.1.1 e.1.2 =ᶠ[𝓝 y] (nodeDiscMap hg hp e ∘ endToDisc) := by
    filter_upwards [hopen_pos.mem_nhds hy1] with w hw
    exact (nodeDiscMap_endToDisc hg hp e hw).symm
  have hmd1 : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (nodeDiscMap hg hp e) (endToDisc y) :=
    ((nodeDiscMap_contMDiffOn hg hp e).contMDiffAt
      (Metric.isOpen_ball.mem_nhds hz_disk)).mdifferentiableAt (by simp)
  have hmd2 : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord) endToDisc y :=
    (endToDisc_contDiff.contMDiff.mdifferentiable (by simp)) y
  have hmf_cyl : mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl p e.1.1 e.1.2) y =
      (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (nodeDiscMap hg hp e) (endToDisc y)).comp
        (fderiv ℝ endToDisc y) := by
    rw [hev.mfderiv_eq, mfderiv_comp y hmd1 hmd2, mfderiv_eq_fderiv]
  have hchart_cyl : nodeDiscChart hg hp e (g.c.cyl p e.1.1 e.1.2 y) = endToDisc y := by
    rw [hcyl_eq]
    exact (nodeDiscChart hg hp e).right_inv hz_disk
  have hv0_eq : modelTgtVec hg hp (.inr (.inl e)) (g.c.cyl p e.1.1 e.1.2 y) =
      g.deriv p (nodeDiscMap hg hp e) (endToDisc y) (planeDir 0) := by
    change g.deriv p (nodeDiscMap hg hp e) (nodeDiscChart hg hp e (g.c.cyl p e.1.1 e.1.2 y))
      (planeDir 0) = _
    rw [hchart_cyl]
  have hdecomp : endToDisc y = (endToDisc y 0) • planeDir 0 + (endToDisc y 1) • planeDir 1 := by
    ext i; fin_cases i <;> simp [planeDir, EuclideanSpace.single_apply]
  have hderiv_rel : g.deriv p (g.c.cyl p e.1.1 e.1.2) y (planeDir 1) =
      (-planeToC (endToDisc y)) * modelTgtVec hg hp (.inr (.inl e)) (g.c.cyl p e.1.1 e.1.2 y) := by
    change mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl p e.1.1 e.1.2) y (planeDir 1) = _
    rw [hmf_cyl]
    change mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (nodeDiscMap hg hp e) (endToDisc y)
        (fderiv ℝ endToDisc y (planeDir 1)) = _
    rw [fderiv_endToDisc_planeDir_one, map_neg]
    have h_lin : mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (nodeDiscMap hg hp e) (endToDisc y)
          (endToDisc y) =
        (endToDisc y 0) • g.deriv p (nodeDiscMap hg hp e) (endToDisc y) (planeDir 0) +
        (endToDisc y 1) • g.deriv p (nodeDiscMap hg hp e) (endToDisc y) (planeDir 1) := by
      let L := mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (nodeDiscMap hg hp e) (endToDisc y)
      exact (congrArg L hdecomp).trans (by rw [map_add, map_smul, map_smul]; rfl)
    rw [h_lin]
    rw [nodeDiscMap_holo hg hp e hz_disk, ← hv0_eq]
    simp only [Complex.real_smul]
    have hptc : planeToC (endToDisc y) =
        (endToDisc y 0 : ℂ) + (endToDisc y 1 : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [planeToC]
    rw [hptc]
    change -((endToDisc y 0 : ℂ) *
          (modelTgtVec hg hp (.inr (.inl e)) (g.c.cyl p e.1.1 e.1.2 y) : ℂ) +
        (endToDisc y 1 : ℂ) * (Complex.I *
          (modelTgtVec hg hp (.inr (.inl e)) (g.c.cyl p e.1.1 e.1.2 y) : ℂ))) =
      -((endToDisc y 0 : ℂ) + (endToDisc y 1 : ℂ) * Complex.I) *
        (modelTgtVec hg hp (.inr (.inl e)) (g.c.cyl p e.1.1 e.1.2 y) : ℂ)
    ring
  let c : ℂ := -Complex.exp (-endExpArg y)
  have hc_mul : c * (-planeToC (endToDisc y)) = 1 := by
    simp only [c, planeToC_endToDisc_eq_exp, neg_mul_neg, ← Complex.exp_add, neg_add_cancel,
      Complex.exp_zero]
  have hv0_from_cyl : modelTgtVec hg hp (.inr (.inl e)) (g.c.cyl p e.1.1 e.1.2 y) =
      c * g.deriv p (g.c.cyl p e.1.1 e.1.2) y (planeDir 1) := by
    rw [hderiv_rel, ← mul_assoc, hc_mul, one_mul]
  have hc_re : c.re = Real.exp (y 1) * (-Real.cos (2 * Real.pi * y 0)) := by
    simp only [c, Complex.neg_re, Complex.exp_re, Complex.neg_im, endExpArg_re, endExpArg_im,
      neg_neg]
    ring
  have hc_im : c.im = -(Real.exp (y 1) * Real.sin (2 * Real.pi * y 0)) := by
    simp only [c, Complex.neg_im, Complex.exp_im, Complex.neg_re, endExpArg_re, endExpArg_im,
      neg_neg]
  have hv_apply := complexEndo_antilinear I (g.u p (g.c.endPt p e.1.1 e.1.2 y)) h hanti c
    (g.deriv p (g.c.cyl p e.1.1 e.1.2) y (planeDir 1))
  rw [← hv0_from_cyl] at hv_apply
  have htarget : (g.u p (g.c.endPt p e.1.1 e.1.2 y), g.node e.1.1) ∈ g.tube.target := by
    rw [← hν, hcyl_eq]
    exact (nodeDiscMap_tube_target hg hp e hz_disk).1
  have hpt_J : ∀ v : I.V,
      g.tube.pt (g.u p (g.c.endPt p e.1.1 e.1.2 y)) (g.node e.1.1)
        (I.J.ac.endo (g.u p (g.c.endPt p e.1.1 e.1.2 y)) v) =
      I.J.ac.endo (g.node e.1.1)
        (g.tube.pt (g.u p (g.c.endPt p e.1.1 e.1.2 y)) (g.node e.1.1) v) :=
    fun v => ((hg.2.2.2.1.2.2.2.2.2.2.2 _ _ htarget).2.2.2 v).2
  have hJ_frame : ∀ u : I.V,
      g.nodeFrame e.1.1 (I.J.ac.endo (g.node e.1.1) u) =
      (endJ g e.1.1).mulVec (g.nodeFrame e.1.1 u) := by
    intro u
    unfold endJ
    rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
    change (g.nodeFrame e.1.1) (I.J.ac.endo (g.node e.1.1) u) =
      (g.nodeFrame e.1.1) (I.J.ac.endo (g.node e.1.1)
        ((g.nodeFrame e.1.1).symm (g.nodeFrame e.1.1 u)))
    rw [LinearEquiv.symm_apply_apply]
  change g.nodeFrame e.1.1
      (g.tube.pt (g.u p ((g.D.norm p).ν (g.c.cyl p e.1.1 e.1.2 y))) (g.node e.1.1)
        (h (modelTgtVec hg hp (.inr (.inl e)) (g.c.cyl p e.1.1 e.1.2 y)))) =
    (nodeTgtFrame g e.1.1 y).mulVec
      (g.anchored p e.1.1 e.1.2 y (h (g.deriv p (g.c.cyl p e.1.1 e.1.2) y (planeDir 1))))
  rw [hν, hv_apply, complexEndo_apply, map_sub, map_smul, map_smul, map_sub, map_smul, map_smul,
    hpt_J, hJ_frame, hc_re, hc_im]
  unfold nodeTgtFrame
  rw [Matrix.smul_mulVec_assoc, Matrix.add_mulVec, Matrix.smul_mulVec_assoc,
    Matrix.smul_mulVec_assoc, Matrix.one_mulVec]
  simp only [mul_neg, neg_smul, smul_neg, sub_neg_eq_add, smul_add, smul_smul]
  rfl

/-- The cylinder coordinate of the disk has a differentiable local inverse at every point. -/
lemma exists_endToDisc_localInverse (y : PlaneCoord) :
    ∃ φ : PlaneCoord → PlaneCoord, φ (endToDisc y) = y ∧
      DifferentiableAt ℝ φ (endToDisc y) ∧ ∀ᶠ z in 𝓝 (endToDisc y), endToDisc (φ z) = z := by
  let ℓ : PlaneCoord → ℂ := fun z =>
    Complex.log (planeToC z * (Complex.exp (endExpArg y))⁻¹)
  let φ : PlaneCoord → PlaneCoord := fun z =>
    y + ((-(ℓ z).im / (2 * Real.pi)) • planeDir 0 + (-(ℓ z).re) • planeDir 1)
  have hq : planeToC (endToDisc y) * (Complex.exp (endExpArg y))⁻¹ = 1 := by
    rw [planeToC_endToDisc_eq_exp, mul_inv_cancel₀ (Complex.exp_ne_zero _)]
  have hℓ0 : ℓ (endToDisc y) = 0 := by
    show Complex.log (planeToC (endToDisc y) * (Complex.exp (endExpArg y))⁻¹) = 0
    rw [hq, Complex.log_one]
  have hφx : φ (endToDisc y) = y := by
    simp [φ, hℓ0]
  have hℓ : DifferentiableAt ℝ ℓ (endToDisc y) := by
    have h1 : DifferentiableAt ℝ
        (fun z => planeToC z * (Complex.exp (endExpArg y))⁻¹) (endToDisc y) :=
      planeToC.differentiableAt.mul_const _
    have h2 : DifferentiableAt ℝ Complex.log
        (planeToC (endToDisc y) * (Complex.exp (endExpArg y))⁻¹) := by
      rw [hq]
      exact (Complex.differentiableAt_log Complex.one_mem_slitPlane).restrictScalars ℝ
    exact DifferentiableAt.comp (endToDisc y) h2 h1
  have him : DifferentiableAt ℝ (fun z => (ℓ z).im) (endToDisc y) :=
    DifferentiableAt.comp (endToDisc y) Complex.imCLM.differentiableAt hℓ
  have hre : DifferentiableAt ℝ (fun z => (ℓ z).re) (endToDisc y) :=
    DifferentiableAt.comp (endToDisc y) Complex.reCLM.differentiableAt hℓ
  have hφdiff : DifferentiableAt ℝ φ (endToDisc y) := by
    have hA : DifferentiableAt ℝ
        (fun z => (-(ℓ z).im / (2 * Real.pi)) • planeDir 0) (endToDisc y) := by
      have hc : DifferentiableAt ℝ (fun z => -(ℓ z).im / (2 * Real.pi)) (endToDisc y) := by
        simp only [div_eq_mul_inv]
        exact him.neg.mul_const _
      exact hc.smul_const (planeDir 0)
    have hB : DifferentiableAt ℝ (fun z => (-(ℓ z).re) • planeDir 1) (endToDisc y) :=
      DifferentiableAt.smul_const (hre.neg : DifferentiableAt ℝ (fun z => -(ℓ z).re) _)
        (planeDir 1)
    exact (hA.add hB).const_add y
  have h0 : endExpArg (planeDir 0) = -(2 * Real.pi : ℂ) * Complex.I := by
    rw [endExpArg_apply]
    simp [planeDir, EuclideanSpace.single_apply]
  have h1 : endExpArg (planeDir 1) = -1 := by
    rw [endExpArg_apply]
    simp [planeDir, EuclideanSpace.single_apply]
  have hE : ∀ z, endExpArg (φ z) = endExpArg y + ℓ z := by
    intro z
    have h2π : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    simp only [φ, map_add, _root_.map_smul, h0, h1, Complex.real_smul]
    push_cast
    field_simp
    linear_combination (2 * (Real.pi : ℂ)) * Complex.re_add_im (ℓ z)
  have hright : ∀ᶠ z in 𝓝 (endToDisc y), endToDisc (φ z) = z := by
    have hne : ∀ᶠ z in 𝓝 (endToDisc y), planeToC z ≠ 0 :=
      (isOpen_ne.preimage planeToC.continuous).mem_nhds
        (show planeToC (endToDisc y) ≠ 0 by
          rw [planeToC_endToDisc_eq_exp]; exact Complex.exp_ne_zero _)
    filter_upwards [hne] with z hz
    apply planeToC.injective
    rw [planeToC_endToDisc_eq_exp, hE, Complex.exp_add]
    show Complex.exp (endExpArg y) *
      Complex.exp (Complex.log (planeToC z * (Complex.exp (endExpArg y))⁻¹)) = planeToC z
    rw [Complex.exp_log (mul_ne_zero hz (inv_ne_zero (Complex.exp_ne_zero _))),
      mul_comm (planeToC z), ← mul_assoc, mul_inv_cancel₀ (Complex.exp_ne_zero _), one_mul]
  exact ⟨φ, hφx, hφdiff, hright⟩

/-- The end operator solves the pointwise equation on the section of the neck. -/
lemma endOp_applySmooth_neck (w : W g) (hS : w.SpacesAt p) (hLin : Lin w p)
    (hx : ∀ i, (w.pts p 0 i).val ∈ g.D.reg)
    (op : ModelChart g p → ChartFirstOrder (G.UnitFrame (I := I)))
    (hreal : Realizes (modelWeightedAtlasData hg hp) g.D.S.center.param (w.pts p 0) hx op)
    (ξ : ↥(FrozenSubspace w p)) (e : NodeEnd g p) {y : PlaneCoord} (hy : 1 < y 1)
    (hreg_r : ∀ y' : PlaneCoord, 0 < y' 1 →
      DifferentiableAt ℝ (fun z => g.neckField p (w.fld p ξ.1) e.1.1 e.1.2 z) y') :
    (endOp op e).applySmooth (fun z => g.neckField p (w.fld p ξ.1) e.1.1 e.1.2 z) y =
      g.anchored p e.1.1 e.1.2 y
        (w.form p ((w.f p).D ξ.1) (g.c.cyl p e.1.1 e.1.2 y)
          (g.deriv p (g.c.cyl p e.1.1 e.1.2) y (planeDir 1))) := by
  haveI : FiniteDimensional ℝ I.V := I.J.ac.finite
  have hy0 : 0 < y 1 := by linarith
  have hx1 : endToDisc y ∈ disk 1 := by
    simp only [disk, Metric.mem_ball, dist_zero_right, norm_endToDisc]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  have hopen_pos : IsOpen {z : PlaneCoord | (0 : ℝ) < z 1} :=
    isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous
  let h : g.D.Riem p → I.V := fun l => w.fld p ξ.1 ((g.D.norm p).ν l)
  let H : PlaneCoord → G.UnitFrame (I := I) → ℝ := fun x' =>
    modelSrcTriv hg hp (.inr (.inl e)) (nodeDiscMap hg hp e x') (h (nodeDiscMap hg hp e x'))
  have hH : ∀ y' : PlaneCoord, 0 < y' 1 →
      H (endToDisc y') = g.neckField p (w.fld p ξ.1) e.1.1 e.1.2 y' := by
    intro y' hy'
    show modelSrcTriv hg hp (.inr (.inl e)) (nodeDiscMap hg hp e (endToDisc y'))
      (h (nodeDiscMap hg hp e (endToDisc y'))) = _
    rw [nodeDiscMap_endToDisc hg hp e hy']
    rfl
  obtain ⟨φ, hφx, hφdiff, hright⟩ := exists_endToDisc_localInverse y
  have hpos : ∀ᶠ z in 𝓝 (endToDisc y), 0 < (φ z) 1 := by
    have hc : Tendsto φ (𝓝 (endToDisc y)) (𝓝 y) := by
      have := hφdiff.continuousAt.tendsto
      rwa [hφx] at this
    exact hc.eventually (hopen_pos.mem_nhds hy0)
  have hHr : H =ᶠ[𝓝 (endToDisc y)]
      ((fun z => g.neckField p (w.fld p ξ.1) e.1.1 e.1.2 z) ∘ φ) := by
    filter_upwards [hright, hpos] with z hz hz0
    calc H z = H (endToDisc (φ z)) := by rw [hz]
      _ = _ := hH _ hz0
  have hHdiff : DifferentiableAt ℝ H (endToDisc y) := by
    refine (DifferentiableAt.comp (endToDisc y) ?_ hφdiff).congr_of_eventuallyEq hHr
    rw [hφx]
    exact hreg_r y hy0
  have hse : (fun z => g.neckField p (w.fld p ξ.1) e.1.1 e.1.2 z) =ᶠ[𝓝 y] H ∘ endToDisc := by
    filter_upwards [hopen_pos.mem_nhds hy0] with y' hy'
    exact (hH y' hy').symm
  have hglue := endOp_applySmooth hg hp g.D.S.center.param (w.pts p 0) hx op hreal e H
    (fun z => g.neckField p (w.fld p ξ.1) e.1.1 e.1.2 z) hy hse hHdiff
  have hregz : ((g.D.norm p).ν (nodeDiscMap hg hp e (endToDisc y))).val ∈ g.D.reg := by
    rw [nodeDiscMap_endToDisc hg hp e hy0]
    exact modelEndGeom_end_strip_cover hg hp e hy
  have hr1 : HasDerivAt (fun s : ℝ =>
        modelTgtTriv hg hp (.inr (.inl e)) (nodeDiscMap hg hp e (endToDisc y))
          (locResidual p g.D.S.center.param (w.pts p 0) hx (s • h)
            (nodeDiscMap hg hp e (endToDisc y))
            (modelTgtVec hg hp (.inr (.inl e)) (nodeDiscMap hg hp e (endToDisc y)))))
      ((op (Sum.inr (Sum.inl e))).applySmooth H (endToDisc y)) 0 :=
    hreal (.inr (.inl e)) (endToDisc y) hx1 hregz h hHdiff
  obtain ⟨hx', _, hlin⟩ := hLin
  have hr2 : HasDerivAt (fun s : ℝ =>
        locResidual p g.D.S.center.param (w.pts p 0) hx (s • h)
          (nodeDiscMap hg hp e (endToDisc y))
          (modelTgtVec hg hp (.inr (.inl e)) (nodeDiscMap hg hp e (endToDisc y))))
      (w.form p ((w.f p).D ξ.1) (nodeDiscMap hg hp e (endToDisc y))
        (modelTgtVec hg hp (.inr (.inl e)) (nodeDiscMap hg hp e (endToDisc y)))) 0 :=
    hlin ξ.1 ξ.2 (nodeDiscMap hg hp e (endToDisc y)) hregz
      (modelTgtVec hg hp (.inr (.inl e)) (nodeDiscMap hg hp e (endToDisc y)))
  let T := modelTgtTriv hg hp (.inr (.inl e)) (nodeDiscMap hg hp e (endToDisc y))
  let Tinv : (G.UnitFrame (I := I) → ℝ) →L[ℝ] I.V :=
    ⟨T.symm.toLinearMap, T.symm.toLinearMap.continuous_on_pi⟩
  have hr3 : HasDerivAt (fun s : ℝ =>
        locResidual p g.D.S.center.param (w.pts p 0) hx (s • h)
          (nodeDiscMap hg hp e (endToDisc y))
          (modelTgtVec hg hp (.inr (.inl e)) (nodeDiscMap hg hp e (endToDisc y))))
      (Tinv ((op (Sum.inr (Sum.inl e))).applySmooth H (endToDisc y))) 0 := by
    refine (Tinv.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hr1).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => ?_)
    show _ = T.symm (T _)
    rw [T.symm_apply_apply]
  have heq : (op (Sum.inr (Sum.inl e))).applySmooth H (endToDisc y) =
      T (w.form p ((w.f p).D ξ.1) (nodeDiscMap hg hp e (endToDisc y))
        (modelTgtVec hg hp (.inr (.inl e)) (nodeDiscMap hg hp e (endToDisc y)))) := by
    rw [← hr3.unique hr2]
    exact (T.apply_symm_apply _).symm
  simp only [T] at heq
  rw [nodeDiscMap_endToDisc hg hp e hy0, hglue] at heq
  obtain ⟨⟨l, hl⟩, _, hanti⟩ := (hS.2.2.2.1 ((w.f p).D ξ.1)).1 (g.c.cyl p e.1.1 e.1.2 y)
  have hl_anti : ∀ v : ℂ,
      l (Complex.I * v) = -I.J.ac.endo (g.u p (g.c.endPt p e.1.1 e.1.2 y)) (l v) := by
    intro v
    have := hanti v
    rw [hl] at this
    exact this
  rw [hl] at heq
  rw [hl, ← Matrix.one_mulVec ((endOp op e).applySmooth _ y),
    ← Matrix.one_mulVec (g.anchored p e.1.1 e.1.2 y _), ← nodeTgtFrame_inv_mul g e.1.1 y,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  exact congrArg (nodeTgtFrameInv g e.1.1 y).mulVec
    (heq.trans (nodeTgtTriv_eq hg hp e hy0 l hl_anti))

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Operator.Ends

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Operator.Ends.Basic

open scoped Manifold ContDiff Topology Matrix
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted.Model
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted.Model.OperatorParts
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas.Basic
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Exist
  (neckField_contDiffAt_valid)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Lifting (weak_of_classical)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Angular
open Set Filter MeasureTheory

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000

/-- The end half of the operator of the concrete weighted cylindrical model. -/
theorem proved : EndStatement (fun _ _ hg _ hp => modelWeightedAtlasData hg hp) := by
  intro I _ g w hg hw
  obtain ⟨_, _, _, _, _, hev⟩ := hw
  filter_upwards [hev] with p hS hp hLin hx op hop hreal
  refine ⟨endOp op, endLimit, fun e => endJ g e.1.1, fun e => angOp (endJLin e),
    fun e => endCyl_admissible hg hp op hop e,
    endOp_glue hg hp g.D.S.center.param (w.pts p 0) hx op hreal, fun ξ e => ?_⟩
  set r : PlaneCoord → G.UnitFrame (I := I) → ℝ :=
    fun z => g.neckField p (w.fld p ξ.1) e.1.1 e.1.2 z with hr
  have hsrc : g.SourceSq p (w.fld p ξ.1) (w.coeff p ξ.1) (‖ξ.1‖ ^ 2) := hS.1.2.2.1 ξ.1
  have hk : 1 ≤ g.D.k - 2 := by
    obtain ⟨_, _, _, _, _, _, _, _, hk6, _⟩ := hg.1
    omega
  have hcd : ∀ y : PlaneCoord, 0 < y 1 → ContDiffAt ℝ 1 r y := fun y hy =>
    (neckField_contDiffAt_valid hg hp hsrc e.1.1 e.1.2 (Or.inl e.2) (y := y)
      ⟨hy.le, Or.inl e.2⟩).of_le (by exact_mod_cast hk)
  set U : Set PlaneCoord := (EndDirection.positive.region 1).strip with hUdef
  have hU1 : ∀ y ∈ U, 1 < y 1 := fun y hy => hy
  have hUo : IsOpen U := isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous
  have hD : (endOp op e).SmoothEllipticOn U := by
    have h := (endCyl_admissible hg hp op hop e).elliptic
    have hsub : U ⊆ (endCyl hg hp op e).extStrip := fun y hy => by
      have := hU1 y hy
      show (1 : ℝ) - 1 < y 1
      linarith
    exact ⟨fun d i j m => (h.1 d i j m).mono hsub, fun i j m => (h.2.1 i j m).mono hsub,
      fun x hx' => h.2.2 x (hsub hx')⟩
  have hr1 : ∀ j, ContDiffOn ℝ 1 (fun x => r x j) U := fun j =>
    contDiffOn_pi.mp (fun y hy => (hcd y (by linarith [hU1 y hy])).contDiffWithinAt) j
  refine weak_of_classical (U := U) hUo (endOp op e) hD (r := r) hr1 ?_ ?_
  · refine Filter.Eventually.of_forall fun y => ?_
    show g.nodeFrame e.1.1 (w.fld p ξ.1 (g.c.pair p e.1.1 0)) +
        Real.exp (-g.D.δ * ((EndDirection.positive.region 1).distance y)) •
          (Real.exp (g.D.δ * ((EndDirection.positive.region 1).distance y)) •
            (r y - g.nodeFrame e.1.1 (w.fld p ξ.1 (g.c.pair p e.1.1 0)))) = r y
    rw [smul_smul, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_smul,
      add_sub_cancel]
  · filter_upwards [ae_restrict_mem hUo.measurableSet] with y hy
    exact (endOp_applySmooth_neck hg hp w hS.1 hLin hx op hreal ξ e (hU1 y hy)
      (fun y' hy' => (hcd y' hy').differentiableAt le_rfl)).symm

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Operator.Ends.Basic
