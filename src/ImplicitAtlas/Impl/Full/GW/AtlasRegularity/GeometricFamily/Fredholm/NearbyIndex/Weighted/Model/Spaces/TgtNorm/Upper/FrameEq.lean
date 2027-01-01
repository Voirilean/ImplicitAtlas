import Mathlib
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas.Basic

/-!
# Target Norm Upper Bound: Pointwise Target Frame Identities

Proves the pointwise target-frame matrix identities relating `(A.tgtMap w η).1` on node disc charts
`.inr (.inl e)` and neck annulus charts `.inr (.inr j)` to `(nodeTgtFrame g · y).mulVec` applied
to the `(1, ·)` slice of `g.neckForm`.
-/

noncomputable section
open scoped Manifold ContDiff Topology ENNReal
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted.Model
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Pointwise
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small
open Set Filter

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.TgtNorm.Upper

set_option maxHeartbeats 2000000
set_option maxRecDepth 3000

lemma fderiv_endToDisc_planeDir_zero (y : PlaneCoord) :
    fderiv ℝ endToDisc y (planeDir 0) =
      (2 * Real.pi * endToDisc y 1) • planeDir 0 - (2 * Real.pi * endToDisc y 0) • planeDir 1 := by
  have hce : HasFDerivAt (fun w : PlaneCoord => planeToC (endToDisc w))
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (Complex.exp (discLogCLM y))).restrictScalars ℝ
        |>.comp discLogCLM) y := by
    have h1 : HasFDerivAt (fun w : PlaneCoord => Complex.exp (discLogCLM w))
        ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (Complex.exp (discLogCLM y))).restrictScalars ℝ
          |>.comp discLogCLM) y := by
      have hexp := (Complex.hasDerivAt_exp (discLogCLM y)).hasFDerivAt.restrictScalars ℝ
      exact hexp.comp y discLogCLM.hasFDerivAt
    convert h1 using 1
    funext w
    have hre : (discLogCLM w).re = -w 1 := by simp [discLogCLM_apply]
    have him : (discLogCLM w).im = -(2 * Real.pi * w 0) := by simp [discLogCLM_apply]
    apply Complex.ext
    · rw [Complex.exp_re, hre, him, Real.cos_neg]; rfl
    · rw [Complex.exp_im, hre, him, Real.sin_neg]; simp [planeToC, endToDisc]
  have hcomp : HasFDerivAt (fun w : PlaneCoord => planeToC (endToDisc w))
      (planeToC.toContinuousLinearMap.comp (fderiv ℝ endToDisc y)) y :=
    planeToC.hasFDerivAt.comp y (endToDisc_contDiff.differentiable (by simp) y).hasFDerivAt
  have heq := congrArg (fun L => L (planeDir 0)) (hcomp.unique hce)
  apply planeToC.injective
  have hlhs : planeToC (fderiv ℝ endToDisc y (planeDir 0)) =
      planeToC (endToDisc y) * (-(2 * Real.pi : ℂ) * Complex.I) := by
    have hexp_eq : Complex.exp (discLogCLM y) = planeToC (endToDisc y) := by
      have hre : (discLogCLM y).re = -y 1 := by simp [discLogCLM_apply]
      have him : (discLogCLM y).im = -(2 * Real.pi * y 0) := by simp [discLogCLM_apply]
      apply Complex.ext
      · rw [Complex.exp_re, hre, him, Real.cos_neg]; rfl
      · rw [Complex.exp_im, hre, him, Real.sin_neg]; simp [planeToC, endToDisc]
    simpa [ContinuousLinearMap.comp_apply, hexp_eq, discLogCLM_planeDir, discDirCoeff,
      mul_comm, mul_left_comm] using heq
  rw [hlhs]
  apply Complex.ext <;> simp [planeToC, planeDir, EuclideanSpace.single_apply] <;> ring

lemma nodeDisc_tgtMap_eq {I : Context} {g : G I} (w : W g) (hg : g.Good) {p : g.D.P}
    (hp : p ∈ g.D.Ω) (hsp : w.SpacesAt p) (e : NodeEnd g p) (η : (w.f p).H)
    {y : PlaneCoord} (hy1 : 0 < y 1) :
    ((Atlas.Basic.modelWeightedAtlasData hg hp).tgtMap w η).1 (.inr (.inl e)) (endToDisc y) =
      (nodeTgtFrame g e.1.1 y).mulVec
        (fun l => g.neckForm p (w.form p η) e.1.1 e.1.2 y (1, l)) := by
  have hz_disk : endToDisc y ∈ disk 1 := by
    simp only [disk, Metric.mem_ball, dist_zero_right, norm_endToDisc]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  have hcyl_eq : g.c.cyl p e.1.1 e.1.2 y = nodeDiscMap hg hp e (endToDisc y) :=
    (nodeDiscMap_endToDisc hg hp e hy1).symm
  obtain ⟨hform, _, _, _, _, _⟩ := hsp.2.2.2.1 η
  obtain ⟨⟨h, hh⟩, _, hanti⟩ := hform (g.c.cyl p e.1.1 e.1.2 y)
  have hanti' : ∀ v : ℂ, h (Complex.I * v) =
      -I.J.ac.endo (g.u p (g.c.endPt p e.1.1 e.1.2 y)) (h v) := fun v => by
    have := hanti v; simpa [hh] using this
  have hopen_pos : IsOpen {z : PlaneCoord | (0 : ℝ) < z 1} :=
    isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous
  have hev : g.c.cyl p e.1.1 e.1.2 =ᶠ[𝓝 y] (nodeDiscMap hg hp e ∘ endToDisc) := by
    filter_upwards [hopen_pos.mem_nhds hy1] with z hz
    exact (nodeDiscMap_endToDisc hg hp e hz).symm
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
    rw [hcyl_eq]; exact (nodeDiscChart hg hp e).right_inv hz_disk
  have hv0_eq : modelTgtVec hg hp (.inr (.inl e)) (g.c.cyl p e.1.1 e.1.2 y) =
      g.deriv p (nodeDiscMap hg hp e) (endToDisc y) (planeDir 0) := by
    change g.deriv p (nodeDiscMap hg hp e) (nodeDiscChart hg hp e (g.c.cyl p e.1.1 e.1.2 y)) (planeDir 0) = _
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
    have h_lin : mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (nodeDiscMap hg hp e) (endToDisc y) (endToDisc y) =
        (endToDisc y 0) • g.deriv p (nodeDiscMap hg hp e) (endToDisc y) (planeDir 0) +
        (endToDisc y 1) • g.deriv p (nodeDiscMap hg hp e) (endToDisc y) (planeDir 1) := by
      let L := mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (nodeDiscMap hg hp e) (endToDisc y)
      exact (congrArg L hdecomp).trans (by rw [map_add, map_smul, map_smul]; rfl)
    rw [h_lin, nodeDiscMap_holo hg hp e hz_disk, ← hv0_eq]
    simp only [Complex.real_smul]
    have hptc : planeToC (endToDisc y) = (endToDisc y 0 : ℂ) + (endToDisc y 1 : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [planeToC]
    rw [hptc]
    change -((endToDisc y 0 : ℂ) * (modelTgtVec hg hp (.inr (.inl e)) (g.c.cyl p e.1.1 e.1.2 y) : ℂ) +
        (endToDisc y 1 : ℂ) * (Complex.I * (modelTgtVec hg hp (.inr (.inl e)) (g.c.cyl p e.1.1 e.1.2 y) : ℂ))) =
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
      neg_neg]; ring
  have hc_im : c.im = -(Real.exp (y 1) * Real.sin (2 * Real.pi * y 0)) := by
    simp only [c, Complex.neg_im, Complex.exp_im, Complex.neg_re, endExpArg_re, endExpArg_im,
      neg_neg]
  have hv_apply := complexEndo_antilinear I (g.u p (g.c.endPt p e.1.1 e.1.2 y)) h hanti' c
    (g.deriv p (g.c.cyl p e.1.1 e.1.2) y (planeDir 1))
  rw [← hv0_from_cyl] at hv_apply
  have htarget : (g.u p (g.c.endPt p e.1.1 e.1.2 y), g.node e.1.1) ∈ g.tube.target := by
    change (g.u p ((g.D.norm p).ν (g.c.cyl p e.1.1 e.1.2 y)), g.node e.1.1) ∈ g.tube.target
    rw [hcyl_eq]; exact (nodeDiscMap_tube_target hg hp e hz_disk).1
  have hpt_J : ∀ v : I.V,
      g.tube.pt (g.u p (g.c.endPt p e.1.1 e.1.2 y)) (g.node e.1.1)
        (I.J.ac.endo (g.u p (g.c.endPt p e.1.1 e.1.2 y)) v) =
      I.J.ac.endo (g.node e.1.1)
        (g.tube.pt (g.u p (g.c.endPt p e.1.1 e.1.2 y)) (g.node e.1.1) v) :=
    fun v => ((hg.2.2.2.1.2.2.2.2.2.2.2 _ _ htarget).2.2.2 v).2
  have hJ_frame : ∀ u : I.V,
      g.nodeFrame e.1.1 (I.J.ac.endo (g.node e.1.1) u) =
      (endJ g e.1.1).mulVec (g.nodeFrame e.1.1 u) := fun u => by
    unfold endJ; rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
    change (g.nodeFrame e.1.1) (I.J.ac.endo (g.node e.1.1) u) =
      (g.nodeFrame e.1.1) (I.J.ac.endo (g.node e.1.1) ((g.nodeFrame e.1.1).symm (g.nodeFrame e.1.1 u)))
    rw [LinearEquiv.symm_apply_apply]
  change modelTgtTriv hg hp (.inr (.inl e)) (nodeDiscMap hg hp e (endToDisc y))
      (w.form p η (nodeDiscMap hg hp e (endToDisc y))
        (modelTgtVec hg hp (.inr (.inl e)) (nodeDiscMap hg hp e (endToDisc y)))) =
    (nodeTgtFrame g e.1.1 y).mulVec
      (g.anchored p e.1.1 e.1.2 y (w.form p η (g.c.cyl p e.1.1 e.1.2 y)
        (g.deriv p (g.c.cyl p e.1.1 e.1.2) y (planeDir 1))))
  rw [← hcyl_eq, hh]
  change g.nodeFrame e.1.1
      (g.tube.pt (g.u p (g.c.endPt p e.1.1 e.1.2 y)) (g.node e.1.1)
        (h (modelTgtVec hg hp (.inr (.inl e)) (g.c.cyl p e.1.1 e.1.2 y)))) = _
  rw [hv_apply, complexEndo_apply, map_sub, map_smul, map_smul, map_sub, map_smul, map_smul,
    hpt_J, hJ_frame, hc_re, hc_im]
  unfold nodeTgtFrame
  rw [Matrix.smul_mulVec_assoc, Matrix.add_mulVec, Matrix.smul_mulVec_assoc, Matrix.smul_mulVec_assoc,
    Matrix.one_mulVec]
  simp only [mul_neg, neg_smul, smul_neg, sub_neg_eq_add, smul_add, smul_smul]
  rfl

lemma neckAnnulus_tgtMap_eq {I : Context} {g : G I} (w : W g) (hg : g.Good) {p : g.D.P}
    (hp : p ∈ g.D.Ω) (hsp : w.SpacesAt p) (j : {j : Fin g.D.N // p.1 j ≠ 0}) (η : (w.f p).H)
    {y : PlaneCoord} (hy0 : 0 < y 1) (hy1 : y 1 < 6 * length (p.1 j.1)) :
    ((Atlas.Basic.modelWeightedAtlasData hg hp).tgtMap w η).1 (.inr (.inr j)) (endToDisc y) =
      (nodeTgtFrame g j.1 y).mulVec
        (fun l => g.neckForm p (w.form p η) j.1 true y (1, l)) := by
  have hz_tgt : endToDisc y ∈ neckTarget g p j := by
    refine ⟨?_, ?_⟩
    · rw [norm_endToDisc]
      have ha_pos : 0 < ‖p.1 j.1‖ := norm_pos_iff.mpr j.2
      rw [length] at hy1
      calc ‖p.1 j.1‖ = Real.exp (Real.log ‖p.1 j.1‖) := (Real.exp_log ha_pos).symm
        _ < Real.exp (-y 1) := Real.exp_lt_exp.mpr (by linarith)
    · rw [norm_endToDisc]; exact Real.exp_lt_one_iff.mpr (by linarith)
  have hcyl_eq : g.c.cyl p j.1 true y = neckAnnulusMap g p j (endToDisc y) :=
    (neckAnnulusMap_endToDisc hg hp j hy0 hy1).symm
  obtain ⟨hform, _, _, _, _, _⟩ := hsp.2.2.2.1 η
  obtain ⟨⟨h, hh⟩, _, hanti⟩ := hform (g.c.cyl p j.1 true y)
  have hanti' : ∀ v : ℂ, h (Complex.I * v) =
      -I.J.ac.endo (g.u p (g.c.endPt p j.1 true y)) (h v) := fun v => by
    have := hanti v; simpa [hh] using this
  have hopen_band : IsOpen {z : PlaneCoord | (0 : ℝ) < z 1 ∧ z 1 < 6 * length (p.1 j.1)} :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).inter
      (isOpen_lt (EuclideanSpace.proj (1 : Fin 2)).continuous continuous_const)
  have hev : g.c.cyl p j.1 true =ᶠ[𝓝 y] (neckAnnulusMap g p j ∘ endToDisc) := by
    filter_upwards [hopen_band.mem_nhds ⟨hy0, hy1⟩] with z ⟨hz0, hz1⟩
    exact (neckAnnulusMap_endToDisc hg hp j hz0 hz1).symm
  have hmd1 : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (neckAnnulusMap g p j) (endToDisc y) :=
    ((neckAnnulusMap_contMDiffOn hg hp j).contMDiffAt
      ((isOpen_neckTarget g p j).mem_nhds hz_tgt)).mdifferentiableAt (by simp)
  have hmd2 : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord) endToDisc y :=
    (endToDisc_contDiff.contMDiff.mdifferentiable (by simp)) y
  have hmf_cyl : mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl p j.1 true) y =
      (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (neckAnnulusMap g p j) (endToDisc y)).comp
        (fderiv ℝ endToDisc y) := by
    rw [hev.mfderiv_eq, mfderiv_comp y hmd1 hmd2, mfderiv_eq_fderiv]
  have hchart_cyl : neckAnnulusChart hg hp j (g.c.cyl p j.1 true y) = endToDisc y := by
    rw [hcyl_eq]; exact (neckAnnulusChart hg hp j).right_inv hz_tgt
  have hv0_eq : modelTgtVec hg hp (.inr (.inr j)) (g.c.cyl p j.1 true y) =
      mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (neckAnnulusMap g p j) (endToDisc y) (planeDir 0) := by
    change g.deriv p (neckAnnulusMap g p j) (neckAnnulusChart hg hp j (g.c.cyl p j.1 true y)) (planeDir 0) = _
    rw [hchart_cyl]; rfl
  let L := mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (neckAnnulusMap g p j) (endToDisc y)
  have hdecomp : endToDisc y = (endToDisc y 0) • planeDir 0 + (endToDisc y 1) • planeDir 1 := by
    ext i; fin_cases i <;> simp [planeDir, EuclideanSpace.single_apply]
  have hd1 : g.deriv p (g.c.cyl p j.1 true) y (planeDir 1) =
      -(endToDisc y 0 • L (planeDir 0) + endToDisc y 1 • L (planeDir 1)) := by
    change mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl p j.1 true) y (planeDir 1) = _
    rw [hmf_cyl]
    change L (fderiv ℝ endToDisc y (planeDir 1)) = _
    rw [fderiv_endToDisc_planeDir_one, map_neg]
    exact congrArg Neg.neg ((congrArg L hdecomp).trans (by rw [map_add, map_smul, map_smul]))
  have hd0 : g.deriv p (g.c.cyl p j.1 true) y (planeDir 0) =
      (2 * Real.pi * endToDisc y 1) • L (planeDir 0) -
        (2 * Real.pi * endToDisc y 0) • L (planeDir 1) := by
    change mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl p j.1 true) y (planeDir 0) = _
    rw [hmf_cyl]
    change L (fderiv ℝ endToDisc y (planeDir 0)) = _
    rw [fderiv_endToDisc_planeDir_zero, map_sub, map_smul, map_smul]
  have hyw : y ∈ wide (p.1 j.1) := ⟨by linarith, Or.inr (by linarith)⟩
  let d0 : ℂ := g.deriv p (g.c.cyl p j.1 true) y (planeDir 0)
  let d1 : ℂ := g.deriv p (g.c.cyl p j.1 true) y (planeDir 1)
  let v0 : ℂ := L (planeDir 0)
  let v1 : ℂ := L (planeDir 1)
  have hcr : d0 = (2 * Real.pi) • (Complex.I * d1) :=
    ((hg.2.2.1.2 p hp).2.2 j.1).2.2.2 true |>.2 y hyw |>.2.2.2.1
  have hcr_c : d0 = (2 * Real.pi : ℂ) * (Complex.I * d1) := by
    simpa [Complex.real_smul] using hcr
  let c : ℂ := -Complex.exp (-endExpArg y)
  have hv0_from_cyl : modelTgtVec hg hp (.inr (.inr j)) (g.c.cyl p j.1 true y) =
      c * g.deriv p (g.c.cyl p j.1 true) y (planeDir 1) := by
    rw [hv0_eq]
    change v0 = c * d1
    have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 : ℝ) * Real.pi ≠ 0)
    have hcomb : (-(endToDisc y 0 : ℂ)) * d1 + ((endToDisc y 1 : ℂ) / (2 * Real.pi : ℂ)) * d0 =
        (((endToDisc y 0 : ℂ) ^ 2 + (endToDisc y 1 : ℂ) ^ 2)) * v0 := by
      have hd1' : d1 = -((endToDisc y 0 : ℂ) * v0 + (endToDisc y 1 : ℂ) * v1) := by
        simpa [d1, v0, v1, Complex.real_smul] using hd1
      have hd0' : d0 = (2 * (Real.pi : ℂ) * (endToDisc y 1 : ℂ)) * v0 -
          (2 * (Real.pi : ℂ) * (endToDisc y 0 : ℂ)) * v1 := by
        change g.deriv p (g.c.cyl p j.1 true) y (planeDir 0) = _
        rw [hd0]
        change ((2 * Real.pi * endToDisc y 1 : ℝ) • v0 - (2 * Real.pi * endToDisc y 0 : ℝ) • v1) = _
        simp only [Complex.real_smul]; push_cast; rfl
      rw [hd1', hd0']
      field_simp [hpi]
      ring
    have hnorm_sq : ((endToDisc y 0 : ℂ) ^ 2 + (endToDisc y 1 : ℂ) ^ 2) =
        (Real.exp (-2 * y 1) : ℂ) := by
      have hreal : (endToDisc y 0) ^ 2 + (endToDisc y 1) ^ 2 = Real.exp (-2 * y 1) := by
        have h1 : (endToDisc y 0) ^ 2 + (endToDisc y 1) ^ 2 = ‖endToDisc y‖ ^ 2 := by
          rw [← norm_planeToC, Complex.norm_eq_abs, Complex.sq_abs, Complex.normSq_apply]
          simp [planeToC, sq]
        rw [h1, norm_endToDisc, ← Real.exp_nat_mul]
        congr 1; ring
      rw [← hreal]; push_cast; rfl
    rw [hcr_c, hnorm_sq] at hcomb
    have hcomb2 : (-(endToDisc y 0 : ℂ) + (endToDisc y 1 : ℂ) * Complex.I) * d1 =
        (Real.exp (-2 * y 1) : ℂ) * v0 := by
      have hsimp : ((endToDisc y 1 : ℂ) / (2 * Real.pi : ℂ)) *
          ((2 * Real.pi : ℂ) * (Complex.I * d1)) = (endToDisc y 1 : ℂ) * Complex.I * d1 := by
        field_simp [hpi]; ring
      rw [hsimp] at hcomb
      linear_combination hcomb
    have he0 : endToDisc y 0 = Real.exp (-y 1) * Real.cos (2 * Real.pi * y 0) := by simp [endToDisc]
    have he1 : endToDisc y 1 = -(Real.exp (-y 1) * Real.sin (2 * Real.pi * y 0)) := by simp [endToDisc]
    have hc_eq : (Real.exp (2 * y 1) : ℂ) * (-(endToDisc y 0 : ℂ) + (endToDisc y 1 : ℂ) * Complex.I) = c := by
      apply Complex.ext
      · simp only [c, Complex.neg_re, Complex.exp_re, Complex.neg_im, endExpArg_re, endExpArg_im,
          neg_neg, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
          Complex.neg_re, Complex.mul_im, Complex.I_re, Complex.I_im, he0, he1,
          mul_zero, sub_zero, zero_mul, add_zero]
        rw [mul_neg, ← mul_assoc, ← Real.exp_add, show 2 * y 1 + -y 1 = y 1 by ring]
      · simp only [c, Complex.neg_im, Complex.exp_im, Complex.neg_re, endExpArg_re, endExpArg_im,
          neg_neg, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
          Complex.neg_im, Complex.mul_re, Complex.I_re, Complex.I_im, he0, he1,
          mul_zero, zero_mul, sub_zero, add_zero, zero_add, mul_one, neg_zero]
        rw [mul_neg, ← mul_assoc, ← Real.exp_add, show 2 * y 1 + -y 1 = y 1 by ring]
    have hexp_inv : (Real.exp (2 * y 1) : ℂ) * (Real.exp (-2 * y 1) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add, show 2 * y 1 + -2 * y 1 = 0 by ring, Real.exp_zero,
        Complex.ofReal_one]
    calc v0
        = (Real.exp (2 * y 1) : ℂ) * ((Real.exp (-2 * y 1) : ℂ) * v0) := by
          rw [← mul_assoc, hexp_inv, one_mul]
      _ = (Real.exp (2 * y 1) : ℂ) *
            ((-(endToDisc y 0 : ℂ) + (endToDisc y 1 : ℂ) * Complex.I) * d1) := by rw [hcomb2]
      _ = c * d1 := by rw [← mul_assoc, hc_eq]
  have hc_re : c.re = Real.exp (y 1) * (-Real.cos (2 * Real.pi * y 0)) := by
    simp only [c, Complex.neg_re, Complex.exp_re, Complex.neg_im, endExpArg_re, endExpArg_im,
      neg_neg]; ring
  have hc_im : c.im = -(Real.exp (y 1) * Real.sin (2 * Real.pi * y 0)) := by
    simp only [c, Complex.neg_im, Complex.exp_im, Complex.neg_re, endExpArg_re, endExpArg_im,
      neg_neg]
  have hv_apply := complexEndo_antilinear I (g.u p (g.c.endPt p j.1 true y)) h hanti' c
    (g.deriv p (g.c.cyl p j.1 true) y (planeDir 1))
  rw [← hv0_from_cyl] at hv_apply
  have htarget : (g.u p (g.c.endPt p j.1 true y), g.node j.1) ∈ g.tube.target := by
    change (g.u p ((g.D.norm p).ν (g.c.cyl p j.1 true y)), g.node j.1) ∈ g.tube.target
    rw [hcyl_eq]; exact (neckAnnulusMap_tube_target hg hp j hz_tgt).1
  have hpt_J : ∀ v : I.V,
      g.tube.pt (g.u p (g.c.endPt p j.1 true y)) (g.node j.1)
        (I.J.ac.endo (g.u p (g.c.endPt p j.1 true y)) v) =
      I.J.ac.endo (g.node j.1)
        (g.tube.pt (g.u p (g.c.endPt p j.1 true y)) (g.node j.1) v) :=
    fun v => ((hg.2.2.2.1.2.2.2.2.2.2.2 _ _ htarget).2.2.2 v).2
  have hJ_frame : ∀ u : I.V,
      g.nodeFrame j.1 (I.J.ac.endo (g.node j.1) u) =
      (endJ g j.1).mulVec (g.nodeFrame j.1 u) := fun u => by
    unfold endJ; rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
    change (g.nodeFrame j.1) (I.J.ac.endo (g.node j.1) u) =
      (g.nodeFrame j.1) (I.J.ac.endo (g.node j.1) ((g.nodeFrame j.1).symm (g.nodeFrame j.1 u)))
    rw [LinearEquiv.symm_apply_apply]
  change modelTgtTriv hg hp (.inr (.inr j)) (neckAnnulusMap g p j (endToDisc y))
      (w.form p η (neckAnnulusMap g p j (endToDisc y))
        (modelTgtVec hg hp (.inr (.inr j)) (neckAnnulusMap g p j (endToDisc y)))) =
    (nodeTgtFrame g j.1 y).mulVec
      (g.anchored p j.1 true y (w.form p η (g.c.cyl p j.1 true y)
        (g.deriv p (g.c.cyl p j.1 true) y (planeDir 1))))
  rw [← hcyl_eq, hh]
  change g.nodeFrame j.1
      (g.tube.pt (g.u p (g.c.endPt p j.1 true y)) (g.node j.1)
        (h (modelTgtVec hg hp (.inr (.inr j)) (g.c.cyl p j.1 true y)))) = _
  rw [hv_apply, complexEndo_apply, map_sub, map_smul, map_smul, map_sub, map_smul, map_smul,
    hpt_J, hJ_frame, hc_re, hc_im]
  unfold nodeTgtFrame
  rw [Matrix.smul_mulVec_assoc, Matrix.add_mulVec, Matrix.smul_mulVec_assoc, Matrix.smul_mulVec_assoc,
    Matrix.one_mulVec]
  simp only [mul_neg, neg_smul, smul_neg, sub_neg_eq_add, smul_add, smul_smul]
  rfl

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.TgtNorm.Upper
