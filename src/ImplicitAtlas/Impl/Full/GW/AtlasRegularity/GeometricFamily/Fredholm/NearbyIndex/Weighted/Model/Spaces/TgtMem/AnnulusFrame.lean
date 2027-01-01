import Mathlib
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.TgtMem.Compat

/-!
# Target-Frame Identities on Node Discs and Active Neck Annuli

Proves the cylindrical-to-disc target frame identities `nodeDiscMap_tgtFrame_eq` (for `0 < y 1`)
and `neckAnnulusMap_tgtFrame_eq` (for `0 < y 1 < 6 * length (p.1 j.1)`).
-/

noncomputable section
open scoped Manifold ContDiff Topology BigOperators ENNReal
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted.Model
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas.Basic
open Set Topology Filter

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.TgtMem

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

lemma fderiv_endToDisc_planeDir_zero (y : PlaneCoord) :
    fderiv ℝ endToDisc y (planeDir 0) =
      (2 * Real.pi) • ((endToDisc y 1) • planeDir 0 - (endToDisc y 0) • planeDir 1) := by
  rw [(hasFDerivAt_endToDisc y).fderiv]
  simp only [ContinuousLinearMap.comp_apply]
  apply planeToC.injective
  rw [ContinuousLinearEquiv.coe_coe, planeToC.apply_symm_apply, map_smul, map_sub,
    map_smul, map_smul, planeToC_planeDir_zero, planeToC_planeDir_one]
  change endExpArg (planeDir 0) * Complex.exp (endExpArg y) = _
  rw [← planeToC_endToDisc_eq_exp]
  have h0 : endExpArg (planeDir 0) = -(2 * Real.pi : ℂ) * Complex.I := by
    rw [endExpArg_apply]; simp [planeDir, EuclideanSpace.single_apply]
  rw [h0]
  apply Complex.ext <;> simp [planeToC, Complex.real_smul]

private lemma apply_tgtFrame_step3 {I : Context} {g : G I} (hg : g.Good)
    {p : g.D.P} {j : Fin g.D.N} {b : Bool} {y : PlaneCoord}
    (htarget : (g.u p (g.c.endPt p j b y), g.node j) ∈ g.tube.target)
    {v₀ : ℂ} (hv0 : v₀ = (-Complex.exp (-endExpArg y)) * g.deriv p (g.c.cyl p j b) y (planeDir 1))
    (h : ℂ →ₗ[ℝ] I.V)
    (hanti : ∀ v : ℂ, h (Complex.I * v) = -I.J.ac.endo (g.u p (g.c.endPt p j b y)) (h v)) :
    g.nodeFrame j (g.tube.pt (g.u p (g.c.endPt p j b y)) (g.node j) (h v₀)) =
      (nodeTgtFrame g j y).mulVec
        (g.anchored p j b y (h (g.deriv p (g.c.cyl p j b) y (planeDir 1)))) := by
  let c : ℂ := -Complex.exp (-endExpArg y)
  have hc_re : c.re = Real.exp (y 1) * (-Real.cos (2 * Real.pi * y 0)) := by
    simp only [c, Complex.neg_re, Complex.exp_re, Complex.neg_im, endExpArg_re, endExpArg_im,
      neg_neg]; ring
  have hc_im : c.im = -(Real.exp (y 1) * Real.sin (2 * Real.pi * y 0)) := by
    simp only [c, Complex.neg_im, Complex.exp_im, Complex.neg_re, endExpArg_re, endExpArg_im,
      neg_neg]
  have hv_apply := complexEndo_antilinear I (g.u p (g.c.endPt p j b y)) h hanti c
    (g.deriv p (g.c.cyl p j b) y (planeDir 1))
  rw [← hv0] at hv_apply
  have hpt_J : ∀ v : I.V,
      g.tube.pt (g.u p (g.c.endPt p j b y)) (g.node j)
        (I.J.ac.endo (g.u p (g.c.endPt p j b y)) v) =
      I.J.ac.endo (g.node j)
        (g.tube.pt (g.u p (g.c.endPt p j b y)) (g.node j) v) :=
    fun v => ((hg.2.2.2.1.2.2.2.2.2.2.2 _ _ htarget).2.2.2 v).2
  have hJ_frame : ∀ u : I.V,
      g.nodeFrame j (I.J.ac.endo (g.node j) u) =
      (endJ g j).mulVec (g.nodeFrame j u) := by
    intro u; unfold endJ
    rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
    change (g.nodeFrame j) (I.J.ac.endo (g.node j) u) =
      (g.nodeFrame j) (I.J.ac.endo (g.node j) ((g.nodeFrame j).symm (g.nodeFrame j u)))
    rw [LinearEquiv.symm_apply_apply]
  rw [hv_apply, complexEndo_apply, map_sub, map_smul, map_smul, map_sub, map_smul, map_smul,
    hpt_J, hJ_frame, hc_re, hc_im]
  unfold nodeTgtFrame
  rw [Matrix.smul_mulVec_assoc, Matrix.add_mulVec, Matrix.smul_mulVec_assoc, Matrix.smul_mulVec_assoc,
    Matrix.one_mulVec]
  simp only [mul_neg, neg_smul, smul_neg, sub_neg_eq_add, smul_add, smul_smul]; rfl

lemma nodeDiscMap_tgtFrame_eq {I : Context} {g : G I} (w : W g) (hg : g.Good)
    {p : g.D.P} (hp : p ∈ g.D.Ω) (η : (w.f p).H)
    (htgt : g.TargetSq p (w.form p η) (‖η‖ ^ 2)) (e : NodeEnd g p)
    {y : PlaneCoord} (hy1 : 0 < y 1) :
    ((modelWeightedAtlasData hg hp).tgtMap w η).1 (.inr (.inl e)) (endToDisc y) =
      (nodeTgtFrame g e.1.1 y).mulVec
        (fun m => g.neckForm p (w.form p η) e.1.1 e.1.2 y (1, m)) := by
  have hz_disk : endToDisc y ∈ disk 1 := by
    simp only [disk, Metric.mem_ball, dist_zero_right, norm_endToDisc]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  have hcyl_eq : g.c.cyl p e.1.1 e.1.2 y = nodeDiscMap hg hp e (endToDisc y) :=
    (nodeDiscMap_endToDisc hg hp e hy1).symm
  have hopen_pos : IsOpen {w : PlaneCoord | (0 : ℝ) < w 1} :=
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
  have hc_mul : (-Complex.exp (-endExpArg y)) * (-planeToC (endToDisc y)) = 1 := by
    rw [planeToC_endToDisc_eq_exp, neg_mul_neg, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hv0_from_cyl : modelTgtVec hg hp (.inr (.inl e)) (g.c.cyl p e.1.1 e.1.2 y) =
      (-Complex.exp (-endExpArg y)) * g.deriv p (g.c.cyl p e.1.1 e.1.2) y (planeDir 1) := by
    rw [hderiv_rel, ← mul_assoc, hc_mul, one_mul]
  have htarget : (g.u p (g.c.endPt p e.1.1 e.1.2 y), g.node e.1.1) ∈ g.tube.target := by
    change (g.u p ((g.D.norm p).ν (g.c.cyl p e.1.1 e.1.2 y)), g.node e.1.1) ∈ g.tube.target
    rw [hcyl_eq]; exact (nodeDiscMap_tube_target hg hp e hz_disk).1
  obtain ⟨⟨l, hl⟩, _, hanti⟩ := htgt.1 (g.c.cyl p e.1.1 e.1.2 y)
  have hanti_l : ∀ v : ℂ,
      l (Complex.I * v) = -I.J.ac.endo (g.u p (g.c.endPt p e.1.1 e.1.2 y)) (l v) := by
    intro v; simpa [hl] using hanti v
  change g.nodeFrame e.1.1
      (g.tube.pt (g.u p ((g.D.norm p).ν (nodeDiscMap hg hp e (endToDisc y)))) (g.node e.1.1)
        (w.form p η (nodeDiscMap hg hp e (endToDisc y))
          (modelTgtVec hg hp (.inr (.inl e)) (nodeDiscMap hg hp e (endToDisc y))))) = _
  rw [← hcyl_eq, hl]
  simpa [G.neckForm, hl] using apply_tgtFrame_step3 hg htarget hv0_from_cyl l hanti_l

lemma neckAnnulusMap_tgtFrame_eq {I : Context} {g : G I} (w : W g) (hg : g.Good)
    {p : g.D.P} (hp : p ∈ g.D.Ω) (η : (w.f p).H)
    (htgt : g.TargetSq p (w.form p η) (‖η‖ ^ 2)) (j : {j : Fin g.D.N // p.1 j ≠ 0})
    {y : PlaneCoord} (hy1 : 0 < y 1) (hy2 : y 1 < 6 * length (p.1 j.1)) :
    ((modelWeightedAtlasData hg hp).tgtMap w η).1 (.inr (.inr j)) (endToDisc y) =
      (nodeTgtFrame g j.1 y).mulVec
        (fun m => g.neckForm p (w.form p η) j.1 true y (1, m)) := by
  have ha_pos : 0 < ‖p.1 j.1‖ := norm_pos_iff.mpr j.2
  have hz_tgt : endToDisc y ∈ neckTarget g p j := by
    refine ⟨?_, ?_⟩
    · rw [norm_endToDisc]
      have hlog : Real.log ‖p.1 j.1‖ = -(6 * length (p.1 j.1)) := by unfold length; ring
      rw [← Real.exp_log ha_pos, hlog]; exact Real.exp_lt_exp.mpr (by linarith)
    · rw [norm_endToDisc]; exact Real.exp_lt_one_iff.mpr (by linarith)
  have hcyl_eq : g.c.cyl p j.1 true y = neckAnnulusMap g p j (endToDisc y) :=
    (neckAnnulusMap_endToDisc hg hp j hy1 hy2).symm
  have hopen_band : IsOpen {z : PlaneCoord | (0 : ℝ) < z 1 ∧ z 1 < 6 * length (p.1 j.1)} :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).inter
      (isOpen_lt (EuclideanSpace.proj (1 : Fin 2)).continuous continuous_const)
  have hev : g.c.cyl p j.1 true =ᶠ[𝓝 y] (neckAnnulusMap g p j ∘ endToDisc) := by
    filter_upwards [hopen_band.mem_nhds ⟨hy1, hy2⟩] with z hz
    exact (neckAnnulusMap_endToDisc hg hp j hz.1 hz.2).symm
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
  let L : PlaneCoord →L[ℝ] ℂ := mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (neckAnnulusMap g p j) (endToDisc y)
  have hv0_eq : modelTgtVec hg hp (.inr (.inr j)) (g.c.cyl p j.1 true y) = L (planeDir 0) := by
    change g.deriv p (neckAnnulusMap g p j) (neckAnnulusChart hg hp j (g.c.cyl p j.1 true y)) (planeDir 0) = _
    rw [hchart_cyl]; rfl
  let a : ℝ := endToDisc y 0
  let b : ℝ := endToDisc y 1
  let d₁ : ℂ := g.deriv p (g.c.cyl p j.1 true) y (planeDir 1)
  have hdecomp : endToDisc y = a • planeDir 0 + b • planeDir 1 := by
    ext i; fin_cases i <;> simp [a, b, planeDir, EuclideanSpace.single_apply]
  have heq1 : (a : ℂ) * L (planeDir 0) + (b : ℂ) * L (planeDir 1) = -d₁ := by
    have hd1 : d₁ = -(L (endToDisc y)) := by
      change mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl p j.1 true) y (planeDir 1) = _
      rw [hmf_cyl]; change L (fderiv ℝ endToDisc y (planeDir 1)) = _
      rw [fderiv_endToDisc_planeDir_one, map_neg]
    have hL : L (endToDisc y) = (a : ℂ) * L (planeDir 0) + (b : ℂ) * L (planeDir 1) := by
      rw [hdecomp, map_add, map_smul, map_smul]; simp [Complex.real_smul]
    rw [hd1, hL, neg_neg]
  have hnode := hg.2.2.1.2 p hp
  have hy_wide : y ∈ wide (p.1 j.1) := ⟨by linarith, Or.inr (by linarith)⟩
  have hcr : g.deriv p (g.c.cyl p j.1 true) y (planeDir 0) = (2 * Real.pi) • (Complex.I * d₁) :=
    ((hnode.2.2 j.1).2.2.2 true).2 y hy_wide |>.2.2.2.1
  have heq2 : (b : ℂ) * L (planeDir 0) - (a : ℂ) * L (planeDir 1) = Complex.I * d₁ := by
    have hd0 : g.deriv p (g.c.cyl p j.1 true) y (planeDir 0) =
        (2 * Real.pi) • (b • L (planeDir 0) - a • L (planeDir 1)) := by
      change mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl p j.1 true) y (planeDir 0) = _
      rw [hmf_cyl]; change L (fderiv ℝ endToDisc y (planeDir 0)) = _
      rw [fderiv_endToDisc_planeDir_zero, map_smul, map_sub, map_smul, map_smul]
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hsmul : (2 * Real.pi) • (b • L (planeDir 0) - a • L (planeDir 1)) =
        (2 * Real.pi) • (Complex.I * d₁) := hd0.symm.trans hcr
    simpa [Complex.real_smul] using smul_right_injective ℂ h2pi hsmul
  have hv0_from_cyl : modelTgtVec hg hp (.inr (.inr j)) (g.c.cyl p j.1 true y) =
      (-Complex.exp (-endExpArg y)) * d₁ := by
    rw [hv0_eq]
    have hnorm2 : a ^ 2 + b ^ 2 = Real.exp (-2 * y 1) := by
      have hn : ‖endToDisc y‖ ^ 2 = Real.exp (-2 * y 1) := by
        rw [norm_endToDisc, sq, ← Real.exp_add]; congr 1; ring
      have hsq : ‖endToDisc y‖ ^ 2 = a ^ 2 + b ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
          Fin.sum_univ_two]
        simp [a, b, Real.norm_eq_abs]
      linarith
    have hcomb : ((Real.exp (-2 * y 1) : ℝ) : ℂ) * L (planeDir 0) =
        ((-(a : ℂ) + (b : ℂ) * Complex.I)) * d₁ := by
      rw [← hnorm2]; push_cast
      linear_combination (a : ℂ) * heq1 + (b : ℂ) * heq2
    have hrhs : (-(a : ℂ) + (b : ℂ) * Complex.I) =
        ((Real.exp (-2 * y 1) : ℝ) : ℂ) * (-Complex.exp (-endExpArg y)) := by
      have ha_eq : a = Real.exp (-y 1) * Real.cos (2 * Real.pi * y 0) := by
        have := congrArg Complex.re (planeToC_endToDisc_eq_exp y)
        simpa [a, planeToC, Complex.exp_re, endExpArg_re, endExpArg_im, Real.cos_neg] using this
      have hb_eq : b = -(Real.exp (-y 1) * Real.sin (2 * Real.pi * y 0)) := by
        have := congrArg Complex.im (planeToC_endToDisc_eq_exp y)
        simpa [b, planeToC, Complex.exp_im, endExpArg_re, endExpArg_im, Real.sin_neg] using this
      have hexp : Real.exp (-2 * y 1) * Real.exp (y 1) = Real.exp (-y 1) := by
        rw [← Real.exp_add]; congr 1; ring
      apply Complex.ext
      · simp only [Complex.add_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.mul_re,
          Complex.I_re, Complex.ofReal_im, Complex.I_im, Complex.exp_re, endExpArg_re,
          endExpArg_im, neg_neg, ha_eq, mul_zero, zero_mul, sub_zero, add_zero]
        rw [← hexp]; ring
      · simp only [Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_im, Complex.mul_im,
          Complex.I_re, Complex.ofReal_re, Complex.I_im, Complex.exp_im, endExpArg_re,
          endExpArg_im, neg_neg, hb_eq, mul_zero, zero_mul, mul_one, neg_zero, zero_add, add_zero]
        rw [← hexp]; ring
    rw [hrhs, mul_assoc] at hcomb
    exact mul_left_cancel₀ (by exact_mod_cast (Real.exp_pos _).ne') hcomb
  have htarget : (g.u p (g.c.endPt p j.1 true y), g.node j.1) ∈ g.tube.target := by
    change (g.u p ((g.D.norm p).ν (g.c.cyl p j.1 true y)), g.node j.1) ∈ g.tube.target
    rw [hcyl_eq]; exact (neckAnnulusMap_tube_target hg hp j hz_tgt).1
  obtain ⟨⟨l, hl⟩, _, hanti⟩ := htgt.1 (g.c.cyl p j.1 true y)
  have hanti_l : ∀ v : ℂ,
      l (Complex.I * v) = -I.J.ac.endo (g.u p (g.c.endPt p j.1 true y)) (l v) := by
    intro v; simpa [hl] using hanti v
  change g.nodeFrame j.1
      (g.tube.pt (g.u p ((g.D.norm p).ν (neckAnnulusMap g p j (endToDisc y)))) (g.node j.1)
        (w.form p η (neckAnnulusMap g p j (endToDisc y))
          (modelTgtVec hg hp (.inr (.inr j)) (neckAnnulusMap g p j (endToDisc y))))) = _
  rw [← hcyl_eq, hl]
  simpa [G.neckForm, hl] using apply_tgtFrame_step3 hg htarget hv0_from_cyl l hanti_l

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.TgtMem
