import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Operator.Ends.Operator

/-! Gluing of the end operator with the operator of the node disk along the collar.

On the collar the end operator is the disk operator written in the cylinder coordinate
`x = e^{-s} e^{-2πit}` and in the constant target frame of the node.

Pardon, arXiv:1309.2370v6, §B.7 and Appendix C.4 (cylindrical ends). -/

noncomputable section
namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Operator.Ends

open scoped Manifold ContDiff Topology Matrix
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted.Model
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted.Model.OperatorParts
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas.Basic
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Pointwise
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Angular
open Set Metric Filter

set_option maxHeartbeats 1000000

variable {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)

/-- On the end the operator of the node disk is the operator of the end, transported by the
cylinder coordinate and the target frame. -/
lemma endOp_applySmooth (es : g.D.S.E) (pts : Fin I.r → g.D.C p)
    (hx : ∀ i, (pts i).val ∈ g.D.reg)
    (op : ModelChart g p → ChartFirstOrder (G.UnitFrame (I := I)))
    (hreal : Realizes (modelWeightedAtlasData hg hp) es pts hx op)
    (e : NodeEnd g p) (sc se : PlaneCoord → G.UnitFrame (I := I) → ℝ)
    {y : PlaneCoord} (hy : 1 < y 1) (hse : se =ᶠ[𝓝 y] sc ∘ endToDisc)
    (hsc : DifferentiableAt ℝ sc (endToDisc y)) :
    (op (Sum.inr (Sum.inl e))).applySmooth sc (endToDisc y) =
      (nodeTgtFrame g e.1.1 y).mulVec ((endOp op e).applySmooth se y) := by
  have hy0 : 0 < y 1 := by linarith
  have hx1 : endToDisc y ∈ disk 1 := by
    simp only [disk, Metric.mem_ball, dist_zero_right, norm_endToDisc]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  have hreg : ((g.D.norm p).ν (nodeDiscMap hg hp e (endToDisc y))).val ∈ g.D.reg := by
    rw [nodeDiscMap_endToDisc hg hp e hy0]
    exact modelEndGeom_end_strip_cover hg hp e hy
  have hsym : ∀ (d : Fin 2) (c : G.UnitFrame (I := I) → ℝ),
      ((op (Sum.inr (Sum.inl e))).A (endToDisc y) d).mulVec c =
        (1 / 2 : ℝ) • (if d = 0 then c else (endJ g e.1.1).mulVec c) :=
    fun d c => node_symbol hg hp e es pts hx op hreal hx1 hreg d c
  have hfd : ∀ d : Fin 2, fderiv ℝ se y (planeDir d) =
      fderiv ℝ sc (endToDisc y) (fderiv ℝ endToDisc y (planeDir d)) := fun d => by
    rw [hse.fderiv_eq, fderiv_comp y hsc
      ((endToDisc_contDiff.differentiable (by exact_mod_cast le_top)) y)]
    rfl
  have hptc : ∀ v : PlaneCoord, planeToC v = (v 0 : ℂ) + (v 1 : ℂ) * Complex.I := fun v => by
    apply Complex.ext <;> simp [planeToC]
  have h0 : fderiv ℝ endToDisc y (planeDir 0) =
      (2 * Real.pi * endToDisc y 1) • planeDir 0 +
        (-(2 * Real.pi * endToDisc y 0)) • planeDir 1 := by
    rw [(hasFDerivAt_endToDisc y).fderiv]
    simp only [ContinuousLinearMap.comp_apply]
    apply planeToC.injective
    rw [ContinuousLinearEquiv.coe_coe, planeToC.apply_symm_apply]
    change endExpArg (planeDir 0) * Complex.exp (endExpArg y) = _
    have h1 : endExpArg (planeDir 0) = -(2 * (Real.pi : ℂ) * Complex.I) := by
      rw [endExpArg_apply]
      simp [planeDir, EuclideanSpace.single_apply]
    have hp0 : planeToC (planeDir 0) = 1 := by
      rw [hptc]; simp [planeDir, EuclideanSpace.single_apply]
    have hp1 : planeToC (planeDir 1) = Complex.I := by
      rw [hptc]; simp [planeDir, EuclideanSpace.single_apply]
    rw [h1, ← planeToC_endToDisc_eq_exp, map_add, map_smul, map_smul, hp0, hp1,
      hptc (endToDisc y)]
    simp only [Complex.real_smul]
    push_cast
    linear_combination (-(2 * (Real.pi : ℂ) * (endToDisc y 1 : ℂ))) * Complex.I_mul_I
  have h1 : fderiv ℝ endToDisc y (planeDir 1) =
      (-(endToDisc y 0)) • planeDir 0 + (-(endToDisc y 1)) • planeDir 1 := by
    rw [fderiv_endToDisc_planeDir_one]
    ext i
    fin_cases i <;> simp [planeDir, EuclideanSpace.single_apply]
  have hmain : (endOp op e).applySmooth se y =
      (nodeTgtFrameInv g e.1.1 y).mulVec
        ((op (Sum.inr (Sum.inl e))).applySmooth sc (endToDisc y)) := by
    have hA0 : (endOp op e).A y 0 = ((1 / 2 : ℝ) * (2 * Real.pi)⁻¹) • endJ g e.1.1 := rfl
    have hA1 : (endOp op e).A y 1 = (1 / 2 : ℝ) • 1 := rfl
    have hB : (endOp op e).B y =
        nodeTgtFrameInv g e.1.1 y * (op (Sum.inr (Sum.inl e))).B (endToDisc y) := rfl
    have hse0 : se y = sc (endToDisc y) := hse.self_of_nhds
    unfold ChartFirstOrder.applySmooth ChartFirstOrder.onJet
    dsimp only
    rw [Matrix.mulVec_add, Fin.sum_univ_two, Fin.sum_univ_two, hA0, hA1, hB, hsym, hsym,
      if_pos rfl, if_neg (by decide : (1 : Fin 2) ≠ 0), hfd, hfd, h0, h1, hse0,
      Matrix.mulVec_mulVec]
    congr 1
    rw [map_add, map_add, map_smul, map_smul, map_smul, map_smul]
    generalize fderiv ℝ sc (endToDisc y) (planeDir 0) = P
    generalize fderiv ℝ sc (endToDisc y) (planeDir 1) = Q
    have hJJ : (endJ g e.1.1).mulVec ((endJ g e.1.1).mulVec Q) = -Q := by
      rw [Matrix.mulVec_mulVec, endJ_sq, Matrix.neg_mulVec, Matrix.one_mulVec]
    have hc0 : endToDisc y 0 = Real.exp (-y 1) * Real.cos (2 * Real.pi * y 0) := by
      simp [endToDisc]
    have hc1 : endToDisc y 1 = -(Real.exp (-y 1) * Real.sin (2 * Real.pi * y 0)) := by
      simp [endToDisc]
    rw [hc0, hc1]
    simp only [nodeTgtFrameInv, Matrix.smul_mulVec_assoc, Matrix.sub_mulVec, Matrix.mulVec_add,
      Matrix.mulVec_smul, Matrix.one_mulVec, smul_add, smul_sub, smul_smul, hJJ, smul_neg]
    match_scalars <;> field_simp <;> ring
  rw [hmain, Matrix.mulVec_mulVec, nodeTgtFrame_mul_inv, Matrix.one_mulVec]

/-- The annulus around the excised disc of a bubble end lies in the punctured part of its chart. -/
lemma annulus_subset_punctured
    (op : ModelChart g p → ChartFirstOrder (G.UnitFrame (I := I))) (e : NodeEnd g p) :
    {z : PlaneCoord | Real.exp (-2) < ‖z‖ ∧ ‖z‖ < Real.exp (-1)} ⊆
      ((modelWeightedAtlasData hg hp).toData op (endOp op) endLimit (fun e => endJ g e.1.1)
        (fun e => angOp (endJLin e))).puncturedTarget (Sum.inr (Sum.inl e) : ModelChart g p) := by
  intro z hz
  have hz1 : z ∈ disk 1 := by
    simp only [disk, Metric.mem_ball, dist_zero_right]
    exact hz.2.trans (Real.exp_lt_one_iff.mpr (by norm_num))
  refine ⟨hz1, fun hmem => ?_⟩
  obtain ⟨e', z', hz', heq⟩ : ∃ e' : NodeEnd g p, ∃ z' ∈ (modelEndGeom hg hp e').excised,
      ((modelChartSystem hg hp).chart (modelEndGeom hg hp e').chartIdx).symm z' =
        ((modelChartSystem hg hp).chart (modelEndGeom hg hp e).chartIdx).symm z := by
    obtain ⟨e', h⟩ := Set.mem_iUnion.mp hmem
    obtain ⟨z', hz', heq⟩ := h
    exact ⟨e', z', hz', heq⟩
  have hnorm' : ‖z'‖ ≤ Real.exp (-2) := by
    simpa [modelEndGeom, Metric.mem_closedBall, dist_zero_right] using hz'
  by_cases he : e' = e
  · subst he
    have hz'1 : z' ∈ ((modelChartSystem hg hp).chart (modelEndGeom hg hp e').chartIdx).target :=
      (modelEndGeom hg hp e').excised_sub hz'
    have hzt : z ∈ ((modelChartSystem hg hp).chart (modelEndGeom hg hp e').chartIdx).target := hz1
    have hzz : z' = z := by
      have h1 := ((modelChartSystem hg hp).chart (modelEndGeom hg hp e').chartIdx).right_inv hz'1
      have h2 := ((modelChartSystem hg hp).chart (modelEndGeom hg hp e').chartIdx).right_inv hzt
      rw [heq] at h1
      exact h1.symm.trans h2
    rw [hzz] at hnorm'
    exact absurd hz.1 (not_lt.mpr hnorm')
  · have hz0 : planeToC z ≠ 0 := by
      intro h0
      have : ‖z‖ = 0 := by rw [← norm_planeToC, h0, norm_zero]
      linarith [Real.exp_pos (-2 : ℝ), hz.1]
    obtain ⟨w, _, _, hw1, hdisc⟩ := exists_endToDisc_eq hz0
    have hzpos : 0 < ‖z‖ := (Real.exp_pos _).trans hz.1
    have h2 : -2 < Real.log ‖z‖ := (Real.lt_log_iff_exp_lt hzpos).mpr hz.1
    have h1 : Real.log ‖z‖ < -1 := (Real.log_lt_iff_lt_exp hzpos).mpr hz.2
    have hw : w ∈ (modelEndGeom hg hp e).collar := by
      show 0 < w 1 - 1 ∧ w 1 - 1 < 1
      rw [hw1, norm_planeToC]
      constructor <;> linarith
    have hwz : (modelEndGeom hg hp e).change w = z := planeToC.injective hdisc
    have hdis := modelEndGeom_ends_disjoint hg hp (Ne.symm he)
    have hm1 : ((modelChartSystem hg hp).chart (modelEndGeom hg hp e).chartIdx).symm z ∈
        ((modelEndGeom hg hp e).toCylindricalEnd (dummyOp _) (dummyLimit _)
          (dummySpectral _)).filledDiscSurf := ⟨z, Or.inr ⟨w, hw, hwz⟩, rfl⟩
    have hm2 : ((modelChartSystem hg hp).chart (modelEndGeom hg hp e).chartIdx).symm z ∈
        ((modelEndGeom hg hp e').toCylindricalEnd (dummyOp _) (dummyLimit _)
          (dummySpectral _)).filledDiscSurf := ⟨z', Or.inl hz', heq⟩
    exact Set.disjoint_left.mp hdis hm1 hm2

/-- The end operators glue to the operators of the node disks. -/
lemma endOp_glue (es : g.D.S.E) (pts : Fin I.r → g.D.C p) (hx : ∀ i, (pts i).val ∈ g.D.reg)
    (op : ModelChart g p → ChartFirstOrder (G.UnitFrame (I := I)))
    (hreal : Realizes (modelWeightedAtlasData hg hp) es pts hx op) :
    ((modelWeightedAtlasData hg hp).toData op (endOp op) endLimit (fun e => endJ g e.1.1)
      (fun e => angOp (endJLin e))).EndOperatorsGlue := by
  intro e sc se hsc _ hcompat y hy
  have h : 0 < y 1 - 1 ∧ y 1 - 1 < 1 := hy
  have hcollar : (EndDirection.positive.region 1).collarStrip 1 ∈ 𝓝 y :=
    ((EndDirection.positive.region 1).isOpen_collarStrip 1).mem_nhds hy
  have hse : se =ᶠ[𝓝 y] sc ∘ endToDisc := by
    filter_upwards [hcollar] with w hw
    have h' : sc (endToDisc w) =
        (1 : Matrix (G.UnitFrame (I := I)) (G.UnitFrame (I := I)) ℝ).mulVec (se w) :=
      hcompat w hw
    rw [Matrix.one_mulVec] at h'
    exact h'.symm
  have hW : IsOpen {z : PlaneCoord | Real.exp (-2) < ‖z‖ ∧ ‖z‖ < Real.exp (-1)} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hxW : endToDisc y ∈ {z : PlaneCoord | Real.exp (-2) < ‖z‖ ∧ ‖z‖ < Real.exp (-1)} := by
    show Real.exp (-2) < ‖endToDisc y‖ ∧ ‖endToDisc y‖ < Real.exp (-1)
    rw [norm_endToDisc]
    exact ⟨Real.exp_lt_exp.mpr (by linarith [h.2]), Real.exp_lt_exp.mpr (by linarith [h.1])⟩
  have hdiff : DifferentiableAt ℝ sc (endToDisc y) :=
    (((hsc 1).mono (annulus_subset_punctured hg hp op e)).contDiffAt
      (hW.mem_nhds hxW)).differentiableAt (by simp)
  exact endOp_applySmooth hg hp es pts hx op hreal e sc se (by linarith [h.1]) hse hdiff

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Operator.Ends
