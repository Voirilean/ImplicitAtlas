import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge.Ends

/-!
# One component: tuples and sections along the cylinder

Pardon, arXiv:1309.2370v6, C.4.  A punctured Sobolev section with weighted end remainders is the
same thing as a locally Sobolev section along the cylinder with weighted tails.  The only points of
the core which are not interior to the chart data come from the start of an end; there the collar
gluing transports the regularity of the other side.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge

open MeasureTheory Set Filter ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
open scoped ENNReal Topology ContDiff Manifold Matrix

variable {X : FloerCylinderInput} {ι : Type} [Fintype ι] [DecidableEq ι]
  {D : CylindricalEllipticData ι} {dict : FloerEL04Dictionary X D}
  (fr : BridgeFrames dict) {k : ℕ} {δb δm : ℝ}

/-- Multiplication by a smooth function on a relatively compact open set. -/
theorem sob_smul_smooth {U W : Set PlaneCoord} (hU : IsOpen U) (hW : IsOpen W)
    (hWU : IsChartRelCompact W U) {a : PlaneCoord → ℝ} (ha : ∀ r : ℕ, ContDiffOn ℝ r a U) {m : ℕ}
    {f : PlaneCoord → ℝ} (hf : IsChartSobolev W m 2 f) :
    IsChartSobolev W m 2 (fun y => a y * f y) :=
  sob_clm hU hW hWU (fun y => a y • ContinuousLinearMap.id ℝ (Unit → ℝ))
    (fun r => (ha r).smul contDiffOn_const) (f := fun y (_ : Unit) => f y) (fun _ => hf) ()

theorem isUnit_mulVecCLM {M : Matrix ι ι ℝ} (h : IsUnit M) : IsUnit (mulVecCLM M) := by
  obtain ⟨u, rfl⟩ := h
  refine ⟨⟨mulVecCLM u.val, mulVecCLM u.inv, ?_, ?_⟩, rfl⟩
  · refine ContinuousLinearMap.ext fun v => ?_
    show (u.val) *ᵥ ((u.inv) *ᵥ v) = v
    rw [Matrix.mulVec_mulVec, u.val_inv, Matrix.one_mulVec]
  · refine ContinuousLinearMap.ext fun v => ?_
    show (u.inv) *ᵥ ((u.val) *ᵥ v) = v
    rw [Matrix.mulVec_mulVec, u.inv_val, Matrix.one_mulVec]

/-- The collar frames of an admissible end are invertible on the extended collar. -/
theorem isUnit_M (hA : D.Admissible k δb δm) (b : Bool) :
    ∃ w ε : ℝ, 0 < w ∧ 0 < ε ∧
      (endD dict b).collar = (reg dict b).collarStrip w ∧
      (∀ y ∈ (reg dict b).extCollarStrip w ε,
        (endD dict b).change y ∈ (D.S.chart (endD dict b).chartIdx).target) ∧
      ContDiffOn ℝ ∞ (endD dict b).change ((reg dict b).extCollarStrip w ε) ∧
      (∀ y ∈ (reg dict b).extCollarStrip w ε,
        Function.Bijective (fderiv ℝ (endD dict b).change y)) ∧
      (∀ y ∈ (reg dict b).extCollarStrip w ε,
        (endD dict b).change y ∈ (endD dict b).excised ↔ w ≤ (reg dict b).distance y) ∧
      frontier (endD dict b).excised ⊆ (endD dict b).change '' (reg dict b).levelSet w ∧
      (∀ r : ℕ, ContDiffOn ℝ r
        (fun y i j => fr.M b y i j) ((reg dict b).extCollarStrip w ε)) ∧
      ∀ y ∈ (reg dict b).extCollarStrip w ε, IsUnit (fr.M b y) := by
  obtain ⟨w, ε, hw, hε, -, hcol, hmem, hsm, hbij, -, hs, ht, hus, hut, -, -, hsep, hfr⟩ :=
    (hA.ends (dict.endIdx b)).collar_gluing
  refine ⟨w, ε, hw, hε, hcol, hmem, contDiffOn_infty.2 hsm, hbij, hsep, hfr, fun r => ?_,
    fun y hy => ?_⟩
  · rcases fr.M_eq b with h | h
    · rw [h]
      exact hs r
    · rw [h]
      exact ht r
  · rcases fr.M_eq b with h | h
    · rw [h]
      exact hus y hy
    · rw [h]
      exact hut y hy

/-! ### The start of an end -/

/-- The excised closed disc lies in the interior of the filled disc. -/
theorem excised_subset_interior (hA : D.Admissible k δb δm) (b : Bool) :
    (endD dict b).excised ⊆ interior (endD dict b).filledDisc := by
  intro q hq
  by_cases hqi : q ∈ interior (endD dict b).excised
  · exact interior_mono subset_union_left hqi
  obtain ⟨w, ε, hw, hε, -, hcol, -, hsm, hbij, -, -, -, -, -, -, -, hsep, hfr⟩ :=
    (hA.ends (dict.endIdx b)).collar_gluing
  have hq' : q ∈ frontier (endD dict b).excised := ⟨subset_closure hq, hqi⟩
  obtain ⟨y1, hy1, hy1q⟩ := hfr hq'
  set U := (reg dict b).extCollarStrip w ε ∩ {y | w / 2 < (reg dict b).distance y} with hU
  have hUo : IsOpen U := ((reg dict b).isOpen_extCollarStrip w ε).inter
    (isOpen_lt continuous_const (reg dict b).continuous_distance)
  have hd1 : (reg dict b).distance y1 = w := hy1
  have hy1U : y1 ∈ U := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [hd1]
      linarith
    · rw [hd1]
      linarith
    · show w / 2 < _
      rw [hd1]
      linarith
  obtain ⟨L, hy1L, hLf⟩ := exists_diffeoLift (f := (endD dict b).change) hUo
    ((contDiffOn_infty.2 hsm).mono inter_subset_left) (fun z hz => hbij z hz.1) hy1U
  have hopen : IsOpen ((endD dict b).change '' L.V) := by
    have h := L.isOpen_image
    rwa [hLf] at h
  have hsub : (endD dict b).change '' L.V ⊆ (endD dict b).filledDisc := by
    rintro _ ⟨y, hy, rfl⟩
    have hyU := L.V_sub hy
    by_cases hlt : (reg dict b).distance y < w
    · refine Or.inr ⟨y, ?_, rfl⟩
      rw [show (endD dict b).collar = (reg dict b).collarStrip w from hcol]
      exact ⟨lt_trans (by linarith) hyU.2, hlt⟩
    · exact Or.inl ((hsep y hyU.1).2 (not_lt.1 hlt))
  exact interior_maximal hsub hopen ⟨y1, hy1L, hy1q⟩

/-- The start of an end lies in the punctured chart target. -/
theorem start_mem_puncturedTarget (hA : D.Admissible k δb δm) (b : Bool) (y0 : PlaneCoord)
    (hy0 : (reg dict b).distance y0 = 0) :
    (endD dict b).change y0 ∈ D.puncturedTarget (endD dict b).chartIdx := by
  obtain ⟨w, ε, hw, hε, -, hcol, hmem, hsm, -, -, -, -, -, -, -, -, hsep, -⟩ :=
    (hA.ends (dict.endIdx b)).collar_gluing
  change ∀ y ∈ (reg dict b).extCollarStrip w ε,
    (endD dict b).change y ∈ (D.S.chart (endD dict b).chartIdx).target at hmem
  change (endD dict b).collar = (reg dict b).collarStrip w at hcol
  change ∀ m : ℕ, ContDiffOn ℝ m (endD dict b).change ((reg dict b).extCollarStrip w ε) at hsm
  change ∀ y ∈ (reg dict b).extCollarStrip w ε,
    (endD dict b).change y ∈ (endD dict b).excised ↔ w ≤ (reg dict b).distance y at hsep
  have hy0U : y0 ∈ (reg dict b).extCollarStrip w ε := by
    refine ⟨?_, ?_⟩
    · rw [hy0]
      linarith
    · rw [hy0]
      linarith
  set c := (endD dict b).chartIdx with hc
  set p0 := (endD dict b).change y0 with hp0
  have hp0t : p0 ∈ (D.S.chart c).target := hmem y0 hy0U
  refine ⟨hp0t, fun hex => ?_⟩
  obtain ⟨e', he'⟩ := mem_iUnion.1 hex
  obtain ⟨q, hq, hqp⟩ := he'
  obtain ⟨b', rfl⟩ : ∃ b', dict.endIdx b' = e' := ⟨dict.endIdx.symm e', dict.endIdx.apply_symm_apply _⟩
  change q ∈ (endD dict b').excised at hq
  change (D.S.chart (endD dict b').chartIdx).symm q = (D.S.chart c).symm p0 at hqp
  set c' := (endD dict b').chartIdx with hc'
  have hqt : q ∈ (D.S.chart c').target := (endD dict b').excised_sub hq
  by_cases hbb : b' = b
  · subst b'
    have hqp0 : q = p0 := by
      have hqp' : (D.S.chart c).symm q = (D.S.chart c).symm p0 := hqp
      have hqt' : q ∈ (D.S.chart c).target := hqt
      have := congrArg (D.S.chart c) hqp'
      rwa [(D.S.chart c).right_inv hqt', (D.S.chart c).right_inv hp0t] at this
    have hq0 : (endD dict b).change y0 ∈ (endD dict b).excised := by
      have h := hq
      rw [hqp0] at h
      exact h
    have h := (hsep y0 hy0U).1 hq0
    rw [hy0] at h
    exact absurd h (not_le.2 hw)
  -- the other end: nearby collar points of `b` lie in the filled disc of `b'`
  have hpo : p0 ∈ D.S.overlap c c' := by
    rw [ChartSystem.overlap, PartialEquiv.trans_source]
    refine ⟨hp0t, ?_⟩
    show (D.S.chart c).symm p0 ∈ (D.S.chart c').source
    rw [← hqp]
    exact (D.S.chart c').map_target hqt
  have hchp : D.S.change c c' p0 = q := by
    show D.S.chart c' ((D.S.chart c).symm p0) = q
    rw [← hqp, (D.S.chart c').right_inv hqt]
  set O := D.S.overlap c c' ∩ D.S.change c c' ⁻¹' interior (endD dict b').filledDisc with hO
  have hOo : IsOpen O := (hA.smoothAtlas 0 c c').continuousOn.isOpen_inter_preimage
    (hA.openOverlaps c c') isOpen_interior
  have hp0O : p0 ∈ O :=
    ⟨hpo, by
      show D.S.change c c' p0 ∈ interior (endD dict b').filledDisc
      rw [hchp]
      exact excised_subset_interior (dict := dict) hA b' hq⟩
  set γ : ℝ → PlaneCoord := fun t => reflectAt b (reflectAt b y0 + t • planeDir 1) with hγ
  have hγc : Continuous γ := by
    have e : γ = fun t => reflIso b (reflectAt b y0 + t • planeDir 1) := by
      funext t
      rw [reflIso_apply]
    rw [e]
    exact (reflIso b).continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
  have hγd : ∀ t, (reg dict b).distance (γ t) = t := by
    intro t
    have h0 := hy0
    rw [distance_eq] at h0
    have h1 : (reflectAt b y0 + t • planeDir 1) 1 = reflectAt b y0 1 + t := by
      simp [planeDir]
    rw [distance_eq]
    show reflectAt b (reflectAt b (reflectAt b y0 + t • planeDir 1)) 1 - sig dict b = t
    rw [reflect_reflect, h1]
    linarith
  have hγ0 : γ 0 = y0 := by
    show reflectAt b (reflectAt b y0 + (0 : ℝ) • planeDir 1) = y0
    rw [zero_smul, add_zero, reflect_reflect]
  have hsmc : ContinuousOn (endD dict b).change ((reg dict b).extCollarStrip w ε) :=
    (hsm 0).continuousOn
  set W := (reg dict b).extCollarStrip w ε ∩ (endD dict b).change ⁻¹' O with hWd
  have hWo : IsOpen W :=
    hsmc.isOpen_inter_preimage ((reg dict b).isOpen_extCollarStrip w ε) hOo
  have h0W : (0 : ℝ) ∈ γ ⁻¹' W := by
    show γ 0 ∈ W
    rw [hγ0]
    exact ⟨hy0U, hp0O⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (hWo.preimage hγc) 0 h0W
  set t := min (r / 2) (w / 2) with ht
  have ht0 : 0 < t := lt_min (by linarith) (by linarith)
  have htW : γ t ∈ W := by
    refine hball ?_
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht0]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hcoll : γ t ∈ (endD dict b).collar := by
    rw [hcol]
    refine ⟨?_, ?_⟩
    · rw [hγd]
      exact ht0
    · rw [hγd]
      exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  obtain ⟨hov, hint⟩ := htW.2
  set p := (endD dict b).change (γ t) with hp
  have hmem1 : (D.S.chart c).symm p ∈ (endD dict b).filledDiscSurf :=
    ⟨p, Or.inr ⟨γ t, hcoll, rfl⟩, rfl⟩
  have hmem2 : (D.S.chart c).symm p ∈ (endD dict b').filledDiscSurf := by
    rw [ChartSystem.overlap, PartialEquiv.trans_source] at hov
    refine ⟨D.S.change c c' p, interior_subset hint, ?_⟩
    exact (D.S.chart c').left_inv hov.2
  have hne : dict.endIdx b ≠ dict.endIdx b' := fun h => hbb (dict.endIdx.injective h).symm
  exact Set.disjoint_left.mp (hA.ends_disjoint hne) hmem1 hmem2

/-! ### From a section to a tuple -/

variable {ξ : FloerAlong X}

theorem coreCoeff_collar_eq (hξp : Function.Periodic ξ (planeDir 0)) (b : Bool) (y : PlaneCoord)
    (hy : y ∈ (endD dict b).collar) :
    coreCoeff fr ξ (endD dict b).chartIdx ((endD dict b).change y) =
      (fr.M b y).mulVec (endCoeff fr ξ b y) := by
  obtain ⟨j, hj⟩ := dict.collar_lift b y hy
  have hj' : dict.lift (endD dict b).chartIdx ((endD dict b).change y) = shift j y := hj
  have hper : ξ (shift j y) = ξ y := by
    have e : shift j y = y + j • planeDir 0 := by rw [shift, Int.cast_smul_eq_zsmul]
    rw [e]
    exact hξp.zsmul j y
  unfold coreCoeff
  rw [hj', hper, ← fr.collar b y hy]
  unfold endCoeff
  rw [ContinuousLinearEquiv.apply_symm_apply]

theorem isPeriodicAE_of_periodic (hξp : Function.Periodic ξ (planeDir 0)) : IsPeriodicAE ξ :=
  Eventually.of_forall hξp

theorem coreCoeff_sob (hA : D.Admissible k δb δm) {m : ℕ}
    (hξp : Function.Periodic ξ (planeDir 0)) (hξ : X.IsLocalSobolev m ξ) (a : D.A) (i : ι) :
    IsChartSobolev (D.puncturedCore a) m 2 (fun z => coreCoeff fr ξ a z i) := by
  have hp := isPeriodicAE_of_periodic hξp
  have hpcore : D.puncturedCore a ⊆ D.S.core a := fun _ h => h.1
  have hcl : closure (D.puncturedCore a) ⊆ (D.S.chart a).target :=
    (closure_mono hpcore).trans (D.S.relCompact_core a).2
  refine sob_local (hA.isOpen_puncturedCore a)
    ((D.S.relCompact_core a).1.of_isClosed_subset isClosed_closure (closure_mono hpcore))
    fun z0 hz0 => ?_
  have hz0t : z0 ∈ (D.S.chart a).target := hcl hz0
  by_cases hz0e : (D.S.chart a).symm z0 ∈ D.excisedSurf
  swap
  · obtain ⟨V, hV, hzV, -, hsob⟩ := coreCoeff_near fr hA hp hξ a z0 ⟨hz0t, hz0e⟩
    exact ⟨V, hV, hzV, _, hsob i, ae_eq_refl _⟩
  obtain ⟨e, he⟩ := mem_iUnion.1 hz0e
  obtain ⟨q, hq, hqp⟩ := he
  obtain ⟨b, rfl⟩ : ∃ b, dict.endIdx b = e := ⟨dict.endIdx.symm e, dict.endIdx.apply_symm_apply _⟩
  change q ∈ (endD dict b).excised at hq
  change (D.S.chart (endD dict b).chartIdx).symm q = (D.S.chart a).symm z0 at hqp
  set c := (endD dict b).chartIdx with hc
  have hqt : q ∈ (D.S.chart c).target := (endD dict b).excised_sub hq
  have hzo : z0 ∈ D.S.overlap a c := by
    rw [ChartSystem.overlap, PartialEquiv.trans_source]
    refine ⟨hz0t, ?_⟩
    show (D.S.chart a).symm z0 ∈ (D.S.chart c).source
    rw [← hqp]
    exact (D.S.chart c).map_target hqt
  have htz : D.S.change a c z0 = q := by
    show D.S.chart c ((D.S.chart a).symm z0) = q
    rw [← hqp, (D.S.chart c).right_inv hqt]
  have htsm : ∀ n : ℕ, ContDiffOn ℝ n (D.S.change a c) (D.S.overlap a c) :=
    fun n => hA.smoothAtlas n a c
  have hinv : ∀ z ∈ D.S.overlap a c,
      (D.S.chart c).symm (D.S.change a c z) = (D.S.chart a).symm z := by
    intro z hz
    rw [ChartSystem.overlap, PartialEquiv.trans_source] at hz
    exact (D.S.chart c).left_inv hz.2
  have hqfr : q ∈ frontier (endD dict b).excised := by
    refine ⟨subset_closure hq, fun hqi => ?_⟩
    have hOo : IsOpen (D.S.overlap a c ∩ D.S.change a c ⁻¹' interior (endD dict b).excised) :=
      (htsm 0).continuousOn.isOpen_inter_preimage (hA.openOverlaps a c) isOpen_interior
    have hzO : z0 ∈ D.S.overlap a c ∩ D.S.change a c ⁻¹' interior (endD dict b).excised :=
      ⟨hzo, by
        show D.S.change a c z0 ∈ interior (endD dict b).excised
        rw [htz]
        exact hqi⟩
    obtain ⟨z, hzO', hzc⟩ := mem_closure_iff.1 hz0 _ hOo hzO
    refine hzc.2 (mem_iUnion.2 ⟨dict.endIdx b, D.S.change a c z, ?_, hinv z hzO'.1⟩)
    exact (interior_subset hzO'.2 : D.S.change a c z ∈ (endD dict b).excised)
  obtain ⟨w, ε, hw, hε, hcol, hmem, hsm, hbij, hsep, hfr, hM, hMu⟩ := isUnit_M fr hA b
  obtain ⟨y1, hy1, hy1q⟩ := hfr hqfr
  have hd1 : (reg dict b).distance y1 = w := hy1
  have hy1U : y1 ∈ (reg dict b).extCollarStrip w ε := by
    refine ⟨?_, ?_⟩
    · rw [hd1]
      linarith
    · rw [hd1]
      linarith
  have hy1s : y1 ∈ (reg dict b).strip := by
    rw [mem_strip_iff_distance, hd1]
    exact hw
  have hUo := (reg dict b).isOpen_extCollarStrip w ε
  obtain ⟨L, hy1L, hLf⟩ := exists_diffeoLift (f := (endD dict b).change) hUo hsm hbij hy1U
  have hgq : L.g q = y1 := by
    have h := L.left_inv hy1L
    rwa [hLf, hy1q] at h
  have hqim : q ∈ L.f '' L.V := ⟨y1, hy1L, by rw [hLf, hy1q]⟩
  obtain ⟨V1, hV1, hyV1, hV1s, hsob1⟩ := endCoeff_local fr hξ b y1 hy1s
  obtain ⟨V2, hV2, hqV2, hV2im, hmaps2, hcomp2⟩ := sob_comp L.isOpen_image L.contDiffOn_top_g
    (fun y hy => L.bij_g hy) hqim hV1 (show L.g q ∈ V1 by rw [hgq]; exact hyV1)
  have hgcont : ContinuousOn L.g V2 := (L.smooth_g 0).continuousOn.mono hV2im
  set V3 := (V2 ∩ L.g ⁻¹' {y | 0 < (reg dict b).distance y}) ∩ D.S.overlap c a with hV3
  have hV3o : IsOpen V3 := (hgcont.isOpen_inter_preimage hV2
    (isOpen_lt continuous_const (reg dict b).continuous_distance)).inter (hA.openOverlaps c a)
  have hqo : q ∈ D.S.overlap c a := by
    rw [ChartSystem.overlap, PartialEquiv.trans_source]
    refine ⟨hqt, ?_⟩
    show (D.S.chart c).symm q ∈ (D.S.chart a).source
    rw [hqp]
    exact (D.S.chart a).map_target hz0t
  have hqV3 : q ∈ V3 :=
    ⟨⟨hqV2, show 0 < (reg dict b).distance (L.g q) by rw [hgq, hd1]; exact hw⟩, hqo⟩
  obtain ⟨r, hr, hball⟩ := exists_ball hV3o hqV3
  have hsub : Metric.ball q r ⊆ V3 :=
    (Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (by linarith))).trans hball
  have hV3g : ∀ x ∈ V3, L.g x ∈ (reg dict b).extCollarStrip w ε := by
    intro x hx
    exact L.V_sub (L.g_mem (hV2im hx.1.1))
  set A : PlaneCoord → ((ι → ℝ) →L[ℝ] (ι → ℝ)) := fun x =>
    (mulVecCLM (fr.T.trans c a ((D.S.chart c).symm x))).comp (mulVecCLM (fr.M b (L.g x))) with hAd
  have hAsm : ∀ n : ℕ, ContDiffOn ℝ n A V3 := by
    intro n
    have hT : ContDiffOn ℝ n (fun x => mulVecCLM (fr.T.trans c a ((D.S.chart c).symm x))) V3 :=
      contDiffOn_mulVecCLM ((fr.smoothT n c a).mono fun x hx => hx.2)
    have hg : ContDiffOn ℝ n L.g V3 := (L.smooth_g n).mono fun x hx => hV2im hx.1.1
    have hMs : ContDiffOn ℝ n (fun x => mulVecCLM (fr.M b (L.g x))) V3 :=
      (contDiffOn_mulVecCLM (hM n)).comp hg hV3g
    exact hT.clm_comp hMs
  have hF : ∀ j, IsChartSobolev (Metric.ball q r) m 2
      (fun x => A x (endCoeff fr ξ b (L.g x)) j) := fun j =>
    sob_clm hV3o Metric.isOpen_ball (relCompact_ball hr hball) A hAsm
      (f := fun x => endCoeff fr ξ b (L.g x))
      (fun l => sob_restrict hV2 Metric.isOpen_ball (hsub.trans fun x hx => hx.1.1)
        (hcomp2 m _ (hsob1 l))) j
  have hbij_t : ∀ z ∈ D.S.overlap a c, Function.Bijective (fderiv ℝ (D.S.change a c) z) := by
    intro z hz
    have hza : z ∈ (D.S.chart a).target := by
      rw [ChartSystem.overlap, PartialEquiv.trans_source] at hz
      exact hz.1
    have hmap : ∀ y ∈ D.S.overlap a c, D.S.change a c y ∈ D.S.overlap c a ∧
        D.S.change c a (D.S.change a c y) = y := by
      intro y hy
      have hy' := hy
      rw [ChartSystem.overlap, PartialEquiv.trans_source] at hy'
      refine ⟨?_, ?_⟩
      · rw [ChartSystem.overlap, PartialEquiv.trans_source]
        refine ⟨(D.S.chart c).map_source hy'.2, ?_⟩
        show (D.S.chart c).symm (D.S.change a c y) ∈ (D.S.chart a).source
        rw [hinv y hy]
        exact (D.S.chart a).map_target hy'.1
      · show D.S.chart a ((D.S.chart c).symm (D.S.change a c y)) = y
        rw [hinv y hy, (D.S.chart a).right_inv hy'.1]
    have hd1' : DifferentiableAt ℝ (D.S.change a c) z :=
      ((htsm 1).differentiableOn le_rfl).differentiableAt ((hA.openOverlaps a c).mem_nhds hz)
    have hd2 : DifferentiableAt ℝ (D.S.change c a) (D.S.change a c z) :=
      ((hA.smoothAtlas 1 c a).differentiableOn le_rfl).differentiableAt
        ((hA.openOverlaps c a).mem_nhds (hmap z hz).1)
    exact bij_of_leftInverse (f := D.S.change c a) (hA.openOverlaps a c) hz hd1' hd2
      (fun y hy => (hmap y hy).2)
  obtain ⟨V4, hV4, hzV4, hV4o, hmaps4, hcomp4⟩ := sob_comp (hA.openOverlaps a c)
    (contDiffOn_infty.2 htsm) hbij_t hzo (Metric.isOpen_ball (x := q) (ε := r))
    (show D.S.change a c z0 ∈ Metric.ball q r by rw [htz]; exact Metric.mem_ball_self hr)
  refine ⟨V4, hV4, hzV4, _, hcomp4 m _ (hF i), ?_⟩
  have hcompat := coreCoeff_compat (dict := dict) fr hA hp a c
  have hpo := (ae_restrict_iff' (hA.isOpen_puncturedOverlap a c).measurableSet).1 hcompat
  refine (ae_restrict_iff' (hV4.measurableSet.inter
    (hA.isOpen_puncturedCore a).measurableSet)).2 ?_
  filter_upwards [hpo] with z hz hzm
  have hzov : z ∈ D.S.overlap a c := hV4o hzm.1
  have hznex : (D.S.chart a).symm z ∉ D.excisedSurf := hzm.2.2
  have hcomp := hz ⟨hzov, hznex⟩
  set x := D.S.change a c z with hx
  have hxb : x ∈ Metric.ball q r := hmaps4 hzm.1
  have hx3 := hsub hxb
  have hxim : x ∈ L.f '' L.V := hV2im hx3.1.1
  set y := L.g x with hy
  have hyU : y ∈ (reg dict b).extCollarStrip w ε := hV3g x hx3
  have hchy : (endD dict b).change y = x := by
    have h := L.f_g hxim
    rwa [hLf] at h
  have hyd : 0 < (reg dict b).distance y := hx3.1.2
  have hyw : (reg dict b).distance y < w := by
    by_contra hcon
    have hex := (hsep y hyU).2 (not_lt.1 hcon)
    rw [hchy] at hex
    exact hznex (mem_iUnion.2 ⟨dict.endIdx b, x, hex, hinv z hzov⟩)
  have hycol : y ∈ (endD dict b).collar := by
    rw [hcol]
    exact ⟨hyd, hyw⟩
  have hcc := coreCoeff_collar_eq (dict := dict) fr hξp b y hycol
  rw [hchy] at hcc
  change coreCoeff fr ξ c x = _ at hcc
  change coreCoeff fr ξ c x =
    (fr.T.trans a c ((D.S.chart a).symm z)).mulVec (coreCoeff fr ξ a z) at hcomp
  have hxs : (D.S.chart c).symm x = (D.S.chart a).symm z := hinv z hzov
  have hsa : (D.S.chart a).symm z ∈ (D.S.chart a).source := by
    rw [ChartSystem.overlap, PartialEquiv.trans_source] at hzov
    exact (D.S.chart a).map_target hzov.1
  have hsc : (D.S.chart a).symm z ∈ (D.S.chart c).source := by
    rw [ChartSystem.overlap, PartialEquiv.trans_source] at hzov
    exact hzov.2
  have hid : fr.T.trans c a ((D.S.chart a).symm z) * fr.T.trans a c ((D.S.chart a).symm z) = 1 := by
    rw [fr.T.trans_comp a c a _ hsa hsc hsa, fr.T.trans_self a _ hsa]
  show coreCoeff fr ξ a z i = A x (endCoeff fr ξ b y) i
  have hAx : A x (endCoeff fr ξ b y) =
      (fr.T.trans c a ((D.S.chart c).symm x)).mulVec ((fr.M b y).mulVec (endCoeff fr ξ b y)) := rfl
  rw [hAx, hxs, ← hcc, hcomp, Matrix.mulVec_mulVec, hid, Matrix.one_mulVec]

/-- At the start of an end the end coefficients are locally Sobolev up to the boundary. -/
theorem start_local (hA : D.Admissible k δb δm) {m : ℕ}
    (hξp : Function.Periodic ξ (planeDir 0)) (hξ : X.IsLocalSobolev m ξ) (b : Bool)
    (z : PlaneCoord) (hz : (reg dict b).distance z = 0) (i : ι) :
    ∃ V : Set PlaneCoord, IsOpen V ∧ z ∈ V ∧ ∃ g, IsChartSobolev V m 2 g ∧
      (fun y => endCoeff fr ξ b y i) =ᵐ[volume.restrict (V ∩ (reg dict b).strip)] g := by
  have hp := isPeriodicAE_of_periodic hξp
  obtain ⟨w, ε, hw, hε, hcol, hmem, hsm, hbij, hsep, hfr, hM, hMu⟩ := isUnit_M fr hA b
  have hzU : z ∈ (reg dict b).extCollarStrip w ε := by
    refine ⟨?_, ?_⟩
    · rw [hz]
      linarith
    · rw [hz]
      linarith
  have hUo := (reg dict b).isOpen_extCollarStrip w ε
  have hstart := start_mem_puncturedTarget (dict := dict) hA b z hz
  obtain ⟨V1, hV1, hzV1, -, hsob1⟩ := coreCoeff_near fr hA hp hξ _ _ hstart
  obtain ⟨V2, hV2, hzV2, hV2U, -, hcomp⟩ := sob_comp hUo hsm hbij hzU hV1 hzV1
  set W := V2 ∩ {y | (reg dict b).distance y < w} with hW
  have hWo : IsOpen W := hV2.inter (isOpen_lt (reg dict b).continuous_distance continuous_const)
  have hzW : z ∈ W := ⟨hzV2, show (reg dict b).distance z < w by rw [hz]; exact hw⟩
  obtain ⟨r, hr, hball⟩ := exists_ball hWo hzW
  have hsub : Metric.ball z r ⊆ W :=
    (Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (by linarith))).trans hball
  set A : PlaneCoord → ((ι → ℝ) →L[ℝ] (ι → ℝ)) := fun y =>
    Ring.inverse (mulVecCLM (fr.M b y)) with hAd
  have hAsm : ∀ n : ℕ, ContDiffOn ℝ n A W := by
    intro n y hy
    have hyU := hV2U hy.1
    obtain ⟨u, hu⟩ := isUnit_mulVecCLM (hMu y hyU)
    have hinv : ContDiffAt ℝ n Ring.inverse (u : (ι → ℝ) →L[ℝ] (ι → ℝ)) :=
      contDiffAt_ring_inverse ℝ u
    rw [hu] at hinv
    have hmv : ContDiffWithinAt ℝ n (fun y => mulVecCLM (fr.M b y)) W y :=
      ((contDiffOn_mulVecCLM (hM n)).mono fun x hx => hV2U hx.1) y hy
    exact hinv.comp_contDiffWithinAt y hmv
  set g : PlaneCoord → (ι → ℝ) := fun y =>
    A y (coreCoeff fr ξ (endD dict b).chartIdx ((endD dict b).change y)) with hg
  have hgs : IsChartSobolev (Metric.ball z r) m 2 (fun y => g y i) :=
    sob_clm hWo Metric.isOpen_ball (relCompact_ball hr hball) A hAsm
      (f := fun y => coreCoeff fr ξ (endD dict b).chartIdx ((endD dict b).change y))
      (fun l => sob_restrict hV2 Metric.isOpen_ball (hsub.trans inter_subset_left)
        (hcomp m _ (hsob1 l))) i
  refine ⟨Metric.ball z r, Metric.isOpen_ball, Metric.mem_ball_self hr, _, hgs, ?_⟩
  refine (ae_restrict_iff' (Metric.isOpen_ball.measurableSet.inter
    (isOpen_reg_strip dict b).measurableSet)).2 (Eventually.of_forall fun y hy => ?_)
  have hyW := hsub hy.1
  have hycol : y ∈ (endD dict b).collar := by
    rw [hcol]
    exact ⟨(mem_strip_iff_distance dict b y).1 hy.2, hyW.2⟩
  have hcc := coreCoeff_collar_eq (dict := dict) fr hξp b y hycol
  have hu := isUnit_mulVecCLM (hMu y (hV2U hyW.1))
  show endCoeff fr ξ b y i = Ring.inverse (mulVecCLM (fr.M b y))
    (coreCoeff fr ξ (endD dict b).chartIdx ((endD dict b).change y)) i
  rw [hcc, ← mulVecCLM_apply]
  have h := DFunLike.congr_fun (Ring.inverse_mul_cancel _ hu) (endCoeff fr ξ b y)
  exact (congrFun h i).symm

/-- A locally Sobolev section with weighted tails is given by a punctured tuple. -/
theorem tuple_of_section (hA : D.Admissible k δb δm) {m : ℕ} {δ N : ℝ}
    (hN : ∀ b, sig dict b ≤ N)
    (R : ∀ b, FloerRelativeFrame X (dict.tube b) ι m (reg dict b).strip)
    (hR : ∀ b y, (R b).frame y = fr.Fr b y)
    (ξ : FloerAlong X) (hξp : Function.Periodic ξ (planeDir 0)) (hξ : X.IsLocalSobolev m ξ)
    (htail : ∀ b, IsFloerTail m δ N (X.tubeExpr b (dict.tube b) ξ)) :
    D.IsPuncturedCompatible fr.T (coreCoeff fr ξ) ∧
    (∀ a i, IsChartSobolev (D.puncturedCore a) m 2 (fun z => coreCoeff fr ξ a z i)) ∧
    (∀ b i, IsEndSobolev (reg dict b) m
      (fun y => Real.exp (δ * (reg dict b).distance y) * endCoeff fr ξ b y i)) ∧
    ∀ b, ∀ y ∈ (endD dict b).collar,
      coreCoeff fr ξ (endD dict b).chartIdx ((endD dict b).change y) =
        (fr.M b y).mulVec (endCoeff fr ξ b y) := by
  refine ⟨coreCoeff_compat fr hA (isPeriodicAE_of_periodic hξp),
    fun a i => coreCoeff_sob fr hA hξp hξ a i, fun b i => ?_,
    fun b y hy => coreCoeff_collar_eq fr hξp b y hy⟩
  have hweight : ∀ r : ℕ, ∀ U : Set PlaneCoord,
      ContDiffOn ℝ r (fun y => Real.exp (δ * (reg dict b).distance y)) U := fun r U =>
    ((contDiff_weight dict b δ).of_le (by exact_mod_cast le_top)).contDiffOn
  refine isEndSobolev_of_parts dict b (hN b) _ (fun y => ?_) (fun z hz => ?_) ?_
  · show Real.exp (δ * (reg dict b).distance (y + planeDir 0)) *
        ((fr.Fr b (y + planeDir 0)).symm (ξ (y + planeDir 0))) i =
      Real.exp (δ * (reg dict b).distance y) * ((fr.Fr b y).symm (ξ y)) i
    rw [distance_add, fr.periodicFr b y, hξp y]
  · have hmul : ∀ (V : Set PlaneCoord), IsOpen V → z ∈ V → ∀ g : PlaneCoord → ℝ,
        IsChartSobolev V m 2 g →
        (fun y => endCoeff fr ξ b y i) =ᵐ[volume.restrict (V ∩ (reg dict b).strip)] g →
        ∃ V' : Set PlaneCoord, IsOpen V' ∧ z ∈ V' ∧ ∃ g', IsChartSobolev V' m 2 g' ∧
          (fun y => Real.exp (δ * (reg dict b).distance y) * endCoeff fr ξ b y i)
            =ᵐ[volume.restrict (V' ∩ (reg dict b).strip)] g' := by
      intro V hV hzV g hg hfg
      obtain ⟨r, hr, hball⟩ := exists_ball hV hzV
      have hsub : Metric.ball z r ⊆ V :=
        (Metric.ball_subset_closedBall.trans
          (Metric.closedBall_subset_closedBall (by linarith))).trans hball
      refine ⟨Metric.ball z r, Metric.isOpen_ball, Metric.mem_ball_self hr,
        fun y => Real.exp (δ * (reg dict b).distance y) * g y,
        sob_smul_smooth hV Metric.isOpen_ball (relCompact_ball hr hball)
          (fun n => hweight n V) (sob_restrict hV Metric.isOpen_ball hsub hg), ?_⟩
      have h := ae_restrict_of_ae_restrict_of_subset
        (show Metric.ball z r ∩ (reg dict b).strip ⊆ V ∩ (reg dict b).strip from
          inter_subset_inter_left _ hsub) hfg
      filter_upwards [h] with y hy
      show _ * endCoeff fr ξ b y i = _ * g y
      rw [hy]
    rcases lt_or_eq_of_le hz with hz' | hz'
    · have hzs : z ∈ (reg dict b).strip := (mem_strip_iff_distance dict b z).2 hz'
      obtain ⟨V, hV, hzV, -, hsob⟩ := endCoeff_local fr hξ b z hzs
      exact hmul V hV hzV _ (hsob i) (ae_eq_refl _)
    · obtain ⟨V, hV, hzV, g, hg, hfg⟩ := start_local fr hA hξp hξ b z hz'.symm i
      exact hmul V hV hzV g hg hfg
  · have h := far_of_tail dict b (R b) (hN b) ξ hξp (htail b) i
    have e : (fun w => Real.exp (δ * (reg dict b).distance (reflectAt b w)) *
          ((R b).frame (reflectAt b w)).symm (ξ (reflectAt b w)) i) =
        fun w => Real.exp (δ * (reg dict b).distance (reflectAt b w)) *
          endCoeff fr ξ b (reflectAt b w) i := by
      funext w
      rw [hR]
      rfl
    rw [e] at h
    exact h

/-! ### From a tuple to a section -/

/-- A punctured tuple with weighted end remainders is a locally Sobolev section with tails. -/
theorem section_of_tuple (hA : D.Admissible k δb δm) {m : ℕ} (hm : 1 ≤ m) {δ N : ℝ}
    (hN : ∀ b, sig dict b ≤ N)
    (R : ∀ b, FloerRelativeFrame X (dict.tube b) ι m (reg dict b).strip)
    (hR : ∀ b y, (R b).frame y = fr.Fr b y)
    (σ : SectionFamily D.A ι) (hσc : D.IsPuncturedCompatible fr.T σ)
    (hσ : ∀ a i, IsChartSobolev (D.puncturedCore a) m 2 (fun y => σ a y i))
    (ρ : Bool → PlaneCoord → ι → ℝ)
    (hρ : ∀ b i, IsEndSobolev (reg dict b) m (fun y => ρ b y i))
    (hcol : ∀ b, ∀ᵐ y ∂(volume.restrict (endD dict b).collar),
      σ (endD dict b).chartIdx ((endD dict b).change y) =
        (fr.M b y).mulVec (Real.exp (-(δ * (reg dict b).distance y)) • ρ b y)) :
    ∃ ξ : FloerAlong X, Function.Periodic ξ (planeDir 0) ∧ X.IsLocalSobolev m ξ ∧
      (∀ b, IsFloerTail m δ N (X.tubeExpr b (dict.tube b) ξ)) ∧
      (∀ a, ∀ᵐ z ∂(volume.restrict (D.puncturedTarget a)),
        ξ (dict.lift a z) = fr.P a z (σ a z)) ∧
      ∀ b, ∀ᵐ y ∂(volume.restrict (reg dict b).strip),
        ξ y = fr.Fr b y (Real.exp (-(δ * (reg dict b).distance y)) • ρ b y) := by
  set h : Bool → PlaneCoord → ι → ℝ := fun b y =>
    Real.exp (-(δ * (reg dict b).distance y)) • ρ b (fund y) with hh
  have hfund : ∀ b, ∀ᵐ y ∂(volume.restrict (reg dict b).strip), ρ b (fund y) = ρ b y := by
    intro b
    have h1 : ∀ᵐ y ∂(volume.restrict (reg dict b).strip), ∀ i, ρ b (fund y) i = ρ b y i :=
      ae_all_iff.2 fun i => ae_fund_eq dict b (f := fun y => ρ b y i) (hρ b i).1
    filter_upwards [h1] with y hy
    exact funext hy
  have hper : ∀ b, ∀ᵐ y : PlaneCoord, y ∈ (reg dict b).strip → ∀ n : ℤ, h b (shift n y) = h b y :=
    fun b => Eventually.of_forall fun y _ n => by
      show Real.exp (-(δ * (reg dict b).distance (shift n y))) • ρ b (fund (shift n y)) =
        Real.exp (-(δ * (reg dict b).distance y)) • ρ b (fund y)
      rw [distance_shift, fund_shift]
  have hcol' : ∀ b, ∀ᵐ y ∂(volume.restrict (endD dict b).collar),
      σ (endD dict b).chartIdx ((endD dict b).change y) = (fr.M b y).mulVec (h b y) := by
    intro b
    have hsubc : (endD dict b).collar ⊆ (reg dict b).strip := (endD dict b).collar_sub
    filter_upwards [hcol b, ae_restrict_of_ae_restrict_of_subset hsubc (hfund b)] with y h1 h2
    rw [h1]
    show _ = (fr.M b y).mulVec (Real.exp (-(δ * (reg dict b).distance y)) • ρ b (fund y))
    rw [h2]
  have hparts := fun b i => endSobolev_parts dict b hm (hN b) (fun y => ρ b y i) (hρ b i)
  have hloc : ∀ b, ∀ y0 ∈ (reg dict b).strip, ∃ V : Set PlaneCoord, IsOpen V ∧ y0 ∈ V ∧
      V ⊆ (reg dict b).strip ∧ ∀ i, IsChartSobolev V m 2 (fun y => h b y i) := by
    intro b y0 hy0
    choose V hVo hyV hVs hsob using fun i => (hparts b i).1 y0 hy0
    have hWo : IsOpen ((reg dict b).strip ∩ ⋂ i, V i) :=
      (isOpen_reg_strip dict b).inter (isOpen_iInter_of_finite hVo)
    have hy0W : y0 ∈ (reg dict b).strip ∩ ⋂ i, V i := ⟨hy0, mem_iInter.2 hyV⟩
    obtain ⟨r, hr, hball⟩ := exists_ball hWo hy0W
    have hsub : Metric.ball y0 r ⊆ (reg dict b).strip ∩ ⋂ i, V i :=
      (Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall (by linarith))).trans hball
    refine ⟨Metric.ball y0 r, Metric.isOpen_ball, Metric.mem_ball_self hr,
      hsub.trans inter_subset_left, fun i => ?_⟩
    have hweight : ∀ n : ℕ, ContDiffOn ℝ n
        (fun y => Real.exp (-(δ * (reg dict b).distance y))) ((reg dict b).strip ∩ ⋂ i, V i) := by
      intro n
      have e : (fun y => Real.exp (-(δ * (reg dict b).distance y))) =
          fun y => Real.exp ((-δ) * (reg dict b).distance y) := by
        funext y
        rw [neg_mul]
      rw [e]
      exact ((contDiff_weight dict b (-δ)).of_le (by exact_mod_cast le_top)).contDiffOn
    exact sob_smul_smooth hWo Metric.isOpen_ball (relCompact_ball hr hball) hweight
      (sob_restrict (hVo i) Metric.isOpen_ball
        (hsub.trans (inter_subset_right.trans (iInter_subset _ i))) (hsob i))
  refine ⟨glueSec fr σ h, fun y => ?_, ?_, fun b => ?_, ?_, fun b => ?_⟩
  · rw [← shift_one_eq, glueSec_shift]
  · exact fun Q => glueSec_local fr σ h hA m hσc hσ hper hcol' hloc Q
  · refine tail_of_frame dict b (R b) (hN b) _ (fun y => by rw [← shift_one_eq, glueSec_shift])
      (fun y => ρ b (fund y)) (fun i => (hparts b i).2) (fun y hy => ?_)
    rw [hR, glueSec_strip fr σ h hy]
    show fr.Fr b y (Real.exp (-(δ * (reg dict b).distance (fund y))) • ρ b (fund (fund y))) = _
    have hff : fund (fund y) = fund y := fund_shift _ _
    have hdf : (reg dict b).distance (fund y) = (reg dict b).distance y :=
      distance_shift _ _ _
    rw [hff, hdf]
  · exact fun a => glueSec_lift fr σ h hA hσc hper hcol' a
  · filter_upwards [ae_restrict_mem (isOpen_reg_strip dict b).measurableSet, hfund b] with y hy h2
    rw [glueSec_strip fr σ h hy]
    show fr.Fr b y (Real.exp (-(δ * (reg dict b).distance (fund y))) • ρ b (fund (fund y))) = _
    have hff : fund (fund y) = fund y := fund_shift _ _
    have hdf : (reg dict b).distance (fund y) = (reg dict b).distance y :=
      distance_shift _ _ _
    rw [hff, hdf, h2]

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge

end
