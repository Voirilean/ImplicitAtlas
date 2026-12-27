import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge.Frames

/-!
# Passing between sections along a Floer cylinder and EL04 tuples

Pardon, arXiv:1309.2370v6, C.4 (pp. 172–175): a section of `u^*TM` (or a component of a
`(0,1)`-form) is described on the punctured core by frame coefficients in the core charts and on
the two ends by frame coefficients relative to the orbit.  Both directions of this description
preserve the local Sobolev regularity, the compatibility and the collar identities.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge

open MeasureTheory Set Filter ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
open scoped ENNReal Topology ContDiff Manifold Matrix

variable {X : FloerCylinderInput} {ι : Type} [Fintype ι] [DecidableEq ι]
  {D : CylindricalEllipticData ι} (dict : FloerEL04Dictionary X D)

/-- The frames of one component (source, or a component of the target). -/
structure BridgeFrames where
  T : BundleCocycle D.S ι
  smoothT : T.IsSmooth
  P : D.A → PlaneCoord → ((ι → ℝ) ≃L[ℝ] X.target.E)
  smoothP : ∀ a, IsSmoothFrameAlong X (D.puncturedTarget a) (dict.lift a) (P a)
  Fr : Bool → PlaneCoord → ((ι → ℝ) ≃L[ℝ] X.target.E)
  smoothFr : ∀ b, IsSmoothFrameAlong X (reg dict b).strip id (Fr b)
  periodicFr : ∀ b, Function.Periodic (Fr b) (planeDir 0)
  M : Bool → PlaneCoord → Matrix ι ι ℝ
  M_eq : ∀ b, M b = (endD dict b).srcFrame ∨ M b = (endD dict b).tgtFrame
  collar : ∀ b, ∀ y ∈ (endD dict b).collar, ∀ v : ι → ℝ,
    (P (endD dict b).chartIdx ((endD dict b).change y)).symm (Fr b y v) = (M b y).mulVec v
  compat : ∀ w : X.target.E, D.IsPuncturedCompatible T (fun a y => (P a y).symm w)

variable {dict} (fr : BridgeFrames dict) {k : ℕ} {δb δm : ℝ}

theorem Fr_shift (b : Bool) (n : ℤ) (y : PlaneCoord) : fr.Fr b (shift n y) = fr.Fr b y := by
  have e : shift n y = y + n • planeDir 0 := by rw [shift, Int.cast_smul_eq_zsmul]
  rw [e]
  exact (fr.periodicFr b).zsmul n y

theorem measurableSet_overlap (hA : D.Admissible k δb δm) (a b : D.A) :
    MeasurableSet (D.puncturedOverlap a b) :=
  (hA.isOpen_puncturedOverlap a b).measurableSet

/-- The cocycle relation of the core frames. -/
theorem frame_cocycle (a b : D.A) :
    ∀ᵐ y ∂(volume.restrict (D.puncturedOverlap a b)), ∀ w : ι → ℝ,
      fr.P b (D.S.chart b ((D.S.chart a).symm y))
        ((fr.T.trans a b ((D.S.chart a).symm y)).mulVec w) = fr.P a y w := by
  haveI := X.target.σ.finite
  set β := Module.finBasis ℝ X.target.E with hβ
  have h : ∀ᵐ y ∂(volume.restrict (D.puncturedOverlap a b)), ∀ j,
      (fr.P b (D.S.chart b ((D.S.chart a).symm y))).symm (β j) =
        (fr.T.trans a b ((D.S.chart a).symm y)).mulVec ((fr.P a y).symm (β j)) :=
    ae_all_iff.2 fun j => fr.compat (β j) a b
  filter_upwards [h] with y hy w
  set T := fr.T.trans a b ((D.S.chart a).symm y)
  set y' := D.S.chart b ((D.S.chart a).symm y)
  have hL : ((fr.P b y').symm : X.target.E →ₗ[ℝ] (ι → ℝ)) =
      (Matrix.toLin' T).comp ((fr.P a y).symm : X.target.E →ₗ[ℝ] (ι → ℝ)) :=
    β.ext fun j => hy j
  have h2 := DFunLike.congr_fun hL (fr.P a y w)
  have h3 : (fr.P b y').symm (fr.P a y w) = T.mulVec w := by
    have h4 : (fr.P b y').symm (fr.P a y w) = T.mulVec ((fr.P a y).symm (fr.P a y w)) := h2
    rwa [ContinuousLinearEquiv.symm_apply_apply] at h4
  rw [← h3, ContinuousLinearEquiv.apply_symm_apply]

/-- The data of the collar gluing of the end `b`. -/
theorem collar_data (hA : D.Admissible k δb δm) (b : Bool) :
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
      ∀ r : ℕ, ContDiffOn ℝ r
        (fun y i j => fr.M b y i j) ((reg dict b).extCollarStrip w ε) := by
  obtain ⟨w, ε, hw, hε, -, hcol, hmem, hsm, hbij, -, hs, ht, -, -, -, -, hsep, hfr⟩ :=
    (hA.ends (dict.endIdx b)).collar_gluing
  refine ⟨w, ε, hw, hε, hcol, hmem, contDiffOn_infty.2 hsm, hbij, hsep, hfr, fun r => ?_⟩
  rcases fr.M_eq b with h | h
  · rw [h]
    exact hs r
  · rw [h]
    exact ht r

/-! ### From a tuple to a section -/

/-- The points of the cylinder presented by a punctured core chart. -/
def CorePoint (y : PlaneCoord) : Prop :=
  ∃ p : D.A × PlaneCoord × ℤ, p.2.1 ∈ D.puncturedTarget p.1 ∧ y = shift p.2.2 (dict.lift p.1 p.2.1)

open Classical in
def glueRaw (s : SectionFamily D.A ι) (h : Bool → PlaneCoord → ι → ℝ) (y : PlaneCoord) :
    X.target.E :=
  if y ∈ (reg dict true).strip then fr.Fr true y (h true (fund y))
  else if y ∈ (reg dict false).strip then fr.Fr false y (h false (fund y))
  else if hy : CorePoint (dict := dict) y then
    fr.P hy.choose.1 hy.choose.2.1 (s hy.choose.1 hy.choose.2.1)
  else 0

/-- The section along the cylinder of a tuple. -/
def glueSec (s : SectionFamily D.A ι) (h : Bool → PlaneCoord → ι → ℝ) : FloerAlong X :=
  fun y => glueRaw fr s h (fund y)

variable (s : SectionFamily D.A ι) (h : Bool → PlaneCoord → ι → ℝ)

theorem glueSec_shift (n : ℤ) (y : PlaneCoord) : glueSec fr s h (shift n y) = glueSec fr s h y := by
  unfold glueSec
  rw [fund_shift]

theorem glueSec_periodic : IsPeriodicAE (glueSec fr s h) :=
  Eventually.of_forall fun y => by rw [← shift_one_eq, glueSec_shift]

theorem glueSec_strip {b : Bool} {y : PlaneCoord} (hy : y ∈ (reg dict b).strip) :
    glueSec fr s h y = fr.Fr b y (h b (fund y)) := by
  have hf : fund y ∈ (reg dict b).strip := (strip_shift dict b _ y).2 hy
  have hff : fund (fund y) = fund y := fund_shift _ _
  have hF : fr.Fr b (fund y) = fr.Fr b y := Fr_shift fr b _ y
  unfold glueSec glueRaw
  cases b with
  | true => rw [if_pos hf, hff, hF]
  | false =>
    have hnt : fund y ∉ (reg dict true).strip := fun h' => strip_false_of_true dict h' hf
    rw [if_neg hnt, if_pos hf, hff, hF]

/-- On the punctured core charts the glued section has the coefficients of the tuple. -/
theorem glueSec_lift (hA : D.Admissible k δb δm)
    (hs : D.IsPuncturedCompatible fr.T s)
    (hper : ∀ b, ∀ᵐ y : PlaneCoord, y ∈ (reg dict b).strip → ∀ n : ℤ, h b (shift n y) = h b y)
    (hcol : ∀ b, ∀ᵐ y ∂(volume.restrict (endD dict b).collar),
      s (endD dict b).chartIdx ((endD dict b).change y) = (fr.M b y).mulVec (h b y))
    (a : D.A) : ∀ᵐ z ∂(volume.restrict (D.puncturedTarget a)),
      glueSec fr s h (dict.lift a z) = fr.P a z (s a z) := by
  have hU := hA.isOpen_puncturedTarget a
  have hR : ∀ᵐ y : PlaneCoord, ∀ b, y ∈ (reg dict b).strip →
      (∀ n : ℤ, h b (shift n y) = h b y) ∧
      (y ∈ (endD dict b).collar →
        s (endD dict b).chartIdx ((endD dict b).change y) = (fr.M b y).mulVec (h b y)) := by
    refine ae_all_iff.2 fun b => ?_
    filter_upwards [hper b, (ae_restrict_iff' (endD dict b).isOpen_collar.measurableSet).1
      (hcol b)] with y h1 h2 hy
    exact ⟨h1 hy, h2⟩
  have h1 := ae_comp_lift hU (dict.smooth_lift a) (dict.lift_diffeo a) hR
  have h2 : ∀ᵐ z ∂(volume.restrict (D.puncturedTarget a)), ∀ c, z ∈ D.puncturedOverlap a c →
      s c (D.S.chart c ((D.S.chart a).symm z)) =
          (fr.T.trans a c ((D.S.chart a).symm z)).mulVec (s a z) ∧
        ∀ w : ι → ℝ, fr.P c (D.S.chart c ((D.S.chart a).symm z))
          ((fr.T.trans a c ((D.S.chart a).symm z)).mulVec w) = fr.P a z w := by
    refine ae_all_iff.2 fun c => ae_restrict_of_ae ?_
    exact (ae_restrict_iff' (measurableSet_overlap hA a c)).1
      ((hs a c).and (frame_cocycle fr a c))
  filter_upwards [h1, h2, ae_restrict_mem hU.measurableSet] with z hz1 hz2 hzT
  by_cases hstr : ∃ b, dict.lift a z ∈ (reg dict b).strip
  · obtain ⟨b, hb⟩ := hstr
    obtain ⟨q, ⟨y1, hy1, rfl⟩, hq⟩ := dict.collar_exact a b z hzT hb
    set c := (endD dict b).chartIdx with hc
    have hqT : (endD dict b).change y1 ∈ (D.S.chart c).target :=
      (endD dict b).change_mem y1 hy1
    have hq' : (D.S.chart c).symm ((endD dict b).change y1) = (D.S.chart a).symm z := hq
    have hsrc : (D.S.chart a).symm z ∈ (D.S.chart c).source :=
      hq' ▸ (D.S.chart c).map_target hqT
    have hchg : D.S.chart c ((D.S.chart a).symm z) = (endD dict b).change y1 := by
      rw [← hq', (D.S.chart c).right_inv hqT]
    have hov : z ∈ D.puncturedOverlap a c := ⟨⟨hzT.1, hsrc⟩, hzT.2⟩
    obtain ⟨m, hm⟩ := dict.lift_compat a c z hov
    obtain ⟨m', hm'⟩ := dict.collar_lift b y1 hy1
    have hm2 : dict.lift c ((endD dict b).change y1) =
        dict.lift a z + (m : ℝ) • planeDir 0 := by
      rw [← hchg]
      exact hm
    have e : y1 = shift (m - m') (dict.lift a z) := by
      have h3 : y1 + (m' : ℝ) • planeDir 0 = dict.lift a z + (m : ℝ) • planeDir 0 :=
        hm'.symm.trans hm2
      show y1 = dict.lift a z + ((m - m' : ℤ) : ℝ) • planeDir 0
      push_cast
      rw [sub_smul, ← add_sub_assoc, ← h3, add_sub_cancel_right]
    have R0 := hz1 0 b (by rwa [shift_zero_int])
    rw [shift_zero_int] at R0
    have hy1s : y1 ∈ (reg dict b).strip := (endD dict b).collar_sub hy1
    have Rk := hz1 (m - m') b (by rwa [← e])
    rw [← e] at Rk
    have hfund : h b (fund (dict.lift a z)) = h b (dict.lift a z) := R0.1 _
    have hy1h : h b y1 = h b (dict.lift a z) := by
      rw [e]
      exact R0.1 _
    have hF : fr.Fr b (dict.lift a z) = fr.Fr b y1 := by rw [e, Fr_shift]
    have hfr : fr.Fr b y1 (h b y1) =
        fr.P c ((endD dict b).change y1) ((fr.M b y1).mulVec (h b y1)) := by
      rw [← fr.collar b y1 hy1 (h b y1), ContinuousLinearEquiv.apply_symm_apply]
    obtain ⟨hcomp, hcoc⟩ := hz2 c hov
    rw [hchg] at hcomp hcoc
    rw [glueSec_strip fr s h hb, hF, hfund, ← hy1h, hfr, ← Rk.2 hy1, hcomp, hcoc]
  · push_neg at hstr
    have hnot : ∀ b, fund (dict.lift a z) ∉ (reg dict b).strip := fun b hb =>
      hstr b ((strip_shift dict b _ _).1 hb)
    have hcp : CorePoint (dict := dict) (fund (dict.lift a z)) :=
      ⟨(a, z, -⌊dict.lift a z 0⌋), hzT, rfl⟩
    have hval : glueSec fr s h (dict.lift a z) =
        fr.P hcp.choose.1 hcp.choose.2.1 (s hcp.choose.1 hcp.choose.2.1) := by
      unfold glueSec glueRaw
      rw [if_neg (hnot true), if_neg (hnot false), dif_pos hcp]
    rw [hval]
    obtain ⟨hz'T, hz'e⟩ := hcp.choose_spec
    generalize hcp.choose = p at hz'T hz'e ⊢
    obtain ⟨a', z', n⟩ := p
    change z' ∈ D.puncturedTarget a' at hz'T
    change shift (-⌊dict.lift a z 0⌋) (dict.lift a z) = shift n (dict.lift a' z') at hz'e
    show fr.P a' z' (s a' z') = fr.P a z (s a z)
    have hex : ∃ m : ℤ, dict.lift a z = dict.lift a' z' + (m : ℝ) • planeDir 0 := by
      refine ⟨n - -⌊dict.lift a z 0⌋, ?_⟩
      have h3 := congrArg (shift ⌊dict.lift a z 0⌋) hz'e
      rw [shift_shift_neg, shift_shift] at h3
      rw [sub_neg_eq_add, add_comm n]
      exact h3
    have hinj := dict.lift_inj a a' z hzT z' hz'T hex
    have hsrc : (D.S.chart a).symm z ∈ (D.S.chart a').source :=
      hinj ▸ (D.S.chart a').map_target hz'T.1
    have hz' : D.S.chart a' ((D.S.chart a).symm z) = z' := by
      rw [hinj, (D.S.chart a').right_inv hz'T.1]
    have hov : z ∈ D.puncturedOverlap a a' := ⟨⟨hzT.1, hsrc⟩, hzT.2⟩
    obtain ⟨hcomp, hcoc⟩ := hz2 a' hov
    rw [hz'] at hcomp hcoc
    rw [hcomp, hcoc]

/-- The glued section is locally Sobolev in every patch. -/
theorem glueSec_local (hA : D.Admissible k δb δm) (m : ℕ)
    (hs : D.IsPuncturedCompatible fr.T s)
    (hsW : ∀ a i, IsChartSobolev (D.puncturedCore a) m 2 (fun y => s a y i))
    (hper : ∀ b, ∀ᵐ y : PlaneCoord, y ∈ (reg dict b).strip → ∀ n : ℤ, h b (shift n y) = h b y)
    (hcol : ∀ b, ∀ᵐ y ∂(volume.restrict (endD dict b).collar),
      s (endD dict b).chartIdx ((endD dict b).change y) = (fr.M b y).mulVec (h b y))
    (hloc : ∀ b, ∀ y0 ∈ (reg dict b).strip, ∃ V : Set PlaneCoord, IsOpen V ∧ y0 ∈ V ∧
      V ⊆ (reg dict b).strip ∧ ∀ i, IsChartSobolev V m 2 (fun y => h b y i))
    (Q : FloerPatch X) : IsChartSobolevVec Q.region m 2 (Q.expr (glueSec fr s h)) := by
  intro i
  refine sob_local Q.isOpen_region Q.isCompact_closure fun z0 hz0 => ?_
  have hsrc : X.liftMap z0 ∈ (extChartAt X.target.I Q.base).source := Q.inPatch hz0
  by_cases hstr : ∃ b, z0 ∈ (reg dict b).strip
  · obtain ⟨b, hb⟩ := hstr
    obtain ⟨V, hV, hzV, hVs, hh⟩ := hloc b z0 hb
    obtain ⟨U, hUo, hUm, hC, -⟩ := coord_inverse Q (fr.Fr b) id (isOpen_reg_strip dict b)
      (continuous_liftMap X).continuousOn (fr.smoothFr b)
    have hzU : z0 ∈ U := (hUm z0).2 ⟨hb, hsrc⟩
    obtain ⟨r, hr, hball⟩ := exists_ball (hV.inter hUo) ⟨hzV, hzU⟩
    have hsub : Metric.ball z0 r ⊆ V ∩ U :=
      (Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall (by linarith))).trans hball
    refine ⟨Metric.ball z0 r, Metric.isOpen_ball, Metric.mem_ball_self hr,
      fun y => coordCLM Q y (fr.Fr b y) (h b y) i, ?_, ?_⟩
    · exact sob_clm (hV.inter hUo) Metric.isOpen_ball (relCompact_ball hr hball)
        (fun y => coordCLM Q y (fr.Fr b y)) (fun n => (hC n).mono inter_subset_right)
        (fun j => sob_restrict hV Metric.isOpen_ball (hsub.trans inter_subset_left) (hh j)) i
    · refine (ae_restrict_iff' (Metric.isOpen_ball.measurableSet.inter
        Q.isOpen_region.measurableSet)).2 ?_
      filter_upwards [hper b] with y hy hyV
      have hys : y ∈ (reg dict b).strip := hVs (hsub hyV.1).1
      rw [expr_eq_coord Q (glueSec fr s h) y (fr.Fr b y) (h b y)]
      rw [glueSec_strip fr s h hys, show h b (fund y) = h b y from hy hys _]
  · push_neg at hstr
    obtain ⟨n, hn⟩ := dict.cover z0
    rcases hn with ⟨a, z1, hz1, hl⟩ | ⟨b, hb⟩
    swap
    · exact absurd ((strip_shift dict b n z0).1 hb) (hstr b)
    have hU := hA.isOpen_puncturedTarget a
    have hz1T : z1 ∈ D.puncturedTarget a :=
      ⟨(D.S.relCompact_core a).2 (subset_closure hz1.1), hz1.2⟩
    obtain ⟨L, hz1L⟩ := exists_localLift hU (dict.smooth_lift a) (dict.lift_diffeo a) hz1T
    obtain ⟨j, hj⟩ := L.lift_eq z1 hz1L
    have hfz : L.f z1 = shift (n - j) z0 := by
      have h3 : shift j (L.f z1) = shift n z0 := hj.symm.trans hl
      have h4 := congrArg (shift (-j)) h3
      rw [shift_neg_shift, shift_shift, add_comm] at h4
      exact h4
    set L2 := (L.translate (j - n)).restrict (D.puncturedCore a) (hA.isOpen_puncturedCore a)
      (D.puncturedCore a) inter_subset_left with hL2
    have hz1V : z1 ∈ L2.V := ⟨hz1, hz1L⟩
    have hz0f : L2.f z1 = z0 := by
      show shift (j - n) (L.f z1) = z0
      rw [hfz, shift_shift, show j - n + (n - j) = 0 by ring, shift_zero_int]
    have hz0img : z0 ∈ L2.f '' L2.V := ⟨z1, hz1V, hz0f⟩
    have hgz0 : L2.g z0 = z1 := by rw [← hz0f, L2.left_inv hz1V]
    have hsubU : L2.V ⊆ D.puncturedTarget a := fun w hw => by
      have hw' : w ∈ D.puncturedCore a := hw.1
      exact ⟨(D.S.relCompact_core a).2 (subset_closure hw'.1), hw'.2⟩
    obtain ⟨U, hUo, hUm, hC, -⟩ := coord_inverse Q (fr.P a) (dict.lift a) hU
      (continuousOn_liftMap_lift (dict.smooth_lift a)) (fr.smoothP a)
    have hliftsrc : X.liftMap (dict.lift a z1) = X.liftMap z0 := by
      rw [hl, show z0 + (n : ℝ) • planeDir 0 = shift n z0 from rfl, liftMap_shift]
    have hz1U : z1 ∈ U := (hUm z1).2 ⟨hz1T, by rw [hliftsrc]; exact hsrc⟩
    have hVo : IsOpen (L2.V ∩ U) := L2.isOpen_V.inter hUo
    obtain ⟨r, hr, hball⟩ := exists_ball hVo ⟨hz1V, hz1U⟩
    have hsub : Metric.ball z1 r ⊆ L2.V ∩ U :=
      (Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall (by linarith))).trans hball
    set G : PlaneCoord → ℝ := fun z => coordCLM Q (dict.lift a z) (fr.P a z) (s a z) i with hG
    have hGs : IsChartSobolev (Metric.ball z1 r) m 2 G :=
      sob_clm hVo Metric.isOpen_ball (relCompact_ball hr hball)
        (fun z => coordCLM Q (dict.lift a z) (fr.P a z)) (fun t => (hC t).mono inter_subset_right)
        (fun t => sob_restrict (hA.isOpen_puncturedCore a) Metric.isOpen_ball
          (hsub.trans fun w hw => hw.1.1) (hsW a t)) i
    obtain ⟨V, hV, hzV, hVU, hmaps, hcomp⟩ := sob_comp L2.isOpen_image L2.contDiffOn_top_g
      (fun w hw => L2.bij_g hw) hz0img Metric.isOpen_ball
      (show L2.g z0 ∈ Metric.ball z1 r by rw [hgz0]; exact Metric.mem_ball_self hr)
    refine ⟨V, hV, hzV, fun y => G (L2.g y), hcomp m G hGs, ?_⟩
    have hK := glueSec_lift fr s h hA hs hper hcol a
    have hQ := ae_lift_image hU (dict.smooth_lift a) (dict.lift_diffeo a) hK
    refine (ae_restrict_iff' (hV.measurableSet.inter Q.isOpen_region.measurableSet)).2 ?_
    filter_upwards [hQ] with y hy hyV
    have hyi : y ∈ L2.f '' L2.V := hVU hyV.1
    have hgy : L2.g y ∈ L2.V := L2.g_mem hyi
    obtain ⟨t, ht⟩ := L2.lift_g hyi
    have hval := hy (L2.g y) (hsubU hgy) (-t) (by rw [ht, shift_neg_shift])
    rw [ht, glueSec_shift] at hval
    have hlm : X.liftMap y = X.liftMap (dict.lift a (L2.g y)) := by rw [ht, liftMap_shift]
    show Q.expr (glueSec fr s h) y i =
      coordCLM Q (dict.lift a (L2.g y)) (fr.P a (L2.g y)) (s a (L2.g y)) i
    rw [expr_eq_coord Q (glueSec fr s h) y (fr.P a (L2.g y)) (s a (L2.g y)) hval,
      coordCLM_congr Q hlm]

/-! ### From a section to a tuple -/

variable (ξ : FloerAlong X)

/-- The frame coefficients of a section in the core charts. -/
def coreCoeff : SectionFamily D.A ι := fun a z => (fr.P a z).symm (ξ (dict.lift a z))

/-- The frame coefficients of a section on the end `b`. -/
def endCoeff (b : Bool) : PlaneCoord → ι → ℝ := fun y => (fr.Fr b y).symm (ξ y)

variable {ξ}

theorem endCoeff_local {m : ℕ} (hξ : X.IsLocalSobolev m ξ) (b : Bool) (y0 : PlaneCoord)
    (hy0 : y0 ∈ (reg dict b).strip) :
    ∃ V : Set PlaneCoord, IsOpen V ∧ y0 ∈ V ∧ V ⊆ (reg dict b).strip ∧
      ∀ i, IsChartSobolev V m 2 (fun y => endCoeff fr ξ b y i) := by
  obtain ⟨Q, hQz, hQb⟩ := exists_patch X y0
  obtain ⟨U, hUo, hUm, -, B, hB, hBC⟩ := coord_inverse Q (fr.Fr b) id (isOpen_reg_strip dict b)
    (continuous_liftMap X).continuousOn (fr.smoothFr b)
  have hsrc : X.liftMap y0 ∈ (extChartAt X.target.I Q.base).source := by
    rw [hQb]
    haveI := X.target.σ.manifold
    exact mem_extChartAt_source (I := X.target.I) _
  have hzU : y0 ∈ U := (hUm y0).2 ⟨hy0, hsrc⟩
  obtain ⟨r, hr, hball⟩ := exists_ball (Q.isOpen_region.inter hUo) ⟨hQz, hzU⟩
  have hsub : Metric.ball y0 r ⊆ Q.region ∩ U :=
    (Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (by linarith))).trans hball
  refine ⟨Metric.ball y0 r, Metric.isOpen_ball, Metric.mem_ball_self hr,
    fun y hy => ((hUm y).1 (hsub hy).2).1, fun i => ?_⟩
  have h1 : IsChartSobolev (Metric.ball y0 r) m 2 (fun y => B y (Q.expr ξ y) i) :=
    sob_clm (Q.isOpen_region.inter hUo) Metric.isOpen_ball (relCompact_ball hr hball) B
      (fun n => (hB n).mono inter_subset_right)
      (fun j => sob_restrict Q.isOpen_region Metric.isOpen_ball
        (hsub.trans inter_subset_left) (hξ Q j)) i
  refine sob_ae Metric.isOpen_ball h1 ((ae_restrict_iff' Metric.isOpen_ball.measurableSet).2
    (Eventually.of_forall fun y hy => ?_))
  have he : Q.expr ξ y = coordCLM Q y (fr.Fr b y) (endCoeff fr ξ b y) :=
    expr_eq_coord Q ξ y _ _ ((fr.Fr b y).apply_symm_apply _).symm
  show B y (Q.expr ξ y) i = endCoeff fr ξ b y i
  rw [he]
  exact congrFun (hBC y (hsub hy).2 _) i

theorem ae_periodic_lift (hA : D.Admissible k δb δm) (hp : IsPeriodicAE ξ) (a : D.A) :
    ∀ᵐ z ∂(volume.restrict (D.puncturedTarget a)), ∀ n : ℤ,
      ξ (shift n (dict.lift a z)) = ξ (dict.lift a z) := by
  have h := ae_comp_lift (hA.isOpen_puncturedTarget a) (dict.smooth_lift a) (dict.lift_diffeo a)
    (ae_periodic_shift hp)
  filter_upwards [h] with z hz n
  have h0 := hz 0 n
  rwa [shift_zero_int] at h0

theorem coreCoeff_near (hA : D.Admissible k δb δm) {m : ℕ} (hp : IsPeriodicAE ξ)
    (hξ : X.IsLocalSobolev m ξ) (a : D.A) (z0 : PlaneCoord) (hz0 : z0 ∈ D.puncturedTarget a) :
    ∃ V : Set PlaneCoord, IsOpen V ∧ z0 ∈ V ∧ V ⊆ D.puncturedTarget a ∧
      ∀ i, IsChartSobolev V m 2 (fun z => coreCoeff fr ξ a z i) := by
  have hU := hA.isOpen_puncturedTarget a
  obtain ⟨L, hzL⟩ := exists_localLift hU (dict.smooth_lift a) (dict.lift_diffeo a) hz0
  obtain ⟨Q, hQz, hQb⟩ := exists_patch X (L.f z0)
  obtain ⟨U, hUo, hUm, -, B, hB, hBC⟩ := coord_inverse Q (fr.P a) (dict.lift a) hU
    (continuousOn_liftMap_lift (dict.smooth_lift a)) (fr.smoothP a)
  have hliftf : ∀ z ∈ L.V, X.liftMap (L.f z) = X.liftMap (dict.lift a z) := by
    intro z hz
    obtain ⟨j, hj⟩ := L.lift_eq z hz
    rw [hj, liftMap_shift]
  have hsrc : X.liftMap (L.f z0) ∈ (extChartAt X.target.I Q.base).source := by
    rw [hQb]
    haveI := X.target.σ.manifold
    exact mem_extChartAt_source (I := X.target.I) _
  have hzU : z0 ∈ U := (hUm z0).2 ⟨hz0, by rw [← hliftf z0 hzL]; exact hsrc⟩
  obtain ⟨V1, hV1, hzV1, hV1L, -, hcomp⟩ := sob_comp L.isOpen_V L.contDiffOn_top_f
    (fun w hw => L.bij_f hw) hzL Q.isOpen_region hQz
  have hVo : IsOpen (V1 ∩ U) := hV1.inter hUo
  obtain ⟨r, hr, hball⟩ := exists_ball hVo ⟨hzV1, hzU⟩
  have hsub : Metric.ball z0 r ⊆ V1 ∩ U :=
    (Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (by linarith))).trans hball
  refine ⟨Metric.ball z0 r, Metric.isOpen_ball, Metric.mem_ball_self hr,
    fun z hz => ((hUm z).1 (hsub hz).2).1, fun i => ?_⟩
  have h1 : IsChartSobolev (Metric.ball z0 r) m 2
      (fun z => B z (Q.expr ξ (L.f z)) i) :=
    sob_clm hVo Metric.isOpen_ball (relCompact_ball hr hball) B
      (fun n => (hB n).mono inter_subset_right)
      (fun j => sob_restrict hV1 Metric.isOpen_ball (hsub.trans inter_subset_left)
        (hcomp m _ (hξ Q j))) i
  refine sob_ae Metric.isOpen_ball h1 ?_
  have hae := ae_periodic_lift (dict := dict) hA hp a
  have hsubT : Metric.ball z0 r ⊆ D.puncturedTarget a := fun z hz => ((hUm z).1 (hsub hz).2).1
  refine (ae_restrict_iff' Metric.isOpen_ball.measurableSet).2 ?_
  filter_upwards [(ae_restrict_iff' hU.measurableSet).1 hae] with z hz hzb
  have hzL' : z ∈ L.V := hV1L (hsub hzb).1
  obtain ⟨j, hj⟩ := L.lift_eq z hzL'
  have hf : ξ (L.f z) = ξ (dict.lift a z) := by
    have h := hz (hsubT hzb) (-j)
    rwa [show shift (-j) (dict.lift a z) = L.f z by rw [hj, shift_neg_shift]] at h
  have he : Q.expr ξ (L.f z) = coordCLM Q (dict.lift a z) (fr.P a z) (coreCoeff fr ξ a z) := by
    rw [expr_eq_coord Q ξ (L.f z) (fr.P a z) (coreCoeff fr ξ a z), coordCLM_congr Q (hliftf z hzL')]
    rw [hf]
    exact ((fr.P a z).apply_symm_apply _).symm
  show B z (Q.expr ξ (L.f z)) i = coreCoeff fr ξ a z i
  rw [he]
  exact congrFun (hBC z (hsub hzb).2 _) i

theorem coreCoeff_compat (hA : D.Admissible k δb δm) (hp : IsPeriodicAE ξ) :
    D.IsPuncturedCompatible fr.T (coreCoeff fr ξ) := by
  intro a b
  have hae := ae_periodic_lift (dict := dict) hA hp a
  have hae' : ∀ᵐ z ∂(volume.restrict (D.puncturedOverlap a b)), ∀ n : ℤ,
      ξ (shift n (dict.lift a z)) = ξ (dict.lift a z) :=
    ae_restrict_of_ae_restrict_of_subset
      (show D.puncturedOverlap a b ⊆ D.puncturedTarget a from fun _ hz => ⟨hz.1.1, hz.2⟩) hae
  filter_upwards [frame_cocycle fr a b, hae',
    ae_restrict_mem (measurableSet_overlap hA a b)] with z hcoc hper hz
  obtain ⟨j, hj⟩ := dict.lift_compat a b z hz
  have hj' : dict.lift b (D.S.chart b ((D.S.chart a).symm z)) = shift j (dict.lift a z) := hj
  show (fr.P b _).symm (ξ (dict.lift b _)) = _
  rw [hj', hper j]
  have h := hcoc (coreCoeff fr ξ a z)
  have h' : fr.P a z (coreCoeff fr ξ a z) = ξ (dict.lift a z) := (fr.P a z).apply_symm_apply _
  rw [h'] at h
  rw [← h, ContinuousLinearEquiv.symm_apply_apply]

theorem coreCoeff_collar (hA : D.Admissible k δb δm) (hp : IsPeriodicAE ξ) (b : Bool) :
    ∀ᵐ y ∂(volume.restrict (endD dict b).collar),
      coreCoeff fr ξ (endD dict b).chartIdx ((endD dict b).change y) =
        (fr.M b y).mulVec (endCoeff fr ξ b y) := by
  filter_upwards [ae_restrict_of_ae (ae_periodic_shift hp),
    ae_restrict_mem (endD dict b).isOpen_collar.measurableSet] with y hy hyc
  obtain ⟨j, hj⟩ := dict.collar_lift b y hyc
  have hj' : dict.lift (endD dict b).chartIdx ((endD dict b).change y) = shift j y := hj
  unfold coreCoeff
  rw [hj', hy j, ← fr.collar b y hyc]
  unfold endCoeff
  rw [ContinuousLinearEquiv.apply_symm_apply]

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge

end
