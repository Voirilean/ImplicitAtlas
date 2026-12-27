import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Presentation.Data

/-! The elliptic data of the cylinder on the sphere with two discs removed. -/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Presentation

open Set Filter MeasureTheory
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection
open scoped ContDiff Manifold Topology

variable {X : FloerCylinderInput} {R : ℝ}

/-! ### Smoothness of the core coefficients -/

theorem contDiffAt_lam (a : Bool) {w : PlaneCoord} (hw : w ≠ 0) : ContDiffAt ℝ ∞ (lam a) w := by
  have e : lam a = fun w => (kap a : ℂ) * (cxi w)⁻¹ := rfl
  rw [e]
  exact contDiffAt_const.mul ((contDiffAt_inv ℝ (cxi_ne hw)).comp w
    cxi.toContinuousLinearEquiv.contDiff.contDiffAt)

theorem contDiff_coreB (C : CylFrame X R) (Cn : FloerConnectionData X)
    (hu : ContMDiff 𝓘(ℝ, PlaneCoord) X.target.I ∞ X.liftMap) {r : ℝ} (hr : 0 < r) (a : Bool)
    (i j : Fin (2 * C.d)) : ContDiff ℝ ∞ (fun w => coreB C Cn r a w i j) := by
  refine contDiff_iff_contDiffAt.2 fun w => ?_
  by_cases hw : w = 0
  · subst hw
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : PlaneCoord) (show 0 < r / 4 by positivity)]
      with z hz
    have hz' : ‖z‖ ≤ r / 4 := le_of_lt (by simpa using hz)
    rw [coreB, cut_zero hr hz', zero_smul]
    rfl
  · have hl := contDiffAt_lam a hw
    have h1 : ∀ i j : Fin (2 * C.d), ContDiffAt ℝ ∞ (fun w => rhoM C.d (lam a w) i j) w := by
      intro i j
      simp only [rhoM, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      exact ((Complex.reCLM.contDiff.contDiffAt.comp w hl).mul contDiffAt_const).sub
        ((Complex.imCLM.contDiff.contDiffAt.comp w hl).mul contDiffAt_const)
    have h2 : ∀ i j : Fin (2 * C.d),
        ContDiffAt ℝ ∞ (fun w => matOf (Bc C Cn (liftC a w)) i j) w := fun i j =>
      contDiffAt_matOf C.d
        (contDiffAt_comp_liftC (Bc_per C Cn) a hw (contDiff_Bc C Cn hu).contDiffAt) i j
    simp only [coreB, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
    exact (contDiff_cut r).contDiffAt.mul (ContDiffAt.sum fun k _ => (h1 i k).mul (h2 k j))

/-! ### The data -/

section Model

variable (C : CylFrame X R) (Cn : FloerConnectionData X) {δ T' N : ℝ} (hN : 3 ≤ N) (reg : ℕ)
  (E : ∀ a, EndInput C δ T' a)

def cylD : CylindricalEllipticData (Fin (2 * C.d)) where
  Surf := PlaneCoord ⊕ Unit
  A := Bool
  S := sphSys N hN reg
  src := srcC C.d N hN reg
  tgt := tgtC C.d N hN reg
  op a := coreOp C Cn (r0 N) a
  E := Bool
  endData a := mkEnd C hN reg a (E a)

theorem mem_excised {y : PlaneCoord} (hy : ‖y‖ < rho N) (a : Bool) :
    (sphChart (rho N) (one_lt_rho hN) a).symm y ∈ (cylD C Cn hN reg E).excisedSurf ↔
      ‖y‖ ≤ r0 N ∨ (r0 N)⁻¹ ≤ ‖y‖ := by
  have hρ := one_lt_rho hN
  have hr0 := r0_pos N
  have hrρ : r0 N < rho N := lt_trans (r0_lt_one hN) hρ
  show (sphChart (rho N) hρ a).symm y ∈
    (⋃ e : Bool, (sphChart (rho N) hρ e).symm '' Metric.closedBall 0 (r0 N)) ↔ _
  rw [mem_iUnion]
  constructor
  · rintro ⟨e, z, hz, h⟩
    rw [mem_closedBall_zero_iff] at hz
    have hze : sphChart (rho N) hρ e ((sphChart (rho N) hρ e).symm z) = z :=
      sph_change_self _ hρ e (lt_of_le_of_lt hz hrρ)
    rw [h] at hze
    by_cases hae : a = e
    · subst hae
      rw [sph_change_self _ hρ a hy] at hze
      exact Or.inl (hze ▸ hz)
    · by_cases hy0 : y = 0
      · exact Or.inl (by rw [hy0, norm_zero]; exact hr0.le)
      · rw [sph_change_ne _ hρ hae hy0] at hze
        rw [← hze, norm_invc] at hz
        exact Or.inr ((inv_le (norm_pos_iff.2 hy0) hr0).1 hz)
  · rintro (h | h)
    · exact ⟨a, y, mem_closedBall_zero_iff.2 h, rfl⟩
    · have hy0 : y ≠ 0 := by
        rintro rfl
        rw [norm_zero] at h
        exact absurd (inv_pos.2 hr0) (not_lt.2 h)
      refine ⟨!a, invc y, ?_, ?_⟩
      · rw [mem_closedBall_zero_iff, norm_invc]
        exact (inv_le (norm_pos_iff.2 hy0) hr0).2 h
      · rw [sph_symm_ne _ hρ (!a) (invc_ne hy0), sph_symm_ne _ hρ a hy0]
        cases a <;> simp [invc_invc]

theorem punct_norm_lt {w : PlaneCoord} (hw : w ∈ punct N) : ‖w‖ < rho N :=
  lt_trans hw.2 (inv_r0_lt_rho N)

theorem punct_annulus {w : PlaneCoord} (hw : w ∈ punct N) : w ∈ annulus (rho N) := by
  refine ⟨lt_trans ?_ hw.1, punct_norm_lt hw⟩
  have hρ0 : 0 < rho N := Real.exp_pos _
  exact (inv_lt (r0_pos N) hρ0).1 (inv_r0_lt_rho N)

theorem punctT (a : Bool) : (cylD C Cn hN reg E).puncturedTarget a = punct N := by
  ext y
  show (y ∈ (sphChart (rho N) (one_lt_rho hN) a).target ∧
    (sphChart (rho N) (one_lt_rho hN) a).symm y ∉ (cylD C Cn hN reg E).excisedSurf) ↔
      y ∈ punct N
  rw [sphChart_target, mem_ball_zero_iff]
  constructor
  · rintro ⟨hy, h⟩
    rw [mem_excised C Cn hN reg E hy, not_or, not_le, not_le] at h
    exact h
  · intro hy
    refine ⟨punct_norm_lt hy, ?_⟩
    rw [mem_excised C Cn hN reg E (punct_norm_lt hy), not_or, not_le, not_le]
    exact hy

theorem punctO (a b : Bool) : (cylD C Cn hN reg E).puncturedOverlap a b = punct N := by
  ext y
  show (y ∈ ((sphChart (rho N) (one_lt_rho hN) a).symm.trans
      (sphChart (rho N) (one_lt_rho hN) b)).source ∧
    (sphChart (rho N) (one_lt_rho hN) a).symm y ∉ (cylD C Cn hN reg E).excisedSurf) ↔
      y ∈ punct N
  have key : ∀ y : PlaneCoord, ‖y‖ < rho N →
      ((sphChart (rho N) (one_lt_rho hN) a).symm y ∉ (cylD C Cn hN reg E).excisedSurf ↔
        y ∈ punct N) := by
    intro y hy
    rw [mem_excised C Cn hN reg E hy, not_or, not_le, not_le]
    rfl
  by_cases hab : a = b
  · subst hab
    rw [sph_overlap_self, mem_ball_zero_iff]
    constructor
    · rintro ⟨hy, h⟩
      exact (key y hy).1 h
    · exact fun hy => ⟨punct_norm_lt hy, (key y (punct_norm_lt hy)).2 hy⟩
  · rw [sph_overlap_ne _ _ hab]
    constructor
    · rintro ⟨hy, h⟩
      exact (key y hy.2).1 h
    · exact fun hy => ⟨punct_annulus hy, (key y (punct_norm_lt hy)).2 hy⟩

/-! ### Admissibility -/

theorem cyl_natural : (cylD C Cn hN reg E).OperatorIsNatural := by
  intro s hs hsm
  show ∀ a b : Bool, ∀ᵐ y ∂(volume.restrict ((cylD C Cn hN reg E).puncturedOverlap a b)),
    (coreOp C Cn (r0 N) b).applySmooth (s b)
        (sphChart (rho N) (one_lt_rho hN) b ((sphChart (rho N) (one_lt_rho hN) a).symm y)) =
      (tgtT C.d N hN reg a b ((sphChart (rho N) (one_lt_rho hN) a).symm y)).mulVec
        ((coreOp C Cn (r0 N) a).applySmooth (s a) y)
  intro a b
  have hsrc : ∀ᵐ y ∂(volume.restrict ((cylD C Cn hN reg E).puncturedOverlap a b)),
      s b (sphChart (rho N) (one_lt_rho hN) b ((sphChart (rho N) (one_lt_rho hN) a).symm y)) =
        (1 : Matrix (Fin (2 * C.d)) (Fin (2 * C.d)) ℝ).mulVec (s a y) := hs a b
  have hT : ∀ (c : Bool) (m : ℕ), ContDiffOn ℝ m (s c) (punct N) := fun c m =>
    (hsm c m).mono (punctT C Cn hN reg E c).symm.subset
  rw [punctO] at hsrc ⊢
  refine (ae_restrict_iff' (isOpen_punct N).measurableSet).2 (Eventually.of_forall fun y hy => ?_)
  have hy0 := punct_ne hy
  by_cases hab : a = b
  · subst hab
    rw [sph_change_self _ _ a (punct_norm_lt hy)]
    rw [show tgtT C.d N hN reg a a ((sphChart (rho N) (one_lt_rho hN) a).symm y) = 1 from
      if_pos rfl, Matrix.one_mulVec]
  · have hb : b = !a := by cases a <;> cases b <;> simp_all
    have hch : ∀ z ∈ punct N,
        sphChart (rho N) (one_lt_rho hN) b ((sphChart (rho N) (one_lt_rho hN) a).symm z) =
          invc z := fun z hz => sph_change_ne _ _ hab (punct_ne hz)
    have heq : EqOn (s a) (fun z => s b (invc z)) (punct N) := by
      refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ (isOpen_punct N)
        (hT a 0).continuousOn ?_
      · filter_upwards [hsrc, ae_restrict_mem (isOpen_punct N).measurableSet] with z hz hzm
        rw [hch z hzm, Matrix.one_mulVec] at hz
        exact hz.symm
      · refine (hT b 0).continuousOn.comp ?_ fun z hz => punct_invc hz
        exact fun z hz => (contDiffAt_invc (punct_ne hz)).continuousAt.continuousWithinAt
    have hev : s a =ᶠ[𝓝 y] fun z => s b (invc z) :=
      heq.eventuallyEq_of_mem ((isOpen_punct N).mem_nhds hy)
    set t : PlaneCoord → EuclideanSpace ℝ (Fin (2 * C.d)) := fun z => (eu C.d).symm (s b z)
      with ht
    have hsb : s b = fun z => eu C.d (t z) := by
      funext z
      exact ((eu C.d).apply_symm_apply _).symm
    have htd : DifferentiableAt ℝ t (invc y) := by
      have h : DifferentiableAt ℝ (s b) (invc y) :=
        ((hT b 1).contDiffAt ((isOpen_punct N).mem_nhds (punct_invc hy))).differentiableAt
          le_rfl
      exact (eu C.d).symm.differentiableAt.comp (invc y) h
    have h1 := core_invc C Cn (r0_pos N) a (s := t) hy0 (punct_half hy)
      (punct_half (punct_invc hy)) htd
    have h2 : (coreOp C Cn (r0 N) a).applySmooth (s a) y =
        (coreOp C Cn (r0 N) a).applySmooth (fun z => eu C.d (t (invc z))) y := by
      refine applySmooth_congr _ (hev.trans (Eventually.of_forall fun z => ?_))
      exact congrFun hsb (invc z)
    rw [hch y hy, h2, h1, ← hb, ← hsb]
    rw [show tgtT C.d N hN reg a b ((sphChart (rho N) (one_lt_rho hN) a).symm y) =
      rhoM C.d (-(cxi y) ^ 2) from by
        rw [tgtT, if_neg hab]
        show rhoM C.d (-(cxi (sphChart (rho N) (one_lt_rho hN) a
          ((sphChart (rho N) (one_lt_rho hN) a).symm y))) ^ 2) = _
        rw [sph_change_self _ _ a (punct_norm_lt hy)],
      Matrix.mulVec_mulVec, rhoM_mul]
    have h3 : -cxi y ^ 2 * -(cxi y ^ 2)⁻¹ = 1 := by
      rw [neg_mul_neg, mul_inv_cancel₀ (pow_ne_zero 2 (cxi_ne hy0))]
    rw [h3, rhoM_one, Matrix.one_mulVec]

theorem cyl_glue (hu : ContMDiff 𝓘(ℝ, PlaneCoord) X.target.I ∞ X.liftMap)
    (hTN : T' + 3 ≤ N) : (cylD C Cn hN reg E).EndOperatorsGlue := by
  intro e sc se hsc _ hcol y hy
  change Bool at e
  have hyc : y ∈ ((dirA e).region (stA N e)).collarStrip 1 := hy
  have hy1 : N - 1 < sg e * y 1 ∧ sg e * y 1 < N := by
    have h1 := hyc.1
    have h2 := hyc.2
    rw [dist_eq] at h1 h2
    constructor <;> linarith
  have hsc' : ∀ m : ℕ, ContDiffOn ℝ m sc (punct N) := fun m =>
    (hsc m).mono (punctT C Cn hN reg E e).symm.subset
  have hcp : chg e y ∈ punct N := chg_mem_punct hN e (by linarith) hy1.2
  set W : PlaneCoord → EuclideanSpace ℝ (Fin (2 * C.d)) := fun w => (eu C.d).symm (sc w) with hW
  have hscW : sc = fun w => eu C.d (W w) := by
    funext w
    exact ((eu C.d).apply_symm_apply _).symm
  have hWd : DifferentiableAt ℝ W (chg e y) := by
    have h : DifferentiableAt ℝ sc (chg e y) :=
      ((hsc' 1).contDiffAt ((isOpen_punct N).mem_nhds hcp)).differentiableAt le_rfl
    exact (eu C.d).symm.differentiableAt.comp (chg e y) h
  have hse : se =ᶠ[𝓝 y] fun z => eu C.d (W (chg e z)) := by
    filter_upwards [(CylinderRegion.isOpen_collarStrip _ 1).mem_nhds hyc] with z hz
    have h : sc (chg e z) = (1 : Matrix (Fin (2 * C.d)) (Fin (2 * C.d)) ℝ).mulVec (se z) :=
      hcol z hz
    rw [Matrix.one_mulVec] at h
    rw [← h]
    exact ((eu C.d).apply_symm_apply _).symm
  show (coreOp C Cn (r0 N) e).applySmooth sc (chg e y) =
    (rhoM C.d (lam e (chg e y))).mulVec ((endOp C.d (E e).pack.S).applySmooth se y)
  rw [applySmooth_congr _ hse, end_apply C.d _ (fun z => W (chg e z)) y, hscW,
    core_apply C Cn (r0 N) e W (chg e y), coreB_eu C Cn (r0_pos N) e (punct_half hcp), rhoM_eu,
    ← map_add]
  refine congrArg (eu C.d) ?_
  have hch : DifferentiableAt ℝ (chg e) y :=
    ((contDiff_chg e).differentiable (by exact_mod_cast le_top)).differentiableAt
  have hD : fderiv ℝ (fun z => W (chg e z)) y =
      (fderiv ℝ W (chg e y)).comp (fderiv ℝ (chg e) y) := fderiv.comp y hWd hch
  have hB : Bc C Cn (liftC e (chg e y)) = Bc C Cn y := per_liftC_chg (Bc_per C Cn) e y
  have hBt : Bc C Cn y (W (chg e y)) =
      (-(1 / 2) : ℝ) • JmL C.d ((E e).pack.S (y 0) (W (chg e y))) :=
    Bc_tail C Cn hu (E e) (by linarith [hy1.1]) _
  rw [hB, hBt, hD]
  simp only [ContinuousLinearMap.comp_apply]
  rw [fderiv_chg_e1, fderiv_chg_e0, conf_mul, rhoE_add, rhoE_rhoE,
    mul_inv_cancel₀ (lam_ne e (chg_ne e y)), rhoE_one]

theorem filled_sub (hTN : (0 : ℝ) < N - 1) (e : Bool) :
    (mkEnd C hN reg e (E e)).filledDisc ⊆ Metric.ball 0 1 := by
  rintro w (hw | ⟨y, hy, rfl⟩)
  · have h : ‖w‖ ≤ r0 N := mem_closedBall_zero_iff.1 hw
    exact mem_ball_zero_iff.2 (lt_of_le_of_lt h (r0_lt_one hN))
  · have hyc : y ∈ ((dirA e).region (stA N e)).collarStrip 1 := hy
    have h1 := hyc.1
    rw [dist_eq] at h1
    refine mem_ball_zero_iff.2 (norm_chg_lt_one (N := N) e ?_)
    linarith

theorem cyl_disjoint : Pairwise fun e₁ e₂ =>
    Disjoint ((cylD C Cn hN reg E).endData e₁).filledDiscSurf
      ((cylD C Cn hN reg E).endData e₂).filledDiscSurf := by
  intro a b hab
  change Bool at a b
  have hρ := one_lt_rho hN
  refine disjoint_left.2 fun x hx hx' => ?_
  obtain ⟨z, hz, rfl⟩ := hx
  obtain ⟨z', hz', h⟩ := hx'
  change (sphChart (rho N) hρ b).symm z' = (sphChart (rho N) hρ a).symm z at h
  have hz1 := mem_ball_zero_iff.1 (filled_sub C hN reg E (by linarith) a hz)
  have hz1' := mem_ball_zero_iff.1 (filled_sub C hN reg E (by linarith) b hz')
  have key : ∀ (a b : Bool), a ≠ b → ∀ z z' : PlaneCoord, z ≠ 0 → ‖z‖ < 1 → ‖z'‖ < 1 →
      (sphChart (rho N) hρ b).symm z' = (sphChart (rho N) hρ a).symm z → False := by
    intro a b hab z z' hz0 hz hz' h
    have h1 : sphChart (rho N) hρ b ((sphChart (rho N) hρ a).symm z) = invc z :=
      sph_change_ne _ _ hab hz0
    rw [← h, sph_change_self _ hρ b (lt_trans hz' hρ)] at h1
    rw [h1, norm_invc] at hz'
    exact absurd hz' (not_lt.2 (one_lt_inv (norm_pos_iff.2 hz0) hz).le)
  by_cases hz0 : z = 0
  · by_cases hz0' : z' = 0
    · rw [hz0, hz0'] at h
      cases a <;> cases b <;> simp [sph_symm_false, sph_symm_true] at h hab
    · exact key b a (Ne.symm hab) z' z hz0' hz1' hz1 h.symm
  · exact key a b hab z z' hz0 hz1 hz1' h

theorem cyl_separated : (sphSys N hN reg).IsSeparatedAtlas := by
  intro a b
  have hρ := one_lt_rho hN
  change IsClosed {p : (sphChart (rho N) hρ a).target × (sphChart (rho N) hρ b).target |
    (sphChart (rho N) hρ a).symm p.1 = (sphChart (rho N) hρ b).symm p.2}
  have hv : ∀ (c : Bool) (p : (sphChart (rho N) hρ c).target), ‖(p : PlaneCoord)‖ < rho N := by
    intro c p
    have key : ∀ q, q ∈ (sphChart (rho N) hρ c).target → ‖(q : PlaneCoord)‖ < rho N := by
      intro q h
      rw [sphChart_target] at h
      exact mem_ball_zero_iff.1 h
    exact key _ p.2
  by_cases hab : a = b
  · subst hab
    have e : {p : (sphChart (rho N) hρ a).target × (sphChart (rho N) hρ a).target |
        (sphChart (rho N) hρ a).symm p.1 = (sphChart (rho N) hρ a).symm p.2} =
        {p | (p.1 : PlaneCoord) = (p.2 : PlaneCoord)} := by
      ext p
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have h' := congrArg (sphChart (rho N) hρ a) h
        rwa [sph_change_self _ hρ a (hv a p.1), sph_change_self _ hρ a (hv a p.2)] at h'
      · show (sphChart (rho N) hρ a).symm p.1 = (sphChart (rho N) hρ a).symm p.2
        rw [show (p.1 : PlaneCoord) = p.2 from h]
    rw [e]
    exact isClosed_eq (continuous_subtype_val.comp continuous_fst)
      (continuous_subtype_val.comp continuous_snd)
  · have e : {p : (sphChart (rho N) hρ a).target × (sphChart (rho N) hρ b).target |
        (sphChart (rho N) hρ a).symm p.1 = (sphChart (rho N) hρ b).symm p.2} =
        {p | cxi (p.1 : PlaneCoord) * cxi (p.2 : PlaneCoord) = 1} := by
      ext p
      refine ⟨fun h => ?_, fun h => ?_⟩
      · change (sphChart (rho N) hρ a).symm p.1 = (sphChart (rho N) hρ b).symm p.2 at h
        have ha : (sphChart (rho N) hρ a).symm p.1 ∈ (sphChart (rho N) hρ a).source :=
          (sphChart (rho N) hρ a).map_target p.1.2
        have hb : (sphChart (rho N) hρ a).symm p.1 ∈ (sphChart (rho N) hρ b).source := by
          rw [h]
          exact (sphChart (rho N) hρ b).map_target p.2.2
        have h' : cxi (sphChart (rho N) hρ a ((sphChart (rho N) hρ a).symm p.1)) *
            cxi (sphChart (rho N) hρ b ((sphChart (rho N) hρ a).symm p.1)) = 1 :=
          sph_chart_mul hN reg hab ha hb
        rw [sph_change_self _ hρ a (hv a p.1)] at h'
        rw [h, sph_change_self _ hρ b (hv b p.2)] at h'
        exact h'
      · change cxi (p.1 : PlaneCoord) * cxi (p.2 : PlaneCoord) = 1 at h
        have h1 : (p.1 : PlaneCoord) ≠ 0 := by
          intro h0
          rw [h0, map_zero, zero_mul] at h
          exact zero_ne_one h
        have h2 : (p.2 : PlaneCoord) = invc p.1 := by
          apply cxi.injective
          rw [cxi_invc]
          exact eq_inv_of_mul_eq_one_right h
        show (sphChart (rho N) hρ a).symm p.1 = (sphChart (rho N) hρ b).symm p.2
        rw [h2, sph_symm_ne _ hρ a h1, sph_symm_ne _ hρ b (invc_ne h1)]
        cases a <;> cases b <;> simp [invc_invc] at hab ⊢
    rw [e]
    exact isClosed_eq ((cxi.continuous.comp (continuous_subtype_val.comp continuous_fst)).mul
      (cxi.continuous.comp (continuous_subtype_val.comp continuous_snd))) continuous_const

theorem cylD_admissible (hu : ContMDiff 𝓘(ℝ, PlaneCoord) X.target.I ∞ X.liftMap)
    (hTN : T' + 3 ≤ N) {k : ℕ} (hk : 6 ≤ k) (hδ : 0 < δ) (hδ1 : δ < 1) :
    (cylD C Cn hN reg E).Admissible k (1 / 2) δ where
  order := hk
  openOverlaps a b := by
    change Bool at a b
    change IsOpen ((sphChart (rho N) (one_lt_rho hN) a).symm.trans
      (sphChart (rho N) (one_lt_rho hN) b)).source
    by_cases hab : a = b
    · subst hab
      rw [sph_overlap_self]
      exact Metric.isOpen_ball
    · rw [sph_overlap_ne _ _ hab]
      exact isOpen_annulus _
  smoothAtlas m a b := (sphSys N hN m).contDiffOn_change a b
  separatedAtlas := cyl_separated hN reg
  smoothSrc m a b := (srcC C.d N hN m).contDiffOn_trans a b
  smoothTgt m a b := (tgtC C.d N hN m).contDiffOn_trans a b
  core_elliptic a := by
    refine ⟨fun d i j m => contDiffOn_const, fun i j m => ?_, fun x _ ξ hξ => ?_⟩
    · exact ((contDiff_coreB C Cn hu (r0_pos N) a i j).of_le
        (by exact_mod_cast le_top)).contDiffOn
    · change Bool at a
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      have e : (coreOp C Cn (r0 N) a).symbol x ξ =
          ξ 0 • ((1 / 2 : ℝ) • (1 : Matrix (Fin (2 * C.d)) (Fin (2 * C.d)) ℝ)) +
            ξ 1 • ((1 / 2 : ℝ) • Jm C.d) := by
        unfold ChartFirstOrder.symbol
        rw [Fin.sum_univ_two]
        simp only [coreOp, if_true, if_neg h10]
      show Function.Bijective ((coreOp C Cn (r0 N) a).symbol x ξ).mulVec
      rw [e]
      exact core_symbol C.d hξ
  natural := cyl_natural C Cn hN reg E
  glue_natural := cyl_glue C Cn hN reg E hu hTN
  ends a := mkEnd_admissible C hN reg a (E a) k (1 / 2)
  ends_disjoint := cyl_disjoint C Cn hN reg E
  weights := by
    refine ⟨by norm_num, ⟨hδ, hδ1⟩, fun e => ?_⟩
    rcases e with ⟨e, _⟩
    exact (E e).pack.lt_gap

end Model

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Presentation
end
