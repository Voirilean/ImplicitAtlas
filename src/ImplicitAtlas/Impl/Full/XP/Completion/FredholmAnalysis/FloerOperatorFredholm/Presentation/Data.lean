import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Presentation.Operator

/-! The cylindrical elliptic data of the cylinder, and its admissibility. -/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Presentation

open Set Filter MeasureTheory
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection
open scoped ContDiff Manifold Topology

variable {X : FloerCylinderInput} {R : ℝ}

/-! ### The two asymptotic ends of the cylinder -/

/-- Beyond `T'` in the direction of the pole `a` the cylinder follows the end `p`. -/
structure Tail (C : CylFrame X R) (p : FloerEnd X.target) (a : Bool) (T' sref : ℝ) : Prop where
  lift : ∀ w : PlaneCoord, T' < sg a * w 1 → X.liftMap w = p.loop (w 0 : FloerTime)
  frame : ∀ w : PlaneCoord, T' < sg a * w 1 → efr C w = efr C (pt (w 0) sref)
  ham : ∀ w : PlaneCoord, T' < sg a * w 1 → X.path.H (w 1) = p.H

structure EndInput (C : CylFrame X R) (δ T' : ℝ) (a : Bool) : Type 1 where
  p : FloerEnd X.target
  J : AlmostComplexStructure X.target.I X.target.M
  sref : ℝ
  pack : EndPack C p J sref δ
  tail : Tail C p a T' sref

theorem isOpen_tail (a : Bool) (T' : ℝ) : IsOpen {w : PlaneCoord | T' < sg a * w 1} :=
  isOpen_lt continuous_const (continuous_const.mul (contDiff_coord 1).continuous)

theorem Bc_tail (C : CylFrame X R) (Cn : FloerConnectionData X)
    (hu : ContMDiff 𝓘(ℝ, PlaneCoord) X.target.I ∞ X.liftMap) {δ T' : ℝ} {a : Bool}
    (E : EndInput C δ T' a) {y : PlaneCoord} (hy : T' < sg a * y 1)
    (v : EuclideanSpace ℝ (Fin (2 * C.d))) :
    Bc C Cn y v = (-(1 / 2) : ℝ) • JmL C.d (E.pack.S (y 0) v) := by
  rw [neg_smul]
  exact Bc_end C Cn hu E.pack (isOpen_tail a T') E.tail.lift E.tail.frame E.tail.ham y hy v

/-! ### The atlas -/

/-- The radius of the excised discs. -/
def r0 (N : ℝ) : ℝ := Real.exp (-(2 * Real.pi * N))

/-- The radius of the polar charts. -/
def rho (N : ℝ) : ℝ := Real.exp (2 * Real.pi * (N + 2))

theorem r0_pos (N : ℝ) : 0 < r0 N := Real.exp_pos _

theorem r0_lt_one {N : ℝ} (hN : 3 ≤ N) : r0 N < 1 :=
  Real.exp_lt_one_iff.2 (neg_neg_of_pos (mul_pos (mul_pos two_pos Real.pi_pos) (by linarith)))

theorem two_lt_rho {N : ℝ} (hN : 3 ≤ N) : 2 < rho N := by
  have h1 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have h2 := Real.add_one_le_exp (2 * Real.pi * (N + 2))
  have h3 : 1 < 2 * Real.pi * (N + 2) := by nlinarith
  unfold rho
  linarith

theorem one_lt_rho {N : ℝ} (hN : 3 ≤ N) : 1 < rho N :=
  lt_trans one_lt_two (two_lt_rho hN)

theorem inv_r0_lt_rho (N : ℝ) : (r0 N)⁻¹ < rho N := by
  unfold r0 rho
  rw [← Real.exp_neg, neg_neg]
  refine Real.exp_lt_exp.2 ?_
  have := Real.pi_pos
  nlinarith

/-- The punctured chart. -/
def punct (N : ℝ) : Set PlaneCoord := {w | r0 N < ‖w‖ ∧ ‖w‖ < (r0 N)⁻¹}

theorem isOpen_punct (N : ℝ) : IsOpen (punct N) :=
  (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)

theorem punct_ne {N : ℝ} {w : PlaneCoord} (hw : w ∈ punct N) : w ≠ 0 := by
  rintro rfl
  have h := hw.1
  rw [norm_zero] at h
  exact absurd (r0_pos N) (not_lt.2 h.le)

theorem punct_invc {N : ℝ} {w : PlaneCoord} (hw : w ∈ punct N) : invc w ∈ punct N := by
  have h0 : 0 < ‖w‖ := norm_pos_iff.2 (punct_ne hw)
  refine ⟨?_, ?_⟩ <;> rw [norm_invc]
  · have := inv_lt_inv_of_lt h0 hw.2
    rwa [inv_inv] at this
  · exact inv_lt_inv_of_lt (r0_pos N) hw.1

theorem punct_half {N : ℝ} {w : PlaneCoord} (hw : w ∈ punct N) : r0 N / 2 ≤ ‖w‖ :=
  le_trans (half_le_self (r0_pos N).le) hw.1.le

def sphSys (N : ℝ) (hN : 3 ≤ N) (reg : ℕ) : ChartSystem (PlaneCoord ⊕ Unit) Bool where
  chart := sphChart (rho N) (one_lt_rho hN)
  isOpen_target a := by
    rw [sphChart_target]
    exact Metric.isOpen_ball
  cover := by
    rintro (z | u)
    · by_cases h : ‖z‖ < rho N
      · exact ⟨false, (sph_mem_source _ _ false z).2 h⟩
      · refine ⟨true, (sph_mem_source _ _ true z).2 ?_⟩
        have h1 : (rho N)⁻¹ < 1 := inv_lt_one (one_lt_rho hN)
        show (rho N)⁻¹ < ‖z‖
        linarith [one_lt_rho hN, not_lt.1 h]
    · exact ⟨true, Or.inr rfl⟩
  core _ := Metric.ball 0 2
  isOpen_core _ := Metric.isOpen_ball
  relCompact_core a := by
    refine ⟨?_, ?_⟩ <;> rw [closure_ball (0 : PlaneCoord) (two_ne_zero' ℝ)]
    · exact isCompact_closedBall _ _
    · rw [sphChart_target]
      exact Metric.closedBall_subset_ball (two_lt_rho hN)
  core_cover := by
    rintro (z | u)
    · by_cases h : ‖z‖ < 2
      · refine ⟨false, (sph_mem_source _ _ false z).2 (lt_trans h (two_lt_rho hN)), ?_⟩
        show z ∈ Metric.ball (0 : PlaneCoord) 2
        simpa using h
      · have h2 : 2 ≤ ‖z‖ := not_lt.1 h
        have h1 : (rho N)⁻¹ < 1 := inv_lt_one (one_lt_rho hN)
        refine ⟨true, (sph_mem_source _ _ true z).2 (show (rho N)⁻¹ < ‖z‖ by linarith), ?_⟩
        show invc z ∈ Metric.ball (0 : PlaneCoord) 2
        rw [Metric.mem_ball, dist_zero_right, norm_invc]
        have h3 : ‖z‖⁻¹ ≤ 2⁻¹ := inv_le_inv_of_le two_pos h2
        linarith
    · refine ⟨true, Or.inr rfl, ?_⟩
      show (0 : PlaneCoord) ∈ Metric.ball (0 : PlaneCoord) 2
      exact Metric.mem_ball_self two_pos
  regularity := reg
  contDiffOn_change a b := by
    by_cases hab : a = b
    · subst hab
      rw [sph_overlap_self]
      refine contDiffOn_id.congr fun w hw => ?_
      exact sph_change_self _ _ a (by simpa using hw)
    · rw [sph_overlap_ne _ _ hab]
      have h : ContDiffOn ℝ reg invc (annulus (rho N)) := fun w hw =>
        ((contDiffAt_invc (annulus_ne (one_lt_rho hN) hw)).of_le
          (by exact_mod_cast le_top)).contDiffWithinAt
      exact h.congr fun w hw => sph_change_ne _ _ hab (annulus_ne (one_lt_rho hN) hw)

/-- The frames of the sections agree on the overlap. -/
def srcC (d : ℕ) (N : ℝ) (hN : 3 ≤ N) (reg : ℕ) :
    BundleCocycle (sphSys N hN reg) (Fin (2 * d)) where
  trans _ _ _ := 1
  trans_self _ _ _ := rfl
  trans_comp _ _ _ _ _ _ _ := Matrix.one_mul _
  contDiffOn_trans _ _ := contDiffOn_const

theorem sph_chart_mul {N : ℝ} (hN : 3 ≤ N) (reg : ℕ) {a b : Bool} (hab : a ≠ b)
    {x : PlaneCoord ⊕ Unit} (ha : x ∈ ((sphSys N hN reg).chart a).source)
    (hb : x ∈ ((sphSys N hN reg).chart b).source) :
    cxi ((sphSys N hN reg).chart a x) * cxi ((sphSys N hN reg).chart b x) = 1 := by
  change x ∈ (sphChart (rho N) (one_lt_rho hN) a).source at ha
  change x ∈ (sphChart (rho N) (one_lt_rho hN) b).source at hb
  show cxi (sphChart (rho N) (one_lt_rho hN) a x) *
    cxi (sphChart (rho N) (one_lt_rho hN) b x) = 1
  have hρ0 : 0 < rho N := lt_trans one_pos (one_lt_rho hN)
  rcases x with z | u
  · have hz : z ≠ 0 := by
      rintro rfl
      have h : ∀ c : Bool, c = true → Sum.inl (0 : PlaneCoord) ∈
          (sphChart (rho N) (one_lt_rho hN) c).source → False := by
        intro c hc h
        rw [sph_mem_source, hc] at h
        simp only [if_true, norm_zero] at h
        exact absurd h (not_lt.2 (inv_nonneg.2 hρ0.le))
      cases a <;> cases b
      · exact hab rfl
      · exact h true rfl hb
      · exact h true rfl ha
      · exact hab rfl
    have hc : cxi z ≠ 0 := cxi_ne hz
    rw [sph_apply, sph_apply]
    cases a <;> cases b
    · exact absurd rfl hab
    · simp only [Bool.false_eq_true, if_false, if_true, cxi_invc]
      exact mul_inv_cancel₀ hc
    · simp only [Bool.false_eq_true, if_false, if_true, cxi_invc]
      exact inv_mul_cancel₀ hc
    · exact absurd rfl hab
  · have h : ∀ c : Bool, c = false → Sum.inr u ∈
        (sphChart (rho N) (one_lt_rho hN) c).source → False := by
      rintro c rfl ⟨z, h, -⟩
      cases h
    cases a <;> cases b
    · exact absurd rfl hab
    · exact (h false rfl ha).elim
    · exact (h false rfl hb).elim
    · exact absurd rfl hab

/-- The transition of the frames of the forms. -/
def tgtT (d : ℕ) (N : ℝ) (hN : 3 ≤ N) (reg : ℕ) (a b : Bool) (x : PlaneCoord ⊕ Unit) :
    Matrix (Fin (2 * d)) (Fin (2 * d)) ℝ :=
  if a = b then 1 else rhoM d (-(cxi ((sphSys N hN reg).chart a x)) ^ 2)

def tgtC (d : ℕ) (N : ℝ) (hN : 3 ≤ N) (reg : ℕ) :
    BundleCocycle (sphSys N hN reg) (Fin (2 * d)) where
  trans := tgtT d N hN reg
  trans_self a x _ := if_pos rfl
  trans_comp a b c x ha hb hc := by
    by_cases hab : a = b
    · subst hab
      rw [show tgtT d N hN reg a a x = 1 from if_pos rfl, Matrix.mul_one]
    by_cases hbc : b = c
    · subst hbc
      rw [show tgtT d N hN reg b b x = 1 from if_pos rfl, Matrix.one_mul]
    have hac : a = c := by cases a <;> cases b <;> cases c <;> simp_all
    subst hac
    have h := sph_chart_mul hN reg hab ha hb
    unfold tgtT
    rw [if_pos rfl, if_neg hab, if_neg (Ne.symm hab), rhoM_mul]
    have h2 : -cxi ((sphSys N hN reg).chart b x) ^ 2 *
        -cxi ((sphSys N hN reg).chart a x) ^ 2 = 1 := by
      linear_combination (cxi ((sphSys N hN reg).chart a x) *
        cxi ((sphSys N hN reg).chart b x) + 1) * h
    rw [h2, rhoM_one]
  contDiffOn_trans a b := by
    by_cases hab : a = b
    · subst hab
      have e : (fun (y : PlaneCoord) (i j : Fin (2 * d)) =>
          tgtT d N hN reg a a (((sphSys N hN reg).chart a).symm y) i j) =
          fun _ i j => (1 : Matrix (Fin (2 * d)) (Fin (2 * d)) ℝ) i j := by
        funext y i j
        rw [tgtT, if_pos rfl]
      rw [e]
      exact contDiffOn_const
    · change ContDiffOn ℝ reg _ ((sphChart (rho N) (one_lt_rho hN) a).symm.trans
        (sphChart (rho N) (one_lt_rho hN) b)).source
      rw [sph_overlap_ne _ _ hab]
      have h : ContDiffOn ℝ reg (fun y : PlaneCoord => fun i j =>
          rhoM d (-(cxi y) ^ 2) i j) (annulus (rho N)) :=
        contDiffOn_rhoM d ((cxi.toContinuousLinearEquiv.contDiff.pow 2).neg.contDiffOn)
      refine h.congr fun y hy => ?_
      funext i j
      have hy' : ‖y‖ < rho N := hy.2
      show tgtT d N hN reg a b ((sphChart (rho N) (one_lt_rho hN) a).symm y) i j = _
      rw [tgtT, if_neg hab]
      show rhoM d (-(cxi (sphChart (rho N) (one_lt_rho hN) a
        ((sphChart (rho N) (one_lt_rho hN) a).symm y))) ^ 2) i j = _
      rw [sph_change_self _ _ a hy']

/-! ### The ends -/

def dirA (a : Bool) : EndDirection := if a then .positive else .negative

def stA (N : ℝ) (a : Bool) : ℝ := sg a * (N - 1)

theorem dist_eq (N : ℝ) (a : Bool) (y : PlaneCoord) :
    ((dirA a).region (stA N a)).distance y = sg a * y 1 - (N - 1) := by
  cases a <;> simp [dirA, stA, sg, EndDirection.region, CylinderRegion.distance] <;> ring

theorem strip_eq (N : ℝ) (a : Bool) :
    ((dirA a).region (stA N a)).strip = {y | N - 1 < sg a * y 1} := by
  cases a
  · ext y
    simp only [dirA, stA, sg, Bool.false_eq_true, if_false, EndDirection.region,
      CylinderRegion.strip, mem_setOf_eq]
    constructor <;> intro h <;> linarith
  · ext y
    simp [dirA, stA, sg, EndDirection.region, CylinderRegion.strip]

theorem extStrip_sub (N : ℝ) (a : Bool) :
    ((dirA a).region ((dirA a).extend (stA N a))).strip ⊆ {y | N - 2 < sg a * y 1} := by
  cases a
  · intro y hy
    simp only [dirA, stA, sg, Bool.false_eq_true, if_false, EndDirection.region,
      EndDirection.extend, CylinderRegion.strip, mem_setOf_eq] at hy ⊢
    linarith
  · intro y hy
    simp only [dirA, stA, sg, if_true, EndDirection.region,
      EndDirection.extend, CylinderRegion.strip, mem_setOf_eq] at hy ⊢
    linarith

theorem contDiff_zet : ContDiff ℝ ∞ zet := by
  have e : zet = fun y => zetL y := funext fun y => (zetL_apply y).symm
  rw [e]
  exact zetL.contDiff

theorem contDiff_cxi_chg (a : Bool) : ContDiff ℝ ∞ (fun y => cxi (chg a y)) := by
  have e : (fun y => cxi (chg a y)) =
      fun y => Complex.exp (((kap a)⁻¹ : ℂ) * zet y) := funext fun y => cxi_chg a y
  rw [e]
  exact Complex.contDiff_exp.comp (contDiff_const.mul contDiff_zet)

theorem contDiff_chg (a : Bool) : ContDiff ℝ ∞ (chg a) := by
  have e : chg a = fun y => cxi.symm (cxi (chg a y)) :=
    funext fun y => (cxi.symm_apply_apply _).symm
  rw [e]
  exact cxi.symm.toContinuousLinearEquiv.contDiff.comp (contDiff_cxi_chg a)

theorem contDiff_lam_chg (a : Bool) : ContDiff ℝ ∞ (fun y => lam a (chg a y)) := by
  have e : (fun y => lam a (chg a y)) = fun y => (kap a : ℂ) * (cxi (chg a y))⁻¹ := rfl
  rw [e]
  exact contDiff_const.mul
    ((contDiff_cxi_chg a).inv fun y => cxi_ne (chg_ne a y))

theorem hasFDerivAt_chg (a : Bool) (y : PlaneCoord) :
    HasFDerivAt (chg a) ((cxi.symm.toContinuousLinearEquiv : ℂ →L[ℝ] PlaneCoord).comp
      ((Complex.exp (((kap a)⁻¹ : ℂ) * zet y) • (1 : ℂ →L[ℝ] ℂ)).comp
        ((((kap a)⁻¹ : ℂ) • (1 : ℂ →L[ℝ] ℂ)).comp zetL))) y := by
  have h1 : HasFDerivAt (fun y => ((kap a)⁻¹ : ℂ) * zet y)
      ((((kap a)⁻¹ : ℂ) • (1 : ℂ →L[ℝ] ℂ)).comp zetL) y := by
    have e : (fun y => ((kap a)⁻¹ : ℂ) * zet y) =
        fun y => (((kap a)⁻¹ : ℂ) • (1 : ℂ →L[ℝ] ℂ)).comp zetL y := by
      funext y
      show _ = ((kap a)⁻¹ : ℂ) * zetL y
      rw [zetL_apply]
    rw [e]
    exact ContinuousLinearMap.hasFDerivAt _
  have h2 := (Complex.hasDerivAt_exp (((kap a)⁻¹ : ℂ) * zet y)).complexToReal_fderiv
  have h3 := h2.comp y h1
  exact (cxi.symm.toContinuousLinearEquiv : ℂ →L[ℝ] PlaneCoord).hasFDerivAt.comp y h3

theorem fderiv_chg (a : Bool) (y h : PlaneCoord) :
    fderiv ℝ (chg a) y h = mulC (lam a (chg a y))⁻¹ (cxi.symm (zet h)) := by
  rw [(hasFDerivAt_chg a y).fderiv, mulC_apply, cxi.apply_symm_apply]
  show cxi.symm (Complex.exp (((kap a)⁻¹ : ℂ) * zet y) *
    (((kap a)⁻¹ : ℂ) * zetL h)) = _
  rw [zetL_apply, lam, cxi_chg, inv_div, div_eq_mul_inv, mul_assoc]

theorem fderiv_chg_e1 (a : Bool) (y : PlaneCoord) :
    fderiv ℝ (chg a) y (planeDir 1) = mulC (lam a (chg a y))⁻¹ (planeDir 0) := by
  have h : cxi.symm (zet (planeDir 1)) = planeDir 0 := by
    apply cxi.injective
    rw [cxi.apply_symm_apply, cxi_e0]
    simp [zet, planeDir]
  rw [fderiv_chg, h]

theorem fderiv_chg_e0 (a : Bool) (y : PlaneCoord) :
    fderiv ℝ (chg a) y (planeDir 0) = mulC (lam a (chg a y))⁻¹ (planeDir 1) := by
  have h : cxi.symm (zet (planeDir 0)) = planeDir 1 := by
    apply cxi.injective
    rw [cxi.apply_symm_apply, cxi_e1]
    simp [zet, planeDir]
  rw [fderiv_chg, h]

theorem chg_add_period (a : Bool) (y : PlaneCoord) : chg a (y + planeDir 0) = chg a y := by
  have h0 : (y + planeDir 0) 0 = y 0 + 1 := by simp [planeDir]
  have h1 : (y + planeDir 0) 1 = y 1 := by simp [planeDir]
  have hz : zet (y + planeDir 0) = zet y + Complex.I := by
    unfold zet
    rw [h0, h1]
    push_cast
    ring
  unfold chg
  refine congrArg cxi.symm (Complex.exp_eq_exp_iff_exists_int.2 ?_)
  obtain ⟨k, hk, -⟩ := sg_int a
  refine ⟨-k, ?_⟩
  have h2 : ((kap a)⁻¹ : ℂ) = -(2 * Real.pi * k) := by
    have := kap_inv a
    rw [hk] at this
    exact_mod_cast this
  rw [hz, mul_add, h2]
  push_cast
  ring

theorem chg_eq_iff (a : Bool) (y₁ y₂ : PlaneCoord) :
    chg a y₁ = chg a y₂ ↔ ∃ m : ℤ, y₁ = y₂ + (m : ℝ) • planeDir 0 := by
  constructor
  · intro h
    have h1 := cxi.symm.injective h
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
    obtain ⟨m, hm⟩ := pc_period a (zet y₂) n
    refine ⟨m, ?_⟩
    have hk0 : (kap a : ℂ) ≠ 0 := by exact_mod_cast kap_ne a
    rw [← hn, ← mul_assoc, mul_inv_cancel₀ hk0, one_mul, pc_zet, pc_zet] at hm
    exact hm
  · rintro ⟨m, rfl⟩
    exact per_int (chg_add_period a) y₂ m

theorem norm_chg_lt_one {N : ℝ} (a : Bool) {y : PlaneCoord} (hy : 0 < sg a * y 1) :
    ‖chg a y‖ < 1 := by
  rw [norm_chg]
  refine Real.exp_lt_one_iff.2 ?_
  have := Real.pi_pos
  nlinarith

theorem norm_chg_le_r0 {N : ℝ} (a : Bool) (y : PlaneCoord) :
    ‖chg a y‖ ≤ r0 N ↔ N ≤ sg a * y 1 := by
  rw [norm_chg, r0, Real.exp_le_exp]
  have h := Real.pi_pos
  constructor <;> intro h' <;> nlinarith

theorem chg_mem_punct {N : ℝ} (hN : 3 ≤ N) (a : Bool) {y : PlaneCoord}
    (h0 : 0 < sg a * y 1) (h1 : sg a * y 1 < N) : chg a y ∈ punct N := by
  refine ⟨not_le.1 fun h => not_lt.2 ((norm_chg_le_r0 a y).1 h) h1, ?_⟩
  refine lt_trans (norm_chg_lt_one (N := N) a h0) ?_
  exact one_lt_inv (r0_pos N) (r0_lt_one hN)

section Ends

variable (C : CylFrame X R) {δ T' N : ℝ} (hN : 3 ≤ N) (reg : ℕ)

def mkEnd (a : Bool) (E : EndInput C δ T' a) :
    CylindricalEnd (Fin (2 * C.d)) (sphSys N hN reg) where
  direction := dirA a
  start := stA N a
  chartIdx := a
  collar := ((dirA a).region (stA N a)).collarStrip 1
  isOpen_collar := CylinderRegion.isOpen_collarStrip _ _
  collar_sub := CylinderRegion.collarStrip_subset_strip (dirA a) (stA N a) 1
  excised := Metric.closedBall 0 (r0 N)
  isCompact_excised := isCompact_closedBall _ _
  excised_sub := by
    show Metric.closedBall 0 (r0 N) ⊆ (sphChart (rho N) (one_lt_rho hN) a).target
    rw [sphChart_target]
    exact Metric.closedBall_subset_ball (lt_trans (r0_lt_one hN) (one_lt_rho hN))
  change := chg a
  change_mem y hy := by
    have h : 0 < sg a * y 1 := by
      have := hy.1
      rw [dist_eq] at this
      linarith
    show chg a y ∈ (sphChart (rho N) (one_lt_rho hN) a).target
    rw [sphChart_target, Metric.mem_ball, dist_zero_right]
    exact lt_trans (norm_chg_lt_one (N := N) a h) (one_lt_rho hN)
  contDiffOn_change := ((contDiff_chg a).of_le (by exact_mod_cast le_top)).contDiffOn
  srcFrame _ := 1
  tgtFrame y := rhoM C.d (lam a (chg a y))
  contDiffOn_srcFrame := contDiffOn_const
  contDiffOn_tgtFrame :=
    contDiffOn_rhoM C.d ((contDiff_lam_chg a).of_le (by exact_mod_cast le_top)).contDiffOn
  isUnit_srcFrame _ _ := isUnit_one
  isUnit_tgtFrame y _ := isUnit_rhoM C.d (lam_ne a (chg_ne a y))
  op := endOp C.d E.pack.S
  limit := endLimit C.d E.pack.S E.pack.hS E.pack.hSp
  spectral := .main
    { ME := X.target.E
      MF := X.target.B
      MI := X.target.I
      MM := X.target.M
      sympl := X.target.σ
      cplx := E.J
      ham := fun t x => E.p.H x (t : FloerTime)
      orbit := fun t => E.p.loop (t : FloerTime)
      frame := E.pack.frame
      A := E.pack.A
      gap := E.pack.gap
      isAsymptotic := E.pack.isAsymptotic
      selfAdjoint := E.pack.selfAdjoint
      nonDegenerate := E.pack.nonDegenerate
      isGap := E.pack.isGap }

theorem mkEnd_gluing (a : Bool) (E : EndInput C δ T' a) :
    (mkEnd C hN reg a E).ValidCollarGluing := by
  refine ⟨1, 1 / 2, one_pos, by norm_num, by norm_num, ?_⟩
  have hpos : ∀ y ∈ ((dirA a).region (stA N a)).extCollarStrip 1 (1 / 2), 0 < sg a * y 1 := by
    intro y hy
    have h := hy.1
    rw [dist_eq] at h
    linarith
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    show chg a y ∈ (sphChart (rho N) (one_lt_rho hN) a).target
    rw [sphChart_target, Metric.mem_ball, dist_zero_right]
    exact lt_trans (norm_chg_lt_one (N := N) a (hpos y hy)) (one_lt_rho hN)
  · exact fun m => ((contDiff_chg a).of_le (by exact_mod_cast le_top)).contDiffOn
  · intro y _
    have hinj : Function.Injective (fderiv ℝ (chg a) y) := by
      refine (injective_iff_map_eq_zero _).2 fun h hh => ?_
      rw [fderiv_chg, mulC_apply, cxi.apply_symm_apply,
        map_eq_zero_iff _ cxi.symm.injective] at hh
      have hz : zet h = 0 :=
        (mul_eq_zero.1 hh).resolve_left (inv_ne_zero (lam_ne a (chg_ne a y)))
      rw [← pc_zet h, hz, map_zero]
    refine ⟨hinj, ?_⟩
    exact (LinearMap.injective_iff_surjective
      (f := (fderiv ℝ (chg a) y).toLinearMap)).1 hinj
  · exact fun y₁ _ y₂ _ => chg_eq_iff a y₁ y₂
  · intro m
    simp only [mkEnd]
    exact contDiffOn_const
  · exact fun m => contDiffOn_rhoM C.d
      ((contDiff_lam_chg a).of_le (by exact_mod_cast le_top)).contDiffOn
  · exact fun _ _ => isUnit_one
  · exact fun y _ => isUnit_rhoM C.d (lam_ne a (chg_ne a y))
  · exact fun _ _ => rfl
  · intro y _
    show rhoM C.d (lam a (chg a (y + planeDir 0))) = rhoM C.d (lam a (chg a y))
    rw [chg_add_period]
  · intro y _
    show chg a y ∈ Metric.closedBall 0 (r0 N) ↔ 1 ≤ ((dirA a).region (stA N a)).distance y
    rw [mem_closedBall_zero_iff, norm_chg_le_r0, dist_eq]
    constructor <;> intro h <;> linarith
  · show frontier (Metric.closedBall (0 : PlaneCoord) (r0 N)) ⊆
      chg a '' ((dirA a).region (stA N a)).levelSet 1
    rw [frontier_closedBall (0 : PlaneCoord) (r0_pos N).ne']
    intro z hz
    have hz' : ‖z‖ = r0 N := by simpa using hz
    have hz0 : z ≠ 0 := by
      rintro rfl
      rw [norm_zero] at hz'
      exact (r0_pos N).ne hz'
    refine ⟨liftC a z, ?_, chg_liftC a hz0⟩
    have h := norm_chg a (liftC a z)
    rw [chg_liftC a hz0, hz', r0] at h
    have h' := Real.exp_injective h
    have hN' : N = sg a * liftC a z 1 := by
      have hp := Real.pi_pos
      nlinarith
    show ((dirA a).region (stA N a)).distance (liftC a z) = 1
    rw [dist_eq, ← hN']
    ring

theorem contDiff_endB (a : Bool) (E : EndInput C δ T' a) (i j : Fin (2 * C.d)) :
    ContDiff ℝ ∞ (fun y : PlaneCoord => (endOp C.d E.pack.S).B y i j) := by
  have hM : ∀ k l : Fin (2 * C.d),
      ContDiff ℝ ∞ (fun y : PlaneCoord => matOf (E.pack.S (y 0)) k l) := by
    intro k l
    refine contDiff_iff_contDiffAt.2 fun y => ?_
    exact contDiffAt_matOf C.d
      (L := fun y : PlaneCoord => E.pack.S (y 0))
      (E.pack.hS.comp (contDiff_coord 0)).contDiffAt k l
  simp only [endOp, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
  exact contDiff_const.mul (ContDiff.sum fun k _ => contDiff_const.mul (hM k j))

theorem symbol_ne {ξ : PlaneCoord} (hξ : ξ ≠ 0) (i j : Fin 2) (hij : i ≠ j) (s t : ℝ)
    (hs : s ≠ 0) (ht : t ≠ 0) : (⟨s * ξ i, t * ξ j⟩ : ℂ) ≠ 0 := by
  intro h
  apply hξ
  have h1 : s * ξ i = 0 := congrArg Complex.re h
  have h2 : t * ξ j = 0 := congrArg Complex.im h
  have h3 : ξ i = 0 := (mul_eq_zero.1 h1).resolve_left hs
  have h4 : ξ j = 0 := (mul_eq_zero.1 h2).resolve_left ht
  refine (WithLp.equiv 2 (Fin 2 → ℝ)).injective (funext fun k => ?_)
  show ξ k = 0
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all

theorem end_symbol (d : ℕ) {ξ : PlaneCoord} (hξ : ξ ≠ 0) :
    Function.Bijective (ξ 0 • ((1 / 2 : ℝ) • Jm d) +
      ξ 1 • ((1 / 2 : ℝ) • (1 : Matrix (Fin (2 * d)) (Fin (2 * d)) ℝ))).mulVec := by
  have e : ξ 0 • ((1 / 2 : ℝ) • Jm d) +
      ξ 1 • ((1 / 2 : ℝ) • (1 : Matrix (Fin (2 * d)) (Fin (2 * d)) ℝ)) =
      rhoM d ⟨(1 / 2) * ξ 1, (-(1 / 2)) * ξ 0⟩ := by
    unfold rhoM
    module
  rw [e]
  exact bij_rhoM d (symbol_ne hξ 1 0 (by decide) _ _ (by norm_num) (by norm_num))

theorem core_symbol (d : ℕ) {ξ : PlaneCoord} (hξ : ξ ≠ 0) :
    Function.Bijective (ξ 0 • ((1 / 2 : ℝ) • (1 : Matrix (Fin (2 * d)) (Fin (2 * d)) ℝ)) +
      ξ 1 • ((1 / 2 : ℝ) • Jm d)).mulVec := by
  have e : ξ 0 • ((1 / 2 : ℝ) • (1 : Matrix (Fin (2 * d)) (Fin (2 * d)) ℝ)) +
      ξ 1 • ((1 / 2 : ℝ) • Jm d) = rhoM d ⟨(1 / 2) * ξ 0, (-(1 / 2)) * ξ 1⟩ := by
    unfold rhoM
    module
  rw [e]
  exact bij_rhoM d (symbol_ne hξ 0 1 (by decide) _ _ (by norm_num) (by norm_num))

theorem converges_of_eq {ι : Type} [Fintype ι] [DecidableEq ι] (r : CylinderRegion) (k : ℕ)
    (m : PlaneCoord → Matrix ι ι ℝ) (l : ℝ → Matrix ι ι ℝ) (h : ∀ y, m y = l (y 0)) :
    ConvergesToLimit r k m l := by
  intro i j n _ ε hε
  refine ⟨0, fun y _ _ => ?_⟩
  have e : (fun z : PlaneCoord => m z i j - l (z 0) i j) = fun _ => (0 : ℝ) := by
    funext z
    rw [h, sub_self]
  rw [e, iteratedFDeriv_zero_fun, Pi.zero_apply, norm_zero]
  exact hε.le

theorem mkEnd_admissible (a : Bool) (E : EndInput C δ T' a) (k : ℕ) (δb : ℝ) :
    (mkEnd C hN reg a E).Admissible k δb where
  collar_gluing := mkEnd_gluing C hN reg a E
  elliptic := by
    refine ⟨fun d i j m => contDiffOn_const, fun i j m => ?_, fun x _ ξ hξ => ?_⟩
    · exact ((contDiff_endB C a E i j).of_le (by exact_mod_cast le_top)).contDiffOn
    · have h10 : (1 : Fin 2) ≠ 0 := by decide
      have e : (endOp C.d E.pack.S).symbol x ξ = ξ 0 • ((1 / 2 : ℝ) • Jm C.d) +
          ξ 1 • ((1 / 2 : ℝ) • (1 : Matrix (Fin (2 * C.d)) (Fin (2 * C.d)) ℝ)) := by
        unfold ChartFirstOrder.symbol
        rw [Fin.sum_univ_two]
        simp only [endOp, if_true, if_neg h10]
      show Function.Bijective ((endOp C.d E.pack.S).symbol x ξ).mulVec
      rw [e]
      exact end_symbol C.d hξ
  periodic_A _ _ _ := rfl
  periodic_B y _ := by
    have h0 : (y + planeDir 0) 0 = y 0 + 1 := by simp [planeDir]
    show (-(1 / 2) : ℝ) • (Jm C.d * matOf (E.pack.S ((y + planeDir 0) 0))) =
      (-(1 / 2) : ℝ) • (Jm C.d * matOf (E.pack.S (y 0)))
    rw [h0, E.pack.hSp]
  limit_elliptic _ ξ hξ := end_symbol C.d hξ
  converges_a₁ := converges_of_eq _ _ _ _ fun _ => rfl
  converges_a₀ := converges_of_eq _ _ _ _ fun _ => rfl
  converges_b := converges_of_eq _ _ _ _ fun _ => rfl
  spectral := E.pack.limit

end Ends

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Presentation
end
