import ImplicitAtlas.Specs.Full.EL.FloerPathIndependenceSplit
import ImplicitAtlas.Impl.Full.EL.WeakDerivatives.Uniqueness
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.GaugeSign.PartnerModel
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Presentation.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Assembly.Basic

/-!
# Geometric realization of the `ℂ`-linear Fredholm partner and complex structures

Given a smooth end-constant modelled Floer datum `m` with `[Nontrivial T.E]` and an end-fixed
smooth unitary gauge `G : FloerEndFixedUnitaryGauge m`:
1. Constructs a cylindrical presentation `D = cylD C Cn hN (X.k + 2) E` with `|G.endCut| + 1 ≤ T'`
   (so `G.g y = refl` identically on every end strip and every collar).
2. Builds the constant `ℂ`-linear Fredholm partner `B : m.W →L[ℝ] m.Y` and continuous complex
   structures `cW, cY` on `m.W, m.Y` transported from pointwise `Jm C.d` multiplication.
3. Proves `B`, `G.e`, and `G.f` are all `ℂ`-linear with respect to `(cW, cY)`, and records the
   representative-level action of `G.e⁻¹` and `G.f` on `SrcTuple D` and `TgtTuple D`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.GaugeSign

open Set Filter MeasureTheory Finset
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Presentation
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical
open scoped ENNReal ContDiff Manifold Topology Matrix

/-! ### 1. Frame compatibility with `J` and `Jm` -/

section FrameComplex

variable {X : FloerCylinderInput} {R : ℝ}

theorem efr_cplx (C : CylFrame X R) (y : PlaneCoord) (v : EuclideanSpace ℝ (Fin (2 * C.d))) :
    efr C y (JmL C.d v) = (X.path.J (y 1)).endo (X.liftMap y) (efr C y v) := by
  show C.F y (reidx C.d (eucMulVec (Jm C.d) v)) = (X.path.J (y 1)).endo (X.liftMap y) (C.F y (reidx C.d v))
  rw [Jm_mulVec, LinearIsometryEquiv.apply_symm_apply]
  exact (C.cplx y (reidx C.d v)).symm

theorem srcFr_mulJm (C : CylFrame X R) (a : Bool) (w : PlaneCoord) (u : Fin (2 * C.d) → ℝ) :
    srcFr C a w (Jm C.d *ᵥ u) = (X.path.J ((liftC a w) 1)).endo (X.liftMap (liftC a w)) (srcFr C a w u) := by
  rw [srcFr_apply, srcFr_apply]
  have h : (eu C.d).symm (Jm C.d *ᵥ u) = JmL C.d ((eu C.d).symm u) := by
    apply (eu C.d).injective
    rw [ContinuousLinearEquiv.apply_symm_apply, ← Jm_eu, ContinuousLinearEquiv.apply_symm_apply]
  rw [h, efr_cplx]

theorem tgtFr_mulJm (C : CylFrame X R) (a : Bool) {w : PlaneCoord} (hw : w ≠ 0)
    (u : Fin (2 * C.d) → ℝ) :
    tgtFr C a w (Jm C.d *ᵥ u) = (X.path.J ((liftC a w) 1)).endo (X.liftMap (liftC a w)) (tgtFr C a w u) := by
  rw [tgtFr_apply C a hw, tgtFr_apply C a hw]
  have h1 : (eu C.d).symm (Jm C.d *ᵥ u) = JmL C.d ((eu C.d).symm u) := by
    apply (eu C.d).injective
    rw [ContinuousLinearEquiv.apply_symm_apply, ← Jm_eu, ContinuousLinearEquiv.apply_symm_apply]
  have h2 : rhoE C.d (lam a w)⁻¹ (JmL C.d ((eu C.d).symm u)) =
      JmL C.d (rhoE C.d (lam a w)⁻¹ ((eu C.d).symm u)) := by
    apply (eu C.d).injective
    rw [← rhoM_eu, ← Jm_eu, ← Jm_eu, ← rhoM_eu, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Jm_comm_rhoM]
  rw [h1, h2, ← map_neg (JmL C.d), efr_cplx, map_neg]

theorem esrc_mulJm (C : CylFrame X R) {s : ℝ} {y : PlaneCoord}
    (hfr : efr C y = efr C (pt (y 0) s)) (u : Fin (2 * C.d) → ℝ) :
    esrc C s (y 0) (Jm C.d *ᵥ u) = (X.path.J (y 1)).endo (X.liftMap y) (esrc C s (y 0) u) := by
  change efr C (pt (y 0) s) ((eu C.d).symm (Jm C.d *ᵥ u)) =
    (X.path.J (y 1)).endo (X.liftMap y) (efr C (pt (y 0) s) ((eu C.d).symm u))
  have h : (eu C.d).symm (Jm C.d *ᵥ u) = JmL C.d ((eu C.d).symm u) := by
    apply (eu C.d).injective
    rw [ContinuousLinearEquiv.apply_symm_apply, ← Jm_eu, ContinuousLinearEquiv.apply_symm_apply]
  rw [← hfr, h, efr_cplx]

theorem etgt_mulJm (C : CylFrame X R) {s : ℝ} {y : PlaneCoord}
    (hfr : efr C y = efr C (pt (y 0) s)) (u : Fin (2 * C.d) → ℝ) :
    etgt C s (y 0) (Jm C.d *ᵥ u) = (X.path.J (y 1)).endo (X.liftMap y) (etgt C s (y 0) u) := by
  change efr C (pt (y 0) s) (negJ C.d ((eu C.d).symm (Jm C.d *ᵥ u))) =
    (X.path.J (y 1)).endo (X.liftMap y) (efr C (pt (y 0) s) (negJ C.d ((eu C.d).symm u)))
  have h : (eu C.d).symm (Jm C.d *ᵥ u) = JmL C.d ((eu C.d).symm u) := by
    apply (eu C.d).injective
    rw [ContinuousLinearEquiv.apply_symm_apply, ← Jm_eu, ContinuousLinearEquiv.apply_symm_apply]
  rw [← hfr, h, negJ_apply, negJ_apply, ← map_neg (JmL C.d), efr_cplx]

theorem cylFrame_pos_dim [Nontrivial X.target.E] (C : CylFrame X R) : 0 < C.d := by
  by_contra h
  have hd : C.d = 0 := by omega
  obtain ⟨v₁, v₂, hne⟩ := exists_pair_ne X.target.E
  apply hne
  have hs : Subsingleton (Cd C.d) := by
    rw [hd]
    exact ⟨fun a b => by
      apply (WithLp.equiv 2 (Fin 2 × Fin 0 → ℝ)).injective
      funext ⟨_, k⟩; exact Fin.elim0 k⟩
  have h1 : (C.F 0).symm v₁ = (C.F 0).symm v₂ := Subsingleton.elim _ _
  exact (C.F 0).symm.injective h1

end FrameComplex

/-! ### 2. Cylindrical presentation with an explicit end cutoff `R_cut` -/

section PresentationCut

structure PresentationCutData (X : FloerCylinderInput) (R_cut : ℝ) : Type 1 where
  R' : ℝ
  C : CylFrame X R'
  hd : 0 < C.d
  Cn : FloerConnectionData X
  T' : ℝ
  N : ℝ
  hN : 3 ≤ N
  hTN : N = T' + 3
  hcut : |R_cut| + 1 ≤ T'
  E : ∀ a, EndInput C X.δ T' a
  hDa : (cylD C Cn hN (X.k + 2) E).Admissible X.k (1 / 2) X.δ
  dict : FloerEL04Dictionary X (cylD C Cn hN (X.k + 2) E)
  hmatch : dict.MatchesDerivative Cn
  hendIdx : dict.endIdx = Equiv.refl Bool
  hlift : ∀ a, dict.lift a = liftC a
  hsrcFr : ∀ a, dict.srcFrame a = srcFr C a
  htgtFr : ∀ a, dict.tgtFrame a = tgtFr C a
  hendSrc_fr : ∀ b y, (dict.endSrc b).frame y = esrc C (sg b * C.T) (y 0)
  hendTgt_fr : ∀ b y, (dict.endTgt b).frame y = etgt C (sg b * C.T) (y 0)
  hframe_end : ∀ (b : Bool) (w : PlaneCoord), T' < sg b * w 1 →
    efr C w = efr C (pt (w 0) (sg b * C.T))

set_option maxHeartbeats 1600000 in
theorem exists_presentation_with_cut {X : FloerCylinderInput} [Nontrivial X.target.E]
    (hu : ContMDiff 𝓘(ℝ, PlaneCoord) X.target.I ∞ X.liftMap)
    (hR : ∃ R : ℝ, ∀ y : PlaneCoord, R ≤ |y 1| →
      X.liftMap y = if 0 ≤ y 1 then X.p.loop (y 0 : FloerTime) else X.q.loop (y 0 : FloerTime))
    (R_cut : ℝ) :
    Nonempty (PresentationCutData X R_cut) := by
  obtain ⟨R₀, hR₀⟩ := hR
  set R' : ℝ := max R₀ (|R_cut| + 1) with hR'def
  have hR' : ∀ y : PlaneCoord, R' ≤ |y 1| →
      X.liftMap y = if 0 ≤ y 1 then X.p.loop (y 0 : FloerTime) else X.q.loop (y 0 : FloerTime) :=
    fun y hy => hR₀ y (le_trans (le_max_left _ _) hy)
  obtain ⟨C⟩ := exists_cylFrame hu R' hR'
  have hd : 0 < C.d := cylFrame_pos_dim C
  obtain ⟨Cn⟩ := (floerConnectionAnalysis X).1.1
  obtain ⟨S2, hS2⟩ := eventually_atTop.1 X.path.atPlus
  obtain ⟨S1, hS1⟩ := eventually_atBot.1 X.path.atMinus
  set T' : ℝ := max C.T (max S2 (-S1)) with hT'
  have hCT : C.T ≤ T' := le_max_left _ _
  have hS2T : S2 ≤ T' := le_trans (le_max_left _ _) (le_max_right _ _)
  have hS1T : -S1 ≤ T' := le_trans (le_max_right _ _) (le_max_right _ _)
  have hT0 : 0 < T' := lt_of_lt_of_le C.pos hCT
  have hcut : |R_cut| + 1 ≤ T' := le_trans (le_max_right _ _) (le_trans C.le hCT)
  set N : ℝ := T' + 3 with hNdef
  have hN : 3 ≤ N := by linarith
  obtain ⟨Atube⟩ : Nonempty (∀ b : Bool, FloerTube (floerOrbitAt X.p X.q b)) :=
    ⟨fun _ => Classical.choice (floerTubeAnalysis.1 _ _)⟩
  have hlift : ∀ (b : Bool) (w : PlaneCoord), T' < sg b * w 1 →
      X.liftMap w = (floerOrbitAt X.p X.q b).loop (w 0 : FloerTime) := by
    intro b w hw
    cases b
    · simp only [sg, Bool.false_eq_true, if_false] at hw
      have h1 : R' ≤ |w 1| := by rw [abs_of_neg (by linarith)]; linarith [C.le]
      rw [hR' w h1, if_neg (by linarith)]; rfl
    · simp only [sg, if_true] at hw
      have h1 : R' ≤ |w 1| := by rw [abs_of_pos (by linarith)]; linarith [C.le]
      rw [hR' w h1, if_pos (by linarith)]; rfl
  have hframe : ∀ (b : Bool) (w : PlaneCoord), T' < sg b * w 1 →
      efr C w = efr C (pt (w 0) (sg b * C.T)) := by
    intro b w hw
    refine ContinuousLinearEquiv.ext (funext fun v => ?_)
    show C.F w (reidx C.d v) = C.F (pt (w 0) (sg b * C.T)) (reidx C.d v)
    cases b
    · simp only [sg, Bool.false_eq_true, if_false] at hw ⊢
      rw [neg_one_mul]; exact C.tail_neg w _ (by linarith)
    · simp only [sg, if_true] at hw ⊢
      rw [one_mul]; exact C.tail_pos w _ (by linarith)
  have hham : ∀ (b : Bool) (w : PlaneCoord), T' < sg b * w 1 →
      X.path.H (w 1) = (floerOrbitAt X.p X.q b).H := by
    intro b w hw
    cases b
    · simp only [sg, Bool.false_eq_true, if_false] at hw
      exact (hS1 _ (by linarith)).1
    · simp only [sg, if_true] at hw
      exact (hS2 _ (by linarith)).1
  have ends : ∀ b : Bool, ∃ E : EndInput C X.δ T' b, E.p = floerOrbitAt X.p X.q b := by
    intro b
    have hJ : X.path.J (sg b * C.T) = if b then X.path.plus else X.path.minus := by
      cases b
      · simp only [sg, Bool.false_eq_true, if_false]; exact C.jminus _ (by linarith)
      · simp only [sg, if_true]; exact C.jplus _ (by linarith)
    have hcomp : X.target.σ.IsCompatibleWith (if b then X.path.plus else X.path.minus) :=
      hJ ▸ X.path.compatible _
    have hl : ∀ t : ℝ, X.liftMap (pt t (sg b * C.T)) =
        (floerOrbitAt X.p X.q b).loop (t : FloerTime) := by
      intro t
      have h1 : R' ≤ |pt t (sg b * C.T) 1| := by
        rw [pt_one]; cases b <;> simp [sg, abs_of_pos C.pos, C.le]
      rw [hR' _ h1, pt_one, pt_zero]
      cases b
      · rw [if_neg (by simp [sg, C.pos])]; rfl
      · rw [if_pos (by simp [sg, C.pos.le])]; rfl
    have hav : (floerOrbitAt X.p X.q b).avoids (if b then X.path.plus else X.path.minus) X.δ := by
      cases b
      · exact X.small.2.2.2.1
      · exact X.small.2.2.2.2
    obtain ⟨Q⟩ := exists_endPack C (floerOrbitAt X.p X.q b) _ hcomp (sg b * C.T) X.δ hJ hl hav
    exact ⟨⟨_, _, _, Q, ⟨hlift b, hframe b, hham b⟩⟩, rfl⟩
  choose E hE using ends
  set D := cylD C Cn hN (X.k + 2) E with hD
  have hpunct : ∀ a : Bool, D.puncturedTarget a = punct N := punctT C Cn hN (X.k + 2) E
  have hover : ∀ a b : Bool, D.puncturedOverlap a b = punct N := punctO C Cn hN (X.k + 2) E
  have hstripT : ∀ (b : Bool) (y : PlaneCoord), y ∈ ((dirA b).region (stA N b)).strip →
      T' < sg b * y 1 := by
    intro b y hy
    rw [strip_eq] at hy
    change N - 1 < sg b * y 1 at hy
    linarith
  have hsrcP : ∀ (b : Bool) (t : ℝ), esrc C (sg b * C.T) (t + 1) = esrc C (sg b * C.T) t := by
    intro b t; unfold esrc; rw [efr_pt_per]
  have htgtP : ∀ (b : Bool) (t : ℝ), etgt C (sg b * C.T) (t + 1) = etgt C (sg b * C.T) t := by
    intro b t; unfold etgt; rw [efr_pt_per]
  have hptl : ∀ b : Bool, ∀ t : ℝ, X.liftMap (pt t (sg b * C.T)) =
      (floerOrbitAt X.p X.q b).loop (t : FloerTime) := by
    intro b t
    have h1 : R' ≤ |pt t (sg b * C.T) 1| := by
      rw [pt_one]; cases b <;> simp [sg, abs_of_pos C.pos, C.le]
    rw [hR' _ h1, pt_one, pt_zero]
    cases b
    · rw [if_neg (by simp [sg, C.pos])]; rfl
    · rw [if_pos (by simp [sg, C.pos.le])]; rfl
  have hfrS : ∀ (b : Bool) (t0 : ℝ) (v : Fin (2 * C.d) → ℝ) (u : EuclideanSpace ℝ (Fin (2 * C.d))),
      ContDiffAt ℝ ∞ (fun t : ℝ => toC X ((floerOrbitAt X.p X.q b).loop (t0 : FloerTime))
        ((floerOrbitAt X.p X.q b).loop (t : FloerTime)) (efr C (pt t (sg b * C.T)) u)) t0 := by
    intro b t0 _ u
    set a := (floerOrbitAt X.p X.q b).loop (t0 : FloerTime)
    have hy : X.liftMap (pt t0 (sg b * C.T)) ∈ (extChartAt X.target.I a).source := by
      rw [hptl b t0]; exact mem_extChartAt_source _
    have h := efr_smooth C a u (pt t0 (sg b * C.T)) hy
    have h' := h.comp t0 (contDiff_pt contDiff_id (contDiff_const (c := sg b * C.T))).contDiffAt
    refine h'.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    show toC X a ((floerOrbitAt X.p X.q b).loop (t : FloerTime)) (efr C (pt t (sg b * C.T)) u) =
      toC X a (X.liftMap (pt t (sg b * C.T))) (efr C (pt t (sg b * C.T)) u)
    rw [hptl b t]
  have hstripL : ∀ (b : Bool), ∀ y ∈ ((dirA b).region (stA N b)).strip,
      X.liftMap y = (floerOrbitAt X.p X.q b).loop (y 0 : FloerTime) := fun b y hy =>
    hlift b y (hstripT b y hy)
  let fsrc : ∀ b : Bool, FloerRelativeFrame X (Atube b) (Fin (2 * C.d)) X.k
      ((dirA b).region (stA N b)).strip := fun b =>
    relFrame (Atube b) C (esrc C (sg b * C.T)) (hsrcP b)
      (fun t0 v => hfrS b t0 v ((eu C.d).symm v)) X.k _ (hstripL b)
  let ftgt : ∀ b : Bool, FloerRelativeFrame X (Atube b) (Fin (2 * C.d)) (X.k - 1)
      ((dirA b).region (stA N b)).strip := fun b =>
    relFrame (Atube b) C (etgt C (sg b * C.T)) (htgtP b)
      (fun t0 v => hfrS b t0 v (negJ C.d ((eu C.d).symm v))) (X.k - 1) _ (hstripL b)
  have hsmoothEnd : ∀ (b : Bool) (F : PlaneCoord → (Fin (2 * C.d) → ℝ) ≃L[ℝ] X.target.E)
      (g : (Fin (2 * C.d) → ℝ) → EuclideanSpace ℝ (Fin (2 * C.d))),
      (∀ w ∈ ((dirA b).region (stA N b)).strip, ∀ v, F w v = efr C w (g v)) →
        IsSmoothFrameAlong X ((dirA b).region (stA N b)).strip id F := by
    intro b F g hF P v y hy
    have h := efr_smooth C P.base (g v) y hy.2
    have h2 : ContDiffAt ℝ ∞ (fun w => P.frame (toC X P.base (X.liftMap w) (efr C w (g v)))) y :=
      (P.frame : X.target.E →L[ℝ] (Fin P.dim → ℝ)).contDiff.contDiffAt.comp y h
    refine h2.contDiffWithinAt.congr (fun w hw => ?_) ?_
    · show P.frame (toC X P.base (X.liftMap w) (F w v)) = _
      rw [hF w hw.1]
    · show P.frame (toC X P.base (X.liftMap y) (F y v)) = _
      rw [hF y hy.1]
  have hch : ∀ (a b : Bool), a ≠ b → ∀ z ∈ punct N, D.S.change a b z = invc z :=
    fun a b hab z hz => sph_change_ne (rho N) (one_lt_rho hN) hab (punct_ne hz)
  have hch' : ∀ (a : Bool), ∀ z ∈ punct N, D.S.change a a z = z :=
    fun a z hz => sph_change_self (rho N) (one_lt_rho hN) a (punct_norm_lt hz)
  have hnot : ∀ a b : Bool, a ≠ b → b = !a := by
    intro a b hab; cases a <;> cases b <;> first | rfl | exact absurd rfl hab
  let d : FloerEL04Dictionary X D :=
    { endIdx := Equiv.refl Bool
      positive_end := rfl
      negative_end := rfl
      main_ends := fun _ => trivial
      tube := Atube
      inTube := fun b y hy => by
        have h := ((Atube b).log_exp (y 0 : FloerTime) 0 ((Atube b).zero _)).1
        rw [(Atube b).center] at h
        rw [hstripL b y hy]
        exact h
      endSrc := fsrc
      endTgt := ftgt
      lift := fun a => liftC a
      liftDeriv := fun a => dlift a
      srcFrame := fun a => srcFr C a
      tgtFrame := fun a => tgtFr C a
      smooth_lift := fun a => by
        rw [hpunct]; exact smooth_liftC a (isOpen_punct N) fun w hw => punct_ne hw
      lift_diffeo := fun a y hy => by
        rw [hpunct] at hy; exact bij_dlift a (punct_ne hy)
      smooth_srcFrame := fun a => by
        rw [hpunct]; exact smooth_srcFr C hu a fun w hw => punct_ne hw
      smooth_tgtFrame := fun a => by
        rw [hpunct]; exact smooth_tgtFr C hu a fun w hw => punct_ne hw
      smooth_endSrcFrame := fun b =>
        hsmoothEnd b _ (fun v => (eu C.d).symm v) fun w hw v => by
          show efr C (pt (w 0) (sg b * C.T)) ((eu C.d).symm v) = _
          rw [← hframe b w (hstripT b w hw)]
      smooth_endTgtFrame := fun b =>
        hsmoothEnd b _ (fun v => negJ C.d ((eu C.d).symm v)) fun w hw v => by
          show efr C (pt (w 0) (sg b * C.T)) (negJ C.d ((eu C.d).symm v)) = _
          rw [← hframe b w (hstripT b w hw)]
      lift_compat := fun a b y hy => by
        change Bool at a b; rw [hover] at hy
        by_cases hab : a = b
        · subst hab; refine ⟨0, ?_⟩; rw [hch' a y hy, Int.cast_zero, zero_smul, add_zero]
        · rw [hch a b hab y hy, hnot a b hab]; exact liftC_invc a (punct_ne hy)
      lift_inj := fun a b y hy y' hy' h => by
        change Bool at a b; rw [hpunct] at hy hy'
        obtain ⟨m, hm⟩ := h
        have h1 : chg a (liftC a y) = chg a (liftC b y' + (m : ℝ) • planeDir 0) :=
          congrArg (chg a) hm
        rw [chg_liftC a (punct_ne hy), per_int (chg_add_period a)] at h1
        show (sphChart (rho N) (one_lt_rho hN) a).symm y =
          (sphChart (rho N) (one_lt_rho hN) b).symm y'
        by_cases hab : a = b
        · subst hab; rw [chg_liftC a (punct_ne hy')] at h1; rw [h1]
        · have ha : a = !b := hnot b a (Ne.symm hab)
          have h2 : chg a (liftC b y') = invc y' := by rw [ha, chg_not, chg_liftC b (punct_ne hy')]
          rw [h2] at h1
          rw [h1, sph_symm_ne _ _ a (invc_ne (punct_ne hy')), sph_symm_ne _ _ b (punct_ne hy'),
            hnot a b hab]
          cases a <;> simp [invc_invc]
      disjoint_strips := by
        show Disjoint ((dirA true).region (stA N true)).strip
          ((dirA false).region (stA N false)).strip
        refine disjoint_left.2 fun y h1 h2 => ?_
        rw [strip_eq] at h1 h2
        change N - 1 < sg true * y 1 at h1; change N - 1 < sg false * y 1 at h2
        simp only [sg, if_true, Bool.false_eq_true, if_false] at h1 h2
        linarith
      cover := fun y => by
        by_cases h : N - 1 < |y 1|
        · refine ⟨0, Or.inr ?_⟩
          rw [Int.cast_zero, zero_smul, add_zero]
          by_cases h0 : 0 ≤ y 1
          · refine ⟨true, ?_⟩; show y ∈ ((dirA true).region (stA N true)).strip
            rw [strip_eq]; show N - 1 < sg true * y 1
            rw [abs_of_nonneg h0] at h; simpa [sg] using h
          · refine ⟨false, ?_⟩; show y ∈ ((dirA false).region (stA N false)).strip
            rw [strip_eq]; show N - 1 < sg false * y 1
            rw [abs_of_neg (not_le.1 h0)] at h; simpa [sg] using h
        · have h' := not_lt.1 h
          have hex : ∃ a : Bool, sg a * y 1 = |y 1| := by
            by_cases h0 : 0 ≤ y 1
            · exact ⟨true, by simp [sg, abs_of_nonneg h0]⟩
            · exact ⟨false, by simp [sg, abs_of_neg (not_le.1 h0)]⟩
          obtain ⟨a, ha⟩ := hex
          have h0 : 0 ≤ sg a * y 1 := ha ▸ abs_nonneg _
          have h1 : sg a * y 1 ≤ N - 1 := ha ▸ h'
          have hle : ‖chg a y‖ ≤ 1 := by
            rw [norm_chg]; refine Real.exp_le_one_iff.2 ?_; have := Real.pi_pos; nlinarith
          have hlt : r0 N < ‖chg a y‖ :=
            not_le.1 fun hle' => by have := (norm_chg_le_r0 (N := N) a y).1 hle'; linarith
          have hmem : chg a y ∈ punct N :=
            ⟨hlt, lt_of_le_of_lt hle (one_lt_inv (r0_pos N) (r0_lt_one hN))⟩
          obtain ⟨m, hm⟩ := liftC_chg a y
          refine ⟨m, Or.inl ⟨a, chg a y, ⟨?_, ?_⟩, hm⟩⟩
          · show chg a y ∈ Metric.ball (0 : PlaneCoord) 2; rw [mem_ball_zero_iff]; linarith
          · have h2 : chg a y ∈ D.puncturedTarget a := by rw [hpunct]; exact hmem
            exact h2.2
      collar_lift := fun b y _ => liftC_chg b y
      collar_exact := fun a b z hz hl => by
        change Bool at a b; rw [hpunct] at hz
        have hz0 := punct_ne hz
        set w := liftC a z
        have hcw : chg a w = z := chg_liftC a hz0
        change w ∈ ((dirA b).region (stA N b)).strip at hl
        rw [strip_eq] at hl; change N - 1 < sg b * w 1 at hl
        have hn : ‖z‖ = Real.exp (-(2 * Real.pi) * (sg a * w 1)) := by rw [← hcw, norm_chg]
        have hlo : -N < sg a * w 1 := by
          have h := hz.2; rw [hn, r0, ← Real.exp_neg, neg_neg, Real.exp_lt_exp] at h
          have := Real.pi_pos; nlinarith
        have hhi : sg a * w 1 < N := by
          have h := hz.1; rw [hn, r0, Real.exp_lt_exp] at h
          have := Real.pi_pos; nlinarith
        have hb : sg b * w 1 < N := by
          have h : sg b = sg a ∨ sg b = -sg a := by cases a <;> cases b <;> simp [sg]
          rcases h with h | h <;> rw [h] <;> linarith
        have hcol : w ∈ ((dirA b).region (stA N b)).collarStrip 1 := by
          refine ⟨?_, ?_⟩ <;> rw [dist_eq] <;> linarith
        show (sphChart (rho N) (one_lt_rho hN) a).symm z ∈
          (sphChart (rho N) (one_lt_rho hN) b).symm ''
            (chg b '' ((dirA b).region (stA N b)).collarStrip 1)
        refine ⟨chg b w, ⟨w, hcol, rfl⟩, ?_⟩
        by_cases hab : a = b
        · subst hab; rw [hcw]
        · have h : chg b w = invc z := by rw [hnot a b hab, chg_not, hcw]
          rw [h, sph_symm_ne _ _ b (invc_ne hz0), sph_symm_ne _ _ a hz0, hnot a b hab]
          cases a <;> simp [invc_invc]
      collar_src := fun b y hy v => by
        change Bool at b
        have hyc : y ∈ ((dirA b).region (stA N b)).collarStrip 1 := hy
        have hyT : T' < sg b * y 1 := by have h1 := hyc.1; rw [dist_eq] at h1; linarith
        obtain ⟨m, hm⟩ := liftC_chg b y
        show (srcFr C b (chg b y)).symm (efr C (pt (y 0) (sg b * C.T)) ((eu C.d).symm v)) =
          (1 : Matrix (Fin (2 * C.d)) (Fin (2 * C.d)) ℝ).mulVec v
        rw [srcFr_symm_apply, hm, efr_per_int, ← hframe b y hyT,
          ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.apply_symm_apply,
          Matrix.one_mulVec]
      collar_tgt := fun b y hy v => by
        change Bool at b
        have hyc : y ∈ ((dirA b).region (stA N b)).collarStrip 1 := hy
        have hyT : T' < sg b * y 1 := by have h1 := hyc.1; rw [dist_eq] at h1; linarith
        obtain ⟨m, hm⟩ := liftC_chg b y
        show (tgtFr C b (chg b y)).symm
            (efr C (pt (y 0) (sg b * C.T)) (negJ C.d ((eu C.d).symm v))) =
          (rhoM C.d (lam b (chg b y))).mulVec v
        rw [tgtFr_symm_apply C b (chg_ne b y), hm, efr_per_int, ← hframe b y hyT,
          ContinuousLinearEquiv.symm_apply_apply, negJ_apply, map_neg, JmL_JmL, neg_neg,
          ← rhoM_eu, ContinuousLinearEquiv.apply_symm_apply]
      src_compat := fun ξ hξ a b => by
        change Bool at a b; rw [hover]
        filter_upwards [ae_restrict_of_ae (ae_liftC a (ae_periodic_int hξ)),
          ae_restrict_mem (isOpen_punct N).measurableSet] with y hy hmem
        have hy0 := punct_ne hmem
        show (srcFr C b (D.S.change a b y)).symm (ξ (liftC b (D.S.change a b y))) =
          (1 : Matrix (Fin (2 * C.d)) (Fin (2 * C.d)) ℝ).mulVec ((srcFr C a y).symm (ξ (liftC a y)))
        rw [Matrix.one_mulVec]
        by_cases hab : a = b
        · subst hab; rw [hch' a y hmem]
        · obtain ⟨m, hm⟩ := liftC_invc a hy0
          rw [hch a b hab y hmem, hnot a b hab, srcFr_symm_apply, srcFr_symm_apply, hm,
            efr_per_int, hy hy0 m]
      tgt_compat := fun η hη _ a b => by
        change Bool at a b; rw [hover]
        filter_upwards [ae_restrict_of_ae (ae_liftC a (ae_periodic_int hη)),
          ae_restrict_mem (isOpen_punct N).measurableSet] with y hy hmem
        have hy0 := punct_ne hmem
        show (tgtFr C b (D.S.change a b y)).symm (η (liftC b (D.S.change a b y)) (planeDir 0)) =
          (tgtT C.d N hN (X.k + 2) a b ((sphChart (rho N) (one_lt_rho hN) a).symm y)).mulVec
            ((tgtFr C a y).symm (η (liftC a y) (planeDir 0)))
        by_cases hab : a = b
        · subst hab
          rw [hch' a y hmem,
            show tgtT C.d N hN (X.k + 2) a a ((sphChart (rho N) (one_lt_rho hN) a).symm y) = 1
              from if_pos rfl, Matrix.one_mulVec]
        · obtain ⟨m, hm⟩ := liftC_invc a hy0
          have htr : tgtT C.d N hN (X.k + 2) a b ((sphChart (rho N) (one_lt_rho hN) a).symm y) =
              rhoM C.d (-(cxi y) ^ 2) := by
            rw [tgtT, if_neg hab]
            show rhoM C.d (-(cxi (sphChart (rho N) (one_lt_rho hN) a
              ((sphChart (rho N) (one_lt_rho hN) a).symm y))) ^ 2) = _
            rw [sph_change_self _ _ a (punct_norm_lt hmem)]
          have hlam : -(cxi y) ^ 2 * lam a y = lam (!a) (invc y) := by
            have h := lam_invc a hy0; have hc := cxi_ne hy0
            rw [← h, mul_comm (lam (!a) (invc y)), ← mul_assoc, neg_mul_neg,
              mul_inv_cancel₀ (pow_ne_zero 2 hc), one_mul]
          rw [hch a b hab y hmem, htr, hnot a b hab, tgtFr_symm_apply C (!a) (invc_ne hy0),
            tgtFr_symm_apply C a hy0, rhoM_eu, rhoE_rhoE, hlam, hm, efr_per_int, hy hy0 m] }
  refine ⟨{
    R' := R'
    C := C
    hd := hd
    Cn := Cn
    T' := T'
    N := N
    hN := hN
    hTN := rfl
    hcut := hcut
    E := E
    hDa := cylD_admissible C Cn hN (X.k + 2) E hu le_rfl X.small.1 X.small.2.1 X.small.2.2.1
    dict := d
    hmatch := ⟨fun P => by
      have h : P.uCoord = uC X P.base := by
        funext y; show X.localMap P.base (floerTS y) = uC X P.base y
        rw [localMap_eq, Function.comp_apply, ← FloerThickening.Bridge.tsE_apply,
          ContinuousLinearEquiv.symm_apply_apply]
      rw [h]
      exact (contDiffOn_uC hu P.base).mono fun y hy => P.inPatch (subset_closure hy),
      fun a => by
        change Bool at a; rw [hpunct]
        exact core_coefficients C Cn hu (r0_pos N) a fun z hz => ⟨punct_ne hz, punct_half hz⟩,
      fun b => by
        change Bool at b
        exact end_coefficients C Cn hu (E b).pack.S (sg b * C.T)
          (CylinderRegion.isOpen_strip _) (fun z hz => hframe b z (hstripT b z hz))
          (fun z hz x => Bc_tail C Cn hu (E b) (hstripT b z hz) x)⟩
    hendIdx := rfl
    hlift := fun _ => rfl
    hsrcFr := fun _ => rfl
    htgtFr := fun _ => rfl
    hendSrc_fr := fun _ _ => rfl
    hendTgt_fr := fun _ _ => rfl
    hframe_end := hframe }⟩

end PresentationCut

/-! ### 3. Representative-level correspondence helpers -/

section RepHelpers

theorem exists_src_corr_of_mem
    {x : FloerOperatorDatum} {ι : Type} [Fintype ι] [DecidableEq ι]
    {D : CylindricalEllipticData ι} {δb : ℝ}
    (hA : D.Admissible x.raw.k δb x.raw.δ)
    (dict : FloerEL04Dictionary x.raw D)
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (ms : FloerSourceModel x W)
    {s : SrcTuple D} (hs : s ∈ srcSections D x.raw.k δb x.raw.δ) :
    ∃ ξ ∈ ms.choice.sourceCarrier, dict.SrcCorr δb x.raw.δ ξ s := by
  set δ : ℝ := x.raw.δ
  have h4 := four_le_order x
  have hk1 : 1 ≤ x.raw.k := le_trans (by norm_num) h4
  set fr : BridgeFrames dict :=
    { T := D.src
      smoothT := hA.smoothSrc
      P := dict.srcFrame
      smoothP := dict.smooth_srcFrame
      Fr := fun b => (dict.endSrc b).frame
      smoothFr := dict.smooth_endSrcFrame
      periodicFr := fun b => (dict.endSrc b).periodic_frame
      M := fun b => (endD dict b).srcFrame
      M_eq := fun _ => Or.inl rfl
      collar := fun b y hy v => dict.collar_src b y hy v
      compat := fun w => dict.src_compat (fun _ => w) (Eventually.of_forall fun _ => rfl) }
  obtain ⟨c, hct, hN1, -, -⟩ := exists_choice dict
  have hN : ∀ b, sig dict b ≤ c.cut := fun b => by linarith [hN1 b]
  have hE : ∀ e y, srcEndExpr D δb δ s e y =
      Real.exp (-(δ * (D.endData e).region.distance y)) • s.2.2 e y := by
    intro e y; unfold srcEndExpr
    rw [hs.2.1 e (main_end e dict), weight_end dict, zero_add, neg_mul]
  have hcol : ∀ b, ∀ᵐ y ∂(volume.restrict (endD dict b).collar),
      s.1 (endD dict b).chartIdx ((endD dict b).change y) =
        (fr.M b y).mulVec (Real.exp (-(δ * (reg dict b).distance y)) • s.2.2 (dict.endIdx b) y) := by
    intro b; filter_upwards [hs.2.2.2 (dict.endIdx b)] with y hy; rw [hE] at hy; exact hy
  obtain ⟨ξ, hξp, hξl, hξt, hcore, hend⟩ := section_of_tuple fr hA hk1 (δ := δ) (N := c.cut)
    hN dict.endSrc (fun _ _ => rfl) s.1 hs.1.1 hs.1.2
    (fun b => s.2.2 (dict.endIdx b)) (fun b i => hs.2.2.1 (dict.endIdx b) i) hcol
  have hmemc : ξ ∈ alongSet x c x.raw.k := ⟨Eventually.of_forall fun y => hξp y, hξl, fun b => by rw [hct]; exact hξt b⟩
  refine ⟨ξ, alongSet_change c ms.choice _ h4 le_rfl hmemc, fun a => ?_, fun b => ?_⟩
  · filter_upwards [hcore a] with z hz
    show s.1 a z = (dict.srcFrame a z).symm (ξ (dict.lift a z))
    rw [hz]; exact ((dict.srcFrame a z).symm_apply_apply _).symm
  · filter_upwards [hend b] with y hy
    rw [hE]; show _ = ((dict.endSrc b).frame y).symm (ξ y)
    rw [hy]; exact (((dict.endSrc b).frame y).symm_apply_apply _).symm

theorem exists_tgt_corr_of_mem
    {x : FloerOperatorDatum} {ι : Type} [Fintype ι] [DecidableEq ι]
    {D : CylindricalEllipticData ι} {δb : ℝ}
    (hA : D.Admissible x.raw.k δb x.raw.δ)
    (dict : FloerEL04Dictionary x.raw D)
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (mt : FloerTargetModel x Y)
    {η : TgtTuple D} (hη : η ∈ tgtSections D x.raw.k δb x.raw.δ) :
    ∃ ζ ∈ mt.choice.targetCarrier, dict.TgtCorr ζ η := by
  set δ : ℝ := x.raw.δ
  have h4 := four_le_pred_order x
  have hmk : x.raw.k - 1 ≤ x.raw.k := Nat.sub_le _ _
  have hk1 : 1 ≤ x.raw.k - 1 := le_trans (by norm_num) h4
  set fr : BridgeFrames dict :=
    { T := D.tgt
      smoothT := hA.smoothTgt
      P := dict.tgtFrame
      smoothP := dict.smooth_tgtFrame
      Fr := fun b => (dict.endTgt b).frame
      smoothFr := dict.smooth_endTgtFrame
      periodicFr := fun b => (dict.endTgt b).periodic_frame
      M := fun b => (endD dict b).tgtFrame
      M_eq := fun _ => Or.inr rfl
      collar := fun b y hy v => dict.collar_tgt b y hy v
      compat := fun w => by
        have hp : Function.Periodic (fun _ : PlaneCoord => w) (planeDir 0) := fun _ => rfl
        have h := dict.tgt_compat (antiForm x fun _ => w)
          (Eventually.of_forall fun y => antiForm_periodic hp y) (antiForm_antilinear _)
        have e : (fun a y => (dict.tgtFrame a y).symm
              (antiForm x (fun _ => w) (dict.lift a y) (planeDir 0))) =
            fun a y => (dict.tgtFrame a y).symm w := by
          funext a y; rw [antiForm_zero]
        rwa [e] at h }
  obtain ⟨c, hct, hN1, hJp, hJm⟩ := exists_choice dict
  have hN : ∀ b, sig dict b ≤ c.cut := fun b => by linarith [hN1 b]
  have hwt : ∀ e y, tgtWeighted D δb δ η e y =
      Real.exp (δ * (D.endData e).region.distance y) • η.2 e y := by
    intro e y; unfold tgtWeighted; rw [weight_end dict]
  have hcancel : ∀ (t : ℝ) (v : ι → ℝ), Real.exp (-t) • Real.exp t • v = v := by
    intro t v; rw [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
  have hcol : ∀ b, ∀ᵐ y ∂(volume.restrict (endD dict b).collar),
      η.1 (endD dict b).chartIdx ((endD dict b).change y) =
        (fr.M b y).mulVec (Real.exp (-(δ * (reg dict b).distance y)) •
          tgtWeighted D δb δ η (dict.endIdx b) y) := by
    intro b; filter_upwards [hη.2.2 (dict.endIdx b)] with y hy
    rw [hwt]; exact hy.trans (congrArg _ (hcancel _ _).symm)
  obtain ⟨ξ, hξp, hξl, hξt, hcore, hend⟩ := section_of_tuple fr hA (m := x.raw.k - 1) hk1
    (δ := δ) (N := c.cut) hN dict.endTgt (fun _ _ => rfl) η.1 hη.1.1 hη.1.2
    (fun b => tgtWeighted D δb δ η (dict.endIdx b))
    (fun b i => hη.2.1 (dict.endIdx b) i) hcol
  have hin : ∀ (b : Bool) (y : PlaneCoord), c.cut - 1 / 2 ≤ y 1 →
      x.raw.map.outward b y ∈ (c.tube b).image (y 0 : FloerTime) := by
    intro b y hy
    have hs : reflectAt b y ∈ (reg dict b).strip := by rw [mem_strip, reflect_reflect]; linarith [hN1 b]
    have h := dict.inTube b _ hs
    rw [liftMap_reflect, reflectAt_apply_zero] at h; rw [hct]; exact h
  have htl : ∀ b, IsFloerTail (x.raw.k - 1) x.raw.δ c.cut (x.raw.tubeExpr b (c.tube b) ξ) := by
    intro b; rw [hct]; exact hξt b
  have h0 : ξ ∈ alongSet x c (x.raw.k - 1) := ⟨Eventually.of_forall fun y => hξp y, hξl, htl⟩
  have h1 : jField x.raw ξ ∈ alongSet x c (x.raw.k - 1) :=
    ⟨Eventually.of_forall fun y => jField_periodic x.raw hξp y,
      jField_local x h4 hmk ξ hξl,
      fun b => jField_tail x c h4 hmk hJp hJm hin ξ hξp hξl b (htl b)⟩
  have hζc : antiForm x ξ ∈ c.targetCarrier := by
    refine mem_targetCarrier_iff.2 ⟨Eventually.of_forall fun y => antiForm_periodic hξp y,
      antiForm_antilinear ξ, fun d => ?_⟩
    show component x d (antiForm x ξ) ∈ alongSet x c (x.raw.k - 1)
    fin_cases d
    · have e : component x 0 (antiForm x ξ) = ξ := funext fun y => antiForm_zero ξ y
      show component x 0 (antiForm x ξ) ∈ _; rw [e]; exact h0
    · have e : component x 1 (antiForm x ξ) = jField x.raw ξ := funext fun y => antiForm_one ξ y
      show component x 1 (antiForm x ξ) ∈ _; rw [e]; exact h1
  have hζS : antiForm x ξ ∈ mt.choice.targetCarrier := by
    have hmem : antiForm x ξ ∈ (targetSpace mt.choice).sub := by rw [targetSpace_sub mt.choice c]; exact hζc
    exact hmem
  refine ⟨antiForm x ξ, hζS, fun a => ?_, fun b => ?_⟩
  · filter_upwards [hcore a] with z hz
    rw [antiForm_zero, hz]; exact ((dict.tgtFrame a z).symm_apply_apply _).symm
  · filter_upwards [hend b] with y hy
    rw [antiForm_zero, hy]
    refine Eq.trans ?_ (((dict.endTgt b).frame y).symm_apply_apply _).symm
    show _ = Real.exp (-(δ * (reg dict b).distance y)) • tgtWeighted D δb δ η (dict.endIdx b) y
    rw [hwt]; exact (hcancel _ _).symm

theorem src_rel_ae_eq {x : FloerOperatorDatum} {W : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] (ms : FloerSourceModel x W)
    {w : W} {ξ₁ ξ₂ : PlaneCoord → x.raw.target.E}
    (h1 : ms.rel w ξ₁) (h2 : ms.rel w ξ₂) :
    ξ₁ =ᵐ[volume] ξ₂ := by
  have hsub : ms.rel 0 (ξ₁ - ξ₂) := by
    have h := ms.isRealization.rel_add w (-1 • w) ξ₁ (-1 • ξ₂) h1
      (ms.isRealization.rel_smul (-1) w ξ₂ h2)
    simpa [neg_one_smul, sub_eq_add_neg] using h
  have hmem : ξ₁ - ξ₂ ∈ alongSet x ms.choice x.raw.k := ms.isRealization.rep_mem 0 (ξ₁ - ξ₂) hsub
  have hn0 : ms.choice.alongNorm x.raw.k x.raw.δ (ξ₁ - ξ₂) = 0 := by
    have h := ms.isRealization.norm_rep 0 (ξ₁ - ξ₂) hsub
    rw [norm_zero] at h
    exact h.symm
  have ht := (Seminorm.alongSeminorm x ms.choice x.raw.k).2.2.2
    (fun _ => ξ₁ - ξ₂) (fun _ => hmem) (fun n => by rw [hn0]; positivity)
  filter_upwards [ht] with y hy
  exact sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hy)

theorem tgt_rel_ae_eq {x : FloerOperatorDatum} {Y : Type}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (mt : FloerTargetModel x Y)
    {w : Y} {ζ₁ ζ₂ : PlaneCoord → (PlaneCoord →L[ℝ] x.raw.target.E)}
    (h1 : mt.rel w ζ₁) (h2 : mt.rel w ζ₂) :
    ∀ᵐ y : PlaneCoord, ζ₁ y (planeDir 0) = ζ₂ y (planeDir 0) := by
  have hsub : mt.rel 0 (ζ₁ - ζ₂) := by
    have h := mt.isRealization.rel_add w (-1 • w) ζ₁ (-1 • ζ₂) h1
      (mt.isRealization.rel_smul (-1) w ζ₂ h2)
    simpa [neg_one_smul, sub_eq_add_neg] using h
  have hmem := mt.isRealization.rep_mem 0 (ζ₁ - ζ₂) hsub
  have hn0 : mt.choice.targetNorm (ζ₁ - ζ₂) = 0 := by
    have h := mt.isRealization.norm_rep 0 (ζ₁ - ζ₂) hsub
    rw [norm_zero] at h
    exact h.symm
  have ht := (Seminorm.alongSeminorm x mt.choice (x.raw.k - 1)).2.2.2
    (fun _ => component x 0 (ζ₁ - ζ₂))
    (fun _ => (mem_targetCarrier_iff.1 hmem).2.2 0)
    (fun n => ((targetNorm_component mt.choice (ζ₁ - ζ₂) 0).trans hn0.le).trans (by positivity))
  filter_upwards [ht] with y hy
  have h0 : component x 0 (ζ₁ - ζ₂) y = 0 := tendsto_nhds_unique tendsto_const_nhds hy
  exact sub_eq_zero.mp h0

/-- Fundamental lemma of calculus of variations on an open set `U ⊆ PlaneCoord`. -/
theorem ae_eq_of_integral_mul_eq {U : Set PlaneCoord} (hU : IsOpen U)
    {g₁ g₂ : PlaneCoord → ℝ}
    (h1 : LocallyIntegrableOn g₁ U volume) (h2 : LocallyIntegrableOn g₂ U volume)
    (heq : ∀ φ, IsChartTestFunction U φ → (∫ x in U, g₁ x * φ x) = ∫ x in U, g₂ x * φ x) :
    g₁ =ᵐ[volume.restrict U] g₂ := by
  have hw1 : chartWeakDeriv U 0 (fun _ => 0) (fun x => g₁ x - g₂ x) := by
    refine ⟨locallyIntegrableOn_const 0, h1.sub h2, fun φ hφ => ?_⟩
    have i1 := hφ.integrableOn_mul hU h1
    have i2 := hφ.integrableOn_mul hU h2
    have hsub : (fun x => (g₁ x - g₂ x) * φ x) = fun x => g₁ x * φ x - g₂ x * φ x :=
      funext fun x => sub_mul _ _ _
    rw [hsub, integral_sub i1 i2, heq φ hφ, sub_self, neg_zero]
    simp
  have hw2 : chartWeakDeriv U 0 (fun _ => 0) (fun _ => 0) :=
    ⟨locallyIntegrableOn_const 0, locallyIntegrableOn_const 0, fun _ _ => by simp⟩
  filter_upwards [hw1.ae_unique hU hw2] with x hx
  exact sub_eq_zero.mp hx

/-- Two weak images of the same `u` under `L` agree almost everywhere on an open domain `U`. -/
theorem weakEquation_rhs_ae_eq {ι : Type} [Fintype ι] (L : ChartFirstOrder ι)
    {U : Set PlaneCoord} (hU : IsOpen U) {u η₁ η₂ : PlaneCoord → ι → ℝ}
    (h1 : L.WeakEquation U u η₁) (h2 : L.WeakEquation U u η₂) :
    ∀ b : ι, (fun x => η₁ x b) =ᵐ[volume.restrict U] fun x => η₂ x b := by
  intro b
  let pr : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) b
  have hl1 : LocallyIntegrableOn (fun x => η₁ x b) U volume := fun x hx => by
    obtain ⟨s, hs, hInt⟩ := h1.2.1 x hx
    exact ⟨s, hs, pr.integrable_comp hInt⟩
  have hl2 : LocallyIntegrableOn (fun x => η₂ x b) U volume := fun x hx => by
    obtain ⟨s, hs, hInt⟩ := h2.2.1 x hx
    exact ⟨s, hs, pr.integrable_comp hInt⟩
  refine ae_eq_of_integral_mul_eq hU hl1 hl2 fun φ hφ => ?_
  have e1 := h1.2.2 b φ hφ
  have e2 := h2.2.2 b φ hφ
  unfold ChartFirstOrder.defect nodeDefectPairing at e1 e2
  linarith

private theorem chartWeakDerivWord_ae_zero (U : Set PlaneCoord) :
    ∀ (w : List PlaneCoord) {f : PlaneCoord → ℝ},
      f =ᵐ[volume.restrict U] 0 → chartWeakDerivWord U w f (fun _ => 0)
  | [], _, h => h
  | _ :: w, _, h => ⟨fun _ => 0, chartWeakDerivWord_ae_zero U w h,
      locallyIntegrableOn_const 0, locallyIntegrableOn_const 0, fun _ _ => by simp⟩

private theorem chartSobolevNorm_eq_zero_of_ae' (U : Set PlaneCoord) (k : ℕ)
    {f : PlaneCoord → ℝ} (h : f =ᵐ[volume.restrict U] 0) :
    chartSobolevNorm U k 2 f = 0 := by
  have hjet : HasChartWeakJet U k 2 f (fun _ _ => 0) := fun ab _ =>
    ⟨chartWeakDerivWord_ae_zero U (chartDirectionWord ab) h,
      ⟨measurable_const.aestronglyMeasurable, by simp⟩⟩
  have hle : chartSobolevNormPow U k 2 f ≤ chartJetNormPow U k 2 (fun _ _ => 0) :=
    iInf₂_le _ hjet
  have h0 : chartJetNormPow U k 2 (fun _ _ => 0) = 0 := by simp [chartJetNormPow]
  have htop : chartSobolevNormPow U k 2 f = 0 := le_antisymm (hle.trans_eq h0) (zero_le _)
  unfold chartSobolevNorm chartSobolevENorm
  rw [htop]; simp

private theorem endSobolevNorm_eq_zero_of_ae' (r : CylinderRegion) (k : ℕ)
    {f : PlaneCoord → ℝ} (h : f =ᵐ[volume.restrict r.strip] 0) :
    endSobolevNorm r k f = 0 := by
  have hjet : HasEndWeakJet r k f (fun _ _ => 0) := fun ab _ =>
    ⟨chartWeakDerivWord_ae_zero r.strip (chartDirectionWord ab) h, by simp⟩
  have hle : (⨅ (G : ℕ × ℕ → PlaneCoord → ℝ) (_ : HasEndWeakJet r k f G),
      endJetNormPow r k G) ≤ endJetNormPow r k (fun _ _ => 0) :=
    iInf₂_le _ hjet
  have h0 : endJetNormPow r k (fun _ _ => 0) = 0 := by
    simp [endJetNormPow, show (0 : ℝ) < (2 : ℝ) by norm_num]
  have htop : (⨅ (G : ℕ × ℕ → PlaneCoord → ℝ) (_ : HasEndWeakJet r k f G),
      endJetNormPow r k G) = 0 := le_antisymm (hle.trans_eq h0) (zero_le _)
  rw [endSobolevNorm, htop]
  simp [show (0 : ℝ) < (1 / (2 : ℝ)) by norm_num]

/-- If `η ∈ tgtSections` vanishes a.e. on every punctured target and end strip, then `tgtNorm η = 0`. -/
theorem tgtNorm_eq_zero_of_ae_zero {ι : Type} [Fintype ι] [DecidableEq ι]
    {D : CylindricalEllipticData ι} {k : ℕ} {δb δm : ℝ} (_hD : D.Admissible k δb δm)
    {η : TgtTuple D} (_hη : η ∈ tgtSections D k δb δm)
    (hcore : ∀ a i, ∀ᵐ y ∂(volume.restrict (D.puncturedTarget a)), η.1 a y i = 0)
    (hend : ∀ e i, ∀ᵐ y ∂(volume.restrict (D.endData e).region.strip), η.2 e y i = 0) :
    tgtNorm D k δb δm η = 0 := by
  have h1 : D.puncturedSobolevNorm (k - 1) 2 η.1 = 0 := by
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun i _ => ?_
    refine chartSobolevNorm_eq_zero_of_ae' (D.puncturedCore a) _ ?_
    exact ae_restrict_of_ae_restrict_of_subset
      (show D.puncturedCore a ⊆ D.puncturedTarget a from
        fun y hy => ⟨(subset_closure.trans (D.S.relCompact_core a).2) hy.1, hy.2⟩) (hcore a i)
  have h2 : ∑ e, endSobolevNormVec (D.endData e).region (k - 1) (tgtWeighted D δb δm η e) = 0 := by
    refine Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun i _ => ?_
    refine endSobolevNorm_eq_zero_of_ae' (D.endData e).region (k - 1) ?_
    filter_upwards [hend e i] with y hy
    change (Real.exp (D.endWeight δb δm e * (D.endData e).region.distance y) • η.2 e y) i = 0
    simp [hy]
  unfold tgtNorm
  rw [h1, h2, add_zero]

/-- If `s ∈ srcSections` (all ends main) vanishes a.e. on every punctured target and end strip,
then `srcNorm s = 0`. -/
theorem srcNorm_eq_zero_of_ae_zero {ι : Type} [Fintype ι] [DecidableEq ι]
    {D : CylindricalEllipticData ι} {k : ℕ} {δb δm : ℝ} (_hD : D.Admissible k δb δm)
    (hmain : ∀ e, (D.endData e).spectral.isMain)
    {s : SrcTuple D} (hs : s ∈ srcSections D k δb δm)
    (hcore : ∀ a i, ∀ᵐ y ∂(volume.restrict (D.puncturedTarget a)), s.1 a y i = 0)
    (hend : ∀ e i, ∀ᵐ y ∂(volume.restrict (D.endData e).region.strip), srcEndExpr D δb δm s e y i = 0) :
    srcNorm D k s = 0 := by
  have h1 : D.puncturedSobolevNorm k 2 s.1 = 0 := by
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun i _ => ?_
    refine chartSobolevNorm_eq_zero_of_ae' (D.puncturedCore a) _ ?_
    exact ae_restrict_of_ae_restrict_of_subset
      (show D.puncturedCore a ⊆ D.puncturedTarget a from
        fun y hy => ⟨(subset_closure.trans (D.S.relCompact_core a).2) hy.1, hy.2⟩) (hcore a i)
  have h2 : ∑ e, ((∑ i, |s.2.1 e i|) + endSobolevNormVec (D.endData e).region k (s.2.2 e)) = 0 := by
    refine Finset.sum_eq_zero fun e _ => ?_
    have hc0 : s.2.1 e = 0 := hs.2.1 e (hmain e)
    have hsc : ∑ i, |s.2.1 e i| = 0 := Finset.sum_eq_zero fun i _ => by simp [hc0]
    have hse : endSobolevNormVec (D.endData e).region k (s.2.2 e) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      refine endSobolevNorm_eq_zero_of_ae' (D.endData e).region k ?_
      filter_upwards [hend e i] with y hy
      unfold srcEndExpr at hy
      rw [hc0, zero_add, Pi.smul_apply, smul_eq_mul] at hy
      exact (mul_eq_zero.mp hy).resolve_left (Real.exp_ne_zero _)
    rw [hsc, hse, add_zero]
  unfold srcNorm
  rw [h1, h2, add_zero]

end RepHelpers

/-! ### 4. Complete geometric partner package for `FloerEndFixedUnitaryGauge` -/

section PartnerAssembly

attribute [local instance] CylindricalFredholmRealization.normedS
  CylindricalFredholmRealization.spaceS CylindricalFredholmRealization.completeS
  CylindricalFredholmRealization.normedT CylindricalFredholmRealization.spaceT
  CylindricalFredholmRealization.completeT

/-- Complete analytic and geometric package for a smooth end-constant Floer datum `m` and
end-fixed smooth unitary gauge `G`. -/
structure PartnerPackage {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m : FloerModelledDatum T p q k δ) (G : FloerEndFixedUnitaryGauge m) : Type 2 where
  P : PresentationCutData m.stage.includeData.1.raw G.endCut
  rD : CylindricalFredholmRealization (cylD P.C P.Cn P.hN (m.stage.includeData.1.raw.k + 2) P.E)
    m.stage.includeData.1.raw.k (1 / 2) m.stage.includeData.1.raw.δ
  rB : CylindricalFredholmRealization (constCylD P.C P.Cn P.hN (m.stage.includeData.1.raw.k + 2) P.E P.hd)
    m.stage.includeData.1.raw.k (1 / 2) m.stage.includeData.1.raw.δ
  eSB : rB.Xs ≃L[ℝ] rD.Xs
  eTB : rB.Xt ≃L[ℝ] rD.Xt
  es : rD.Xs ≃L[ℝ] m.W
  et : rD.Xt ≃L[ℝ] m.Y
  hes : ∀ u s ξ, rD.relS u s → P.dict.SrcCorr (1 / 2) m.stage.includeData.1.raw.δ ξ s →
    ξ ∈ m.src.choice.sourceCarrier → m.src.rel (es u) ξ
  het : ∀ v η ζ, rD.relT v η → P.dict.TgtCorr ζ η →
    ζ ∈ m.tgt.choice.targetCarrier → m.tgt.rel (et v) ζ
  heSB_rel : ∀ u s, rB.relS u s → rD.relS (eSB u) s
  heTB_rel : ∀ v η, rB.relT v η → rD.relT (eTB v) η
  J_Xs : ContinuousComplexStruct rD.Xs
  J_Xt : ContinuousComplexStruct rD.Xt
  hJXs_rel : ∀ u s, rD.relS u s → rD.relS (J_Xs.J u) (mulJmSrc _ s)
  hJXt_rel : ∀ v η, rD.relT v η → rD.relT (J_Xt.J v) (mulJmTgt _ η)
  cW : ContinuousComplexStruct m.W
  cY : ContinuousComplexStruct m.Y
  B_row : rD.Xs →L[ℝ] rD.Xt
  B : m.W →L[ℝ] m.Y
  hB_row_eq : B_row = (eTB : rB.Xt →L[ℝ] rD.Xt).comp (rB.op.comp (eSB.symm : rD.Xs →L[ℝ] rB.Xs))
  hop_eq : m.op = (et : rD.Xt →L[ℝ] m.Y).comp (rD.op.comp (es.symm : m.W →L[ℝ] rD.Xs))
  hB_eq : B = (et : rD.Xt →L[ℝ] m.Y).comp (B_row.comp (es.symm : m.W →L[ℝ] rD.Xs))
  hB_fred : fredholmCondition B
  hB_J : ∀ w, B (cW.J w) = cY.J (B w)
  he_J : ∀ w, G.e (cW.J w) = cW.J (G.e w)
  hf_J : ∀ y, G.f (cY.J y) = cY.J (G.f y)

private theorem rel_sub_of_realization' {T X : Type} [AddCommGroup T] [Module ℝ T]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {rel : X → T → Prop} {carrier : Set T} {nrm : T → ℝ}
    (r : IsClassRealization X rel carrier nrm) {x₁ x₂ : X} {t₁ t₂ : T}
    (h1 : rel x₁ t₁) (h2 : rel x₂ t₂) : rel (x₁ - x₂) (t₁ - t₂) := by
  have h := r.rel_add x₁ (-1 • x₂) t₁ (-1 • t₂) h1 (r.rel_smul (-1) x₂ t₂ h2)
  simpa [neg_one_smul, sub_eq_add_neg] using h

theorem isoOfRealization_symm_rel {T X₁ X₂ : Type} [AddCommGroup T] [Module ℝ T]
    [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂]
    {rel₁ : X₁ → T → Prop} {rel₂ : X₂ → T → Prop} {carrier : Set T} {nrm : T → ℝ}
    (r₁ : IsClassRealization X₁ rel₁ carrier nrm)
    (r₂ : IsClassRealization X₂ rel₂ carrier nrm)
    {u : X₂} {t : T} (h : rel₂ u t) :
    rel₁ ((isoOfRealization r₁ r₂).symm u) t := by
  obtain ⟨t₀, ht₀⟩ := r₁.exists_rep ((isoOfRealization r₁ r₂).symm u)
  have h1 : rel₂ u t₀ := by
    simpa using isoOfRealization_rel r₁ r₂ ht₀
  have h0 : rel₂ 0 (t₀ - t) := by
    simpa [sub_self] using rel_sub_of_realization' r₂ h1 h
  have hn0 : nrm (t₀ - t) = 0 := by
    rw [← r₂.norm_rep 0 _ h0, norm_zero]
  obtain ⟨v, hv⟩ := r₁.surj t (r₂.rep_mem u t h)
  have hsub := rel_sub_of_realization' r₁ ht₀ hv
  have heq : (isoOfRealization r₁ r₂).symm u = v :=
    sub_eq_zero.mp (norm_eq_zero.mp (by rw [r₁.norm_rep _ _ hsub, hn0]))
  rwa [heq]

set_option maxHeartbeats 1200000 in
theorem exists_partnerPackage {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    [Nontrivial T.E] (m : FloerModelledDatum T p q k δ) (G : FloerEndFixedUnitaryGauge m) :
    Nonempty (PartnerPackage m G) := by
  let x := m.stage.includeData.1
  haveI : Nontrivial x.raw.target.E := by
    change Nontrivial T.E
    infer_instance
  have hu : ContMDiff 𝓘(ℝ, PlaneCoord) x.raw.target.I ∞ x.raw.liftMap := G.smooth_map.1
  have hR : ∃ R : ℝ, ∀ y : PlaneCoord, R ≤ |y 1| →
      x.raw.liftMap y = if 0 ≤ y 1 then x.raw.p.loop (y 0 : FloerTime) else x.raw.q.loop (y 0 : FloerTime) :=
    G.smooth_map.2
  obtain ⟨P⟩ := exists_presentation_with_cut hu hR G.endCut
  let D := cylD P.C P.Cn P.hN (x.raw.k + 2) P.E
  let B_cyl := constCylD P.C P.Cn P.hN (x.raw.k + 2) P.E P.hd
  have hBa : B_cyl.Admissible x.raw.k (1 / 2) x.raw.δ :=
    constCylD_admissible P.C P.Cn P.hN (x.raw.k + 2) P.E P.hd P.hDa
  obtain ⟨rD⟩ := Rows.cylindrical (Fin (2 * P.C.d)) D x.raw.k (1 / 2) x.raw.δ P.hDa
  obtain ⟨rB⟩ := Rows.cylindrical (Fin (2 * P.C.d)) B_cyl x.raw.k (1 / 2) x.raw.δ hBa
  obtain ⟨⟨es, hes, _⟩, ⟨et, het, _⟩⟩ :=
    FloerBridge.proved x (Fin (2 * P.C.d)) D P.dict (1 / 2) P.hDa rD m.W m.Y m.src m.tgt
  -- Exact isometries between `rB` and `rD` (same carrier and norm!)
  let eSB : rB.Xs ≃L[ℝ] rD.Xs := isoOfRealization rB.isRealizationS rD.isRealizationS
  let eTB : rB.Xt ≃L[ℝ] rD.Xt := isoOfRealization rB.isRealizationT rD.isRealizationT
  have heSB_rel : ∀ u s, rB.relS u s → rD.relS (eSB u) s :=
    fun u s h => isoOfRealization_rel rB.isRealizationS rD.isRealizationS h
  have heTB_rel : ∀ v η, rB.relT v η → rD.relT (eTB v) η :=
    fun v η h => isoOfRealization_rel rB.isRealizationT rD.isRealizationT h
  -- Complex structures `J_Xs`, `J_Xt` from pointwise `Jm P.C.d` multiplication
  have hk1 : 1 ≤ x.raw.k := le_trans (by norm_num) (four_le_order x)
  have hk1' : 1 ≤ x.raw.k - 1 := le_trans (by norm_num) (four_le_pred_order x)
  have hsrc_comm : ∀ a b z, Jm P.C.d * D.src.trans a b z = D.src.trans a b z * Jm P.C.d :=
    fun _ _ _ => by change Jm P.C.d * 1 = 1 * Jm P.C.d; rw [Matrix.mul_one, Matrix.one_mul]
  have hendS_comm : ∀ e y, Jm P.C.d * (D.endData e).srcFrame y = (D.endData e).srcFrame y * Jm P.C.d :=
    fun _ _ => by change Jm P.C.d * 1 = 1 * Jm P.C.d; rw [Matrix.mul_one, Matrix.one_mul]
  have htgt_comm : ∀ a b z, Jm P.C.d * D.tgt.trans a b z = D.tgt.trans a b z * Jm P.C.d := by
    intro a b z
    change Jm P.C.d * tgtT P.C.d P.N P.hN (x.raw.k + 2) a b z =
      tgtT P.C.d P.N P.hN (x.raw.k + 2) a b z * Jm P.C.d
    unfold tgtT
    split_ifs
    · rw [Matrix.mul_one, Matrix.one_mul]
    · exact Jm_comm_rhoM P.C.d _
  have hendT_comm : ∀ e y, Jm P.C.d * (D.endData e).tgtFrame y = (D.endData e).tgtFrame y * Jm P.C.d :=
    fun e y => Jm_comm_rhoM P.C.d _
  obtain ⟨J_Xs, hJXs_rel⟩ := complexStructOfRealization rD.isRealizationS (mulJmSrc D)
    (fun _ hs => mulJmSrc_mem hk1 hsrc_comm hendS_comm hs)
    (fun _ hs => mulJmSrc_norm hk1 hs)
    (mulJmSrc_sq D)
  obtain ⟨J_Xt, hJXt_rel⟩ := complexStructOfRealization rD.isRealizationT (mulJmTgt D)
    (fun _ hη => mulJmTgt_mem hk1' htgt_comm hendT_comm hη)
    (fun _ hη => mulJmTgt_norm hk1' hη)
    (mulJmTgt_sq D)
  -- Transport complex structures to `m.W` and `m.Y`
  let cW : ContinuousComplexStruct m.W :=
    { J := es.symm.trans (J_Xs.J.trans es)
      J_sq := fun w => by
        change es (J_Xs.J (es.symm (es (J_Xs.J (es.symm w))))) = -w
        rw [es.symm_apply_apply, J_Xs.J_sq, map_neg, es.apply_symm_apply] }
  let cY : ContinuousComplexStruct m.Y :=
    { J := et.symm.trans (J_Xt.J.trans et)
      J_sq := fun y => by
        change et (J_Xt.J (et.symm (et (J_Xt.J (et.symm y))))) = -y
        rw [et.symm_apply_apply, J_Xt.J_sq, map_neg, et.apply_symm_apply] }
  let B_row : rD.Xs →L[ℝ] rD.Xt :=
    (eTB : rB.Xt →L[ℝ] rD.Xt).comp (rB.op.comp (eSB.symm : rD.Xs →L[ℝ] rB.Xs))
  let B : m.W →L[ℝ] m.Y :=
    (et : rD.Xt →L[ℝ] m.Y).comp (B_row.comp (es.symm : m.W →L[ℝ] rD.Xs))
  -- 1. `m.op = et ∘ rD.op ∘ es⁻¹` (as in `Assembly/Basic.lean`)
  have hop_eq : m.op = (et : rD.Xt →L[ℝ] m.Y).comp (rD.op.comp (es.symm : m.W →L[ℝ] rD.Xs)) := by
    ext w
    set u : rD.Xs := es.symm w with hu_def
    obtain ⟨s, hs⟩ := rD.isRealizationS.exists_rep u
    obtain ⟨t, ht⟩ := rD.isRealizationT.exists_rep (rD.op u)
    have hs_mem := rD.isRealizationS.rep_mem u s hs
    have ht_mem := rD.isRealizationT.rep_mem (rD.op u) t ht
    have hweak : IsWeakImage D (1 / 2) x.raw.δ s t := rD.realizes u s t hs ht
    obtain ⟨ξ, hξc, hξs⟩ := exists_src_corr_of_mem P.hDa P.dict m.src hs_mem
    obtain ⟨ζ, hζc, hζt⟩ := exists_tgt_corr_of_mem P.hDa P.dict m.tgt ht_mem
    have hms_rel : m.src.rel w ξ := by
      have h := hes u s ξ hs hξs hξc; rwa [hu_def, es.apply_symm_apply] at h
    have hmt_et : m.tgt.rel (et (rD.op u)) ζ := het (rD.op u) t ζ ht hζt hζc
    have hmt_op : m.tgt.rel (m.op w) ζ :=
      (m.models.weakImage_iff FloerThickening.Bridge.proved P.hDa P.hmatch
        hms_rel hζc hs_mem ht_mem hξs hζt).mp hweak
    exact m.tgt.rel_injective hmt_op hmt_et
  -- 2. `fredholmCondition B`
  have hB_row_fred : fredholmCondition B_row :=
    FredholmTools.fredholmCondition_comp_continuousLinearEquiv rB.op rB.fredholm eSB.symm eTB
  have hB_fred : fredholmCondition B :=
    FredholmTools.fredholmCondition_comp_continuousLinearEquiv B_row hB_row_fred es.symm et
  -- 3. `B_row (J_Xs u) = J_Xt (B_row u)` ⇒ `B (cW.J w) = cY.J (B w)`
  have hB_row_J : ∀ u : rD.Xs, B_row (J_Xs.J u) = J_Xt.J (B_row u) := by
    intro u
    obtain ⟨s, hs⟩ := rD.isRealizationS.exists_rep u
    obtain ⟨η, hη⟩ := rD.isRealizationT.exists_rep (B_row u)
    have hsB : rB.relS (eSB.symm u) s :=
      isoOfRealization_symm_rel rB.isRealizationS rD.isRealizationS hs
    have hηB : rB.relT (rB.op (eSB.symm u)) η := by
      have h := isoOfRealization_symm_rel rB.isRealizationT rD.isRealizationT hη
      simpa [B_row, eTB] using h
    have hweak : IsWeakImage B_cyl (1 / 2) x.raw.δ s η := rB.realizes _ s η hsB hηB
    have hweakJ : IsWeakImage B_cyl (1 / 2) x.raw.δ (mulJmSrc B_cyl s) (mulJmTgt B_cyl η) :=
      constCylD_weakImage_mulJm P.C P.Cn P.hN (x.raw.k + 2) P.E P.hd hweak
    -- Now compare `B_row (J_Xs.J u)` with `J_Xt.J (B_row u)` via `WeakEquation` uniqueness!
    have hsJ : rD.relS (J_Xs.J u) (mulJmSrc D s) := hJXs_rel u s hs
    have hηJ : rD.relT (J_Xt.J (B_row u)) (mulJmTgt D η) := hJXt_rel (B_row u) η hη
    obtain ⟨η', hη'⟩ := rD.isRealizationT.exists_rep (B_row (J_Xs.J u))
    have hsJB : rB.relS (eSB.symm (J_Xs.J u)) (mulJmSrc B_cyl s) :=
      isoOfRealization_symm_rel rB.isRealizationS rD.isRealizationS hsJ
    have hη'B : rB.relT (rB.op (eSB.symm (J_Xs.J u))) η' := by
      have h := isoOfRealization_symm_rel rB.isRealizationT rD.isRealizationT hη'
      simpa [B_row, eTB] using h
    have hweak' : IsWeakImage B_cyl (1 / 2) x.raw.δ (mulJmSrc B_cyl s) η' := rB.realizes _ _ _ hsJB hη'B
    have hsub_rel := rel_sub_of_realization' rD.isRealizationT hη' hηJ
    have hsub_mem := rD.isRealizationT.rep_mem _ _ hsub_rel
    have hcore0 : ∀ a i, ∀ᵐ y ∂(volume.restrict (D.puncturedTarget a)),
        (η' - mulJmTgt D η).1 a y i = 0 := by
      intro a i
      filter_upwards [weakEquation_rhs_ae_eq (B_cyl.op a) (hBa.isOpen_puncturedTarget a)
        (hweak'.1 a) (hweakJ.1 a) i] with y hy
      exact sub_eq_zero.mpr hy
    have hend0 : ∀ e i, ∀ᵐ y ∂(volume.restrict (D.endData e).region.strip),
        (η' - mulJmTgt D η).2 e y i = 0 := by
      intro e i
      filter_upwards [weakEquation_rhs_ae_eq (B_cyl.endData e).op
        (CylinderRegion.isOpen_strip _) (hweak'.2 e) (hweakJ.2 e) i] with y hy
      exact sub_eq_zero.mpr hy
    have hn0 := tgtNorm_eq_zero_of_ae_zero P.hDa hsub_mem hcore0 hend0
    exact sub_eq_zero.mp (norm_eq_zero.mp (by rw [rD.isRealizationT.norm_rep _ _ hsub_rel, hn0]))
  have hB_J : ∀ w : m.W, B (cW.J w) = cY.J (B w) := fun w => by
    change et (B_row (es.symm (es (J_Xs.J (es.symm w))))) = et (J_Xt.J (et.symm (et (B_row (es.symm w)))))
    rw [es.symm_apply_apply, et.symm_apply_apply, hB_row_J]
  have hgJ : ∀ (y : PlaneCoord) (v : x.raw.target.E),
      G.g y ((x.raw.path.J (y 1)).endo (x.raw.liftMap y) v) =
        (x.raw.path.J (y 1)).endo (x.raw.liftMap y) (G.g y v) :=
    fun y v => G.g_complex y v
  -- 4. `G.e (cW.J w) = cW.J (G.e w)`
  have he_J : ∀ w : m.W, G.e (cW.J w) = cW.J (G.e w) := by
    have hsymm : ∀ w : m.W, G.e.symm (cW.J w) = cW.J (G.e.symm w) := by
      intro w
      set u : rD.Xs := es.symm w
      set u' : rD.Xs := es.symm (G.e.symm w)
      set u'_J : rD.Xs := es.symm (G.e.symm (cW.J w))
      obtain ⟨s, hs⟩ := rD.isRealizationS.exists_rep u
      obtain ⟨s', hs'⟩ := rD.isRealizationS.exists_rep u'
      obtain ⟨s'_J, hs'_J⟩ := rD.isRealizationS.exists_rep u'_J
      have hsJ : rD.relS (J_Xs.J u) (mulJmSrc D s) := hJXs_rel u s hs
      have hs'J : rD.relS (J_Xs.J u') (mulJmSrc D s') := hJXs_rel u' s' hs'
      obtain ⟨ξ, hξc, hξs⟩ := exists_src_corr_of_mem P.hDa P.dict m.src (rD.isRealizationS.rep_mem u s hs)
      obtain ⟨ξ_J, hξ_Jc, hξ_Js⟩ := exists_src_corr_of_mem P.hDa P.dict m.src (rD.isRealizationS.rep_mem _ _ hsJ)
      obtain ⟨ξ', hξ'c, hξ's⟩ := exists_src_corr_of_mem P.hDa P.dict m.src (rD.isRealizationS.rep_mem u' s' hs')
      obtain ⟨ξ'_J, hξ'_Jc, hξ'_Js⟩ := exists_src_corr_of_mem P.hDa P.dict m.src (rD.isRealizationS.rep_mem u'_J s'_J hs'_J)
      have hmw : m.src.rel w ξ := by simpa [u] using hes u s ξ hs hξs hξc
      have hmwJ : m.src.rel (cW.J w) ξ_J := by
        have h := hes (J_Xs.J u) (mulJmSrc D s) ξ_J hsJ hξ_Js hξ_Jc
        exact h
      have hmw' : m.src.rel (G.e.symm w) ξ' := by simpa [u'] using hes u' s' ξ' hs' hξ's hξ'c
      have hmw'_J : m.src.rel (G.e.symm (cW.J w)) ξ'_J := by
        simpa [u'_J] using hes u'_J s'_J ξ'_J hs'_J hξ'_Js hξ'_Jc
      have hg_ξ : m.src.rel (G.e.symm w) (fun y => G.g y (ξ y)) :=
        G.src_rep (G.e.symm w) ξ (by simpa using hmw)
      have hg_ξJ : m.src.rel (G.e.symm (cW.J w)) (fun y => G.g y (ξ_J y)) :=
        G.src_rep (G.e.symm (cW.J w)) ξ_J (by simpa using hmwJ)
      have hae' : ξ' =ᵐ[volume] fun y => G.g y (ξ y) := src_rel_ae_eq m.src hmw' hg_ξ
      have hae'_J : ξ'_J =ᵐ[volume] fun y => G.g y (ξ_J y) := src_rel_ae_eq m.src hmw'_J hg_ξJ
      have hsub_rel := rel_sub_of_realization' rD.isRealizationS hs'_J hs'J
      have hsub_mem := rD.isRealizationS.rep_mem _ _ hsub_rel
      have hcore0 : ∀ a i, ∀ᵐ z ∂(volume.restrict (D.puncturedTarget a)),
          (s'_J - mulJmSrc D s').1 a z i = 0 := by
        intro a i
        have hlift' := ae_comp_lift (P.hDa.isOpen_puncturedTarget a) (P.dict.smooth_lift a)
          (P.dict.lift_diffeo a) hae'
        have hlift'_J := ae_comp_lift (P.hDa.isOpen_puncturedTarget a) (P.dict.smooth_lift a)
          (P.dict.lift_diffeo a) hae'_J
        filter_upwards [hξs.1 a, hξ_Js.1 a, hξ's.1 a, hξ'_Js.1 a, hlift', hlift'_J]
          with z h1 h2 h3 h4 h5 h6
        have h5' := h5 0; rw [shift_zero_int] at h5'
        have h6' := h6 0; rw [shift_zero_int] at h6'
        rw [P.hlift a] at h1 h2 h3 h4 h5' h6'
        rw [P.hsrcFr a] at h1 h2 h3 h4
        have hval : s'_J.1 a z = Jm P.C.d *ᵥ s'.1 a z := by
          apply (srcFr P.C a z).injective
          rw [h4, ContinuousLinearEquiv.apply_symm_apply, h6',
            show ξ_J (liftC a z) = srcFr P.C a z (Jm P.C.d *ᵥ s.1 a z) by
              have := congrArg (srcFr P.C a z) h2; rw [ContinuousLinearEquiv.apply_symm_apply] at this; exact this.symm,
            srcFr_mulJm, hgJ,
            show srcFr P.C a z (s.1 a z) = ξ (liftC a z) by
              have := congrArg (srcFr P.C a z) h1; rw [ContinuousLinearEquiv.apply_symm_apply] at this; exact this,
            ← h5', srcFr_mulJm,
            show srcFr P.C a z (s'.1 a z) = ξ' (liftC a z) by
              have := congrArg (srcFr P.C a z) h3; rw [ContinuousLinearEquiv.apply_symm_apply] at this; exact this]
        show s'_J.1 a z i - (Jm P.C.d *ᵥ s'.1 a z) i = 0
        rw [hval, sub_self]
      have hend0 : ∀ e i, ∀ᵐ y ∂(volume.restrict (D.endData e).region.strip),
          srcEndExpr D (1 / 2) x.raw.δ (s'_J - mulJmSrc D s') e y i = 0 := by
        intro e i
        have hstripT : ∀ y ∈ (D.endData e).region.strip, P.T' < sg e * y 1 := by
          intro y hy
          have hy' : y ∈ ((dirA e).region (stA P.N e)).strip := hy
          rw [strip_eq] at hy'
          change P.N - 1 < sg e * y 1 at hy'
          linarith [P.hTN]
        have h1e := hξs.2 e; have h2e := hξ_Js.2 e; have h3e := hξ's.2 e; have h4e := hξ'_Js.2 e
        rw [P.hendIdx] at h1e h2e h3e h4e
        filter_upwards [h1e, h2e, h3e, h4e, ae_restrict_of_ae hae', ae_restrict_of_ae hae'_J,
          ae_restrict_mem (D.endData e).region.isOpen_strip.measurableSet] with y h1 h2 h3 h4 h5 h6 hmem
        have hfrS : P.dict.endSrcFrame e y = esrc P.C (sg e * P.C.T) (y 0) := P.hendSrc_fr e y
        rw [hfrS] at h1 h2 h3 h4
        change srcEndExpr D (1 / 2) x.raw.δ s e y = _ at h1
        change srcEndExpr D (1 / 2) x.raw.δ (mulJmSrc D s) e y = _ at h2
        change srcEndExpr D (1 / 2) x.raw.δ s' e y = _ at h3
        change srcEndExpr D (1 / 2) x.raw.δ s'_J e y = _ at h4
        have hfr := P.hframe_end e y (hstripT y hmem)
        have hval : srcEndExpr D (1 / 2) x.raw.δ s'_J e y =
            Jm P.C.d *ᵥ srcEndExpr D (1 / 2) x.raw.δ s' e y := by
          apply (esrc P.C (sg e * P.C.T) (y 0)).injective
          rw [h4, ContinuousLinearEquiv.apply_symm_apply, h6,
            show ξ_J y = esrc P.C (sg e * P.C.T) (y 0) (Jm P.C.d *ᵥ srcEndExpr D (1 / 2) x.raw.δ s e y) by
              have := congrArg (esrc P.C (sg e * P.C.T) (y 0)) h2
              rw [ContinuousLinearEquiv.apply_symm_apply] at this
              simpa [srcEndExpr, mulJmSrc, Matrix.mulVec_add, Matrix.mulVec_smul] using this.symm,
            esrc_mulJm P.C hfr, hgJ,
            show esrc P.C (sg e * P.C.T) (y 0) (srcEndExpr D (1 / 2) x.raw.δ s e y) = ξ y by
              have := congrArg (esrc P.C (sg e * P.C.T) (y 0)) h1
              rw [ContinuousLinearEquiv.apply_symm_apply] at this; exact this,
            ← h5, esrc_mulJm P.C hfr,
            show esrc P.C (sg e * P.C.T) (y 0) (srcEndExpr D (1 / 2) x.raw.δ s' e y) = ξ' y by
              have := congrArg (esrc P.C (sg e * P.C.T) (y 0)) h3
              rw [ContinuousLinearEquiv.apply_symm_apply] at this; exact this]
        have hsub : srcEndExpr D (1 / 2) x.raw.δ (s'_J - mulJmSrc D s') e y =
            srcEndExpr D (1 / 2) x.raw.δ s'_J e y - Jm P.C.d *ᵥ srcEndExpr D (1 / 2) x.raw.δ s' e y := by
          simp only [srcEndExpr, mulJmSrc, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_sub, Prod.snd_sub,
            Pi.sub_apply, Matrix.mulVec_add, Matrix.mulVec_smul, smul_sub]
          abel
        rw [hsub, hval, sub_self, Pi.zero_apply]
      have hmain : ∀ e, (D.endData e).spectral.isMain := fun _ => trivial
      have hn0 := srcNorm_eq_zero_of_ae_zero P.hDa hmain hsub_mem hcore0 hend0
      have hu_eq : u'_J = J_Xs.J u' :=
        sub_eq_zero.mp (norm_eq_zero.mp (by rw [rD.isRealizationS.norm_rep _ _ hsub_rel, hn0]))
      have := congrArg es hu_eq
      simpa [u'_J, u', cW] using this
    intro w
    have h := congrArg G.e (hsymm (G.e w))
    rw [G.e.apply_symm_apply, G.e.symm_apply_apply] at h
    exact h.symm
  -- 5. `G.f (cY.J y) = cY.J (G.f y)`
  have hf_J : ∀ y : m.Y, G.f (cY.J y) = cY.J (G.f y) := by
    have hsymm : ∀ y : m.Y, G.f.symm (cY.J y) = cY.J (G.f.symm y) := by
      intro y
      set v : rD.Xt := et.symm y
      set v' : rD.Xt := et.symm (G.f.symm y)
      set v'_J : rD.Xt := et.symm (G.f.symm (cY.J y))
      obtain ⟨η, hη⟩ := rD.isRealizationT.exists_rep v
      obtain ⟨η', hη'⟩ := rD.isRealizationT.exists_rep v'
      obtain ⟨η'_J, hη'_J⟩ := rD.isRealizationT.exists_rep v'_J
      have hηJ : rD.relT (J_Xt.J v) (mulJmTgt D η) := hJXt_rel v η hη
      have hη'J : rD.relT (J_Xt.J v') (mulJmTgt D η') := hJXt_rel v' η' hη'
      obtain ⟨ζ, hζc, hζt⟩ := exists_tgt_corr_of_mem P.hDa P.dict m.tgt (rD.isRealizationT.rep_mem v η hη)
      obtain ⟨ζ_J, hζ_Jc, hζ_Jt⟩ := exists_tgt_corr_of_mem P.hDa P.dict m.tgt (rD.isRealizationT.rep_mem _ _ hηJ)
      obtain ⟨ζ', hζ'c, hζ't⟩ := exists_tgt_corr_of_mem P.hDa P.dict m.tgt (rD.isRealizationT.rep_mem v' η' hη')
      obtain ⟨ζ'_J, hζ'_Jc, hζ'_Jt⟩ := exists_tgt_corr_of_mem P.hDa P.dict m.tgt (rD.isRealizationT.rep_mem v'_J η'_J hη'_J)
      have hmy : m.tgt.rel y ζ := by simpa [v] using het v η ζ hη hζt hζc
      have hmyJ : m.tgt.rel (cY.J y) ζ_J := het (J_Xt.J v) (mulJmTgt D η) ζ_J hηJ hζ_Jt hζ_Jc
      have hmy' : m.tgt.rel (G.f.symm y) ζ' := by simpa [v'] using het v' η' ζ' hη' hζ't hζ'c
      have hmy'_J : m.tgt.rel (G.f.symm (cY.J y)) ζ'_J := by
        simpa [v'_J] using het v'_J η'_J ζ'_J hη'_J hζ'_Jt hζ'_Jc
      have hg_ζ : m.tgt.rel (G.f.symm y) (fun z => (G.g z : T.E →L[ℝ] T.E).comp (ζ z)) :=
        G.tgt_rep (G.f.symm y) ζ (by simpa using hmy)
      have hg_ζJ : m.tgt.rel (G.f.symm (cY.J y)) (fun z => (G.g z : T.E →L[ℝ] T.E).comp (ζ_J z)) :=
        G.tgt_rep (G.f.symm (cY.J y)) ζ_J (by simpa using hmyJ)
      have hae' : ∀ᵐ z : PlaneCoord, ζ' z (planeDir 0) = G.g z (ζ z (planeDir 0)) :=
        tgt_rel_ae_eq m.tgt hmy' hg_ζ
      have hae'_J : ∀ᵐ z : PlaneCoord, ζ'_J z (planeDir 0) = G.g z (ζ_J z (planeDir 0)) :=
        tgt_rel_ae_eq m.tgt hmy'_J hg_ζJ
      have hsub_rel := rel_sub_of_realization' rD.isRealizationT hη'_J hη'J
      have hsub_mem := rD.isRealizationT.rep_mem _ _ hsub_rel
      have hcore0 : ∀ a i, ∀ᵐ z ∂(volume.restrict (D.puncturedTarget a)),
          (η'_J - mulJmTgt D η').1 a z i = 0 := by
        intro a i
        have hlift' := ae_comp_lift (P.hDa.isOpen_puncturedTarget a) (P.dict.smooth_lift a)
          (P.dict.lift_diffeo a) hae'
        have hlift'_J := ae_comp_lift (P.hDa.isOpen_puncturedTarget a) (P.dict.smooth_lift a)
          (P.dict.lift_diffeo a) hae'_J
        have hpunct : D.puncturedTarget a = punct P.N := punctT P.C P.Cn P.hN (x.raw.k + 2) P.E a
        filter_upwards [hζt.1 a, hζ_Jt.1 a, hζ't.1 a, hζ'_Jt.1 a, hlift', hlift'_J,
          ae_restrict_mem (P.hDa.isOpen_puncturedTarget a).measurableSet]
          with z h1 h2 h3 h4 h5 h6 hmem
        have hz0 : z ≠ 0 := punct_ne (hpunct ▸ hmem)
        have h5' := h5 0; rw [shift_zero_int] at h5'
        have h6' := h6 0; rw [shift_zero_int] at h6'
        rw [P.hlift a] at h1 h2 h3 h4 h5' h6'
        rw [P.htgtFr a] at h1 h2 h3 h4
        have hval : η'_J.1 a z = Jm P.C.d *ᵥ η'.1 a z := by
          apply (tgtFr P.C a z).injective
          rw [h4, ContinuousLinearEquiv.apply_symm_apply, h6',
            show ζ_J (liftC a z) (planeDir 0) = tgtFr P.C a z (Jm P.C.d *ᵥ η.1 a z) by
              have := congrArg (tgtFr P.C a z) h2; rw [ContinuousLinearEquiv.apply_symm_apply] at this; exact this.symm,
            tgtFr_mulJm P.C a hz0, hgJ,
            show tgtFr P.C a z (η.1 a z) = ζ (liftC a z) (planeDir 0) by
              have := congrArg (tgtFr P.C a z) h1; rw [ContinuousLinearEquiv.apply_symm_apply] at this; exact this,
            ← h5', tgtFr_mulJm P.C a hz0,
            show tgtFr P.C a z (η'.1 a z) = ζ' (liftC a z) (planeDir 0) by
              have := congrArg (tgtFr P.C a z) h3; rw [ContinuousLinearEquiv.apply_symm_apply] at this; exact this]
        show η'_J.1 a z i - (Jm P.C.d *ᵥ η'.1 a z) i = 0
        rw [hval, sub_self]
      have hend0 : ∀ e i, ∀ᵐ w ∂(volume.restrict (D.endData e).region.strip),
          (η'_J - mulJmTgt D η').2 e w i = 0 := by
        intro e i
        have hstripT : ∀ w ∈ (D.endData e).region.strip, P.T' < sg e * w 1 := by
          intro w hw
          have hw' : w ∈ ((dirA e).region (stA P.N e)).strip := hw
          rw [strip_eq] at hw'; change P.N - 1 < sg e * w 1 at hw'; linarith [P.hTN]
        have h1e := hζt.2 e; have h2e := hζ_Jt.2 e; have h3e := hζ't.2 e; have h4e := hζ'_Jt.2 e
        rw [P.hendIdx] at h1e h2e h3e h4e
        filter_upwards [h1e, h2e, h3e, h4e, ae_restrict_of_ae hae', ae_restrict_of_ae hae'_J,
          ae_restrict_mem (D.endData e).region.isOpen_strip.measurableSet] with w h1 h2 h3 h4 h5 h6 hmem
        have hfrT : P.dict.endTgtFrame e w = etgt P.C (sg e * P.C.T) (w 0) := P.hendTgt_fr e w
        rw [hfrT] at h1 h2 h3 h4
        change η.2 e w = _ at h1
        change (mulJmTgt D η).2 e w = _ at h2
        change η'.2 e w = _ at h3
        change η'_J.2 e w = _ at h4
        have hfr := P.hframe_end e w (hstripT w hmem)
        have hval : η'_J.2 e w = Jm P.C.d *ᵥ η'.2 e w := by
          apply (etgt P.C (sg e * P.C.T) (w 0)).injective
          rw [h4, ContinuousLinearEquiv.apply_symm_apply, h6,
            show ζ_J w (planeDir 0) = etgt P.C (sg e * P.C.T) (w 0) (Jm P.C.d *ᵥ η.2 e w) by
              have := congrArg (etgt P.C (sg e * P.C.T) (w 0)) h2
              rw [ContinuousLinearEquiv.apply_symm_apply] at this; exact this.symm,
            etgt_mulJm P.C hfr, hgJ,
            show etgt P.C (sg e * P.C.T) (w 0) (η.2 e w) = ζ w (planeDir 0) by
              have := congrArg (etgt P.C (sg e * P.C.T) (w 0)) h1
              rw [ContinuousLinearEquiv.apply_symm_apply] at this; exact this,
            ← h5, etgt_mulJm P.C hfr,
            show etgt P.C (sg e * P.C.T) (w 0) (η'.2 e w) = ζ' w (planeDir 0) by
              have := congrArg (etgt P.C (sg e * P.C.T) (w 0)) h3
              rw [ContinuousLinearEquiv.apply_symm_apply] at this; exact this]
        show η'_J.2 e w i - (Jm P.C.d *ᵥ η'.2 e w) i = 0
        rw [hval, sub_self]
      have hn0 := tgtNorm_eq_zero_of_ae_zero P.hDa hsub_mem hcore0 hend0
      have hv_eq : v'_J = J_Xt.J v' :=
        sub_eq_zero.mp (norm_eq_zero.mp (by rw [rD.isRealizationT.norm_rep _ _ hsub_rel, hn0]))
      have := congrArg et hv_eq
      simpa [v'_J, v', cY] using this
    intro y
    have h := congrArg G.f (hsymm (G.f y))
    rw [G.f.apply_symm_apply, G.f.symm_apply_apply] at h
    exact h.symm
  exact ⟨{
    P := P
    rD := rD
    rB := rB
    eSB := eSB
    eTB := eTB
    es := es
    et := et
    hes := hes
    het := het
    heSB_rel := heSB_rel
    heTB_rel := heTB_rel
    J_Xs := J_Xs
    J_Xt := J_Xt
    hJXs_rel := hJXs_rel
    hJXt_rel := hJXt_rel
    cW := cW
    cY := cY
    B_row := B_row
    B := B
    hB_row_eq := rfl
    hop_eq := hop_eq
    hB_eq := rfl
    hB_fred := hB_fred
    hB_J := hB_J
    he_J := he_J
    hf_J := hf_J }⟩

end PartnerAssembly

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.GaugeSign
end
