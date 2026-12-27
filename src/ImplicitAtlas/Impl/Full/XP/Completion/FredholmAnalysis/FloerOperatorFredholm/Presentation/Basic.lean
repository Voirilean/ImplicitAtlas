import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Presentation.Dictionary
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerThickening.Bridge.Chart

/-!
The presentation of a Floer cylinder with exact ends by admissible cylindrical elliptic data
(Pardon B.5, C.4, C.11.1).
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Presentation

open Set Filter MeasureTheory
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerThickening.Bridge (tsE tsE_apply)
open scoped ContDiff Manifold Topology

variable {X : FloerCylinderInput} {R : ℝ}

/-! ### The linearisation on an affine first jet -/

/-- The operator in the frame, on the field with a given first jet, is the principal part of the
linearised Floer operator. -/
theorem key_identity (C : CylFrame X R) (Cn : FloerConnectionData X)
    (hu : ContMDiff 𝓘(ℝ, PlaneCoord) X.target.I ∞ X.liftMap) (c : X.target.M) {w : PlaneCoord}
    (hw : w ∈ dom X c) (v : X.target.E) (A : (ℝ × ℝ) →L[ℝ] X.target.E) :
    toC X c (X.liftMap w) (efr C w (-(JmL C.d (Lc C Cn
        (fun w' => (Psi C c w').inverse (v + A ((tsE : PlaneCoord ≃L[ℝ] ℝ × ℝ) (w' - w)))) w)))) =
      floerPrincipalValue Cn .trajectory c (floerTS w) v (fderiv ℝ (X.localMap c) (floerTS w)) A
        (floerTS (planeDir 0)) := by
  set V : PlaneCoord → EuclideanSpace ℝ (Fin (2 * C.d)) :=
    fun w' => (Psi C c w').inverse (v + A ((tsE : PlaneCoord ≃L[ℝ] ℝ × ℝ) (w' - w))) with hV
  have hopen : IsOpen (dom X c) := isOpen_dom hu c
  have haff : ∀ z : PlaneCoord, HasFDerivAt
      (fun w' => v + A ((tsE : PlaneCoord ≃L[ℝ] ℝ × ℝ) (w' - w)))
      (A.comp ((tsE : PlaneCoord ≃L[ℝ] ℝ × ℝ) : PlaneCoord →L[ℝ] ℝ × ℝ)) z := by
    intro z
    have h1 := (tsE : PlaneCoord ≃L[ℝ] ℝ × ℝ).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const w)
    have h2 := (A.hasFDerivAt.comp z h1).const_add v
    exact h2
  have hVd : DifferentiableAt ℝ V w := by
    have h : DifferentiableAt ℝ (fun w' => (Psi C c w').inverse) w :=
      ((contDiffOn_invPsi C hu c).contDiffAt (hopen.mem_nhds hw)).differentiableAt
        (by exact_mod_cast le_top)
    exact h.clm_apply (haff w).differentiableAt
  rw [Lc, cyl_identity C Cn hu c w hw V hVd, floerTS_time, fderiv_localMap]
  unfold valP
  have h1 : Psi C c w (V w) = v := by
    rw [hV]
    dsimp only
    rw [Psi_apply_inv C c w hw, sub_self, map_zero, map_zero, add_zero]
  have h2 : (fun w' => Psi C c w' (V w')) =ᶠ[𝓝 w]
      fun w' => v + A ((tsE : PlaneCoord ≃L[ℝ] ℝ × ℝ) (w' - w)) := by
    filter_upwards [hopen.mem_nhds hw] with w' hw'
    exact Psi_apply_inv C c w' hw' _
  rw [h1, h2.fderiv_eq, (haff w).fderiv]
  have h3 : (A.comp ((tsE : PlaneCoord ≃L[ℝ] ℝ × ℝ) : PlaneCoord →L[ℝ] ℝ × ℝ)).comp
      ((tsE : PlaneCoord ≃L[ℝ] ℝ × ℝ).symm : ℝ × ℝ →L[ℝ] PlaneCoord) = A := by
    refine ContinuousLinearMap.ext fun p => ?_
    show A ((tsE : PlaneCoord ≃L[ℝ] ℝ × ℝ) ((tsE : PlaneCoord ≃L[ℝ] ℝ × ℝ).symm p)) = A p
    rw [ContinuousLinearEquiv.apply_symm_apply]
  rw [h3]

/-- The source frame reads the field through the inverse of `Psi`. -/
theorem srcFr_symm_fromCoords (C : CylFrame X R) (a : Bool) (c : X.target.M) {w : PlaneCoord}
    (hw : liftC a w ∈ dom X c) (ξ : X.target.E) :
    (srcFr C a w).symm (X.fromCoords c (uC X c (liftC a w)) ξ) =
      eu C.d ((Psi C c (liftC a w)).inverse ξ) := by
  rw [srcFr_symm_apply]
  refine congrArg (eu C.d) ?_
  have h := Psi_inv_apply C c (liftC a w) hw
    ((efr C (liftC a w)).symm (fromC X c (uC X c (liftC a w)) ξ))
  rw [Psi_apply, ContinuousLinearEquiv.apply_symm_apply] at h
  have h' : toC X c (X.liftMap (liftC a w)) (fromC X c (uC X c (liftC a w)) ξ) = ξ :=
    toC_fromC hw ξ
  rw [h'] at h
  exact h.symm

/-! ### The coefficients in the polar charts -/

theorem core_coefficients (C : CylFrame X R) (Cn : FloerConnectionData X)
    (hu : ContMDiff 𝓘(ℝ, PlaneCoord) X.target.I ∞ X.liftMap) {r : ℝ} (hr : 0 < r) (a : Bool)
    {U : Set PlaneCoord} (hU : ∀ z ∈ U, z ≠ 0 ∧ r / 2 ≤ ‖z‖) :
    FloerLocalCoefficients Cn U (liftC a) (dlift a) (srcFr C a) (tgtFr C a) (coreOp C Cn r a) := by
  intro z hz P hP v A
  obtain ⟨hz0, hzr⟩ := hU z hz
  intro y test
  set c := P.base with hc
  set w := liftC a z with hw
  have hopen : IsOpen (dom X c) := isOpen_dom hu c
  have hwd : w ∈ dom X c := P.inPatch (subset_closure hP)
  set f : PlaneCoord → PlaneCoord := fun b => pc ((kap a : ℂ) *
    (Complex.log (cxi b / cxi z) + Complex.log (cxi z))) with hf
  have hfz : f z = w := branch_self a hz0
  have hfd : HasFDerivAt f (dlift a z) z := by
    have h1 := (hasDerivAt_branch a hz0).complexToReal_fderiv
    exact pc.hasFDerivAt.comp z (h1.comp z cxi.toContinuousLinearEquiv.hasFDerivAt)
  set ξT : PlaneCoord → X.target.E :=
    fun b => v + A ((tsE : PlaneCoord ≃L[ℝ] ℝ × ℝ) (dlift a z (b - z))) with hξT
  set T : PlaneCoord → EuclideanSpace ℝ (Fin (2 * C.d)) :=
    fun b => (Psi C c (f b)).inverse (ξT b) with hT
  set V : PlaneCoord → EuclideanSpace ℝ (Fin (2 * C.d)) :=
    fun w' => (Psi C c w').inverse (v + A ((tsE : PlaneCoord ≃L[ℝ] ℝ × ℝ) (w' - w))) with hV
  have htest : test =ᶠ[𝓝 z] fun b => eu C.d (T b) := by
    have h1 : ∀ᶠ b in 𝓝 z, b ≠ 0 := isOpen_ne.mem_nhds hz0
    have h2 : ∀ᶠ b in 𝓝 z, f b ∈ dom X c :=
      hfd.continuousAt.preimage_mem_nhds (hopen.mem_nhds (by rw [hfz]; exact hwd))
    filter_upwards [h1, h2] with b hb hfb
    obtain ⟨m, hm⟩ := liftC_branch a hz0 hb
    have hPsi : Psi C c (liftC a b) = Psi C c (f b) := by
      rw [hm]
      exact per_int (Psi_per C c) (f b) m
    have hbd : liftC a b ∈ dom X c := by
      show X.liftMap (liftC a b) ∈ (extChartAt X.target.I c).source
      rw [hm, per_int (G := X.liftMap) lift_add_period]
      exact hfb
    have hu' : P.uCoord (liftC a b) = uC X c (liftC a b) := by
      show X.localMap c (floerTS (liftC a b)) = uC X c (liftC a b)
      rw [localMap_eq, Function.comp_apply, ← tsE_apply, ContinuousLinearEquiv.symm_apply_apply]
    show (srcFr C a b).symm (X.fromCoords c (P.uCoord (liftC a b))
      (v + A (floerTS (dlift a z (b - z))))) = eu C.d (T b)
    rw [hu', srcFr_symm_fromCoords C a c hbd, hPsi, ← tsE_apply]
  have hinv : HasFDerivAt (fun w' => (Psi C c w').inverse)
      (fderiv ℝ (fun w' => (Psi C c w').inverse) w) w :=
    (((contDiffOn_invPsi C hu c).contDiffAt (hopen.mem_nhds hwd)).differentiableAt
      (by exact_mod_cast le_top)).hasFDerivAt
  set P' := fderiv ℝ (fun w' => (Psi C c w').inverse) w with hP'
  set L := (tsE : PlaneCoord ≃L[ℝ] ℝ × ℝ) with hL
  have hξTd : HasFDerivAt ξT ((A.comp (L : PlaneCoord →L[ℝ] ℝ × ℝ)).comp (dlift a z)) z := by
    have h1 := (dlift a z).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const z)
    have h2 := (A.comp (L : PlaneCoord →L[ℝ] ℝ × ℝ)).hasFDerivAt.comp z h1
    exact h2.const_add v
  have haff : HasFDerivAt (fun w' => v + A (L (w' - w)))
      (A.comp (L : PlaneCoord →L[ℝ] ℝ × ℝ)) w := by
    have h1 := L.hasFDerivAt.comp w ((hasFDerivAt_id w).sub_const w)
    exact (A.hasFDerivAt.comp w h1).const_add v
  have hξz : ξT z = v := by
    show v + A (L (dlift a z (z - z))) = v
    rw [sub_self, map_zero, map_zero, map_zero, add_zero]
  have hVd : HasFDerivAt V (((Psi C c w).inverse).comp (A.comp (L : PlaneCoord →L[ℝ] ℝ × ℝ)) +
      P'.flip v) w := by
    have h := hinv.clm_apply haff
    have e : v + A (L (w - w)) = v := by rw [sub_self, map_zero, map_zero, add_zero]
    rw [e] at h
    exact h
  have hTd : HasFDerivAt T ((((Psi C c w).inverse).comp (A.comp (L : PlaneCoord →L[ℝ] ℝ × ℝ)) +
      P'.flip v).comp (dlift a z)) z := by
    have h1 : HasFDerivAt (fun b => (Psi C c (f b)).inverse) (P'.comp (dlift a z)) z := by
      have h := hinv
      rw [← hfz] at h
      exact h.comp z hfd
    have h := h1.clm_apply hξTd
    rw [hfz, hξz] at h
    refine h.congr_fderiv (ContinuousLinearMap.ext fun k => ?_)
    rfl
  have hVw : V w = (Psi C c w).inverse v := by
    show (Psi C c w).inverse (v + A (L (w - w))) = _
    rw [sub_self, map_zero, map_zero, add_zero]
  have hTz : T z = V w := by
    show (Psi C c (f z)).inverse (ξT z) = _
    rw [hfz, hξz, hVw]
  have hop : (coreOp C Cn r a).applySmooth test z =
      eu C.d (rhoE C.d (lam a z) (Lc C Cn V w)) := by
    rw [applySmooth_congr _ htest, core_apply, coreB_eu C Cn hr a hzr, ← map_add]
    refine congrArg (eu C.d) ?_
    rw [hTz, hTd.fderiv, Lc, rhoE_add, hVd.fderiv]
    simp only [ContinuousLinearMap.comp_apply, dlift_apply]
    exact congrArg₂ (· + ·) (conf_lift C.d _ (lam a z)) rfl
  show toC X c (X.liftMap w) (tgtFr C a z ((coreOp C Cn r a).applySmooth test z)) =
    floerPrincipalValue Cn .trajectory c (floerTS w) v (fderiv ℝ (X.localMap c) (floerTS w)) A
      (floerTS (planeDir 0))
  rw [hop, tgtFr_apply C a hz0, ContinuousLinearEquiv.symm_apply_apply, rhoE_rhoE,
    inv_mul_cancel₀ (lam_ne a hz0), rhoE_one]
  exact key_identity C Cn hu c hwd v A

/-! ### The coefficients on the ends -/

theorem end_coefficients (C : CylFrame X R) (Cn : FloerConnectionData X)
    (hu : ContMDiff 𝓘(ℝ, PlaneCoord) X.target.I ∞ X.liftMap)
    (S : ℝ → EuclideanSpace ℝ (Fin (2 * C.d)) →L[ℝ] EuclideanSpace ℝ (Fin (2 * C.d))) (s : ℝ)
    {U : Set PlaneCoord} (hU : IsOpen U) (hfr : ∀ z ∈ U, efr C z = efr C (pt (z 0) s))
    (hB : ∀ z ∈ U, ∀ x, Bc C Cn z x = (-(1 / 2) : ℝ) • JmL C.d (S (z 0) x)) :
    FloerLocalCoefficients Cn U id (fun _ => ContinuousLinearMap.id ℝ PlaneCoord)
      (fun z => esrc C s (z 0)) (fun z => etgt C s (z 0)) (endOp C.d S) := by
  intro z hz P hP v A
  intro y test
  set c := P.base with hc
  have hopen : IsOpen (dom X c) := isOpen_dom hu c
  have hwd : z ∈ dom X c := P.inPatch (subset_closure hP)
  set V : PlaneCoord → EuclideanSpace ℝ (Fin (2 * C.d)) :=
    fun w' => (Psi C c w').inverse (v + A ((tsE : PlaneCoord ≃L[ℝ] ℝ × ℝ) (w' - z))) with hV
  have htest : test =ᶠ[𝓝 z] fun b => eu C.d (V b) := by
    filter_upwards [hU.mem_nhds hz, hopen.mem_nhds hwd] with b hbU hb
    have hu' : P.uCoord b = uC X c b := by
      show X.localMap c (floerTS b) = uC X c b
      rw [localMap_eq, Function.comp_apply, ← tsE_apply, ContinuousLinearEquiv.symm_apply_apply]
    have hfb : esrc C s (b 0) = (eu C.d).symm.trans (efr C b) := by
      rw [esrc, hfr b hbU]
    have htb : test b = (esrc C s (b 0)).symm (X.fromCoords c (P.uCoord b)
        (v + A (floerTS (b - z)))) := rfl
    rw [htb, hu', hfb, ← tsE_apply]
    show eu C.d ((efr C b).symm (fromC X c (uC X c b) (v + A (tsE (b - z))))) = eu C.d (V b)
    refine congrArg (eu C.d) ?_
    have h := Psi_inv_apply C c b hb ((efr C b).symm (fromC X c (uC X c b) (v + A (tsE (b - z)))))
    rw [Psi_apply, ContinuousLinearEquiv.apply_symm_apply] at h
    have h' : toC X c (X.liftMap b) (fromC X c (uC X c b) (v + A (tsE (b - z)))) =
        v + A (tsE (b - z)) := toC_fromC hb _
    rw [h'] at h
    exact h.symm
  have hop : (endOp C.d S).applySmooth test z = eu C.d (Lc C Cn V z) := by
    rw [applySmooth_congr _ htest, end_apply, Lc, hB z hz]
  show toC X c (X.liftMap z) (etgt C s (z 0) ((endOp C.d S).applySmooth test z)) =
    floerPrincipalValue Cn .trajectory c (floerTS z) v (fderiv ℝ (X.localMap c) (floerTS z)) A
      (floerTS (planeDir 0))
  have het : ∀ x, etgt C s (z 0) (eu C.d x) = efr C z (-(JmL C.d x)) := by
    intro x
    show efr C (pt (z 0) s) (negJ C.d ((eu C.d).symm (eu C.d x))) = _
    rw [ContinuousLinearEquiv.symm_apply_apply, negJ_apply, hfr z hz]
  rw [hop, het]
  exact key_identity C Cn hu c hwd v A

/-! ### The presentation -/

set_option maxHeartbeats 1600000 in
/-- The cylindrical presentation of the linearised operator of a cylindrical Floer map. -/
theorem exists_presentation [Nontrivial X.target.E]
    (hu : ContMDiff 𝓘(ℝ, PlaneCoord) X.target.I ∞ X.liftMap)
    (hR : ∃ R : ℝ, ∀ y : PlaneCoord, R ≤ |y 1| →
      X.liftMap y = if 0 ≤ y 1 then X.p.loop (y 0 : FloerTime) else X.q.loop (y 0 : FloerTime)) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (D : CylindricalEllipticData ι)
      (d : FloerEL04Dictionary X D) (δb : ℝ), D.Admissible X.k δb X.δ ∧
      ∃ C : FloerConnectionData X, d.MatchesDerivative C := by
  obtain ⟨R, hR⟩ := hR
  obtain ⟨C⟩ := exists_cylFrame hu R hR
  obtain ⟨Cn⟩ := (floerConnectionAnalysis X).1.1
  obtain ⟨S2, hS2⟩ := eventually_atTop.1 X.path.atPlus
  obtain ⟨S1, hS1⟩ := eventually_atBot.1 X.path.atMinus
  set T' : ℝ := max C.T (max S2 (-S1)) with hT'
  have hCT : C.T ≤ T' := le_max_left _ _
  have hS2T : S2 ≤ T' := le_trans (le_max_left _ _) (le_max_right _ _)
  have hS1T : -S1 ≤ T' := le_trans (le_max_right _ _) (le_max_right _ _)
  have hT0 : 0 < T' := lt_of_lt_of_le C.pos hCT
  set N : ℝ := T' + 3 with hNdef
  have hN : 3 ≤ N := by linarith
  obtain ⟨Atube⟩ : Nonempty (∀ b : Bool, FloerTube (floerOrbitAt X.p X.q b)) :=
    ⟨fun _ => Classical.choice (floerTubeAnalysis.1 _ _)⟩
  have hlift : ∀ (b : Bool) (w : PlaneCoord), T' < sg b * w 1 →
      X.liftMap w = (floerOrbitAt X.p X.q b).loop (w 0 : FloerTime) := by
    intro b w hw
    cases b
    · simp only [sg, Bool.false_eq_true, if_false] at hw
      have h1 : R ≤ |w 1| := by
        rw [abs_of_neg (by linarith)]
        linarith [C.le]
      rw [hR w h1, if_neg (by linarith)]
      rfl
    · simp only [sg, if_true] at hw
      have h1 : R ≤ |w 1| := by
        rw [abs_of_pos (by linarith)]
        linarith [C.le]
      rw [hR w h1, if_pos (by linarith)]
      rfl
  have hframe : ∀ (b : Bool) (w : PlaneCoord), T' < sg b * w 1 →
      efr C w = efr C (pt (w 0) (sg b * C.T)) := by
    intro b w hw
    refine ContinuousLinearEquiv.ext (funext fun v => ?_)
    show C.F w (reidx C.d v) = C.F (pt (w 0) (sg b * C.T)) (reidx C.d v)
    cases b
    · simp only [sg, Bool.false_eq_true, if_false] at hw ⊢
      rw [neg_one_mul]
      exact C.tail_neg w _ (by linarith)
    · simp only [sg, if_true] at hw ⊢
      rw [one_mul]
      exact C.tail_pos w _ (by linarith)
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
      · simp only [sg, Bool.false_eq_true, if_false]
        exact C.jminus _ (by linarith)
      · simp only [sg, if_true]
        exact C.jplus _ (by linarith)
    have hcomp : X.target.σ.IsCompatibleWith (if b then X.path.plus else X.path.minus) :=
      hJ ▸ X.path.compatible _
    have hl : ∀ t : ℝ, X.liftMap (pt t (sg b * C.T)) =
        (floerOrbitAt X.p X.q b).loop (t : FloerTime) := by
      intro t
      have h1 : R ≤ |pt t (sg b * C.T) 1| := by
        rw [pt_one]
        cases b <;> simp [sg, abs_of_pos C.pos, C.le]
      rw [hR _ h1, pt_one, pt_zero]
      cases b
      · rw [if_neg (by simp [sg, C.pos])]
        rfl
      · rw [if_pos (by simp [sg, C.pos.le])]
        rfl
    have hav : (floerOrbitAt X.p X.q b).avoids (if b then X.path.plus else X.path.minus) X.δ := by
      cases b
      · exact X.small.2.2.2.1
      · exact X.small.2.2.2.2
    obtain ⟨Q⟩ := exists_endPack C (floerOrbitAt X.p X.q b) _ hcomp (sg b * C.T) X.δ hJ hl hav
    exact ⟨⟨_, _, _, Q, ⟨hlift b, fun w hw => by
      have h := hframe b w hw
      exact h, hham b⟩⟩, rfl⟩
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
    intro b t
    unfold esrc
    rw [efr_pt_per]
  have htgtP : ∀ (b : Bool) (t : ℝ), etgt C (sg b * C.T) (t + 1) = etgt C (sg b * C.T) t := by
    intro b t
    unfold etgt
    rw [efr_pt_per]
  have hptl : ∀ b : Bool, ∀ t : ℝ, X.liftMap (pt t (sg b * C.T)) =
      (floerOrbitAt X.p X.q b).loop (t : FloerTime) := by
    intro b t
    have h1 : R ≤ |pt t (sg b * C.T) 1| := by
      rw [pt_one]
      cases b <;> simp [sg, abs_of_pos C.pos, C.le]
    rw [hR _ h1, pt_one, pt_zero]
    cases b
    · rw [if_neg (by simp [sg, C.pos])]
      rfl
    · rw [if_pos (by simp [sg, C.pos.le])]
      rfl
  have hfrS : ∀ (b : Bool) (t0 : ℝ) (v : Fin (2 * C.d) → ℝ) (u : EuclideanSpace ℝ (Fin (2 * C.d))),
      ContDiffAt ℝ ∞ (fun t : ℝ => toC X ((floerOrbitAt X.p X.q b).loop (t0 : FloerTime))
        ((floerOrbitAt X.p X.q b).loop (t : FloerTime)) (efr C (pt t (sg b * C.T)) u)) t0 := by
    intro b t0 _ u
    set a := (floerOrbitAt X.p X.q b).loop (t0 : FloerTime) with ha
    have hy : X.liftMap (pt t0 (sg b * C.T)) ∈ (extChartAt X.target.I a).source := by
      rw [hptl b t0]
      exact mem_extChartAt_source _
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
    intro a b hab
    cases a <;> cases b <;> first | rfl | exact absurd rfl hab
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
        rw [hpunct]
        exact smooth_liftC a (isOpen_punct N) fun w hw => punct_ne hw
      lift_diffeo := fun a y hy => by
        rw [hpunct] at hy
        exact bij_dlift a (punct_ne hy)
      smooth_srcFrame := fun a => by
        rw [hpunct]
        exact smooth_srcFr C hu a fun w hw => punct_ne hw
      smooth_tgtFrame := fun a => by
        rw [hpunct]
        exact smooth_tgtFr C hu a fun w hw => punct_ne hw
      smooth_endSrcFrame := fun b => by
        refine hsmoothEnd b _ (fun v => (eu C.d).symm v) fun w hw v => ?_
        show efr C (pt (w 0) (sg b * C.T)) ((eu C.d).symm v) = _
        rw [← hframe b w (hstripT b w hw)]
      smooth_endTgtFrame := fun b => by
        refine hsmoothEnd b _ (fun v => negJ C.d ((eu C.d).symm v)) fun w hw v => ?_
        show efr C (pt (w 0) (sg b * C.T)) (negJ C.d ((eu C.d).symm v)) = _
        rw [← hframe b w (hstripT b w hw)]
      lift_compat := fun a b y hy => by
        change Bool at a b
        rw [hover] at hy
        by_cases hab : a = b
        · subst hab
          refine ⟨0, ?_⟩
          rw [hch' a y hy, Int.cast_zero, zero_smul, add_zero]
        · rw [hch a b hab y hy, hnot a b hab]
          exact liftC_invc a (punct_ne hy)
      lift_inj := fun a b y hy y' hy' h => by
        change Bool at a b
        rw [hpunct] at hy hy'
        obtain ⟨m, hm⟩ := h
        have h1 : chg a (liftC a y) = chg a (liftC b y' + (m : ℝ) • planeDir 0) :=
          congrArg (chg a) hm
        rw [chg_liftC a (punct_ne hy), per_int (chg_add_period a)] at h1
        show (sphChart (rho N) (one_lt_rho hN) a).symm y =
          (sphChart (rho N) (one_lt_rho hN) b).symm y'
        by_cases hab : a = b
        · subst hab
          rw [chg_liftC a (punct_ne hy')] at h1
          rw [h1]
        · have ha : a = !b := hnot b a (Ne.symm hab)
          have h2 : chg a (liftC b y') = invc y' := by
            rw [ha, chg_not, chg_liftC b (punct_ne hy')]
          rw [h2] at h1
          rw [h1, sph_symm_ne _ _ a (invc_ne (punct_ne hy')), sph_symm_ne _ _ b (punct_ne hy'),
            hnot a b hab]
          cases a <;> simp [invc_invc]
      disjoint_strips := by
        show Disjoint ((dirA true).region (stA N true)).strip
          ((dirA false).region (stA N false)).strip
        refine disjoint_left.2 fun y h1 h2 => ?_
        rw [strip_eq] at h1 h2
        change N - 1 < sg true * y 1 at h1
        change N - 1 < sg false * y 1 at h2
        simp only [sg, if_true, Bool.false_eq_true, if_false] at h1 h2
        linarith
      cover := fun y => by
        by_cases h : N - 1 < |y 1|
        · refine ⟨0, Or.inr ?_⟩
          rw [Int.cast_zero, zero_smul, add_zero]
          by_cases h0 : 0 ≤ y 1
          · refine ⟨true, ?_⟩
            show y ∈ ((dirA true).region (stA N true)).strip
            rw [strip_eq]
            show N - 1 < sg true * y 1
            rw [abs_of_nonneg h0] at h
            simpa [sg] using h
          · refine ⟨false, ?_⟩
            show y ∈ ((dirA false).region (stA N false)).strip
            rw [strip_eq]
            show N - 1 < sg false * y 1
            rw [abs_of_neg (not_le.1 h0)] at h
            simpa [sg] using h
        · have h' := not_lt.1 h
          have hex : ∃ a : Bool, sg a * y 1 = |y 1| := by
            by_cases h0 : 0 ≤ y 1
            · exact ⟨true, by simp [sg, abs_of_nonneg h0]⟩
            · exact ⟨false, by simp [sg, abs_of_neg (not_le.1 h0)]⟩
          obtain ⟨a, ha⟩ := hex
          have h0 : 0 ≤ sg a * y 1 := ha ▸ abs_nonneg _
          have h1 : sg a * y 1 ≤ N - 1 := ha ▸ h'
          have hle : ‖chg a y‖ ≤ 1 := by
            rw [norm_chg]
            refine Real.exp_le_one_iff.2 ?_
            have := Real.pi_pos
            nlinarith
          have hlt : r0 N < ‖chg a y‖ :=
            not_le.1 fun hle' => by
              have := (norm_chg_le_r0 (N := N) a y).1 hle'
              linarith
          have hmem : chg a y ∈ punct N :=
            ⟨hlt, lt_of_le_of_lt hle (one_lt_inv (r0_pos N) (r0_lt_one hN))⟩
          obtain ⟨m, hm⟩ := liftC_chg a y
          refine ⟨m, Or.inl ⟨a, chg a y, ⟨?_, ?_⟩, hm⟩⟩
          · show chg a y ∈ Metric.ball (0 : PlaneCoord) 2
            rw [mem_ball_zero_iff]
            linarith
          · have h2 : chg a y ∈ D.puncturedTarget a := by
              rw [hpunct]
              exact hmem
            exact h2.2
      collar_lift := fun b y _ => by
        change Bool at b
        exact liftC_chg b y
      collar_exact := fun a b z hz hl => by
        change Bool at a b
        rw [hpunct] at hz
        have hz0 := punct_ne hz
        set w := liftC a z with hw
        have hcw : chg a w = z := chg_liftC a hz0
        change w ∈ ((dirA b).region (stA N b)).strip at hl
        rw [strip_eq] at hl
        change N - 1 < sg b * w 1 at hl
        have hn : ‖z‖ = Real.exp (-(2 * Real.pi) * (sg a * w 1)) := by
          rw [← hcw, norm_chg]
        have hlo : -N < sg a * w 1 := by
          have h := hz.2
          rw [hn, r0, ← Real.exp_neg, neg_neg, Real.exp_lt_exp] at h
          have := Real.pi_pos
          nlinarith
        have hhi : sg a * w 1 < N := by
          have h := hz.1
          rw [hn, r0, Real.exp_lt_exp] at h
          have := Real.pi_pos
          nlinarith
        have hb : sg b * w 1 < N := by
          have h : sg b = sg a ∨ sg b = -sg a := by
            cases a <;> cases b <;> simp [sg]
          rcases h with h | h <;> rw [h] <;> linarith
        have hcol : w ∈ ((dirA b).region (stA N b)).collarStrip 1 := by
          refine ⟨?_, ?_⟩ <;> rw [dist_eq] <;> linarith
        show (sphChart (rho N) (one_lt_rho hN) a).symm z ∈
          (sphChart (rho N) (one_lt_rho hN) b).symm ''
            (chg b '' ((dirA b).region (stA N b)).collarStrip 1)
        refine ⟨chg b w, ⟨w, hcol, rfl⟩, ?_⟩
        by_cases hab : a = b
        · subst hab
          rw [hcw]
        · have h : chg b w = invc z := by rw [hnot a b hab, chg_not, hcw]
          rw [h, sph_symm_ne _ _ b (invc_ne hz0), sph_symm_ne _ _ a hz0, hnot a b hab]
          cases a <;> simp [invc_invc]
      collar_src := fun b y hy v => by
        change Bool at b
        have hyc : y ∈ ((dirA b).region (stA N b)).collarStrip 1 := hy
        have hyT : T' < sg b * y 1 := by
          have h1 := hyc.1
          rw [dist_eq] at h1
          linarith
        obtain ⟨m, hm⟩ := liftC_chg b y
        show (srcFr C b (chg b y)).symm (efr C (pt (y 0) (sg b * C.T)) ((eu C.d).symm v)) =
          (1 : Matrix (Fin (2 * C.d)) (Fin (2 * C.d)) ℝ).mulVec v
        rw [srcFr_symm_apply, hm, efr_per_int, ← hframe b y hyT,
          ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.apply_symm_apply,
          Matrix.one_mulVec]
      collar_tgt := fun b y hy v => by
        change Bool at b
        have hyc : y ∈ ((dirA b).region (stA N b)).collarStrip 1 := hy
        have hyT : T' < sg b * y 1 := by
          have h1 := hyc.1
          rw [dist_eq] at h1
          linarith
        obtain ⟨m, hm⟩ := liftC_chg b y
        show (tgtFr C b (chg b y)).symm
            (efr C (pt (y 0) (sg b * C.T)) (negJ C.d ((eu C.d).symm v))) =
          (rhoM C.d (lam b (chg b y))).mulVec v
        rw [tgtFr_symm_apply C b (chg_ne b y), hm, efr_per_int, ← hframe b y hyT,
          ContinuousLinearEquiv.symm_apply_apply, negJ_apply, map_neg, JmL_JmL, neg_neg,
          ← rhoM_eu, ContinuousLinearEquiv.apply_symm_apply]
      src_compat := fun ξ hξ a b => by
        change Bool at a b
        rw [hover]
        filter_upwards [ae_restrict_of_ae (ae_liftC a (ae_periodic_int hξ)),
          ae_restrict_mem (isOpen_punct N).measurableSet] with y hy hmem
        have hy0 := punct_ne hmem
        show (srcFr C b (D.S.change a b y)).symm (ξ (liftC b (D.S.change a b y))) =
          (1 : Matrix (Fin (2 * C.d)) (Fin (2 * C.d)) ℝ).mulVec
            ((srcFr C a y).symm (ξ (liftC a y)))
        rw [Matrix.one_mulVec]
        by_cases hab : a = b
        · subst hab
          rw [hch' a y hmem]
        · obtain ⟨m, hm⟩ := liftC_invc a hy0
          rw [hch a b hab y hmem, hnot a b hab, srcFr_symm_apply, srcFr_symm_apply, hm,
            efr_per_int, hy hy0 m]
      tgt_compat := fun η hη _ a b => by
        change Bool at a b
        rw [hover]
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
            have h := lam_invc a hy0
            have hc := cxi_ne hy0
            rw [← h, mul_comm (lam (!a) (invc y)), ← mul_assoc, neg_mul_neg,
              mul_inv_cancel₀ (pow_ne_zero 2 hc), one_mul]
          rw [hch a b hab y hmem, htr, hnot a b hab, tgtFr_symm_apply C (!a) (invc_ne hy0),
            tgtFr_symm_apply C a hy0, rhoM_eu, rhoE_rhoE, hlam, hm, efr_per_int, hy hy0 m] }
  refine ⟨Fin (2 * C.d), inferInstance, inferInstance, D, d, 1 / 2,
    cylD_admissible C Cn hN (X.k + 2) E hu le_rfl X.small.1 X.small.2.1 X.small.2.2.1, Cn,
    ?_, ?_, ?_⟩
  · intro P
    have h : P.uCoord = uC X P.base := by
      funext y
      show X.localMap P.base (floerTS y) = uC X P.base y
      rw [localMap_eq, Function.comp_apply, ← tsE_apply, ContinuousLinearEquiv.symm_apply_apply]
    rw [h]
    exact (contDiffOn_uC hu P.base).mono fun y hy => P.inPatch (subset_closure hy)
  · intro a
    change Bool at a
    rw [hpunct]
    exact core_coefficients C Cn hu (r0_pos N) a fun z hz => ⟨punct_ne hz, punct_half hz⟩
  · intro b
    change Bool at b
    exact end_coefficients C Cn hu (E b).pack.S (sg b * C.T)
      (CylinderRegion.isOpen_strip _) (fun z hz => hframe b z (hstripT b z hz))
      (fun z hz x => Bc_tail C Cn hu (E b) (hstripT b z hz) x)

theorem proved : ∀ (x : FloerOperatorDatum), Nontrivial x.raw.target.E →
    ContMDiff 𝓘(ℝ, PlaneCoord) x.raw.target.I ∞ x.raw.liftMap →
    (∃ R : ℝ, ∀ y : PlaneCoord, R ≤ |y 1| →
      x.raw.liftMap y = if 0 ≤ y 1 then x.raw.p.loop (y 0 : ImplicitAtlas.Full.AN.FloerTime)
        else x.raw.q.loop (y 0 : ImplicitAtlas.Full.AN.FloerTime)) →
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (D : CylindricalEllipticData ι)
      (d : FloerEL04Dictionary x.raw D) (δb : ℝ), D.Admissible x.raw.k δb x.raw.δ ∧
      ∃ C : FloerConnectionData x.raw, d.MatchesDerivative C := by
  intro x hne hu hR
  haveI := hne
  exact exists_presentation hu hR

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Presentation
end
