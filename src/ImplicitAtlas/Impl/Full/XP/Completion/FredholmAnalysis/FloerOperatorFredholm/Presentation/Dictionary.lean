import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Presentation.Model

/-! The presentation of the cylinder by the elliptic data: lifts, frames and tubes. -/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Presentation

open Set Filter MeasureTheory
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection
open scoped ContDiff Manifold Topology

variable {X : FloerCylinderInput} {R : ℝ}

/-! ### Null sets and periodicity -/

theorem ae_liftC (a : Bool) {Q : PlaneCoord → Prop} (h : ∀ᵐ z : PlaneCoord, Q z) :
    ∀ᵐ w : PlaneCoord, w ≠ 0 → Q (liftC a w) := by
  rw [ae_iff] at h ⊢
  refine measure_mono_null (t := chg a '' {z | ¬ Q z}) (fun w hw => ?_)
    (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      ((contDiff_chg a).differentiable (by exact_mod_cast le_top)).differentiableOn h)
  change ¬ (w ≠ 0 → Q (liftC a w)) at hw
  rw [Classical.not_imp] at hw
  exact ⟨liftC a w, hw.2, chg_liftC a hw.1⟩

theorem ae_periodic_int {α : Type*} {f : PlaneCoord → α} (h : IsPeriodicAE f) :
    ∀ᵐ y : PlaneCoord, ∀ m : ℤ, f (y + (m : ℝ) • planeDir 0) = f y := by
  have hs : ∀ m : ℤ, ∀ᵐ y : PlaneCoord,
      f (y + (m : ℝ) • planeDir 0 + planeDir 0) = f (y + (m : ℝ) • planeDir 0) := fun m =>
    (measurePreserving_add_right volume ((m : ℝ) • planeDir 0)).quasiMeasurePreserving.ae h
  filter_upwards [ae_all_iff.2 hs] with y hy
  intro m
  induction m using Int.induction_on with
  | hz => simp
  | hp i ih =>
    have h1 := hy i
    have e : y + (((i : ℤ) + 1 : ℤ) : ℝ) • planeDir 0 =
        y + ((i : ℤ) : ℝ) • planeDir 0 + planeDir 0 := by
      push_cast
      module
    rw [e, h1, ih]
  | hn i ih =>
    have h1 := hy (-(i : ℤ) - 1)
    have e : y + ((-(i : ℤ) - 1 : ℤ) : ℝ) • planeDir 0 + planeDir 0 =
        y + ((-(i : ℤ) : ℤ) : ℝ) • planeDir 0 := by
      push_cast
      module
    rw [e] at h1
    rw [← h1, ih]

theorem efr_per_int (C : CylFrame X R) (y : PlaneCoord) (m : ℤ) :
    efr C (y + (m : ℝ) • planeDir 0) = efr C y := by
  refine per_int (G := fun w => efr C w) (fun w => ?_) y m
  exact ContinuousLinearEquiv.ext (funext fun v => efr_periodic C w v)

/-! ### The frames of the forms -/

def rhoC (d : ℕ) (c : ℂ) :
    EuclideanSpace ℝ (Fin (2 * d)) →L[ℝ] EuclideanSpace ℝ (Fin (2 * d)) :=
  c.re • ContinuousLinearMap.id ℝ _ - c.im • JmL d

theorem rhoC_apply (d : ℕ) (c : ℂ) (v : EuclideanSpace ℝ (Fin (2 * d))) :
    rhoC d c v = rhoE d c v := rfl

def rhoEqv (d : ℕ) (c : ℂ) :
    EuclideanSpace ℝ (Fin (2 * d)) ≃L[ℝ] EuclideanSpace ℝ (Fin (2 * d)) :=
  if hc : c ≠ 0 then
    ContinuousLinearEquiv.equivOfInverse (rhoC d c) (rhoC d c⁻¹)
      (fun v => by rw [rhoC_apply, rhoC_apply, rhoE_rhoE, inv_mul_cancel₀ hc, rhoE_one])
      (fun v => by rw [rhoC_apply, rhoC_apply, rhoE_rhoE, mul_inv_cancel₀ hc, rhoE_one])
  else ContinuousLinearEquiv.refl ℝ _

theorem rhoEqv_apply (d : ℕ) {c : ℂ} (hc : c ≠ 0) (v : EuclideanSpace ℝ (Fin (2 * d))) :
    rhoEqv d c v = rhoE d c v := by
  rw [rhoEqv, dif_pos hc]
  rfl

theorem rhoEqv_symm_apply (d : ℕ) {c : ℂ} (hc : c ≠ 0) (v : EuclideanSpace ℝ (Fin (2 * d))) :
    (rhoEqv d c).symm v = rhoE d c⁻¹ v := by
  rw [rhoEqv, dif_pos hc]
  rfl

def negJ (d : ℕ) : EuclideanSpace ℝ (Fin (2 * d)) ≃L[ℝ] EuclideanSpace ℝ (Fin (2 * d)) :=
  ContinuousLinearEquiv.equivOfInverse (-JmL d) (JmL d)
    (fun v => by
      rw [ContinuousLinearMap.neg_apply, map_neg, JmL_JmL, neg_neg])
    (fun v => by
      rw [ContinuousLinearMap.neg_apply, JmL_JmL, neg_neg])

theorem negJ_apply (d : ℕ) (v : EuclideanSpace ℝ (Fin (2 * d))) : negJ d v = -(JmL d v) := rfl

theorem negJ_symm_apply (d : ℕ) (v : EuclideanSpace ℝ (Fin (2 * d))) :
    (negJ d).symm v = JmL d v := rfl

/-- The frame of the sections in a polar chart. -/
def srcFr (C : CylFrame X R) (a : Bool) (w : PlaneCoord) :
    (Fin (2 * C.d) → ℝ) ≃L[ℝ] X.target.E :=
  (eu C.d).symm.trans (efr C (liftC a w))

/-- The frame of the forms in a polar chart. -/
def tgtFr (C : CylFrame X R) (a : Bool) (w : PlaneCoord) :
    (Fin (2 * C.d) → ℝ) ≃L[ℝ] X.target.E :=
  (eu C.d).symm.trans
    ((rhoEqv C.d (lam a w)).symm.trans ((negJ C.d).trans (efr C (liftC a w))))

theorem srcFr_apply (C : CylFrame X R) (a : Bool) (w : PlaneCoord) (u : Fin (2 * C.d) → ℝ) :
    srcFr C a w u = efr C (liftC a w) ((eu C.d).symm u) := rfl

theorem srcFr_symm_apply (C : CylFrame X R) (a : Bool) (w : PlaneCoord) (z : X.target.E) :
    (srcFr C a w).symm z = eu C.d ((efr C (liftC a w)).symm z) := rfl

theorem tgtFr_apply (C : CylFrame X R) (a : Bool) {w : PlaneCoord} (hw : w ≠ 0)
    (u : Fin (2 * C.d) → ℝ) :
    tgtFr C a w u =
      efr C (liftC a w) (-(JmL C.d (rhoE C.d (lam a w)⁻¹ ((eu C.d).symm u)))) := by
  show efr C (liftC a w) (negJ C.d ((rhoEqv C.d (lam a w)).symm ((eu C.d).symm u))) = _
  rw [rhoEqv_symm_apply C.d (lam_ne a hw), negJ_apply]

theorem tgtFr_symm_apply (C : CylFrame X R) (a : Bool) {w : PlaneCoord} (hw : w ≠ 0)
    (z : X.target.E) :
    (tgtFr C a w).symm z =
      eu C.d (rhoE C.d (lam a w) (JmL C.d ((efr C (liftC a w)).symm z))) := by
  show eu C.d (rhoEqv C.d (lam a w) ((negJ C.d).symm ((efr C (liftC a w)).symm z))) = _
  rw [negJ_symm_apply, rhoEqv_apply C.d (lam_ne a hw)]

/-! ### The lifts -/

theorem liftC_branch (a : Bool) {w₀ w : PlaneCoord} (h₀ : w₀ ≠ 0) (hw : w ≠ 0) :
    ∃ m : ℤ, liftC a w =
      pc ((kap a : ℂ) * (Complex.log (cxi w / cxi w₀) + Complex.log (cxi w₀))) +
        (m : ℝ) • planeDir 0 := by
  have h : Complex.exp (Complex.log (cxi w)) =
      Complex.exp (Complex.log (cxi w / cxi w₀) + Complex.log (cxi w₀)) := by
    rw [Complex.exp_add, Complex.exp_log (cxi_ne hw), Complex.exp_log (cxi_ne h₀),
      Complex.exp_log (div_ne_zero (cxi_ne hw) (cxi_ne h₀)), div_mul_cancel₀ _ (cxi_ne h₀)]
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  set z := Complex.log (cxi w / cxi w₀) + Complex.log (cxi w₀) with hz
  obtain ⟨m, hm⟩ := pc_period a ((kap a : ℂ) * z) n
  refine ⟨m, ?_⟩
  have hk : (kap a : ℂ) ≠ 0 := by exact_mod_cast kap_ne a
  rw [← mul_assoc, inv_mul_cancel₀ hk, one_mul] at hm
  unfold liftC
  rw [hn, hm]

theorem smooth_liftC (a : Bool) {U : Set PlaneCoord} (hU : IsOpen U) (h0 : ∀ w ∈ U, w ≠ 0) :
    IsSmoothLiftModPeriod U (liftC a) (dlift a) := by
  intro y hy
  have hy0 := h0 y hy
  set f : PlaneCoord → PlaneCoord := fun w => pc ((kap a : ℂ) *
    (Complex.log (cxi w / cxi y) + Complex.log (cxi y))) with hf
  set V : Set PlaneCoord := U ∩ (fun w => cxi w / cxi y) ⁻¹' Complex.slitPlane with hV
  have hVo : IsOpen V :=
    hU.inter (Complex.isOpen_slitPlane.preimage (cxi.continuous.div_const _))
  have hyV : y ∈ V := by
    refine ⟨hy, ?_⟩
    show cxi y / cxi y ∈ Complex.slitPlane
    rw [div_self (cxi_ne hy0)]
    exact Complex.one_mem_slitPlane
  refine ⟨V, f, ⟨hVo, hyV, ?_, fun w hw => liftC_branch a hy0 (h0 w hw.1)⟩,
    inter_subset_left, ?_⟩
  · intro w hw
    have h1 : ContDiffAt ℂ ∞ (fun z : ℂ => (kap a : ℂ) *
        (Complex.log (z / cxi y) + Complex.log (cxi y))) (cxi w) := by
      refine contDiffAt_const.mul (ContDiffAt.add ?_ contDiffAt_const)
      have hg : ContDiffAt ℂ ∞ (fun z : ℂ => z / cxi y) (cxi w) := contDiffAt_id.div_const _
      exact ContDiffAt.comp (g := Complex.log) (f := fun z : ℂ => z / cxi y) (cxi w)
        (Complex.contDiffAt_log hw.2) hg
    exact (pc.contDiff.contDiffAt.comp w ((h1.restrict_scalars ℝ).comp w
      cxi.toContinuousLinearEquiv.contDiff.contDiffAt)).contDiffWithinAt
  · have h1 := (hasDerivAt_branch a hy0).complexToReal_fderiv
    have h2 : HasFDerivAt f (dlift a y) y :=
      pc.hasFDerivAt.comp y (h1.comp y cxi.toContinuousLinearEquiv.hasFDerivAt)
    exact h2.fderiv

theorem bij_dlift (a : Bool) {w : PlaneCoord} (hw : w ≠ 0) :
    Function.Bijective (dlift a w) := by
  have hinj : Function.Injective (dlift a w) := by
    refine (injective_iff_map_eq_zero _).2 fun h hh => ?_
    rw [dlift_apply] at hh
    have h1 := congrArg zet hh
    rw [zet_pc] at h1
    have h2 : zet (0 : PlaneCoord) = 0 := by simp [zet]
    rw [h2] at h1
    exact (map_eq_zero_iff _ cxi.injective).1
      ((mul_eq_zero.1 h1).resolve_left (lam_ne a hw))
  exact ⟨hinj, (LinearMap.injective_iff_surjective (f := (dlift a w).toLinearMap)).1 hinj⟩

theorem chg_not (a : Bool) (y : PlaneCoord) : chg (!a) y = invc (chg a y) := by
  apply cxi.injective
  rw [cxi_invc, cxi_chg, cxi_chg, kap_not, ← Complex.exp_neg]
  refine congrArg Complex.exp ?_
  rw [Complex.ofReal_neg, inv_neg, neg_mul]

/-! ### Smoothness of the frames along the lifts -/

theorem smooth_along (C : CylFrame X R)
    (hu : ContMDiff 𝓘(ℝ, PlaneCoord) X.target.I ∞ X.liftMap) (a : Bool) {U : Set PlaneCoord}
    (h0 : ∀ w ∈ U, w ≠ 0) (F : PlaneCoord → (Fin (2 * C.d) → ℝ) ≃L[ℝ] X.target.E)
    (g : (Fin (2 * C.d) → ℝ) → PlaneCoord → EuclideanSpace ℝ (Fin (2 * C.d)))
    (hg : ∀ v, ∀ w : PlaneCoord, w ≠ 0 → ContDiffAt ℝ ∞ (g v) w)
    (hF : ∀ w ∈ U, ∀ v, F w v = efr C (liftC a w) (g v w)) :
    IsSmoothFrameAlong X U (liftC a) F := by
  intro P v y hy
  have hy0 := h0 y hy.1
  have hsrc : X.liftMap (liftC a y) ∈ (extChartAt X.target.I P.base).source := hy.2
  have hopen : IsOpen (dom X P.base) := by
    haveI := X.target.σ.manifold
    exact (isOpen_extChartAt_source P.base).preimage hu.continuous
  have h1 : ContDiffAt ℝ ∞ (fun w => Psi C P.base (liftC a w)) y :=
    contDiffAt_comp_liftC (Psi_per C P.base) a hy0
      ((contDiffOn_Psi C P.base).contDiffAt (hopen.mem_nhds hsrc))
  have h2 : ContDiffAt ℝ ∞ (fun w => P.frame (Psi C P.base (liftC a w) (g v w))) y :=
    (P.frame : X.target.E →L[ℝ] (Fin P.dim → ℝ)).contDiff.contDiffAt.comp y
      (h1.clm_apply (hg v y hy0))
  refine h2.contDiffWithinAt.congr (fun w hw => ?_) ?_
  · show P.frame (toC X P.base (X.liftMap (liftC a w)) (F w v)) = _
    rw [hF w hw.1]
    rfl
  · show P.frame (toC X P.base (X.liftMap (liftC a y)) (F y v)) = _
    rw [hF y hy.1]
    rfl

theorem smooth_srcFr (C : CylFrame X R)
    (hu : ContMDiff 𝓘(ℝ, PlaneCoord) X.target.I ∞ X.liftMap) (a : Bool) {U : Set PlaneCoord}
    (h0 : ∀ w ∈ U, w ≠ 0) : IsSmoothFrameAlong X U (liftC a) (srcFr C a) :=
  smooth_along C hu a h0 _ (fun v _ => (eu C.d).symm v) (fun _ _ _ => contDiffAt_const)
    (fun _ _ _ => rfl)

theorem smooth_tgtFr (C : CylFrame X R)
    (hu : ContMDiff 𝓘(ℝ, PlaneCoord) X.target.I ∞ X.liftMap) (a : Bool) {U : Set PlaneCoord}
    (h0 : ∀ w ∈ U, w ≠ 0) : IsSmoothFrameAlong X U (liftC a) (tgtFr C a) := by
  refine smooth_along C hu a h0 _
    (fun v w => -(JmL C.d (rhoE C.d (lam a w)⁻¹ ((eu C.d).symm v)))) (fun v w hw => ?_)
    (fun w hw v => tgtFr_apply C a (h0 w hw) v)
  have hl : ContDiffAt ℝ ∞ (fun w => (lam a w)⁻¹) w :=
    (contDiffAt_inv ℝ (lam_ne a hw)).comp w (contDiffAt_lam a hw)
  have h : ContDiffAt ℝ ∞ (fun w => rhoE C.d (lam a w)⁻¹ ((eu C.d).symm v)) w := by
    unfold rhoE
    exact ((Complex.reCLM.contDiff.contDiffAt.comp w hl).smul contDiffAt_const).sub
      ((Complex.imCLM.contDiff.contDiffAt.comp w hl).smul contDiffAt_const)
  exact ((JmL C.d).contDiff.contDiffAt.comp w h).neg

/-! ### The frames on the ends relative to tubes -/

theorem jet_bound {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (g : ℝ → V)
    (hg : ContDiff ℝ ∞ g) (hper : Function.Periodic g 1) (k : ℕ) (U : Set PlaneCoord) :
    HasUniformJetBound k U (fun y : PlaneCoord => g (y 0)) := by
  have hP : ∀ n : ℕ, Function.Periodic (iteratedFDeriv ℝ n g) 1 := by
    intro n t
    have e : (fun s => g (s + 1)) = g := funext hper
    have h := iteratedFDeriv_comp_add_right' (𝕜 := ℝ) (f := g) n (1 : ℝ)
    rw [e] at h
    exact (congrFun h t).symm
  have hB : ∀ n : ℕ, ∃ C : ℝ, ∀ t, ‖iteratedFDeriv ℝ n g t‖ ≤ C := by
    intro n
    obtain ⟨C, hC⟩ := ((hP n).isBounded_of_continuous one_ne_zero
      (hg.continuous_iteratedFDeriv (by exact_mod_cast le_top))).exists_norm_le
    exact ⟨C, fun t => hC _ (mem_range_self t)⟩
  choose B hB using hB
  set L : PlaneCoord →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2) with hL
  refine ⟨∑ n ∈ Finset.range (k + 1), |B n| * ‖L‖ ^ n, fun y _ n hn => ?_⟩
  have e : (fun y : PlaneCoord => g (y 0)) = g ∘ L := rfl
  rw [e, L.iteratedFDeriv_comp_right hg y (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  refine le_trans (mul_le_mul_of_nonneg_right (le_trans (hB n _) (le_abs_self _))
    (pow_nonneg (norm_nonneg _) _)) ?_
  exact Finset.single_le_sum (f := fun n => |B n| * ‖L‖ ^ n)
    (fun m _ => mul_nonneg (abs_nonneg _) (pow_nonneg (norm_nonneg _) _))
    (Finset.mem_range.2 (Nat.lt_succ_of_le hn))

section Tube

variable {p : FloerEnd X.target} (A : FloerTube p)

/-- The frame of the tube as a map into the model space. -/
def tf (t : ℝ) : (Fin A.n → ℝ) ≃L[ℝ] X.target.E := A.frame (t : FloerTime)

theorem tf_per (t : ℝ) : tf A (t + 1) = tf A t := by
  have e : ((t + 1 : ℝ) : FloerTime) = (t : FloerTime) := AddCircle.coe_add_period 1 t
  unfold tf
  rw [e]

theorem tf_smooth (a : X.target.M) (t0 : ℝ)
    (ha : p.loop (t0 : FloerTime) ∈ (extChartAt X.target.I a).source)
    (ha0 : a = p.loop (t0 : FloerTime)) (v : Fin A.n → ℝ) :
    ContDiffAt ℝ ∞ (fun t : ℝ => toC X a (p.loop (t : FloerTime)) (tf A t v)) t0 := by
  haveI := X.target.σ.manifold
  have h0 : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin A.n → ℝ)) ∞
      (fun t : ℝ => (t, v)) := contMDiff_id.prod_mk contMDiff_const
  have h := (A.smoothFrame.comp h0).contMDiffAt (x := t0)
  rw [Bundle.contMDiffAt_totalSpace] at h
  have h2 := contMDiffAt_iff_contDiffAt.1 h.2
  refine h2.congr_of_eventuallyEq ?_
  have hev : ∀ᶠ r : ℝ in 𝓝 t0, p.loop (r : FloerTime) ∈ (extChartAt X.target.I a).source :=
    (p.smooth t0).continuousAt.preimage_mem_nhds ((isOpen_extChartAt_source _).mem_nhds ha)
  filter_upwards [hev] with r hr
  subst ha0
  exact (ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral.triv_snd
    X.target.I _ hr _).symm

variable (C : CylFrame X R) (s : ℝ) (hl : ∀ t : ℝ, X.liftMap (pt t s) = p.loop (t : FloerTime))

def esrc (t : ℝ) : (Fin (2 * C.d) → ℝ) ≃L[ℝ] X.target.E :=
  (eu C.d).symm.trans (efr C (pt t s))

def etgt (t : ℝ) : (Fin (2 * C.d) → ℝ) ≃L[ℝ] X.target.E :=
  (eu C.d).symm.trans ((negJ C.d).trans (efr C (pt t s)))

theorem efr_pt_per (t : ℝ) : efr C (pt (t + 1) s) = efr C (pt t s) := by
  rw [pt_add_one]
  exact ContinuousLinearEquiv.ext (funext fun v => efr_periodic C _ v)

/-- A frame relative to the tube built from a smooth periodic frame along the orbit. -/
def relFrame (e : ℝ → (Fin (2 * C.d) → ℝ) ≃L[ℝ] X.target.E) (he : ∀ t, e (t + 1) = e t)
    (hes : ∀ (t0 : ℝ) (v), ContDiffAt ℝ ∞
      (fun t : ℝ => toC X (p.loop (t0 : FloerTime)) (p.loop (t : FloerTime)) (e t v)) t0)
    (k : ℕ) (strip : Set PlaneCoord)
    (hstrip : ∀ y ∈ strip, X.liftMap y = p.loop (y 0 : FloerTime)) :
    FloerRelativeFrame X A (Fin (2 * C.d)) k strip := by
  haveI := X.target.σ.manifold
  set g : ℝ → (Fin (2 * C.d) → ℝ) →L[ℝ] (Fin A.n → ℝ) := fun t =>
    ((tf A t).symm : X.target.E →L[ℝ] (Fin A.n → ℝ)).comp
      (e t : (Fin (2 * C.d) → ℝ) →L[ℝ] X.target.E) with hg
  set g' : ℝ → (Fin A.n → ℝ) →L[ℝ] (Fin (2 * C.d) → ℝ) := fun t =>
    ((e t).symm : X.target.E →L[ℝ] (Fin (2 * C.d) → ℝ)).comp
      (tf A t : (Fin A.n → ℝ) →L[ℝ] X.target.E) with hg'
  have hgs : ContDiff ℝ ∞ g ∧ ContDiff ℝ ∞ g' := by
    suffices h : ∀ t0 : ℝ, ContDiffAt ℝ ∞ g t0 ∧ ContDiffAt ℝ ∞ g' t0 from
      ⟨contDiff_iff_contDiffAt.2 fun t => (h t).1, contDiff_iff_contDiffAt.2 fun t => (h t).2⟩
    intro t0
    set a := p.loop (t0 : FloerTime) with ha
    have hsrc : ∀ᶠ t : ℝ in 𝓝 t0, p.loop (t : FloerTime) ∈ (extChartAt X.target.I a).source :=
      (p.smooth t0).continuousAt.preimage_mem_nhds
        ((isOpen_extChartAt_source _).mem_nhds (mem_extChartAt_source _))
    set G : ℝ → (Fin A.n → ℝ) →L[ℝ] X.target.E := fun t =>
      (toC X a (p.loop (t : FloerTime))).comp (tf A t : (Fin A.n → ℝ) →L[ℝ] X.target.E) with hG
    set H : ℝ → (Fin (2 * C.d) → ℝ) →L[ℝ] X.target.E := fun t =>
      (toC X a (p.loop (t : FloerTime))).comp
        (e t : (Fin (2 * C.d) → ℝ) →L[ℝ] X.target.E) with hH
    have hGs : ContDiffAt ℝ ∞ G t0 :=
      ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral.contDiffAt_clm_of_apply
        G t0 fun v => tf_smooth A a t0 (mem_extChartAt_source _) rfl v
    have hHs : ContDiffAt ℝ ∞ H t0 :=
      ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral.contDiffAt_clm_of_apply
        H t0 fun v => hes t0 v
    have hcle : ∀ t : ℝ, p.loop (t : FloerTime) ∈ (extChartAt X.target.I a).source →
        ∃ Gt : (Fin A.n → ℝ) ≃L[ℝ] X.target.E, (Gt : (Fin A.n → ℝ) →L[ℝ] X.target.E) = G t ∧
          ∃ Ht : (Fin (2 * C.d) → ℝ) ≃L[ℝ] X.target.E,
            (Ht : (Fin (2 * C.d) → ℝ) →L[ℝ] X.target.E) = H t ∧
            g t = (Gt.symm : X.target.E →L[ℝ] (Fin A.n → ℝ)).comp (H t) ∧
            g' t = (Ht.symm : X.target.E →L[ℝ] (Fin (2 * C.d) → ℝ)).comp (G t) := by
      intro t ht
      refine ⟨(tf A t).trans (chartCLE (X := X) ht), rfl, (e t).trans (chartCLE (X := X) ht),
        rfl, ?_, ?_⟩
      · refine ContinuousLinearMap.ext fun v => ?_
        show (tf A t).symm (e t v) =
          (tf A t).symm ((chartCLE (X := X) ht).symm ((chartCLE (X := X) ht) (e t v)))
        rw [ContinuousLinearEquiv.symm_apply_apply]
      · refine ContinuousLinearMap.ext fun v => ?_
        show (e t).symm (tf A t v) =
          (e t).symm ((chartCLE (X := X) ht).symm ((chartCLE (X := X) ht) (tf A t v)))
        rw [ContinuousLinearEquiv.symm_apply_apply]
    obtain ⟨G0, hG0, H0, hH0, -, -⟩ := hcle t0 (mem_extChartAt_source _)
    have hGi : ContDiffAt ℝ ∞ (fun t => (G t).inverse) t0 := by
      have h := contDiffAt_map_inverse (𝕜 := ℝ) (n := ∞) G0
      rw [hG0] at h
      exact h.comp t0 hGs
    have hHi : ContDiffAt ℝ ∞ (fun t => (H t).inverse) t0 := by
      have h := contDiffAt_map_inverse (𝕜 := ℝ) (n := ∞) H0
      rw [hH0] at h
      exact h.comp t0 hHs
    constructor
    · refine (hGi.clm_comp hHs).congr_of_eventuallyEq ?_
      filter_upwards [hsrc] with t ht
      obtain ⟨Gt, hGt, _, _, h1, -⟩ := hcle t ht
      rw [h1, ← hGt, ContinuousLinearMap.inverse_equiv]
    · refine (hHi.clm_comp hGs).congr_of_eventuallyEq ?_
      filter_upwards [hsrc] with t ht
      obtain ⟨_, _, Ht, hHt, -, h2⟩ := hcle t ht
      rw [h2, ← hHt, ContinuousLinearMap.inverse_equiv]
  have hgp : Function.Periodic g 1 := fun t => by
    show ((tf A (t + 1)).symm : X.target.E →L[ℝ] (Fin A.n → ℝ)).comp
      (e (t + 1) : (Fin (2 * C.d) → ℝ) →L[ℝ] X.target.E) = g t
    rw [tf_per, he]
  have hgp' : Function.Periodic g' 1 := fun t => by
    show ((e (t + 1)).symm : X.target.E →L[ℝ] (Fin (2 * C.d) → ℝ)).comp
      (tf A (t + 1) : (Fin A.n → ℝ) →L[ℝ] X.target.E) = g' t
    rw [tf_per, he]
  have hc : ∀ y : PlaneCoord, (y + planeDir 0) 0 = y 0 + 1 := fun y => by simp [planeDir]
  exact
    { frame := fun y => e (y 0)
      toTube := fun y => g (y 0)
      ofTube := fun y => g' (y 0)
      frame_rel := fun y hy v => by
        rw [hstrip y hy]
        have h := A.derivative (y 0 : FloerTime) ((tf A (y 0)).symm (e (y 0) v))
        have h' : A.frame (y 0 : FloerTime) ((tf A (y 0)).symm (e (y 0) v)) = e (y 0) v :=
          (tf A (y 0)).apply_symm_apply _
        rw [h'] at h
        exact h
      left_inv := fun y _ v => by
        show (e (y 0)).symm (tf A (y 0) ((tf A (y 0)).symm (e (y 0) v))) = v
        rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.symm_apply_apply]
      right_inv := fun y _ v => by
        show (tf A (y 0)).symm (e (y 0) ((e (y 0)).symm (tf A (y 0) v))) = v
        rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.symm_apply_apply]
      periodic_frame := fun y => by
        show e ((y + planeDir 0) 0) = e (y 0)
        rw [hc, he]
      periodic_toTube := fun y => by
        show g ((y + planeDir 0) 0) = g (y 0)
        rw [hc, hgp]
      periodic_ofTube := fun y => by
        show g' ((y + planeDir 0) 0) = g' (y 0)
        rw [hc, hgp']
      smooth_toTube := fun m =>
        ((hgs.1.comp (contDiff_coord 0)).of_le (by exact_mod_cast le_top)).contDiffOn
      smooth_ofTube := fun m =>
        ((hgs.2.comp (contDiff_coord 0)).of_le (by exact_mod_cast le_top)).contDiffOn
      bound_toTube := jet_bound g hgs.1 hgp k strip
      bound_ofTube := jet_bound g' hgs.2 hgp' k strip }

end Tube

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Presentation
end
