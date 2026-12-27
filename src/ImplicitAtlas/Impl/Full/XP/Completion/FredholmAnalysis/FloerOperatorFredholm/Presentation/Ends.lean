import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Presentation.Frame
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Presentation.Variational
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Frame.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral.Geometry.Basic

/-! The frames, asymptotic operators and limit operators of the two main ends. -/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Presentation

open Set Filter MeasureTheory
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Transport
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral
open scoped ContDiff Manifold Topology RealInnerProductSpace

/-- The index set of the frames, listed as pairs. -/
abbrev idx (d : ℕ) : Fin (2 * d) ≃ Fin 2 × Fin d := finProdFinEquiv.symm

def reidx (d : ℕ) : EuclideanSpace ℝ (Fin (2 * d)) ≃ₗᵢ[ℝ] Cd d :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (idx d)

/-- The matrix of the complex structure in the frames. -/
def Jm (d : ℕ) : Matrix (Fin (2 * d)) (Fin (2 * d)) ℝ := (J0m d).submatrix (idx d) (idx d)

theorem Jm_sq (d : ℕ) : Jm d * Jm d = -1 := by
  unfold Jm
  rw [Matrix.submatrix_mul_equiv, J0m_sq]
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.neg_apply, Matrix.one_apply, Equiv.apply_eq_iff_eq]

theorem Jm_mulVec (d : ℕ) (v : EuclideanSpace ℝ (Fin (2 * d))) :
    eucMulVec (Jm d) v = (reidx d).symm (J0 d (reidx d v)) := by
  have h : (Jm d).mulVec (WithLp.equiv 2 (Fin (2 * d) → ℝ) v) =
      ((J0m d).mulVec (WithLp.equiv 2 (Fin (2 * d) → ℝ) v ∘ (idx d).symm)) ∘ (idx d) := by
    unfold Jm
    rw [Matrix.submatrix_mulVec_equiv]
  have hr : ∀ w : EuclideanSpace ℝ (Fin (2 * d)),
      WithLp.equiv 2 (Fin 2 × Fin d → ℝ) (reidx d w) =
        WithLp.equiv 2 (Fin (2 * d) → ℝ) w ∘ (idx d).symm := fun w => rfl
  apply (reidx d).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  apply (WithLp.equiv 2 (Fin 2 × Fin d → ℝ)).injective
  rw [J0_ofLp, hr, hr]
  unfold eucMulVec
  rw [Equiv.apply_symm_apply, h]
  funext q
  show (J0m d).mulVec _ (idx d ((idx d).symm q)) = _
  rw [Equiv.apply_symm_apply]

theorem emv_eq {m : Type} [Fintype m] [DecidableEq m] (M : Matrix m m ℝ)
    (v : EuclideanSpace ℝ m) : eucMulVec M v = Matrix.toEuclideanLin M v := rfl

theorem emv_add {m : Type} [Fintype m] [DecidableEq m] (M : Matrix m m ℝ)
    (v w : EuclideanSpace ℝ m) : eucMulVec M (v + w) = eucMulVec M v + eucMulVec M w := by
  simp only [emv_eq, map_add]

theorem emv_sub {m : Type} [Fintype m] [DecidableEq m] (M : Matrix m m ℝ)
    (v w : EuclideanSpace ℝ m) : eucMulVec M (v - w) = eucMulVec M v - eucMulVec M w := by
  simp only [emv_eq, map_sub]

theorem emv_smul {m : Type} [Fintype m] [DecidableEq m] (c : ℝ) (M : Matrix m m ℝ)
    (v : EuclideanSpace ℝ m) : eucMulVec (c • M) v = c • eucMulVec M v := by
  simp only [emv_eq, _root_.map_smul, LinearMap.smul_apply]

theorem emv_vsmul {m : Type} [Fintype m] [DecidableEq m] (c : ℝ) (M : Matrix m m ℝ)
    (v : EuclideanSpace ℝ m) : eucMulVec M (c • v) = c • eucMulVec M v := by
  simp only [emv_eq, _root_.map_smul]

theorem emv_mul {m : Type} [Fintype m] [DecidableEq m] (A B : Matrix m m ℝ)
    (v : EuclideanSpace ℝ m) : eucMulVec (A * B) v = eucMulVec A (eucMulVec B v) := by
  unfold eucMulVec
  rw [Equiv.apply_symm_apply, Matrix.mulVec_mulVec]

theorem emv_one {m : Type} [Fintype m] [DecidableEq m] (v : EuclideanSpace ℝ m) :
    eucMulVec (1 : Matrix m m ℝ) v = v := by
  unfold eucMulVec
  rw [Matrix.one_mulVec, Equiv.symm_apply_apply]

theorem emv_entry {m : Type} [Fintype m] [DecidableEq m] (M : Matrix m m ℝ) (i j : m) :
    M i j = eucMulVec M (EuclideanSpace.single j (1 : ℝ)) i := by
  show M i j = (M.mulVec (WithLp.equiv 2 (m → ℝ) (EuclideanSpace.single j (1 : ℝ)))) i
  rw [show WithLp.equiv 2 (m → ℝ) (EuclideanSpace.single j (1 : ℝ)) = Pi.single j 1 from rfl]
  simp [Matrix.mulVec, Matrix.dotProduct, Pi.single_apply]

/-- The matrix of an operator on the fibre. -/
def matOf {m : Type} [Fintype m] [DecidableEq m]
    (L : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m) : Matrix m m ℝ :=
  Matrix.toEuclideanLin.symm L.toLinearMap

theorem emv_matOf {m : Type} [Fintype m] [DecidableEq m]
    (L : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m) (v : EuclideanSpace ℝ m) :
    eucMulVec (matOf L) v = L v := by
  rw [emv_eq, matOf, LinearEquiv.apply_symm_apply]
  rfl

variable {X : FloerCylinderInput} {R : ℝ}

/-- The frame of a cylinder, indexed by `Fin (2 * d)`. -/
def efr (C : CylFrame X R) (y : PlaneCoord) :
    EuclideanSpace ℝ (Fin (2 * C.d)) ≃L[ℝ] X.target.E :=
  (reidx C.d).toContinuousLinearEquiv.trans (C.F y)

theorem efr_apply (C : CylFrame X R) (y : PlaneCoord) (v : EuclideanSpace ℝ (Fin (2 * C.d))) :
    efr C y v = C.F y (reidx C.d v) := rfl

theorem efr_cplx (C : CylFrame X R) (y : PlaneCoord) (v : EuclideanSpace ℝ (Fin (2 * C.d))) :
    ((X.path.J (y 1)).endo (X.liftMap y) (efr C y v) : X.target.E) =
      efr C y (eucMulVec (Jm C.d) v) := by
  rw [efr_apply, efr_apply, Jm_mulVec, LinearIsometryEquiv.apply_symm_apply]
  exact C.cplx y _

theorem efr_unitary (C : CylFrame X R) (y : PlaneCoord)
    (v w : EuclideanSpace ℝ (Fin (2 * C.d))) :
    X.target.σ.omega (X.liftMap y) (efr C y v) (efr C y (eucMulVec (Jm C.d) w)) = ⟪v, w⟫ := by
  rw [efr_apply, efr_apply, Jm_mulVec, LinearIsometryEquiv.apply_symm_apply, C.unitary,
    LinearIsometryEquiv.inner_map_map]

theorem efr_periodic (C : CylFrame X R) (y : PlaneCoord)
    (v : EuclideanSpace ℝ (Fin (2 * C.d))) : efr C (y + planeDir 0) v = efr C y v := by
  rw [efr_apply, efr_apply, C.periodic]

theorem efr_smooth (C : CylFrame X R) (a : X.target.M) (v : EuclideanSpace ℝ (Fin (2 * C.d)))
    (y : PlaneCoord) (hy : X.liftMap y ∈ (extChartAt X.target.I a).source) :
    ContDiffAt ℝ ∞ (fun y => toC X a (X.liftMap y) (efr C y v)) y :=
  C.smooth a (reidx C.d v) y hy

/-- The limit operator `½ (∂_s + J₀ ∂_t) - ½ J₀ S`. -/
def endLimit (d : ℕ) (S : ℝ → EuclideanSpace ℝ (Fin (2 * d)) →L[ℝ] EuclideanSpace ℝ (Fin (2 * d)))
    (hS : ContDiff ℝ ∞ S) (hSp : Function.Periodic S 1) : EndLimit (Fin (2 * d)) where
  a₁ _ := (1 / 2 : ℝ) • 1
  a₀ _ := (1 / 2 : ℝ) • Jm d
  b t := (-(1 / 2) : ℝ) • (Jm d * matOf (S t))
  smooth_a₁ := ⟨fun _ => rfl, fun _ _ => contDiff_const⟩
  smooth_a₀ := ⟨fun _ => rfl, fun _ _ => contDiff_const⟩
  smooth_b := by
    refine ⟨fun t => by simp only [hSp t], fun i j => ?_⟩
    have he : ∀ k, ContDiff ℝ ∞ (fun t => matOf (S t) k j) := by
      intro k
      have h : (fun t => matOf (S t) k j) =
          fun t => EuclideanSpace.proj (𝕜 := ℝ) k (S t (EuclideanSpace.single j (1 : ℝ))) := by
        funext t
        rw [emv_entry (matOf (S t)) k j, emv_matOf]
        rfl
      rw [h]
      exact (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp (hS.clm_apply contDiff_const)
    have h : (fun t => ((-(1 / 2) : ℝ) • (Jm d * matOf (S t))) i j) =
        fun t => (-(1 / 2) : ℝ) * ∑ k, Jm d i k * matOf (S t) k j := by
      funext t
      simp only [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
    rw [h]
    exact contDiff_const.mul (ContDiff.sum fun k _ => contDiff_const.mul (he k))

/-- Everything about one main end: the orbit `p` with the complex structure `J`, met by the
cylinder at axial distance `s`. -/
structure EndPack (C : CylFrame X R) (p : FloerEnd X.target)
    (J : AlmostComplexStructure X.target.I X.target.M) (s δ : ℝ) : Type 1 where
  frame : p.Frame J (2 * C.d)
  frame_eq : ∀ (t : ℝ) v, (frame.frame t v : X.target.E) = efr C (pt t s) v
  S : ℝ → EuclideanSpace ℝ (Fin (2 * C.d)) →L[ℝ] EuclideanSpace ℝ (Fin (2 * C.d))
  hS : ContDiff ℝ ∞ S
  hSp : Function.Periodic S 1
  variational : ∀ (a : X.target.M) (t : ℝ), p.loop (t : FloerTime) ∈ (extChartAt X.target.I a).source →
    ∀ v, HasDerivAt (fun r : ℝ => toC X a (p.loop (r : FloerTime)) (efr C (pt r s) v))
      (fderiv ℝ (fieldCoord X.target.σ (fun t x => p.H x (t : FloerTime)) a t)
          (extChartAt X.target.I a (p.loop (t : FloerTime)))
          (toC X a (p.loop (t : FloerTime)) (efr C (pt t s) v)) -
        toC X a (p.loop (t : FloerTime)) (efr C (pt t s) (S t v))) t
  A : OrbitOperator (EuclideanSpace ℝ (Fin (2 * C.d)))
  gap : ℝ
  isAsymptotic : frame.isAsymptoticOperator A
  selfAdjoint : OrbitSelfAdjoint A
  nonDegenerate : frame.nonDegenerate
  isGap : isEndGap (orbitH1 (EuclideanSpace ℝ (Fin (2 * C.d)))) A gap
  lt_gap : δ < gap
  limit : IsLimitAsymptoticOperator (endLimit C.d S hS hSp) A

set_option maxHeartbeats 1600000 in
theorem exists_endPack [Nontrivial X.target.E] (C : CylFrame X R) (p : FloerEnd X.target)
    (J : AlmostComplexStructure X.target.I X.target.M) (hJ : X.target.σ.IsCompatibleWith J)
    (s δ : ℝ) (hsJ : X.path.J s = J) (hl : ∀ t : ℝ, X.liftMap (pt t s) = p.loop (t : FloerTime))
    (hav : p.avoids J δ) : Nonempty (EndPack C p J s δ) := by
  haveI : X.target.I.Boundaryless := ⟨X.target.boundaryless⟩
  haveI := X.target.σ.manifold
  haveI := X.target.σ.finite
  haveI : SecondCountableTopology X.target.M := by
    haveI : ProperSpace X.target.E := FiniteDimensional.proper ℝ X.target.E
    haveI : SecondCountableTopology X.target.B := X.target.I.secondCountableTopology
    exact ChartedSpace.secondCountable_of_sigmaCompact X.target.B X.target.M
  obtain ⟨G⟩ := exists_germ X.target p
  obtain ⟨Fr0, hFr⟩ := exists_frame X.target p J hJ G
  have hsrcC : ∀ (a : X.target.M) (t : ℝ), p.loop (t : FloerTime) ∈
      (extChartAt X.target.I a).source → ∀ v, ContDiffAt ℝ ∞
        (fun r : ℝ => toC X a (p.loop (r : FloerTime)) (efr C (pt r s) v)) t := by
    intro a t ht v
    have h := efr_smooth C a v (pt t s) (by rw [hl]; exact ht)
    have h' := h.comp t (contDiff_pt (contDiff_id) (contDiff_const (c := s))).contDiffAt
    refine h'.congr_of_eventuallyEq (Eventually.of_forall fun r : ℝ => ?_)
    show _ = toC X a (X.liftMap (pt r s)) (efr C (pt r s) v)
    rw [hl]
  have hkey : ∀ a b : X.target.M, a = b → ∀ u z : X.target.E,
      X.target.σ.omega a u (J.endo a z) = X.target.σ.omega b u (J.endo b z) := by
    rintro a _ rfl u z
    rfl
  have hkeyJ : ∀ a b : X.target.M, a = b → ∀ z : X.target.E,
      (J.endo a z : X.target.E) = (J.endo b z : X.target.E) := by
    rintro a _ rfl z
    rfl
  have hcplx : ∀ (t : ℝ) v, (J.endo (p.loop (t : FloerTime)) (efr C (pt t s) v) : X.target.E) =
      efr C (pt t s) (eucMulVec (Jm C.d) v) := by
    intro t v
    have h := efr_cplx C (pt t s) v
    rw [pt_one, hsJ] at h
    exact (hkeyJ _ _ (hl t) _).symm.trans h
  have hmk : ∀ (a b : X.target.M) (v w : X.target.E), a = b → v = w →
      (⟨a, v⟩ : TangentBundle X.target.I X.target.M) = ⟨b, w⟩ := by
    rintro a _ v _ rfl rfl
    rfl
  obtain ⟨Fr, hframe, hflow⟩ : ∃ Fr : p.Frame J (2 * C.d),
      (∀ (t : ℝ) v, (Fr.frame t v : X.target.E) = efr C (pt t s) v) ∧ Fr.flow = G.flow := by
    refine ⟨{
      compatible := Fr0.compatible
      hSmooth := Fr0.hSmooth
      hPeriodic := Fr0.hPeriodic
      periodic := Fr0.periodic
      frame := fun t => efr C (pt t s)
      framePeriodic := ?_
      frameSmooth := ?_
      metric := ?_
      flow := Fr0.flow
      region := Fr0.region
      opened := Fr0.opened
      along := Fr0.along
      smooth := Fr0.smooth
      start := Fr0.start
      trajectory := Fr0.trajectory
      ode := Fr0.ode
      segment := Fr0.segment }, fun _ _ => rfl, hFr⟩
    · intro t v
      refine hmk _ _ _ _ (Fr0.periodic t) ?_
      show efr C (pt (t + 1) s) v = efr C (pt t s) v
      rw [pt_add_one, efr_periodic]
    · intro v t0
      rw [Bundle.contMDiffAt_totalSpace]
      refine ⟨p.smooth t0, ?_⟩
      refine contMDiffAt_iff_contDiffAt.2 ?_
      refine (hsrcC (p.loop (t0 : FloerTime)) t0 (mem_extChartAt_source _) v).congr_of_eventuallyEq ?_
      have hev : ∀ᶠ r : ℝ in 𝓝 t0, p.loop (r : ImplicitAtlas.Full.AN.FloerTime) ∈
          (extChartAt X.target.I (p.loop (t0 : ImplicitAtlas.Full.AN.FloerTime))).source :=
        (p.smooth t0).continuousAt.preimage_mem_nhds
          ((isOpen_extChartAt_source _).mem_nhds (mem_extChartAt_source _))
      filter_upwards [hev] with r hr
      exact ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral.triv_snd
        X.target.I _ hr _
    · intro t v w
      have h := efr_unitary C (pt t s) v w
      have hc := efr_cplx C (pt t s) w
      rw [pt_one, hsJ] at hc
      rw [← hc] at h
      rw [← h]
      exact hkey _ _ (hl t) _ _
  -- the transport of the new frame
  have hper : ∀ (t : ℝ) (v), (Fr.frame (t + 1) v : X.target.E) = Fr.frame t v := by
    intro t v
    rw [hframe, hframe, pt_add_one, efr_periodic]
  have hpers : ∀ (t : ℝ) (w : X.target.E),
      (Fr.frame (t + 1)).symm w = (Fr.frame t).symm w := by
    intro t w
    apply (Fr.frame (t + 1)).injective
    refine ((Fr.frame (t + 1)).apply_symm_apply w).trans ?_
    exact ((hper t _).trans ((Fr.frame t).apply_symm_apply w)).symm
  set x0 := p.loop 0 with hx0
  have hmd : ∀ t, MDifferentiableAt X.target.I X.target.I (G.flow t) x0 := fun t =>
    (ContMDiffAt.comp (f := fun x => (t, x)) x0 (G.smooth.contMDiffAt (G.opened.mem_nhds (G.along t)))
      (contMDiffAt_const.prod_mk contMDiffAt_id)).mdifferentiableAt (by exact_mod_cast le_top)
  have hf1 : G.flow 1 x0 = x0 := by
    have h : p.loop ((1 : ℝ) : FloerTime) = x0 := by
      have h := AddCircle.coe_add_period (p := (1 : ℝ)) 0
      rw [zero_add] at h
      rw [h]
      rfl
    exact (G.trajectory 1).trans h
  have hpoint : ∀ (t : ℝ) (y : X.target.M), y = x0 → ∀ w : X.target.E,
      (mfderiv X.target.I X.target.I (G.flow t) y w : X.target.E) =
        mfderiv X.target.I X.target.I (G.flow t) x0 w := by
    rintro t y rfl w
    rfl
  have hPadd : ∀ (t : ℝ) (w : X.target.E),
      (mfderiv X.target.I X.target.I (G.flow (t + 1)) x0 w : X.target.E) =
        mfderiv X.target.I X.target.I (G.flow t) x0
          (mfderiv X.target.I X.target.I (G.flow 1) x0 w : X.target.E) := by
    intro t w
    have h0 : G.flow (t + 1) =ᶠ[𝓝 x0] fun x => G.flow t (G.flow 1 x) := G.period t
    have h1 := h0.mfderiv_eq (I := X.target.I) (I' := X.target.I)
    have h2 : MDifferentiableAt X.target.I X.target.I (G.flow t) (G.flow 1 x0) := by
      rw [hf1]; exact hmd t
    have h3 := mfderiv_comp x0 h2 (hmd 1)
    have h4 := DFunLike.congr_fun (h1.trans h3) w
    exact h4.trans (hpoint t _ hf1 _)
  have htr : ∀ (t : ℝ) v, Fr.transport t v = (Fr.frame t).symm
      (mfderiv X.target.I X.target.I (G.flow t) x0 (Fr.frame 0 v) : X.target.E) := by
    intro t v
    unfold OrbitFrame.transport
    rw [hflow]
    rfl
  have hframeP : ∀ (t : ℝ) v, (Fr.frame t (Fr.transport t v) : X.target.E) =
      (mfderiv X.target.I X.target.I (G.flow t) x0 (Fr.frame 0 v) : X.target.E) := by
    intro t v
    rw [htr]
    exact (Fr.frame t).apply_symm_apply _
  have h10 : ∀ v, (Fr.frame 1 v : X.target.E) = Fr.frame 0 v := by
    intro v
    have h := hper 0 v
    rwa [zero_add] at h
  have hTadd : ∀ t v, Fr.transport (t + 1) v = Fr.transport t (Fr.transport 1 v) := by
    intro t v
    have h1 : (mfderiv X.target.I X.target.I (G.flow 1) x0 (Fr.frame 0 v) : X.target.E) =
        Fr.frame 0 (Fr.transport 1 v) :=
      (hframeP 1 v).symm.trans (h10 _)
    rw [htr, htr t, hPadd, h1]
    exact hpers t _
  have hTs : ContDiff ℝ ∞ Fr.transport :=
    (geometryCoefficients X.target.I X.target.boundaryless Fr
      (transportBijective X.target.I X.target.boundaryless Fr)).1
  have hb := transportBijective X.target.I X.target.boundaryless Fr
  have hPe : ∀ t, ∃ Pe : EuclideanSpace ℝ (Fin (2 * C.d)) ≃L[ℝ] EuclideanSpace ℝ (Fin (2 * C.d)),
      (Pe : EuclideanSpace ℝ (Fin (2 * C.d)) →L[ℝ] EuclideanSpace ℝ (Fin (2 * C.d))) =
        Fr.transport t := by
    intro t
    refine ⟨(LinearEquiv.ofBijective (Fr.transport t).toLinearMap (hb t)).toContinuousLinearEquiv, ?_⟩
    exact ContinuousLinearMap.ext fun v => rfl
  have hPi : ∀ t x, Fr.transport t ((Fr.transport t).inverse x) = x := by
    intro t x
    obtain ⟨Pe, hP⟩ := hPe t
    rw [← hP, ContinuousLinearMap.inverse_equiv]
    exact Pe.apply_symm_apply x
  have hiP : ∀ t x, (Fr.transport t).inverse (Fr.transport t x) = x := by
    intro t x
    obtain ⟨Pe, hP⟩ := hPe t
    rw [← hP, ContinuousLinearMap.inverse_equiv]
    exact Pe.symm_apply_apply x
  set S : ℝ → EuclideanSpace ℝ (Fin (2 * C.d)) →L[ℝ] EuclideanSpace ℝ (Fin (2 * C.d)) :=
    fun t => (deriv Fr.transport t).comp (Fr.transport t).inverse with hSdef
  have hTd : ContDiff ℝ ∞ (deriv Fr.transport) := (contDiff_infty_iff_deriv.1 hTs).2
  have hS : ContDiff ℝ ∞ S := by
    refine contDiff_iff_contDiffAt.2 fun t0 => ?_
    have hinv : ContDiffAt ℝ ∞ (fun t => (Fr.transport t).inverse) t0 := by
      obtain ⟨Pe, hP⟩ := hPe t0
      have h : ContDiffAt ℝ ∞ (ContinuousLinearMap.inverse (R := ℝ)
          (M := EuclideanSpace ℝ (Fin (2 * C.d))) (M₂ := EuclideanSpace ℝ (Fin (2 * C.d))))
          (Fr.transport t0) := by
        rw [← hP]
        exact contDiffAt_map_inverse Pe
      exact h.comp t0 hTs.contDiffAt
    exact hTd.contDiffAt.clm_comp hinv
  have hSp : Function.Periodic S 1 := by
    intro t
    have hd : deriv Fr.transport (t + 1) = (deriv Fr.transport t).comp (Fr.transport 1) := by
      rw [← deriv_comp_add_const Fr.transport 1 t]
      have e : (fun r => Fr.transport (r + 1)) =
          fun r => (Fr.transport r).comp (Fr.transport 1) :=
        funext fun r => ContinuousLinearMap.ext fun v => hTadd r v
      rw [e]
      have h := ((hTs.differentiable (by exact_mod_cast le_top) t).hasDerivAt).clm_comp
        (hasDerivAt_const t (Fr.transport 1))
      rw [ContinuousLinearMap.comp_zero, add_zero] at h
      exact h.deriv
    refine ContinuousLinearMap.ext fun x => ?_
    show deriv Fr.transport (t + 1) ((Fr.transport (t + 1)).inverse x) =
      deriv Fr.transport t ((Fr.transport t).inverse x)
    have h1 : Fr.transport 1 ((Fr.transport (t + 1)).inverse x) = (Fr.transport t).inverse x := by
      have h := hPi (t + 1) x
      rw [hTadd] at h
      have h' := congrArg (Fr.transport t).inverse h
      rwa [hiP] at h'
    rw [hd, ContinuousLinearMap.comp_apply, h1]
  have hvar : ∀ (a : X.target.M) (t : ℝ), p.loop (t : FloerTime) ∈ (extChartAt X.target.I a).source →
      ∀ v, HasDerivAt (fun r : ℝ => toC X a (p.loop (r : FloerTime)) (efr C (pt r s) v))
        (fderiv ℝ (fieldCoord X.target.σ (fun t x => p.H x (t : FloerTime)) a t)
            (extChartAt X.target.I a (p.loop (t : FloerTime)))
            (toC X a (p.loop (t : FloerTime)) (efr C (pt t s) v)) -
          toC X a (p.loop (t : FloerTime)) (efr C (pt t s) (S t v))) t := by
    intro a t ht v
    set Φ : ℝ → EuclideanSpace ℝ (Fin (2 * C.d)) →L[ℝ] X.target.E := fun r : ℝ =>
      (toC X a (p.loop (r : FloerTime))).comp
        ((efr C (pt r s) : EuclideanSpace ℝ (Fin (2 * C.d)) →L[ℝ] X.target.E)) with hΦdef
    have hΦ : ContDiffAt ℝ ∞ Φ t :=
      contDiffAt_clm_of_apply Φ t fun w => hsrcC a t ht w
    have hΦd := (hΦ.differentiableAt (by exact_mod_cast le_top)).hasDerivAt
    set u := (Fr.transport t).inverse v with hu
    have h1 := ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Presentation.variational
      Fr a t ht (Fr.frame 0 u : X.target.E)
    have e : ∀ r : ℝ, (mfderiv X.target.I 𝓘(ℝ, X.target.E) (extChartAt X.target.I a)
          (p.loop (r : FloerTime))
          (mfderiv X.target.I X.target.I (Fr.flow r) (p.loop ((0 : ℝ) : FloerTime))
            (Fr.frame 0 u : X.target.E) : X.target.E) : X.target.E) = Φ r (Fr.transport r u) := by
      intro r
      show _ = toC X a (p.loop (r : FloerTime)) (efr C (pt r s) (Fr.transport r u))
      rw [← hframe, hframeP, hflow]
      rfl
    have h1' := h1.congr_of_eventuallyEq (Eventually.of_forall fun r : ℝ => (e r).symm)
    have h2 := hΦd.clm_apply
      (((hTs.differentiable (by exact_mod_cast le_top) t).hasDerivAt).clm_apply
        (hasDerivAt_const t u))
    have h3 := h1'.unique h2
    rw [e t] at h3
    have hPu : Fr.transport t u = v := hPi t v
    have hSv : S t v = deriv Fr.transport t u := rfl
    rw [hPu, map_zero, add_zero, ← hSv] at h3
    have h4 := hΦd.clm_apply (hasDerivAt_const t v)
    rw [map_zero, add_zero] at h4
    have e4 : deriv Φ t v =
        fderiv ℝ (fieldCoord X.target.σ (fun t x => p.H x (t : FloerTime)) a t)
            (extChartAt X.target.I a (p.loop (t : FloerTime))) (Φ t v) - Φ t (S t v) :=
      eq_sub_of_add_eq h3.symm
    rw [e4] at h4
    exact h4
  have hnd : Fr.nonDegenerate := by
    intro v hv
    have h2 : (Fr.frame 1 (Fr.transport 1 v) : X.target.E) = Fr.frame 1 v := by rw [hv]
    have h3 : (mfderiv X.target.I X.target.I (G.flow 1) x0 (Fr.frame 0 v) : X.target.E) =
        Fr.frame 0 v :=
      (hframeP 1 v).symm.trans (h2.trans (h10 v))
    have h4 := G.nondeg (Fr.frame 0 v) h3
    exact (Fr.frame 0).injective (h4.trans (map_zero (Fr.frame 0)).symm)
  obtain ⟨-, A, hA, hsa, hgap⟩ := spectralClaim X.target.I X.target.boundaryless Fr hb
  haveI : Nontrivial (EuclideanSpace ℝ (Fin (2 * C.d))) := (efr C 0).toEquiv.nontrivial
  obtain ⟨gap, hg, -⟩ := hgap inferInstance hnd
  have hlt : δ < gap := by
    obtain ⟨a, ⟨u, hu, ha⟩, hab⟩ := hg.2.1
    have h := hav (2 * C.d) Fr u a hu ((hA.2 u _).2 ha)
    exact hab ▸ h
  have hlim : IsLimitAsymptoticOperator (endLimit C.d S hS hSp) A := by
    intro u z
    rw [← hA.2 u z]
    refine exists_congr fun w => and_congr_right fun _ => Filter.eventually_congr
      (Eventually.of_forall fun t => ?_)
    have hcx : ∀ x, Fr.complex t x = eucMulVec (Jm C.d) x := by
      intro x
      unfold OrbitFrame.complex
      apply (Fr.frame t).injective
      refine ((Fr.frame t).apply_symm_apply _).trans ?_
      show (J.endo (p.loop (t : FloerTime)) (Fr.frame t x) : X.target.E) =
        Fr.frame t (eucMulVec (Jm C.d) x)
      rw [hframe, hframe, hcplx]
    have hdv : ∀ v, deriv (fun r => Fr.transport r v) t = S t (Fr.transport t v) := by
      intro v
      have h := ((hTs.differentiable (by exact_mod_cast le_top) t).hasDerivAt).clm_apply
        (hasDerivAt_const t v)
      rw [map_zero, add_zero] at h
      rw [h.deriv]
      show _ = deriv Fr.transport t ((Fr.transport t).inverse (Fr.transport t v))
      rw [hiP]
    have hinv : ((endLimit C.d S hS hSp).a₁ t)⁻¹ = (2 : ℝ) • 1 := by
      refine Matrix.inv_eq_right_inv ?_
      show ((1 / 2 : ℝ) • (1 : Matrix (Fin (2 * C.d)) (Fin (2 * C.d)) ℝ)) * ((2 : ℝ) • 1) = 1
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
      norm_num
    have hrhs : ∀ x y : EuclideanSpace ℝ (Fin (2 * C.d)),
        eucMulVec ((endLimit C.d S hS hSp).a₁ t)⁻¹
          (eucMulVec ((endLimit C.d S hS hSp).a₀ t) x +
            eucMulVec ((endLimit C.d S hS hSp).b t) y) =
          eucMulVec (Jm C.d) (x - S t y) := by
      intro x y
      rw [hinv]
      show eucMulVec ((2 : ℝ) • 1) (eucMulVec ((1 / 2 : ℝ) • Jm C.d) x +
        eucMulVec ((-(1 / 2) : ℝ) • (Jm C.d * matOf (S t))) y) = _
      rw [emv_smul, emv_one, emv_smul, emv_smul, emv_mul, emv_matOf, emv_sub]
      module
    rw [hrhs]
    constructor
    · rintro ⟨v, hv, hz⟩
      rw [hz, hcx, hdv, hv]
    · intro hz
      refine ⟨(Fr.transport t).inverse (u.val t), hPi t _, ?_⟩
      rw [hz, hcx, hdv, hPi]
  exact ⟨{ frame := Fr, frame_eq := hframe, S := S, hS := hS, hSp := hSp, variational := hvar,
           A := A, gap := gap, isAsymptotic := hA, selfAdjoint := hsa, nonDegenerate := hnd,
           isGap := hg, lt_gap := hlt, limit := hlim }⟩

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Presentation
end
