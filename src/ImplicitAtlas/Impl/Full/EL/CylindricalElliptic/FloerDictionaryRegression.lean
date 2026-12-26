import Mathlib
import ImplicitAtlas.Specs.Full.EL.FloerDerivative
import ImplicitAtlas.Impl.Full.EL.CylindricalElliptic.PuncturedCoreRegression

/-!
# Regressions for the Floer / EL04 dictionary (cards `FIX_ELL_CYL_FLOER_DICTIONARY`
and `FIX_EL_FLOER_DICTIONARY_LIFT_FRAME`)

Pardon, arXiv:1309.2370v6, C.1.6, C.4 (pp. 172–174), B.4.3–(B.4.7).  The dictionary
`FloerEL04Dictionary` presents a Floer cylinder by a `CylindricalEllipticData` `D`.  The
obstructions of the old version are repaired in the specification; this file records them
honestly.

* `FloerEL04Dictionary` now records lifts of the punctured core charts only **modulo the period**
  `ℤ • planeDir 0`, with a well-defined local branch derivative `liftDeriv` (replacing the
  contradictory global single-valued `ContDiffOn ℝ ∞ (lift a)` on a full-period collar).
  `smoothLiftModPeriod_id` records that the new contract is non-empty.  The old contradiction
  `dictionary_false` of `TERMINAL-3-refutation` is no longer reproducible, since it used the
  old global smoothness field.
* `FloerRelativeFrame.frame_rel` now compares through the derivative of the tube logarithm at the
  actual point `(X.liftMap y)` (not in the model space at the orbit point).
  `referenceFrame_nonempty` constructs a genuine relative frame for every tube and every
  period-invariant strip contained in the tube image: `frame y = (mfderiv (A.log (y 0))
  (X.liftMap y))⁻¹` and `toTube = ofTube = id`.  The key analytic input is
  `log_mfderiv_bijective`, which identifies the log derivative with the inverse of the exp
  derivative (`exp_log`, `log_exp`, smoothness of the tube chart).
* The remaining structural regressions below are unchanged.

## 1. Lean regressions (shape of the definitions)

* `HasUniformJetBound`: constants satisfy it and it is monotone in the set and in the order
  (`hasUniformJetBound_const`, `hasUniformJetBound_mono_set`, `hasUniformJetBound_mono_order`).
* The reference frame `referenceFrame_nonempty`: for every tube `A` of an orbit, every order, and
  every period-invariant strip whose points map into the tube image, the tube-logarithm frames
  give a `FloerRelativeFrame` for the corrected `frame_rel`.
* `FloerEL04Dictionary.lift_mem_strip_iff_collarSurf`: for an admissible `D`, the lifted
  punctured core meets an end strip exactly over the collar annulus (the converse direction of
  `collar_exact` follows from `collar_lift`, `lift_compat` and the collar gluing of `D`).
* `FloerEL04Dictionary.collar_tgtCorr`: on a collar the core expression of a periodic form is
  `endData.tgtFrame` applied to its end expression, so `TgtCorr` is compatible with the collar
  condition of `tgtSections` (card `FIX_EL_FLOER_TGT_COLLAR`: the core expressions are read on
  `∂₀` of the cylinder, not on the image of `∂₀` of the chart).
* `excised_ball_positive_measure`, `zero_not_mem_puncturedTarget_puncturedTorusData`: in the
  1-punctured torus the excised disc is a positive-measure subset of the chart target which is
  *not* in the punctured target: the old `SrcCorr`/`TgtCorr` (tested on the whole chart target)
  demanded a correspondence on the cut-out disc, where the expressions of `D` are unconstrained.
* `twoEnd_strips_not_disjoint`, `not_nonempty_dictionary_twoEndPuncturedTorusData`: the
  2-punctured torus with two positive ends carries no dictionary (no negative end; its two strips
  coincide): the `negative_end` and `disjoint_strips` fields exclude it.

## 2. The mathematical counterexample excluded by `HasUniformJetBound`

A free smooth frame may be multiplied by `exp(s²)` on the far end (`not_hasUniformJetBound_expSq`:
smooth, periodic, invertible, but without bounded jets of any order; the multiplier is exactly the
change of coordinates `toTube` of such a frame, so `bound_toTube` excludes it).
For a smooth periodic bump `β` (equal to `1` on `[-1/2, 1/2]`, vanishing off `[-1, 1]`, values in
`[0, 1]`), the sections `ξₙ(s) = e^{-δ n} β(s - n)` have Floer weighted energy bounded below
(`exp (-δ)`, order `0`, one period: `oldCounterexample_floerEnergy_lower`) while their
`D`-coordinates `ρₙ(s) = e^{-s²} ξₙ(s)` in the `exp(s²)`-frame have norm
`≤ 2 e^{-2δ n - 2 (n - 1)²} → 0` (`oldCounterexample_dNorm_upper`,
`oldCounterexample_dNorm_tendsto_zero`): no linear homeomorphism identifies the two spaces.  The
frame bound of the dictionary is exactly the condition excluding this.
-/

noncomputable section
namespace ImplicitAtlas.Full.EL

open MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff Manifold

/-! ### 1. Bounded jets -/

section Jets

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem iteratedFDeriv_const_succ_gen : ∀ (n : ℕ) (W : Type _) [NormedAddCommGroup W]
    [NormedSpace ℝ W] (c : W) (y : PlaneCoord),
    iteratedFDeriv ℝ (n + 1) (fun _ : PlaneCoord => c) y = 0 := by
  intro n
  induction n with
  | zero =>
    intro W _ _ c y
    have h1 : fderiv ℝ (fun _ : PlaneCoord => c) y = 0 := (hasFDerivAt_const (𝕜 := ℝ) c y).fderiv
    have hf : (fun y => fderiv ℝ (fun _ : PlaneCoord => c) y) =
        fun _ : PlaneCoord => (0 : PlaneCoord →L[ℝ] W) := by
      funext z
      exact (hasFDerivAt_const (𝕜 := ℝ) c z).fderiv
    rw [show (1 : ℕ) = 0 + 1 from rfl, iteratedFDeriv_succ_eq_comp_right, hf, Function.comp_apply]
    have h0 : iteratedFDeriv ℝ 0 (fun _ : PlaneCoord => (0 : PlaneCoord →L[ℝ] W)) y = 0 := by
      have hn : ‖iteratedFDeriv ℝ 0 (fun _ : PlaneCoord => (0 : PlaneCoord →L[ℝ] W)) y‖ = 0 := by
        simp
      exact norm_le_zero_iff.mp (le_of_eq hn)
    rw [h0]
    exact (continuousMultilinearCurryRightEquiv' ℝ 0 PlaneCoord W).symm.map_zero
  | succ m ih =>
    intro W _ _ c y
    rw [iteratedFDeriv_succ_eq_comp_right]
    have hf : (fun y => fderiv ℝ (fun _ : PlaneCoord => c) y) =
        fun _ : PlaneCoord => (0 : PlaneCoord →L[ℝ] W) := by
      funext z
      exact (hasFDerivAt_const (𝕜 := ℝ) c z).fderiv
    rw [hf, Function.comp_apply, @ih (PlaneCoord →L[ℝ] W) _ _ 0 y]
    exact (continuousMultilinearCurryRightEquiv' ℝ (m + 1) PlaneCoord W).symm.map_zero

private theorem sq_mono_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : a ^ 2 ≤ b ^ 2 := by
  have h := mul_nonneg (sub_nonneg.mpr hab) (add_nonneg ha (sub_nonneg.mpr hab))
  nlinarith

/-- A constant coefficient has bounded jets of every order. -/
theorem hasUniformJetBound_const (k : ℕ) (U : Set PlaneCoord) (c : V) :
    HasUniformJetBound k U (fun _ : PlaneCoord => c) := by
  refine ⟨max ‖c‖ 0, fun y _ n hn => ?_⟩
  cases n with
  | zero => simpa using le_max_left ‖c‖ 0
  | succ m => rw [iteratedFDeriv_const_succ_gen m V c y]; simp

/-- The bound only gets weaker on subsets. -/
theorem hasUniformJetBound_mono_set {k : ℕ} {U U' : Set PlaneCoord} (hU : U' ⊆ U)
    {f : PlaneCoord → V} (h : HasUniformJetBound k U f) : HasUniformJetBound k U' f :=
  ⟨h.choose, fun y hy => h.choose_spec y (hU hy)⟩

/-- The bound only gets weaker for smaller orders. -/
theorem hasUniformJetBound_mono_order {k k' : ℕ} (hk : k' ≤ k) {U : Set PlaneCoord}
    {f : PlaneCoord → V} (h : HasUniformJetBound k U f) : HasUniformJetBound k' U f :=
  ⟨h.choose, fun y hy n hn => h.choose_spec y hy n (hn.trans hk)⟩

/-- The multiplier `exp(s²)` of the far end: smooth and periodic, but no derivative bound of any
order holds on any set that reaches arbitrarily far out. -/
theorem not_hasUniformJetBound_expSq {k : ℕ} {U : Set PlaneCoord}
    (hU : ∀ s : ℝ, ∃ y ∈ U, y 1 = s) :
    ¬ HasUniformJetBound k U (fun y : PlaneCoord => (Real.exp ((y 1) ^ 2) : ℝ)) := by
  rintro ⟨C, hC⟩
  obtain ⟨y, hyU, hy⟩ := hU (Real.sqrt (|C| + 2))
  have h0 := hC y hyU 0 (Nat.zero_le _)
  have h0' : |Real.exp ((y 1) ^ 2)| ≤ C := by simpa using h0
  rw [hy, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ |C| + 2),
    abs_of_nonneg (Real.exp_pos _).le] at h0'
  have := Real.add_one_le_exp (|C| + 2)
  linarith [le_abs_self C]

end Jets

/-! ### 2. The reference frame relative to a tube -/

section Reference

open ImplicitAtlas.Full.AN

set_option maxHeartbeats 800000 in
/-- The derivative of the tube logarithm at a point of the tube image is bijective, with inverse
the derivative of the tube exponential. This is the chain rule for the two inverse diffeomorphisms
of the tube chart (`exp_log`, `log_exp`, `smoothExp`, `smoothLog`). -/
theorem log_mfderiv_bijective {T : FloerTarget} {p : FloerEnd T} (A : FloerTube p)
    (t : ℝ) {x : T.M} (hx : x ∈ A.image (t : FloerTime)) :
    Function.Bijective (mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (t : FloerTime)) x) := by
  haveI : CompleteSpace T.E := (T.σ.finite).complete
  let expJ : ℝ × (Fin A.n → ℝ) → T.M := fun z => A.exp (z.1 : FloerTime) z.2
  have hlogC : ContMDiffAt (𝓘(ℝ, ℝ).prod T.I) 𝓘(ℝ, Fin A.n → ℝ) ∞
      (fun z : ℝ × T.M => A.log (z.1 : FloerTime) z.2) (t, x) := by
    apply A.smoothLog.contMDiffAt
    exact A.openImage.mem_nhds hx
  have hlogT_md : MDifferentiableAt T.I 𝓘(ℝ, Fin A.n → ℝ)
      (fun y => A.log (t : FloerTime) y) x := by
    have hpair : ContMDiffAt T.I (𝓘(ℝ, ℝ).prod T.I) ∞
        (fun y : T.M => (t, y)) x :=
      ContMDiffAt.prod_mk (contMDiffAt_const (c := t)) contMDiffAt_id
    have hcomp := ContMDiffAt.comp x hlogC hpair
    exact hcomp.mdifferentiableAt (by simp)
  have hlogx_dom : A.log (t : FloerTime) x ∈ A.dom (t : FloerTime) :=
    (A.exp_log (t : FloerTime) x hx).1
  have hexpC : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin A.n → ℝ)) T.I ∞ expJ
      (t, A.log (t : FloerTime) x) := by
    apply A.smoothExp.contMDiffAt
    exact A.openDom.mem_nhds hlogx_dom
  have hexpT_md : MDifferentiableAt 𝓘(ℝ, Fin A.n → ℝ) T.I
      (fun v => A.exp (t : FloerTime) v) (A.log (t : FloerTime) x) := by
    have hpair : ContMDiffAt 𝓘(ℝ, Fin A.n → ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin A.n → ℝ)) ∞
        (fun v : Fin A.n → ℝ => (t, v)) (A.log (t : FloerTime) x) :=
      ContMDiffAt.prod_mk (contMDiffAt_const (c := t)) contMDiffAt_id
    have hcomp := ContMDiffAt.comp (A.log (t : FloerTime) x) hexpC hpair
    exact hcomp.mdifferentiableAt (by simp)
  set dlog := mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (fun y => A.log (t : FloerTime) y) x
  set dexp := mfderiv 𝓘(ℝ, Fin A.n → ℝ) T.I (fun v => A.exp (t : FloerTime) v)
    (A.log (t : FloerTime) x)
  have himgOpen : IsOpen {y : T.M | y ∈ A.image (t : FloerTime)} :=
    A.openImage.preimage (Continuous.prod_mk continuous_const continuous_id)
  have hdomOpen : IsOpen {v : Fin A.n → ℝ | v ∈ A.dom (t : FloerTime)} :=
    A.openDom.preimage (Continuous.prod_mk continuous_const continuous_id)
  have hcomp1 : (fun y => A.exp (t : FloerTime) (A.log (t : FloerTime) y)) =ᶠ[𝓝 x] id := by
    filter_upwards [himgOpen.mem_nhds hx] with y hy
    exact (A.exp_log (t : FloerTime) y hy).2
  have hmf1 : mfderiv T.I T.I (fun y => A.exp (t : FloerTime) (A.log (t : FloerTime) y)) x =
      dexp.comp dlog := by
    exact mfderiv_comp x hexpT_md hlogT_md
  have hmf1' : mfderiv T.I T.I (fun y => A.exp (t : FloerTime) (A.log (t : FloerTime) y)) x =
      mfderiv T.I T.I (id : T.M → T.M) x := hcomp1.mfderiv_eq
  have hleft : dexp.comp dlog = ContinuousLinearMap.id ℝ T.E := by
    rw [← hmf1, hmf1', mfderiv_id]
    rfl
  have hcomp2 : (fun v => A.log (t : FloerTime) (A.exp (t : FloerTime) v)) =ᶠ[𝓝 (A.log (t : FloerTime) x)] id := by
    filter_upwards [hdomOpen.mem_nhds hlogx_dom] with v hv
    exact (A.log_exp (t : FloerTime) v hv).2
  have hlogT_md' : MDifferentiableAt T.I 𝓘(ℝ, Fin A.n → ℝ)
      (fun y => A.log (t : FloerTime) y) (A.exp (t : FloerTime) (A.log (t : FloerTime) x)) := by
    rw [(A.exp_log (t : FloerTime) x hx).2]
    exact hlogT_md
  have hmf2 : mfderiv 𝓘(ℝ, Fin A.n → ℝ) 𝓘(ℝ, Fin A.n → ℝ)
        (fun v => A.log (t : FloerTime) (A.exp (t : FloerTime) v))
        (A.log (t : FloerTime) x) = dlog.comp dexp := by
    rw [show mfderiv 𝓘(ℝ, Fin A.n → ℝ) 𝓘(ℝ, Fin A.n → ℝ)
        (fun v => A.log (t : FloerTime) (A.exp (t : FloerTime) v))
        (A.log (t : FloerTime) x) =
      (mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (fun y => A.log (t : FloerTime) y)
        (A.exp (t : FloerTime) (A.log (t : FloerTime) x))).comp
        (mfderiv 𝓘(ℝ, Fin A.n → ℝ) T.I (fun v => A.exp (t : FloerTime) v)
          (A.log (t : FloerTime) x)) from
        mfderiv_comp (A.log (t : FloerTime) x) hlogT_md' hexpT_md]
    rw [(A.exp_log (t : FloerTime) x hx).2]
  have hmf2' : mfderiv 𝓘(ℝ, Fin A.n → ℝ) 𝓘(ℝ, Fin A.n → ℝ)
        (fun v => A.log (t : FloerTime) (A.exp (t : FloerTime) v))
        (A.log (t : FloerTime) x) =
      mfderiv 𝓘(ℝ, Fin A.n → ℝ) 𝓘(ℝ, Fin A.n → ℝ) id (A.log (t : FloerTime) x) := hcomp2.mfderiv_eq
  have hright : dlog.comp dexp = ContinuousLinearMap.id ℝ (Fin A.n → ℝ) := by
    rw [← hmf2, hmf2', mfderiv_id]
    rfl
  refine Function.bijective_iff_has_inverse.mpr ⟨dexp, ?_, ?_⟩
  · intro v
    have := congrArg (fun f => f v) hleft
    simpa using this
  · intro v
    have := congrArg (fun f => f v) hright
    simpa using this

set_option maxHeartbeats 800000 in
/-- `X.liftMap` is invariant under the period shift `y ↦ y + planeDir 0` (time is the
period-one circle `FloerTime`). -/
theorem liftMap_add_period (X : FloerCylinderInput) (y : PlaneCoord) :
    X.liftMap (y + planeDir 0) = X.liftMap y := by
  simp only [FloerCylinderInput.liftMap, FloerCylinderMap.outward, if_true]
  have h0 : (y + planeDir 0) 0 = y 0 + 1 := by simp [planeDir]
  have h1 : (y + planeDir 0) 1 = y 1 := by simp [planeDir]
  rw [h0, h1]
  congr 1
  have hper : ((y 0 + (1 : ℝ) : ℝ) : FloerTime) = (y 0 : FloerTime) := by
    rw [AddCircle.coe_add, AddCircle.coe_period, add_zero]
  rw [hper]

private theorem ofBijective_symm_apply_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : E →L[ℝ] F) (h1 : LinearMap.ker (f : E →ₗ[ℝ] F) = ⊥)
    (h2 : LinearMap.range (f : E →ₗ[ℝ] F) = ⊤) (v : F) :
    f ((ContinuousLinearEquiv.ofBijective f h1 h2).symm v) = v :=
  ContinuousLinearEquiv.ofBijective_apply_symm_apply f h1 h2 v

set_option maxHeartbeats 800000 in
/-- **Positive regression (reference frame relative to a tube, via the tube logarithm)**:
given a tube `A` of an orbit, a strip whose points are mapped by the Floer map into the tube
image, and a period-invariant strip, the frames
`frame y v = (mfderiv (A.log (y 0)) (X.liftMap y))⁻¹ v` (with the constant identity
`toTube = ofTube = id`) are a legitimate frame relative to the tube.  This is the corrected
comparison through the tube chart derivative (`FloerRelativeFrame.frame_rel`). -/
theorem referenceFrame_nonempty (X : FloerCylinderInput) {p : FloerEnd X.target}
    (A : FloerTube p) (k : ℕ) (strip : Set PlaneCoord)
    (hstrip : ∀ y ∈ strip, X.liftMap y ∈ A.image (y 0 : FloerTime))
    (hper : ∀ y, y + planeDir 0 ∈ strip ↔ y ∈ strip) :
    Nonempty (FloerRelativeFrame X A (Fin A.n) k strip) := by
  classical
  haveI : CompleteSpace X.target.E := X.target.σ.finite.complete
  let L : ∀ y, y ∈ strip → (X.target.E ≃L[ℝ] (Fin A.n → ℝ)) := fun y hy =>
    let hb := log_mfderiv_bijective A (y 0) (hstrip y hy)
    let d : X.target.E →L[ℝ] (Fin A.n → ℝ) :=
      mfderiv X.target.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (y 0 : FloerTime)) (X.liftMap y)
    ContinuousLinearEquiv.ofBijective d
      (show LinearMap.ker (d : X.target.E →ₗ[ℝ] (Fin A.n → ℝ)) = ⊥ from
        LinearMap.ker_eq_bot.mpr hb.1)
      (show LinearMap.range (d : X.target.E →ₗ[ℝ] (Fin A.n → ℝ)) = ⊤ from
        LinearMap.range_eq_top.mpr hb.2)
  let frame : PlaneCoord → ((Fin A.n → ℝ) ≃L[ℝ] X.target.E) := fun y =>
    if hy : y ∈ strip then (L y hy).symm else A.frame (0 : FloerTime)
  refine ⟨{ frame := frame
            toTube := fun _ => ContinuousLinearMap.id ℝ (Fin A.n → ℝ)
            ofTube := fun _ => ContinuousLinearMap.id ℝ (Fin A.n → ℝ)
            frame_rel := ?_
            left_inv := fun y _ v => rfl
            right_inv := fun y _ v => rfl
            periodic_frame := ?_
            periodic_toTube := fun y => rfl
            periodic_ofTube := fun y => rfl
            smooth_toTube := fun m => contDiffOn_const
            smooth_ofTube := fun m => contDiffOn_const
            bound_toTube := hasUniformJetBound_const k strip _
            bound_ofTube := hasUniformJetBound_const k strip _ }⟩
  · intro y hy v
    simp only [frame, dif_pos hy, L]
    exact ofBijective_symm_apply_apply (E := X.target.E) (F := Fin A.n → ℝ) _ _ _ v
  · intro y
    by_cases hy : y ∈ strip
    · have hy' : y + planeDir 0 ∈ strip := (hper y).mpr hy
      have h0 : ((y + planeDir 0) 0 : FloerTime) = (y 0 : FloerTime) := by
        have hz : (y + planeDir 0) 0 = y 0 + 1 := by simp [planeDir]
        rw [hz]
        rw [AddCircle.coe_add, AddCircle.coe_period, add_zero]
      have h1 := liftMap_add_period X y
      have hL : L (y + planeDir 0) hy' = L y hy := by
        ext v
        simp only [L, ContinuousLinearEquiv.coeFn_ofBijective]
        rw [h0, h1]
      simp only [frame, dif_pos hy, dif_pos hy']
      rw [hL]
    · have hy' : y + planeDir 0 ∉ strip := fun h => hy ((hper y).mp h)
      simp only [frame, dif_neg hy, dif_neg hy']

end Reference

/-! ### 2b. The modulo-period lift contract is non-empty -/

section ModuloPeriodLift

/-- **Positive regression (modulo-period lift contract)**: on the unit ball the identity lift is
smooth modulo the period with local branch derivative the identity; in particular the new
`IsSmoothLiftModPeriod` is not an empty contract. -/
theorem smoothLiftModPeriod_id :
    IsSmoothLiftModPeriod (Metric.ball (0 : PlaneCoord) 1) (fun z => z)
      (fun _ => ContinuousLinearMap.id ℝ PlaneCoord) := by
  intro y hy
  refine ⟨Metric.ball (0 : PlaneCoord) 1, fun z => z, ?_,
    Set.Subset.rfl, fderiv_id⟩
  refine ⟨Metric.isOpen_ball, hy, contDiffOn_id, fun z _ => ⟨0, ?_⟩⟩
  simp [planeDir]

end ModuloPeriodLift

/-! ### 3. The lifted core meets the strips exactly on the collars -/

section Collar

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem mem_strip_of_mem_strip_add {r : CylinderRegion} {y : PlaneCoord} {c : ℝ}
    (hy : y ∈ r.strip) : y + c • planeDir 0 ∈ r.strip := by
  have h1 : (y + c • planeDir 0) 1 = y 1 := by simp [planeDir]
  cases r with
  | positive a => simpa [CylinderRegion.strip, h1] using hy
  | negative b => simpa [CylinderRegion.strip, h1] using hy
  | finite a b => simpa [CylinderRegion.strip, h1] using hy

/-- For an admissible `D`, the lifted punctured core meets the strip of an end exactly over the
collar annulus: the converse of `collar_exact` follows from `collar_lift`, `lift_compat` and the
collar gluing of `D`. -/
theorem FloerEL04Dictionary.lift_mem_strip_iff_collarSurf {X : FloerCylinderInput}
    {D : CylindricalEllipticData ι} (dict : FloerEL04Dictionary X D) {k : ℕ} {δb δm : ℝ}
    (hD : D.Admissible k δb δm) (a : D.A) (b : Bool) {z : PlaneCoord}
    (hz : z ∈ D.puncturedTarget a) :
    dict.lift a z ∈ (D.endData (dict.endIdx b)).region.strip ↔
      (D.S.chart a).symm z ∈ (D.endData (dict.endIdx b)).collarSurf := by
  constructor
  · exact dict.collar_exact a b z hz
  · intro hmem
    set e := D.endData (dict.endIdx b) with he
    obtain ⟨w, hw, hy⟩ := hmem
    obtain ⟨y, hycol, rfl⟩ := hw
    have hwpt : e.change y ∈ D.puncturedTarget e.chartIdx :=
      hD.change_collar_mem_puncturedTarget _ hycol
    have hzc : (D.S.chart e.chartIdx).symm (e.change y) ∈ (D.S.chart e.chartIdx).source :=
      (D.S.chart e.chartIdx).map_target' hwpt.1
    have hov : z ∈ D.S.overlap a e.chartIdx := by
      show z ∈ ((D.S.chart a).symm.trans (D.S.chart e.chartIdx)).source
      rw [PartialEquiv.trans_source]
      refine ⟨hz.1, ?_⟩
      show (D.S.chart a).symm z ∈ (D.S.chart e.chartIdx).source
      have hri := hzc
      rw [← hy]
      exact hri
    have hpo : z ∈ D.puncturedOverlap a e.chartIdx := ⟨hov, hz.2⟩
    obtain ⟨m, hm⟩ := dict.lift_compat a e.chartIdx z hpo
    have hch : D.S.change a e.chartIdx z = e.change y := by
      have hri : D.S.chart e.chartIdx ((D.S.chart e.chartIdx).symm (e.change y)) = e.change y :=
        (D.S.chart e.chartIdx).right_inv' hwpt.1
      show D.S.chart e.chartIdx ((D.S.chart a).symm z) = e.change y
      rw [← hy]
      exact hri
    rw [hch] at hm
    obtain ⟨m', hm'⟩ := dict.collar_lift b y hycol
    have key : dict.lift a z + (m : ℝ) • planeDir 0 = y + (m' : ℝ) • planeDir 0 := hm.symm.trans hm'
    have hlift : dict.lift a z = y + ((m' : ℤ) : ℝ) • planeDir 0 - (m : ℝ) • planeDir 0 := by
      rw [eq_sub_iff_add_eq]
      exact key
    have hstrip : y + ((m' : ℤ) : ℝ) • planeDir 0 ∈ e.region.strip :=
      mem_strip_of_mem_strip_add (e.collar_sub hycol)
    have h2 : y + ((m' : ℤ) : ℝ) • planeDir 0 - (m : ℝ) • planeDir 0 =
        (y + ((m' : ℤ) : ℝ) • planeDir 0) + (-(m : ℝ)) • planeDir 0 := by
      simp [sub_eq_add_neg, neg_smul]
    rw [hlift, h2]
    exact mem_strip_of_mem_strip_add hstrip

/-- On the collar of an end the core expression of a periodic form (its value on `∂₀` of the
cylinder, read in `tgtFrame`, as in `FloerEL04Dictionary.TgtCorr`) is the target frame change of
the end applied to the end expression.  This is the collar condition of `tgtSections`, and it
follows from `collar_lift` and `collar_tgt`: the core and the ends read the form on the same
vector. -/
theorem FloerEL04Dictionary.collar_tgtCorr {X : FloerCylinderInput}
    {D : CylindricalEllipticData ι} (dict : FloerEL04Dictionary X D) (ζ : FloerForms X)
    (hζ : Function.Periodic ζ (planeDir 0)) (b : Bool) (y : PlaneCoord)
    (hy : y ∈ (D.endData (dict.endIdx b)).collar) :
    (dict.tgtFrame (D.endData (dict.endIdx b)).chartIdx
        ((D.endData (dict.endIdx b)).change y)).symm
        (ζ (dict.lift (D.endData (dict.endIdx b)).chartIdx
          ((D.endData (dict.endIdx b)).change y)) (planeDir 0)) =
      ((D.endData (dict.endIdx b)).tgtFrame y).mulVec
        ((dict.endTgtFrame b y).symm (ζ y (planeDir 0))) := by
  obtain ⟨m, hm⟩ := dict.collar_lift b y hy
  have hper : ζ (y + (m : ℝ) • planeDir 0) = ζ y := by
    rw [Int.cast_smul_eq_zsmul ℝ]
    exact hζ.zsmul m y
  rw [hm, hper]
  have h := dict.collar_tgt b y hy ((dict.endTgtFrame b y).symm (ζ y (planeDir 0)))
  have h2 : (dict.endTgt b).frame y ((dict.endTgtFrame b y).symm (ζ y (planeDir 0))) =
      ζ y (planeDir 0) := (dict.endTgtFrame b y).apply_symm_apply _
  rw [h2] at h
  exact h

end Collar

/-! ### 4. The old domains and the two-ended torus -/

section Domains

open PuncturedCoreRegression

theorem abs_le_norm_euclidean (y : PlaneCoord) (i : Fin 2) : |y i| ≤ ‖y‖ := by
  have hsq : |y i| ^ 2 ≤ ‖y‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
    simp only [Real.norm_eq_abs]
    exact Finset.single_le_sum (f := fun j => |y j| ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  exact le_of_sq_le_sq hsq (norm_nonneg _)

/-- The excised disc of the 1-punctured torus is a positive-measure subset of the chart target
which is not in the punctured target. -/
theorem excised_ball_positive_measure :
    0 < volume (Metric.ball (0 : PlaneCoord) ((1 / 5 : ℝ) * Real.exp (-1)) ∩
      (torusChartSystem.chart (false, false)).target) := by
  have htar : (torusChartSystem.chart (false, false)).target =
      {y : PlaneCoord | |y 0| < 2 / 5 ∧ |y 1| < 2 / 5} := rfl
  have hr : 0 < (1 / 5 : ℝ) * Real.exp (-1) := by positivity
  have hsub : Metric.ball (0 : PlaneCoord) ((1 / 5 : ℝ) * Real.exp (-1)) ⊆
      (torusChartSystem.chart (false, false)).target := by
    intro y hy
    rw [htar]
    rw [Metric.mem_ball, dist_zero_right] at hy
    have hlt : ‖y‖ < 2 / 5 := by
      have hexp : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      linarith
    exact ⟨lt_of_le_of_lt (abs_le_norm_euclidean y 0) hlt,
      lt_of_le_of_lt (abs_le_norm_euclidean y 1) hlt⟩
  rw [Set.inter_eq_left.mpr hsub]
  exact Metric.measure_ball_pos volume _ hr

/-- The old `SrcCorr`/`TgtCorr` were tested on the whole chart target; the centre of the excised
disc lies in the chart target but not in the punctured target. -/
theorem zero_not_mem_puncturedTarget_puncturedTorusData :
    (0 : PlaneCoord) ∉ puncturedTorusData.puncturedTarget (false, false) := by
  rintro ⟨-, hne⟩
  refine hne (Set.mem_iUnion.2 ⟨(), ?_⟩)
  have h0 : (0 : PlaneCoord) ∈ (puncturedTorusData.endData ()).excised :=
    Metric.mem_closedBall_self (by positivity)
  simp only [CylindricalEnd.excisedSurf, Set.mem_image]
  exact ⟨0, h0, rfl⟩

/-- The two ends of the 2-punctured torus have the same strip. -/
theorem twoEnd_strips_not_disjoint :
    ¬ Disjoint (twoEndPuncturedTorusData.endData false).region.strip
      (twoEndPuncturedTorusData.endData true).region.strip := by
  intro h
  have hmem : ∀ b : Bool, pointAtDist .positive 0 1 ∈
      (twoEndPuncturedTorusData.endData b).region.strip := by
    intro b
    simp only [CylindricalEnd.region, EndDirection.region, CylinderRegion.strip, pointAtDist,
      Set.mem_setOf_eq, twoEndPuncturedTorusData, torusData, torusBubbleEnd]
    norm_num
  exact Set.disjoint_left.mp h (hmem false) (hmem true)

/-- A datum whose ends are both positive carries no dictionary: it has no negative end. -/
theorem not_nonempty_dictionary_twoEndPuncturedTorusData (X : FloerCylinderInput) :
    ¬ Nonempty (FloerEL04Dictionary X twoEndPuncturedTorusData) := by
  rintro ⟨dict⟩
  have h : (twoEndPuncturedTorusData.endData (dict.endIdx false)).direction =
      EndDirection.positive := rfl
  rw [dict.negative_end] at h
  exact EndDirection.noConfusion h

end Domains

/-! ### 5. The mathematical counterexample of the free `exp(s²)`-frame -/

section Counterexample

variable (β : ℝ → ℝ)

/-- The order-`0` weighted square norm over one period of `ξₙ(s) = e^{-δ n} β(s - n)` on the
positive end `s ≥ 0` (the `t`-integral of a function of `s` alone is the function itself). -/
def oldCounterexampleFloerEnergy (δ : ℝ) (n : ℕ) : ℝ≥0∞ :=
  ∫⁻ s in Set.Ici (0 : ℝ),
    ENNReal.ofReal ((Real.exp (-δ * n) * β (s - n)) ^ 2 * Real.exp (2 * δ * s))

/-- The order-`0` square norm of the `D`-coordinates `ρₙ(s) = e^{-s²} ξₙ(s)` of the same section
in the free frame multiplied by `exp(s²)`. -/
def oldCounterexampleDNorm (δ : ℝ) (n : ℕ) : ℝ≥0∞ :=
  ∫⁻ s in Set.Ici (0 : ℝ),
    ENNReal.ofReal ((Real.exp (-(s ^ 2)) * Real.exp (-δ * n) * β (s - n)) ^ 2)

theorem icc_half_subset (n : ℕ) (hn : 1 ≤ n) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    Set.Icc ((n : ℝ) - r) ((n : ℝ) + r) ⊆ Set.Ici (0 : ℝ) := by
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  intro s hs
  have h1 := hs.1
  have h2 := hs.2
  rw [Set.mem_Ici]
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  push_cast at h1 h2
  linarith

set_option maxHeartbeats 1200000 in
/-- The Floer energies of the family stay bounded below. -/
theorem oldCounterexample_floerEnergy_lower (δ : ℝ) (hδ : 0 < δ) {n : ℕ} (hn : 1 ≤ n)
    (hone : ∀ s ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), β s = 1) :
    ENNReal.ofReal (Real.exp (-δ)) ≤ oldCounterexampleFloerEnergy β δ n := by
  have hsub := icc_half_subset n hn (1 / 2) (by norm_num) (by norm_num)
  have step1 : ENNReal.ofReal (Real.exp (-δ)) =
      ∫⁻ s in Set.Icc ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2), ENNReal.ofReal (Real.exp (-δ)) := by
    have hv : volume (Set.Icc ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2)) = ENNReal.ofReal 1 := by
      rw [Real.volume_Icc]; push_cast; ring
    rw [MeasureTheory.lintegral_const, MeasureTheory.Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter, hv]
    simp
  have step2 : ∫⁻ s in Set.Icc ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2),
        ENNReal.ofReal (Real.exp (-δ)) ≤ ∫⁻ s in Set.Icc ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2),
        ENNReal.ofReal ((Real.exp (-δ * n) * β (s - n)) ^ 2 * Real.exp (2 * δ * s)) := by
    rw [← MeasureTheory.lintegral_indicator (isClosed_Icc.measurableSet :
        MeasurableSet (Set.Icc ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2))),
      ← MeasureTheory.lintegral_indicator (isClosed_Icc.measurableSet :
        MeasurableSet (Set.Icc ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2)))]
    apply MeasureTheory.lintegral_mono
    intro a
    by_cases ha : a ∈ Set.Icc ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2)
    · rw [Set.indicator_of_mem ha, Set.indicator_of_mem ha]
      apply ENNReal.ofReal_le_ofReal
      have hb : β (a - n) = 1 := by
        refine hone _ ⟨?_, ?_⟩ <;> push_cast at ha <;> linarith [ha.1, ha.2]
      have he : 2 * δ * ((n : ℝ) - 1 / 2) ≤ 2 * δ * a :=
        mul_le_mul_of_nonneg_left ha.1 (by positivity)
      have hexp2 : Real.exp (-δ * n) ^ 2 = Real.exp (2 * (-δ * n)) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      rw [hb, mul_one, hexp2]
      calc Real.exp (2 * (-δ * n)) * Real.exp (2 * δ * a)
          ≥ Real.exp (2 * (-δ * n)) * Real.exp (2 * δ * ((n : ℝ) - 1 / 2)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (Real.exp_pos _).le
        _ = Real.exp (-δ) := by rw [← Real.exp_add]; congr 1; push_cast; ring
    · simp only [Set.indicator_of_not_mem ha]
      exact le_refl _
  calc ENNReal.ofReal (Real.exp (-δ)) = _ := step1
    _ ≤ _ := step2
    _ ≤ oldCounterexampleFloerEnergy β δ n :=
      MeasureTheory.lintegral_mono_set hsub

set_option maxHeartbeats 1200000 in
/-- The `D`-norms of the family collapse exponentially. -/
theorem oldCounterexample_dNorm_upper (δ : ℝ) {n : ℕ} (hn : 1 ≤ n)
    (hb : ∀ s, β s ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ s, 1 < |s| → β s = 0) :
    oldCounterexampleDNorm β δ n ≤
      ENNReal.ofReal (Real.exp (-2 * (δ * n) - 2 * ((n : ℝ) - 1) ^ 2)) * 2 := by
  have hsub := icc_half_subset n hn 1 (by norm_num) (by norm_num)
  have step1 : oldCounterexampleDNorm β δ n ≤
      ∫⁻ s in Set.Ici (0 : ℝ),
        ENNReal.ofReal (Real.exp (-2 * (δ * n) - 2 * ((n : ℝ) - 1) ^ 2)) *
          (Set.Icc ((n : ℝ) - 1) ((n : ℝ) + 1)).indicator 1 s := by
    simp only [oldCounterexampleDNorm]
    rw [← MeasureTheory.lintegral_indicator (isClosed_Ici.measurableSet : MeasurableSet (Set.Ici (0 : ℝ))),
      ← MeasureTheory.lintegral_indicator (isClosed_Ici.measurableSet : MeasurableSet (Set.Ici (0 : ℝ)))]
    apply MeasureTheory.lintegral_mono
    intro a
    by_cases ha : a ∈ Set.Ici (0 : ℝ)
    · rw [Set.indicator_of_mem ha, Set.indicator_of_mem ha]
      by_cases hsIcc : a ∈ Set.Icc ((n : ℝ) - 1) ((n : ℝ) + 1)
      · simp only [Set.indicator_of_mem hsIcc, Pi.one_apply, mul_one]
        apply ENNReal.ofReal_le_ofReal
        have hβ2 : β (a - n) ^ 2 ≤ 1 := by
          have := hb (a - n)
          rw [Set.mem_Icc] at this
          nlinarith
        have hs0' : 0 ≤ (n : ℝ) - 1 := by
          have := Nat.cast_le (α := ℝ).2 hn
          push_cast at this
          linarith
        have hsq : ((n : ℝ) - 1) ^ 2 ≤ a ^ 2 := sq_mono_of_nonneg hs0' hsIcc.1
        have hnonneg : 0 ≤ Real.exp (-(a ^ 2)) * Real.exp (-δ * n) := by positivity
        have hexp : Real.exp (-(a ^ 2)) * Real.exp (-δ * n) ≤
            Real.exp (-((n : ℝ) - 1) ^ 2) * Real.exp (-δ * n) :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [hsq])) (Real.exp_pos _).le
        have hprod : (Real.exp (-(a ^ 2)) * Real.exp (-δ * n) * β (a - n)) ^ 2 ≤
            (Real.exp (-((n : ℝ) - 1) ^ 2) * Real.exp (-δ * n)) ^ 2 := by
          calc (Real.exp (-(a ^ 2)) * Real.exp (-δ * n) * β (a - n)) ^ 2
              = (Real.exp (-(a ^ 2)) * Real.exp (-δ * n)) ^ 2 * β (a - n) ^ 2 := by ring
            _ ≤ (Real.exp (-(a ^ 2)) * Real.exp (-δ * n)) ^ 2 * 1 :=
              mul_le_mul_of_nonneg_left hβ2 (sq_nonneg _)
            _ = (Real.exp (-(a ^ 2)) * Real.exp (-δ * n)) ^ 2 := mul_one _
            _ ≤ (Real.exp (-((n : ℝ) - 1) ^ 2) * Real.exp (-δ * n)) ^ 2 := sq_mono_of_nonneg hnonneg hexp
        have hsplit : Real.exp (-2 * (δ * n) - 2 * ((n : ℝ) - 1) ^ 2) =
            (Real.exp (-((n : ℝ) - 1) ^ 2) * Real.exp (-δ * n)) ^ 2 := by
          rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1 <;> ring
        rw [hsplit]
        exact hprod
      · simp only [Set.indicator_of_not_mem hsIcc, Pi.zero_apply, mul_zero]
        have habs : 1 < |a - n| := by
          by_contra hcon
          have hle : |a - n| ≤ 1 := by linarith [le_of_not_gt hcon]
          have := abs_le.mp hle
          exact hsIcc (by push_cast at *; constructor <;> linarith)
        have hz : β (a - n) = 0 := hzero _ habs
        have h0 : ENNReal.ofReal ((Real.exp (-(a ^ 2)) * Real.exp (-δ * n) * β (a - n)) ^ 2) = 0 := by
          rw [hz]
          simp
        rw [h0] <;> exact zero_le _
    · simp only [Set.indicator_of_not_mem ha]
      exact le_refl _
  have step2 : ∫⁻ s in Set.Ici (0 : ℝ),
        ENNReal.ofReal (Real.exp (-2 * (δ * n) - 2 * ((n : ℝ) - 1) ^ 2)) *
          (Set.Icc ((n : ℝ) - 1) ((n : ℝ) + 1)).indicator 1 s ≤
      ∫⁻ s in Set.univ, ENNReal.ofReal (Real.exp (-2 * (δ * n) - 2 * ((n : ℝ) - 1) ^ 2)) *
          (Set.Icc ((n : ℝ) - 1) ((n : ℝ) + 1)).indicator 1 s :=
    MeasureTheory.lintegral_mono_set (Set.subset_univ _)
  rw [MeasureTheory.setLIntegral_univ] at step2
  have step3 : ∫⁻ s, ENNReal.ofReal (Real.exp (-2 * (δ * n) - 2 * ((n : ℝ) - 1) ^ 2)) *
          (Set.Icc ((n : ℝ) - 1) ((n : ℝ) + 1)).indicator 1 s =
      ENNReal.ofReal (Real.exp (-2 * (δ * n) - 2 * ((n : ℝ) - 1) ^ 2)) * 2 := by
    have e1 : ∫⁻ s, ENNReal.ofReal (Real.exp (-2 * (δ * n) - 2 * ((n : ℝ) - 1) ^ 2)) *
          (Set.Icc ((n : ℝ) - 1) ((n : ℝ) + 1)).indicator 1 s =
        ENNReal.ofReal (Real.exp (-2 * (δ * n) - 2 * ((n : ℝ) - 1) ^ 2)) *
          ∫⁻ s, (Set.Icc ((n : ℝ) - 1) ((n : ℝ) + 1)).indicator 1 s :=
      MeasureTheory.lintegral_const_mul _
        (Measurable.indicator (measurable_const : Measurable (fun _ : ℝ => (1 : ℝ≥0∞)))
          measurableSet_Icc)
    have e2 : ∫⁻ s, (Set.Icc ((n : ℝ) - 1) ((n : ℝ) + 1)).indicator 1 s = 2 := by
      rw [MeasureTheory.lintegral_indicator measurableSet_Icc
        (1 : ℝ → ℝ≥0∞), show ((1 : ℝ → ℝ≥0∞) : ℝ → ℝ≥0∞) = fun _ : ℝ => (1 : ℝ≥0∞) from rfl,
        MeasureTheory.lintegral_const, MeasureTheory.Measure.restrict_apply MeasurableSet.univ,
        Set.univ_inter, Real.volume_Icc]
      norm_num
    rw [e1, e2]
  calc oldCounterexampleDNorm β δ n ≤ _ := step1
    _ ≤ _ := step2
    _ = _ := step3

/-- The bound of the `D`-norms tends to zero: the `exp(s²)`-frame destroys the norm. -/
theorem oldCounterexample_dNorm_tendsto_zero (δ : ℝ) (hδ : 0 ≤ δ) :
    Tendsto (fun n : ℕ => ENNReal.ofReal (Real.exp (-2 * (δ * n) - 2 * ((n : ℝ) - 1) ^ 2)) * 2)
      atTop (𝓝 0) := by
  have hbnd : ∀ᶠ n : ℕ in atTop, Real.exp (-2 * (δ * n) - 2 * ((n : ℝ) - 1) ^ 2) * 2 ≤
      (Real.exp (1 + (n : ℝ)))⁻¹ := by
    filter_upwards [eventually_ge_atTop (4 : ℕ)] with n hn4
    have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
    have hprod : 0 ≤ (n : ℝ) * ((n : ℝ) - 4) := mul_nonneg (by linarith) (by linarith)
    have hlog : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have hδn : 0 ≤ 2 * (δ * (n : ℝ)) := by positivity
    have hE : -2 * (δ * n) - 2 * ((n : ℝ) - 1) ^ 2 + Real.log 2 ≤ -(1 + (n : ℝ)) := by
      push_cast
      nlinarith
    have he : Real.exp (-2 * (δ * n) - 2 * ((n : ℝ) - 1) ^ 2) * 2 ≤
        Real.exp (-(1 + (n : ℝ))) := by
      have h2 : (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      have hmul := congrArg (fun t => Real.exp (-2 * (δ * n) - 2 * ((n : ℝ) - 1) ^ 2) * t) h2
      dsimp only at hmul
      rw [← Real.exp_add] at hmul
      rw [hmul]
      exact Real.exp_le_exp.mpr hE
    exact he.trans_eq (Real.exp_neg _)
  have hn1 : Tendsto (fun n : ℕ => (1 : ℝ) + (n : ℝ)) atTop atTop := by
    rw [tendsto_atTop]
    intro b
    have hN := (tendsto_atTop.1 (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop
      atTop)) (b - 1)
    filter_upwards [hN] with n hn
    linarith
  have hexp : Tendsto (fun n : ℕ => Real.exp (1 + (n : ℝ))) atTop atTop :=
    Filter.Tendsto.comp (g := Real.exp) (f := fun n : ℕ => (1 : ℝ) + (n : ℝ))
      Real.tendsto_exp_atTop hn1
  have hlim : Tendsto (fun n : ℕ => (Real.exp (1 + (n : ℝ)))⁻¹) atTop (𝓝 0) :=
    Tendsto.inv_tendsto_atTop hexp
  have hreal' : Tendsto (fun n : ℕ =>
      min (Real.exp (-2 * (δ * n) - 2 * ((n : ℝ) - 1) ^ 2) * 2) (Real.exp (1 + (n : ℝ)))⁻¹)
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun n => by positivity) (fun n => min_le_right _ _)
  have hreal : Tendsto (fun n : ℕ => Real.exp (-2 * (δ * n) - 2 * ((n : ℝ) - 1) ^ 2) * 2)
      atTop (𝓝 0) :=
    Filter.Tendsto.congr' (f₁ := fun n : ℕ =>
      min (Real.exp (-2 * (δ * n) - 2 * ((n : ℝ) - 1) ^ 2) * 2) (Real.exp (1 + (n : ℝ)))⁻¹)
      (f₂ := fun n : ℕ => Real.exp (-2 * (δ * n) - 2 * ((n : ℝ) - 1) ^ 2) * 2)
      (by filter_upwards [hbnd] with n h; exact min_eq_left h) hreal'
  have h2 : Tendsto (fun n : ℕ =>
      ENNReal.ofReal (Real.exp (-2 * (δ * n) - 2 * ((n : ℝ) - 1) ^ 2) * 2)) atTop
      (𝓝 (ENNReal.ofReal 0)) :=
    Filter.Tendsto.comp (g := ENNReal.ofReal)
      (f := fun n : ℕ => Real.exp (-2 * (δ * n) - 2 * ((n : ℝ) - 1) ^ 2) * 2)
      ((ENNReal.continuous_ofReal.continuousAt (x := 0)).tendsto) hreal
  rw [ENNReal.ofReal_zero] at h2
  refine Filter.Tendsto.congr' (f₁ := fun n : ℕ =>
    ENNReal.ofReal (Real.exp (-2 * (δ * n) - 2 * ((n : ℝ) - 1) ^ 2) * 2)) (f₂ := fun n : ℕ =>
    ENNReal.ofReal (Real.exp (-2 * (δ * n) - 2 * ((n : ℝ) - 1) ^ 2)) * 2) ?_ h2
  apply Filter.Eventually.of_forall
  intro n
  dsimp only
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
  norm_num

end Counterexample

end ImplicitAtlas.Full.EL
end
