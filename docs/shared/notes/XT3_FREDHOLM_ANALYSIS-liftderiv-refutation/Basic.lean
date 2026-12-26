import ImplicitAtlas.Specs.Full.EL.FloerDerivative
import ImplicitAtlas.Impl.Full.EL.CylindricalElliptic.FloerDictionaryRegression
import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op.Glue
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection.LeviCivita.Basic
import ImplicitAtlas.Impl.Full.EL.PuncturedTargetRegression.Vanishing
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp.Mollify
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap.Basic

/-!
Obstruction evidence for card `XT3_FREDHOLM_ANALYSIS` (checked only, not submitted), on the
repaired main line.  The core data of `FloerEL04Dictionary` read the form on the image
`liftDeriv a y (∂₀)` of `∂₀`, while the ends and `collar_tgt` read it on `∂₀` of the cylinder.
On a collar `liftDeriv` is the inverse of the derivative of the period-one collar map `change`,
so the two vectors differ on an open set.  Consequently the hypotheses of
`FloerDerivativeWeakBridge` are contradictory when the target has positive dimension, and
`FloerEL04Bridge` fails on every smooth presentation that has a realization and models.
-/

noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Obstruction

open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection
open Matrix Filter Set
open scoped ContDiff Manifold Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : FloerCylinderInput}
  {D : CylindricalEllipticData ι}

theorem liftMap_zsmul' (y : PlaneCoord) (m : ℤ) :
    X.liftMap (y + (m : ℝ) • planeDir 0) = X.liftMap y := by
  have h : Function.Periodic X.liftMap (planeDir 0) := fun y => liftMap_add_period X y
  rw [Int.cast_smul_eq_zsmul ℝ]
  exact h.zsmul m y

theorem continuous_liftMap' : Continuous X.liftMap := by
  have c0 : Continuous fun y : PlaneCoord => y 0 := (EuclideanSpace.proj (0 : Fin 2)).continuous
  have c1 : Continuous fun y : PlaneCoord => y 1 := (EuclideanSpace.proj (1 : Fin 2)).continuous
  have e : X.liftMap = fun y : PlaneCoord => X.map.u ((y 0 : FloerTime), y 1) := by
    funext y
    rfl
  rw [e]
  exact X.map.u.continuous.comp ((continuous_quot_mk.comp c0).prod_mk c1)

/-! ### The collar: `liftDeriv` inverts the derivative of the collar map -/

theorem liftDeriv_comp (dict : FloerEL04Dictionary X D) {k : ℕ} {δb δm : ℝ}
    (hD : D.Admissible k δb δm) (b : Bool) {y : PlaneCoord}
    (hy : y ∈ (D.endData (dict.endIdx b)).collar) :
    (dict.liftDeriv (D.endData (dict.endIdx b)).chartIdx
        ((D.endData (dict.endIdx b)).change y)).comp
      (fderiv ℝ (D.endData (dict.endIdx b)).change y) = ContinuousLinearMap.id ℝ PlaneCoord := by
  have hz := collar_punctured hD (dict.endIdx b) hy
  obtain ⟨w, ε, -, hε, -, hrest⟩ := (hD.ends (dict.endIdx b)).collar_gluing
  obtain ⟨hcol, -, hsmooth, -⟩ := hrest
  obtain ⟨V, f, ⟨hVo, hzV, hf, hbr⟩, -, hfd⟩ :=
    dict.smooth_lift (D.endData (dict.endIdx b)).chartIdx _ hz
  have hext : (D.endData (dict.endIdx b)).collar ⊆
      (D.endData (dict.endIdx b)).region.extCollarStrip w ε := by
    rw [hcol]
    exact CylinderRegion.collarStrip_subset_extCollarStrip _ hε
  have hchange : HasFDerivAt (D.endData (dict.endIdx b)).change
      (fderiv ℝ (D.endData (dict.endIdx b)).change y) y :=
    ((((hsmooth 1).mono hext).contDiffAt
      ((D.endData (dict.endIdx b)).isOpen_collar.mem_nhds hy)).differentiableAt
        (by exact_mod_cast le_refl (1 : ℕ))).hasFDerivAt
  have hint : ∀ y' ∈ (D.endData (dict.endIdx b)).collar,
      (D.endData (dict.endIdx b)).change y' ∈ V →
      ∃ n : ℤ, f ((D.endData (dict.endIdx b)).change y') - y' = (n : ℝ) • planeDir 0 := by
    intro y' hy' hV
    obtain ⟨m, hm⟩ := hbr _ hV
    obtain ⟨n, hn⟩ := dict.collar_lift b y' hy'
    refine ⟨n - m, ?_⟩
    have h := hm.symm.trans hn
    have h' : f ((D.endData (dict.endIdx b)).change y') =
        y' + (n : ℝ) • planeDir 0 - (m : ℝ) • planeDir 0 := by
      rw [← h, add_sub_cancel_right]
    rw [h']
    push_cast
    module
  obtain ⟨n0, hn0⟩ := hint y hy hzV
  have hgc : ContinuousAt (fun y' => f ((D.endData (dict.endIdx b)).change y') - y') y :=
    ((hf.continuousOn.continuousAt (hVo.mem_nhds hzV)).comp
      (f := (D.endData (dict.endIdx b)).change) hchange.continuousAt).sub continuousAt_id
  have hconst : (fun y' => f ((D.endData (dict.endIdx b)).change y') - y') =ᶠ[𝓝 y]
      fun _ => f ((D.endData (dict.endIdx b)).change y) - y := by
    have hclose : ∀ᶠ y' in 𝓝 y, dist (f ((D.endData (dict.endIdx b)).change y') - y')
        (f ((D.endData (dict.endIdx b)).change y) - y) < 1 :=
      Metric.tendsto_nhds.1 hgc 1 one_pos
    have hmem : ∀ᶠ y' in 𝓝 y, (D.endData (dict.endIdx b)).change y' ∈ V :=
      hchange.continuousAt.preimage_mem_nhds (hVo.mem_nhds hzV)
    filter_upwards [(D.endData (dict.endIdx b)).isOpen_collar.mem_nhds hy, hmem, hclose]
      with y' h1 h2 h3
    obtain ⟨n, hn⟩ := hint y' h1 h2
    rw [hn, hn0] at h3 ⊢
    have : n = n0 := by
      rw [dist_eq_norm, ← sub_smul, norm_smul] at h3
      have hd : ‖(planeDir 0 : PlaneCoord)‖ = 1 := by simp [planeDir]
      rw [hd, mul_one, Real.norm_eq_abs] at h3
      have h4 : |n - n0| < 1 := by exact_mod_cast h3
      have h5 := abs_lt.1 h4
      omega
    rw [this]
  have h0 : fderiv ℝ (fun y' => f ((D.endData (dict.endIdx b)).change y') - y') y = 0 := by
    rw [hconst.fderiv_eq]
    exact fderiv_const_apply _
  have hfz : HasFDerivAt f (dict.liftDeriv (D.endData (dict.endIdx b)).chartIdx
      ((D.endData (dict.endIdx b)).change y)) ((D.endData (dict.endIdx b)).change y) := by
    rw [← hfd]
    exact ((hf.contDiffAt (hVo.mem_nhds hzV)).differentiableAt
      (by exact_mod_cast le_top)).hasFDerivAt
  have h1 : HasFDerivAt (fun y' => f ((D.endData (dict.endIdx b)).change y') - y')
      ((dict.liftDeriv (D.endData (dict.endIdx b)).chartIdx
          ((D.endData (dict.endIdx b)).change y)).comp
        (fderiv ℝ (D.endData (dict.endIdx b)).change y) - ContinuousLinearMap.id ℝ PlaneCoord)
      y := (hfz.comp y hchange).sub (hasFDerivAt_id y)
  rw [h1.fderiv] at h0
  exact sub_eq_zero.1 h0

/-- On the collar of the positive end the core vector `liftDeriv a (change y) ∂₀` differs from
`∂₀` somewhere: otherwise `change` would not be `1`-periodic. -/
theorem exists_collar_skew (dict : FloerEL04Dictionary X D) {k : ℕ} {δb δm : ℝ}
    (hD : D.Admissible k δb δm) :
    ∃ y1 ∈ (D.endData (dict.endIdx true)).collar,
      dict.liftDeriv (D.endData (dict.endIdx true)).chartIdx
        ((D.endData (dict.endIdx true)).change y1) (planeDir 0) ≠ planeDir 0 := by
  obtain ⟨w, ε, hw, hε, -, hrest⟩ := (hD.ends (dict.endIdx true)).collar_gluing
  obtain ⟨hcol, -, hsmooth, -, hinj, -⟩ := hrest
  have hreg : (D.endData (dict.endIdx true)).region =
      CylinderRegion.positive (D.endData (dict.endIdx true)).start := by
    unfold CylindricalEnd.region
    rw [dict.positive_end]
    rfl
  have hext : (D.endData (dict.endIdx true)).collar ⊆
      (D.endData (dict.endIdx true)).region.extCollarStrip w ε := by
    rw [hcol]
    exact CylinderRegion.collarStrip_subset_extCollarStrip _ hε
  let p : ℝ → PlaneCoord := fun t =>
    ((D.endData (dict.endIdx true)).start + w / 2) • planeDir 1 + t • planeDir 0
  have hp : ∀ t, p t ∈ (D.endData (dict.endIdx true)).collar := by
    intro t
    have h1 : (p t) 1 = (D.endData (dict.endIdx true)).start + w / 2 := by
      simp [p, planeDir]
    rw [hcol, hreg]
    refine ⟨?_, ?_⟩
    · show 0 < (p t) 1 - (D.endData (dict.endIdx true)).start
      rw [h1]
      linarith
    · show (p t) 1 - (D.endData (dict.endIdx true)).start < w
      rw [h1]
      linarith
  by_contra hcon
  push_neg at hcon
  have hstep : ∀ y ∈ (D.endData (dict.endIdx true)).collar,
      fderiv ℝ (D.endData (dict.endIdx true)).change y (planeDir 0) = planeDir 0 := by
    intro y hy
    have h1 := congrArg (fun L : PlaneCoord →L[ℝ] PlaneCoord => L (planeDir 0))
      (liftDeriv_comp dict hD true hy)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1
    have h2 := hcon y hy
    exact (dict.lift_diffeo _ _ (collar_punctured hD (dict.endIdx true) hy)).1
      (h1.trans h2.symm)
  have hd : ∀ t : ℝ, HasDerivAt
      (fun t : ℝ => (D.endData (dict.endIdx true)).change (p t) - t • (planeDir 0 : PlaneCoord))
      0 t := by
    intro t
    have hc : HasFDerivAt (D.endData (dict.endIdx true)).change
        (fderiv ℝ (D.endData (dict.endIdx true)).change (p t)) (p t) :=
      ((((hsmooth 1).mono hext).contDiffAt
        ((D.endData (dict.endIdx true)).isOpen_collar.mem_nhds (hp t))).differentiableAt
          (by exact_mod_cast le_refl (1 : ℕ))).hasFDerivAt
    have hpd : HasDerivAt p (planeDir 0) t := by
      have h := ((hasDerivAt_id t).smul_const (planeDir 0 : PlaneCoord)).const_add
        (((D.endData (dict.endIdx true)).start + w / 2) • (planeDir 1 : PlaneCoord))
      rw [one_smul] at h
      exact h
    have hs : HasDerivAt (fun t : ℝ => t • (planeDir 0 : PlaneCoord)) (planeDir 0) t := by
      have h := (hasDerivAt_id t).smul_const (planeDir 0 : PlaneCoord)
      rw [one_smul] at h
      exact h
    have h := (hc.comp_hasDerivAt t hpd).sub hs
    rw [hstep _ (hp t), sub_self] at h
    exact h
  have heq := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv) 1 0
  have hper : (D.endData (dict.endIdx true)).change (p 1) =
      (D.endData (dict.endIdx true)).change (p 0) :=
    (hinj _ (hext (hp 1)) _ (hext (hp 0))).2 ⟨1, by simp [p]⟩
  rw [hper, one_smul, zero_smul, sub_zero] at heq
  have h0 : (planeDir 0 : PlaneCoord) = 0 := sub_eq_self.1 heq
  have := congrArg (fun y : PlaneCoord => y 0) h0
  simp [planeDir] at this

/-! ### `MatchesDerivative` is contradictory -/

/-- The patch with base point `x0` on a ball. -/
def patchAt [FiniteDimensional ℝ X.target.E] (x0 : X.target.M) (p : PlaneCoord) (r : ℝ)
    (h : Metric.closedBall p r ⊆ X.liftMap ⁻¹' (extChartAt X.target.I x0).source) :
    FloerPatch X where
  base := x0
  dim := Module.finrank ℝ X.target.E
  frame := ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ).symm
  region := Metric.ball p r
  isOpen_region := Metric.isOpen_ball
  isCompact_closure := (isCompact_closedBall p r).of_isClosed_subset isClosed_closure
    Metric.closure_ball_subset_closedBall
  inPatch := fun _ hy => h (Metric.closure_ball_subset_closedBall hy)

theorem exists_radius (x0 : X.target.M) (p : PlaneCoord) (hp : X.liftMap p = x0) :
    ∃ r, 0 < r ∧ Metric.closedBall p r ⊆ X.liftMap ⁻¹' (extChartAt X.target.I x0).source := by
  have h : X.liftMap ⁻¹' (extChartAt X.target.I x0).source ∈ 𝓝 p := by
    refine continuous_liftMap'.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source x0).mem_nhds ?_)
    rw [hp]
    exact mem_extChartAt_source x0
  exact Metric.nhds_basis_closedBall.mem_iff.1 h

def floerTSL : PlaneCoord →L[ℝ] ℝ × ℝ :=
  (EuclideanSpace.proj (0 : Fin 2)).prod (EuclideanSpace.proj (1 : Fin 2))

theorem hasFDerivAt_apply_zero {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {G : PlaneCoord → E →L[ℝ] F} {g : PlaneCoord → E}
    {g' : PlaneCoord →L[ℝ] E} {y : PlaneCoord} (hG : DifferentiableAt ℝ G y)
    (hg : HasFDerivAt g g' y) (h0 : g y = 0) :
    HasFDerivAt (fun w => G w (g w)) ((G y).comp g') y := by
  have h := hG.hasFDerivAt.clm_apply hg
  rw [h0, map_zero, add_zero] at h
  exact h

set_option maxHeartbeats 4000000 in
/-- No admissible EL04 datum on a target of positive dimension carries a dictionary matching the
derivative: the core and the end coefficients disagree on the collar. -/
theorem matches_false (dict : FloerEL04Dictionary X D) [Nontrivial X.target.E] {k : ℕ}
    {δb δm : ℝ} (hD : D.Admissible k δb δm) (C : FloerConnectionData X)
    (hC : dict.MatchesDerivative C) : False := by
  haveI : FiniteDimensional ℝ X.target.E := X.target.σ.finite
  obtain ⟨y1, hy1, hskew⟩ := exists_collar_skew dict hD
  have hid := liftDeriv_comp dict hD true hy1
  obtain ⟨w, ε, -, hε, -, hrest⟩ := (hD.ends (dict.endIdx true)).collar_gluing
  obtain ⟨hcol, -, hsmooth, hbij, -, hsf, -⟩ := hrest
  have hpunct := collar_punctured hD (dict.endIdx true) hy1
  have hext : (D.endData (dict.endIdx true)).collar ⊆
      (D.endData (dict.endIdx true)).region.extCollarStrip w ε := by
    rw [hcol]
    exact CylinderRegion.collarStrip_subset_extCollarStrip _ hε
  obtain ⟨W, W', σ, -, hW'o, hyW, hWU, hσ, hmaps, hmapsσ, hleft, hright⟩ :=
    local_inverse (f := (D.endData (dict.endIdx true)).change)
      (D.endData (dict.endIdx true)).isOpen_collar (fun m => (hsmooth m).mono hext)
      (fun y hy => hbij y (hext hy)) hy1
  obtain ⟨z, hzdef⟩ : ∃ z, z = (D.endData (dict.endIdx true)).change y1 := ⟨_, rfl⟩
  rw [← hzdef] at hpunct hid hskew
  have hzW' : z ∈ W' := hzdef ▸ hmaps hyW
  have hσz : σ z = y1 := hzdef ▸ hleft y1 hyW
  have hσm : ∀ b ∈ W', σ b ∈ (D.endData (dict.endIdx true)).collar :=
    fun b hb => hWU (hmapsσ hb)
  have hchange : HasFDerivAt (D.endData (dict.endIdx true)).change
      (fderiv ℝ (D.endData (dict.endIdx true)).change y1) y1 :=
    ((((hsmooth 1).mono hext).contDiffAt
      ((D.endData (dict.endIdx true)).isOpen_collar.mem_nhds hy1)).differentiableAt
        (by exact_mod_cast le_refl (1 : ℕ))).hasFDerivAt
  obtain ⟨n, hn⟩ := dict.collar_lift true y1 hy1
  rw [← hzdef] at hn
  obtain ⟨x0, hx0⟩ : ∃ x0, x0 = X.liftMap y1 := ⟨_, rfl⟩
  have hlm : X.liftMap (dict.lift (D.endData (dict.endIdx true)).chartIdx z) = x0 := by
    rw [hn, liftMap_zsmul', hx0]
  obtain ⟨r0, hr0, hball0⟩ := exists_radius x0 _ hlm
  let Pc : FloerPatch X := patchAt x0 _ r0 hball0
  have hPc : dict.lift (D.endData (dict.endIdx true)).chartIdx z ∈ Pc.region :=
    Metric.mem_ball_self hr0
  have hystrip : y1 ∈ (D.endData (dict.endIdx true)).region.strip :=
    (D.endData (dict.endIdx true)).collar_sub hy1
  obtain ⟨r, hr, hball⟩ := exists_radius x0 y1 hx0.symm
  let P : FloerPatch X := patchAt x0 y1 r hball
  have hPmem : y1 ∈ P.region := Metric.mem_ball_self hr
  obtain ⟨S, hS⟩ : ∃ S : Set PlaneCoord, S = {w' | w' ∈ (D.endData (dict.endIdx true)).region.strip
      ∧ X.liftMap w' ∈ (extChartAt X.target.I x0).source} := ⟨_, rfl⟩
  have hSo : IsOpen S := by
    rw [hS]
    exact (CylinderRegion.isOpen_strip _).inter
      ((isOpen_extChartAt_source x0).preimage continuous_liftMap')
  have hy1S : y1 ∈ S := by
    rw [hS]
    refine ⟨hystrip, ?_⟩
    rw [← hx0]
    exact mem_extChartAt_source x0
  let M : PlaneCoord → (ι → ℝ) →L[ℝ] (Fin P.dim → ℝ) := fun w' =>
    (P.frame : X.target.E →L[ℝ] (Fin P.dim → ℝ)).comp
      ((X.toCoords x0 (X.liftMap w') : X.target.E →L[ℝ] X.target.E).comp
        (dict.endSrcFrame true w' : (ι → ℝ) →L[ℝ] X.target.E))
  have hM : ContDiffOn ℝ ∞ M S := by
    refine contDiffOn_clm_apply.2 fun v => ?_
    rw [hS]
    exact dict.smooth_endSrcFrame true P v
  let G : PlaneCoord → X.target.E →L[ℝ] (ι → ℝ) := fun w' =>
    (M w').inverse.comp (P.frame : X.target.E →L[ℝ] (Fin P.dim → ℝ))
  have hQ : ∀ w' ∈ S, ∃ Q : (ι → ℝ) ≃L[ℝ] (Fin P.dim → ℝ),
      (Q : (ι → ℝ) →L[ℝ] (Fin P.dim → ℝ)) = M w' ∧
      ∀ v : X.target.E, (dict.endSrcFrame true w').symm
        (X.fromCoords x0 (X.localMap x0 (floerTS w')) v) = Q.symm (P.frame v) := by
    intro w' hw'
    rw [hS] at hw'
    have hx : X.liftMap w' ∈ (chartAt X.target.B x0).source := by
      rw [← extChartAt_source X.target.I]
      exact hw'.2
    have htg : X.localMap x0 (floerTS w') ∈ (X.localChart x0).target :=
      (X.localChart x0).map_source hw'.2
    have hsymm : (X.localChart x0).symm (X.localMap x0 (floerTS w')) = X.liftMap w' :=
      (X.localChart x0).left_inv hw'.2
    have hR : ∀ v : X.target.E, (X.toCoords x0 (X.liftMap w') : X.target.E →L[ℝ] X.target.E)
        ((X.fromCoords x0 (X.localMap x0 (floerTS w')) :
          X.target.E →L[ℝ] X.target.E) v) = v := by
      intro v
      have h := toCoords_fromCoords X x0 htg v
      rw [hsymm] at h
      exact h
    have hL : ∀ u : X.target.E, (X.fromCoords x0 (X.localMap x0 (floerTS w')) :
          X.target.E →L[ℝ] X.target.E)
        ((X.toCoords x0 (X.liftMap w') : X.target.E →L[ℝ] X.target.E) u) = u := by
      intro u
      exact fromCoords_toCoords X x0 hx u
    let T : X.target.E ≃L[ℝ] X.target.E := ContinuousLinearEquiv.equivOfInverse
      (X.toCoords x0 (X.liftMap w') : X.target.E →L[ℝ] X.target.E)
      (X.fromCoords x0 (X.localMap x0 (floerTS w')) : X.target.E →L[ℝ] X.target.E) hL hR
    refine ⟨((dict.endSrcFrame true w').trans T).trans P.frame,
      ContinuousLinearMap.ext fun _ => rfl, fun v => ?_⟩
    apply (((dict.endSrcFrame true w').trans T).trans P.frame).injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    show P.frame (T (dict.endSrcFrame true w' ((dict.endSrcFrame true w').symm
      (X.fromCoords x0 (X.localMap x0 (floerTS w')) v)))) = P.frame v
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact congrArg P.frame (hR v)
  have hGval : ∀ w' ∈ S, ∀ v : X.target.E, (dict.endSrcFrame true w').symm
      (X.fromCoords x0 (X.localMap x0 (floerTS w')) v) = G w' v := by
    intro w' hw' v
    obtain ⟨Q, hQM, hv⟩ := hQ w' hw'
    show _ = (M w').inverse (P.frame v)
    rw [← hQM, ContinuousLinearMap.inverse_equiv]
    exact hv v
  have hGd : DifferentiableAt ℝ G y1 := by
    have hMd : DifferentiableAt ℝ M y1 :=
      (hM.contDiffAt (hSo.mem_nhds hy1S)).differentiableAt (by exact_mod_cast le_top)
    obtain ⟨Q, hQM, -⟩ := hQ y1 hy1S
    have h := contDiffAt_map_inverse (𝕜 := ℝ) (n := ∞) Q
    rw [hQM] at h
    exact ((h.differentiableAt (by exact_mod_cast le_top)).comp y1 hMd).clm_comp
      (differentiableAt_const _)
  have hPV : ∀ (z' : ℝ × ℝ) (du A : (ℝ × ℝ) →L[ℝ] X.target.E) (v : ℝ × ℝ),
      floerPrincipalValue C .trajectory x0 z' 0 du A v =
        cylinderProject (X.complexAt z'.2 x0 (X.localMap x0 z')) A v := by
    intro z' du A v
    have ht : floerPrincipalTensor C .trajectory x0 z' (X.localMap x0 z') 0 du A = A := by
      refine ContinuousLinearMap.ext fun v => ?_
      simp [floerPrincipalTensor]
    show cylinderProject (X.complexAt z'.2 x0 (X.localMap x0 z'))
      (floerPrincipalTensor C .trajectory x0 z' (X.localMap x0 z') 0 du A) v = _
    rw [ht]
  have hfinal : ∀ A : (ℝ × ℝ) →L[ℝ] X.target.E,
      cylinderProject (X.complexAt (floerTS y1).2 x0 (X.localMap x0 (floerTS y1))) A
          (floerTS (dict.liftDeriv (D.endData (dict.endIdx true)).chartIdx z (planeDir 0))) =
        cylinderProject (X.complexAt (floerTS y1).2 x0 (X.localMap x0 (floerTS y1))) A
          (floerTS (planeDir 0)) := by
    intro A
    let coretest : PlaneCoord → ι → ℝ := fun b =>
      (dict.srcFrame (D.endData (dict.endIdx true)).chartIdx b).symm
        (X.fromCoords x0 (X.localMap x0
            (floerTS (dict.lift (D.endData (dict.endIdx true)).chartIdx b)))
          (0 + A (floerTS
            (dict.liftDeriv (D.endData (dict.endIdx true)).chartIdx z (b - z)))))
    let test2 : PlaneCoord → ι → ℝ := fun w' =>
      (dict.endSrcFrame true w').symm (X.fromCoords x0 (X.localMap x0 (floerTS w'))
        (A (floerTS (dict.liftDeriv (D.endData (dict.endIdx true)).chartIdx z
          ((D.endData (dict.endIdx true)).change w' - z)))))
    let testE : PlaneCoord → ι → ℝ := fun w' =>
      (dict.endSrcFrame true w').symm (X.fromCoords x0 (X.localMap x0 (floerTS w'))
        (0 + A (floerTS (w' - y1))))
    have hg2 : HasFDerivAt (fun w' => A (floerTSL
        (dict.liftDeriv (D.endData (dict.endIdx true)).chartIdx z
          ((D.endData (dict.endIdx true)).change w' - z)))) (A.comp floerTSL) y1 := by
      have h := ((A.comp floerTSL).comp
        (dict.liftDeriv (D.endData (dict.endIdx true)).chartIdx z)).hasFDerivAt.comp y1
          (hchange.sub_const z)
      have hcomp : ((A.comp floerTSL).comp
            (dict.liftDeriv (D.endData (dict.endIdx true)).chartIdx z)).comp
          (fderiv ℝ (D.endData (dict.endIdx true)).change y1) = A.comp floerTSL := by
        rw [ContinuousLinearMap.comp_assoc, hid, ContinuousLinearMap.comp_id]
      rw [hcomp] at h
      exact h
    have hgE : HasFDerivAt (fun w' => A (floerTSL (w' - y1))) (A.comp floerTSL) y1 := by
      have h := (A.comp floerTSL).hasFDerivAt.comp y1 ((hasFDerivAt_id y1).sub_const y1)
      rw [ContinuousLinearMap.comp_id] at h
      exact h
    have ht2 : test2 =ᶠ[𝓝 y1] fun w' => G w' (A (floerTSL
        (dict.liftDeriv (D.endData (dict.endIdx true)).chartIdx z
          ((D.endData (dict.endIdx true)).change w' - z)))) := by
      filter_upwards [hSo.mem_nhds hy1S] with w' hw'
      exact hGval w' hw' _
    have htE : testE =ᶠ[𝓝 y1] fun w' => G w' (A (floerTSL (w' - y1))) := by
      filter_upwards [hSo.mem_nhds hy1S] with w' hw'
      show (dict.endSrcFrame true w').symm (X.fromCoords x0 (X.localMap x0 (floerTS w'))
        (0 + A (floerTS (w' - y1)))) = _
      rw [zero_add]
      exact hGval w' hw' _
    have h02 : A (floerTSL (dict.liftDeriv (D.endData (dict.endIdx true)).chartIdx z
        ((D.endData (dict.endIdx true)).change y1 - z))) = 0 := by
      rw [← hzdef, sub_self, map_zero, map_zero, map_zero]
    have h0E : A (floerTSL (y1 - y1)) = 0 := by
      rw [sub_self, map_zero, map_zero]
    have h2 : HasFDerivAt test2 ((G y1).comp (A.comp floerTSL)) y1 :=
      (hasFDerivAt_apply_zero hGd hg2 h02).congr_of_eventuallyEq ht2
    have hE : HasFDerivAt testE ((G y1).comp (A.comp floerTSL)) y1 :=
      (hasFDerivAt_apply_zero hGd hgE h0E).congr_of_eventuallyEq htE
    have hv2 : test2 y1 = 0 := by
      rw [ht2.self_of_nhds]
      show G y1 _ = 0
      rw [h02, map_zero]
    have hvE : testE y1 = 0 := by
      rw [htE.self_of_nhds]
      show G y1 _ = 0
      rw [h0E, map_zero]
    have hcore : coretest =ᶠ[𝓝 z] fun u =>
        (D.endData (dict.endIdx true)).srcFrame (σ u) *ᵥ test2 (σ u) := by
      filter_upwards [hW'o.mem_nhds hzW'] with b hb
      have hcb : (D.endData (dict.endIdx true)).change (σ b) = b := hright b hb
      obtain ⟨m, hm⟩ := dict.collar_lift true (σ b) (hσm b hb)
      rw [hcb] at hm
      have hub : X.localMap x0
            (floerTS (dict.lift (D.endData (dict.endIdx true)).chartIdx b)) =
          X.localMap x0 (floerTS (σ b)) := by
        show X.localChart x0 (X.liftMap (dict.lift (D.endData (dict.endIdx true)).chartIdx b)) =
          X.localChart x0 (X.liftMap (σ b))
        rw [hm, liftMap_zsmul']
      have hfr : (dict.endSrc true).frame (σ b) (test2 (σ b)) =
          X.fromCoords x0 (X.localMap x0 (floerTS (σ b))) (A (floerTS
            (dict.liftDeriv (D.endData (dict.endIdx true)).chartIdx z (b - z)))) := by
        show dict.endSrcFrame true (σ b) ((dict.endSrcFrame true (σ b)).symm
          (X.fromCoords x0 (X.localMap x0 (floerTS (σ b))) (A (floerTS
            (dict.liftDeriv (D.endData (dict.endIdx true)).chartIdx z
              ((D.endData (dict.endIdx true)).change (σ b) - z)))))) = _
        rw [ContinuousLinearEquiv.apply_symm_apply, hcb]
      have hs := dict.collar_src true (σ b) (hσm b hb) (test2 (σ b))
      rw [hcb, hfr] at hs
      show (dict.srcFrame (D.endData (dict.endIdx true)).chartIdx b).symm
        (X.fromCoords x0 (X.localMap x0
            (floerTS (dict.lift (D.endData (dict.endIdx true)).chartIdx b)))
          (0 + A (floerTS
            (dict.liftDeriv (D.endData (dict.endIdx true)).chartIdx z (b - z))))) = _
      rw [zero_add, ← hs]
      exact congrArg (fun q : X.target.E =>
        ((dict.srcFrame (D.endData (dict.endIdx true)).chartIdx b).symm
          (X.fromCoords x0 q (A (floerTS
            (dict.liftDeriv (D.endData (dict.endIdx true)).chartIdx z (b - z))))) : ι → ℝ)) hub
    have hval : coretest z = (D.endData (dict.endIdx true)).srcFrame y1 *ᵥ test2 y1 := by
      have h : coretest z = (D.endData (dict.endIdx true)).srcFrame (σ z) *ᵥ test2 (σ z) :=
        hcore.self_of_nhds
      rw [hσz] at h
      exact h
    have hd : ∀ d, fderiv ℝ coretest z (planeDir d) =
        pushJet σ (D.endData (dict.endIdx true)).srcFrame z y1 (test2 y1)
          (fun d' i => fderiv ℝ (fun w => test2 w i) y1 (planeDir d')) d := by
      intro d
      refine fderiv_push ?_ hσz ?_ ?_ coretest hcore d
      · exact ((hσ 1).contDiffAt (hW'o.mem_nhds hzW')).differentiableAt
          (by exact_mod_cast le_refl (1 : ℕ))
      · intro i j
        exact (contDiffAt_pi.1 (contDiffAt_pi.1 (((hsf 1).mono hext).contDiffAt
          ((D.endData (dict.endIdx true)).isOpen_collar.mem_nhds hy1)) i) j).differentiableAt
          (by exact_mod_cast le_refl (1 : ℕ))
      · intro i
        exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).differentiableAt).comp
          y1 h2.differentiableAt
    have hdv : (fun d' i => fderiv ℝ (fun w => test2 w i) y1 (planeDir d')) =
        fun d' => fderiv ℝ test2 y1 (planeDir d') := by
      funext d' i
      have h := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).hasFDerivAt.comp
        y1 h2.differentiableAt.hasFDerivAt
      show fderiv ℝ ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i) ∘ test2) y1
        (planeDir d') = _
      rw [h.fderiv]
      rfl
    have hnat := collar_natural hD (dict.endIdx true) hW'o hy1 (by rw [← hzdef]; exact hzW')
      hσ (by rw [← hzdef]; exact hσz) hright hσm (test2 y1)
      (fun d' i => fderiv ℝ (fun w => test2 w i) y1 (planeDir d'))
    rw [← hzdef] at hnat
    have hop : (D.op (D.endData (dict.endIdx true)).chartIdx).applySmooth coretest z =
        (D.endData (dict.endIdx true)).tgtFrame y1 *ᵥ
          (D.endData (dict.endIdx true)).op.applySmooth test2 y1 := by
      unfold ChartFirstOrder.applySmooth
      rw [hval, show (fun d => fderiv ℝ coretest z (planeDir d)) =
        pushJet σ (D.endData (dict.endIdx true)).srcFrame z y1 (test2 y1)
          (fun d' i => fderiv ℝ (fun w => test2 w i) y1 (planeDir d')) from funext hd, ← hdv]
      exact hnat
    have hsame : (D.endData (dict.endIdx true)).op.applySmooth test2 y1 =
        (D.endData (dict.endIdx true)).op.applySmooth testE y1 := by
      unfold ChartFirstOrder.applySmooth
      rw [h2.fderiv, hE.fderiv, hv2, hvE]
    have htf : dict.tgtFrame (D.endData (dict.endIdx true)).chartIdx z
          ((D.op (D.endData (dict.endIdx true)).chartIdx).applySmooth coretest z) =
        dict.endTgtFrame true y1 ((D.endData (dict.endIdx true)).op.applySmooth testE y1) := by
      rw [hop, hsame]
      have h := dict.collar_tgt true y1 hy1
        ((D.endData (dict.endIdx true)).op.applySmooth testE y1)
      rw [← hzdef] at h
      rw [← h]
      exact (dict.tgtFrame (D.endData (dict.endIdx true)).chartIdx z).apply_symm_apply _
    have kc : (X.toCoords x0 (X.liftMap (dict.lift (D.endData (dict.endIdx true)).chartIdx z))
          (dict.tgtFrame (D.endData (dict.endIdx true)).chartIdx z
            ((D.op (D.endData (dict.endIdx true)).chartIdx).applySmooth coretest z)) :
          X.target.E) =
        floerPrincipalValue C .trajectory x0
          (floerTS (dict.lift (D.endData (dict.endIdx true)).chartIdx z)) 0
          (fderiv ℝ (X.localMap x0)
            (floerTS (dict.lift (D.endData (dict.endIdx true)).chartIdx z))) A
          (floerTS (dict.liftDeriv (D.endData (dict.endIdx true)).chartIdx z (planeDir 0))) := by
      exact hC.2.1 (D.endData (dict.endIdx true)).chartIdx z hpunct Pc hPc 0 A
    have ke : (X.toCoords x0 (X.liftMap y1) (dict.endTgtFrame true y1
          ((D.endData (dict.endIdx true)).op.applySmooth testE y1)) : X.target.E) =
        floerPrincipalValue C .trajectory x0 (floerTS y1) 0
          (fderiv ℝ (X.localMap x0) (floerTS y1)) A (floerTS (planeDir 0)) :=
      hC.2.2 true y1 hystrip P hPmem 0 A
    have hLHS : (X.toCoords x0 (X.liftMap (dict.lift (D.endData (dict.endIdx true)).chartIdx z))
          (dict.tgtFrame (D.endData (dict.endIdx true)).chartIdx z
            ((D.op (D.endData (dict.endIdx true)).chartIdx).applySmooth coretest z)) :
          X.target.E) =
        X.toCoords x0 (X.liftMap y1) (dict.endTgtFrame true y1
          ((D.endData (dict.endIdx true)).op.applySmooth testE y1)) := by
      rw [htf]
      exact congrArg (fun q : X.target.M => (X.toCoords x0 q (dict.endTgtFrame true y1
        ((D.endData (dict.endIdx true)).op.applySmooth testE y1)) : X.target.E))
        (hlm.trans hx0)
    have h := kc.symm.trans (hLHS.trans ke)
    rw [hPV, hPV] at h
    have hJ1 : (floerTS (dict.lift (D.endData (dict.endIdx true)).chartIdx z)).2 =
        (floerTS y1).2 := by
      rw [hn]
      simp [floerTS, planeDir]
    have hJ2 : X.localMap x0 (floerTS (dict.lift (D.endData (dict.endIdx true)).chartIdx z)) =
        X.localMap x0 (floerTS y1) := by
      show X.localChart x0 (X.liftMap (dict.lift (D.endData (dict.endIdx true)).chartIdx z)) =
        X.localChart x0 (X.liftMap y1)
      rw [hlm, hx0]
    rw [hJ1, hJ2] at h
    exact h
  obtain ⟨e0, he0⟩ := exists_ne (0 : X.target.E)
  obtain ⟨q, hq⟩ : ∃ q : ℝ × ℝ, q =
      floerTS (dict.liftDeriv (D.endData (dict.endIdx true)).chartIdx z (planeDir 0)) -
        floerTS (planeDir 0) := ⟨_, rfl⟩
  have hq0 : q.1 ^ 2 + q.2 ^ 2 ≠ 0 := by
    intro h
    have h1 : q.1 = 0 := by nlinarith [sq_nonneg q.1, sq_nonneg q.2]
    have h2 : q.2 = 0 := by nlinarith [sq_nonneg q.1, sq_nonneg q.2]
    have h3 : q = 0 := Prod.ext h1 h2
    rw [hq, sub_eq_zero] at h3
    apply hskew
    ext i
    fin_cases i
    · exact congrArg Prod.fst h3
    · exact congrArg Prod.snd h3
  let φ : (ℝ × ℝ) →L[ℝ] ℝ := (q.1 / (q.1 ^ 2 + q.2 ^ 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (q.2 / (q.1 ^ 2 + q.2 ^ 2)) • ContinuousLinearMap.snd ℝ ℝ ℝ
  have h1 : φ q = 1 := by
    show q.1 / (q.1 ^ 2 + q.2 ^ 2) * q.1 + q.2 / (q.1 ^ 2 + q.2 ^ 2) * q.2 = 1
    field_simp
    ring
  have h2 : φ (cylinderRotation q) = 0 := by
    show q.1 / (q.1 ^ 2 + q.2 ^ 2) * q.2 + q.2 / (q.1 ^ 2 + q.2 ^ 2) * (-q.1) = 0
    ring
  have h3 : cylinderProject (X.complexAt (floerTS y1).2 x0 (X.localMap x0 (floerTS y1)))
      (φ.smulRight e0) q = 0 := by
    rw [hq, map_sub, hfinal (φ.smulRight e0), sub_self]
  have h4 : cylinderProject (X.complexAt (floerTS y1).2 x0 (X.localMap x0 (floerTS y1)))
      (φ.smulRight e0) q = (1 / 2 : ℝ) • e0 := by
    simp [cylinderProject, h1, h2]
  rw [h4] at h3
  exact he0 ((smul_eq_zero.1 h3).resolve_left (by norm_num))

/-- The two hypotheses of `FloerDerivativeWeakBridge` on `D` and `d` are contradictory when the
target has positive dimension, so the statement asserts nothing there. -/
theorem weakBridge_vacuous (x : FloerOperatorDatum) [Nontrivial x.raw.target.E]
    (C : FloerConnectionData x.raw) (ι : Type) [Fintype ι] [DecidableEq ι]
    (D : CylindricalEllipticData ι) (d : FloerEL04Dictionary x.raw D) (δb : ℝ)
    (hD : D.Admissible x.raw.k δb x.raw.δ) (hm : d.MatchesDerivative C) : False :=
  matches_false d hD C hm

/-! ## `FloerEL04Bridge`: the target uniqueness fails -/

section Bridge2

open MeasureTheory
open ImplicitAtlas.Impl.Full.EL.PuncturedTargetRegression
  (tgtSections_ae_zero_of_tgtNorm_eq_zero puncturedSobolevNorm_nonneg' endSobolevNormVec_nonneg')
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap
  (exists_cutoff)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp
  (smoothWordWeak)
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.RieszKernel (chartWordDeriv)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization
  (gluedTopology continuousOn_chart_symm t2Space_glued)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Regularity
  (change_mem)
open scoped ENNReal NNReal

attribute [local instance] CylindricalFredholmRealization.normedS
  CylindricalFredholmRealization.spaceS CylindricalFredholmRealization.normedT
  CylindricalFredholmRealization.spaceT

theorem ae_zsmul_periodic {α : Type*} {ζ : PlaneCoord → α} (h : IsPeriodicAE ζ) :
    ∀ᵐ y : PlaneCoord, ∀ m : ℤ, ζ (y + (m : ℝ) • planeDir 0) = ζ y := by
  have shift : ∀ c : PlaneCoord, ∀ᵐ y : PlaneCoord, ζ (y + c + planeDir 0) = ζ (y + c) :=
    fun c => (measurePreserving_add_right volume c).quasiMeasurePreserving.ae h
  rw [ae_all_iff]
  intro m
  induction m using Int.induction_on with
  | hz => exact Filter.Eventually.of_forall fun y => by simp
  | hp n ih =>
    filter_upwards [shift (((n : ℤ) : ℝ) • planeDir 0), ih] with y h1 h2
    rw [← h2, ← h1]
    congr 1
    push_cast
    module
  | hn n ih =>
    filter_upwards [shift (((-(n : ℤ) - 1 : ℤ) : ℝ) • planeDir 0), ih] with y h1 h2
    rw [← h2, ← h1]
    congr 1
    push_cast
    module

theorem chartWordDeriv_zero_of_eventually {F : PlaneCoord → ℝ} {y : PlaneCoord}
    (h : F =ᶠ[𝓝 y] 0) : ∀ w : List PlaneCoord, chartWordDeriv w F =ᶠ[𝓝 y] 0
  | [] => h
  | v :: w => by
      filter_upwards [(chartWordDeriv_zero_of_eventually h w).eventuallyEq_nhds] with z hz
      show fderiv ℝ (chartWordDeriv w F) z v = 0
      rw [hz.fderiv_eq, show (0 : PlaneCoord → ℝ) = fun _ => 0 from rfl, fderiv_const_apply]
      rfl

theorem hasCompactSupport_chartWordDeriv {F : PlaneCoord → ℝ} (h : HasCompactSupport F) :
    ∀ w : List PlaneCoord, HasCompactSupport (chartWordDeriv w F)
  | [] => h
  | v :: w => (hasCompactSupport_chartWordDeriv h w).fderiv_apply (𝕜 := ℝ) v

theorem word_congr {U : Set PlaneCoord} {f f' : PlaneCoord → ℝ}
    (h : f =ᵐ[volume.restrict U] f') : ∀ (w : List PlaneCoord) (g : PlaneCoord → ℝ),
    chartWeakDerivWord U w f' g → chartWeakDerivWord U w f g
  | [], _, hg => h.trans hg
  | _ :: w, _, ⟨k, hk, hd⟩ => ⟨k, word_congr h w k hk, hd⟩

theorem isChartSobolev_of_contDiffOn {U O K : Set PlaneCoord} (hU : IsOpen U) (hO : IsOpen O)
    (hK : IsCompact K) (hUK : U ⊆ K) (hKO : K ⊆ O) {f : PlaneCoord → ℝ}
    (hf : ContDiffOn ℝ ∞ f O) (k : ℕ) : IsChartSobolev U k 2 f := by
  obtain ⟨χ, hχ, W, -, hKW, h1⟩ := exists_cutoff hK hO hKO
  let F : PlaneCoord → ℝ := fun y => χ y * f y
  have hχs : ContDiff ℝ ∞ χ := contDiff_infty.2 hχ.1
  have hF : ContDiff ℝ ∞ F := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ O
    · exact hχs.contDiffAt.mul (hf.contDiffAt (hO.mem_nhds hy))
    · have h0 : χ =ᶠ[𝓝 y] 0 := not_mem_tsupport_iff_eventuallyEq.1 (fun h => hy (hχ.2.2 h))
      refine ContDiffAt.congr_of_eventuallyEq (f := fun _ => (0 : ℝ)) contDiffAt_const ?_
      filter_upwards [h0] with z hz
      simp [F, hz]
  have hFc : HasCompactSupport F := hχ.2.1.mul_right
  have hae : f =ᵐ[volume.restrict U] F := by
    refine ae_restrict_of_forall_mem hU.measurableSet fun y hy => ?_
    have : χ y = 1 := h1 (hKW (hUK hy))
    simp [F, this]
  refine ⟨fun ab => chartWordDeriv (chartDirectionWord ab) F, fun ab _ => ?_⟩
  obtain ⟨hs, hw⟩ := smoothWordWeak hU hF (chartDirectionWord ab)
  exact ⟨word_congr hae _ _ hw,
    (hs.continuous.memℒp_of_hasCompactSupport
      (hasCompactSupport_chartWordDeriv hFc _)).restrict U⟩

theorem isEndSobolev_of_smooth {r : CylinderRegion} {F : PlaneCoord → ℝ} (hF : ContDiff ℝ ∞ F)
    (hper : ∀ y, F (y + planeDir 0) = F y) {K : Set PlaneCoord} (hK : IsCompact K)
    (h0 : ∀ y ∈ r.period, y ∉ K → F =ᶠ[𝓝 y] 0) (k : ℕ) : IsEndSobolev r k F := by
  refine ⟨Filter.Eventually.of_forall hper,
    fun ab => chartWordDeriv (chartDirectionWord ab) F, fun ab _ => ?_⟩
  obtain ⟨hs, hw⟩ := smoothWordWeak r.isOpen_strip hF (chartDirectionWord ab)
  refine ⟨hw, ?_⟩
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hs.continuous.continuousOn
  have hle : ∫⁻ y in r.period,
        (‖chartWordDeriv (chartDirectionWord ab) F y‖₊ : ℝ≥0∞) ^ (2 : ℝ) ≤
      ∫⁻ y in r.period, K.indicator (fun _ => (ENNReal.ofReal M) ^ (2 : ℝ)) y := by
    refine setLIntegral_mono (measurable_const.indicator hK.measurableSet) fun y hy => ?_
    by_cases hyK : y ∈ K
    · rw [Set.indicator_of_mem hyK]
      refine ENNReal.rpow_le_rpow ?_ (by norm_num)
      rw [← ENNReal.ofReal_coe_nnreal, coe_nnnorm]
      exact ENNReal.ofReal_le_ofReal (hM y hyK)
    · have h := (chartWordDeriv_zero_of_eventually (h0 y hy hyK)
        (chartDirectionWord ab)).self_of_nhds
      simp [h]
  refine lt_of_le_of_lt (hle.trans (setLIntegral_le_lintegral _ _)) ?_
  rw [lintegral_indicator_const hK.measurableSet]
  exact ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top) hK.measure_lt_top

theorem end_L2 {r : CylinderRegion} {k : ℕ} {f : PlaneCoord → ℝ} (hk : 1 ≤ k)
    (hf : IsEndSobolev r k f) {B : Set PlaneCoord} (hB : B ⊆ r.period ∩ r.strip) :
    Memℒp f 2 (volume.restrict B) ∧
      (eLpNorm f 2 (volume.restrict B)).toReal ≤ endSobolevNorm r k f := by
  obtain ⟨-, G, hG⟩ := hf
  have h00 : ((0, 0) : ℕ × ℕ) ∈ chartMultiIndices k := by
    simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega
  have h10 : ((1, 0) : ℕ × ℕ) ∈ chartMultiIndices k := by
    simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega
  have hfm : AEStronglyMeasurable f (volume.restrict r.strip) := by
    have h1 : chartWeakDerivWord r.strip [planeDir 0] f (G (1, 0)) := (hG (1, 0) h10).1
    obtain ⟨g, h2, h3⟩ := h1
    exact h3.1.aestronglyMeasurable.congr (h2 : f =ᵐ[volume.restrict r.strip] g).symm
  have hfmB : AEStronglyMeasurable f (volume.restrict B) :=
    hfm.mono_measure (Measure.restrict_mono (hB.trans Set.inter_subset_right) le_rfl)
  have hfin : endJetNormPow r k G ≠ ⊤ := (ENNReal.sum_lt_top.2 fun ab hab => (hG ab hab).2).ne
  obtain ⟨N, hN⟩ : ∃ N, N = ⨅ (G : ℕ × ℕ → PlaneCoord → ℝ) (_ : HasEndWeakJet r k f G),
    endJetNormPow r k G := ⟨_, rfl⟩
  have hNtop : N ≠ ⊤ := by
    rw [hN]
    exact (lt_of_le_of_lt (iInf₂_le G hG) hfin.lt_top).ne
  have hle : ∫⁻ x in B, (‖f x‖₊ : ℝ≥0∞) ^ (2 : ℝ) ≤ N := by
    rw [hN]
    refine le_iInf₂ fun G' hG' => ?_
    have h1 : f =ᵐ[volume.restrict r.strip] G' (0, 0) := (hG' _ h00).1
    have h2 : f =ᵐ[volume.restrict B] G' (0, 0) :=
      ae_restrict_of_ae_restrict_of_subset (hB.trans Set.inter_subset_right) h1
    calc ∫⁻ x in B, (‖f x‖₊ : ℝ≥0∞) ^ (2 : ℝ)
        = ∫⁻ x in B, (‖G' (0, 0) x‖₊ : ℝ≥0∞) ^ (2 : ℝ) :=
          lintegral_congr_ae (h2.mono fun x hx => by simp only [hx])
      _ ≤ ∫⁻ x in r.period, (‖G' (0, 0) x‖₊ : ℝ≥0∞) ^ (2 : ℝ) :=
          lintegral_mono_set (hB.trans Set.inter_subset_left)
      _ ≤ endJetNormPow r k G' := Finset.single_le_sum
          (f := fun ab => ∫⁻ x in r.period, (‖G' ab x‖₊ : ℝ≥0∞) ^ (2 : ℝ))
          (fun _ _ => zero_le _) h00
  have he : eLpNorm f 2 (volume.restrict B) ≤ N ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_nnnorm two_ne_zero ENNReal.two_ne_top]
    simp only [ENNReal.toReal_ofNat]
    exact ENNReal.rpow_le_rpow hle (by norm_num)
  have htop : N ^ (1 / 2 : ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hNtop
  refine ⟨⟨hfmB, lt_of_le_of_lt he htop.lt_top⟩, ?_⟩
  unfold endSobolevNorm
  rw [← hN]
  exact ENNReal.toReal_mono htop he

theorem rel_ae_end {k : ℕ} {δb δm : ℝ} (hD : D.Admissible k δb δm)
    (r : CylindricalFredholmRealization D k δb δm) (x : r.Xt) (t t' : TgtTuple D)
    (h : r.relT x t) (h' : r.relT x t') (e : D.E) :
    t.2 e =ᵐ[volume.restrict (D.endData e).region.strip] t'.2 e := by
  have h0 := r.isRealizationT.rel_add _ _ _ _ h (r.isRealizationT.rel_smul (-1) _ _ h')
  have hx : x + (-1 : ℝ) • x = 0 := by rw [neg_one_smul, add_neg_cancel]
  rw [hx] at h0
  have hn := r.isRealizationT.norm_rep _ _ h0
  rw [norm_zero] at hn
  have h1 := (tgtSections_ae_zero_of_tgtNorm_eq_zero hD
    (r.isRealizationT.rep_mem _ _ h0) hn.symm).2 e
  filter_upwards [h1] with y hy
  have hy' : t.2 e y + (-1 : ℝ) • t'.2 e y = 0 := hy
  rw [neg_one_smul, ← sub_eq_add_neg, sub_eq_zero] at hy'
  exact hy'

theorem chartSection_smooth_target {k : ℕ} {δb δm : ℝ} (hD : D.Admissible k δb δm) (a : D.A)
    {T : BundleCocycle D.S ι} (hT : T.IsSmooth)
    {h : PlaneCoord → ι → ℝ} (hh : ∀ i (m : ℕ), ContDiff ℝ m (fun w => h w i))
    {y : PlaneCoord} {r : ℝ} (hsub : Metric.closedBall y r ⊆ (D.S.chart a).target)
    (h0 : ∀ w ∉ Metric.closedBall y r, h w = 0) (c : D.A) (m : ℕ) :
    ContDiffOn ℝ m (chartSection D a T h c) (D.S.chart c).target := by
  refine fun z hz => ?_
  refine ContDiffAt.contDiffWithinAt ?_
  letI := gluedTopology D.S
  have : T2Space D.Surf := t2Space_glued D.S hD.openOverlaps hD.smoothAtlas hD.separatedAtlas
  set K := (D.S.chart a).symm '' Metric.closedBall y r with hK
  have hKc : IsCompact K := (isCompact_closedBall y r).image_of_continuousOn
    ((continuousOn_chart_symm D.S a).mono hsub)
  by_cases hzK : (D.S.chart c).symm z ∈ K
  · have hza : (D.S.chart c).symm z ∈ (D.S.chart a).source := by
      obtain ⟨w, hw, e⟩ := hzK
      rw [← e]
      exact (D.S.chart a).map_target (hsub hw)
    have hzo : z ∈ D.S.overlap c a := by
      unfold ChartSystem.overlap
      rw [PartialEquiv.trans_source]
      exact ⟨hz, hza⟩
    have hφ : ContDiffAt ℝ m (D.S.change c a) z :=
      (hD.smoothAtlas m c a).contDiffAt ((hD.openOverlaps c a).mem_nhds hzo)
    refine ContDiffAt.congr_of_eventuallyEq (f := fun z' =>
      T.trans a c ((D.S.chart a).symm (D.S.change c a z')) *ᵥ h (D.S.change c a z')) ?_ ?_
    · refine contDiffAt_pi.2 fun i => ?_
      show ContDiffAt ℝ m (fun z' => ∑ j,
        T.trans a c ((D.S.chart a).symm (D.S.change c a z')) i j * h (D.S.change c a z') j) z
      refine ContDiffAt.sum fun j _ => ContDiffAt.mul ?_ ((hh j m).contDiffAt.comp z hφ)
      have h1 := (hT m a c).contDiffAt
        ((hD.openOverlaps a c).mem_nhds (change_mem D.S c a hzo).1)
      exact (contDiffAt_pi.1 (contDiffAt_pi.1 h1 i) j).comp z hφ
    · filter_upwards [(hD.openOverlaps c a).mem_nhds hzo] with z' hz'
      have hz'a := (overlap_target hz').2
      have e : (D.S.chart a).symm (D.S.change c a z') = (D.S.chart c).symm z' :=
        (D.S.chart a).left_inv hz'a
      unfold chartSection
      rw [if_pos hz'a, e]
      rfl
  · have hopen : IsOpen ((D.S.chart c).target ∩ (D.S.chart c).symm ⁻¹' Kᶜ) :=
      (continuousOn_chart_symm D.S c).isOpen_inter_preimage (D.S.isOpen_target c)
        hKc.isClosed.isOpen_compl
    refine ContDiffAt.congr_of_eventuallyEq (f := fun _ => (0 : ι → ℝ)) contDiffAt_const ?_
    filter_upwards [hopen.mem_nhds ⟨hz, hzK⟩] with z' hz'
    unfold chartSection
    split
    · rename_i hz'a
      have hh0 : h (D.S.chart a ((D.S.chart c).symm z')) = 0 :=
        h0 _ fun hmem => hz'.2 ⟨_, hmem, (D.S.chart a).left_inv hz'a⟩
      rw [hh0, mulVec_zero]
    · rfl

set_option maxHeartbeats 4000000 in
/-- `FloerEL04Bridge` is false as soon as one smooth presentation with its realization and models
exists on a target of positive dimension: a form in the Floer target that corresponds to a
realized EL04 target vanishes on part of the collar, so the isomorphism is not unique. -/
theorem bridge_false (h : FloerEL04Bridge) (x : FloerOperatorDatum) [Nontrivial x.raw.target.E]
    (ι : Type) [Fintype ι] [DecidableEq ι] (D : CylindricalEllipticData ι)
    (dict : FloerEL04Dictionary x.raw D) (δb : ℝ) (hD : D.Admissible x.raw.k δb x.raw.δ)
    (r : CylindricalFredholmRealization D x.raw.k δb x.raw.δ)
    (Ws Wt : Type) [NormedAddCommGroup Ws] [NormedSpace ℝ Ws] [NormedAddCommGroup Wt]
    [NormedSpace ℝ Wt] (ms : FloerSourceModel x Ws) (mt : FloerTargetModel x Wt) : False := by
  haveI : FiniteDimensional ℝ x.raw.target.E := x.raw.target.σ.finite
  classical
  obtain ⟨-, e, he, huniq⟩ := h x ι D dict δb hD r Ws Wt ms mt
  obtain ⟨y1, hy1, hskew⟩ := exists_collar_skew dict hD
  obtain ⟨w, ε, -, hε, -, hrest⟩ := (hD.ends (dict.endIdx true)).collar_gluing
  obtain ⟨hcol, -, hsmooth, hbij, hinj, -, hsfT, -, -, -, hpT, -, -⟩ := hrest
  have hreg : (D.endData (dict.endIdx true)).region =
      CylinderRegion.positive (D.endData (dict.endIdx true)).start := by
    unfold CylindricalEnd.region
    rw [dict.positive_end]
    rfl
  have hid := fun y (hy : y ∈ (D.endData (dict.endIdx true)).collar) =>
    liftDeriv_comp dict hD true hy
  have hcp := fun y (hy : y ∈ (D.endData (dict.endIdx true)).collar) =>
    collar_punctured hD (dict.endIdx true) hy
  have hclift := dict.collar_lift true
  obtain ⟨en, hen⟩ : ∃ en, en = D.endData (dict.endIdx true) := ⟨_, rfl⟩
  rw [← hen] at hy1 hskew hcol hsmooth hbij hinj hsfT hpT hreg hid hcp hclift
  have hctgt : ∀ y ∈ en.collar, ∀ v : ι → ℝ,
      (dict.tgtFrame en.chartIdx (en.change y)).symm (dict.endTgtFrame true y v) =
        en.tgtFrame y *ᵥ v := by
    rw [hen]
    exact dict.collar_tgt true
  have hext : en.collar ⊆ en.region.extCollarStrip w ε := by
    rw [hcol]
    exact CylinderRegion.collarStrip_subset_extCollarStrip _ hε
  have hinv : ∀ y ∈ en.collar, ∀ t : ℝ, y + t • planeDir 0 ∈ en.collar := fun y hy t => by
    rw [hcol] at hy ⊢
    exact ⟨by rw [CylinderRegion.distance_add_period]; exact hy.1,
      by rw [CylinderRegion.distance_add_period]; exact hy.2⟩
  have hcper : ∀ y ∈ en.collar, ∀ m : ℤ,
      en.change (y + (m : ℝ) • planeDir 0) = en.change y := fun y hy m =>
    (hinj _ (hext (hinv y hy _)) _ (hext hy)).2 ⟨m, rfl⟩
  have hdiff : ∀ y ∈ en.collar, HasFDerivAt en.change (fderiv ℝ en.change y) y := fun y hy =>
    ((((hsmooth 1).mono hext).contDiffAt (en.isOpen_collar.mem_nhds hy)).differentiableAt
      (by exact_mod_cast le_refl (1 : ℕ))).hasFDerivAt
  have hfdper : ∀ y ∈ en.collar, ∀ m : ℤ,
      fderiv ℝ en.change (y + (m : ℝ) • planeDir 0) = fderiv ℝ en.change y := by
    intro y hy m
    have h1 := (hdiff _ (hinv y hy (m : ℝ))).comp y
      ((hasFDerivAt_id y).add_const ((m : ℝ) • planeDir 0))
    rw [ContinuousLinearMap.comp_id] at h1
    have h2 : en.change =ᶠ[𝓝 y] (en.change ∘ fun u => id u + (m : ℝ) • planeDir 0) := by
      filter_upwards [en.isOpen_collar.mem_nhds hy] with u hu
      exact (hcper u hu m).symm
    exact (h1.congr_of_eventuallyEq h2).fderiv.symm
  have hO : IsOpen (en.collar ∩
      (fun y => fderiv ℝ en.change y (planeDir 0)) ⁻¹' {planeDir 0}ᶜ) :=
    ((((hsmooth 1).mono hext).continuousOn_fderiv_of_isOpen en.isOpen_collar
      (by exact_mod_cast le_refl (1 : ℕ))).clm_apply continuousOn_const).isOpen_inter_preimage
        en.isOpen_collar isOpen_compl_singleton
  have hy1O : fderiv ℝ en.change y1 (planeDir 0) ≠ planeDir 0 := by
    intro h0
    have h1 := congrArg (fun L : PlaneCoord →L[ℝ] PlaneCoord => L (planeDir 0)) (hid y1 hy1)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1
    rw [h0] at h1
    exact hskew h1
  have hcoord : ∀ (u : PlaneCoord) (c : ℝ), (u + c • planeDir 0) 0 = u 0 + c := by
    intro u c
    simp [planeDir]
  obtain ⟨y2, hy2c, hy2O, hy20, hy21⟩ : ∃ y2 ∈ en.collar,
      fderiv ℝ en.change y2 (planeDir 0) ≠ planeDir 0 ∧ 0 < y2 0 ∧ y2 0 < 1 := by
    obtain ⟨β, hβ, hball⟩ := Metric.isOpen_iff.1 hO y1 ⟨hy1, hy1O⟩
    obtain ⟨t, ht, hfr⟩ : ∃ t : ℝ, |t| < β ∧ 0 < Int.fract (y1 0 + t) := by
      by_cases h0 : Int.fract (y1 0) = 0
      · have ht0 : 0 < min (β / 2) (1 / 2 : ℝ) := lt_min (by positivity) (by norm_num)
        have ht1 : min (β / 2) (1 / 2 : ℝ) < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
        refine ⟨min (β / 2) (1 / 2), ?_, ?_⟩
        · rw [abs_of_pos ht0]
          exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
        · have hfl := Int.floor_add_fract (y1 0)
          rw [h0, add_zero] at hfl
          have : Int.fract (y1 0 + min (β / 2) (1 / 2)) = min (β / 2) (1 / 2) := by
            rw [Int.fract_eq_iff]
            refine ⟨ht0.le, ht1, ⌊y1 0⌋, ?_⟩
            rw [hfl]
            ring
          rw [this]
          exact ht0
      · refine ⟨0, by simpa using hβ, ?_⟩
        rw [add_zero]
        exact lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm h0)
    have hmem : y1 + t • planeDir 0 ∈ Metric.ball y1 β := by
      have hn : ‖(planeDir 0 : PlaneCoord)‖ = 1 := by simp [planeDir]
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hn, mul_one,
        Real.norm_eq_abs]
      exact ht
    obtain ⟨hc, hne⟩ := hball hmem
    have h30 : (y1 + t • planeDir 0 + ((-⌊y1 0 + t⌋ : ℤ) : ℝ) • planeDir 0) 0 =
        Int.fract (y1 0 + t) := by
      rw [hcoord, hcoord, Int.fract]
      push_cast
      ring
    refine ⟨y1 + t • planeDir 0 + ((-⌊y1 0 + t⌋ : ℤ) : ℝ) • planeDir 0, hinv _ hc _, ?_, ?_, ?_⟩
    · rw [hfdper _ hc]
      exact hne
    · rw [h30]
      exact hfr
    · rw [h30]
      exact Int.fract_lt_one _
  obtain ⟨W, W', σ, hWo, hW'o, hyW, hWU, hσ, hmaps, hmapsσ, hleft, hright⟩ :=
    local_inverse (f := en.change) en.isOpen_collar (fun m => (hsmooth m).mono hext)
      (fun y hy => hbij y (hext hy)) hy2c
  obtain ⟨z1, hz1⟩ : ∃ z1, z1 = en.change y2 := ⟨_, rfl⟩
  have hz1W : z1 ∈ W' := hz1 ▸ hmaps hyW
  obtain ⟨ρ, hρ, hρW⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hW'o.mem_nhds hz1W)
  obtain ⟨ψ, hψs, hψ1, hψ0⟩ := exists_bump z1 hρ
  obtain ⟨e0, he0⟩ := exists_ne (0 : x.raw.target.E)
  obtain ⟨c0, hc0⟩ : ∃ c0, c0 = (dict.endTgtFrame true y2).symm e0 := ⟨_, rfl⟩
  have hc0ne : c0 ≠ 0 := by
    rw [hc0]
    exact fun h0 => he0 ((dict.endTgtFrame true y2).symm.map_eq_zero_iff.1 h0)
  obtain ⟨i, hi⟩ : ∃ i, c0 i ≠ 0 := Function.ne_iff.1 hc0ne
  let hfun : PlaneCoord → ι → ℝ := fun z =>
    if z ∈ W' then ψ z • (en.tgtFrame (σ z) *ᵥ c0) else 0
  let g : PlaneCoord → ι → ℝ := fun y => if y ∈ en.collar then ψ (en.change y) • c0 else 0
  have hsub : Metric.closedBall z1 ρ ⊆ (D.S.chart en.chartIdx).target := by
    intro z hz
    have hzW := hρW hz
    rw [← hright z hzW]
    exact en.change_mem _ (hWU (hmapsσ hzW))
  have hfun0 : ∀ z ∉ Metric.closedBall z1 ρ, hfun z = 0 := by
    intro z hz
    show (if z ∈ W' then ψ z • (en.tgtFrame (σ z) *ᵥ c0) else 0) = 0
    split
    · rw [hψ0 z hz, zero_smul]
    · rfl
  have hfuns : ∀ j (m : ℕ), ContDiff ℝ m (fun z => hfun z j) := by
    intro j m
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ W'
    · have hz' : σ z ∈ en.collar := hWU (hmapsσ hz)
      have hT : ContDiffAt ℝ m (fun u => fun a b => en.tgtFrame (σ u) a b) z :=
        (((hsfT m).mono hext).contDiffAt (en.isOpen_collar.mem_nhds hz')).comp z
          ((hσ m).contDiffAt (hW'o.mem_nhds hz))
      have h1 : ContDiffAt ℝ m (fun u => ψ u * ∑ b, en.tgtFrame (σ u) j b * c0 b) z :=
        (hψs m).contDiffAt.mul (ContDiffAt.sum fun b _ =>
          (contDiffAt_pi.1 (contDiffAt_pi.1 hT j) b).mul contDiffAt_const)
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [hW'o.mem_nhds hz] with u hu
      show (if u ∈ W' then ψ u • (en.tgtFrame (σ u) *ᵥ c0) else 0) j = _
      rw [if_pos hu]
      rfl
    · have hz' : z ∉ Metric.closedBall z1 ρ := fun h => hz (hρW h)
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [Metric.isClosed_ball.isOpen_compl.mem_nhds hz'] with u hu
      rw [hfun0 u hu]
      rfl
  have hgC : ∃ C : Set PlaneCoord, IsClosed C ∧ C ⊆ en.collar ∧ ∀ y ∉ C, g y = 0 := by
    have hK2 : IsCompact (σ '' Metric.closedBall z1 ρ) :=
      (isCompact_closedBall z1 ρ).image_of_continuousOn ((hσ 0).continuousOn.mono hρW)
    have hKd := hK2.image en.region.continuous_distance
    refine ⟨en.region.distance ⁻¹' (en.region.distance '' (σ '' Metric.closedBall z1 ρ)),
      hKd.isClosed.preimage en.region.continuous_distance, ?_, ?_⟩
    · rintro y ⟨u, ⟨z, hz, rfl⟩, hu⟩
      have h1 : σ z ∈ en.collar := hWU (hmapsσ (hρW hz))
      rw [hcol] at h1 ⊢
      exact ⟨hu ▸ h1.1, hu ▸ h1.2⟩
    · intro y hy
      show (if y ∈ en.collar then ψ (en.change y) • c0 else 0) = 0
      split
      · rename_i hyc
        by_cases hb : en.change y ∈ Metric.closedBall z1 ρ
        · have hw' := hρW hb
          have h1 : σ (en.change y) ∈ en.collar := hWU (hmapsσ hw')
          obtain ⟨m, hm⟩ := (hinj y (hext hyc) _ (hext h1)).1 (hright _ hw').symm
          refine absurd ?_ hy
          refine ⟨σ (en.change y), ⟨_, hb, rfl⟩, ?_⟩
          have h2 := congrArg en.region.distance hm
          rw [CylinderRegion.distance_add_period] at h2
          exact h2.symm
        · rw [hψ0 _ hb, zero_smul]
      · rfl
  obtain ⟨C, hCc, hCsub, hC0⟩ := hgC
  have hgper : ∀ y, g (y + planeDir 0) = g y := by
    intro y
    have h1 : (1 : ℝ) • (planeDir 0 : PlaneCoord) = planeDir 0 := one_smul _ _
    by_cases hy : y ∈ en.collar
    · have hy' : y + planeDir 0 ∈ en.collar := h1 ▸ hinv y hy 1
      have hc : en.change (y + planeDir 0) = en.change y := by
        have := hcper y hy 1
        rwa [Int.cast_one, h1] at this
      show (if _ then _ else _) = if _ then _ else _
      rw [if_pos hy', if_pos hy, hc]
    · have hy' : y + planeDir 0 ∉ en.collar := by
        intro h2
        have := hinv _ h2 (-1)
        rw [neg_one_smul, add_neg_cancel_right] at this
        exact hy this
      show (if _ then _ else _) = if _ then _ else _
      rw [if_neg hy', if_neg hy]
  have hgs : ∀ j, ContDiff ℝ ∞ (fun y => g y j) := by
    intro j
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ en.collar
    · have hc : ContDiffAt ℝ ∞ en.change y := by
        refine contDiffAt_infty.2 fun m => ?_
        exact ((hsmooth m).mono hext).contDiffAt (en.isOpen_collar.mem_nhds hy)
      have h1 : ContDiffAt ℝ ∞ (fun u => ψ (en.change u) * c0 j) y :=
        ((contDiff_infty.2 hψs).contDiffAt.comp y hc).mul contDiffAt_const
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [en.isOpen_collar.mem_nhds hy] with u hu
      show (if u ∈ en.collar then ψ (en.change u) • c0 else 0) j = _
      rw [if_pos hu]
      rfl
    · have hyC : y ∉ C := fun h => hy (hCsub h)
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hCc.isOpen_compl.mem_nhds hyC] with u hu
      rw [hC0 u hu]
      rfl
  have hTper : ∀ y ∈ en.collar, ∀ m : ℤ,
      en.tgtFrame (y + (m : ℝ) • planeDir 0) = en.tgtFrame y := by
    intro y hy m
    have h1 : ∀ u ∈ en.collar, en.tgtFrame (u + planeDir 0) = en.tgtFrame u :=
      fun u hu => hpT u (hext hu)
    induction m using Int.induction_on with
    | hz => simp
    | hp n ih =>
      have e : y + (((n : ℤ) + 1 : ℤ) : ℝ) • planeDir 0 =
          (y + ((n : ℤ) : ℝ) • planeDir 0) + planeDir 0 := by
        rw [Int.cast_add, Int.cast_one, add_smul, one_smul, add_assoc]
      rw [e, h1 _ (hinv y hy _), ih]
    | hn n ih =>
      have e : (y + ((-(n : ℤ) - 1 : ℤ) : ℝ) • planeDir 0) + planeDir 0 =
          y + ((-(n : ℤ) : ℤ) : ℝ) • planeDir 0 := by
        rw [Int.cast_sub, Int.cast_one, sub_smul, one_smul, add_assoc, sub_add_cancel]
      rw [← h1 _ (hinv y hy _), e, ih]
  obtain ⟨η0, hη0def⟩ : ∃ η0 : TgtTuple D, η0 = (chartSection D en.chartIdx D.tgt hfun,
      fun e' => if e' = dict.endIdx true then g else 0) := ⟨_, rfl⟩
  have hη02 : η0.2 (dict.endIdx true) = g := by
    rw [hη0def]
    exact if_pos rfl
  have hη0 : η0 ∈ tgtSections D x.raw.k δb x.raw.δ := by
    refine ⟨⟨?_, fun a' j => ?_⟩, fun e' j => ?_, fun e' => ?_⟩
    · rw [hη0def]
      exact chartSection_compatible hD _ _ _
    · rw [hη0def]
      refine isChartSobolev_of_contDiffOn (isOpen_puncturedCore hD a') (D.S.isOpen_target a')
        (D.S.relCompact_core a').1 (fun y hy => subset_closure hy.1) (D.S.relCompact_core a').2
        (contDiffOn_infty.2 fun m => ?_) _
      exact contDiffOn_pi.1 (chartSection_smooth_target hD _ hD.smoothTgt hfuns hsub hfun0 a' m) j
    · by_cases he' : e' = dict.endIdx true
      · subst he'
        have hF : (fun y => tgtWeighted D δb x.raw.δ η0 (dict.endIdx true) y j) = fun y =>
            Real.exp (D.endWeight δb x.raw.δ (dict.endIdx true) * en.region.distance y) *
              g y j := by
          funext y
          unfold tgtWeighted
          rw [hη02, ← hen]
          rfl
        rw [hF, ← hen]
        have hbox : IsCompact ((fun p : ℝ × ℝ => p.1 • (planeDir 0 : PlaneCoord) +
            p.2 • (planeDir 1 : PlaneCoord)) ''
            (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc en.start (en.start + w))) :=
          (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
        refine isEndSobolev_of_smooth ?_ ?_ hbox ?_ _
        · refine ContDiff.mul (Real.contDiff_exp.comp (contDiff_const.mul ?_)) (hgs j)
          rw [hreg]
          show ContDiff ℝ ∞ fun y : PlaneCoord => y 1 - en.start
          exact ((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff).sub contDiff_const
        · intro y
          have hd : en.region.distance (y + planeDir 0) = en.region.distance y := by
            have := en.region.distance_add_period y 1
            rwa [one_smul] at this
          rw [hd, hgper]
        · intro y hy hyK
          have hyC : y ∉ C := by
            intro hC
            have hc := hCsub hC
            rw [hcol] at hc
            rw [hreg] at hy hc
            obtain ⟨h1, h2, -⟩ := hy
            have h3 : 0 < y 1 - en.start := hc.1
            have h4 : y 1 - en.start < w := hc.2
            refine hyK ⟨(y 0, y 1), ⟨⟨h1, h2.le⟩, ⟨by linarith, by linarith⟩⟩, ?_⟩
            ext c
            fin_cases c <;> simp [planeDir]
          filter_upwards [hCc.isOpen_compl.mem_nhds hyC] with u hu
          rw [hC0 u hu]
          simp
      · have hF : (fun y => tgtWeighted D δb x.raw.δ η0 e' y j) = fun _ => (0 : ℝ) := by
          funext y
          unfold tgtWeighted
          have : η0.2 e' = 0 := by
            rw [hη0def]
            exact if_neg he'
          rw [this]
          simp
        rw [hF]
        exact isEndSobolev_of_smooth contDiff_const (fun _ => rfl) isCompact_empty
          (fun _ _ _ => Filter.EventuallyEq.rfl) _
    · refine ae_restrict_of_forall_mem (D.endData e').isOpen_collar.measurableSet fun y hy => ?_
      by_cases he' : e' = dict.endIdx true
      · subst he'
        rw [hη02]
        rw [← hen] at hy ⊢
        rw [hη0def]
        have hct := en.change_mem y hy
        show chartSection D en.chartIdx D.tgt hfun en.chartIdx (en.change y) =
          en.tgtFrame y *ᵥ g y
        have hsrc := (D.S.chart en.chartIdx).map_target hct
        unfold chartSection
        rw [if_pos hsrc, D.tgt.trans_self _ _ hsrc, one_mulVec,
          (D.S.chart en.chartIdx).right_inv hct]
        have hg : g y = ψ (en.change y) • c0 := if_pos hy
        rw [hg, mulVec_smul]
        show (if en.change y ∈ W' then ψ (en.change y) • (en.tgtFrame (σ (en.change y)) *ᵥ c0)
          else 0) = _
        split
        · rename_i hw'
          have h1 : σ (en.change y) ∈ en.collar := hWU (hmapsσ hw')
          obtain ⟨m, hm⟩ := (hinj _ (hext h1) y (hext hy)).1 (hright _ hw')
          rw [hm, hTper y hy]
        · rename_i hw'
          rw [hψ0 _ (fun h => hw' (hρW h)), zero_smul]
      · have h2 : η0.2 e' y = 0 := by
          have : η0.2 e' = 0 := by
            rw [hη0def]
            exact if_neg he'
          rw [this]
          rfl
        rw [h2, mulVec_zero, hη0def]
        show chartSection D en.chartIdx D.tgt hfun (D.endData e').chartIdx
          ((D.endData e').change y) = 0
        unfold chartSection
        split
        · rename_i hx
          have hfz : hfun (D.S.chart en.chartIdx ((D.S.chart (D.endData e').chartIdx).symm
              ((D.endData e').change y))) = 0 := by
            refine hfun0 _ fun hb => ?_
            have hw' := hρW hb
            have h1 : (D.S.chart (D.endData e').chartIdx).symm ((D.endData e').change y) ∈
                (D.endData (dict.endIdx true)).filledDiscSurf := by
              rw [← hen]
              refine ⟨_, Or.inr ⟨σ _, hWU (hmapsσ hw'), hright _ hw'⟩, ?_⟩
              exact (D.S.chart en.chartIdx).left_inv hx
            have h3 : (D.S.chart (D.endData e').chartIdx).symm ((D.endData e').change y) ∈
                (D.endData e').filledDiscSurf := ⟨_, Or.inr ⟨y, hy, rfl⟩, rfl⟩
            exact Set.disjoint_left.1 (hD.ends_disjoint (Ne.symm he')) h1 h3
          rw [hfz, mulVec_zero]
        · rfl
  obtain ⟨w0, hw0⟩ := r.isRealizationT.surj η0 hη0
  obtain ⟨B, hB⟩ : ∃ B : Set PlaneCoord, B = (W ∩ en.change ⁻¹' Metric.ball z1 (ρ / 2)) ∩
      (en.collar ∩ (fun y => fderiv ℝ en.change y (planeDir 0)) ⁻¹' {planeDir 0}ᶜ) ∩
      {y | 0 < y 0 ∧ y 0 < 1} := ⟨_, rfl⟩
  have hBo : IsOpen B := by
    rw [hB]
    have h0 : Continuous fun y : PlaneCoord => y 0 := (EuclideanSpace.proj (0 : Fin 2)).continuous
    exact ((((hsmooth 0).continuousOn.mono (hWU.trans hext)).isOpen_inter_preimage hWo
      Metric.isOpen_ball).inter hO).inter
        ((isOpen_lt continuous_const h0).inter (isOpen_lt h0 continuous_const))
  have hy2B : y2 ∈ B := by
    rw [hB]
    refine ⟨⟨⟨hyW, ?_⟩, hy2c, hy2O⟩, hy20, hy21⟩
    show en.change y2 ∈ Metric.ball z1 (ρ / 2)
    rw [← hz1]
    exact Metric.mem_ball_self (by linarith)
  have hBW : B ⊆ W := fun y hy => by rw [hB] at hy; exact hy.1.1.1
  have hBball : ∀ y ∈ B, en.change y ∈ Metric.ball z1 (ρ / 2) := fun y hy => by
    rw [hB] at hy; exact hy.1.1.2
  have hBcol : B ⊆ en.collar := fun y hy => by rw [hB] at hy; exact hy.1.2.1
  have hBne : ∀ y ∈ B, fderiv ℝ en.change y (planeDir 0) ≠ planeDir 0 := fun y hy => by
    rw [hB] at hy; exact hy.1.2.2
  have hBstrip : B ⊆ (D.endData (dict.endIdx true)).region.strip := fun y hy => by
    rw [← hen]
    exact en.collar_sub (hBcol hy)
  have hBper : B ⊆ (D.endData (dict.endIdx true)).region.period ∩
      (D.endData (dict.endIdx true)).region.strip := by
    intro y hy
    refine ⟨?_, hBstrip hy⟩
    have hc := hBcol hy
    rw [hcol, hreg] at hc
    have h3 : 0 < y 1 - en.start := hc.1
    have h01 : 0 < y 0 ∧ y 0 < 1 := by rw [hB] at hy; exact hy.2
    rw [← hen, hreg]
    exact ⟨h01.1.le, h01.2, by linarith⟩
  choose rep hrep using r.isRealizationT.exists_rep
  have hk : 1 ≤ x.raw.k - 1 := by
    have h6 : 6 ≤ x.raw.k := hD.order
    omega
  have hmem : ∀ v : r.Xt, Memℒp (fun y =>
        tgtWeighted D δb x.raw.δ (rep v) (dict.endIdx true) y i) 2 (volume.restrict B) ∧
      (eLpNorm (fun y => tgtWeighted D δb x.raw.δ (rep v) (dict.endIdx true) y i) 2
        (volume.restrict B)).toReal ≤ ‖v‖ := by
    intro v
    have hm := r.isRealizationT.rep_mem v (rep v) (hrep v)
    obtain ⟨h1, h2⟩ := end_L2 hk (hm.2.1 (dict.endIdx true) i) hBper
    refine ⟨h1, h2.trans ?_⟩
    rw [r.isRealizationT.norm_rep v (rep v) (hrep v)]
    have h3 : endSobolevNorm (D.endData (dict.endIdx true)).region (x.raw.k - 1)
          (fun y => tgtWeighted D δb x.raw.δ (rep v) (dict.endIdx true) y i) ≤
        endSobolevNormVec (D.endData (dict.endIdx true)).region (x.raw.k - 1)
          (tgtWeighted D δb x.raw.δ (rep v) (dict.endIdx true)) :=
      Finset.single_le_sum (f := fun j => endSobolevNorm (D.endData (dict.endIdx true)).region
        (x.raw.k - 1) (fun y => tgtWeighted D δb x.raw.δ (rep v) (dict.endIdx true) y j))
        (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ i)
    refine h3.trans (le_trans ?_ (le_add_of_nonneg_left (puncturedSobolevNorm_nonneg' _ _)))
    exact Finset.single_le_sum (f := fun e' => endSobolevNormVec (D.endData e').region
        (x.raw.k - 1) (tgtWeighted D δb x.raw.δ (rep v) e'))
      (fun _ _ => endSobolevNormVec_nonneg' _ _ _) (Finset.mem_univ (dict.endIdx true))
  have hrepB : ∀ (v : r.Xt) (t : TgtTuple D), r.relT v t →
      (fun y => tgtWeighted D δb x.raw.δ (rep v) (dict.endIdx true) y i)
        =ᵐ[volume.restrict B]
      (fun y => tgtWeighted D δb x.raw.δ t (dict.endIdx true) y i) := by
    intro v t ht
    have h1 := ae_restrict_of_ae_restrict_of_subset hBstrip
      (rel_ae_end hD r v (rep v) t (hrep v) ht (dict.endIdx true))
    filter_upwards [h1] with y hy
    unfold tgtWeighted
    rw [hy]
  have hadd : ∀ (v v' : r.Xt),
      (fun y => tgtWeighted D δb x.raw.δ (rep (v + v')) (dict.endIdx true) y i)
        =ᵐ[volume.restrict B]
      (fun y => tgtWeighted D δb x.raw.δ (rep v) (dict.endIdx true) y i) +
        fun y => tgtWeighted D δb x.raw.δ (rep v') (dict.endIdx true) y i := by
    intro v v'
    refine (hrepB _ _ (r.isRealizationT.rel_add _ _ _ _ (hrep v) (hrep v'))).trans
      (Filter.Eventually.of_forall fun y => ?_)
    show Real.exp _ * ((rep v).2 (dict.endIdx true) y i + (rep v').2 (dict.endIdx true) y i) = _
    rw [mul_add]
    rfl
  have hsmul : ∀ (c : ℝ) (v : r.Xt),
      (fun y => tgtWeighted D δb x.raw.δ (rep (c • v)) (dict.endIdx true) y i)
        =ᵐ[volume.restrict B]
      c • fun y => tgtWeighted D δb x.raw.δ (rep v) (dict.endIdx true) y i := by
    intro c v
    refine (hrepB _ _ (r.isRealizationT.rel_smul c _ _ (hrep v))).trans
      (Filter.Eventually.of_forall fun y => ?_)
    show Real.exp _ * (c * (rep v).2 (dict.endIdx true) y i) =
      c * (Real.exp _ * (rep v).2 (dict.endIdx true) y i)
    ring
  let T : r.Xt →ₗ[ℝ] Lp ℝ 2 (volume.restrict B) :=
    { toFun := fun v => (hmem v).1.toLp _
      map_add' := fun v v' =>
        (Memℒp.toLp_congr (hmem (v + v')).1 ((hmem v).1.add (hmem v').1) (hadd v v')).trans
          (Memℒp.toLp_add (hmem v).1 (hmem v').1)
      map_smul' := fun c v =>
        (Memℒp.toLp_congr (hmem (c • v)).1 ((hmem v).1.const_smul c) (hsmul c v)).trans
          (Memℒp.toLp_const_smul c (hmem v).1) }
  let Tc : r.Xt →L[ℝ] Lp ℝ 2 (volume.restrict B) := T.mkContinuous 1 fun v => by
    rw [one_mul]
    show ‖(hmem v).1.toLp _‖ ≤ ‖v‖
    rw [Lp.norm_toLp]
    exact (hmem v).2
  have hC1 : ∀ (v : r.Xt) (η : TgtTuple D) (ζ : FloerForms x.raw), r.relT v η →
      dict.TgtCorr ζ η → ζ ∈ mt.choice.targetCarrier → Tc v = 0 := by
    intro v η ζ hv hT hζ
    have hη := r.isRealizationT.rep_mem v η hv
    obtain ⟨hper, hanti, -⟩ := hζ
    have h1 : ∀ᵐ y ∂volume.restrict B,
        η.1 en.chartIdx (en.change y) = en.tgtFrame y *ᵥ η.2 (dict.endIdx true) y := by
      have h0 := hη.2.2 (dict.endIdx true)
      rw [← hen] at h0
      exact ae_restrict_of_ae_restrict_of_subset hBcol h0
    have h2 : ∀ᵐ y ∂volume.restrict B, η.2 (dict.endIdx true) y =
        (dict.endTgtFrame true y).symm (ζ y (planeDir 0)) :=
      ae_restrict_of_ae_restrict_of_subset hBstrip (hT.2 true)
    have h3 : ∀ᵐ y ∂volume.restrict B, η.1 en.chartIdx (en.change y) =
        (dict.tgtFrame en.chartIdx (en.change y)).symm
          (ζ (dict.lift en.chartIdx (en.change y))
            (dict.liftDeriv en.chartIdx (en.change y) (planeDir 0))) := by
      have h0 := hT.1 en.chartIdx
      rw [ae_restrict_iff' (isOpen_punctured hD en.chartIdx).measurableSet, ae_iff] at h0
      refine (ae_restrict_iff' hBo.measurableSet).2 (ae_iff.2 ?_)
      refine measure_mono_null ?_ (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
        volume (f := σ) (((hσ 1).differentiableOn (by exact_mod_cast le_refl (1 : ℕ))).mono
          Set.inter_subset_right) (measure_mono_null Set.inter_subset_left h0 :
            volume (_ ∩ W') = 0))
      intro y hy
      have hy' := Classical.not_imp.1 hy
      have hyB : y ∈ B := hy'.1
      refine ⟨en.change y, ⟨?_, hmaps (hBW hyB)⟩, hleft y (hBW hyB)⟩
      show ¬ (en.change y ∈ D.puncturedTarget en.chartIdx → _)
      exact fun hh => hy'.2 (hh (hcp y (hBcol hyB)))
    have h4 : ∀ᵐ y ∂volume.restrict B, ∀ m : ℤ, ζ (y + (m : ℝ) • planeDir 0) = ζ y :=
      ae_restrict_of_ae (ae_zsmul_periodic hper)
    have h5 : ∀ᵐ y ∂volume.restrict B, ∀ u : PlaneCoord,
        ζ y (planeRot u) = -((x.raw.path.J (y 1)).endo (x.raw.liftMap y) (ζ y u)) :=
      ae_restrict_of_ae hanti
    have h6 : ∀ᵐ y ∂volume.restrict B, η.2 (dict.endIdx true) y = 0 := by
      filter_upwards [h1, h2, h3, h4, h5, ae_restrict_mem hBo.measurableSet]
        with y a1 a2 a3 a4 a5 hy
      have hyc : y ∈ en.collar := hBcol hy
      obtain ⟨m, hm⟩ := hclift y hyc
      rw [hm, a4 m] at a3
      obtain ⟨u, hu⟩ : ∃ u, u = dict.liftDeriv en.chartIdx (en.change y) (planeDir 0) :=
        ⟨_, rfl⟩
      rw [← hu] at a3
      have hune : u ≠ planeDir 0 := by
        intro h0
        have h1' := congrArg (fun L : PlaneCoord →L[ℝ] PlaneCoord => L (planeDir 0)) (hid y hyc)
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1'
        have hinjL : Function.Injective (dict.liftDeriv en.chartIdx (en.change y)) :=
          (dict.lift_diffeo _ _ (hcp y hyc)).1
        exact hBne y hy (hinjL (h1'.trans (h0.symm.trans hu)))
      have hcolT := hctgt y hyc (η.2 (dict.endIdx true) y)
      have hend : dict.endTgtFrame true y (η.2 (dict.endIdx true) y) = ζ y (planeDir 0) := by
        rw [a2]
        exact (dict.endTgtFrame true y).apply_symm_apply _
      rw [hend] at hcolT
      have heq : ζ y (planeDir 0) = ζ y u := by
        apply (dict.tgtFrame en.chartIdx (en.change y)).symm.injective
        rw [hcolT, ← a1, a3]
      obtain ⟨d, hd⟩ : ∃ d : PlaneCoord, d = planeDir 0 - u := ⟨_, rfl⟩
      have h0 : ζ y d = 0 := by
        rw [hd, map_sub, heq, sub_self]
      have hd0 : d 0 ^ 2 + d 1 ^ 2 ≠ 0 := by
        intro hh
        have h0' : d 0 = 0 := by nlinarith [sq_nonneg (d 0), sq_nonneg (d 1)]
        have h1' : d 1 = 0 := by nlinarith [sq_nonneg (d 0), sq_nonneg (d 1)]
        have : d = 0 := by
          ext c
          fin_cases c
          exacts [h0', h1']
        rw [hd, sub_eq_zero] at this
        exact hune this.symm
      have hrot : ζ y (planeRot d) = 0 := by
        have h := a5 d
        rw [h0] at h
        rw [h, map_zero, neg_zero]
      have hcomb : (d 0) • d + (d 1) • planeRot d = (d 0 ^ 2 + d 1 ^ 2) • planeDir 0 := by
        ext c
        fin_cases c <;> simp [planeRot, planeDir] <;> ring
      have hz : ζ y (planeDir 0) = 0 := by
        have h := congrArg (ζ y) hcomb
        rw [map_add, _root_.map_smul, _root_.map_smul, _root_.map_smul, h0, hrot, smul_zero,
          smul_zero, add_zero] at h
        exact (smul_eq_zero.1 h.symm).resolve_left hd0
      rw [a2, hz, map_zero]
    have h7 : (fun y => tgtWeighted D δb x.raw.δ (rep v) (dict.endIdx true) y i)
        =ᵐ[volume.restrict B] 0 := by
      filter_upwards [hrepB v η hv, h6] with y b1 b2
      rw [b1]
      unfold tgtWeighted
      rw [b2, smul_zero]
      rfl
    show (hmem v).1.toLp _ = 0
    exact Lp.eq_zero_iff_ae_eq_zero.2 ((hmem v).1.coeFn_toLp.trans h7)
  have hT0 : Tc w0 ≠ 0 := by
    intro h0
    have h1 : (fun y => tgtWeighted D δb x.raw.δ (rep w0) (dict.endIdx true) y i)
        =ᵐ[volume.restrict B] 0 := by
      have h2 : (hmem w0).1.toLp _ = (0 : Lp ℝ 2 (volume.restrict B)) := h0
      have h3 := (hmem w0).1.coeFn_toLp
      rw [h2] at h3
      exact h3.symm.trans (Lp.coeFn_zero _ _ _)
    have hfalse : ∀ᵐ y ∂volume.restrict B, False := by
      filter_upwards [h1, hrepB w0 η0 hw0, ae_restrict_mem hBo.measurableSet] with y b1 b2 hy
      have hyc := hBcol hy
      have hψ : ψ (en.change y) = 1 := hψ1 _ (Metric.ball_subset_closedBall (hBball y hy))
      have hg : η0.2 (dict.endIdx true) y = c0 := by
        rw [hη02]
        show (if y ∈ en.collar then ψ (en.change y) • c0 else 0) = c0
        rw [if_pos hyc, hψ, one_smul]
      rw [b2] at b1
      unfold tgtWeighted at b1
      rw [hg] at b1
      exact (mul_ne_zero (Real.exp_ne_zero _) hi) b1
    have hnull : volume B = 0 := by
      have := (ae_restrict_iff' hBo.measurableSet).1 hfalse
      rw [ae_iff] at this
      simpa using this
    exact (hBo.measure_pos volume ⟨y2, hy2B⟩).ne' hnull
  let φ : r.Xt →L[ℝ] ℝ := (innerSL ℝ (Tc w0)).comp Tc
  have hφ0 : φ w0 ≠ 0 := by
    show (inner (Tc w0) (Tc w0) : ℝ) ≠ 0
    exact inner_self_ne_zero.2 hT0
  let Rm : r.Xt →L[ℝ] r.Xt :=
    ContinuousLinearMap.id ℝ r.Xt - (2 / φ w0) • φ.smulRight w0
  have hRm : ∀ v, Rm v = v - (2 * φ v / φ w0) • w0 := by
    intro v
    show v - (2 / φ w0) • (φ v • w0) = _
    rw [smul_smul, div_mul_eq_mul_div]
  have hφR : ∀ v, φ (Rm v) = -φ v := by
    intro v
    rw [hRm, map_sub, _root_.map_smul, smul_eq_mul, div_mul_cancel₀ _ hφ0]
    ring
  have hRR : ∀ v, Rm (Rm v) = v := by
    intro v
    rw [hRm (Rm v), hφR, hRm v, show 2 * -φ v / φ w0 = -(2 * φ v / φ w0) by ring, neg_smul,
      sub_neg_eq_add, sub_add_cancel]
  let R : r.Xt ≃L[ℝ] r.Xt := ContinuousLinearEquiv.equivOfInverse Rm Rm hRR hRR
  have hfix : ∀ v, Tc v = 0 → R v = v := by
    intro v hv
    show Rm v = v
    have : φ v = 0 := by
      show (inner (Tc w0) (Tc v) : ℝ) = 0
      rw [hv, inner_zero_right]
    rw [hRm, this, mul_zero, zero_div, zero_smul, sub_zero]
  have he' : R.trans e = e := by
    refine huniq (R.trans e) fun v η ζ h1 h2 h3 => ?_
    have : (R.trans e) v = e v := by
      show e (R v) = e v
      rw [hfix v (hC1 v η ζ h1 h2 h3)]
    rw [this]
    exact he v η ζ h1 h2 h3
  have h1 : e (R w0) = e w0 := congrArg (fun f : r.Xt ≃L[ℝ] Wt => f w0) he'
  have h2 : R w0 = w0 := e.injective h1
  have h3 : R w0 = -w0 := by
    show Rm w0 = -w0
    rw [hRm, mul_div_cancel_right₀ _ hφ0, two_smul]
    abel
  have h4 : w0 = 0 := by
    have h5 : -w0 = w0 := h3.symm.trans h2
    have h6 : -w0 + w0 = 0 := neg_add_cancel w0
    rw [h5, ← two_smul ℝ] at h6
    exact (smul_eq_zero.1 h6).resolve_left two_ne_zero
  exact hT0 (by rw [h4, map_zero])

end Bridge2

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Obstruction
end

#print axioms ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Obstruction.weakBridge_vacuous
#print axioms ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Obstruction.bridge_false
