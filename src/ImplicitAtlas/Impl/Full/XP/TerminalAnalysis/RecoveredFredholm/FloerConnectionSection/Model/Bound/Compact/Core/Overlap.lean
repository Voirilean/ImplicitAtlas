import Mathlib
import ImplicitAtlas.Specs.Full.EL.FloerSectionModels
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Topology.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Multiplier.Basic
import ImplicitAtlas.Impl.Full.EL.SobolevSectionsBanach.Algebra
import ImplicitAtlas.Impl.Full.EL.SobolevChartCalculus.AE

/-!
# Local Sobolev norm transfer between overlapping Floer patches

Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
pseudo-holomorphic curves* (arXiv:1309.2370v6), C.4.1 and Remark C.4.2:
for two actual patches `P, Q` meeting at a point `y ∈ closure P.region ∩ Q.region`,
the local `W^{m,2}` norm (`4 ≤ m ≤ k`) of a locally `W^{m,2}` section in `P` over a
sufficiently small ball `P.region ∩ B(y, r)` is bounded by a uniform constant (independent
of the section) times its `W^{m,2}` norm on `Q.region`.

The coordinate transition between `Q` and `P` is smooth on the open overlap in `ℝ^{Q.dim}`,
so its derivative gives a smooth linear multiplier evaluated on the `W^{m,2}` chart
coordinates of the reference map `x.raw.liftMap`.  Applying `Model.Multiplier.linearMultiplier`
on nested balls around `y` yields the uniform estimate.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Bound.Compact.Core.Overlap

open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL MeasureTheory Filter Set
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube
open scoped Manifold ContDiff ENNReal Topology

private theorem two_exponent : IsSobolevExponent (2 : ℝ≥0∞) :=
  ⟨by norm_num, by norm_num⟩

private theorem enorm_ne_top {U : Set PlaneCoord} (hU : IsOpen U) {k : ℕ}
    {g : PlaneCoord → ℝ} (hg : IsChartSobolev U k 2 g) :
    chartSobolevENorm U k 2 g ≠ ⊤ :=
  (ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.aeInvariant U hU k 2 two_exponent g g
    EventuallyEq.rfl hg).2.1

private theorem enorm_eq_ofReal {U : Set PlaneCoord} (hU : IsOpen U) {k : ℕ}
    {g : PlaneCoord → ℝ} (hg : IsChartSobolev U k 2 g) :
    chartSobolevENorm U k 2 g = ENNReal.ofReal (chartSobolevNorm U k 2 g) :=
  (ENNReal.ofReal_toReal (enorm_ne_top hU hg)).symm

private theorem isChartSobolev_restrict {U V : Set PlaneCoord} (hV : IsOpen V) (hVU : V ⊆ U)
    {k : ℕ} {g : PlaneCoord → ℝ} (hg : IsChartSobolev U k 2 g) :
    IsChartSobolev V k 2 g :=
  ImplicitAtlas.Full.EL.Impl.SobolevSectionsBanach.Algebra.isChartSobolevVec_restrict
    (ι := Unit) U V hV hVU k 2 (f := fun z _ => g z) (fun _ => hg) ()

private theorem enorm_restrict {U V : Set PlaneCoord} (hU : IsOpen U) (hV : IsOpen V)
    (hVU : V ⊆ U) {k : ℕ} {g : PlaneCoord → ℝ} (hg : IsChartSobolev U k 2 g) :
    chartSobolevENorm V k 2 g ≤ chartSobolevENorm U k 2 g := by
  rw [enorm_eq_ofReal hV (isChartSobolev_restrict hV hVU hg), enorm_eq_ofReal hU hg]
  exact ENNReal.ofReal_le_ofReal
    (ImplicitAtlas.Full.EL.Impl.SobolevSectionsBanach.Algebra.chartSobolevNorm_restrict hVU hg)

private theorem isChartSobolev_mono_order {U : Set PlaneCoord} {m k : ℕ} (hmk : m ≤ k)
    {g : PlaneCoord → ℝ} (hg : IsChartSobolev U k 2 g) :
    IsChartSobolev U m 2 g := by
  obtain ⟨G, hG⟩ := hg
  refine ⟨G, fun ab hab => hG ab ?_⟩
  simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab ⊢
  omega

/-- Open domain of the coordinate transition from patch `Q` to patch `P` in `Fin Q.dim → ℝ`. -/
private def overlapDom {X : FloerCylinderInput} (P Q : FloerPatch X) : Set (Fin Q.dim → ℝ) :=
  {v | Q.frame.symm v ∈ (extChartAt X.target.I Q.base).target ∧
    (extChartAt X.target.I Q.base).symm (Q.frame.symm v) ∈
      (extChartAt X.target.I P.base).source}

/-- Coordinate change from patch `Q` (with its frame) to patch `P` (with its frame). -/
private def transitionMap {X : FloerCylinderInput} (P Q : FloerPatch X) :
    (Fin Q.dim → ℝ) → (Fin P.dim → ℝ) :=
  fun v => P.frame (extChartAt X.target.I P.base
    ((extChartAt X.target.I Q.base).symm (Q.frame.symm v)))

private theorem isOpen_overlapDom {X : FloerCylinderInput} (P Q : FloerPatch X) :
    IsOpen (overlapDom P Q) := by
  letI := X.target.σ.manifold
  haveI : X.target.I.Boundaryless := ⟨X.target.boundaryless⟩
  rw [isOpen_iff_mem_nhds]
  intro v hv
  have h1 : Q.frame.symm ⁻¹' (extChartAt X.target.I Q.base).target ∈ 𝓝 v :=
    Q.frame.symm.continuous.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_target Q.base).mem_nhds hv.1)
  have hsymm_cont : ContinuousAt (extChartAt X.target.I Q.base).symm (Q.frame.symm v) :=
    ((contMDiffOn_extChartAt_symm (I := X.target.I) (n := ∞) Q.base).contMDiffAt
      ((isOpen_extChartAt_target Q.base).mem_nhds hv.1)).continuousAt
  have h2 : (fun w => (extChartAt X.target.I Q.base).symm (Q.frame.symm w)) ⁻¹'
      (extChartAt X.target.I P.base).source ∈ 𝓝 v :=
    (hsymm_cont.comp Q.frame.symm.continuous.continuousAt).preimage_mem_nhds
      ((isOpen_extChartAt_source P.base).mem_nhds hv.2)
  exact Filter.inter_mem h1 h2

private theorem contDiffOn_transitionMap {X : FloerCylinderInput} (P Q : FloerPatch X) :
    ContDiffOn ℝ ∞ (transitionMap P Q) (overlapDom P Q) := by
  letI := X.target.σ.manifold
  haveI : X.target.I.Boundaryless := ⟨X.target.boundaryless⟩
  intro v hv
  have hQf : ContMDiffAt 𝓘(ℝ, Fin Q.dim → ℝ) 𝓘(ℝ, X.target.E) ∞
      (Q.frame.symm : (Fin Q.dim → ℝ) →L[ℝ] X.target.E) v :=
    (ContinuousLinearMap.contMDiff _).contMDiffAt
  have hcQ : ContMDiffAt 𝓘(ℝ, X.target.E) X.target.I ∞
      (extChartAt X.target.I Q.base).symm (Q.frame.symm v) :=
    (contMDiffOn_extChartAt_symm (I := X.target.I) (n := ∞) Q.base).contMDiffAt
      ((isOpen_extChartAt_target Q.base).mem_nhds hv.1)
  have hcP : ContMDiffAt X.target.I 𝓘(ℝ, X.target.E) ∞
      (extChartAt X.target.I P.base)
      ((extChartAt X.target.I Q.base).symm (Q.frame.symm v)) := by
    have hmem : (extChartAt X.target.I Q.base).symm (Q.frame.symm v) ∈
        (chartAt X.target.B P.base).source := by
      rw [← extChartAt_source (I := X.target.I)]
      exact hv.2
    exact (contMDiffOn_extChartAt (I := X.target.I) (n := ∞) (x := P.base)).contMDiffAt
      ((chartAt X.target.B P.base).open_source.mem_nhds hmem)
  have hPf : ContMDiffAt 𝓘(ℝ, X.target.E) 𝓘(ℝ, Fin P.dim → ℝ) ∞
      (P.frame : X.target.E →L[ℝ] (Fin P.dim → ℝ))
      (extChartAt X.target.I P.base ((extChartAt X.target.I Q.base).symm (Q.frame.symm v))) :=
    (ContinuousLinearMap.contMDiff _).contMDiffAt
  have hcomp : ContMDiffAt 𝓘(ℝ, Fin Q.dim → ℝ) 𝓘(ℝ, Fin P.dim → ℝ) ∞
      (transitionMap P Q) v :=
    hPf.comp v (hcP.comp v (hcQ.comp v hQf))
  exact hcomp.contDiffAt.contDiffWithinAt

private theorem mdifferentiableAt_extChart {X : FloerCylinderInput} (a : X.target.M)
    {w : X.target.M} (hw : w ∈ (extChartAt X.target.I a).source) :
    letI := X.target.σ.manifold
    MDifferentiableAt X.target.I 𝓘(ℝ, X.target.E) (extChartAt X.target.I a) w := by
  letI := X.target.σ.manifold
  haveI : X.target.I.Boundaryless := ⟨X.target.boundaryless⟩
  have hmem : w ∈ (chartAt X.target.B a).source := by
    rw [← extChartAt_source (I := X.target.I)]
    exact hw
  exact ((contMDiffOn_extChartAt (I := X.target.I) (n := ∞) (x := a)).contMDiffAt
    ((chartAt X.target.B a).open_source.mem_nhds hmem)).mdifferentiableAt
    (WithTop.coe_le_coe.2 (le_top : (1 : ℕ∞) ≤ ⊤))

/-- Pointwise geometric chart-change formula on the overlap of `Q` and `P`. -/
private theorem pointwise_transition {X : FloerCylinderInput} (P Q : FloerPatch X)
    {w : X.target.M} (hwQ : w ∈ (extChartAt X.target.I Q.base).source)
    (hwP : w ∈ (extChartAt X.target.I P.base).source) (ξ : X.target.E) :
    P.frame (mfderiv X.target.I 𝓘(ℝ, X.target.E) (extChartAt X.target.I P.base) w ξ) =
      fderiv ℝ (transitionMap P Q) (Q.frame (extChartAt X.target.I Q.base w))
        (Q.frame (mfderiv X.target.I 𝓘(ℝ, X.target.E) (extChartAt X.target.I Q.base) w ξ)) := by
  letI := X.target.σ.manifold
  haveI : X.target.I.Boundaryless := ⟨X.target.boundaryless⟩
  set cQ := extChartAt X.target.I Q.base
  set cP := extChartAt X.target.I P.base
  let pf : X.target.E →L[ℝ] (Fin P.dim → ℝ) := P.frame.toContinuousLinearMap
  let qf : X.target.E →L[ℝ] (Fin Q.dim → ℝ) := Q.frame.toContinuousLinearMap
  have hone : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
    WithTop.coe_le_coe.2 (le_top : (1 : ℕ∞) ≤ ⊤)
  have hv_mem : Q.frame (cQ w) ∈ overlapDom P Q := by
    refine ⟨?_, ?_⟩
    · change Q.frame.symm (Q.frame (cQ w)) ∈ cQ.target
      rw [Q.frame.symm_apply_apply]
      exact cQ.map_source hwQ
    · change cQ.symm (Q.frame.symm (Q.frame (cQ w))) ∈ cP.source
      rw [Q.frame.symm_apply_apply, cQ.left_inv hwQ]
      exact hwP
  have hmdP := mdifferentiableAt_extChart P.base hwP
  have hmdQ := mdifferentiableAt_extChart Q.base hwQ
  have hmdPf : MDifferentiableAt 𝓘(ℝ, X.target.E) 𝓘(ℝ, Fin P.dim → ℝ) pf (cP w) :=
    pf.contMDiff.contMDiffAt.mdifferentiableAt hone
  have hmdQf : MDifferentiableAt 𝓘(ℝ, X.target.E) 𝓘(ℝ, Fin Q.dim → ℝ) qf (cQ w) :=
    qf.contMDiff.contMDiffAt.mdifferentiableAt hone
  have hdiff_trans : DifferentiableAt ℝ (transitionMap P Q) (qf (cQ w)) :=
    ((contDiffOn_transitionMap P Q).contDiffAt
      ((isOpen_overlapDom P Q).mem_nhds hv_mem)).differentiableAt hone
  have hmd_trans : MDifferentiableAt 𝓘(ℝ, Fin Q.dim → ℝ) 𝓘(ℝ, Fin P.dim → ℝ)
      (transitionMap P Q) (qf (cQ w)) :=
    mdifferentiableAt_iff_differentiableAt.2 hdiff_trans
  have hfeq : (pf ∘ cP) =ᶠ[𝓝 w] (transitionMap P Q ∘ (qf ∘ cQ)) := by
    filter_upwards [(isOpen_extChartAt_source Q.base).mem_nhds hwQ] with z hz
    change P.frame (cP z) = P.frame (cP (cQ.symm (Q.frame.symm (Q.frame (cQ z)))))
    rw [Q.frame.symm_apply_apply, cQ.left_inv hz]
  have hD := hfeq.mfderiv_eq (I := X.target.I) (I' := 𝓘(ℝ, Fin P.dim → ℝ))
  have hL : mfderiv X.target.I 𝓘(ℝ, Fin P.dim → ℝ) (pf ∘ cP) w =
      pf.comp (mfderiv X.target.I 𝓘(ℝ, X.target.E) cP w) := by
    rw [mfderiv_comp w hmdPf hmdP, mfderiv_eq_fderiv, pf.fderiv]
  have hQcomp : mfderiv X.target.I 𝓘(ℝ, Fin Q.dim → ℝ) (qf ∘ cQ) w =
      qf.comp (mfderiv X.target.I 𝓘(ℝ, X.target.E) cQ w) := by
    rw [mfderiv_comp w hmdQf hmdQ, mfderiv_eq_fderiv, qf.fderiv]
  have hR : mfderiv X.target.I 𝓘(ℝ, Fin P.dim → ℝ) (transitionMap P Q ∘ (qf ∘ cQ)) w =
      (fderiv ℝ (transitionMap P Q) (qf (cQ w))).comp
        (qf.comp (mfderiv X.target.I 𝓘(ℝ, X.target.E) cQ w)) := by
    rw [mfderiv_comp w hmd_trans (hmdQf.comp w hmdQ), mfderiv_eq_fderiv, hQcomp]
    rfl
  rw [hL, hR] at hD
  exact DFunLike.congr_fun hD ξ

theorem overlapBound :
    ∀ (x : FloerOperatorDatum) (m : ℕ), 4 ≤ m → m ≤ x.raw.k →
    ∀ (P Q : FloerPatch x.raw) (y : PlaneCoord), y ∈ closure P.region → y ∈ Q.region →
      ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ f : FloerAlong x.raw, x.raw.IsLocalSobolev m f →
        chartSobolevNormVec (P.region ∩ Metric.ball y r) m 2 (P.expr f) ≤
          C * chartSobolevNormVec Q.region m 2 (Q.expr f) := by
  intro x m hm hmk P Q y hyP hyQ
  let X := x.raw
  letI := X.target.σ.manifold
  haveI : X.target.I.Boundaryless := ⟨X.target.boundaryless⟩
  have hu_cont : Continuous X.liftMap := outward_cont X.map true
  have hyP_src : X.liftMap y ∈ (extChartAt X.target.I P.base).source := P.inPatch hyP
  -- Choose nested balls around y inside Q.region and inside u⁻¹((extChartAt P.base).source).
  obtain ⟨ρ1, hρ1pos, hρ1sub⟩ := Metric.mem_nhds_iff.1 (Q.isOpen_region.mem_nhds hyQ)
  have hPpre_open : IsOpen (X.liftMap ⁻¹' (extChartAt X.target.I P.base).source) :=
    (isOpen_extChartAt_source P.base).preimage hu_cont
  obtain ⟨ρ2, hρ2pos, hρ2sub⟩ := Metric.mem_nhds_iff.1 (hPpre_open.mem_nhds hyP_src)
  set R : ℝ := min ρ1 ρ2 / 2 with hRdef
  set r : ℝ := R / 2 with hrdef
  have hRpos : 0 < R := by
    rw [hRdef]
    have : 0 < min ρ1 ρ2 := lt_min hρ1pos hρ2pos
    positivity
  have hrpos : 0 < r := by rw [hrdef]; linarith
  have hrR : r < R := by rw [hrdef]; linarith
  have hRρ1 : R < ρ1 := by rw [hRdef]; linarith [min_le_left ρ1 ρ2]
  have hRρ2 : R < ρ2 := by rw [hRdef]; linarith [min_le_right ρ1 ρ2]
  have hcb_Q : Metric.closedBall y R ⊆ Q.region :=
    (Metric.closedBall_subset_ball hRρ1).trans hρ1sub
  have hcb_Psrc : Metric.closedBall y R ⊆ X.liftMap ⁻¹' (extChartAt X.target.I P.base).source :=
    (Metric.closedBall_subset_ball hRρ2).trans hρ2sub
  have hcb_Qsrc : Metric.closedBall y R ⊆ X.liftMap ⁻¹' (extChartAt X.target.I Q.base).source :=
    fun z hz => Q.inPatch (subset_closure (hcb_Q hz))
  set U : Set PlaneCoord := Metric.ball y R with hUdef
  set V : Set PlaneCoord := P.region ∩ Metric.ball y r with hVdef
  have hUopen : IsOpen U := Metric.isOpen_ball
  have hVopen : IsOpen V := P.isOpen_region.inter Metric.isOpen_ball
  have hUQ : U ⊆ Q.region := Metric.ball_subset_closedBall.trans hcb_Q
  have hUclosure : closure U ⊆ Metric.closedBall y R := Metric.closure_ball_subset_closedBall
  have hUcompact : IsCompact (closure U) :=
    (isCompact_closedBall y R).of_isClosed_subset isClosed_closure hUclosure
  have hUinQ : X.map.inPatch Q.base U := fun z hz => hcb_Qsrc (hUclosure hz)
  have hVclosure : closure V ⊆ Metric.closedBall y r :=
    (closure_mono Set.inter_subset_right).trans Metric.closure_ball_subset_closedBall
  have hVrelc : IsChartRelCompact V U :=
    ⟨(isCompact_closedBall y r).of_isClosed_subset isClosed_closure hVclosure,
      hVclosure.trans (Metric.closedBall_subset_ball hrR)⟩
  -- Coefficient argument h = Q-chart coordinates of the reference map u on U.
  let h : PlaneCoord → Fin Q.dim → ℝ := X.map.coord Q.base Q.frame
  have hcont_h_closed : ContinuousOn h (Metric.closedBall y R) := by
    have hcQ_cont : ContinuousOn (extChartAt X.target.I Q.base)
        (extChartAt X.target.I Q.base).source :=
      continuousOn_extChartAt Q.base
    exact Q.frame.continuous.comp_continuousOn
      (hcQ_cont.comp hu_cont.continuousOn hcb_Qsrc)
  have hcont_h : ContinuousOn h U := hcont_h_closed.mono Metric.ball_subset_closedBall
  have hh_sob_k : IsChartSobolevVec U X.k 2 h :=
    x.weighted.1 Q.base U hUopen hUcompact hUinQ Q.dim Q.frame
  have hh_sob_m : ∀ i : Fin Q.dim, IsChartSobolev U m 2 (fun z => h z i) :=
    fun i => isChartSobolev_mono_order hmk (hh_sob_k i)
  set Rcap : ℝ≥0∞ := ∑ i : Fin Q.dim, chartSobolevENorm U m 2 (fun z => h z i) with hRcap_def
  have hRcap_ne : Rcap ≠ ⊤ :=
    ENNReal.sum_ne_top.2 fun i _ => enorm_ne_top hUopen (hh_sob_m i)
  -- Smooth linear multiplier Φ on the open overlap W = ℝ × overlapDom P Q.
  let W : Set (ℝ × (Fin Q.dim → ℝ)) := Prod.snd ⁻¹' overlapDom P Q
  have hWopen : IsOpen W := (isOpen_overlapDom P Q).preimage continuous_snd
  let Φ : ℝ × (Fin Q.dim → ℝ) → (Fin Q.dim → ℝ) →L[ℝ] (Fin P.dim → ℝ) :=
    fun p => fderiv ℝ (transitionMap P Q) p.2
  have hΦcd : ContDiffOn ℝ ∞ Φ W := by
    have hderiv : ContDiffOn ℝ ∞ (fderiv ℝ (transitionMap P Q)) (overlapDom P Q) :=
      (contDiffOn_transitionMap P Q).fderiv_of_isOpen (isOpen_overlapDom P Q) le_rfl
    exact hderiv.comp contDiff_snd.contDiffOn fun p hp => hp
  -- Compact set K of coefficient arguments (z 0, h z) for z ∈ closedBall y R.
  let F : PlaneCoord → ℝ × (Fin Q.dim → ℝ) := fun z => (z 0, h z)
  have hFcont : ContinuousOn F (Metric.closedBall y R) :=
    cont0.continuousOn.prod hcont_h_closed
  let K : Set (ℝ × (Fin Q.dim → ℝ)) := F '' Metric.closedBall y R
  have hKcompact : IsCompact K := (isCompact_closedBall y R).image_of_continuousOn hFcont
  have hKsub : K ⊆ W := by
    rintro _ ⟨z, hz, rfl⟩
    change h z ∈ overlapDom P Q
    have hzQ : X.liftMap z ∈ (extChartAt X.target.I Q.base).source := hcb_Qsrc hz
    have hzP : X.liftMap z ∈ (extChartAt X.target.I P.base).source := hcb_Psrc hz
    refine ⟨?_, ?_⟩
    · change Q.frame.symm (Q.frame (extChartAt X.target.I Q.base (X.liftMap z))) ∈
        (extChartAt X.target.I Q.base).target
      rw [Q.frame.symm_apply_apply]
      exact (extChartAt X.target.I Q.base).map_source hzQ
    · change (extChartAt X.target.I Q.base).symm
        (Q.frame.symm (Q.frame (extChartAt X.target.I Q.base (X.liftMap z)))) ∈
        (extChartAt X.target.I P.base).source
      rw [Q.frame.symm_apply_apply, (extChartAt X.target.I Q.base).left_inv hzQ]
      exact hzP
  have hUK : ∀ z ∈ U, (z 0, h z) ∈ K := fun z hz =>
    ⟨z, Metric.ball_subset_closedBall hz, rfl⟩
  -- Apply the accepted linear multiplier theorem.
  obtain ⟨CM, hCMne, hLM⟩ :=
    Multiplier.linearMultiplier Q.dim Q.dim P.dim m hm U V hUopen hVopen hVrelc
      W K hWopen hKcompact hKsub Φ hΦcd Rcap hRcap_ne
  refine ⟨r, CM.toReal, hrpos, ENNReal.toReal_nonneg, fun f hf => ?_⟩
  have hfQ : IsChartSobolevVec Q.region m 2 (Q.expr f) := hf Q
  have hgU : ∀ i : Fin Q.dim, IsChartSobolev U m 2 (fun z => Q.expr f z i) :=
    fun i => isChartSobolev_restrict hUopen hUQ (hfQ i)
  obtain ⟨hΦsob, hΦbound⟩ := hLM h (Q.expr f) hcont_h hUK le_rfl hgU
  -- Relate P.expr f to Φ (z 0, h z) (Q.expr f z) on V.
  have hpoint : ∀ z ∈ V, P.expr f z = Φ (z 0, h z) (Q.expr f z) := by
    intro z hz
    have hz_cb : z ∈ Metric.closedBall y R :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball hrR.le hz.2)
    exact pointwise_transition P Q (hcb_Qsrc hz_cb) (hcb_Psrc hz_cb) (f z)
  have hENorm_j : ∀ j : Fin P.dim,
      chartSobolevENorm V m 2 (fun z => P.expr f z j) =
        chartSobolevENorm V m 2 (fun z => Φ (z 0, h z) (Q.expr f z) j) := by
    intro j
    refine FloerEndMap.Topo.enorm_congr ?_
    exact (ae_restrict_iff' hVopen.measurableSet).2
      (Filter.Eventually.of_forall fun z hz => congrFun (hpoint z hz) j)
  have hfin_j : ∀ j : Fin P.dim,
      chartSobolevENorm V m 2 (fun z => P.expr f z j) ≠ ⊤ := fun j => by
    rw [hENorm_j j]
    exact enorm_ne_top hVopen (hΦsob j)
  have hsum_Q : ∑ i : Fin Q.dim, chartSobolevENorm U m 2 (fun z => Q.expr f z i) ≤
      ENNReal.ofReal (chartSobolevNormVec Q.region m 2 (Q.expr f)) := by
    calc ∑ i : Fin Q.dim, chartSobolevENorm U m 2 (fun z => Q.expr f z i)
        ≤ ∑ i : Fin Q.dim, chartSobolevENorm Q.region m 2 (fun z => Q.expr f z i) :=
          Finset.sum_le_sum fun i _ => enorm_restrict Q.isOpen_region hUopen hUQ (hfQ i)
      _ = ∑ i : Fin Q.dim, ENNReal.ofReal (chartSobolevNorm Q.region m 2 (fun z => Q.expr f z i)) :=
          Finset.sum_congr rfl fun i _ => enorm_eq_ofReal Q.isOpen_region (hfQ i)
      _ = ENNReal.ofReal (chartSobolevNormVec Q.region m 2 (Q.expr f)) := by
          unfold chartSobolevNormVec
          exact (ENNReal.ofReal_sum_of_nonneg fun i _ => ENNReal.toReal_nonneg).symm
  have hbig : ∑ j : Fin P.dim, chartSobolevENorm V m 2 (fun z => P.expr f z j) ≤
      CM * ENNReal.ofReal (chartSobolevNormVec Q.region m 2 (Q.expr f)) := by
    calc ∑ j : Fin P.dim, chartSobolevENorm V m 2 (fun z => P.expr f z j)
        = ∑ j : Fin P.dim, chartSobolevENorm V m 2 (fun z => Φ (z 0, h z) (Q.expr f z) j) :=
          Finset.sum_congr rfl fun j _ => hENorm_j j
      _ ≤ CM * ∑ i : Fin Q.dim, chartSobolevENorm U m 2 (fun z => Q.expr f z i) := hΦbound
      _ ≤ CM * ENNReal.ofReal (chartSobolevNormVec Q.region m 2 (Q.expr f)) :=
          mul_le_mul_left' hsum_Q CM
  have hQnn : 0 ≤ chartSobolevNormVec Q.region m 2 (Q.expr f) :=
    Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hreal : chartSobolevNormVec V m 2 (P.expr f) ≤
      (CM * ENNReal.ofReal (chartSobolevNormVec Q.region m 2 (Q.expr f))).toReal := by
    unfold chartSobolevNormVec chartSobolevNorm
    rw [← ENNReal.toReal_sum fun j _ => hfin_j j]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top hCMne ENNReal.ofReal_ne_top) hbig
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hQnn] at hreal

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Bound.Compact.Core.Overlap
