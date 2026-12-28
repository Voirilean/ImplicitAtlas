import ImplicitAtlas.Specs.Full.XP.HoferLocalCompactReduction
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Compact.Rellich
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Compact.Bounds
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.ZeroOrder.Weighted.Basic

/-!
# Zeroth-order compactness between two Floer stages (`FloerStagePairCompact`)

Pardon, arXiv:1309.2370v6, §C.13.2; [FH93, Theorem 2].

Given two Floer stages `st₀`, `st₁` of the same target, ends, order `k` and weight `δ`
whose data `(H, J, u)` agree outside a bounded strip `|s| ≤ C`, and a smooth, `1`-periodic,
complex-linear fibre isomorphism field `σ` equal to the identity outside `|s| ≤ C`, the
conjugated difference `f⁻¹ ∘ A' ∘ e - A` is compact:
* Outside `|s| ≤ C`, the two Floer equations and fibre identifications coincide, so the
  difference vanishes almost everywhere on the ends and its weighted tail norm is `0`.
* On a finite disc cover of the compact strip `[0, 1] × [-(M+1), M+1]`, complex linearity
  of `σ` cancels the principal first-order derivatives, expressing the difference as a
  zeroth-order `W^{k-1,2}` multiplier; Rellich compactness on the discs yields a Cauchy
  subsequence in the target norm.
-/

noncomputable section

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 400000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.CompactReduction.StagePair

open MeasureTheory Set Filter Metric ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
  (isOpen_endStrip)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube
  (outward_cont)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization
  (extClassical_weak)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap
  (sob_add sob_deriv sob_mono sob_restrict)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorBound.RegularityLocal
  (contDiffOn_fieldAt contDiffOn_fderiv_fieldAt)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorBound.RegularityTail
  (ae_reflect)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerThickening.Bridge
  (weak_congr)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Compact
  (two_exp exists_rep2 columns_of_contDiffOn contDiffOn_ua enorm_fin sob_ae sob_const_mul'
    sob_of_smooth zt za princ principal_eq exists_disc_cover region_rellich normVec_nonneg
    floerTailNorm_le_jet floerTailNorm_nonneg')
open scoped Manifold ContDiff Topology ENNReal

/-! ### Vanishing of the weighted tail norm for a.e.-zero functions -/

private theorem weakDeriv_zero_zero {U : Set PlaneCoord} (hU : IsOpen U) (v : PlaneCoord) :
    chartWeakDeriv U v (fun _ => (0 : ℝ)) (fun _ => 0) := by
  have h := extClassical_weak (v := v) hU (contDiffOn_const (c := (0 : ℝ)))
  refine weak_congr hU h EventuallyEq.rfl ?_
  filter_upwards with y
  simp [fderiv_const]

private theorem weakDerivWord_ae_zero {U : Set PlaneCoord} (hU : IsOpen U) :
    ∀ (w : List PlaneCoord) {f : PlaneCoord → ℝ},
      f =ᵐ[volume.restrict U] (fun _ => 0) → chartWeakDerivWord U w f (fun _ => 0)
  | [], _, hf => hf
  | v :: w, f, hf => ⟨fun _ => 0, weakDerivWord_ae_zero hU w hf, weakDeriv_zero_zero hU v⟩

private theorem floerTailNorm_ae_zero {n k : ℕ} {δ N : ℝ} {f : PlaneCoord → Fin n → ℝ}
    (hf : f =ᵐ[volume.restrict (endStrip N)] (fun _ => 0)) :
    floerTailNorm k δ N f = 0 := by
  have hjet : FloerTailJet k N f (fun _ _ _ => 0) := by
    intro i ab _
    refine ⟨weakDerivWord_ae_zero (isOpen_endStrip N) (chartDirectionWord ab) ?_,
      fun _ => rfl, aestronglyMeasurable_const⟩
    filter_upwards [hf] with y hy
    simp [hy]
  have hpow : floerTailJetPow (n := n) k δ N (fun _ _ _ => 0) = 0 := by
    unfold floerTailJetPow
    simp
  have hle : floerTailNorm k δ N f ^ 2 ≤ 0 :=
    floerTailNorm_le_jet hjet le_rfl (by simp [hpow])
  have h0 : 0 ≤ floerTailNorm k δ N f := floerTailNorm_nonneg' f
  nlinarith [sq_nonneg (floerTailNorm k δ N f)]

/-! ### Agreement of connections and Floer equations on the ends -/

section EndAgreement

variable {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ} {R : ℕ}
  (st₀ st₁ : FloerStage T p q k δ R)

private theorem complexAt_eq_of_J {s : ℝ} (hJ : st₀.path.J s = st₁.path.J s) (a : T.M) :
    st₀.includeData.1.raw.complexAt s a = st₁.includeData.1.raw.complexAt s a := by
  funext y
  simp only [FloerCylinderInput.complexAt, FloerStage.includeData, hJ]
  rfl

private theorem fieldAt_eq_of_H {s t : ℝ} (hH : st₀.path.H s = st₁.path.H s) (a : T.M) :
    st₀.includeData.1.raw.fieldAt (t, s) a = st₁.includeData.1.raw.fieldAt (t, s) a := by
  funext y
  simp only [FloerCylinderInput.fieldAt, FloerStage.includeData, hH]
  rfl

private theorem corrected_eq_of_J
    (C₀ : FloerConnectionData st₀.includeData.1.raw)
    (C₁ : FloerConnectionData st₁.includeData.1.raw)
    {s : ℝ} (hJ : st₀.path.J s = st₁.path.J s) (a : T.M) {y : T.E}
    (hy : y ∈ (st₀.includeData.1.raw.localChart a).target) :
    C₀.corrected s a y = C₁.corrected s a y := by
  have hm : st₀.includeData.1.raw.metricAt s a = st₁.includeData.1.raw.metricAt s a := by
    funext z v w
    simp only [FloerCylinderInput.metricAt, FloerCylinderInput.floerMetric,
      FloerStage.includeData, hJ]
    rfl
  have hl : C₀.lc s a y = C₁.lc s a y := by
    ext u v
    refine Connection.connection_unique st₀.includeData.1.raw
      (Connection.gAt st₀.includeData.1.raw s a y)
      (Connection.gAt_symm st₀.includeData.1.raw s a hy)
      (fun _ hv => Connection.gAt_pos st₀.includeData.1.raw s a hy hv)
      (fun u v => C₀.lc s a y u v) (fun u v => C₁.lc s a y u v)
      (C₀.symmetric s a y hy) (C₁.symmetric s a y hy) (fun u p' q' => ?_) u v
    simp only [← Connection.metricAt_eq st₀.includeData.1.raw s a hy]
    rw [← C₀.metric s a y hy, hm, ← C₁.metric s a y hy]
    rfl
  refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
  have h0 := FloerConnectionData.corrected_apply C₀ s a y v w
  have h1 := FloerConnectionData.corrected_apply C₁ s a y v w
  exact h0.trans ((by rw [complexAt_eq_of_J st₀ st₁ hJ a, hl]; rfl : _ = _).trans h1.symm)

private theorem end_ae_zero_ball
    (C : ℝ)
    (hC : ∀ y : PlaneCoord, C ≤ |y 1| →
      st₀.path.H (y 1) = st₁.path.H (y 1) ∧
      st₀.path.J (y 1) = st₁.path.J (y 1) ∧
      floerPoint st₀.map y = floerPoint st₁.map y)
    (σ : PlaneCoord → (T.E ≃L[ℝ] T.E))
    (hσend : ∀ y : PlaneCoord, C ≤ |y 1| → σ y = ContinuousLinearEquiv.refl ℝ T.E)
    (C₀ : FloerConnectionData st₀.includeData.1.raw)
    (C₁ : FloerConnectionData st₁.includeData.1.raw)
    (ξ : FloerAlong st₀.includeData.1.raw) (η : FloerForms st₀.includeData.1.raw)
    (η' : FloerForms st₁.includeData.1.raw)
    (hw₀ : FloerWeakEquation C₀ .trajectory ξ η)
    (hw₁ : FloerWeakEquation C₁ .trajectory (fun y => σ y (ξ y)) η')
    {z : PlaneCoord} {r : ℝ}
    (hBsub : closedBall z r ⊆ {y : PlaneCoord | C < |y 1|})
    (hBchart : closedBall z r ⊆
      st₀.includeData.1.raw.liftMap ⁻¹'
        (st₀.includeData.1.raw.localChart (st₀.includeData.1.raw.liftMap z)).source) :
    ∀ᵐ y ∂volume.restrict (ball z r),
      (show PlaneCoord →L[ℝ] T.E from η' y) =
        (σ y : T.E →L[ℝ] T.E).comp (show PlaneCoord →L[ℝ] T.E from η y) := by
  haveI := T.σ.manifold
  haveI := T.σ.finite
  obtain ⟨n, ⟨eE⟩⟩ : ∃ n, Nonempty (T.E ≃L[ℝ] (Fin n → ℝ)) :=
    ⟨_, ⟨(Module.finBasis ℝ T.E).equivFun.toContinuousLinearEquiv⟩⟩
  have hbc : IsCompact (closure (ball z r)) :=
    (isCompact_closedBall z r).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall
  have hcl : closure (ball z r) ⊆ closedBall z r := closure_ball_subset_closedBall
  have hmap_eq : ∀ y ∈ closure (ball z r),
      st₀.includeData.1.raw.liftMap y = st₁.includeData.1.raw.liftMap y := fun y hy =>
    (hC y (hBsub (hcl hy)).le).2.2
  have hσ_eq : ∀ y ∈ closure (ball z r), σ y = ContinuousLinearEquiv.refl ℝ T.E := fun y hy =>
    hσend y (hBsub (hcl hy)).le
  let base : T.M := st₀.includeData.1.raw.liftMap z
  let P₀ : FloerPatch st₀.includeData.1.raw :=
    { base := base
      dim := n
      frame := eE
      region := ball z r
      isOpen_region := isOpen_ball
      isCompact_closure := hbc
      inPatch := fun y hy => hBchart (hcl hy) }
  let P₁ : FloerPatch st₁.includeData.1.raw :=
    { base := base
      dim := n
      frame := eE
      region := ball z r
      isOpen_region := isOpen_ball
      isCompact_closure := hbc
      inPatch := fun y hy => by
        have h := hBchart (hcl hy)
        change st₁.includeData.1.raw.liftMap y ∈ _
        rwa [← hmap_eq y hy] }
  obtain ⟨⟨U, V, hjet₀⟩, hform₀⟩ := hw₀ P₀
  have hjet₁ : P₁.IsFirstJet (fun y => σ y (ξ y)) U V := by
    refine ⟨fun d i => ?_, fun d i => ?_⟩
    · refine weak_congr isOpen_ball (hjet₀.1 d i) ?_ EventuallyEq.rfl
      filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
      show eE (st₀.includeData.1.raw.localChart base (st₀.includeData.1.raw.liftMap y)) i =
        eE (st₁.includeData.1.raw.localChart base (st₁.includeData.1.raw.liftMap y)) i
      rw [hmap_eq y (subset_closure hy)]
      rfl
    · refine weak_congr isOpen_ball (hjet₀.2 d i) ?_ EventuallyEq.rfl
      filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
      show eE (st₀.includeData.1.raw.toCoords base (st₀.includeData.1.raw.liftMap y) (ξ y)) i =
        eE (st₁.includeData.1.raw.toCoords base (st₁.includeData.1.raw.liftMap y) (σ y (ξ y))) i
      rw [hmap_eq y (subset_closure hy), hσ_eq y (subset_closure hy)]
      rfl
  have h1 := hform₀ U V hjet₀
  have h2 := (hw₁ P₁).2 U V hjet₁
  filter_upwards [h1, h2, ae_restrict_mem isOpen_ball.measurableSet] with y h1y h2y hy
  have hyc : y ∈ closure (ball z r) := subset_closure hy
  have hCy := hC y (hBsub (hcl hyc)).le
  have hH := hCy.1
  have hJ := hCy.2.1
  have hu : st₀.includeData.1.raw.liftMap y = st₁.includeData.1.raw.liftMap y := hCy.2.2
  have hσy := hσ_eq y hyc
  have hmem_src : st₀.includeData.1.raw.liftMap y ∈
      (st₀.includeData.1.raw.localChart base).source := hBchart (hcl hyc)
  have hmem_tgt : st₀.includeData.1.raw.localChart base (st₀.includeData.1.raw.liftMap y) ∈
      (st₀.includeData.1.raw.localChart base).target :=
    (st₀.includeData.1.raw.localChart base).map_source hmem_src
  have hmem_chart : st₀.includeData.1.raw.liftMap y ∈ (chartAt T.B base).source := by
    rwa [show st₀.includeData.1.raw.localChart base = extChartAt T.I base from rfl,
      extChartAt_source] at hmem_src
  have hcorr := corrected_eq_of_J st₀ st₁ C₀ C₁ hJ base hmem_tgt
  have hcx := complexAt_eq_of_J st₀ st₁ hJ base
  have hfld := fieldAt_eq_of_H st₀ st₁ hH base (t := y 0)
  ext v
  have hv1 := h1y v
  have hv2 := h2y v
  have hprinc_eq :
      floerPrincipalValue C₀ .trajectory base (floerTS y) (P₀.vCoord ξ y)
          (FloerColumns.atPoint (F := st₀.includeData.1.raw) U y)
          (FloerColumns.atPoint (F := st₀.includeData.1.raw) V y) (floerTS v) =
      floerPrincipalValue C₁ .trajectory base (floerTS y)
          (P₁.vCoord (fun y => σ y (ξ y)) y)
          (FloerColumns.atPoint (F := st₁.includeData.1.raw) U y)
          (FloerColumns.atPoint (F := st₁.includeData.1.raw) V y) (floerTS v) := by
    have hvc : P₁.vCoord (fun y => σ y (ξ y)) y = P₀.vCoord ξ y := by
      show st₁.includeData.1.raw.toCoords base (st₁.includeData.1.raw.liftMap y) (σ y (ξ y)) =
        st₀.includeData.1.raw.toCoords base (st₀.includeData.1.raw.liftMap y) (ξ y)
      rw [← hu, hσy]
      rfl
    have huc : st₁.includeData.1.raw.localMap base (y 0, y 1) =
        st₀.includeData.1.raw.localMap base (y 0, y 1) := by
      show st₁.includeData.1.raw.localChart base (st₁.includeData.1.raw.liftMap y) =
        st₀.includeData.1.raw.localChart base (st₀.includeData.1.raw.liftMap y)
      rw [← hu]
      rfl
    have huc0 : st₀.includeData.1.raw.localMap base (y 0, y 1) =
        st₀.includeData.1.raw.localChart base (st₀.includeData.1.raw.liftMap y) := rfl
    have htor : C₀.torsion (y 1) base (st₀.includeData.1.raw.localMap base (y 0, y 1)) =
        C₁.torsion (y 1) base (st₀.includeData.1.raw.localMap base (y 0, y 1)) := by
      ext a' b'
      have h0 := FloerConnectionData.torsion_apply C₀ (y 1) base
        (st₀.includeData.1.raw.localMap base (y 0, y 1)) a' b'
      have h1 := FloerConnectionData.torsion_apply C₁ (y 1) base
        (st₀.includeData.1.raw.localMap base (y 0, y 1)) a' b'
      exact h0.trans ((by rw [huc0, hcorr]; rfl : _ = _).trans h1.symm)
    rw [hvc]
    unfold floerPrincipalValue floerPrincipalTensor
    dsimp only [floerTS]
    rw [huc, hcx, hfld, htor, huc0, hcorr]
    rfl
  have hto : st₀.includeData.1.raw.toCoords base (st₀.includeData.1.raw.liftMap y) (η' y v) =
      st₀.includeData.1.raw.toCoords base (st₀.includeData.1.raw.liftMap y) (η y v) := by
    have hv2' : st₀.includeData.1.raw.toCoords base (st₀.includeData.1.raw.liftMap y) (η' y v) =
        floerPrincipalValue C₁ .trajectory base (floerTS y)
          (P₁.vCoord (fun y => σ y (ξ y)) y)
          (FloerColumns.atPoint (F := st₁.includeData.1.raw) U y)
          (FloerColumns.atPoint (F := st₁.includeData.1.raw) V y) (floerTS v) := by
      change st₀.includeData.1.raw.toCoords base (st₁.includeData.1.raw.liftMap y) (η' y v) = _ at hv2
      rwa [← hu] at hv2
    rw [hv2', ← hprinc_eq]
    exact hv1.symm
  have hfc := Connection.fromCoords_toCoords st₀.includeData.1.raw base hmem_chart
  have hleft : η' y v = η y v :=
    (hfc (η' y v)).symm.trans ((congrArg _ hto).trans (hfc (η y v)))
  simpa only [ContinuousLinearMap.comp_apply, hσy] using hleft

private theorem end_ae_zero
    (C : ℝ)
    (hC : ∀ y : PlaneCoord, C ≤ |y 1| →
      st₀.path.H (y 1) = st₁.path.H (y 1) ∧
      st₀.path.J (y 1) = st₁.path.J (y 1) ∧
      floerPoint st₀.map y = floerPoint st₁.map y)
    (σ : PlaneCoord → (T.E ≃L[ℝ] T.E))
    (hσend : ∀ y : PlaneCoord, C ≤ |y 1| → σ y = ContinuousLinearEquiv.refl ℝ T.E)
    (C₀ : FloerConnectionData st₀.includeData.1.raw)
    (C₁ : FloerConnectionData st₁.includeData.1.raw)
    (ξ : FloerAlong st₀.includeData.1.raw) (η : FloerForms st₀.includeData.1.raw)
    (η' : FloerForms st₁.includeData.1.raw)
    (hw₀ : FloerWeakEquation C₀ .trajectory ξ η)
    (hw₁ : FloerWeakEquation C₁ .trajectory (fun y => σ y (ξ y)) η') :
    ∀ᵐ y ∂volume.restrict {y : PlaneCoord | C < |y 1|},
      (show PlaneCoord →L[ℝ] T.E from η' y) =
        (σ y : T.E →L[ℝ] T.E).comp (show PlaneCoord →L[ℝ] T.E from η y) := by
  haveI := T.σ.manifold
  let Ω : Set PlaneCoord := {y : PlaneCoord | C < |y 1|}
  have hΩopen : IsOpen Ω :=
    isOpen_lt continuous_const (continuous_abs.comp
      (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous)
  have hball : ∀ z ∈ Ω, ∃ r > 0, closedBall z r ⊆ Ω ∧
      closedBall z r ⊆ st₀.includeData.1.raw.liftMap ⁻¹'
        (st₀.includeData.1.raw.localChart (st₀.includeData.1.raw.liftMap z)).source := by
    intro z hz
    have h1 : IsOpen (st₀.includeData.1.raw.liftMap ⁻¹'
        (st₀.includeData.1.raw.localChart (st₀.includeData.1.raw.liftMap z)).source) :=
      (isOpen_extChartAt_source (I := st₀.includeData.1.raw.target.I)
        (st₀.includeData.1.raw.liftMap z)).preimage (outward_cont st₀.includeData.1.raw.map true)
    have hz1 : z ∈ Ω ∩ st₀.includeData.1.raw.liftMap ⁻¹'
        (st₀.includeData.1.raw.localChart (st₀.includeData.1.raw.liftMap z)).source :=
      ⟨hz, mem_extChartAt_source (I := st₀.includeData.1.raw.target.I)
        (st₀.includeData.1.raw.liftMap z)⟩
    obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.1 ((hΩopen.inter h1).mem_nhds hz1)
    exact ⟨r, hr, hsub.trans inter_subset_left, hsub.trans inter_subset_right⟩
  choose r hr0 hrΩ hrC using fun z : Ω => hball z.1 z.2
  have hcov : Ω ⊆ ⋃ z : Ω, ball z.1 (r z) := fun z hz =>
    mem_iUnion.2 ⟨⟨z, hz⟩, mem_ball_self (hr0 ⟨z, hz⟩)⟩
  obtain ⟨S, hSc, hScov⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun z : Ω => ball z.1 (r z)) (fun _ => isOpen_ball)
  have hΩsub : Ω ⊆ ⋃ z ∈ S, ball z.1 (r z) := hcov.trans hScov.symm.subset
  have hnull : ∀ z ∈ S, volume (ball z.1 (r z) ∩
      {y | (show PlaneCoord →L[ℝ] T.E from η' y) ≠
        (σ y : T.E →L[ℝ] T.E).comp (show PlaneCoord →L[ℝ] T.E from η y)}) = 0 := by
    intro z _
    have h := end_ae_zero_ball st₀ st₁ C hC σ hσend C₀ C₁ ξ η η' hw₀ hw₁ (hrΩ z) (hrC z)
    rw [ae_iff, Measure.restrict_apply'] at h
    · simpa only [inter_comm] using h
    · exact isOpen_ball.measurableSet
  rw [ae_iff, Measure.restrict_apply' hΩopen.measurableSet]
  refine measure_mono_null (show {y | ¬ (show PlaneCoord →L[ℝ] T.E from η' y) =
        (σ y : T.E →L[ℝ] T.E).comp (show PlaneCoord →L[ℝ] T.E from η y)} ∩ Ω ⊆
      ⋃ z ∈ S, ball z.1 (r z) ∩ {y | (show PlaneCoord →L[ℝ] T.E from η' y) ≠
        (σ y : T.E →L[ℝ] T.E).comp (show PlaneCoord →L[ℝ] T.E from η y)} from ?_)
      (measure_biUnion_null_iff hSc |>.2 hnull)
  rintro y ⟨hneq, hyΩ⟩
  obtain ⟨z, hzS, hyB⟩ := mem_iUnion₂.1 (hΩsub hyΩ)
  exact mem_iUnion₂.2 ⟨z, hzS, hyB, hneq⟩

end EndAgreement

/-! ### Patchwise zeroth-order identity and Sobolev multiplication bound -/

section Patch

variable {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ} {R : ℕ}
  (st₀ st₁ : FloerStage T p q k δ R)
  (C₀ : FloerConnectionData st₀.includeData.1.raw)
  (C₁ : FloerConnectionData st₁.includeData.1.raw)

/-- Pack `(s, t, (y₀, ∂ₜy₀, ∂ₛy₀, y₁, ∂ₜy₁, ∂ₛy₁), (M, ∂ₜM, ∂ₛM))`. -/
private abbrev StageJet (T : FloerTarget) :=
  ℝ × ℝ × (Fin 6 → T.E) × (Fin 3 → (T.E →L[ℝ] T.E))

private def stageDom (a b : T.M) : Set (StageJet T) :=
  {w | w.2.2.1 0 ∈ (extChartAt T.I a).target ∧ w.2.2.1 3 ∈ (extChartAt T.I b).target}

private theorem isOpen_stageDom (a b : T.M) : IsOpen (stageDom (T := T) a b) := by
  haveI := T.σ.manifold
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  exact ((isOpen_extChartAt_target a).preimage
      ((continuous_apply 0).comp (continuous_fst.comp (continuous_snd.comp continuous_snd)))).inter
    ((isOpen_extChartAt_target b).preimage
      ((continuous_apply 3).comp (continuous_fst.comp (continuous_snd.comp continuous_snd))))

private def qtS (a b : T.M) (w : StageJet T) (v : T.E) : T.E :=
  (show T.E from zt (x := st₁.includeData.1) C₁ b w.1 w.2.1 (w.2.2.1 3) (w.2.2.1 4) (w.2.2.2 0 v)) -
    w.2.2.2 0 (show T.E from zt (x := st₀.includeData.1) C₀ a w.1 w.2.1 (w.2.2.1 0) (w.2.2.1 1) v) +
    w.2.2.2 1 v

private def qsS (a b : T.M) (w : StageJet T) (v : T.E) : T.E :=
  (show T.E from za (x := st₁.includeData.1) C₁ b w.1 (w.2.2.1 3) (w.2.2.1 5) (w.2.2.2 0 v)) -
    w.2.2.2 0 (show T.E from za (x := st₀.includeData.1) C₀ a w.1 (w.2.2.1 0) (w.2.2.1 2) v) +
    w.2.2.2 2 v

private def xiValS (a b : T.M) (d : Fin 2) (w : StageJet T) (v : T.E) : T.E :=
  (1 / 2 : ℝ) • (if d = 0 then
    qtS st₀ st₁ C₀ C₁ a b w v -
      (show T.E from st₁.includeData.1.raw.complexAt w.1 b (w.2.2.1 3)
        (qsS st₀ st₁ C₀ C₁ a b w v))
  else
    qsS st₀ st₁ C₀ C₁ a b w v +
      (show T.E from st₁.includeData.1.raw.complexAt w.1 b (w.2.2.1 3)
        (qtS st₀ st₁ C₀ C₁ a b w v)))

private def xiLinS (a b : T.M) (d : Fin 2) (w : StageJet T) : T.E →ₗ[ℝ] T.E where
  toFun := xiValS st₀ st₁ C₀ C₁ a b d w
  map_add' u v := by
    unfold xiValS qtS qsS zt za
    dsimp only
    simp only [map_add, map_sub, ContinuousLinearMap.add_apply]
    split_ifs <;> module
  map_smul' r v := by
    unfold xiValS qtS qsS zt za
    dsimp only
    simp only [_root_.map_smul, map_sub, map_add, ContinuousLinearMap.smul_apply,
      RingHom.id_apply]
    split_ifs <;> module

private def xiLS (a b : T.M) (d : Fin 2) (w : StageJet T) : T.E →L[ℝ] T.E :=
  letI : FiniteDimensional ℝ T.E := T.σ.finite
  LinearMap.toContinuousLinearMap (xiLinS st₀ st₁ C₀ C₁ a b d w)

private theorem xiLS_apply (a b : T.M) (d : Fin 2) (w : StageJet T) (v : T.E) :
    xiLS st₀ st₁ C₀ C₁ a b d w v = xiValS st₀ st₁ C₀ C₁ a b d w v := rfl

private theorem diff_identityS (a b : T.M) (w : StageJet T) (d : Fin 2)
    (v dvt dvs : T.E)
    (hc : ∀ u, (show T.E from st₁.includeData.1.raw.complexAt w.1 b (w.2.2.1 3) (w.2.2.2 0 u)) =
      w.2.2.2 0 (show T.E from st₀.includeData.1.raw.complexAt w.1 a (w.2.2.1 0) u)) :
    (show T.E from princ (x := st₁.includeData.1) C₁ b w.1 w.2.1 (w.2.2.1 3) (w.2.2.1 4) (w.2.2.1 5) d
        (w.2.2.2 0 v) (w.2.2.2 1 v + w.2.2.2 0 dvt) (w.2.2.2 2 v + w.2.2.2 0 dvs)) -
      w.2.2.2 0 (show T.E from princ (x := st₀.includeData.1) C₀ a w.1 w.2.1 (w.2.2.1 0) (w.2.2.1 1)
        (w.2.2.1 2) d v dvt dvs) =
    xiValS st₀ st₁ C₀ C₁ a b d w v := by
  dsimp only at hc
  unfold princ xiValS qtS qsS
  dsimp only
  split_ifs
  · simp only [_root_.map_smul, map_sub, map_add, ← hc]
    module
  · simp only [_root_.map_smul, map_sub, map_add, ← hc]
    module

private theorem contDiffOn_xiLS (a b : T.M) (d : Fin 2) :
    ContDiffOn ℝ ∞ (xiLS st₀ st₁ C₀ C₁ a b d) (stageDom (T := T) a b) := by
  haveI := T.σ.finite
  refine contDiffOn_clm_apply.2 fun v => ?_
  have heV : ∀ i : Fin 6, ContDiff ℝ ∞ (fun w : StageJet T => w.2.2.1 i) := fun i =>
    (contDiff_apply ℝ T.E i).comp (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))
  have heM : ∀ i : Fin 3, ContDiff ℝ ∞ (fun w : StageJet T => w.2.2.2 i) := fun i =>
    (contDiff_apply ℝ (T.E →L[ℝ] T.E) i).comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
  have hpt : ∀ (st : FloerStage T p q k δ R) (C : FloerConnectionData st.includeData.1.raw)
      (c : T.M) (i : Fin 6),
      (∀ w ∈ stageDom (T := T) a b, w.2.2.1 i ∈ (extChartAt T.I c).target) →
      (∀ u : StageJet T → T.E, ContDiffOn ℝ ∞ u (stageDom (T := T) a b) →
        ∀ u' : StageJet T → T.E, ContDiffOn ℝ ∞ u' (stageDom (T := T) a b) →
        ContDiffOn ℝ ∞ (fun w => (show T.E from C.corrected w.1 c (w.2.2.1 i) (u w) (u' w)))
          (stageDom (T := T) a b)) ∧
      ContDiffOn ℝ ∞ (fun w => (show T.E from st.includeData.1.raw.fieldAt (w.2.1, w.1) c (w.2.2.1 i)))
        (stageDom (T := T) a b) ∧
      ContDiffOn ℝ ∞ (fun w => (show T.E →L[ℝ] T.E from
          fderiv ℝ (st.includeData.1.raw.fieldAt (w.2.1, w.1) c) (w.2.2.1 i)))
        (stageDom (T := T) a b) ∧
      ∀ u : T.E, ContDiffOn ℝ ∞ (fun w => (show T.E from
          st.includeData.1.raw.complexAt w.1 c (w.2.2.1 i) u))
        (stageDom (T := T) a b) := by
    intro st C c i hi
    have h1 : ContDiffOn ℝ ∞ (fun w : StageJet T => (w.1, w.2.2.1 i)) (stageDom (T := T) a b) :=
      (contDiff_fst.prod (heV i)).contDiffOn
    have h1m : MapsTo (fun w : StageJet T => (w.1, w.2.2.1 i)) (stageDom (T := T) a b)
        (univ ×ˢ (st.includeData.1.raw.localChart c).target) := fun w hw => ⟨mem_univ _, hi w hw⟩
    have h2 : ContDiffOn ℝ ∞ (fun w : StageJet T => ((w.2.1, w.1), w.2.2.1 i))
        (stageDom (T := T) a b) :=
      (((contDiff_fst.comp contDiff_snd).prod contDiff_fst).prod (heV i)).contDiffOn
    have h2m : MapsTo (fun w : StageJet T => ((w.2.1, w.1), w.2.2.1 i)) (stageDom (T := T) a b)
        (univ ×ˢ (st.includeData.1.raw.localChart c).target) := fun w hw => ⟨mem_univ _, hi w hw⟩
    refine ⟨fun u hu u' hu' => ?_, ?_, ?_, fun u => ?_⟩
    · have h := ((Connection.corrected_smooth_changes st.includeData.1.raw C).1 c).comp h1 h1m
      exact (h.clm_apply hu).clm_apply hu'
    · exact (contDiffOn_fieldAt st.includeData.1.raw c).comp h2 h2m
    · exact (contDiffOn_fderiv_fieldAt st.includeData.1.raw c).comp h2 h2m
    · exact (Connection.contDiffOn_complexAt_apply st.includeData.1.raw c u).comp h1 h1m
  have ha := hpt st₀ C₀ a 0 (fun _ hw => hw.1)
  have hb := hpt st₁ C₁ b 3 (fun _ hw => hw.2)
  have hcx : ∀ u : StageJet T → T.E, ContDiffOn ℝ ∞ u (stageDom (T := T) a b) →
      ContDiffOn ℝ ∞ (fun w => (show T.E from
          st₁.includeData.1.raw.complexAt w.1 b (w.2.2.1 3) (u w)))
        (stageDom (T := T) a b) := by
    intro u hu
    exact (contDiffOn_clm_apply.2 hb.2.2.2).clm_apply hu
  have hv : ContDiffOn ℝ ∞ (fun _ : StageJet T => v) (stageDom (T := T) a b) := contDiffOn_const
  have hM0 := (heM 0).contDiffOn (s := stageDom (T := T) a b)
  have hM1 := (heM 1).contDiffOn (s := stageDom (T := T) a b)
  have hM2 := (heM 2).contDiffOn (s := stageDom (T := T) a b)
  have hMv := hM0.clm_apply hv
  have hqt : ContDiffOn ℝ ∞ (fun w => qtS st₀ st₁ C₀ C₁ a b w v) (stageDom (T := T) a b) := by
    have z0 : ContDiffOn ℝ ∞ (fun w => (show T.E from zt (x := st₀.includeData.1) C₀ a w.1 w.2.1
        (w.2.2.1 0) (w.2.2.1 1) v)) (stageDom (T := T) a b) :=
      (ha.1 _ hv _ ((heV 1).contDiffOn.sub ha.2.1)).sub (ha.2.2.1.clm_apply hv)
    have z1 : ContDiffOn ℝ ∞ (fun w => (show T.E from zt (x := st₁.includeData.1) C₁ b w.1 w.2.1
        (w.2.2.1 3) (w.2.2.1 4) (w.2.2.2 0 v))) (stageDom (T := T) a b) :=
      (hb.1 _ hMv _ ((heV 4).contDiffOn.sub hb.2.1)).sub (hb.2.2.1.clm_apply hMv)
    exact (z1.sub (hM0.clm_apply z0)).add (hM1.clm_apply hv)
  have hqs : ContDiffOn ℝ ∞ (fun w => qsS st₀ st₁ C₀ C₁ a b w v) (stageDom (T := T) a b) := by
    have z0 : ContDiffOn ℝ ∞ (fun w => (show T.E from za (x := st₀.includeData.1) C₀ a w.1
        (w.2.2.1 0) (w.2.2.1 2) v)) (stageDom (T := T) a b) :=
      ha.1 _ hv _ (heV 2).contDiffOn
    have z1 : ContDiffOn ℝ ∞ (fun w => (show T.E from za (x := st₁.includeData.1) C₁ b w.1
        (w.2.2.1 3) (w.2.2.1 5) (w.2.2.2 0 v))) (stageDom (T := T) a b) :=
      hb.1 _ hMv _ (heV 5).contDiffOn
    exact (z1.sub (hM0.clm_apply z0)).add (hM2.clm_apply hv)
  show ContDiffOn ℝ ∞ (fun w => xiValS st₀ st₁ C₀ C₁ a b d w v) (stageDom (T := T) a b)
  unfold xiValS
  split_ifs
  · exact (hqt.sub (hcx _ hqs)).const_smul _
  · exact (hqs.add (hcx _ hqt)).const_smul _

private def fibreM (σ : PlaneCoord → (T.E ≃L[ℝ] T.E)) (a b : T.M) (y : PlaneCoord) :
    T.E →L[ℝ] T.E :=
  floerFibreCoord a b (floerPoint st₀.map y) (floerPoint st₁.map y) (σ y : T.E →L[ℝ] T.E)

private def packS (σ : PlaneCoord → (T.E ≃L[ℝ] T.E)) (a b : T.M) (y : PlaneCoord) : StageJet T :=
  let u₀ := fun z => extChartAt T.I a (floerPoint st₀.map z)
  let u₁ := fun z => extChartAt T.I b (floerPoint st₁.map z)
  let M := fibreM st₀ st₁ σ a b
  (y 1, y 0,
    ![u₀ y, fderiv ℝ u₀ y (planeDir 0), fderiv ℝ u₀ y (planeDir 1),
      u₁ y, fderiv ℝ u₁ y (planeDir 0), fderiv ℝ u₁ y (planeDir 1)],
    ![M y, fderiv ℝ M y (planeDir 0), fderiv ℝ M y (planeDir 1)])

private theorem fibreM_toCoords (σ : PlaneCoord → (T.E ≃L[ℝ] T.E)) (a b : T.M) {y : PlaneCoord}
    (ha : floerPoint st₀.map y ∈ (extChartAt T.I a).source) (u : T.E) :
    fibreM st₀ st₁ σ a b y (st₀.includeData.1.raw.toCoords a (floerPoint st₀.map y) u) =
      st₁.includeData.1.raw.toCoords b (floerPoint st₁.map y) (σ y u) := by
  haveI := T.σ.manifold
  have ha' : floerPoint st₀.map y ∈ (chartAt T.B a).source := by
    rwa [extChartAt_source] at ha
  have h := Connection.fromCoords_toCoords st₀.includeData.1.raw a ha' u
  exact congrArg (fun w => st₁.includeData.1.raw.toCoords b (floerPoint st₁.map y) (σ y w)) h

private theorem complexAt_fibreM (σ : PlaneCoord → (T.E ≃L[ℝ] T.E))
    (hσJ : ∀ y : PlaneCoord, ∀ v : T.E,
      σ y ((st₀.path.J (y 1)).endo (floerPoint st₀.map y) v) =
        (st₁.path.J (y 1)).endo (floerPoint st₁.map y) (σ y v))
    (a b : T.M) {y : PlaneCoord}
    (ha : floerPoint st₀.map y ∈ (extChartAt T.I a).source)
    (hb : floerPoint st₁.map y ∈ (extChartAt T.I b).source) (v : T.E) :
    (show T.E from st₁.includeData.1.raw.complexAt (y 1) b (extChartAt T.I b (floerPoint st₁.map y))
        (fibreM st₀ st₁ σ a b y v)) =
      fibreM st₀ st₁ σ a b y
        (show T.E from st₀.includeData.1.raw.complexAt (y 1) a (extChartAt T.I a (floerPoint st₀.map y)) v) := by
  haveI := T.σ.manifold
  have ha' : floerPoint st₀.map y ∈ (chartAt T.B a).source := by rwa [extChartAt_source] at ha
  have hb' : floerPoint st₁.map y ∈ (chartAt T.B b).source := by rwa [extChartAt_source] at hb
  have hleft_a : (st₀.includeData.1.raw.localChart a).symm (extChartAt T.I a (floerPoint st₀.map y)) =
      floerPoint st₀.map y := (extChartAt T.I a).left_inv ha
  have hleft_b : (st₁.includeData.1.raw.localChart b).symm (extChartAt T.I b (floerPoint st₁.map y)) =
      floerPoint st₁.map y := (extChartAt T.I b).left_inv hb
  have k1 : ∀ u, mfderiv 𝓘(ℝ, T.E) T.I (extChartAt T.I a).symm (extChartAt T.I a (floerPoint st₀.map y))
      (mfderiv T.I 𝓘(ℝ, T.E) (extChartAt T.I a) (floerPoint st₀.map y) u) = u :=
    fun u => Connection.fromCoords_toCoords st₀.includeData.1.raw a ha' u
  have k2 : ∀ u, mfderiv 𝓘(ℝ, T.E) T.I (extChartAt T.I b).symm (extChartAt T.I b (floerPoint st₁.map y))
      (mfderiv T.I 𝓘(ℝ, T.E) (extChartAt T.I b) (floerPoint st₁.map y) u) = u :=
    fun u => Connection.fromCoords_toCoords st₁.includeData.1.raw b hb' u
  unfold FloerCylinderInput.complexAt fibreM floerFibreCoord
  dsimp only [FloerCylinderInput.fromCoords, FloerCylinderInput.toCoords,
    FloerCylinderInput.localChart, FloerStage.includeData]
  simp only [ContinuousLinearMap.comp_apply]
  rw [(extChartAt T.I a).left_inv ha, (extChartAt T.I b).left_inv hb]
  exact congrArg (mfderiv T.I 𝓘(ℝ, T.E) (extChartAt T.I b) (floerPoint st₁.map y))
    ((congrArg ((st₁.path.J (y 1)).endo (floerPoint st₁.map y)) (k2 _)).trans
      ((hσJ y _).symm.trans (congrArg (σ y) (k1 _).symm)))

private theorem ae_identityS
    (σ : PlaneCoord → (T.E ≃L[ℝ] T.E))
    (hσsm : ∀ (x₁ x₂ : T.M), ContDiffOn ℝ ∞
      (fun y : PlaneCoord =>
        floerFibreCoord x₁ x₂ (floerPoint st₀.map y) (floerPoint st₁.map y)
          (σ y : T.E →L[ℝ] T.E))
      {y | floerPoint st₀.map y ∈ (extChartAt T.I x₁).source ∧
        floerPoint st₁.map y ∈ (extChartAt T.I x₂).source})
    (hσJ : ∀ y : PlaneCoord, ∀ v : T.E,
      σ y ((st₀.path.J (y 1)).endo (floerPoint st₀.map y) v) =
        (st₁.path.J (y 1)).endo (floerPoint st₁.map y) (σ y v))
    (a b : T.M) {O : Set PlaneCoord} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOa : closure O ⊆ st₀.includeData.1.raw.liftMap ⁻¹' (extChartAt T.I a).source)
    (hOb : closure O ⊆ st₁.includeData.1.raw.liftMap ⁻¹' (extChartAt T.I b).source)
    (ξ : FloerAlong st₀.includeData.1.raw) (hξ : st₀.includeData.1.raw.IsLocalSobolev k ξ)
    (η : FloerForms st₀.includeData.1.raw) (η' : FloerForms st₁.includeData.1.raw)
    (hw₀ : FloerWeakEquation C₀ .trajectory ξ η)
    (hw₁ : FloerWeakEquation C₁ .trajectory (fun y => σ y (ξ y)) η') :
    ∀ᵐ y ∂volume.restrict O, ∀ d : Fin 2,
      (show T.E from st₁.includeData.1.raw.toCoords b (floerPoint st₁.map y)
          (((show PlaneCoord →L[ℝ] T.E from η' y) -
            (σ y : T.E →L[ℝ] T.E).comp (show PlaneCoord →L[ℝ] T.E from η y)) (planeDir d))) =
        xiValS st₀ st₁ C₀ C₁ a b d (packS st₀ st₁ σ a b y)
          (st₀.includeData.1.raw.toCoords a (floerPoint st₀.map y) (ξ y)) := by
  haveI := T.σ.manifold
  haveI := T.σ.finite
  let x₀ := st₀.includeData.1
  let x₁ := st₁.includeData.1
  have hk : 6 ≤ k := st₀.small.1
  obtain ⟨n, ⟨eE⟩⟩ : ∃ n, Nonempty (T.E ≃L[ℝ] (Fin n → ℝ)) :=
    ⟨_, ⟨(Module.finBasis ℝ T.E).equivFun.toContinuousLinearEquiv⟩⟩
  let P₀ : FloerPatch x₀.raw :=
    { base := a, dim := n, frame := eE, region := O, isOpen_region := hO,
      isCompact_closure := hOc, inPatch := hOa }
  let P₁ : FloerPatch x₁.raw :=
    { base := b, dim := n, frame := eE, region := O, isOpen_region := hO,
      isCompact_closure := hOc, inPatch := hOb }
  have hu₀ : ContDiffOn ℝ 2 (fun y => extChartAt T.I a (floerPoint st₀.map y)) O :=
    contDiffOn_ua (x := x₀) a hO hOc hOa
  have hu₁ : ContDiffOn ℝ 2 (fun y => extChartAt T.I b (floerPoint st₁.map y)) O :=
    contDiffOn_ua (x := x₁) b hO hOc hOb
  have hMsm : ContDiffOn ℝ ∞ (fibreM st₀ st₁ σ a b) O :=
    (hσsm a b).mono fun y hy => ⟨hOa (subset_closure hy), hOb (subset_closure hy)⟩
  let v : PlaneCoord → T.E := fun y => x₀.raw.toCoords a (floerPoint st₀.map y) (ξ y)
  have hvSob : IsChartSobolevVec O k 2 (fun y => eE (v y)) := hξ P₀
  obtain ⟨R, hR, hvR⟩ := exists_rep2 hO (by omega : 4 ≤ k) eE hvSob
  let W : PlaneCoord → T.E := fun y => fibreM st₀ st₁ σ a b y (R y)
  have hW : ContDiffOn ℝ 2 W O :=
    (hMsm.of_le (WithTop.coe_le_coe.2 le_top)).clm_apply hR
  have hjet₀ : P₀.IsFirstJet ξ
      (fun d y => fderiv ℝ (fun z => extChartAt T.I a (floerPoint st₀.map z)) y (planeDir d))
      (fun d y => fderiv ℝ R y (planeDir d)) :=
    ⟨columns_of_contDiffOn P₀ _ _ (hu₀.of_le (by norm_num)) EventuallyEq.rfl,
      columns_of_contDiffOn P₀ _ _ (hR.of_le (by norm_num)) hvR.symm⟩
  have hjet₁ : P₁.IsFirstJet (fun y => σ y (ξ y))
      (fun d y => fderiv ℝ (fun z => extChartAt T.I b (floerPoint st₁.map z)) y (planeDir d))
      (fun d y => fderiv ℝ W y (planeDir d)) := by
    refine ⟨columns_of_contDiffOn P₁ _ _ (hu₁.of_le (by norm_num)) EventuallyEq.rfl,
      columns_of_contDiffOn P₁ _ _ (hW.of_le (by norm_num)) ?_⟩
    filter_upwards [hvR, ae_restrict_mem hO.measurableSet] with y hyR hyO
    show fibreM st₀ st₁ σ a b y (R y) =
      x₁.raw.toCoords b (floerPoint st₁.map y) (σ y (ξ y))
    rw [← hyR, fibreM_toCoords st₀ st₁ σ a b (hOa (subset_closure hyO))]
  have h1 := (hw₀ P₀).2 _ _ hjet₀
  have h2 := (hw₁ P₁).2 _ _ hjet₁
  filter_upwards [h1, h2, hvR, ae_restrict_mem hO.measurableSet] with y h1y h2y hvy hy d
  have hyO : O ∈ 𝓝 y := hO.mem_nhds hy
  have dR : DifferentiableAt ℝ R y := (hR.contDiffAt hyO).differentiableAt (by norm_num)
  have dM : DifferentiableAt ℝ (fibreM st₀ st₁ σ a b) y :=
    (hMsm.contDiffAt hyO).differentiableAt (by exact_mod_cast le_top)
  have hWd : ∀ q : PlaneCoord, fderiv ℝ W y q =
      fderiv ℝ (fibreM st₀ st₁ σ a b) y q (v y) + fibreM st₀ st₁ σ a b y (fderiv ℝ R y q) := by
    intro q
    have h : HasFDerivAt W ((fibreM st₀ st₁ σ a b y).comp (fderiv ℝ R y) +
        (fderiv ℝ (fibreM st₀ st₁ σ a b) y).flip (R y)) y :=
      dM.hasFDerivAt.clm_apply dR.hasFDerivAt
    rw [h.fderiv, ContinuousLinearMap.add_apply, add_comm, hvy]
    rfl
  have hat : ∀ (F : FloerCylinderInput) (G : FloerColumns F),
      G.atPoint y (1, 0) = G 0 y ∧ G.atPoint y (0, 1) = G 1 y := fun F G => by
    simp [FloerColumns.atPoint]
  have e0 : x₀.raw.toCoords a (floerPoint st₀.map y) (η y (planeDir d)) =
      princ (x := x₀) C₀ a (y 1) (y 0) (extChartAt T.I a (floerPoint st₀.map y))
        (fderiv ℝ (fun z => extChartAt T.I a (floerPoint st₀.map z)) y (planeDir 0))
        (fderiv ℝ (fun z => extChartAt T.I a (floerPoint st₀.map z)) y (planeDir 1))
        d (v y) (fderiv ℝ R y (planeDir 0)) (fderiv ℝ R y (planeDir 1)) := by
    refine (h1y (planeDir d)).trans ((principal_eq (x := x₀) C₀ a (y 1) (y 0) d (v y) _ _).trans ?_)
    rw [(hat _ _).1, (hat _ _).2, (hat _ _).1, (hat _ _).2]
    rfl
  have e1 : x₁.raw.toCoords b (floerPoint st₁.map y) (η' y (planeDir d)) =
      princ (x := x₁) C₁ b (y 1) (y 0) (extChartAt T.I b (floerPoint st₁.map y))
        (fderiv ℝ (fun z => extChartAt T.I b (floerPoint st₁.map z)) y (planeDir 0))
        (fderiv ℝ (fun z => extChartAt T.I b (floerPoint st₁.map z)) y (planeDir 1))
        d (fibreM st₀ st₁ σ a b y (v y))
        (fderiv ℝ W y (planeDir 0)) (fderiv ℝ W y (planeDir 1)) := by
    have hvc : P₁.vCoord (fun y => σ y (ξ y)) y = fibreM st₀ st₁ σ a b y (v y) :=
      (fibreM_toCoords st₀ st₁ σ a b (hOa (subset_closure hy)) (ξ y)).symm
    have h2d := h2y (planeDir d)
    rw [hvc] at h2d
    refine h2d.trans ((principal_eq (x := x₁) C₁ b (y 1) (y 0) d
      (fibreM st₀ st₁ σ a b y (v y)) _ _).trans ?_)
    rw [(hat _ _).1, (hat _ _).2, (hat _ _).1, (hat _ _).2]
    rfl
  have hσ_tr : x₁.raw.toCoords b (floerPoint st₁.map y) (σ y (η y (planeDir d))) =
      fibreM st₀ st₁ σ a b y (x₀.raw.toCoords a (floerPoint st₀.map y) (η y (planeDir d))) :=
    (fibreM_toCoords st₀ st₁ σ a b (hOa (subset_closure hy)) _).symm
  have hcx := complexAt_fibreM st₀ st₁ σ hσJ a b
    (hOa (subset_closure hy)) (hOb (subset_closure hy))
  have hdiff := diff_identityS st₀ st₁ C₀ C₁ a b (packS st₀ st₁ σ a b y) d (v y)
    (fderiv ℝ R y (planeDir 0)) (fderiv ℝ R y (planeDir 1)) hcx
  have h12 : (st₁.includeData.1.raw.toCoords b (floerPoint st₁.map y))
      (((show PlaneCoord →L[ℝ] T.E from η' y) -
        (σ y : T.E →L[ℝ] T.E).comp (show PlaneCoord →L[ℝ] T.E from η y)) (planeDir d)) =
      (st₁.includeData.1.raw.toCoords b (floerPoint st₁.map y)) (η' y (planeDir d)) -
      (st₁.includeData.1.raw.toCoords b (floerPoint st₁.map y)) (σ y (η y (planeDir d))) :=
    _root_.map_sub (st₁.includeData.1.raw.toCoords b (floerPoint st₁.map y)) _ _
  dsimp only [x₀, x₁] at e0 e1 hσ_tr
  dsimp only at hdiff h12 ⊢
  exact h12.trans (by rw [e1, hσ_tr, e0, hWd (planeDir 0), hWd (planeDir 1)]; exact hdiff)

private theorem patch_boundS
    (σ : PlaneCoord → (T.E ≃L[ℝ] T.E))
    (hσsm : ∀ (x₁ x₂ : T.M), ContDiffOn ℝ ∞
      (fun y : PlaneCoord =>
        floerFibreCoord x₁ x₂ (floerPoint st₀.map y) (floerPoint st₁.map y)
          (σ y : T.E →L[ℝ] T.E))
      {y | floerPoint st₀.map y ∈ (extChartAt T.I x₁).source ∧
        floerPoint st₁.map y ∈ (extChartAt T.I x₂).source})
    (a b : T.M) {n : ℕ} (e : T.E ≃L[ℝ] (Fin n → ℝ)) (d : Fin 2)
    {O U1 V1 : Set PlaneCoord} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOa : closure O ⊆ st₀.includeData.1.raw.liftMap ⁻¹' (extChartAt T.I a).source)
    (hOb : closure O ⊆ st₁.includeData.1.raw.liftMap ⁻¹' (extChartAt T.I b).source)
    (hU1 : IsOpen U1) (hU1O : IsChartRelCompact U1 O) (hV1 : IsOpen V1)
    (hVU : IsChartRelCompact V1 U1) :
    ∃ Cst : ℝ≥0∞, Cst ≠ ⊤ ∧ ∀ v : PlaneCoord → T.E,
      (∀ i, IsChartSobolev U1 (k - 1) 2 (fun y => e (v y) i)) →
      (∀ j, IsChartSobolev V1 (k - 1) 2
        (fun y => e (xiValS st₀ st₁ C₀ C₁ a b d (packS st₀ st₁ σ a b y) (v y)) j)) ∧
      ∑ j, chartSobolevENorm V1 (k - 1) 2
          (fun y => e (xiValS st₀ st₁ C₀ C₁ a b d (packS st₀ st₁ σ a b y) (v y)) j) ≤
        Cst * ∑ i, chartSobolevENorm U1 (k - 1) 2 (fun y => e (v y) i) := by
  haveI := T.σ.manifold
  haveI := T.σ.finite
  let x₀ := st₀.includeData.1
  let x₁ := st₁.includeData.1
  have hk : 6 ≤ k := st₀.small.1
  have hU1sub : U1 ⊆ O := subset_closure.trans hU1O.2
  have hOa' : O ⊆ x₀.raw.liftMap ⁻¹' (extChartAt T.I a).source := subset_closure.trans hOa
  have hOb' : O ⊆ x₁.raw.liftMap ⁻¹' (extChartAt T.I b).source := subset_closure.trans hOb
  have hu₀ : ContDiffOn ℝ 2 (fun y => extChartAt T.I a (floerPoint st₀.map y)) O :=
    contDiffOn_ua (x := x₀) a hO hOc hOa
  have hu₁ : ContDiffOn ℝ 2 (fun y => extChartAt T.I b (floerPoint st₁.map y)) O :=
    contDiffOn_ua (x := x₁) b hO hOc hOb
  have hMsm : ContDiffOn ℝ ∞ (fibreM st₀ st₁ σ a b) O :=
    (hσsm a b).mono fun y hy => ⟨hOa' hy, hOb' hy⟩
  set ι := Unit ⊕ (Fin 6 × Fin n) ⊕ (Fin 3 × Fin n × Fin n) with hι
  set eqv : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι with heqv
  set Emat : Fin n × Fin n → (T.E →L[ℝ] T.E) := fun q =>
    (e.symm : (Fin n → ℝ) →L[ℝ] T.E).comp
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) q.2).smulRight
        (Pi.single q.1 (1 : ℝ) : Fin n → ℝ)).comp (e : T.E →L[ℝ] (Fin n → ℝ))) with hEmat
  set G : (Fin (Fintype.card ι) → ℝ) →L[ℝ]
      ℝ × (Fin 6 → T.E) × (Fin 3 → (T.E →L[ℝ] T.E)) :=
    (ContinuousLinearMap.proj (eqv (Sum.inl ()))).prod
      ((ContinuousLinearMap.pi fun m =>
        (e.symm : (Fin n → ℝ) →L[ℝ] T.E).comp
          (ContinuousLinearMap.pi fun j =>
            ContinuousLinearMap.proj (eqv (Sum.inr (Sum.inl (m, j)))))).prod
       (ContinuousLinearMap.pi fun r =>
        ∑ q : Fin n × Fin n,
          (ContinuousLinearMap.proj (eqv (Sum.inr (Sum.inr (r, q))))).smulRight (Emat q))) with hG
  set enc : ℝ → (Fin 6 → T.E) → (Fin 3 → (T.E →L[ℝ] T.E)) → Fin (Fintype.card ι) → ℝ :=
    fun s vs ms i =>
      match eqv.symm i with
      | Sum.inl () => s
      | Sum.inr (Sum.inl (m, j)) => e (vs m) j
      | Sum.inr (Sum.inr (r, i', j')) => e (ms r (e.symm (Pi.single j' 1))) i' with henc
  have hGc : ∀ s vs ms, G (enc s vs ms) = (s, vs, ms) := by
    intro s vs ms
    refine Prod.ext ?_ (Prod.ext (funext fun m => ?_) (funext fun r => ?_))
    · show enc s vs ms (eqv (Sum.inl ())) = s
      simp only [henc, Equiv.symm_apply_apply]
    · show e.symm (fun j => enc s vs ms (eqv (Sum.inr (Sum.inl (m, j))))) = vs m
      have : (fun j => enc s vs ms (eqv (Sum.inr (Sum.inl (m, j))))) = e (vs m) := funext fun j => by
        simp only [henc, Equiv.symm_apply_apply]
      rw [this, e.symm_apply_apply]
    · refine ContinuousLinearMap.ext fun u => ?_
      apply e.injective
      funext i'
      have hsum : (∑ q : Fin n × Fin n,
          (enc s vs ms (eqv (Sum.inr (Sum.inr (r, q))))) • Emat q) u =
          ∑ q : Fin n × Fin n,
            (e (ms r (e.symm (Pi.single q.2 1))) q.1) •
              e.symm (e u q.2 • (Pi.single q.1 (1 : ℝ) : Fin n → ℝ)) := by
        simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, hEmat,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
          ContinuousLinearMap.proj_apply, henc, Equiv.symm_apply_apply]
        rfl
      simp only [hG, ContinuousLinearMap.prod_apply, ContinuousLinearMap.pi_apply,
        ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.proj_apply]
      rw [← ContinuousLinearMap.sum_apply, hsum, map_sum, Finset.sum_apply]
      have h1 : ∀ q : Fin n × Fin n,
          e ((e (ms r (e.symm (Pi.single q.2 1))) q.1) •
            e.symm (e u q.2 • (Pi.single q.1 (1 : ℝ) : Fin n → ℝ))) i' =
          e (ms r (e.symm (Pi.single q.2 1))) q.1 *
            (e u q.2 * (Pi.single q.1 (1 : ℝ) : Fin n → ℝ) i') := by
        intro q
        simp only [_root_.map_smul, e.apply_symm_apply, Pi.smul_apply, smul_eq_mul]
      simp only [h1, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single i']
      · simp only [Pi.single_eq_same, mul_one]
        have hu : u = ∑ j : Fin n, (e u j) • e.symm (Pi.single j (1 : ℝ)) := by
          apply e.injective
          rw [map_sum]
          funext j'
          simp only [Finset.sum_apply, _root_.map_smul, e.apply_symm_apply, Pi.smul_apply,
            smul_eq_mul]
          rw [Finset.sum_eq_single j']
          · simp
          · intro b _ hb; simp [Pi.single_eq_of_ne (Ne.symm hb)]
          · intro h; exact absurd (Finset.mem_univ j') h
        conv_rhs => rw [hu]
        simp only [map_sum, _root_.map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun j _ => mul_comm _ _
      · intro b _ hb
        refine Finset.sum_eq_zero fun j _ => ?_
        simp [Pi.single_eq_of_ne (Ne.symm hb)]
      · intro h; exact absurd (Finset.mem_univ i') h
  set wm : ℝ × (Fin (Fintype.card ι) → ℝ) → StageJet T :=
    fun p => ((G p.2).1, p.1, (G p.2).2.1, (G p.2).2.2) with hwm
  have hwms : ContDiff ℝ ∞ wm :=
    (contDiff_fst.comp (G.contDiff.comp contDiff_snd)).prod
      (contDiff_fst.prod
        ((contDiff_fst.comp (contDiff_snd.comp (G.contDiff.comp contDiff_snd))).prod
          (contDiff_snd.comp (contDiff_snd.comp (G.contDiff.comp contDiff_snd)))))
  set W : Set (ℝ × (Fin (Fintype.card ι) → ℝ)) := wm ⁻¹' stageDom (T := T) a b with hW
  have hWo : IsOpen W := (isOpen_stageDom (T := T) a b).preimage hwms.continuous
  set Φ : ℝ × (Fin (Fintype.card ι) → ℝ) → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := fun p =>
    (e : T.E →L[ℝ] (Fin n → ℝ)).comp
      ((xiLS st₀ st₁ C₀ C₁ a b d (wm p)).comp (e.symm : (Fin n → ℝ) →L[ℝ] T.E)) with hΦdef
  have hΦ : ContDiffOn ℝ ∞ Φ W := by
    have h1 : ContDiffOn ℝ ∞ (fun p => xiLS st₀ st₁ C₀ C₁ a b d (wm p)) W :=
      (contDiffOn_xiLS st₀ st₁ C₀ C₁ a b d).comp hwms.contDiffOn fun _ hp => hp
    exact contDiffOn_const.clm_comp (h1.clm_comp contDiffOn_const)
  set vec : PlaneCoord → Fin 6 → T.E := fun y => (packS st₀ st₁ σ a b y).2.2.1 with hvec
  set mats : PlaneCoord → Fin 3 → (T.E →L[ℝ] T.E) := fun y => (packS st₀ st₁ σ a b y).2.2.2 with hmats
  set f : PlaneCoord → Fin (Fintype.card ι) → ℝ := fun y => enc (y 1) (vec y) (mats y) with hf
  have hwf : ∀ y, wm (y 0, f y) = packS st₀ st₁ σ a b y := by
    intro y
    have h := hGc (y 1) (vec y) (mats y)
    show ((G (enc (y 1) (vec y) (mats y))).1, y 0,
      (G (enc (y 1) (vec y) (mats y))).2.1, (G (enc (y 1) (vec y) (mats y))).2.2) =
      packS st₀ st₁ σ a b y
    rw [h]
    rfl
  have hfd : ∀ (g : PlaneCoord → T.E), ContDiffOn ℝ 2 g O → ∀ q : PlaneCoord,
      ContinuousOn (fun y => fderiv ℝ g y q) O := fun g hg q =>
    (hg.continuousOn_fderiv_of_isOpen hO (by norm_num)).clm_apply continuousOn_const
  have hvc : ∀ m : Fin 6, ContinuousOn (fun y => vec y m) O := by
    intro m
    fin_cases m
    · exact hu₀.continuousOn
    · exact hfd _ hu₀ (planeDir 0)
    · exact hfd _ hu₀ (planeDir 1)
    · exact hu₁.continuousOn
    · exact hfd _ hu₁ (planeDir 0)
    · exact hfd _ hu₁ (planeDir 1)
  have hms_smooth : ∀ r : Fin 3, ContDiffOn ℝ ∞ (fun y => mats y r) O := by
    intro r
    fin_cases r
    · exact hMsm
    · exact (hMsm.fderiv_of_isOpen hO (by exact_mod_cast le_top)).clm_apply contDiffOn_const
    · exact (hMsm.fderiv_of_isOpen hO (by exact_mod_cast le_top)).clm_apply contDiffOn_const
  have hfc : ContinuousOn f O := by
    refine continuousOn_pi.2 fun i => ?_
    show ContinuousOn (fun y => match eqv.symm i with
      | Sum.inl () => y 1
      | Sum.inr (Sum.inl (m, j)) => e (vec y m) j
      | Sum.inr (Sum.inr (r, i', j')) => e (mats y r (e.symm (Pi.single j' 1))) i') O
    rcases eqv.symm i with ⟨⟩ | ⟨m, j⟩ | ⟨r, i', j'⟩
    · exact (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.continuousOn
    · exact (continuous_apply j).comp_continuousOn (e.continuous.comp_continuousOn (hvc m))
    · exact (continuous_apply i').comp_continuousOn
        (e.continuous.comp_continuousOn
          ((hms_smooth r).continuousOn.clm_apply continuousOn_const))
  have hy0 : Continuous (fun y : PlaneCoord => y 0) :=
    (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
  set K : Set (ℝ × (Fin (Fintype.card ι) → ℝ)) := (fun y => (y 0, f y)) '' closure U1 with hK
  have hKc : IsCompact K := hU1O.1.image_of_continuousOn
    (hy0.continuousOn.prod (hfc.mono hU1O.2))
  have hKW : K ⊆ W := by
    rintro _ ⟨y, hy, rfl⟩
    have hyO := hU1O.2 hy
    show wm (y 0, f y) ∈ stageDom (T := T) a b
    rw [hwf]
    exact ⟨(extChartAt T.I a).map_source (hOa' hyO), (extChartAt T.I b).map_source (hOb' hyO)⟩
  have hsob_u : ∀ (st : FloerStage T p q k δ R) (c : T.M)
      (hOc' : closure O ⊆ st.includeData.1.raw.liftMap ⁻¹' (extChartAt T.I c).source)
      (huc : ContDiffOn ℝ 2 (fun y => extChartAt T.I c (floerPoint st.map y)) O),
      (∀ j : Fin n, IsChartSobolev U1 k 2 (fun y => e (extChartAt T.I c (floerPoint st.map y)) j)) ∧
      (∀ (q : Fin 2) (j : Fin n), IsChartSobolev U1 (k - 1) 2
        (fun y => e (fderiv ℝ (fun z => extChartAt T.I c (floerPoint st.map z)) y (planeDir q)) j)) := by
    intro st c hOc' huc
    have hOU : ∀ j : Fin n, IsChartSobolev U1 k 2
        (fun y => e (extChartAt T.I c (floerPoint st.map y)) j) := fun j =>
      st.weighted.1 c U1 hU1 hU1O.1 (fun y hy => hOc' (subset_closure (hU1O.2 hy))) n e j
    refine ⟨hOU, fun q j => ?_⟩
    have h : IsChartSobolev U1 ((k - 1) + 1) 2
        (fun y => e (extChartAt T.I c (floerPoint st.map y)) j) :=
      sob_mono (by omega) (hOU j)
    obtain ⟨g, hg, hgs⟩ := sob_deriv hU1 q h
    set L : T.E →L[ℝ] ℝ := (ContinuousLinearMap.proj j).comp (e : T.E →L[ℝ] (Fin n → ℝ)) with hL
    have hc1 : ContDiffOn ℝ 1 (fun y => L (extChartAt T.I c (floerPoint st.map y))) U1 :=
      L.contDiff.comp_contDiffOn ((huc.mono hU1sub).of_le (by norm_num))
    have hcl := extClassical_weak (v := planeDir q) hU1 hc1
    have hae : g =ᵐ[volume.restrict U1]
        fun y => fderiv ℝ (fun z => L (extChartAt T.I c (floerPoint st.map z))) y (planeDir q) :=
      chartWeakDeriv.ae_unique hU1 hg hcl
    refine sob_ae hU1 hgs (hae.trans ?_)
    filter_upwards [ae_restrict_mem hU1.measurableSet] with y hy
    have hd : DifferentiableAt ℝ (fun z => extChartAt T.I c (floerPoint st.map z)) y :=
      (huc.contDiffAt (hO.mem_nhds (hU1sub hy))).differentiableAt (by norm_num)
    show fderiv ℝ (L ∘ fun z => extChartAt T.I c (floerPoint st.map z)) y (planeDir q) =
      L (fderiv ℝ (fun z => extChartAt T.I c (floerPoint st.map z)) y (planeDir q))
    rw [(L.hasFDerivAt.comp y hd.hasFDerivAt).fderiv]
    rfl
  have hsu₀ := hsob_u st₀ a hOa hu₀
  have hsu₁ := hsob_u st₁ b hOb hu₁
  have hfs : ∀ i, IsChartSobolev U1 (k - 1) 2 (fun y => f y i) := by
    intro i
    show IsChartSobolev U1 (k - 1) 2 (fun y => match eqv.symm i with
      | Sum.inl () => y 1
      | Sum.inr (Sum.inl (m, j)) => e (vec y m) j
      | Sum.inr (Sum.inr (r, i', j')) => e (mats y r (e.symm (Pi.single j' 1))) i')
    rcases eqv.symm i with ⟨⟩ | ⟨m, j⟩ | ⟨r, i', j'⟩
    · exact sob_of_smooth hU1 hO hU1O
        (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff.contDiffOn _
    · show IsChartSobolev U1 (k - 1) 2 (fun y => e (vec y m) j)
      fin_cases m
      · exact sob_mono (by omega) (hsu₀.1 j)
      · exact hsu₀.2 0 j
      · exact hsu₀.2 1 j
      · exact sob_mono (by omega) (hsu₁.1 j)
      · exact hsu₁.2 0 j
      · exact hsu₁.2 1 j
    · refine sob_of_smooth hU1 hO hU1O ?_ _
      exact ((ContinuousLinearMap.proj i').comp
        (e : T.E →L[ℝ] (Fin n → ℝ))).contDiff.comp_contDiffOn
        ((hms_smooth r).clm_apply contDiffOn_const)
  set Rnorm : ℝ≥0∞ := ∑ i, chartSobolevENorm U1 (k - 1) 2 (fun y => f y i) with hRnorm
  have hRt : Rnorm ≠ ⊤ := (ENNReal.sum_lt_top.2 fun i _ => (enorm_fin hU1 (hfs i)).lt_top).ne
  obtain ⟨Cst, hCst, h⟩ := Model.Multiplier.linearMultiplier (Fintype.card ι) n n
    (k - 1) (by omega) U1 V1 hU1 hV1 hVU W K hWo hKc hKW Φ hΦ Rnorm hRt
  refine ⟨Cst, hCst, fun v hv => ?_⟩
  have hK1 : ∀ y ∈ U1, (y 0, f y) ∈ K := fun y hy => ⟨y, subset_closure hy, rfl⟩
  have h' := h f (fun y => e (v y)) (hfc.mono hU1sub) hK1 le_rfl hv
  have heq : ∀ y, Φ (y 0, f y) (e (v y)) =
      e (xiValS st₀ st₁ C₀ C₁ a b d (packS st₀ st₁ σ a b y) (v y)) := by
    intro y
    show e (xiValS st₀ st₁ C₀ C₁ a b d (wm (y 0, f y)) (e.symm (e (v y)))) = _
    rw [e.symm_apply_apply, hwf]
  simp only [heq] at h'
  exact h'

end Patch

/-! ### Main theorem -/

/-- **Zeroth-order compactness between two Floer stages (`FloerStagePairCompact`).** -/
theorem proved : FloerStagePairCompact := by
  intro T p q k δ δ' R st₀ st₁ hδ C hC W Y W' Y' _ _ _ _ _ _ _ _ _ _ _ _
    ms mt A hA ms' mt' A' hA' e f σ _ hσsm hσJ _ hσend he hf
  subst hδ
  haveI := T.σ.manifold
  haveI := T.σ.finite
  let x₀ := st₀.includeData.1
  let x₁ := st₁.includeData.1
  have hk : 6 ≤ k := st₀.small.1
  obtain ⟨C₀⟩ := hA.1
  obtain ⟨C₁⟩ := hA'.1
  let c0 := ms.choice
  let c1 := mt'.choice
  set M : ℝ := max (max C 0) (max c0.cut c1.cut) + 1 with hM
  have hCM : C < M := by
    have : C ≤ max (max C 0) (max c0.cut c1.cut) := (le_max_left C 0).trans (le_max_left _ _)
    linarith
  have hMnn : 0 ≤ M := by
    have : 0 ≤ max (max C 0) (max c0.cut c1.cut) := (le_max_right C 0).trans (le_max_left _ _)
    linarith
  have hM0 : c0.cut ≤ M := by
    have : c0.cut ≤ max (max C 0) (max c0.cut c1.cut) :=
      (le_max_left c0.cut c1.cut).trans (le_max_right _ _)
    linarith
  have hM1 : c1.cut ≤ M + 1 := by
    have : c1.cut ≤ max (max C 0) (max c0.cut c1.cut) :=
      (le_max_right c0.cut c1.cut).trans (le_max_right _ _)
    linarith
  obtain ⟨m, z, r, hr, hra, hrb, hcov⟩ := exists_disc_cover (x := x₀) x₁.raw.map (M + 1)
  obtain ⟨n, ⟨eE⟩⟩ : ∃ n, Nonempty (T.E ≃L[ℝ] (Fin n → ℝ)) :=
    ⟨_, ⟨(Module.finBasis ℝ T.E).equivFun.toContinuousLinearEquiv⟩⟩
  have hbc : ∀ (c : PlaneCoord) (s : ℝ), IsCompact (closure (ball c s)) := fun c s =>
    (isCompact_closedBall c s).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall
  have hsub : ∀ j (s : ℝ), s ≤ r j → closure (ball (z j) s) ⊆ closedBall (z j) (r j) :=
    fun j s h => closure_ball_subset_closedBall.trans (closedBall_subset_closedBall h)
  have hins : ∀ (c : PlaneCoord) (s t : ℝ), s < t → closure (ball c s) ⊆ ball c t :=
    fun c s t h => closure_ball_subset_closedBall.trans (closedBall_subset_ball h)
  have r4 : ∀ j, r j / 4 ≤ r j := fun j => by linarith [hr j]
  have r2 : ∀ j, r j / 2 ≤ r j := fun j => by linarith [hr j]
  have r34 : ∀ j, 3 * r j / 4 ≤ r j := fun j => by linarith [hr j]
  let cs : FloerNormChoice x₀.raw :=
    { cut := M
      zero_le_cut := hMnn
      tube := c0.tube
      inTube := fun b y hy => c0.inTube b y (hM0.trans hy)
      m := m
      patch := fun j =>
        { base := x₀.raw.liftMap (z j)
          dim := n
          frame := eE
          region := ball (z j) (r j / 2)
          isOpen_region := isOpen_ball
          isCompact_closure := hbc _ _
          inPatch := fun y hy => hra j (hsub j _ (r2 j) hy) }
      covers := fun y hy => by
        obtain ⟨j, hj⟩ := mem_iUnion.1
          (hcov ⟨hy.1, hy.2.1, hy.2.2.trans (le_add_of_nonneg_right zero_le_one)⟩)
        exact mem_iUnion.2 ⟨j, ball_subset_ball (by linarith [hr j]) hj⟩ }
  let ct : FloerNormChoice x₁.raw :=
    { cut := M + 1
      zero_le_cut := add_nonneg hMnn zero_le_one
      tube := c1.tube
      inTube := fun b y hy => c1.inTube b y (hM1.trans hy)
      m := m
      patch := fun j =>
        { base := x₁.raw.liftMap (z j)
          dim := n
          frame := eE
          region := ball (z j) (r j / 4)
          isOpen_region := isOpen_ball
          isCompact_closure := hbc _ _
          inPatch := fun y hy => hrb j (hsub j _ (r4 j) hy) }
      covers := fun y hy => hcov hy }
  obtain ⟨Ws, _, _, _, msS, hms⟩ := FloerModels.exists_sourceModel cs
  obtain ⟨Yt, _, _, _, mtT, hmt⟩ := FloerModels.exists_targetModel ct
  obtain ⟨Es, hEs, -⟩ := FloerModels.proved.2.2.1 x₀ W Ws ms msS
  obtain ⟨Et, hEt, -⟩ := FloerModels.proved.2.2.2 x₁ Y' Yt mt' mtT
  have hrealS := msS.isRealization
  rw [hms] at hrealS
  have hrealT := mtT.isRealization
  rw [hmt] at hrealT
  let K' : W →L[ℝ] Y' := (A'.comp (e : W →L[ℝ] W')) - ((f : Y →L[ℝ] Y').comp A)
  have hcomp : IsCompactOperator ((Et : Y' →L[ℝ] Yt).comp K') := by
    refine ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.ZeroOrder.Weighted.compact_of_subseq
      _ fun w hw => ?_
    choose ξ hξ using fun l => ms.isRealization.exists_rep (w l)
    have hξs : ∀ l, msS.rel (Es (w l)) (ξ l) := fun l => hEs _ _ (hξ l)
    have hξc : ∀ l, ξ l ∈ cs.sourceCarrier := fun l => hrealS.rep_mem _ _ (hξs l)
    have hξn : ∀ l, cs.sourceNorm (ξ l) ≤ ‖(Es : W →L[ℝ] Ws)‖ := fun l => by
      rw [← hrealS.norm_rep _ _ (hξs l)]
      exact ((Es : W →L[ℝ] Ws).le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) (hw l))
    choose η hη using fun l => mt.isRealization.exists_rep (A (w l))
    have hηm : ∀ l, η l ∈ mt.choice.targetCarrier := fun l => mt.isRealization.rep_mem _ _ (hη l)
    have hw₀ : ∀ l, FloerWeakEquation C₀ .trajectory (ξ l) (η l) := fun l =>
      (hA.2 C₀ _ _ (hξ l) _ (hηm l)).1 (hη l)
    choose η' hη' using fun l => mt'.isRealization.exists_rep (A' (e (w l)))
    have hη'm : ∀ l, η' l ∈ mt'.choice.targetCarrier := fun l =>
      mt'.isRealization.rep_mem _ _ (hη' l)
    have hw₁ : ∀ l, FloerWeakEquation C₁ .trajectory (fun y => σ y (ξ l y)) (η' l) := fun l =>
      (hA'.2 C₁ _ _ (he _ _ (hξ l)) _ (hη'm l)).1 (hη' l)
    let κ : ℕ → FloerForms x₁.raw := fun l =>
      η' l + (-1 : ℝ) • (show FloerForms x₁.raw from fun y => (σ y : T.E →L[ℝ] T.E).comp (η l y))
    have hκrel : ∀ l, mt'.rel (K' (w l)) (κ l) := fun l => by
      have h1 := hf _ _ (hη l)
      have h2 := mt'.isRealization.rel_add _ _ _ _ (hη' l)
        (mt'.isRealization.rel_smul (-1) _ _ h1)
      have e2 : K' (w l) = A' (e (w l)) + (-1 : ℝ) • f (A (w l)) := by
        rw [neg_one_smul, ← sub_eq_add_neg]
        rfl
      rw [e2]
      exact h2
    have hκT : ∀ l, mtT.rel (Et (K' (w l))) (κ l) := fun l => hEt _ _ (hκrel l)
    let g : Fin m → ℕ → PlaneCoord → Fin n → ℝ := fun j l y =>
      eE (x₀.raw.toCoords (x₀.raw.liftMap (z j)) (x₀.raw.liftMap y) (ξ l y))
    have hgW : ∀ j l, IsChartSobolevVec (ball (z j) (r j / 2)) k 2 (g j l) := fun j l =>
      (hξc l).2.1 (cs.patch j)
    have hgC : ∀ j l, chartSobolevNormVec (ball (z j) (r j / 2)) k 2 (g j l) ≤
        ‖(Es : W →L[ℝ] Ws)‖ := by
      intro j l
      refine le_trans ?_ (hξn l)
      exact le_trans (Finset.single_le_sum
          (f := fun j => chartSobolevNormVec (ball (z j) (r j / 2)) k 2 (g j l))
          (fun _ _ => normVec_nonneg _ _ _) (Finset.mem_univ j))
        (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => floerTailNorm_nonneg' _))
    obtain ⟨φ, hφ, hRell⟩ := region_rellich (k := k) (by omega)
      (fun j => ball (z j) (3 * r j / 8)) (fun j => ball (z j) (r j / 2))
      (fun _ => isOpen_ball) (fun _ => hbc _ _) (fun _ => isOpen_ball)
      (fun j => hins _ _ _ (by linarith [hr j])) g ‖(Es : W →L[ℝ] Ws)‖ hgW hgC
    refine ⟨φ, hφ, ?_⟩
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    have hid : ∀ j l, ∀ᵐ y ∂volume.restrict (ball (z j) (3 * r j / 4)), ∀ d : Fin 2,
        (show T.E from x₁.raw.toCoords (x₁.raw.liftMap (z j)) (floerPoint st₁.map y)
            (((show PlaneCoord →L[ℝ] T.E from η' l y) -
              (σ y : T.E →L[ℝ] T.E).comp (show PlaneCoord →L[ℝ] T.E from η l y)) (planeDir d))) =
          xiValS st₀ st₁ C₀ C₁ (x₀.raw.liftMap (z j)) (x₁.raw.liftMap (z j)) d
            (packS st₀ st₁ σ (x₀.raw.liftMap (z j)) (x₁.raw.liftMap (z j)) y)
            (x₀.raw.toCoords (x₀.raw.liftMap (z j)) (floerPoint st₀.map y) (ξ l y)) := fun j l =>
      ae_identityS st₀ st₁ C₀ C₁ σ hσsm hσJ _ _ isOpen_ball (hbc _ _)
        (fun y hy => hra j (hsub j _ (r34 j) hy)) (fun y hy => hrb j (hsub j _ (r34 j) hy))
        (ξ l) (hξc l).2.1 (η l) (η' l) (hw₀ l) (hw₁ l)
    choose Cp hCp hpb using fun j (d : Fin 2) =>
      patch_boundS st₀ st₁ C₀ C₁ σ hσsm (x₀.raw.liftMap (z j)) (x₁.raw.liftMap (z j)) eE d
        (O := ball (z j) (3 * r j / 4)) (U1 := ball (z j) (3 * r j / 8))
        (V1 := ball (z j) (r j / 4)) isOpen_ball (hbc _ _)
        (fun y hy => hra j (hsub j _ (r34 j) hy)) (fun y hy => hrb j (hsub j _ (r34 j) hy))
        isOpen_ball ⟨hbc _ _, hins _ _ _ (by linarith [hr j])⟩ isOpen_ball
        ⟨hbc _ _, hins _ _ _ (by linarith [hr j])⟩
    let θ : ℕ × ℕ → Fin 2 → FloerAlong x₁.raw := fun p d y =>
      ((κ (φ p.1) + (-1 : ℝ) • κ (φ p.2)) y) (planeDir d)
    have hθ : ∀ p d y, (show T.E from θ p d y) =
        ((show PlaneCoord →L[ℝ] T.E from η' (φ p.1) y) -
          (σ y : T.E →L[ℝ] T.E).comp (show PlaneCoord →L[ℝ] T.E from η (φ p.1) y)) (planeDir d) -
        ((show PlaneCoord →L[ℝ] T.E from η' (φ p.2) y) -
          (σ y : T.E →L[ℝ] T.E).comp (show PlaneCoord →L[ℝ] T.E from η (φ p.2) y)) (planeDir d) := by
      intro p d y
      dsimp only
      show ((show T.E from η' (φ p.1) y (planeDir d)) +
            (-1 : ℝ) • ((σ y : T.E →L[ℝ] T.E) (η (φ p.1) y (planeDir d)))) +
          (-1 : ℝ) • ((show T.E from η' (φ p.2) y (planeDir d)) +
            (-1 : ℝ) • ((σ y : T.E →L[ℝ] T.E) (η (φ p.2) y (planeDir d)))) = _
      dsimp only
      simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
        neg_one_smul, ← sub_eq_add_neg]
      rfl
    have hpatch : ∀ (d : Fin 2) (j : Fin m), Tendsto (fun p : ℕ × ℕ =>
        chartSobolevNormVec (ball (z j) (r j / 4)) (k - 1) 2 (fun y =>
          eE (x₁.raw.toCoords (x₁.raw.liftMap (z j)) (x₁.raw.liftMap y) (θ p d y))))
        atTop (𝓝 0) := by
      intro d j
      have hbound : ∀ p : ℕ × ℕ,
          chartSobolevNormVec (ball (z j) (r j / 4)) (k - 1) 2 (fun y =>
            eE (x₁.raw.toCoords (x₁.raw.liftMap (z j)) (x₁.raw.liftMap y) (θ p d y))) ≤
          (Cp j d).toReal * chartSobolevNormVec (ball (z j) (3 * r j / 8)) (k - 1) 2
            (g j (φ p.1) - g j (φ p.2)) := by
        intro p
        let v : PlaneCoord → T.E := fun y => eE.symm (g j (φ p.1) y - g j (φ p.2) y)
        have hev : ∀ y, eE (v y) = g j (φ p.1) y - g j (φ p.2) y := fun y =>
          eE.apply_symm_apply _
        have hT : ∀ l i, IsChartSobolev (ball (z j) (3 * r j / 8)) (k - 1) 2
            (fun y => g j l y i) := fun l i =>
          sob_mono (by omega) (sob_restrict isOpen_ball isOpen_ball
            (ball_subset_ball (by linarith [hr j])) (hgW j l i))
        have hvS : ∀ i, IsChartSobolev (ball (z j) (3 * r j / 8)) (k - 1) 2
            (fun y => eE (v y) i) := by
          intro i
          have h2 := sob_add isOpen_ball (hT (φ p.1) i) (sob_const_mul' (-1) (hT (φ p.2) i))
          have e2 : (fun y => eE (v y) i) =
              fun y => g j (φ p.1) y i + (-1) * g j (φ p.2) y i := by
            funext y
            rw [hev, Pi.sub_apply]
            ring
          rw [e2]
          exact h2
        obtain ⟨hmemV, hbd⟩ := hpb j d v hvS
        have hae : ∀ i,
            (fun y => eE (xiValS st₀ st₁ C₀ C₁ (x₀.raw.liftMap (z j)) (x₁.raw.liftMap (z j)) d
              (packS st₀ st₁ σ (x₀.raw.liftMap (z j)) (x₁.raw.liftMap (z j)) y) (v y)) i)
            =ᵐ[volume.restrict (ball (z j) (r j / 4))]
            fun y => eE (x₁.raw.toCoords (x₁.raw.liftMap (z j)) (x₁.raw.liftMap y) (θ p d y)) i := by
          intro i
          have hsubV : ball (z j) (r j / 4) ⊆ ball (z j) (3 * r j / 4) :=
            ball_subset_ball (by linarith [hr j])
          filter_upwards [ae_restrict_of_ae_restrict_of_subset hsubV (hid j (φ p.1)),
            ae_restrict_of_ae_restrict_of_subset hsubV (hid j (φ p.2))] with y h1 h2
          have e1 : v y = x₀.raw.toCoords (x₀.raw.liftMap (z j))
                (floerPoint st₀.map y) (ξ (φ p.1) y) -
              x₀.raw.toCoords (x₀.raw.liftMap (z j))
                (floerPoint st₀.map y) (ξ (φ p.2) y) := by
            show eE.symm (eE _ - eE _) = _
            rw [← _root_.map_sub, eE.symm_apply_apply]
            rfl
          have key : xiValS st₀ st₁ C₀ C₁ (x₀.raw.liftMap (z j)) (x₁.raw.liftMap (z j)) d
                (packS st₀ st₁ σ (x₀.raw.liftMap (z j)) (x₁.raw.liftMap (z j)) y) (v y) =
              x₁.raw.toCoords (x₁.raw.liftMap (z j)) (x₁.raw.liftMap y) (θ p d y) := by
            have h1d := h1 d
            have h2d := h2 d
            have hθy := hθ p d y
            dsimp only at h1d h2d hθy
            rw [e1, ← xiLS_apply, _root_.map_sub, xiLS_apply, xiLS_apply, ← h1d, ← h2d, hθy]
            exact (_root_.map_sub
              (x₁.raw.toCoords (x₁.raw.liftMap (z j)) (floerPoint st₁.map y)) _ _).symm
          exact congrArg (fun w => eE w i) key
        have hn : ∀ i, chartSobolevNorm (ball (z j) (r j / 4)) (k - 1) 2
              (fun y => eE (x₁.raw.toCoords (x₁.raw.liftMap (z j)) (x₁.raw.liftMap y) (θ p d y)) i) =
            chartSobolevNorm (ball (z j) (r j / 4)) (k - 1) 2
              (fun y => eE (xiValS st₀ st₁ C₀ C₁ (x₀.raw.liftMap (z j)) (x₁.raw.liftMap (z j)) d
                (packS st₀ st₁ σ (x₀.raw.liftMap (z j)) (x₁.raw.liftMap (z j)) y) (v y)) i) := fun i =>
          ((ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.aeInvariant _ isOpen_ball _ 2
            two_exp _ _ (hae i) (hmemV i)).2.2).symm
        have hsumT : ∑ i, chartSobolevENorm (ball (z j) (3 * r j / 8)) (k - 1) 2
            (fun y => eE (v y) i) ≠ ⊤ :=
          (ENNReal.sum_lt_top.2 fun i _ => (enorm_fin isOpen_ball (hvS i)).lt_top).ne
        have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top (hCp j d) hsumT) hbd
        rw [ENNReal.toReal_mul, ENNReal.toReal_sum fun i _ => enorm_fin isOpen_ball (hmemV i),
          ENNReal.toReal_sum fun i _ => enorm_fin isOpen_ball (hvS i)] at h1
        have e3 : ∀ i, (fun y => eE (v y) i) = fun y => (g j (φ p.1) - g j (φ p.2)) y i :=
          fun i => funext fun y => by rw [hev]; rfl
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => hn i)) (h1.trans (le_of_eq ?_))
        refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
        rw [e3]
        rfl
      refine squeeze_zero (fun p => normVec_nonneg _ _ _) hbound ?_
      have h1 := (hRell j).const_mul (Cp j d).toReal
      rwa [mul_zero] at h1
    have htail_zero : ∀ (p : ℕ × ℕ) (d : Fin 2) (b : Bool),
        floerTailNorm (k - 1) δ' (M + 1) (x₁.raw.tubeExpr b (c1.tube b) (θ p d)) = 0 := by
      intro p d b
      refine floerTailNorm_ae_zero ?_
      have hΩ1 := end_ae_zero st₀ st₁ C hC σ hσend C₀ C₁ (ξ (φ p.1)) (η (φ p.1)) (η' (φ p.1))
        (hw₀ (φ p.1)) (hw₁ (φ p.1))
      have hΩ2 := end_ae_zero st₀ st₁ C hC σ hσend C₀ C₁ (ξ (φ p.2)) (η (φ p.2)) (η' (φ p.2))
        (hw₀ (φ p.2)) (hw₁ (φ p.2))
      have hmaps : ∀ y ∈ endStrip (M + 1), reflectAt b y ∈ {z : PlaneCoord | C < |z 1|} := by
        intro y hy
        have h1 : M + 1 < y 1 := hy
        cases b with
        | true =>
          show C < |y 1|
          exact (hCM.trans (by linarith)).trans_le (le_abs_self _)
        | false =>
          have e1 : (reflectAt false y) 1 = -(y 1) := by
            have e' : (planeDir 1 : PlaneCoord) 1 = 1 := by simp [planeDir]
            show (y - (2 * y 1) • planeDir 1 : PlaneCoord) 1 = -(y 1)
            rw [PiLp.sub_apply, PiLp.smul_apply, e', smul_eq_mul]
            ring
          show C < |(reflectAt false y) 1|
          rw [e1, abs_neg]
          exact (hCM.trans (by linarith)).trans_le (le_abs_self _)
      have hΩopen : IsOpen {z : PlaneCoord | C < |z 1|} :=
        isOpen_lt continuous_const (continuous_abs.comp
          (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous)
      refine (ae_restrict_iff' (isOpen_endStrip (M + 1)).measurableSet).2 ?_
      filter_upwards [ae_reflect b ((ae_restrict_iff' hΩopen.measurableSet).1 hΩ1),
        ae_reflect b ((ae_restrict_iff' hΩopen.measurableSet).1 hΩ2)] with y hy1 hy2 hyM
      have h1 := hy1 (hmaps y hyM)
      have h2 := hy2 (hmaps y hyM)
      have hθ0 : θ p d (reflectAt b y) = 0 := by
        change (show T.E from θ p d (reflectAt b y)) = 0
        rw [hθ, h1, h2, sub_self, sub_self, ContinuousLinearMap.zero_apply, sub_self]
      unfold FloerCylinderInput.tubeExpr
      rw [hθ0, map_zero]
    have hsum := tendsto_finset_sum (Finset.univ : Finset (Fin 2)) fun d _ =>
      (tendsto_finset_sum (Finset.univ : Finset (Fin m)) fun j _ => hpatch d j)
    have hsum0 : Tendsto (fun p : ℕ × ℕ => ct.targetNorm (κ (φ p.1) + (-1 : ℝ) • κ (φ p.2)))
        atTop (𝓝 0) := by
      have e0 : (∑ _d : Fin 2, ∑ _j : Fin m, (0 : ℝ)) = 0 := by simp
      rw [e0] at hsum
      refine hsum.congr fun p => ?_
      change ∑ d : Fin 2, ∑ j : Fin m,
          chartSobolevNormVec (ball (z j) (r j / 4)) (k - 1) 2 (fun y =>
            eE (x₁.raw.toCoords (x₁.raw.liftMap (z j)) (x₁.raw.liftMap y) (θ p d y))) =
        ∑ d : Fin 2,
          ((∑ j : Fin m, chartSobolevNormVec (ball (z j) (r j / 4)) (k - 1) 2 (fun y =>
            eE (x₁.raw.toCoords (x₁.raw.liftMap (z j)) (x₁.raw.liftMap y) (θ p d y)))) +
            ∑ b : Bool, floerTailNorm (k - 1) δ' (M + 1) (x₁.raw.tubeExpr b (c1.tube b) (θ p d)))
      refine Finset.sum_congr rfl fun d _ => ?_
      simp only [htail_zero, Finset.sum_const_zero, add_zero]
    refine hsum0.congr fun p => ?_
    have h := hrealT.norm_rep
      (Et (K' (w (φ p.1))) + (-1 : ℝ) • Et (K' (w (φ p.2))))
      (κ (φ p.1) + (-1 : ℝ) • κ (φ p.2))
      (hrealT.rel_add _ _ _ _ (hκT (φ p.1)) (hrealT.rel_smul (-1) _ _ (hκT (φ p.2))))
    rw [neg_one_smul, ← sub_eq_add_neg, ← dist_eq_norm] at h
    exact h.symm
  have h1 := hcomp.clm_comp ((f.symm : Y' →L[ℝ] Y).comp (Et.symm : Yt →L[ℝ] Y'))
  have e1 : (fun w : W =>
      (((f.symm : Y' →L[ℝ] Y).comp
        ((A' : W' →L[ℝ] Y').comp (e : W →L[ℝ] W'))) - A) w) =
      ((f.symm : Y' →L[ℝ] Y).comp (Et.symm : Yt →L[ℝ] Y')) ∘
        ((Et : Y' →L[ℝ] Yt).comp K') := by
    funext w
    simp [K', map_sub]
  rw [e1]
  exact h1

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.CompactReduction.StagePair
