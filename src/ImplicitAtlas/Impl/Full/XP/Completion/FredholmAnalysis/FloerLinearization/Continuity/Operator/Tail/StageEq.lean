import Mathlib
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Tail.Data
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.CoreJet.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtTail.Nbhd

/-! On one window the composite coefficient applied to the reference data of a stage is the tube
expression of the pulled-back value of that stage. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Tail

open MeasureTheory Set Filter Metric ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.CoreEst
  (jetIx theta inpt jetDim packG)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtTail
  (ex eS Ex isOpen_eS ex_smooth Dlog deriv_bdd)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerThickening.Bridge (weak_congr)
open scoped Manifold ContDiff Topology ENNReal

theorem isUnit_chartTr (X : FloerCylinderInput) (R : FloerRealTransport X.target)
    (a p₁ p₂ : X.target.M) (h1 : p₁ ∈ (extChartAt X.target.I a).source)
    (h2 : p₂ ∈ (extChartAt X.target.I a).source) (hu : IsUnit (R.map p₁ p₂)) :
    IsUnit (chartTr R a a (extChartAt X.target.I a p₁, extChartAt X.target.I a p₂)) := by
  haveI : FiniteDimensional ℝ X.target.E := X.target.σ.finite
  have hKa := chartTr_apply X R a a p₁ p₂ h1 h2
  obtain ⟨u, hu'⟩ := hu
  have hR : Function.Injective (R.map p₁ p₂) := by
    intro v w hvw
    have h4 : ∀ z, (↑u⁻¹ : X.target.E →L[ℝ] X.target.E) (R.map p₁ p₂ z) = z := fun z => by
      rw [← hu']
      exact congrArg (fun L : X.target.E →L[ℝ] X.target.E => L z) u.inv_mul
    rw [← h4 v, hvw, h4 w]
  set K := chartTr R a a (extChartAt X.target.I a p₁, extChartAt X.target.I a p₂) with hK
  have hKi : Function.Injective K := by
    intro w w' hw
    rw [hKa, hKa] at hw
    have h1' := congrArg (X.target.fromCoords a p₂) hw
    rw [fc_tc X a p₂ h2, fc_tc X a p₂ h2] at h1'
    have h5 := congrArg (X.target.toCoords a p₁) (hR h1')
    rwa [tc_fc X a p₁ h1, tc_fc X a p₁ h1] at h5
  let L : X.target.E ≃L[ℝ] X.target.E :=
    (LinearEquiv.ofInjectiveEndo K.toLinearMap hKi).toContinuousLinearEquiv
  have hL : (L : X.target.E →L[ℝ] X.target.E) = K := by
    ext w
    rfl
  rw [← hL]
  exact ⟨ContinuousLinearEquiv.toUnit L, rfl⟩

theorem sob_congr {O : Set PlaneCoord} (hO : IsOpen O) {k : ℕ} {f f' : PlaneCoord → ℝ}
    (h : ∀ y ∈ O, f y = f' y) (hf : IsChartSobolev O k 2 f) : IsChartSobolev O k 2 f' := by
  obtain ⟨G, hG⟩ := hf
  have heq : f =ᵐ[volume.restrict O] f' := by
    filter_upwards [ae_restrict_mem hO.measurableSet] with y hy using h y hy
  exact ⟨G, fun ab hab =>
    ⟨ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.word_congr_left
      heq _ _ (hG ab hab).1, (hG ab hab).2⟩⟩

set_option maxRecDepth 8000 in
theorem stage_eq {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ} {R R₀ : ℕ}
    (x0 : FloerStage T p q k δ R₀) {U : Set (FloerParameterFiber T p q k δ)}
    (g : FloerGeometricTrivialization x0.includeData U) (a : FloerStage T p q k δ R)
    {o : FloerEnd T} (A : FloerTube o) (aa b : T.M) {d m' : ℕ} (e : T.E ≃L[ℝ] (Fin d → ℝ))
    (M0 : ℝ × (Fin A.n → ℝ) → (Fin m' → ℝ) →L[ℝ] T.E) (ΩM : Set (ℝ × (Fin A.n → ℝ)))
    (hΩ : IsOpen ΩM) (hM : ContDiffOn ℝ ∞ M0 ΩM) (dd : Fin 2)
    (σ : PlaneCoord → ℝ) (zt : PlaneCoord) (r : ℝ) (hr : 0 < r)
    (s : FloerStage T p q k δ R) (hs : s.includeData ∈ U)
    (hd : ∀ y, (a.map.outward true y, s.map.outward true y) ∈ g.transport.diagNbhd ∧
      IsUnit (g.transport.map (a.map.outward true y) (s.map.outward true y)) ∧
      IsUnit (g.transport.complexMap (a.path.J (y 1)) (s.path.J (y 1))
        (a.map.outward true y) (s.map.outward true y)))
    (h : PlaneCoord) (h0 : h 0 = 0)
    (hpt : ∀ y ∈ ball zt r, x0.map.outward true (y + h) ∈ A.image (y 0 : FloerTime) ∧
      x0.map.outward true (y + h) ∈ (extChartAt T.I b).source ∧
      a.map.outward true (y + h) ∈ A.image (y 0 : FloerTime) ∧
      a.map.outward true (y + h) ∈ (extChartAt T.I aa).source ∧
      s.map.outward true (y + h) ∈ A.image (y 0 : FloerTime) ∧
      s.map.outward true (y + h) ∈ (extChartAt T.I aa).source)
    (hJ : ∀ y ∈ ball zt r, x0.path.J (σ y) = x0.path.J (y 1 + h 1) ∧
      a.path.J (σ y) = a.path.J (y 1 + h 1) ∧ s.path.J (σ y) = s.path.J (y 1 + h 1) ∧
      s.path.H (σ y) = s.path.H (y 1 + h 1))
    (v0 v1 w : PlaneCoord → Fin A.n → ℝ)
    (hv : ∀ y ∈ ball zt r, v0 y = A.log (y 0 : FloerTime) (x0.map.outward true (y + h)) ∧
      v1 y = A.log (y 0 : FloerTime) (a.map.outward true (y + h)) ∧
      w y = A.log (y 0 : FloerTime) (s.map.outward true (y + h)))
    (C0 : ContDiffOn ℝ 2 v0 (ball zt r)) (C1 : ContDiffOn ℝ 2 v1 (ball zt r))
    (Cw : ContDiffOn ℝ 2 w (ball zt r))
    (s0 : ∀ i, IsChartSobolev (ball zt r) k 2 (fun y => v0 y i))
    (s1 : ∀ i, IsChartSobolev (ball zt r) k 2 (fun y => v1 y i))
    (sw : ∀ i, IsChartSobolev (ball zt r) k 2 (fun y => w y i))
    (hvM : ∀ y ∈ ball zt r, (y 0, v0 y) ∈ ΩM)
    (g0 : PlaneCoord → Fin m' → ℝ) (cg : ContDiffOn ℝ 2 g0 (ball zt (r/4)))
    (sg : ∀ i, IsChartSobolev (ball zt (r/4)) k 2 (fun y => g0 y i))
    (ξ : PlaneCoord → T.E) (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E))
    (hξ : ∀ y ∈ ball zt (r/4), ξ (y + h) =
      T.fromCoords b (x0.map.outward true (y + h)) (M0 (y 0, v0 y) (g0 y)))
    (C : FloerConnectionData (inpt s.path s.map s.small))
    (hweak : FloerWeakEquation C .trajectory
      (floerTransportSection (g.toTrivialization.srcTransport ⟨s.includeData, hs⟩) ξ)
      (floerTransportForm (g.toTrivialization.tgtTransport ⟨s.includeData, hs⟩) η)) :
    ∀ᵐ y ∂(volume.restrict (ball zt (r/8))),
      phiD g.transport x0.path a.path a.map a.small aa b e A M0 dd s.path s.small s.map
        (dataB σ v0 v1 w) g0 (fun i y => fderiv ℝ g0 y (planeDir i)) y =
      Dlog A (y 0) (x0.map.outward true (y + h)) (η (y + h) (planeDir dd)) := by
  haveI : FiniteDimensional ℝ T.E := T.σ.finite
  let X₁ : FloerCylinderInput := inpt a.path a.map a.small
  have hk6 : 6 ≤ k := a.small.1
  have hk4 : 4 ≤ k := by omega
  have h6r : ball zt (r/6) ⊆ ball zt r := ball_subset_ball (by linarith)
  have h64 : ball zt (r/6) ⊆ ball zt (r/4) := ball_subset_ball (by linarith)
  have h86 : ball zt (r/8) ⊆ ball zt (r/6) := ball_subset_ball (by linarith)
  have h4r : ball zt (r/4) ⊆ ball zt r := ball_subset_ball (by linarith)
  -- the window and its translate
  set V' : Set PlaneCoord := (fun y : PlaneCoord => y + -h) ⁻¹' ball zt (r/6) with hV'
  have hcont : Continuous fun y : PlaneCoord => y + -h := continuous_id.add continuous_const
  have hV'o : IsOpen V' := isOpen_ball.preimage hcont
  have hback : ∀ y : PlaneCoord, y + -h + h = y := fun y => by abel
  have hcl : closure V' ⊆ (fun y : PlaneCoord => y + -h) ⁻¹' closedBall zt (r/6) :=
    closure_minimal (preimage_mono ball_subset_closedBall) (Metric.isClosed_ball.preimage hcont)
  have hV'c : IsCompact (closure V') := by
    have hcont' : Continuous fun y : PlaneCoord => y + h := continuous_id.add continuous_const
    refine ((isCompact_closedBall zt (r/6)).image hcont').of_isClosed_subset isClosed_closure ?_
    intro y hy
    exact ⟨y + -h, hcl hy, hback y⟩
  have hclmem : ∀ y ∈ closure V', y + -h ∈ ball zt r := fun y hy =>
    closedBall_subset_ball (by linarith) (hcl hy)
  have hV'mem : ∀ y ∈ V', y + -h ∈ ball zt r := fun y hy => h6r hy
  have hin : ∀ u : FloerCylinderMap T p q,
      (∀ y ∈ ball zt r, u.outward true (y + h) ∈ (extChartAt T.I aa).source) →
      u.inPatch aa V' := by
    intro u hu y hy
    have h1 := hu _ (hclmem y hy)
    rwa [hback] at h1
  have hina := hin a.map fun y hy => (hpt y hy).2.2.2.1
  have hins := hin s.map fun y hy => (hpt y hy).2.2.2.2.2
  -- exponentials of the logarithms
  have exv : ∀ (u : FloerCylinderMap T p q) (v : PlaneCoord → Fin A.n → ℝ),
      (∀ y ∈ ball zt r, v y = A.log (y 0 : FloerTime) (u.outward true (y + h)) ∧
        u.outward true (y + h) ∈ A.image (y 0 : FloerTime)) →
      ∀ y ∈ ball zt r, v y ∈ A.dom (y 0 : FloerTime) ∧ Ex A (y 0) (v y) = u.outward true (y + h) := by
    intro u v hu y hy
    obtain ⟨e1, e2⟩ := hu y hy
    have h1 := A.exp_log (y 0 : FloerTime) _ e2
    rw [← e1] at h1
    exact h1
  have e0 := exv x0.map v0 fun y hy => ⟨(hv y hy).1, (hpt y hy).1⟩
  have e1 := exv a.map v1 fun y hy => ⟨(hv y hy).2.1, (hpt y hy).2.2.1⟩
  have ew := exv s.map w fun y hy => ⟨(hv y hy).2.2, (hpt y hy).2.2.2.2.1⟩
  have m0 : ∀ y ∈ ball zt r, (y 0, v0 y) ∈ eS A b := fun y hy => by
    refine ⟨(e0 y hy).1, ?_⟩
    show Ex A (y 0) (v0 y) ∈ (extChartAt T.I b).source
    rw [(e0 y hy).2]
    exact (hpt y hy).2.1
  have m1 : ∀ y ∈ ball zt r, (y 0, v1 y) ∈ eS A aa := fun y hy => by
    refine ⟨(e1 y hy).1, ?_⟩
    show Ex A (y 0) (v1 y) ∈ (extChartAt T.I aa).source
    rw [(e1 y hy).2]
    exact (hpt y hy).2.2.2.1
  have mw : ∀ y ∈ ball zt r, (y 0, w y) ∈ eS A aa := fun y hy => by
    refine ⟨(ew y hy).1, ?_⟩
    show Ex A (y 0) (w y) ∈ (extChartAt T.I aa).source
    rw [(ew y hy).2]
    exact (hpt y hy).2.2.2.2.2
  -- derivatives of the chart coordinates
  set L0 : PlaneCoord →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) with hL0
  have hL0d : ∀ i : Fin 2, L0 (planeDir i) = if i = 0 then 1 else 0 := by
    intro i
    show (planeDir i) 0 = _
    fin_cases i <;> simp [planeDir]
  have hdiff : ∀ (v : PlaneCoord → Fin A.n → ℝ), ContDiffOn ℝ 2 v (ball zt r) →
      ∀ z ∈ ball zt r, HasFDerivAt v (fderiv ℝ v z) z := fun v Cv z hz =>
    ((Cv.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by norm_num)).hasFDerivAt
  have h1inf : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
    WithTop.coe_le_coe.2 (le_top : (1 : ℕ∞) ≤ ⊤)
  have h2inf : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
    WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)
  have hder : ∀ (v : PlaneCoord → Fin A.n → ℝ), ContDiffOn ℝ 2 v (ball zt r) →
      (∀ y ∈ ball zt r, (y 0, v y) ∈ eS A aa) →
      ContDiffOn ℝ 1 (fun z => e (ex A aa (z 0, v z))) (ball zt r) ∧
      ∀ z ∈ ball zt r, ∀ i : Fin 2,
        fderiv ℝ (fun z => e (ex A aa (z 0, v z))) z (planeDir i) =
          e (fderiv ℝ (ex A aa) (z 0, v z) ((if i = 0 then 1 else 0), fderiv ℝ v z (planeDir i))) := by
    intro v Cv hm
    have hG : ContDiffOn ℝ 2 (fun z : PlaneCoord => (z 0, v z)) (ball zt r) :=
      L0.contDiff.contDiffOn.prod Cv
    have hc : ContDiffOn ℝ 2 (fun z => ex A aa (z 0, v z)) (ball zt r) :=
      ((ex_smooth A aa).of_le h2inf).comp hG fun z hz => hm z hz
    refine ⟨((e : T.E →L[ℝ] (Fin d → ℝ)).contDiff.comp_contDiffOn hc).of_le (by norm_num),
      fun z hz i => ?_⟩
    have hGd : HasFDerivAt (fun z : PlaneCoord => (z 0, v z)) (L0.prod (fderiv ℝ v z)) z :=
      L0.hasFDerivAt.prod (hdiff v Cv z hz)
    have hex : HasFDerivAt (ex A aa) (fderiv ℝ (ex A aa) (z 0, v z)) (z 0, v z) :=
      (((ex_smooth A aa).contDiffAt ((isOpen_eS A aa).mem_nhds (hm z hz))).differentiableAt
        h1inf).hasFDerivAt
    have hcomp := (e : T.E →L[ℝ] (Fin d → ℝ)).hasFDerivAt.comp z (hex.comp z hGd)
    have hf : (fun z => e (ex A aa (z 0, v z))) =
        (e : T.E →L[ℝ] (Fin d → ℝ)) ∘ ((ex A aa) ∘ fun z : PlaneCoord => (z 0, v z)) := rfl
    rw [hf, hcomp.fderiv, ← hL0d i]
    rfl
  -- the transports
  let σs : PlaneCoord → (T.E ≃L[ℝ] T.E) := g.toTrivialization.srcTransport ⟨s.includeData, hs⟩
  let σt : PlaneCoord → (T.E ≃L[ℝ] T.E) := g.toTrivialization.tgtTransport ⟨s.includeData, hs⟩
  have hsrc : ∀ y (v : T.E), σs y v =
      g.transport.map (x0.map.outward true y) (s.map.outward true y) v := fun y v =>
    g.srcTransport_eq ⟨s.includeData, hs⟩ y v
  have htgt : ∀ y (v : T.E), σt y v =
      g.transport.complexMap (x0.path.J (y 1)) (s.path.J (y 1)) (x0.map.outward true y)
        (s.map.outward true y) v := fun y v =>
    g.tgtTransport_eq ⟨s.includeData, hs⟩ y v
  let τ : PlaneCoord → (T.E ≃L[ℝ] T.E) := fun y => ContinuousLinearEquiv.ofUnit (hd y).2.1.unit
  let τ' : PlaneCoord → (T.E ≃L[ℝ] T.E) := fun y => ContinuousLinearEquiv.ofUnit (hd y).2.2.unit
  have hτ : ∀ y (v : T.E), τ y v =
      g.transport.map (a.map.outward true y) (s.map.outward true y) v := fun y v => by
    show ((hd y).2.1.unit : T.E →L[ℝ] T.E) v = _
    rw [IsUnit.unit_spec]
  have hτ' : ∀ y (v : T.E), τ' y v =
      g.transport.complexMap (a.path.J (y 1)) (s.path.J (y 1)) (a.map.outward true y)
        (s.map.outward true y) v := fun y v => by
    show ((hd y).2.2.unit : T.E →L[ℝ] T.E) v = _
    rw [IsUnit.unit_spec]
  let ξ₀ : PlaneCoord → T.E := fun y => (τ y).symm (σs y (ξ y))
  let η₀ : PlaneCoord → (PlaneCoord →L[ℝ] T.E) := fun y =>
    ((τ' y).symm : T.E →L[ℝ] T.E).comp ((σt y : T.E →L[ℝ] T.E).comp (η y))
  -- the input matrix
  set F : PlaneCoord → Fin (bDim A.n) → ℝ := dataB σ v0 v1 w with hF
  have ht0 : ∀ z, bT 0 (F z) = z 0 := fun z => by
    rw [hF, bT_dataB]
    rfl
  have ht1 : ∀ z, bT 1 (F z) = σ z := fun z => by
    rw [hF, bT_dataB]
    rfl
  have hV0 : ∀ z, bV 0 (F z) = v0 z := fun z => by
    rw [hF, bV_dataB]
    rfl
  have hV1 : ∀ z, bV 1 (F z) = v1 z := fun z => by
    rw [hF, bV_dataB]
    rfl
  have hV2 : ∀ z, bV 2 (F z) = w z := fun z => by
    rw [hF, bV_dataB]
    rfl
  have hAt : ∀ z ∈ ball zt r, AtPoint aa b A (F z) (x0.map.outward true (z + h))
      (a.map.outward true (z + h)) (s.map.outward true (z + h)) := by
    intro z hz
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, (hpt z hz).2.1, (hpt z hz).2.2.2.1, (hpt z hz).2.2.2.2.2⟩
    · rw [ht0]
      exact (hpt z hz).1
    · rw [ht0]
      exact (hpt z hz).2.2.1
    · rw [ht0]
      exact (hpt z hz).2.2.2.2.1
    · rw [hV0, ht0]
      exact (hv z hz).1
    · rw [hV1, ht0]
      exact (hv z hz).2.1
    · rw [hV2, ht0]
      exact (hv z hz).2.2
  set χ : PlaneCoord → Fin d → ℝ := fun y =>
    e (T.toCoords aa (a.map.outward true y) (ξ₀ y)) with hχdef
  set Pz : PlaneCoord → ℝ × (Fin A.n → ℝ) × (Fin A.n → ℝ) × (Fin A.n → ℝ) :=
    fun z => (z 0, v0 z, v1 z, w z) with hPz
  set χ₁ : PlaneCoord → Fin d → ℝ := fun z =>
    MxT X₁ g.transport aa b e A M0 (Pz z) (g0 z) with hχ₁def
  have hPjM : ∀ z, pjM X₁ A (F z) = Pz z := fun z => by
    show (bT 0 (F z), bV 0 (F z), bV 1 (F z), bV 2 (F z)) = (z 0, v0 z, v1 z, w z)
    rw [ht0, hV0, hV1, hV2]
  have hMxF : ∀ z, Mx X₁ g.transport aa b e A M0 (F z) (g0 z) = χ₁ z := fun z => by
    show MxT X₁ g.transport aa b e A M0 (pjM X₁ A (F z)) (g0 z) = _
    rw [hPjM]
  have hχeq : ∀ z ∈ ball zt (r/4), χ (z + h) = χ₁ z := by
    intro z hz4
    have hz := h4r hz4
    have hξ' : ξ (z + h) = T.fromCoords b (x0.map.outward true (z + h))
        (M0 (bT 0 (F z), bV 0 (F z)) (g0 z)) := by
      rw [ht0, hV0]
      exact hξ z hz4
    have hξ₀ : g.transport.map (a.map.outward true (z + h)) (s.map.outward true (z + h))
          (ξ₀ (z + h)) =
        g.transport.map (x0.map.outward true (z + h)) (s.map.outward true (z + h))
          (ξ (z + h)) := by
      rw [← hτ, ← hsrc]
      exact (τ (z + h)).apply_symm_apply _
    rw [← hMxF]
    exact (Mx_eq (R := g.transport) (P₁ := a.path) (u₁ := a.map) (h₁ := a.small) (e := e)
      (M0 := M0) (hAt z hz) (hd (z + h)).2.1 (g0 z) (ξ (z + h)) (ξ₀ (z + h)) hξ' hξ₀).symm
  have hχV : ∀ y ∈ V', χ y = χ₁ (y + -h) := by
    intro y hy
    have h1 := hχeq (y + -h) (h64 hy)
    rwa [hback] at h1
  -- smoothness of the input
  have hPC : ContDiffOn ℝ 2 Pz (ball zt r) := L0.contDiff.contDiffOn.prod (C0.prod (C1.prod Cw))
  have hOm : ∀ z ∈ ball zt r, Pz z ∈ OmM X₁ g.transport aa b A ΩM := by
    intro z hz
    have x0c : ex A b (z 0, v0 z) = extChartAt T.I b (x0.map.outward true (z + h)) := by
      show extChartAt T.I b (Ex A (z 0) (v0 z)) = _
      rw [(e0 z hz).2]
    have a1c : ex A aa (z 0, v1 z) = extChartAt T.I aa (a.map.outward true (z + h)) := by
      show extChartAt T.I aa (Ex A (z 0) (v1 z)) = _
      rw [(e1 z hz).2]
    have swc : ex A aa (z 0, w z) = extChartAt T.I aa (s.map.outward true (z + h)) := by
      show extChartAt T.I aa (Ex A (z 0) (w z)) = _
      rw [(ew z hz).2]
    have s0m := (hpt z hz).2.1
    have s1m := (hpt z hz).2.2.2.1
    have swm := (hpt z hz).2.2.2.2.2
    refine ⟨m0 z hz, m1 z hz, mw z hz, hvM z hz, ?_, ?_, ?_⟩
    · show (ex A b (z 0, v0 z), ex A aa (z 0, w z)) ∈ trDom g.transport b aa
      rw [x0c, swc]
      refine ⟨(extChartAt T.I b).map_source s0m, (extChartAt T.I aa).map_source swm, ?_⟩
      show ((extChartAt T.I b).symm (extChartAt T.I b (x0.map.outward true (z + h))),
        (extChartAt T.I aa).symm (extChartAt T.I aa (s.map.outward true (z + h)))) ∈
          g.transport.diagNbhd
      rw [(extChartAt T.I b).left_inv s0m, (extChartAt T.I aa).left_inv swm]
      exact g.inDiagNbhd ⟨s.includeData, hs⟩ (z + h)
    · show (ex A aa (z 0, v1 z), ex A aa (z 0, w z)) ∈ trDom g.transport aa aa
      rw [a1c, swc]
      refine ⟨(extChartAt T.I aa).map_source s1m, (extChartAt T.I aa).map_source swm, ?_⟩
      show ((extChartAt T.I aa).symm (extChartAt T.I aa (a.map.outward true (z + h))),
        (extChartAt T.I aa).symm (extChartAt T.I aa (s.map.outward true (z + h)))) ∈
          g.transport.diagNbhd
      rw [(extChartAt T.I aa).left_inv s1m, (extChartAt T.I aa).left_inv swm]
      exact (hd (z + h)).1
    · show IsUnit (chartTr g.transport aa aa (ex A aa (z 0, v1 z), ex A aa (z 0, w z)))
      rw [a1c, swc]
      exact isUnit_chartTr X₁ g.transport aa _ _ s1m swm (hd (z + h)).2.1
  have hMxT := MxT_smooth X₁ g.transport aa b e A M0 hM
  have hχ₁C : ContDiffOn ℝ 1 χ₁ (ball zt (r/4)) :=
    ((hMxT.of_le h1inf).comp ((hPC.of_le (by norm_num)).mono h4r)
      fun z hz => hOm z (h4r hz)).clm_apply (cg.of_le (by norm_num))
  -- Sobolev regularity of the input
  have hχ₁S : ∀ i, IsChartSobolev (ball zt (r/6)) k 2 (fun y => χ₁ y i) := by
    intro i
    have h5r : closedBall zt (r/5) ⊆ ball zt r := closedBall_subset_ball (by linarith)
    have h54 : closedBall zt (r/5) ⊆ ball zt (r/4) := closedBall_subset_ball (by linarith)
    let N := Fintype.card (Fin A.n ⊕ Fin A.n ⊕ Fin A.n ⊕ Fin m')
    let ix : (Fin A.n ⊕ Fin A.n ⊕ Fin A.n ⊕ Fin m') ≃ Fin N := Fintype.equivFin _
    let zf : PlaneCoord → Fin N → ℝ := fun y j =>
      Sum.elim (v0 y) (Sum.elim (v1 y) (Sum.elim (w y) (g0 y))) (ix.symm j)
    let Unp : (Fin N → ℝ) → (Fin A.n → ℝ) × (Fin A.n → ℝ) × (Fin A.n → ℝ) × (Fin m' → ℝ) :=
      fun z => (fun j => z (ix (Sum.inl j)), fun j => z (ix (Sum.inr (Sum.inl j))),
        fun j => z (ix (Sum.inr (Sum.inr (Sum.inl j)))),
        fun j => z (ix (Sum.inr (Sum.inr (Sum.inr j)))))
    have hUnp : ∀ y, Unp (zf y) = (v0 y, v1 y, w y, g0 y) := by
      intro y
      simp only [Unp, zf, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
    have hap : ∀ j : Fin N, ContDiff ℝ ∞ (fun z : Fin N → ℝ => z j) := fun j =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) j).contDiff
    have UnpC : ContDiff ℝ ∞ Unp :=
      (contDiff_pi.2 fun j => hap _).prod ((contDiff_pi.2 fun j => hap _).prod
        ((contDiff_pi.2 fun j => hap _).prod (contDiff_pi.2 fun j => hap _)))
    let Pm : ℝ × (Fin N → ℝ) → ℝ × (Fin A.n → ℝ) × (Fin A.n → ℝ) × (Fin A.n → ℝ) :=
      fun tz => (tz.1, (Unp tz.2).1, (Unp tz.2).2.1, (Unp tz.2).2.2.1)
    have PmC : ContDiff ℝ ∞ Pm := by
      have hU := UnpC.comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := Fin N → ℝ))
      exact contDiff_fst.prod (hU.fst.prod (hU.snd.fst.prod hU.snd.snd.fst))
    have gC : ContDiff ℝ ∞ (fun tz : ℝ × (Fin N → ℝ) => (Unp tz.2).2.2.2) :=
      (UnpC.comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := Fin N → ℝ))).snd.snd.snd
    let Wm : Set (ℝ × (Fin N → ℝ)) := Pm ⁻¹' OmM X₁ g.transport aa b A ΩM
    have hWo : IsOpen Wm := (isOpen_OmM X₁ g.transport aa b A ΩM hΩ).preimage PmC.continuous
    let Φ : ℝ × (Fin N → ℝ) → ℝ := fun tz =>
      MxT X₁ g.transport aa b e A M0 (Pm tz) (Unp tz.2).2.2.2 i
    have hΦ : ContDiffOn ℝ ∞ Φ Wm :=
      contDiffOn_pi.1 ((hMxT.comp PmC.contDiffOn fun tz htz => htz).clm_apply gC.contDiffOn) i
    have hzc : ContinuousOn zf (closedBall zt (r/5)) := by
      refine continuousOn_pi.2 fun j => ?_
      obtain ⟨t, rfl⟩ := ix.surjective j
      simp only [zf, Equiv.symm_apply_apply]
      rcases t with j | j | j | j
      · exact continuousOn_pi.1 (C0.continuousOn.mono h5r) j
      · exact continuousOn_pi.1 (C1.continuousOn.mono h5r) j
      · exact continuousOn_pi.1 (Cw.continuousOn.mono h5r) j
      · exact continuousOn_pi.1 (cg.continuousOn.mono h54) j
    have hzS : ∀ j, IsChartSobolev (ball zt (r/5)) k 2 (fun y => zf y j) := by
      intro j
      obtain ⟨t, rfl⟩ := ix.surjective j
      simp only [zf, Equiv.symm_apply_apply]
      have b5r : ball zt (r/5) ⊆ ball zt r := ball_subset_ball (by linarith)
      have b54 : ball zt (r/5) ⊆ ball zt (r/4) := ball_subset_ball (by linarith)
      rcases t with j | j | j | j
      · exact ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtTail.sob_restrict
          isOpen_ball isOpen_ball b5r (s0 j)
      · exact ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtTail.sob_restrict
          isOpen_ball isOpen_ball b5r (s1 j)
      · exact ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtTail.sob_restrict
          isOpen_ball isOpen_ball b5r (sw j)
      · exact ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtTail.sob_restrict
          isOpen_ball isOpen_ball b54 (sg j)
    obtain ⟨K, hK⟩ : ∃ K : Set (ℝ × (Fin N → ℝ)),
        K = (fun y => (y 0, zf y)) '' closedBall zt (r/5) := ⟨_, rfl⟩
    have hKc : IsCompact K :=
      hK ▸ (isCompact_closedBall zt (r/5)).image_of_continuousOn (L0.continuous.continuousOn.prod hzc)
    have hKW : K ⊆ Wm := by
      rw [hK]
      rintro _ ⟨y, hy, rfl⟩
      show Pm (y 0, zf y) ∈ OmM X₁ g.transport aa b A ΩM
      have h1 : Pm (y 0, zf y) = Pz y := by
        simp only [Pm, hUnp, hPz]
      rw [h1]
      exact hOm y (h5r hy)
    have hRR : (∑ j, chartSobolevENorm (ball zt (r/5)) k 2 (fun y => zf y j)) ≠ ⊤ :=
      (ENNReal.sum_lt_top.2 fun j _ =>
        (ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtTail.enorm_ne_top
          (hzS j)).lt_top).ne
    have hrel : IsChartRelCompact (ball zt (r/6)) (ball zt (r/5)) := by
      have h1 : closure (ball zt (r/6)) ⊆ closedBall zt (r/6) := closure_ball_subset_closedBall
      exact ⟨(isCompact_closedBall _ _).of_isClosed_subset isClosed_closure h1,
        h1.trans (closedBall_subset_ball (by linarith))⟩
    obtain ⟨Cc, -, hC⟩ :=
      ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.Comp.proved
        N k hk4 (ball zt (r/5)) (ball zt (r/6)) isOpen_ball isOpen_ball hrel K hKc _ hRR
    obtain ⟨Mb, hMb0, hMb⟩ := deriv_bdd hWo hΦ hKc hKW k
    have hres := (hC Wm hWo hKW Φ hΦ Mb hMb0 hMb zf (hzc.mono ball_subset_closedBall)
      (fun y hy => hK ▸ ⟨y, ball_subset_closedBall hy, rfl⟩) le_rfl).1
    refine sob_congr isOpen_ball (fun y _ => ?_) hres
    show MxT X₁ g.transport aa b e A M0 (Pm (y 0, zf y)) (Unp (zf y)).2.2.2 i = χ₁ y i
    simp only [Pm, hUnp, hPz, hχ₁def]
  have hχS : IsChartSobolevVec V' k 2 χ := by
    intro i
    have h1 := sob_shift (O := ball zt (r/6)) isOpen_ball (-h) (hχ₁S i)
    exact sob_congr hV'o (fun y hy => (congrFun (hχV y hy) i).symm) h1
  -- weak derivatives
  set U₀ : Fin 2 → PlaneCoord → Fin d → ℝ := fun i y =>
    fderiv ℝ (fun z => e (ex A aa (z 0, v1 z))) (y + -h) (planeDir i) with hU₀def
  set Uw : Fin 2 → PlaneCoord → Fin d → ℝ := fun i y =>
    fderiv ℝ (fun z => e (ex A aa (z 0, w z))) (y + -h) (planeDir i) with hUwdef
  set dχ : Fin 2 → PlaneCoord → Fin d → ℝ := fun i y => fderiv ℝ χ₁ (y + -h) (planeDir i) with hdχdef
  have hwd : ∀ (u : FloerCylinderMap T p q) (v : PlaneCoord → Fin A.n → ℝ),
      ContDiffOn ℝ 2 v (ball zt r) → (∀ y ∈ ball zt r, (y 0, v y) ∈ eS A aa) →
      (∀ y ∈ ball zt r, Ex A (y 0) (v y) = u.outward true (y + h)) → ∀ i : Fin 2,
      chartWeakDerivVec V' (planeDir i) (fun y => e (extChartAt T.I aa (u.outward true y)))
        (fun y => fderiv ℝ (fun z => e (ex A aa (z 0, v z))) (y + -h) (planeDir i)) := by
    intro u v Cv hm hE i c
    have hC1 := (hder v Cv hm).1
    have F1C : ContDiffOn ℝ 1 (fun y : PlaneCoord => (fun z => e (ex A aa (z 0, v z))) (y + -h)) V' :=
      hC1.comp (contDiff_id.add contDiff_const).contDiffOn fun y hy => hV'mem y hy
    have hw := weak_fderiv hV'o F1C i c
    refine weak_congr hV'o hw ?_ ?_
    · filter_upwards [ae_restrict_mem hV'o.measurableSet] with y hy
      have h1 : ex A aa ((y + -h) 0, v (y + -h)) = extChartAt T.I aa (u.outward true y) := by
        show extChartAt T.I aa (Ex A ((y + -h) 0) (v (y + -h))) = _
        rw [hE _ (hV'mem y hy), hback]
      show e (ex A aa ((y + -h) 0, v (y + -h))) c = e (extChartAt T.I aa (u.outward true y)) c
      rw [h1]
    · refine Filter.Eventually.of_forall fun y => ?_
      show fderiv ℝ (fun y : PlaneCoord => (fun z => e (ex A aa (z 0, v z))) (y + -h)) y
          (planeDir i) c = _
      rw [fderiv_comp_add_right (𝕜 := ℝ) (f := fun z => e (ex A aa (z 0, v z))) (x := y) (-h)]
  have hwdχ : ∀ i : Fin 2, chartWeakDerivVec V' (planeDir i) χ (dχ i) := by
    intro i c
    have F2C : ContDiffOn ℝ 1 (fun y : PlaneCoord => χ₁ (y + -h)) V' :=
      hχ₁C.comp (contDiff_id.add contDiff_const).contDiffOn fun y hy => h64 hy
    have hw := weak_fderiv hV'o F2C i c
    refine weak_congr hV'o hw ?_ ?_
    · filter_upwards [ae_restrict_mem hV'o.measurableSet] with y hy
      exact (congrFun (hχV y hy) c).symm
    · refine Filter.Eventually.of_forall fun y => ?_
      show fderiv ℝ (fun y : PlaneCoord => χ₁ (y + -h)) y (planeDir i) c = _
      rw [fderiv_comp_add_right (𝕜 := ℝ) (f := χ₁) (x := y) (-h)]
  have hχa : IsChartSobolevVec V' k 2 (fun y => e (extChartAt T.I aa (a.map.outward true y))) :=
    a.weighted.1 aa V' hV'o hV'c hina d e
  have hχs : IsChartSobolevVec V' k 2 (fun y => e (extChartAt T.I aa (s.map.outward true y))) :=
    s.weighted.1 aa V' hV'o hV'c hins d e
  have hweak' : FloerWeakEquation C .trajectory (fun y => τ y (ξ₀ y))
      (fun y => (τ' y : T.E →L[ℝ] T.E).comp (η₀ y)) := by
    have q1 : (fun y => τ y (ξ₀ y)) =
        floerTransportSection (g.toTrivialization.srcTransport ⟨s.includeData, hs⟩) ξ :=
      funext fun y => (τ y).apply_symm_apply _
    have q2 : (fun y => (τ' y : T.E →L[ℝ] T.E).comp (η₀ y)) =
        floerTransportForm (g.toTrivialization.tgtTransport ⟨s.includeData, hs⟩) η :=
      funext fun y => ContinuousLinearMap.ext fun v => (τ' y).apply_symm_apply _
    have h1 := hweak
    rw [← q1, ← q2] at h1
    exact h1
  have hCJ := ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.CoreJet.proved
    (inpt s.path s.map s.small) C g.transport a.path a.map τ τ' hτ hτ' (fun y => (hd y).1)
    aa V' hV'o hV'c hina hins ξ₀ η₀ d e χ (fun _ => rfl) U₀ Uw dχ hχa hχs hχS
    (fun i => hwd a.map v1 C1 m1 (fun y hy => (e1 y hy).2) i)
    (fun i => hwd s.map w Cw mw (fun y hy => (ew y hy).2) i) hwdχ hweak' dd
  have hjet : ∀ᵐ y ∂(volume.restrict V'),
      floerPulledCoords C g.transport a.path a.map aa e U₀ Uw χ dχ dd y =
        e (T.toCoords aa (a.map.outward true y) (η₀ y (planeDir dd))) := by
    filter_upwards [hCJ] with y hy
    exact (congrArg e hy).symm
  have htr : ∀ᵐ z ∂(volume.restrict (ball zt (r/6))),
      floerPulledCoords C g.transport a.path a.map aa e U₀ Uw χ dχ dd (z + h) =
        e (T.toCoords aa (a.map.outward true (z + h)) (η₀ (z + h) (planeDir dd))) := by
    have hmp : MeasurePreserving (fun z : PlaneCoord => z + h)
        (volume.restrict ((fun z => z + h) ⁻¹' V')) (volume.restrict V') :=
      (measurePreserving_add_right volume h).restrict_preimage hV'o.measurableSet
    have e3 : (fun z : PlaneCoord => z + h) ⁻¹' V' = ball zt (r/6) := by
      ext z
      show z + h + -h ∈ ball zt (r/6) ↔ _
      rw [add_neg_cancel_right]
    rw [e3] at hmp
    exact hmp.quasiMeasurePreserving.ae hjet
  -- the pointwise identity
  filter_upwards [ae_restrict_of_ae_restrict_of_subset h86 htr,
    ae_restrict_mem measurableSet_ball] with z hz hzm
  have hz4 : z ∈ ball zt (r/4) := h64 (h86 hzm)
  have hzr : z ∈ ball zt r := h4r hz4
  have h10 : (z + h) 0 = z 0 := by
    show z 0 + h 0 = z 0
    rw [h0, add_zero]
  have h11 : (z + h) 1 = z 1 + h 1 := rfl
  have hzz : z + h + -h = z := add_neg_cancel_right z h
  have hU₀ : ∀ i, U₀ i (z + h) = e (dcpt1 X₁ aa A i (F z)) := by
    intro i
    simp only [hU₀def, hzz]
    rw [(hder v1 C1 m1).2 z hzr i]
    have q : dcpt1 X₁ aa A i (F z) = fderiv ℝ (ex A aa) (z 0, v1 z)
        ((if i = 0 then 1 else 0), fderiv ℝ v1 z (planeDir i)) := by
      show fderiv ℝ (ex A aa) (bT 0 (F z), bV 1 (F z))
        ((if i = 0 then 1 else 0), bV (5 + if i = 0 then 0 else 1) (F z)) = _
      rw [ht0, hV1]
      have q2 : bV (5 + if i = 0 then 0 else 1) (F z) = fderiv ℝ v1 z (planeDir i) := by
        rw [hF]
        fin_cases i <;> rw [bV_dataB] <;> rfl
      rw [q2]
    rw [q]
  have hUw : ∀ i, Uw i (z + h) = e (dcpt X₁ aa A i (F z)) := by
    intro i
    simp only [hUwdef, hzz]
    rw [(hder w Cw mw).2 z hzr i]
    have q : dcpt X₁ aa A i (F z) = fderiv ℝ (ex A aa) (z 0, w z)
        ((if i = 0 then 1 else 0), fderiv ℝ w z (planeDir i)) := by
      show fderiv ℝ (ex A aa) (bT 0 (F z), bV 2 (F z))
        ((if i = 0 then 1 else 0), bV (7 + if i = 0 then 0 else 1) (F z)) = _
      rw [ht0, hV2]
      have q2 : bV (7 + if i = 0 then 0 else 1) (F z) = fderiv ℝ w z (planeDir i) := by
        rw [hF]
        fin_cases i <;> rw [bV_dataB] <;> rfl
      rw [q2]
    rw [q]
  have hχz : χ (z + h) = Mx X₁ g.transport aa b e A M0 (F z) (g0 z) := by
    rw [hMxF]
    exact hχeq z hz4
  have hdχz : ∀ i, dχ i (z + h) = dMx X₁ g.transport aa b e A M0 i (F z) (g0 z) +
      Mx X₁ g.transport aa b e A M0 (F z) (fderiv ℝ g0 z (planeDir i)) := by
    intro i
    simp only [hdχdef, hzz]
    have hPd : HasFDerivAt Pz (L0.prod ((fderiv ℝ v0 z).prod ((fderiv ℝ v1 z).prod
        (fderiv ℝ w z)))) z :=
      L0.hasFDerivAt.prod ((hdiff v0 C0 z hzr).prod
        ((hdiff v1 C1 z hzr).prod (hdiff w Cw z hzr)))
    have hMd : HasFDerivAt (MxT X₁ g.transport aa b e A M0)
        (fderiv ℝ (MxT X₁ g.transport aa b e A M0) (Pz z)) (Pz z) :=
      ((hMxT.contDiffAt ((isOpen_OmM X₁ g.transport aa b A ΩM hΩ).mem_nhds
        (hOm z hzr))).differentiableAt h1inf).hasFDerivAt
    have hgd : HasFDerivAt g0 (fderiv ℝ g0 z) z :=
      ((cg.contDiffAt (isOpen_ball.mem_nhds hz4)).differentiableAt (by norm_num)).hasFDerivAt
    have hχd := (hMd.comp z hPd).clm_apply hgd
    have hχ₁f : χ₁ = fun z => (MxT X₁ g.transport aa b e A M0 ∘ Pz) z (g0 z) := rfl
    rw [hχ₁f, hχd.fderiv]
    have q : djM X₁ A i (F z) = (L0 (planeDir i), fderiv ℝ v0 z (planeDir i),
        fderiv ℝ v1 z (planeDir i), fderiv ℝ w z (planeDir i)) := by
      rw [hL0d]
      unfold Tail.djM
      rw [hF]
      fin_cases i <;> rw [bV_dataB, bV_dataB, bV_dataB] <;> rfl
    unfold Tail.dMx Tail.Mx
    rw [q, hPjM]
    exact add_comm _ _
  have hs0 : x0.path.J (bT 1 (F z)) = x0.path.J ((z + h) 1) := by
    rw [ht1, h11]
    exact (hJ z hzr).1
  have hs1 : a.path.J (bT 1 (F z)) = a.path.J ((z + h) 1) := by
    rw [ht1, h11]
    exact (hJ z hzr).2.1
  have hη : g.transport.complexMap (a.path.J ((z + h) 1)) (s.path.J ((z + h) 1))
        (a.map.outward true (z + h)) (s.map.outward true (z + h)) (η₀ (z + h) (planeDir dd)) =
      g.transport.complexMap (x0.path.J ((z + h) 1)) (s.path.J ((z + h) 1))
        (x0.map.outward true (z + h)) (s.map.outward true (z + h)) (η (z + h) (planeDir dd)) := by
    rw [← hτ', ← htgt]
    exact (τ' (z + h)).apply_symm_apply _
  have hunit : IsUnit (g.transport.complexMap (x0.path.J ((z + h) 1)) (s.path.J ((z + h) 1))
      (x0.map.outward true (z + h)) (s.map.outward true (z + h))) :=
    ⟨ContinuousLinearEquiv.toUnit (σt (z + h)),
      ContinuousLinearMap.ext fun v => htgt (z + h) v⟩
  have key := Phi_eq g.transport x0.path a.path a.map a.small e M0 s.path s.small s.map C
    (hAt z hzr) (z + h) (h10.trans (ht0 z).symm) rfl rfl hs0 hs1 (η (z + h) (planeDir dd))
    (η₀ (z + h) (planeDir dd)) hη hunit (g0 z) (fun i => fderiv ℝ g0 z (planeDir i)) U₀ Uw dχ χ
    hU₀ hUw hχz hdχz dd hz
  have hθ : ThetaT a.path a.map a.small aa A s.path s.small s.map (LamT A (F z)) =
      jetIx X₁ (theta (inpt s.path s.map s.small) aa
        ((bT 0 (F z), (z + h) 1), extChartAt T.I aa (s.map.outward true (z + h)))) := by
    unfold Tail.ThetaT
    refine congrArg (fun t => jetIx X₁ t) ?_
    have q : hJm aa A (LamT A (F z)) =
        ((bT 0 (F z), bT 1 (F z)), extChartAt T.I aa (s.map.outward true (z + h))) := by
      have q1 : ex A aa (bT 0 (F z), bV 2 (F z)) =
          extChartAt T.I aa (s.map.outward true (z + h)) := (hAt z hzr).cpt a.path a.map a.small
      show ((bT 0 (F z), bT 1 (F z)), ex A aa (bT 0 (F z), bV 2 (F z))) = _
      rw [q1]
    rw [q]
    refine theta_congr (inpt s.path s.map s.small) aa _ _ _
      ((extChartAt T.I aa).map_source (hpt z hzr).2.2.2.2.2) ?_ ?_
    · show s.path.J (bT 1 (F z)) = s.path.J ((z + h) 1)
      rw [ht1, h11]
      exact (hJ z hzr).2.2.1
    · show s.path.H (bT 1 (F z)) = s.path.H ((z + h) 1)
      rw [ht1, h11]
      exact (hJ z hzr).2.2.2
  rw [← ht0 z]
  show Tail.Phi X₁ g.transport x0.path aa b e A M0 (floerTS (planeDir dd))
    (F z, ThetaT a.path a.map a.small aa A s.path s.small s.map (LamT A (F z)))
    (packG ![g0 z, fderiv ℝ g0 z (planeDir 0), fderiv ℝ g0 z (planeDir 1)]) = _
  rw [hθ]
  exact key

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Tail
end
