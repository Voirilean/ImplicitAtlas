import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers.Local.TrivDomain
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear.AdaptedNorm
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear.ShiftComm
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.WeightLower.TrigMul
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence.FamilyOps

/-!
# Trigonometric commutator operator `K(τ)` on an adapted piece

For a continuous fixed-map operator family `D : unitInterval → P.W →L[ℝ] P.Y` pulled back from
`FloerLinearization` along `srcTransport = id` and `tgtTransport = σt τ`, defines the bounded
norm-continuous operator family

  `K(τ) = N₁ ∘ D(τ) ∘ M₀ - N₀ ∘ D(τ) ∘ M₁ : P.W →L[ℝ] P.Y`,

where `Mₙ, Nₙ` are the bounded trigonometric multipliers (`sin ∘ absSmooth`, `cos ∘ absSmooth`)
from `TrigMul`. On representatives, `K(τ) w` represents

  `y ↦ deriv absSmooth (y 1) • ((σt τ y).symm ∘ commForm (γ τ) id ξ y)`,

which equals `± (σt τ y).symm ∘ commForm (γ τ) id ξ y` on the two tails `|y 1| ≥ 2`.
-/

noncomputable section

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers.Local

open MeasureTheory Set Filter Topology
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Index
  (absSmooth contDiff_absSmooth absSmooth_of_two_le absSmooth_of_le_neg_two)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.WeightLower
  (trig trigWeight mulTrigAlong mulTrigForms trig_zero trig_one trig_two hasDerivAt_trig contDiff_trig
   source_trig_clm target_trig_clm)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence
  (sourceModel_rel_ae_eq targetModel_rel_ae_eq targetModel_rel_of_ae)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerThickening.Bridge (weak_unique)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection
  (fromCoords_toCoords)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open scoped Manifold ContDiff

section WeakEqHelpers

private def metric_t2' (α : Type*) [MetricSpace α] : T2Space α := inferInstance

private theorem principalValue_add_lin' {X : FloerCylinderInput} (C : FloerConnectionData X)
    (a : X.target.M) (y : ℝ × ℝ) (v₁ v₂ : X.target.E)
    (U V₁ V₂ : (ℝ × ℝ) →L[ℝ] X.target.E) (w : ℝ × ℝ) :
    floerPrincipalValue C .trajectory a y (v₁ + v₂) U (V₁ + V₂) w =
      floerPrincipalValue C .trajectory a y v₁ U V₁ w +
      floerPrincipalValue C .trajectory a y v₂ U V₂ w := by
  unfold floerPrincipalValue cylinderProject floerPrincipalTensor
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.flip_apply,
    map_add, _root_.map_smul, smul_add]
  abel

/-- Additivity of `FloerWeakEquation C .trajectory`. -/
theorem floerWeakEquation_add' {X : FloerCylinderInput} (C : FloerConnectionData X)
    {ξ₁ ξ₂ : FloerAlong X} {η₁ η₂ : FloerForms X}
    (h1 : FloerWeakEquation C .trajectory ξ₁ η₁)
    (h2 : FloerWeakEquation C .trajectory ξ₂ η₂) :
    FloerWeakEquation C .trajectory (fun y => ξ₁ y + ξ₂ y) (fun y => η₁ y + η₂ y) := by
  intro P
  obtain ⟨⟨U₁, V₁, hjet₁⟩, hform₁⟩ := h1 P
  obtain ⟨⟨U₂, V₂, hjet₂⟩, hform₂⟩ := h2 P
  have hU_eq : ∀ d : Fin 2, ∀ᵐ y ∂volume.restrict P.region, U₁ d y = U₂ d y := by
    intro d
    have hcomp : ∀ i : Fin P.dim, ∀ᵐ y ∂volume.restrict P.region,
        P.frame (U₁ d y) i = P.frame (U₂ d y) i := fun i =>
      weak_unique P.isOpen_region (hjet₁.1 d i) (hjet₂.1 d i)
    filter_upwards [ae_all_iff.mpr hcomp] with y hy
    exact P.frame.injective (funext hy)
  have hjet12 : P.IsFirstJet (fun y => ξ₁ y + ξ₂ y) U₁ (fun d y => V₁ d y + V₂ d y) := by
    refine ⟨hjet₁.1, fun d i => ?_⟩
    have hadd := Seminorm.weakDeriv_add P.isOpen_region (hjet₁.2 d i) (hjet₂.2 d i)
    refine weakDeriv_congr_both' P.isOpen_region ?_ ?_ hadd
    · filter_upwards with y; simp only [FloerPatch.vCoord, map_add, Pi.add_apply]
    · filter_upwards with y; simp only [map_add, Pi.add_apply]
  refine ⟨⟨U₁, fun d y => V₁ d y + V₂ d y, hjet12⟩, fun U V hUV => ?_⟩
  have hU1 : ∀ d : Fin 2, ∀ᵐ y ∂volume.restrict P.region, U d y = U₁ d y := fun d => by
    have hcomp : ∀ i : Fin P.dim, ∀ᵐ y ∂volume.restrict P.region,
        P.frame (U d y) i = P.frame (U₁ d y) i := fun i =>
      weak_unique P.isOpen_region (hUV.1 d i) (hjet₁.1 d i)
    filter_upwards [ae_all_iff.mpr hcomp] with y hy
    exact P.frame.injective (funext hy)
  have hV12 : ∀ d : Fin 2, ∀ᵐ y ∂volume.restrict P.region, V d y = V₁ d y + V₂ d y := fun d => by
    have hcomp : ∀ i : Fin P.dim, ∀ᵐ y ∂volume.restrict P.region,
        P.frame (V d y) i = P.frame (V₁ d y + V₂ d y) i := fun i =>
      weak_unique P.isOpen_region (hUV.2 d i) (hjet12.2 d i)
    filter_upwards [ae_all_iff.mpr hcomp] with y hy
    exact P.frame.injective (funext hy)
  filter_upwards [hform₁ U₁ V₁ hjet₁, hform₂ U₂ V₂ hjet₂,
    hU_eq 0, hU_eq 1, hU1 0, hU1 1, hV12 0, hV12 1] with y hf1 hf2 hUe0 hUe1 hU10 hU11 hV0 hV1
  intro v
  have hU_at : FloerColumns.atPoint (F := X) U y = FloerColumns.atPoint (F := X) U₁ y := by
    refine ContinuousLinearMap.ext fun w => ?_
    simp only [FloerColumns.atPoint, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smulRight_apply, hU10, hU11]
  have hU2_at : FloerColumns.atPoint (F := X) U₂ y = FloerColumns.atPoint (F := X) U₁ y := by
    refine ContinuousLinearMap.ext fun w => ?_
    simp only [FloerColumns.atPoint, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smulRight_apply, hUe0, hUe1]
  have hV_at : FloerColumns.atPoint (F := X) V y =
      FloerColumns.atPoint (F := X) V₁ y + FloerColumns.atPoint (F := X) V₂ y := by
    refine ContinuousLinearMap.ext fun w => ?_
    simp only [FloerColumns.atPoint, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smulRight_apply, hV0, hV1, smul_add]; abel
  have hvc : P.vCoord (fun y => ξ₁ y + ξ₂ y) y = P.vCoord ξ₁ y + P.vCoord ξ₂ y := by
    simp only [FloerPatch.vCoord, map_add]
  rw [hvc, hU_at, hV_at, principalValue_add_lin', ← hf1 v, ← hU2_at, ← hf2 v]
  simp only [ContinuousLinearMap.add_apply, map_add]

/-- A.e. uniqueness of the right-hand side `η` in `FloerWeakEquation C .trajectory ξ η`. -/
theorem floerWeakEquation_unique_ae' {X : FloerCylinderInput} (C : FloerConnectionData X)
    {ξ₁ ξ₂ : FloerAlong X} {η₁ η₂ : FloerForms X}
    (hξ : AEEqOnPlane ξ₁ ξ₂)
    (h1 : FloerWeakEquation C .trajectory ξ₁ η₁)
    (h2 : FloerWeakEquation C .trajectory ξ₂ η₂) :
    AEEqOnPlane η₁ η₂ := by
  letI := X.target.σ.manifold
  letI := X.target.σ.finite
  haveI : T2Space X.target.E := metric_t2' X.target.E
  let b := Module.finBasis ℝ X.target.E
  let dimE := Module.finrank ℝ X.target.E
  haveI : T2Space (Fin dimE → ℝ) := metric_t2' (Fin dimE → ℝ)
  let frE : X.target.E ≃L[ℝ] (Fin dimE → ℝ) := b.equivFun.toContinuousLinearEquiv
  have hloc : ∀ y₀ : PlaneCoord, ∃ r : ℝ, 0 < r ∧
      ∀ᵐ y ∂volume.restrict (Metric.ball y₀ r), η₁ y = η₂ y := by
    intro y₀
    let base : X.target.M := X.liftMap y₀
    have hopen : IsOpen (X.liftMap ⁻¹' (extChartAt X.target.I base).source) :=
      (isOpen_extChartAt_source base).preimage (Tube.outward_cont X.map true)
    have hmem : y₀ ∈ X.liftMap ⁻¹' (extChartAt X.target.I base).source := mem_extChartAt_source base
    obtain ⟨r₁, hr₁, hball⟩ := Metric.isOpen_iff.mp hopen y₀ hmem
    let r : ℝ := r₁ / 2
    have hr : 0 < r := by positivity
    let P : FloerPatch X :=
      { base := base
        dim := dimE
        frame := frE
        region := Metric.ball y₀ r
        isOpen_region := Metric.isOpen_ball
        isCompact_closure :=
          (isCompact_closedBall y₀ r).of_isClosed_subset isClosed_closure
            Metric.closure_ball_subset_closedBall
        inPatch := fun y hy => hball (Metric.mem_ball.mpr (lt_of_le_of_lt
          (Metric.mem_closedBall.mp (Metric.closure_ball_subset_closedBall hy)) (by dsimp [r]; linarith))) }
    obtain ⟨⟨U₁, V₁, hjet₁⟩, hform₁⟩ := h1 P
    obtain ⟨⟨U₂, V₂, hjet₂⟩, hform₂⟩ := h2 P
    have hξ_res : ∀ᵐ y ∂volume.restrict P.region, ξ₁ y = ξ₂ y := ae_restrict_of_ae hξ
    have hU_eq : ∀ d : Fin 2, ∀ᵐ y ∂volume.restrict P.region, U₁ d y = U₂ d y := fun d => by
      have hcomp : ∀ i : Fin P.dim, ∀ᵐ y ∂volume.restrict P.region,
          P.frame (U₁ d y) i = P.frame (U₂ d y) i := fun i =>
        weak_unique P.isOpen_region (hjet₁.1 d i) (hjet₂.1 d i)
      filter_upwards [ae_all_iff.mpr hcomp] with y hy
      exact P.frame.injective (funext hy)
    have hV_eq : ∀ d : Fin 2, ∀ᵐ y ∂volume.restrict P.region, V₁ d y = V₂ d y := fun d => by
      have hcomp : ∀ i : Fin P.dim, ∀ᵐ y ∂volume.restrict P.region,
          P.frame (V₁ d y) i = P.frame (V₂ d y) i := fun i => by
        have h1' : chartWeakDeriv P.region (planeDir d) (fun y => P.frame (P.vCoord ξ₂ y) i)
            (fun y => P.frame (V₁ d y) i) :=
          weakDeriv_congr_both' P.isOpen_region
            (by filter_upwards [hξ_res] with y hy; simp only [FloerPatch.vCoord, hy])
            EventuallyEq.rfl (hjet₁.2 d i)
        exact weak_unique P.isOpen_region h1' (hjet₂.2 d i)
      filter_upwards [ae_all_iff.mpr hcomp] with y hy
      exact P.frame.injective (funext hy)
    refine ⟨r, hr, ?_⟩
    filter_upwards [hform₁ U₁ V₁ hjet₁, hform₂ U₂ V₂ hjet₂, hξ_res,
      hU_eq 0, hU_eq 1, hV_eq 0, hV_eq 1, ae_restrict_mem Metric.isOpen_ball.measurableSet] with
      y hf1 hf2 hξy hU0 hU1 hV0 hV1 hy
    have hU_at : FloerColumns.atPoint (F := X) U₁ y = FloerColumns.atPoint (F := X) U₂ y := by
      refine ContinuousLinearMap.ext fun w => ?_
      simp only [FloerColumns.atPoint, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smulRight_apply, hU0, hU1]
    have hV_at : FloerColumns.atPoint (F := X) V₁ y = FloerColumns.atPoint (F := X) V₂ y := by
      refine ContinuousLinearMap.ext fun w => ?_
      simp only [FloerColumns.atPoint, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smulRight_apply, hV0, hV1]
    refine ContinuousLinearMap.ext fun v => ?_
    have hco : X.toCoords P.base (X.liftMap y) (η₁ y v) = X.toCoords P.base (X.liftMap y) (η₂ y v) := by
      rw [hf1 v, hf2 v, hU_at, hV_at]
      simp only [FloerPatch.vCoord, hξy]
    have hmem_src : X.liftMap y ∈ (chartAt X.target.B P.base).source := by
      have h1 : X.liftMap y ∈ (extChartAt X.target.I P.base).source :=
        P.inPatch (subset_closure hy)
      rw [extChartAt_source] at h1
      exact h1
    have hinv := congrArg (X.target.fromCoords P.base (X.liftMap y)) hco
    have h1l : X.target.fromCoords P.base (X.liftMap y) (X.toCoords P.base (X.liftMap y) (η₁ y v)) = η₁ y v :=
      fromCoords_toCoords X P.base hmem_src (η₁ y v)
    have h2l : X.target.fromCoords P.base (X.liftMap y) (X.toCoords P.base (X.liftMap y) (η₂ y v)) = η₂ y v :=
      fromCoords_toCoords X P.base hmem_src (η₂ y v)
    rwa [h1l, h2l] at hinv
  haveI : SecondCountableTopology PlaneCoord :=
    (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.isInducing.secondCountableTopology
  choose rad hrad_pos hrad_ae using hloc
  obtain ⟨S, hS_cnt, hS_cov⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun y : PlaneCoord => Metric.ball y (rad y)) (fun _ => Metric.isOpen_ball)
  have hcov_all : (Set.univ : Set PlaneCoord) ⊆ ⋃ y ∈ S, Metric.ball y (rad y) := by
    rw [hS_cov]
    intro y _; exact Set.mem_iUnion.mpr ⟨y, Metric.mem_ball_self (hrad_pos y)⟩
  have h1 : ∀ y₀ ∈ S, ∀ᵐ y : PlaneCoord, y ∈ Metric.ball y₀ (rad y₀) → η₁ y = η₂ y :=
    fun y₀ _ => (ae_restrict_iff' Metric.isOpen_ball.measurableSet).mp (hrad_ae y₀)
  filter_upwards [(ae_ball_iff hS_cnt).mpr h1] with y hy
  obtain ⟨y₀, hy₀S, hyb⟩ := Set.mem_iUnion₂.mp (hcov_all (mem_univ y))
  exact hy y₀ hy₀S hyb

end WeakEqHelpers

section TrigCommutator

variable {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}

/-- `commForm X ψ ξ y = deriv ψ (y 1) • commForm X id ξ y`. -/
theorem commForm_eq_deriv_smul_id (X : FloerCylinderInput) (ψ : ℝ → ℝ) (ξ : FloerAlong X)
    (y : PlaneCoord) :
    commForm X ψ ξ y = deriv ψ (y 1) • commForm X id ξ y := by
  ext v
  simp only [commForm, deriv_id'', deriv_id, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.smulRight_apply]
  rw [← smul_assoc, smul_eq_mul]
  congr 1
  ring

theorem deriv_trig_comp_absSmooth_zero (s : ℝ) :
    deriv (fun t => trig 0 (absSmooth t)) s = trig 1 (absSmooth s) * deriv absSmooth s := by
  have h1 : HasDerivAt absSmooth (deriv absSmooth s) s :=
    (contDiff_absSmooth.differentiable (by simp) s).hasDerivAt
  have h2 : HasDerivAt (trig 0) (trig 1 (absSmooth s)) (absSmooth s) := hasDerivAt_trig 0 (absSmooth s)
  exact (h2.comp s h1).deriv

theorem deriv_trig_comp_absSmooth_one (s : ℝ) :
    deriv (fun t => trig 1 (absSmooth t)) s = -(trig 0 (absSmooth s) * deriv absSmooth s) := by
  have h1 : HasDerivAt absSmooth (deriv absSmooth s) s :=
    (contDiff_absSmooth.differentiable (by simp) s).hasDerivAt
  have h2 : HasDerivAt (trig 1) (trig 2 (absSmooth s)) (absSmooth s) := hasDerivAt_trig 1 (absSmooth s)
  have hcomp : deriv (fun t => trig 1 (absSmooth t)) s = trig 2 (absSmooth s) * deriv absSmooth s :=
    (h2.comp s h1).deriv
  rw [hcomp, trig_two, trig_zero]
  ring

theorem deriv_absSmooth_pos_tail {s : ℝ} (hs : 2 < s) : deriv absSmooth s = 1 := by
  have hev : absSmooth =ᶠ[𝓝 s] id := by
    filter_upwards [isOpen_Ioi.mem_nhds hs] with t ht
    exact absSmooth_of_two_le (le_of_lt (show 2 < t from ht))
  rw [hev.deriv_eq, deriv_id]

theorem deriv_absSmooth_neg_tail {s : ℝ} (hs : s < -2) : deriv absSmooth s = -1 := by
  have hev : absSmooth =ᶠ[𝓝 s] fun t => -t := by
    filter_upwards [isOpen_Iio.mem_nhds hs] with t ht
    exact absSmooth_of_le_neg_two (le_of_lt (show t < -2 from ht))
  rw [hev.deriv_eq, deriv_neg'']

/-- Bundled trigonometric commutator family `K : unitInterval → (W →L[ℝ] Y)` on fixed Banach
models `(ms, mt)` over a fixed-map `FloerStage` curve pulled back by `srcTransport = id` and
`tgtTransport = σt τ`. -/
theorem exists_trigComm_family
    {R : ℕ} (γ : unitInterval → FloerStage T p q k δ R)
    {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (ms : FloerSourceModel (γ 0).includeData.1 W) (mt : FloerTargetModel (γ 0).includeData.1 Y)
    (D : unitInterval → (W →L[ℝ] Y)) (hD_cont : Continuous D)
    (Wτ Yτ : unitInterval → Type)
    [∀ τ, NormedAddCommGroup (Wτ τ)] [∀ τ, NormedSpace ℝ (Wτ τ)]
    [∀ τ, NormedAddCommGroup (Yτ τ)] [∀ τ, NormedSpace ℝ (Yτ τ)]
    (msτ : ∀ τ, FloerSourceModel (γ τ).includeData.1 (Wτ τ))
    (mtτ : ∀ τ, FloerTargetModel (γ τ).includeData.1 (Yτ τ))
    (Dτ : ∀ τ, Wτ τ →L[ℝ] Yτ τ)
    (hmodτ : ∀ τ, IsFloerLinearizationOn (msτ τ) (mtτ τ) (Dτ τ))
    (Φτ : ∀ τ, W ≃L[ℝ] Wτ τ) (Ψτ : ∀ τ, Y ≃L[ℝ] Yτ τ)
    (σt : ∀ τ, PlaneCoord → (T.E ≃L[ℝ] T.E))
    (hD_eq : ∀ τ, D τ = ((Ψτ τ).symm : Yτ τ →L[ℝ] Y).comp ((Dτ τ).comp (Φτ τ : W →L[ℝ] Wτ τ)))
    (hΦ_rep : ∀ τ w ξ, ms.rel w ξ → (msτ τ).rel (Φτ τ w) ξ)
    (hΨ_rep : ∀ τ u η, mt.rel u η → (mtτ τ).rel (Ψτ τ u) (floerTransportForm (σt τ) η)) :
    ∃ K : unitInterval → (W →L[ℝ] Y),
      Continuous K ∧
      (∃ C_K : ℝ, 0 ≤ C_K ∧ ∀ τ, ‖K τ‖ ≤ C_K) ∧
      ∀ (τ : unitInterval) (w : W) (ξ : FloerAlong (γ τ).includeData.1.raw), ms.rel w ξ →
        mt.rel (K τ w) (fun y =>
          deriv absSmooth (y 1) •
            ((σt τ y).symm.toContinuousLinearMap.comp
              (commForm (γ τ).includeData.1.raw id ξ y))) := by
  obtain ⟨M₀, hM₀⟩ := source_trig_clm 0 ms
  obtain ⟨M₁, hM₁⟩ := source_trig_clm 1 ms
  obtain ⟨N₀, hN₀⟩ := target_trig_clm 0 mt
  obtain ⟨N₁, hN₁⟩ := target_trig_clm 1 mt
  let K : unitInterval → (W →L[ℝ] Y) := fun τ =>
    N₁.comp ((D τ).comp M₀) - N₀.comp ((D τ).comp M₁)
  have hK_cont : Continuous K :=
    (continuous_const.clm_comp (hD_cont.clm_comp continuous_const)).sub
      (continuous_const.clm_comp (hD_cont.clm_comp continuous_const))
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hK_cont.continuousOn
  refine ⟨K, hK_cont, ⟨max C 0, le_max_right _ _, fun τ => (hC τ (mem_univ _)).trans (le_max_left _ _)⟩,
    fun τ w ξ hξ => ?_⟩
  have hξ_rel : (msτ τ).rel (Φτ τ w) ξ := hΦ_rep τ w ξ hξ
  have hξ0_rel : (msτ τ).rel (Φτ τ (M₀ w)) (mulTrigAlong 0 ξ) :=
    hΦ_rep τ (M₀ w) (mulTrigAlong 0 ξ) (hM₀ w ξ hξ)
  have hξ1_rel : (msτ τ).rel (Φτ τ (M₁ w)) (mulTrigAlong 1 ξ) :=
    hΦ_rep τ (M₁ w) (mulTrigAlong 1 ξ) (hM₁ w ξ hξ)
  obtain ⟨η, hη⟩ := mt.isRealization.exists_rep (D τ w)
  obtain ⟨η₀, hη₀⟩ := mt.isRealization.exists_rep (D τ (M₀ w))
  obtain ⟨η₁, hη₁⟩ := mt.isRealization.exists_rep (D τ (M₁ w))
  have hΨD : ∀ u : W, Ψτ τ (D τ u) = Dτ τ (Φτ τ u) := fun u => by
    rw [hD_eq τ]
    exact (Ψτ τ).apply_symm_apply (Dτ τ (Φτ τ u))
  have hη_τ : (mtτ τ).rel (Dτ τ (Φτ τ w)) (floerTransportForm (σt τ) η) := by
    rw [← hΨD w]; exact hΨ_rep τ (D τ w) η hη
  have hη₀_τ : (mtτ τ).rel (Dτ τ (Φτ τ (M₀ w))) (floerTransportForm (σt τ) η₀) := by
    rw [← hΨD (M₀ w)]; exact hΨ_rep τ (D τ (M₀ w)) η₀ hη₀
  have hη₁_τ : (mtτ τ).rel (Dτ τ (Φτ τ (M₁ w))) (floerTransportForm (σt τ) η₁) := by
    rw [← hΨD (M₁ w)]; exact hΨ_rep τ (D τ (M₁ w)) η₁ hη₁
  obtain ⟨Cconn⟩ := (hmodτ τ).1
  have hweq : FloerWeakEquation Cconn .trajectory ξ (floerTransportForm (σt τ) η) :=
    ((hmodτ τ).2 Cconn (Φτ τ w) ξ hξ_rel _ ((mtτ τ).isRealization.rep_mem _ _ hη_τ)).mp hη_τ
  have hweq₀ : FloerWeakEquation Cconn .trajectory (mulTrigAlong 0 ξ)
      (floerTransportForm (σt τ) η₀) :=
    ((hmodτ τ).2 Cconn (Φτ τ (M₀ w)) _ hξ0_rel _ ((mtτ τ).isRealization.rep_mem _ _ hη₀_τ)).mp hη₀_τ
  have hweq₁ : FloerWeakEquation Cconn .trajectory (mulTrigAlong 1 ξ)
      (floerTransportForm (σt τ) η₁) :=
    ((hmodτ τ).2 Cconn (Φτ τ (M₁ w)) _ hξ1_rel _ ((mtτ τ).isRealization.rep_mem _ _ hη₁_τ)).mp hη₁_τ
  have hξ_loc : (γ τ).includeData.1.raw.IsLocalSobolev (γ τ).includeData.1.raw.k ξ :=
    ((msτ τ).isRealization.rep_mem _ _ hξ_rel).2.1
  have hcd₀ : ContDiff ℝ ∞ (fun s : ℝ => trig 0 (absSmooth s)) :=
    (contDiff_trig 0).comp contDiff_absSmooth
  have hcd₁ : ContDiff ℝ ∞ (fun s : ℝ => trig 1 (absSmooth s)) :=
    (contDiff_trig 1).comp contDiff_absSmooth
  have hsub0 : ∀ y : PlaneCoord, y - !₂[0, (0 : ℝ)] = y := fun y => by
    ext i; fin_cases i <;> simp
  have hweq₀' : FloerWeakEquation Cconn .trajectory (mulTrigAlong 0 ξ)
      (fun y => trigWeight 0 y • floerTransportForm (σt τ) η y +
        commForm (γ τ).includeData.1.raw (fun s => trig 0 (absSmooth s)) ξ y) := by
    have h := floerWeakEquation_shiftCutoff (x_a := (γ τ).includeData.1)
      (x_b := (γ τ).includeData.1) rfl Cconn Cconn 0
      hcd₀ isOpen_univ (subset_univ _)
      (fun s _ => ⟨by simp, by simp, fun t => by simp⟩)
      hξ_loc le_rfl hweq
    simpa only [hsub0, mulTrigAlong, trigWeight] using h
  have hweq₁' : FloerWeakEquation Cconn .trajectory (mulTrigAlong 1 ξ)
      (fun y => trigWeight 1 y • floerTransportForm (σt τ) η y +
        commForm (γ τ).includeData.1.raw (fun s => trig 1 (absSmooth s)) ξ y) := by
    have h := floerWeakEquation_shiftCutoff (x_a := (γ τ).includeData.1)
      (x_b := (γ τ).includeData.1) rfl Cconn Cconn 0
      hcd₁ isOpen_univ (subset_univ _)
      (fun s _ => ⟨by simp, by simp, fun t => by simp⟩)
      hξ_loc le_rfl hweq
    simpa only [hsub0, mulTrigAlong, trigWeight] using h
  have hae₀ : ∀ᵐ y : PlaneCoord, floerTransportForm (σt τ) η₀ y =
      trigWeight 0 y • floerTransportForm (σt τ) η y +
        commForm (γ τ).includeData.1.raw (fun s => trig 0 (absSmooth s)) ξ y :=
    floerWeakEquation_unique_ae' Cconn EventuallyEq.rfl hweq₀ hweq₀'
  have hae₁ : ∀ᵐ y : PlaneCoord, floerTransportForm (σt τ) η₁ y =
      trigWeight 1 y • floerTransportForm (σt τ) η y +
        commForm (γ τ).includeData.1.raw (fun s => trig 1 (absSmooth s)) ξ y :=
    floerWeakEquation_unique_ae' Cconn EventuallyEq.rfl hweq₁ hweq₁'
  have hK_rep : mt.rel (K τ w) (fun y => mulTrigForms 1 η₀ y - mulTrigForms 0 η₁ y) := by
    have h1 := hN₁ (D τ (M₀ w)) η₀ hη₀
    have h2 := hN₀ (D τ (M₁ w)) η₁ hη₁
    have h2neg := mt.isRealization.rel_smul (-1 : ℝ) _ _ h2
    have hsum := mt.isRealization.rel_add _ _ _ _ h1 h2neg
    have hLHS : N₁ (D τ (M₀ w)) + (-1 : ℝ) • N₀ (D τ (M₁ w)) = K τ w := by
      simp only [K, ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.neg_apply, ContinuousLinearMap.comp_apply,
        neg_one_smul, sub_eq_add_neg]
    have hRHS : mulTrigForms 1 η₀ + (-1 : ℝ) • mulTrigForms 0 η₁ =
        fun y => mulTrigForms 1 η₀ y - mulTrigForms 0 η₁ y := by
      funext y; simp [sub_eq_add_neg]
    rwa [hLHS, hRHS] at hsum
  refine targetModel_rel_of_ae mt hK_rep ?_
  filter_upwards [hae₀, hae₁] with y hy₀ hy₁
  let η_y : PlaneCoord →L[ℝ] T.E := η y
  let η0_y : PlaneCoord →L[ℝ] T.E := η₀ y
  let η1_y : PlaneCoord →L[ℝ] T.E := η₁ y
  let c0 : PlaneCoord →L[ℝ] T.E :=
    commForm (γ τ).includeData.1.raw (fun s => trig 0 (absSmooth s)) ξ y
  let c1 : PlaneCoord →L[ℝ] T.E :=
    commForm (γ τ).includeData.1.raw (fun s => trig 1 (absSmooth s)) ξ y
  let c_id : PlaneCoord →L[ℝ] T.E := commForm (γ τ).includeData.1.raw id ξ y
  have h0_eq : η0_y = trigWeight 0 y • η_y + (σt τ y).symm.toContinuousLinearMap.comp c0 := by
    ext v
    have hcv := congrArg (fun M : PlaneCoord →L[ℝ] T.E => (σt τ y).symm (M v)) hy₀
    change (σt τ y).symm ((σt τ y) (η0_y v)) =
      (σt τ y).symm (trigWeight 0 y • (σt τ y) (η_y v) + c0 v) at hcv
    rw [ContinuousLinearEquiv.symm_apply_apply, map_add, _root_.map_smul,
      ContinuousLinearEquiv.symm_apply_apply] at hcv
    exact hcv
  have h1_eq : η1_y = trigWeight 1 y • η_y + (σt τ y).symm.toContinuousLinearMap.comp c1 := by
    ext v
    have hcv := congrArg (fun M : PlaneCoord →L[ℝ] T.E => (σt τ y).symm (M v)) hy₁
    change (σt τ y).symm ((σt τ y) (η1_y v)) =
      (σt τ y).symm (trigWeight 1 y • (σt τ y) (η_y v) + c1 v) at hcv
    rw [ContinuousLinearEquiv.symm_apply_apply, map_add, _root_.map_smul,
      ContinuousLinearEquiv.symm_apply_apply] at hcv
    exact hcv
  have hc0 : c0 = (trigWeight 1 y * deriv absSmooth (y 1)) • c_id := by
    dsimp only [c0, c_id]
    rw [commForm_eq_deriv_smul_id, deriv_trig_comp_absSmooth_zero]; rfl
  have hc1 : c1 = (-(trigWeight 0 y * deriv absSmooth (y 1))) • c_id := by
    dsimp only [c1, c_id]
    rw [commForm_eq_deriv_smul_id, deriv_trig_comp_absSmooth_one]; rfl
  have htrig_sq : trigWeight 1 y * trigWeight 1 y + trigWeight 0 y * trigWeight 0 y = 1 := by
    simp only [trigWeight, trig_zero, trig_one]
    have h := Real.cos_sq_add_sin_sq (absSmooth (y 1))
    linarith [sq (Real.cos (absSmooth (y 1))), sq (Real.sin (absSmooth (y 1)))]
  ext v
  let e_η : T.E := η_y v
  let e_c : T.E := (σt τ y).symm (c_id v)
  have h0v : η0_y v = trigWeight 0 y • e_η + (trigWeight 1 y * deriv absSmooth (y 1)) • e_c := by
    have := congrArg (fun M : PlaneCoord →L[ℝ] T.E => M v) h0_eq
    rw [hc0] at this
    simpa only [e_η, e_c, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, _root_.map_smul] using this
  have h1v : η1_y v = trigWeight 1 y • e_η + (-(trigWeight 0 y * deriv absSmooth (y 1))) • e_c := by
    have := congrArg (fun M : PlaneCoord →L[ℝ] T.E => M v) h1_eq
    rw [hc1] at this
    simpa only [e_η, e_c, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, _root_.map_smul] using this
  have hgoal :
      trigWeight 1 y • η0_y v - trigWeight 0 y • η1_y v =
        (trigWeight 1 y * trigWeight 0 y - trigWeight 0 y * trigWeight 1 y) • e_η +
        ((trigWeight 1 y * trigWeight 1 y + trigWeight 0 y * trigWeight 0 y) *
          deriv absSmooth (y 1)) • e_c := by
    rw [h0v, h1v]
    module
  change trigWeight 1 y • η0_y v - trigWeight 0 y • η1_y v = deriv absSmooth (y 1) • e_c
  rw [hgoal, htrig_sq, one_mul]
  have h0 : trigWeight 1 y * trigWeight 0 y - trigWeight 0 y * trigWeight 1 y = 0 := by ring
  rw [h0, zero_smul, zero_add]

end TrigCommutator

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers.Local

end
