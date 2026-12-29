import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3.Carries
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear.ShiftComm
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.WeightLower.TrigMul
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Homotopy.LocalTransport

/-! # Pathwise trivializations on a fixed support band -/

noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 100000
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.WeightLower
open Set Filter Topology
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Index
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Existence.Weight
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence
open scoped Manifold ContDiff

open MeasureTheory Filter Topology Set Metric
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection
  (fromCoords_toCoords)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear

/-! Uniqueness for exactly the same input. In contrast with the more general result
in TripleGluingAnalytic, the same pair of weak jets suffices. -/
theorem floerWeakEquation_unique_ae {X : FloerCylinderInput} (C : FloerConnectionData X)
    {dimE : ℕ} (frE : X.target.E ≃L[ℝ] (Fin dimE → ℝ))
    {ξ : FloerAlong X} {η₁ η₂ : FloerForms X}
    (h1 : FloerWeakEquation C .trajectory ξ η₁)
    (h2 : FloerWeakEquation C .trajectory ξ η₂) :
    AEEqOnPlane η₁ η₂ := by
  letI := X.target.σ.manifold
  letI := X.target.σ.finite
  have hloc : ∀ y₀ : PlaneCoord, ∃ r : ℝ, 0 < r ∧
      ∀ᵐ y ∂volume.restrict (ball y₀ r), η₁ y = η₂ y := by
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
        region := ball y₀ r
        isOpen_region := isOpen_ball
        isCompact_closure :=
          (isCompact_closedBall y₀ r).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall
        inPatch := fun y hy => by
          have hcl : y ∈ closedBall y₀ r := closure_ball_subset_closedBall hy
          exact hball (mem_ball.mpr (lt_of_le_of_lt (mem_closedBall.mp hcl) (by dsimp only [r]; linarith))) }
    obtain ⟨⟨U₁, V₁, hjet₁⟩, hform₁⟩ := h1 P
    have hform₂ := (h2 P).2
    refine ⟨r,hr,?_⟩
    filter_upwards [hform₁ U₁ V₁ hjet₁, hform₂ U₁ V₁ hjet₁,
      ae_restrict_mem isOpen_ball.measurableSet] with y hf1 hf2 hyB
    refine ContinuousLinearMap.ext fun v => ?_
    have htc : X.toCoords P.base (X.liftMap y) (η₁ y v) =
        X.toCoords P.base (X.liftMap y) (η₂ y v) := by
      rw [hf1 v, hf2 v]
    have hsrc : X.liftMap y ∈ (chartAt X.target.B P.base).source := by
      simpa only [FloerCylinderInput.localChart, extChartAt_source] using P.inPatch (subset_closure hyB)
    calc η₁ y v
        = X.fromCoords P.base (X.localMap P.base (floerTS y))
            (X.toCoords P.base (X.liftMap y) (η₁ y v)) :=
          (fromCoords_toCoords X P.base hsrc (η₁ y v)).symm
      _ = X.fromCoords P.base (X.localMap P.base (floerTS y))
            (X.toCoords P.base (X.liftMap y) (η₂ y v)) :=
          congrArg (X.fromCoords P.base (X.localMap P.base (floerTS y))) htc
      _ = η₂ y v := fromCoords_toCoords X P.base hsrc (η₂ y v)
  choose rad hrad hball_ae using hloc
  have hcov : (Set.univ : Set PlaneCoord) ⊆ ⋃ y₀ : PlaneCoord, ball y₀ (rad y₀) := fun y _ =>
    Set.mem_iUnion.mpr ⟨y, mem_ball_self (hrad y)⟩
  haveI : SecondCountableTopology PlaneCoord :=
    (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.isInducing.secondCountableTopology
  obtain ⟨s, hs_cnt, hscov⟩ :=
    TopologicalSpace.isOpen_iUnion_countable (fun y₀ => ball y₀ (rad y₀)) (fun _ => isOpen_ball)
  have h1 : ∀ y₀ ∈ s, ∀ᵐ y : PlaneCoord, y ∈ ball y₀ (rad y₀) → η₁ y = η₂ y :=
    fun y₀ _ => (ae_restrict_iff' isOpen_ball.measurableSet).mp (hball_ae y₀)
  filter_upwards [(ae_ball_iff hs_cnt).mpr h1] with y hy
  have hyU : y ∈ ⋃ y₀ ∈ s, ball y₀ (rad y₀) := (hcov.trans hscov.symm.subset) (Set.mem_univ y)
  obtain ⟨y₀, hy₀s, hyb⟩ := Set.mem_iUnion₂.mp hyU
  exact hy y₀ hy₀s hyb

private def collarComm {W Y : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (M0W M1W : W →L[ℝ] W) (M0Y M1Y : Y →L[ℝ] Y) (P : W →L[ℝ] Y) : W →L[ℝ] Y :=
  M1Y.comp (P.comp M0W - M0Y.comp P) - M0Y.comp (P.comp M1W - M1Y.comp P)

private theorem continuous_collarComm {X : Type*} {W Y : Type} [TopologicalSpace X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (M0W M1W : W →L[ℝ] W) (M0Y M1Y : Y →L[ℝ] Y) {P : X → (W →L[ℝ] Y)} (hP : Continuous P) :
    Continuous (fun x => collarComm M0W M1W M0Y M1Y (P x)) := by
  unfold collarComm
  have hL : ∀ (A : Y →L[ℝ] Y) (f : X → (W →L[ℝ] Y)), Continuous f →
      Continuous (fun x => A.comp (f x)) := by
    intro A f hf
    have hcont : Continuous (fun B : W →L[ℝ] Y => A.comp B) := by
      refine Metric.continuous_iff.2 fun B₀ ε hε => ?_
      have hA : 0 < ‖A‖ + 1 := by linarith [norm_nonneg A]
      refine ⟨ε / (‖A‖ + 1), div_pos hε hA, fun B hB => ?_⟩
      rw [dist_eq_norm, ← ContinuousLinearMap.comp_sub]
      rw [dist_eq_norm] at hB
      calc ‖A.comp (B - B₀)‖
          ≤ ‖A‖ * ‖B - B₀‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (‖A‖ + 1) * ‖B - B₀‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ < (‖A‖ + 1) * (ε / (‖A‖ + 1)) := mul_lt_mul_of_pos_left hB hA
        _ = ε := mul_div_cancel₀ ε hA.ne'
    exact hcont.comp hf
  have hR : ∀ (B : W →L[ℝ] W), Continuous (fun x => (P x).comp B) := by
    intro B
    have hcont : Continuous (fun A : W →L[ℝ] Y => A.comp B) := by
      refine Metric.continuous_iff.2 fun A₀ ε hε => ?_
      have hB : 0 < ‖B‖ + 1 := by linarith [norm_nonneg B]
      refine ⟨ε / (‖B‖ + 1), div_pos hε hB, fun A hA => ?_⟩
      rw [dist_eq_norm, ← ContinuousLinearMap.sub_comp]
      rw [dist_eq_norm] at hA
      calc ‖(A - A₀).comp B‖
          ≤ ‖A - A₀‖ * ‖B‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖A - A₀‖ * (‖B‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
        _ < (ε / (‖B‖ + 1)) * (‖B‖ + 1) := mul_lt_mul_of_pos_right hA hB
        _ = ε := div_mul_cancel₀ ε hB.ne'
    exact hcont.comp hP
  exact (hL M1Y _ ((hR M0W).sub (hL M0Y P hP))).sub (hL M0Y _ ((hR M1W).sub (hL M1Y P hP)))

private theorem comm_trig {x : FloerOperatorDatum} (C : FloerConnectionData x.raw)
    {d : ℕ} (e : x.raw.target.E ≃L[ℝ] (Fin d → ℝ))
    {ξ : FloerAlong x.raw} {η τ : FloerForms x.raw} (n : ℕ)
    (hξ : x.raw.IsLocalSobolev x.raw.k ξ) (h : FloerWeakEquation C .trajectory ξ η)
    (hτ : FloerWeakEquation C .trajectory (mulTrigAlong n ξ) τ) :
    ∀ᵐ y ∂volume, τ y - trigWeight n y • η y =
      trigWeight (n + 1) y • commForm x.raw absSmooth ξ y := by
  let ψ := trig n ∘ absSmooth
  have hw := floerWeakEquation_shiftCutoff (x_a := x) (x_b := x) rfl C C 0
    (ψ := ψ) ((contDiff_trig n).comp contDiff_absSmooth) isOpen_univ (subset_univ _)
    (fun s _ => by rw [sub_zero]; exact ⟨HEq.rfl, HEq.rfl, fun _ => HEq.rfl⟩) hξ le_rfl h
  have hz : (!₂[0, (0 : ℝ)] : PlaneCoord) = 0 := by ext i; fin_cases i <;> simp
  simp only [hz, sub_zero] at hw
  filter_upwards [floerWeakEquation_unique_ae C e hτ hw] with y hy
  have hd : deriv ψ (y 1) = trigWeight (n+1) y * deriv absSmooth (y 1) :=
    ((hasDerivAt_trig n (absSmooth (y 1))).comp (y 1)
      (contDiff_absSmooth.differentiable (by simp) (y 1)).hasDerivAt).deriv
  change τ y = trigWeight n y • η y + commForm x.raw ψ ξ y at hy
  rw [hy, add_sub_cancel_left]
  simp only [commForm, hd, smul_smul, mul_div_assoc]

variable {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
  (D : FloerModelledDatum T p q k δ)
  {R : ℕ} (X : unitInterval → FloerStage T p q k δ R)
  (σ : unitInterval → PlaneCoord → (T.E ≃L[ℝ] T.E))

def push (σ : PlaneCoord → (T.E ≃L[ℝ] T.E)) (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E)) :
    PlaneCoord → (PlaneCoord →L[ℝ] T.E) :=
  fun y => (σ y).toContinuousLinearMap.comp (η y)

/-- Realization of the physical operator family on fixed spaces. -/
def RealizesOp (A : unitInterval → (D.W →L[ℝ] D.Y)) : Prop :=
  ∀ s, ∃ C : FloerConnectionData (X s).includeData.1.raw,
    ∀ w ξ η, D.src.rel w ξ → D.tgt.rel (A s w) η →
      (X s).includeData.1.raw.IsLocalSobolev k ξ ∧
      FloerWeakEquation C .trajectory ξ (push (σ s) η)

theorem exists_comm
    (A : unitInterval → (D.W →L[ℝ] D.Y)) (hc : Continuous A) (h : RealizesOp D X σ A) :
    ∃ K : unitInterval → (D.W →L[ℝ] D.Y), Continuous K ∧
      ∀ s w ξ η, D.src.rel w ξ → D.tgt.rel (K s w) η →
        AEEqOnPlane (push (σ s) η) (commForm (X s).includeData.1.raw absSmooth ξ) := by
  haveI := D.completeW
  haveI := D.completeY
  obtain ⟨U,hU⟩ := source_trig_clm 0 D.src
  obtain ⟨V,hV⟩ := source_trig_clm 1 D.src
  obtain ⟨M,hM⟩ := target_trig_clm 0 D.tgt
  obtain ⟨N,hN⟩ := target_trig_clm 1 D.tgt
  let K s := collarComm U V M N (A s)
  refine ⟨K, continuous_collarComm U V M N hc, ?_⟩
  intro s w ξ η hξ hη
  obtain ⟨C,hC⟩ := h s
  obtain ⟨θ,hθ⟩ := D.tgt.isRealization.exists_rep (A s w)
  obtain ⟨θ₀,hθ₀⟩ := D.tgt.isRealization.exists_rep (A s (U w))
  obtain ⟨θ₁,hθ₁⟩ := D.tgt.isRealization.exists_rep (A s (V w))
  have h0 := hN _ _ (FloerOperatorBound.target_sub D.tgt hθ₀ (hM _ _ hθ))
  have h1 := hM _ _ (FloerOperatorBound.target_sub D.tgt hθ₁ (hN _ _ hθ))
  have h2 := FloerOperatorBound.target_sub D.tgt h0 h1
  obtain ⟨hmem,hw⟩ := hC w ξ θ hξ hθ
  let e := ((D.src.choice.tube true).frame (0 : FloerTime)).symm
  have he₀ := comm_trig (x := (X s).includeData.1) C e 0 hmem hw
    (hC _ _ θ₀ (hU _ _ hξ) hθ₀).2
  have he₁ := comm_trig (x := (X s).includeData.1) C e 1 hmem hw
    (hC _ _ θ₁ (hV _ _ hξ) hθ₁).2
  filter_upwards [targetModel_rel_ae_eq D.tgt hη h2, he₀, he₁] with y hy h0y h1y
  calc
    push (σ s) η y =
        trigWeight 1 y • (push (σ s) θ₀ y - trigWeight 0 y • push (σ s) θ y) -
        trigWeight 0 y • (push (σ s) θ₁ y - trigWeight 1 y • push (σ s) θ y) := by
      change η y =
        trigWeight 1 y • (θ₀ y - trigWeight 0 y • θ y) -
        trigWeight 0 y • (θ₁ y - trigWeight 1 y • θ y) at hy
      have e : ∀ (α β θ : PlaneCoord →L[ℝ] T.E) (L : T.E →L[ℝ] T.E) (a b : ℝ),
          L.comp (a • (α - b • θ) - b • (β - a • θ)) =
            a • (L.comp α - b • L.comp θ) - b • (L.comp β - a • L.comp θ) := by
        intro α β θ L a b
        ext v
        simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.sub_apply,
          ContinuousLinearMap.smul_apply,_root_.map_sub,_root_.map_smul]
      unfold push
      rw [hy]
      exact e (θ₀ y) (θ₁ y) (θ y) (σ s y).toContinuousLinearMap (trigWeight 1 y) (trigWeight 0 y)
    _ = _ := by
      rw [h0y,h1y,show (0:ℕ)+1=1 from rfl,show (1:ℕ)+1=2 from rfl,trigWeight_two,
        smul_smul,smul_smul,← sub_smul]
      rw [show trigWeight 1 y * trigWeight 1 y - trigWeight 0 y * -trigWeight 0 y = 1 by
        nlinarith [trigWeight_sq_add y],one_smul]

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3
end

noncomputable section
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 100000
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3

open Set Filter Topology MeasureTheory
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.SameStage
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence
open scoped Manifold

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap

attribute [local instance] FloerDataFamily.normedWs FloerDataFamily.spaceWs
  FloerDataFamily.normedYs FloerDataFamily.spaceYs
variable {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
  {m n : FloerModelledDatum T p q k δ} {t : FloerTransport m n}

open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Index

open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Homotopy

def pull (σ : unitInterval → PlaneCoord → (T.E ≃L[ℝ] T.E)) (η : unitInterval → Form T) :
    unitInterval → Form T :=
  fun s y => (σ s y).symm.toContinuousLinearMap.comp (η s y)

theorem pull_supported (σ : unitInterval → PlaneCoord → (T.E ≃L[ℝ] T.E))
    {R : ℝ} {η : unitInterval → Form T} (hs : Supported R η) : Supported R (pull σ η) := by
  intro s y hy
  simp only [pull, hs s y hy, ContinuousLinearMap.comp_zero]

variable (F : FloerDataFamily m n t.W t.Y t.entry t.exit t.entry' t.exit' (fun s => (t.path s).1))

def frameAt (T : FloerTarget) (P Q : AlmostComplexStructure T.I T.M) (x : T.M) :
    T.E →L[ℝ] T.E :=
  let J₀ : T.E →L[ℝ] T.E := P.endo x
  let J : T.E →L[ℝ] T.E := Q.endo x
  (1/2 : ℝ) • (ContinuousLinearMap.id ℝ T.E - J.comp J₀)

def standardMatrix (a s : unitInterval) (y : PlaneCoord) : T.E →L[ℝ] T.E :=
  frameAt T ((F.stage a).path.J (y 1)) ((F.stage s).path.J (y 1))
    (floerPoint (F.stage a).map y)

private theorem path_comp (s : unitInterval) (w : t.W) :
    F.Ψ s ((t.path s).val w) = F.op s (F.Φ s w) := by
  have hp := congrArg (fun L : t.W →L[ℝ] t.Y => L w) (F.path_eq s)
  change (t.path s).val w = (F.Ψ s).symm (F.op s (F.Φ s w)) at hp
  rw [hp, (F.Ψ s).apply_symm_apply]

def HasOperators (γ : unitInterval → unitInterval)
    {d : ℝ} (D : FloerModelledDatum T p q k d)
    (σ : unitInterval → PlaneCoord → (T.E ≃L[ℝ] T.E)) : Prop :=
  ∃ (R : ℕ) (X : unitInterval → FloerStage T p q k d R)
    (A : unitInterval → (D.W →L[ℝ] D.Y)),
    (∀ s, (X s).path = (F.stage (γ s)).path) ∧
    (∀ s, (X s).map = (F.stage (γ s)).map) ∧
    Continuous A ∧ RealizesOp D X σ A

def HasView (δ₀ : ℝ) (γ : unitInterval → unitInterval) : Prop :=
  ∃ (d : ℝ) (D : FloerModelledDatum T p q k d)
    (σ : unitInterval → PlaneCoord → (T.E ≃L[ℝ] T.E)),
    d = δ₀ ∧ D.stage.path = (F.stage (γ 0)).path ∧ D.stage.map = (F.stage (γ 0)).map ∧
    (∀ s y, (σ s y).toContinuousLinearMap = standardMatrix F (γ 0) (γ s) y) ∧
    HasOperators F γ D σ ∧
    (∀ R η, Supported R η → (Carries F γ η ↔ FixedCarries D (pull σ η)))

private def restage (a s : unitInterval) (h : F.weight s = F.weight a) :
    FloerStage T p q k (F.weight a) F.R :=
  { path := (F.stage s).path
    small := (F.stage s).path.shrink (F.stage s).small (F.stage a).small.2.1 h.ge
    map := (F.stage s).map
    weighted := weighted_shrink (F.stage s).weighted h.ge
    left := (F.stage s).left
    right := (F.stage s).right }

theorem constant_view (hw : ∀ s, F.weight s = δ) (hmin : F.minWeight = δ)
    (hc : ∀ s u, (F.stage s).map = (F.stage u).map) (a : unitInterval) :
    ∃ U ∈ 𝓝 a, ∀ γ : unitInterval → unitInterval, Continuous γ → γ 0 = a →
      γ 1 = γ 0 → (∀ s, γ s ∈ U) → HasView F δ γ := by
  let f := fun s => restage F a s ((hw s).trans (hw a).symm)
  letI : TopologicalSpace (FloerStage T p q k (F.weight a) F.R) :=
    FloerStage.standard T p q k (F.weight a) F.R
  letI : TopologicalSpace (FloerParameterFiber T p q k (F.weight a)) :=
    FloerOperatorTopology T p q k (F.weight a)
  have hf : Continuous f := by
    apply continuous_induced_rng.mpr
    have h := F.continuous_data
    rw [hmin.trans (hw a).symm] at h
    exact h
  let D₀ := datum t F a
  obtain ⟨V,hV,ha,⟨g⟩⟩ := Trivialization.proved T p q k (F.weight a) D₀.stage.includeData
  have hfa : (f a).includeData = D₀.stage.includeData :=
    includeData_eq_of_path_map _ _ rfl rfl
  have hop : IsOpen ((fun s => (f s).includeData) ⁻¹' V) :=
    hV.preimage (FloerStage.continuous_includeData.comp hf)
  refine ⟨_, hop.mem_nhds (show (f a).includeData ∈ V from hfa.symm ▸ ha), ?_⟩
  intro γ hγ h0 he hVγ
  subst a
  let td := mkTrivOpData D₀.stage V hV ha g
  let vm := mkVertexInTriv td D₀ ha
  let ψ : unitInterval → FloerStage T p q k (F.weight (γ 0)) F.R := fun s => f (γ s)
  have hψ : Continuous ψ := hf.comp hγ
  have hv : ∀ s, (ψ s).includeData ∈ V := hVγ
  have hp1 : (ψ 1).path = D₀.stage.path := by
    change (F.stage (γ 1)).path = (F.stage (γ 0)).path
    rw [he]
  have hm1 : (ψ 1).map = D₀.stage.map := hc (γ 1) (γ 0)
  let ρ := localEdgeTransport td vm vm ψ hψ hv rfl rfl hp1 hm1
  let H : FloerDataFamily D₀ D₀ ρ.W ρ.Y ρ.entry ρ.exit ρ.entry' ρ.exit' (fun s => (ρ.path s).1) :=
    localEdgeFamily td vm vm ψ hψ hv rfl rfl hp1 hm1
  let τ := loopTransport F γ hγ he
  let K : FloerDataFamily D₀ D₀ τ.W τ.Y τ.entry τ.exit τ.entry' τ.exit' (fun s => (τ.path s).1) :=
    loopFamily F γ hγ he
  have hK : ∀ s, K.weight s = F.weight (γ 0) := fun s => (hw (γ s)).trans (hw (γ 0)).symm
  have hH : ∀ s, H.weight s = F.weight (γ 0) := fun _ => rfl
  obtain ⟨_,_,A,hA,hfr⟩ := FloerDerivative.onModels D₀.stage.includeData.1 g.W g.Y
    g.toTrivialization.srcRef g.toTrivialization.tgtRef
  let D : FloerModelledDatum T p q k (F.weight (γ 0)) :=
    { R := F.R
      stage := D₀.stage
      W := g.W
      Y := g.Y
      completeW := g.completeW
      completeY := g.completeY
      src := g.toTrivialization.srcRef
      tgt := g.toTrivialization.tgtRef
      op := A
      models := hA
      fredholm := hfr }
  let β : unitInterval → V := fun s => ⟨(ψ s).includeData,hv s⟩
  let σ : unitInterval → PlaneCoord → (T.E ≃L[ℝ] T.E) :=
    fun s y => g.toTrivialization.tgtTransport (β s) y
  refine ⟨_, D, σ, hw _, rfl, rfl, ?_, ?_, fun R η hs => ?_⟩
  · intro s y
    have hσ : (σ s y).toContinuousLinearMap =
        g.transport.complexMap ((F.stage (γ 0)).path.J (y 1)) ((F.stage (γ s)).path.J (y 1))
          (floerPoint (F.stage (γ 0)).map y) (floerPoint (F.stage (γ s)).map y) := by
      ext v
      exact g.tgtTransport_eq (β s) y v
    rw [hσ,hc (γ s) (γ 0)]
    simp only [FloerRealTransport.complexMap, g.transport.map_diag,
      ContinuousLinearMap.id_comp, standardMatrix, frameAt]
  · refine ⟨F.R,ψ,(fun s => (ρ.path s).1),fun _ => rfl,fun _ => rfl,
      continuous_subtype_val.comp ρ.path.continuous,?_⟩
    intro s
    obtain ⟨C⟩ := (H.models s).1
    refine ⟨C,fun w ξ η hξ hη => ?_⟩
    have hs : (H.src s).rel (H.Φ s w) ξ := by
      have eq : (fun y => g.toTrivialization.srcTransport (β s) y (ξ y)) = ξ := by
        funext y
        have hmap : g.toTrivialization.srcTransport (β s) y (ξ y) =
            g.transport.map (floerPoint (F.stage (γ 0)).map y)
              (floerPoint (F.stage (γ s)).map y) (ξ y) :=
          g.srcTransport_eq (β s) y (ξ y)
        rw [hc (γ s) (γ 0),g.transport.map_diag] at hmap
        exact hmap
      have hi := g.toTrivialization.src_rep (β s) w ξ hξ
      change (H.src s).rel (H.Φ s w)
        (fun y => g.toTrivialization.srcTransport (β s) y (ξ y)) at hi
      rw [eq] at hi
      exact hi
    have ht : (H.tgt s).rel (H.Ψ s ((ρ.path s).1 w)) (push (σ s) η) :=
      g.toTrivialization.tgt_rep (β s) _ η hη
    have ht' : (H.tgt s).rel (H.op s (H.Φ s w)) (push (σ s) η) :=
      (path_comp H s w) ▸ ht
    exact ⟨((H.src s).isRealization.rep_mem _ _ hs).2.1, (H.models s).weak C hs ht'⟩
  · have heq : Carries F γ η ↔ Carries H id η :=
      ⟨same_carries K H hK hH (fun _ => rfl) (fun _ => rfl) hs,
       same_carries H K hH hK (fun _ => rfl) (fun _ => rfl) hs⟩
    rw [heq]
    constructor
    · rintro ⟨u,hu,hη⟩
      refine ⟨u,hu,fun s => ?_⟩
      obtain ⟨ζ,hζ⟩ := D.tgt.isRealization.exists_rep (u s)
      have ht := g.toTrivialization.tgt_rep (β s) (u s) _ hζ
      refine targetModel_rel_of_ae D.tgt hζ ?_
      filter_upwards [targetModel_rel_ae_eq _ ht (hη s)] with y hy
      ext w
      change ζ y w = (σ s y).symm (η s y w)
      rw [← hy]
      exact ((σ s y).symm_apply_apply _).symm
    · rintro ⟨u,hu,hη⟩
      refine ⟨u,hu,fun s => ?_⟩
      have ht := g.toTrivialization.tgt_rep (β s) (u s) _ (hη s)
      refine targetModel_rel_of_ae _ ht ?_
      filter_upwards with y
      ext w
      exact (σ s y).apply_symm_apply _

theorem regular_view {δ₀ : ℝ} (hδ : 0 < δ₀) (hle : δ₀ ≤ F.minWeight)
    (hc : ∀ s u, (F.stage s).map = (F.stage u).map) (a : unitInterval) :
    ∃ U ∈ 𝓝 a, ∀ γ : unitInterval → unitInterval, Continuous γ → γ 0 = a →
      γ 1 = γ 0 → (∀ s, γ s ∈ U) → HasView F δ₀ γ := by
  obtain ⟨a',b',u,G,hw,hmin,hp,hm,hl⟩ := lower_iff F hδ hle
  obtain ⟨U,hU,hview⟩ := constant_view G hw hmin
    (fun s v => (hm s).trans ((hc s v).trans (hm v).symm)) a
  refine ⟨U,hU,fun γ hγ h0 he hγU => ?_⟩
  obtain ⟨d,D,σ,hd,hD,hD',hσ,hops,hiff⟩ := hview γ hγ h0 he hγU
  refine ⟨d,D,σ,hd,hD.trans (hp _),hD'.trans (hm _),?_,?_,fun R η hs => ?_⟩
  · intro s y
    rw [hσ]
    simp only [standardMatrix,hp,hm]
  · obtain ⟨R,X,A,hX,hX',hA,hops⟩ := hops
    exact ⟨R,X,A,fun s => (hX s).trans (hp _),fun s => (hX' s).trans (hm _),hA,hops⟩
  · let b := fun s => F.weight (γ s) - δ₀
    have hb : Continuous b := (F.continuous_weight.comp hγ).sub continuous_const
    let θ : unitInterval → Form T := fun s y => expWeight (b s) y • η s y
    have hθ : Supported R θ := fun s y hy => by
      simp only [θ,hs s y hy, smul_zero]
    have e : pull σ θ = fun s y => expWeight (b s) y • pull σ η s y := by
      funext s y
      ext v
      simp only [pull,θ,ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,_root_.map_smul]
    exact (hl γ η).trans ((hiff R θ hθ).trans (by
      rw [e]; exact fixed_scale_iff D (pull_supported σ hs) b hb))

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3
end
