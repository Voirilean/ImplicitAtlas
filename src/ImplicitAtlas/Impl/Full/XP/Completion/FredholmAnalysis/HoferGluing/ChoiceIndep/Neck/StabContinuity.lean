import ImplicitAtlas.Specs.Full.EL.FloerGluingChoiceIndepSplit
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Neck.StageContinuity
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Seminorm.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.Mult.Local
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtPatch.Core
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.CoreEst.Jets
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Trivialization.Basic
import ImplicitAtlas.Impl.Full.GW.TamePath.Chart

/-!
# Continuity of pulled-back glued stabilizations in the neck length `L`

Given a family of pregluing diagrams `d : Set.Icc Lmin Lmax → FloerGluingDiagram m₁ m₂` and
matching stabilizations `S L` for `(C₁, C₂, I)`, we pull each glued stabilization
`(S L).L₃ : Aux (S L).n₁ + (S L).n₂ →ₗ[ℝ] (d L).glued.Y` into the fixed target Banach space `g.Y`
of a `FloerGeometricTrivialization` centered at `L₀`, and prove continuity at `L₀`:
`Tendsto (pulledStab ...) (𝓝 L₀) (𝓝 (pulledStab ... L₀))`.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 2000000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Neck

open MeasureTheory Set Filter Topology Metric
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Trivialization
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.Mult
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtPatch
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.CoreEst
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open scoped ENNReal ContDiff Manifold

section StabContinuity

variable {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
  {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}

/-! ### Basic cutoff, coordinate differential, and target-representative helpers -/

private def metric_t2Space (α : Type*) [MetricSpace α] : T2Space α := inferInstance

theorem floerChartJ_apply (J : AlmostComplexStructure T.I T.M) (b : T.M) (w v : T.E) :
    floerChartJ J b w v =
      T.toCoords b ((extChartAt T.I b).symm w)
        (J.endo ((extChartAt T.I b).symm w) (T.fromCoords b ((extChartAt T.I b).symm w) v)) := rfl

theorem floerCut_eq_one_of_two_le {s : ℝ} (hs : 2 ≤ s) : floerCut s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem floerCut_eq_zero_of_le_one {s : ℝ} (hs : s ≤ 1) : floerCut s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- Cast `Aux n₁` to `Aux n₂` along `n₁ = n₂`. -/
def castAuxEquiv {n₁ n₂ : ℕ} (h : n₁ = n₂) : Aux n₁ ≃ₗ[ℝ] Aux n₂ :=
  LinearEquiv.funCongrLeft ℝ ℝ (finCongr h.symm)

theorem toCoords_comp_fromCoords (b z : T.M) (hz : z ∈ (extChartAt T.I b).source) :
    (T.toCoords b z).comp (T.fromCoords b z) = ContinuousLinearMap.id ℝ T.E := by
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  haveI := T.σ.manifold
  have h1 : HasMFDerivAt T.I 𝓘(ℝ, T.E) (extChartAt T.I b) z (T.toCoords b z) :=
    ((contMDiffOn_extChartAt (I := T.I) (x := b) (n := (⊤ : ℕ∞))).contMDiffAt
      ((isOpen_extChartAt_source b).mem_nhds hz |> fun h => by rwa [extChartAt_source] at h)).mdifferentiableAt
      (by simp) |>.hasMFDerivAt
  have h2 : HasMFDerivAt 𝓘(ℝ, T.E) T.I (extChartAt T.I b).symm (extChartAt T.I b z)
      (T.fromCoords b z) :=
    ((contMDiffOn_extChartAt_symm (I := T.I) (n := (⊤ : ℕ∞)) b).contMDiffAt
      ((isOpen_extChartAt_target b).mem_nhds ((extChartAt T.I b).map_source hz))).mdifferentiableAt
      (by simp) |>.hasMFDerivAt
  have h1' : HasMFDerivAt T.I 𝓘(ℝ, T.E) (extChartAt T.I b)
      ((extChartAt T.I b).symm (extChartAt T.I b z)) (T.toCoords b z) := by
    rwa [(extChartAt T.I b).left_inv hz]
  have hcomp := h1'.comp (extChartAt T.I b z) h2
  have hev : (extChartAt T.I b ∘ (extChartAt T.I b).symm) =ᶠ[𝓝 (extChartAt T.I b z)] id := by
    filter_upwards [(isOpen_extChartAt_target b).mem_nhds ((extChartAt T.I b).map_source hz)] with w hw
    exact (extChartAt T.I b).right_inv hw
  have hid : HasMFDerivAt 𝓘(ℝ, T.E) 𝓘(ℝ, T.E) (extChartAt T.I b ∘ (extChartAt T.I b).symm)
      (extChartAt T.I b z) (ContinuousLinearMap.id ℝ T.E) :=
    (hasMFDerivAt_id (I := 𝓘(ℝ, T.E)) (x := extChartAt T.I b z)).congr_of_eventuallyEq hev
  exact hcomp.mfderiv.symm.trans hid.mfderiv

theorem fromCoords_comp_toCoords (b z : T.M) (hz : z ∈ (extChartAt T.I b).source) :
    (T.fromCoords b z).comp (T.toCoords b z) = ContinuousLinearMap.id ℝ T.E := by
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  haveI := T.σ.manifold
  have h1 : HasMFDerivAt T.I 𝓘(ℝ, T.E) (extChartAt T.I b) z (T.toCoords b z) :=
    ((contMDiffOn_extChartAt (I := T.I) (x := b) (n := (⊤ : ℕ∞))).contMDiffAt
      ((isOpen_extChartAt_source b).mem_nhds hz |> fun h => by rwa [extChartAt_source] at h)).mdifferentiableAt
      (by simp) |>.hasMFDerivAt
  have h2 : HasMFDerivAt 𝓘(ℝ, T.E) T.I (extChartAt T.I b).symm (extChartAt T.I b z)
      (T.fromCoords b z) :=
    ((contMDiffOn_extChartAt_symm (I := T.I) (n := (⊤ : ℕ∞)) b).contMDiffAt
      ((isOpen_extChartAt_target b).mem_nhds ((extChartAt T.I b).map_source hz))).mdifferentiableAt
      (by simp) |>.hasMFDerivAt
  have hcomp := h2.comp z h1
  have hev : ((extChartAt T.I b).symm ∘ extChartAt T.I b) =ᶠ[𝓝 z] id := by
    filter_upwards [(isOpen_extChartAt_source b).mem_nhds hz] with w hw
    exact (extChartAt T.I b).left_inv hw
  have hid : HasMFDerivAt T.I T.I ((extChartAt T.I b).symm ∘ extChartAt T.I b) z
      (ContinuousLinearMap.id ℝ T.E) :=
    (hasMFDerivAt_id (I := T.I) (x := z)).congr_of_eventuallyEq hev
  exact hcomp.mfderiv.symm.trans hid.mfderiv

theorem geom_srcTransport_ref {p' q' : FloerEnd T} {R_st : ℕ}
    {st : FloerStage T p' q' k δ R_st} {U : Set (FloerParameterFiber T p' q' k δ)}
    (g : FloerGeometricTrivialization st.includeData U) (hx₀ : st.includeData ∈ U)
    (y : PlaneCoord) :
    g.toTrivialization.srcTransport ⟨st.includeData, hx₀⟩ y = ContinuousLinearEquiv.refl ℝ T.E := by
  ext v
  have h := g.srcTransport_eq ⟨st.includeData, hx₀⟩ y v
  change g.toTrivialization.srcTransport ⟨st.includeData, hx₀⟩ y v =
    g.transport.map (floerPoint st.map y) (floerPoint st.map y) v at h
  rw [h, g.transport.map_diag]
  rfl

theorem geom_tgtTransport_ref {p' q' : FloerEnd T} {R_st : ℕ}
    {st : FloerStage T p' q' k δ R_st} {U : Set (FloerParameterFiber T p' q' k δ)}
    (g : FloerGeometricTrivialization st.includeData U) (hx₀ : st.includeData ∈ U)
    (y : PlaneCoord) :
    g.toTrivialization.tgtTransport ⟨st.includeData, hx₀⟩ y = ContinuousLinearEquiv.refl ℝ T.E := by
  ext v
  have h := g.tgtTransport_eq ⟨st.includeData, hx₀⟩ y v
  change g.toTrivialization.tgtTransport ⟨st.includeData, hx₀⟩ y v =
    g.transport.complexMap (st.path.J (y 1)) (st.path.J (y 1))
      (floerPoint st.map y) (floerPoint st.map y) v at h
  rw [h]
  unfold FloerRealTransport.complexMap
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.comp_apply, g.transport.map_diag, ContinuousLinearMap.id_apply]
  let v' : TangentSpace T.I (floerPoint st.map y) := v
  change (1 / 2 : ℝ) • (v' - (st.path.J (y 1)).endo (floerPoint st.map y)
      ((st.path.J (y 1)).endo (floerPoint st.map y) v')) = v'
  rw [(st.path.J (y 1)).sq (floerPoint st.map y) v', sub_neg_eq_add, ← two_smul ℝ v', smul_smul]
  norm_num

theorem target_rel_ae_eq' {x : FloerOperatorDatum} {Y : Type}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (m : FloerTargetModel x Y) {w : Y} {η₁ η₂ : FloerForms x.raw}
    (h₁ : m.rel w η₁) (h₂ : m.rel w η₂) : ∀ᵐ y : PlaneCoord, η₁ y = η₂ y := by
  have hsub : m.rel (w + (-1 : ℝ) • w) (η₁ + (-1 : ℝ) • η₂) :=
    m.isRealization.rel_add _ _ _ _ h₁ (m.isRealization.rel_smul (-1) w η₂ h₂)
  rw [neg_one_smul, neg_one_smul, ← sub_eq_add_neg, ← sub_eq_add_neg, sub_self] at hsub
  have hmem : η₁ - η₂ ∈ (targetSpace m.choice).sub :=
    m.isRealization.rep_mem _ _ hsub
  have hnrm : (targetSpace m.choice).nrm (η₁ - η₂) = 0 := by
    have := m.isRealization.norm_rep _ _ hsub
    simpa using this.symm
  have hlim := (target_controlled m.choice).limit (fun _ => η₁ - η₂)
    (fun _ => hmem) (fun n => by rw [hnrm]; positivity)
  filter_upwards [hlim] with y hy
  have hzero : (η₁ - η₂) y = 0 := by
    by_contra hne
    have hpos : 0 < ‖(η₁ - η₂) y‖ := norm_pos_iff.2 hne
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hy (‖(η₁ - η₂) y‖) hpos
    have hlt := hN N le_rfl
    rw [dist_zero_right] at hlt
    exact lt_irrefl _ hlt
  exact sub_eq_zero.1 hzero

theorem target_rel_congr_ae' {x : FloerOperatorDatum} {Y : Type}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (m : FloerTargetModel x Y) {w : Y} {η₁ η₂ : FloerForms x.raw}
    (h₁ : m.rel w η₁) (hae : ∀ᵐ y : PlaneCoord, η₁ y = η₂ y) : m.rel w η₂ := by
  have hzero : ∀ᵐ y : PlaneCoord, (η₂ - η₁) y = 0 := by
    filter_upwards [hae] with y hy
    simp [Pi.sub_apply, hy]
  have hzero_shift : ∀ᵐ y : PlaneCoord, (η₂ - η₁) (y + planeDir 0) = 0 :=
    (measurePreserving_add_right volume (planeDir 0)).quasiMeasurePreserving.ae hzero
  have hmem0 : η₂ - η₁ ∈ m.choice.targetCarrier := by
    rw [mem_targetCarrier_iff]
    refine ⟨?_, ?_, fun d => ?_⟩
    · filter_upwards [hzero, hzero_shift] with y h1 h2
      rw [h1, h2]
    · filter_upwards [hzero] with y hy v
      rw [hy]
      simp
    · exact ((ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Seminorm.alongSeminorm
        x m.choice (x.raw.k - 1)).1 (component x d (η₂ - η₁))
        (by filter_upwards [hzero] with y hy; simp [component, hy])).1
  have hmem₂ : η₂ ∈ m.choice.targetCarrier := by
    have hadd := target_add m.choice (m.isRealization.rep_mem _ _ h₁) hmem0
    have heq : η₁ + (η₂ - η₁) = η₂ := add_sub_cancel η₁ η₂
    rwa [heq] at hadd
  exact m.ae_rep w η₁ η₂ h₁ hae hmem₂

/-! ### Small-ball `FloerNormChoice` with large cut -/

/-- Construct a `FloerNormChoice` for `st.includeData.1.raw` with `cut ≥ max c.cut R` whose patches are small
balls `ball (z j) (r j)` with `r j < 1 / 4` and `ball (z j) (3 * r j)` still inside the chart. -/
private theorem exists_smallBall_choice {p' q' : FloerEnd T} {R_st : ℕ}
    {st : FloerStage T p' q' k δ R_st}
    (c : FloerNormChoice st.includeData.1.raw) (R : ℝ) :
    ∃ (c' : FloerNormChoice st.includeData.1.raw) (z : Fin c'.m → PlaneCoord) (r : Fin c'.m → ℝ),
      max c.cut R ≤ c'.cut ∧
      (∀ j, 0 < r j ∧ r j < 1 / 4) ∧
      (∀ j, (c'.patch j).region = Metric.ball (z j) (r j)) ∧
      (∀ j, st.includeData.1.raw.map.inPatch (c'.patch j).base (Metric.ball (z j) (3 * r j))) := by
  haveI := T.σ.manifold
  haveI : FiniteDimensional ℝ T.E := T.σ.finite
  let M : ℝ := max c.cut R
  have hM0 : 0 ≤ M := c.zero_le_cut.trans (le_max_left _ _)
  let K : Set PlaneCoord := {y : PlaneCoord | 0 ≤ y 0 ∧ y 0 ≤ 1 ∧ |y 1| ≤ M}
  have hKc : IsCompact K := by
    let e : PlaneCoord ≃L[ℝ] (ℝ × ℝ) :=
      { toFun := fun y => (y 0, y 1)
        invFun := fun p => p.1 • planeDir 0 + p.2 • planeDir 1
        left_inv := fun y => by ext i; fin_cases i <;> simp [planeDir]
        right_inv := fun p => by ext <;> simp [planeDir]
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        continuous_toFun := (EuclideanSpace.proj (0 : Fin 2)).continuous.prod_mk
          (EuclideanSpace.proj (1 : Fin 2)).continuous
        continuous_invFun := (continuous_fst.smul continuous_const).add
          (continuous_snd.smul continuous_const) }
    have hKeq : K = e.symm '' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (-M) M) := by
      ext y
      constructor
      · intro hy
        exact ⟨(y 0, y 1), ⟨⟨hy.1, hy.2.1⟩, abs_le.1 hy.2.2⟩, e.symm_apply_apply y⟩
      · rintro ⟨⟨a, b⟩, ⟨⟨ha0, ha1⟩, ⟨hb0, hb1⟩⟩, rfl⟩
        have h0 : (e.symm (a, b)) 0 = a := by
          change (a • planeDir 0 + b • planeDir 1) 0 = a; simp [planeDir]
        have h1 : (e.symm (a, b)) 1 = b := by
          change (a • planeDir 0 + b • planeDir 1) 1 = b; simp [planeDir]
        exact ⟨h0.symm ▸ ha0, h0.symm ▸ ha1, h1.symm ▸ abs_le.2 ⟨hb0, hb1⟩⟩
    rw [hKeq]
    exact (isCompact_Icc.prod isCompact_Icc).image e.symm.continuous
  let liftPt : PlaneCoord → T.M := fun y => st.map.outward true y
  have hu_cont : Continuous liftPt := Tube.outward_cont st.map true
  have hloc : ∀ y : PlaneCoord, ∃ r : ℝ, 0 < r ∧ r < 1 / 4 ∧
      st.map.inPatch (liftPt y) (Metric.ball y (3 * r)) := by
    intro y
    have hopen : IsOpen {z : PlaneCoord | liftPt z ∈ (extChartAt T.I (liftPt y)).source} :=
      (isOpen_extChartAt_source (liftPt y)).preimage hu_cont
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hopen y (mem_extChartAt_source _)
    refine ⟨min (ρ / 4) (1 / 8), lt_min (by positivity) (by norm_num),
      lt_of_le_of_lt (min_le_right _ _) (by norm_num), fun z hz => hball ?_⟩
    have hsub : closure (Metric.ball y (3 * min (ρ / 4) (1 / 8))) ⊆ Metric.ball y ρ :=
      Metric.closure_ball_subset_closedBall.trans
        (Metric.closedBall_subset_ball (by have := min_le_left (ρ / 4) (1 / 8); linarith))
    exact hsub hz
  choose rad hrad_pos hrad_lt hrad_in using hloc
  obtain ⟨t, ht⟩ := hKc.elim_finite_subcover (fun y : PlaneCoord => Metric.ball y (rad y))
    (fun _ => isOpen_ball) (fun y _ => Set.mem_iUnion.2 ⟨y, Metric.mem_ball_self (hrad_pos y)⟩)
  let eqv := t.equivFin
  let dimE : ℕ := Module.finrank ℝ T.E
  haveI : T2Space T.E := metric_t2Space T.E
  haveI : T2Space (Fin dimE → ℝ) := metric_t2Space (Fin dimE → ℝ)
  let frameE : T.E ≃L[ℝ] (Fin dimE → ℝ) :=
    (Module.finBasis ℝ T.E).equivFun.toContinuousLinearEquiv
  let mkPatch : PlaneCoord → FloerPatch st.includeData.1.raw := fun y =>
    { base := liftPt y
      dim := dimE
      frame := frameE
      region := Metric.ball y (rad y)
      isOpen_region := isOpen_ball
      isCompact_closure := (isCompact_closedBall y (rad y)).of_isClosed_subset isClosed_closure
        Metric.closure_ball_subset_closedBall
      inPatch := fun z hz => hrad_in y (closure_mono (Metric.ball_subset_ball (by linarith [hrad_pos y])) hz) }
  let c' : FloerNormChoice st.includeData.1.raw :=
    { cut := M
      zero_le_cut := hM0
      tube := c.tube
      inTube := fun b y hy => c.inTube b y ((le_max_left c.cut R).trans hy)
      m := t.card
      patch := fun j => mkPatch (eqv.symm j).1
      covers := fun y hy => by
        obtain ⟨w, hw, hyw⟩ := Set.mem_iUnion₂.1 (ht hy)
        refine Set.mem_iUnion.2 ⟨eqv ⟨w, hw⟩, ?_⟩
        change y ∈ Metric.ball (eqv.symm (eqv ⟨w, hw⟩)).1 (rad (eqv.symm (eqv ⟨w, hw⟩)).1)
        rw [eqv.symm_apply_apply]
        exact hyw }
  refine ⟨c', fun j => (eqv.symm j).1, fun j => rad (eqv.symm j).1, le_rfl,
    fun j => ⟨hrad_pos _, hrad_lt _⟩, fun _ => rfl, fun j => hrad_in _⟩

/-! ### Smoothness of the inverse complexified transport matrix in chart coordinates -/

private def stabSplit (dim : ℕ) (w : Fin (1 + 1 + dim + dim) → ℝ) :
    ℝ × ℝ × (Fin dim → ℝ) × (Fin dim → ℝ) :=
  (w (Fin.castAdd dim (Fin.castAdd dim (Fin.castAdd 1 0))),
   w (Fin.castAdd dim (Fin.castAdd dim (Fin.natAdd 1 0))),
   fun i => w (Fin.castAdd dim (Fin.natAdd (1 + 1) i)),
   fun i => w (Fin.natAdd (1 + 1 + dim) i))

private def stabJoin (dim : ℕ) (s₁ s₂ : ℝ) (a b : Fin dim → ℝ) :
    Fin (1 + 1 + dim + dim) → ℝ :=
  Fin.addCases (Fin.addCases (Fin.addCases (fun _ => s₁) (fun _ => s₂)) a) b

private theorem stabSplit_join (dim : ℕ) (s₁ s₂ : ℝ) (a b : Fin dim → ℝ) :
    stabSplit dim (stabJoin dim s₁ s₂ a b) = (s₁, s₂, a, b) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · simp only [stabSplit, stabJoin, Fin.addCases_left]
  · simp only [stabSplit, stabJoin, Fin.addCases_left, Fin.addCases_right]
  · ext i; simp only [stabSplit, stabJoin, Fin.addCases_left, Fin.addCases_right]
  · ext i; simp only [stabSplit, stabJoin, Fin.addCases_right]

private def stabBmat {p' q' : FloerEnd T} (Q : FloerCylinderPath T p' q')
    (tr : FloerRealTransport T) (b : T.M) {dim : ℕ} (frame : T.E ≃L[ℝ] (Fin dim → ℝ))
    (z : ℝ × (Fin (1 + 1 + dim + dim) → ℝ)) :
    (Fin dim → ℝ) →L[ℝ] (Fin dim → ℝ) :=
  let p := stabSplit dim z.2
  let w₁ := frame.symm p.2.2.1
  let w₂ := frame.symm p.2.2.2
  let q₁ := (extChartAt T.I b).symm w₁
  let q₂ := (extChartAt T.I b).symm w₂
  let Pmat : (Fin dim → ℝ) →L[ℝ] (Fin dim → ℝ) :=
    frame.toContinuousLinearMap.comp
      ((T.toCoords b q₂).comp ((tr.map q₁ q₂).comp
        ((T.fromCoords b q₁).comp frame.symm.toContinuousLinearMap)))
  let J₁ : (Fin dim → ℝ) →L[ℝ] (Fin dim → ℝ) :=
    frame.toContinuousLinearMap.comp
      ((floerChartJ (Q.J p.1) b w₁).comp frame.symm.toContinuousLinearMap)
  let J₂ : (Fin dim → ℝ) →L[ℝ] (Fin dim → ℝ) :=
    frame.toContinuousLinearMap.comp
      ((floerChartJ (Q.J p.2.1) b w₂).comp frame.symm.toContinuousLinearMap)
  (1 / 2 : ℝ) • (Pmat - J₂.comp (Pmat.comp J₁))

private def stabPhi {p' q' : FloerEnd T} (Q : FloerCylinderPath T p' q')
    (tr : FloerRealTransport T) (b : T.M) {dim : ℕ} (frame : T.E ≃L[ℝ] (Fin dim → ℝ))
    (z : ℝ × (Fin (1 + 1 + dim + dim) → ℝ)) :
    (Fin dim → ℝ) →L[ℝ] (Fin dim → ℝ) :=
  Ring.inverse (stabBmat Q tr b frame z)

private def stabDomain {p' q' : FloerEnd T} (Q : FloerCylinderPath T p' q')
    (tr : FloerRealTransport T) (b : T.M) {dim : ℕ} (frame : T.E ≃L[ℝ] (Fin dim → ℝ)) :
    Set (ℝ × (Fin (1 + 1 + dim + dim) → ℝ)) :=
  {z | frame.symm (stabSplit dim z.2).2.2.1 ∈ (extChartAt T.I b).target ∧
       frame.symm (stabSplit dim z.2).2.2.2 ∈ (extChartAt T.I b).target ∧
       ((extChartAt T.I b).symm (frame.symm (stabSplit dim z.2).2.2.1),
        (extChartAt T.I b).symm (frame.symm (stabSplit dim z.2).2.2.2)) ∈ tr.diagNbhd ∧
       IsUnit (stabBmat Q tr b frame z)}

/-- Smoothness of `(s₁, s₂, v₁, v₂) ↦ Ring.inverse (stabBmat ...)` on an open neighborhood
of the diagonal inside a chart `b`. -/
private theorem invComplexMatrix_smooth {p' q' : FloerEnd T} (Q : FloerCylinderPath T p' q')
    (tr : FloerRealTransport T) (b : T.M) {dim : ℕ} (frame : T.E ≃L[ℝ] (Fin dim → ℝ)) :
    IsOpen (stabDomain Q tr b frame) ∧
      ContDiffOn ℝ ∞ (stabPhi Q tr b frame) (stabDomain Q tr b frame) := by
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  haveI := T.σ.manifold
  haveI : FiniteDimensional ℝ T.E := T.σ.finite
  have hsp1 : ContDiff ℝ ∞ (fun z : ℝ × (Fin (1 + 1 + dim + dim) → ℝ) => (stabSplit dim z.2).1) :=
    (contDiff_apply ℝ ℝ _).comp contDiff_snd
  have hsp2 : ContDiff ℝ ∞ (fun z : ℝ × (Fin (1 + 1 + dim + dim) → ℝ) => (stabSplit dim z.2).2.1) :=
    (contDiff_apply ℝ ℝ _).comp contDiff_snd
  have hsp3 : ContDiff ℝ ∞ (fun z : ℝ × (Fin (1 + 1 + dim + dim) → ℝ) => frame.symm (stabSplit dim z.2).2.2.1) :=
    frame.symm.contDiff.comp (contDiff_pi.2 fun i =>
      (contDiff_apply ℝ ℝ (Fin.castAdd dim (Fin.natAdd (1 + 1) i))).comp contDiff_snd)
  have hsp4 : ContDiff ℝ ∞ (fun z : ℝ × (Fin (1 + 1 + dim + dim) → ℝ) => frame.symm (stabSplit dim z.2).2.2.2) :=
    frame.symm.contDiff.comp (contDiff_pi.2 fun i =>
      (contDiff_apply ℝ ℝ (Fin.natAdd (1 + 1 + dim) i)).comp contDiff_snd)
  let W₀ : Set (ℝ × (Fin (1 + 1 + dim + dim) → ℝ)) :=
    {z | frame.symm (stabSplit dim z.2).2.2.1 ∈ (extChartAt T.I b).target ∧
         frame.symm (stabSplit dim z.2).2.2.2 ∈ (extChartAt T.I b).target ∧
         ((extChartAt T.I b).symm (frame.symm (stabSplit dim z.2).2.2.1),
          (extChartAt T.I b).symm (frame.symm (stabSplit dim z.2).2.2.2)) ∈ tr.diagNbhd}
  have hW₀_open : IsOpen W₀ := by
    have h1 : IsOpen {z : ℝ × (Fin (1 + 1 + dim + dim) → ℝ) |
        frame.symm (stabSplit dim z.2).2.2.1 ∈ (extChartAt T.I b).target ∧
        frame.symm (stabSplit dim z.2).2.2.2 ∈ (extChartAt T.I b).target} :=
      ((isOpen_extChartAt_target b).preimage hsp3.continuous).inter
        ((isOpen_extChartAt_target b).preimage hsp4.continuous)
    have h2 : ContinuousOn (fun z : ℝ × (Fin (1 + 1 + dim + dim) → ℝ) =>
        ((extChartAt T.I b).symm (frame.symm (stabSplit dim z.2).2.2.1),
         (extChartAt T.I b).symm (frame.symm (stabSplit dim z.2).2.2.2)))
        {z | frame.symm (stabSplit dim z.2).2.2.1 ∈ (extChartAt T.I b).target ∧
             frame.symm (stabSplit dim z.2).2.2.2 ∈ (extChartAt T.I b).target} :=
      ((continuousOn_extChartAt_symm b).comp hsp3.continuous.continuousOn fun _ hz => hz.1).prod
        ((continuousOn_extChartAt_symm b).comp hsp4.continuous.continuousOn fun _ hz => hz.2)
    have heq : W₀ = {z | frame.symm (stabSplit dim z.2).2.2.1 ∈ (extChartAt T.I b).target ∧
        frame.symm (stabSplit dim z.2).2.2.2 ∈ (extChartAt T.I b).target} ∩
        (fun z => ((extChartAt T.I b).symm (frame.symm (stabSplit dim z.2).2.2.1),
          (extChartAt T.I b).symm (frame.symm (stabSplit dim z.2).2.2.2))) ⁻¹' tr.diagNbhd := by
      ext z; simp [W₀, and_assoc]
    rw [heq]
    exact h2.isOpen_inter_preimage h1 tr.isOpen_diagNbhd
  have hB_sm : ContDiffOn ℝ ∞ (stabBmat Q tr b frame) W₀ := by
    intro z₀ hz₀
    have hw₁ : frame.symm (stabSplit dim z₀.2).2.2.1 ∈ (extChartAt T.I b).target := hz₀.1
    have hw₂ : frame.symm (stabSplit dim z₀.2).2.2.2 ∈ (extChartAt T.I b).target := hz₀.2.1
    set q₁₀ := (extChartAt T.I b).symm (frame.symm (stabSplit dim z₀.2).2.2.1)
    set q₂₀ := (extChartAt T.I b).symm (frame.symm (stabSplit dim z₀.2).2.2.2)
    have hq₁_src : q₁₀ ∈ (extChartAt T.I b).source := (extChartAt T.I b).map_target hw₁
    have hq₂_src : q₂₀ ∈ (extChartAt T.I b).source := (extChartAt T.I b).map_target hw₂
    obtain ⟨V₁, V₂, hV₁, hV₂, hm₁, hm₂, hsmP⟩ :=
      tr.smooth_in_charts q₁₀ q₂₀ hz₀.2.2 b b hq₁_src hq₂_src
    rw [(extChartAt T.I b).right_inv hw₁] at hm₁
    rw [(extChartAt T.I b).right_inv hw₂] at hm₂
    let compCLM : (T.E →L[ℝ] T.E) →L[ℝ] ((Fin dim → ℝ) →L[ℝ] (Fin dim → ℝ)) :=
      (ContinuousLinearMap.compL ℝ (Fin dim → ℝ) T.E (Fin dim → ℝ) frame.toContinuousLinearMap).comp
        ((ContinuousLinearMap.compL ℝ (Fin dim → ℝ) T.E T.E).flip frame.symm.toContinuousLinearMap)
    have hP_at : ContDiffAt ℝ ∞ (fun z : ℝ × (Fin (1 + 1 + dim + dim) → ℝ) =>
        frame.toContinuousLinearMap.comp
          ((T.toCoords b ((extChartAt T.I b).symm (frame.symm (stabSplit dim z.2).2.2.2))).comp
            ((tr.map ((extChartAt T.I b).symm (frame.symm (stabSplit dim z.2).2.2.1))
                ((extChartAt T.I b).symm (frame.symm (stabSplit dim z.2).2.2.2))).comp
              ((T.fromCoords b ((extChartAt T.I b).symm (frame.symm (stabSplit dim z.2).2.2.1))).comp
                frame.symm.toContinuousLinearMap)))) z₀ := by
      have h1 := (hsmP.contDiffAt ((hV₁.prod hV₂).mem_nhds ⟨hm₁, hm₂⟩)).comp z₀
        (hsp3.contDiffAt.prod hsp4.contDiffAt)
      exact compCLM.contDiff.contDiffAt.comp z₀ h1
    have hJ₁_at : ContDiffAt ℝ ∞ (fun z : ℝ × (Fin (1 + 1 + dim + dim) → ℝ) =>
        frame.toContinuousLinearMap.comp
          ((floerChartJ (Q.J (stabSplit dim z.2).1) b (frame.symm (stabSplit dim z.2).2.2.1)).comp
            frame.symm.toContinuousLinearMap)) z₀ := by
      have h1 := ((chartJ_smooth Q b).contDiffAt
        ((isOpen_univ.prod (isOpen_extChartAt_target b)).mem_nhds ⟨mem_univ _, hw₁⟩)).comp z₀
        (hsp1.contDiffAt.prod hsp3.contDiffAt)
      exact compCLM.contDiff.contDiffAt.comp z₀ h1
    have hJ₂_at : ContDiffAt ℝ ∞ (fun z : ℝ × (Fin (1 + 1 + dim + dim) → ℝ) =>
        frame.toContinuousLinearMap.comp
          ((floerChartJ (Q.J (stabSplit dim z.2).2.1) b (frame.symm (stabSplit dim z.2).2.2.2)).comp
            frame.symm.toContinuousLinearMap)) z₀ := by
      have h1 := ((chartJ_smooth Q b).contDiffAt
        ((isOpen_univ.prod (isOpen_extChartAt_target b)).mem_nhds ⟨mem_univ _, hw₂⟩)).comp z₀
        (hsp2.contDiffAt.prod hsp4.contDiffAt)
      exact compCLM.contDiff.contDiffAt.comp z₀ h1
    have hPJ₁ :=
      (ContinuousLinearMap.compL ℝ (Fin dim → ℝ) (Fin dim → ℝ) (Fin dim → ℝ)).isBoundedBilinearMap.contDiff.contDiffAt.comp
        z₀ (hP_at.prod hJ₁_at)
    have hJ₂PJ₁ :=
      (ContinuousLinearMap.compL ℝ (Fin dim → ℝ) (Fin dim → ℝ) (Fin dim → ℝ)).isBoundedBilinearMap.contDiff.contDiffAt.comp
        z₀ (hJ₂_at.prod hPJ₁)
    exact ((hP_at.sub hJ₂PJ₁).const_smul (1 / 2 : ℝ)).contDiffWithinAt
  have hW_open : IsOpen (stabDomain Q tr b frame) := by
    have heq : stabDomain Q tr b frame = W₀ ∩ (stabBmat Q tr b frame) ⁻¹' {A | IsUnit A} := by
      ext z; simp [stabDomain, W₀, and_assoc]
    rw [heq]
    exact hB_sm.continuousOn.isOpen_inter_preimage hW₀_open Units.isOpen
  refine ⟨hW_open, ?_⟩
  have hB_W : ContDiffOn ℝ ∞ (stabBmat Q tr b frame) (stabDomain Q tr b frame) :=
    hB_sm.mono fun _ hz => ⟨hz.1, hz.2.1, hz.2.2.1⟩
  exact ImplicitAtlas.Impl.Full.GW.TamePath.Chart.contDiffOn_ring_inverse hB_W fun _ hz => hz.2.2.2

/-! ### Patch convergence for a shifted compactly supported form -/

/-- Inverse target fibre transport typed explicitly as `T.E →L[ℝ] T.E`. -/
def tgtInvMap {A : FloerTube q} {Lmin Lmax : ℝ}
    (d : Set.Icc Lmin Lmax → FloerGluingDiagram m₁ m₂)
    (hd : ∀ L, (d L).IsPregluing A L.1)
    (L₀ : Set.Icc Lmin Lmax)
    {U : Set (FloerParameterFiber T p r k δ)}
    (g : FloerGeometricTrivialization (preglueStage d hd L₀).includeData U)
    (hγU : ∀ L : Set.Icc Lmin Lmax, (preglueStage d hd L).includeData ∈ U)
    (L : Set.Icc Lmin Lmax) (y : PlaneCoord) : T.E →L[ℝ] T.E :=
  (g.toTrivialization.tgtTransport ⟨(preglueStage d hd L).includeData, hγU L⟩ y).symm.toContinuousLinearMap

private theorem chartSobolevENorm_const_tendsto {α : Type*} {l : Filter α}
    (U : Set PlaneCoord) (hU : IsOpen U) (hUc : IsCompact (closure U)) (m : ℕ)
    (c : α → ℝ) (hc : Tendsto c l (𝓝 0)) :
    Tendsto (fun a => chartSobolevENorm U m 2 (fun _ => c a)) l (𝓝 0) := by
  have h1_sob : IsChartSobolev U m 2 (fun _ => (1 : ℝ)) :=
    smooth_sob hU hUc contDiff_const m
  obtain ⟨G1, hG1⟩ := h1_sob
  set C1 : ℝ≥0∞ := (∑ ab ∈ chartMultiIndices m,
    ∫⁻ y in U, ENNReal.ofReal ((G1 ab y) ^ 2)) ^ (1 / (2 : ℝ))
  have hC1_ne : C1 ≠ ⊤ := by
    refine ENNReal.rpow_ne_top_of_nonneg (by norm_num) ?_
    refine (ENNReal.sum_lt_top.2 fun ab hab => ?_).ne
    have hmem := (hG1 ab hab).2
    have h2 := hmem.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)] at h2
    simp only [ENNReal.toReal_ofNat] at h2
    have hlt : ∫⁻ y in U, ‖G1 ab y‖ₑ ^ (2 : ℝ) < ⊤ := by
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at h2
      exact lt_irrefl _ h2
    refine lt_of_eq_of_lt ?_ hlt
    refine lintegral_congr fun y => ?_
    rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg (G1 ab y)) (by norm_num)]
    congr 1
    exact ((Real.rpow_two |G1 ab y|).trans (sq_abs _)).symm
  have hconst_le : ∀ a : α, chartSobolevENorm U m 2 (fun _ => c a) ≤ ‖c a‖ₑ * C1 := by
    intro a
    set s : ℝ := c a
    have hword_scale : ∀ (w : List PlaneCoord) (f g_w : PlaneCoord → ℝ),
        chartWeakDerivWord U w f g_w →
        chartWeakDerivWord U w (fun x => s * f x) (fun x => s * g_w x) := by
      intro w
      induction w with
      | nil =>
        intro f g_w hfg
        exact hfg.mono fun x hx => congrArg (s * ·) hx
      | cons u rest ih =>
        intro f g_w ⟨mid, hm, hd⟩
        refine ⟨fun x => s * mid x, ih f mid hm, ?_⟩
        refine ⟨fun x hx => by obtain ⟨t, ht, hint⟩ := hd.1 x hx; exact ⟨t, ht, hint.const_mul s⟩,
          fun x hx => by obtain ⟨t, ht, hint⟩ := hd.2.1 x hx; exact ⟨t, ht, hint.const_mul s⟩,
          fun φ hφ => ?_⟩
        have h1 := hd.2.2 φ hφ
        have h2 : ∫ x in U, (s * mid x) * (fderiv ℝ φ x) u =
            s * ∫ x in U, mid x * (fderiv ℝ φ x) u := by
          rw [← integral_mul_left]
          exact setIntegral_congr_fun hU.measurableSet fun x _ => mul_assoc s _ _
        have h3 : ∫ x in U, (s * g_w x) * φ x = s * ∫ x in U, g_w x * φ x := by
          rw [← integral_mul_left]
          exact setIntegral_congr_fun hU.measurableSet fun x _ => mul_assoc s _ _
        rw [h2, h3, h1]; ring
    have hG : HasChartWeakJet U m 2 (fun _ => s) (fun ab y => s * G1 ab y) := by
      intro ab hab
      refine ⟨?_, (hG1 ab hab).2.const_mul s⟩
      have hsc := hword_scale (chartDirectionWord ab) (fun _ => (1 : ℝ)) (G1 ab) (hG1 ab hab).1
      simpa only [mul_one] using hsc
    refine (Tube.enorm_le_jet hG).trans ?_
    rw [Tube.jetPow_eq]
    have hsum_eq : (∑ ab ∈ chartMultiIndices m,
        ∫⁻ y in U, ENNReal.ofReal ((s * G1 ab y) ^ 2)) =
        ENNReal.ofReal (s ^ 2) * ∑ ab ∈ chartMultiIndices m,
          ∫⁻ y in U, ENNReal.ofReal ((G1 ab y) ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ab _ => ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun y => ?_
      rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg s)]
    rw [hsum_eq, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    have hs_eq : (ENNReal.ofReal (s ^ 2)) ^ (1 / (2 : ℝ)) = ‖s‖ₑ := by
      rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num),
        show (s ^ 2) ^ (1 / (2 : ℝ)) = |s| by
          rw [← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs],
        Real.enorm_eq_ofReal_abs]
    rw [hs_eq]
  have hbound_tend : Tendsto (fun a => ‖c a‖ₑ * C1) l (𝓝 0) := by
    have h1 : Tendsto (fun a => ‖c a‖ₑ) l (𝓝 0) := by
      simpa only [enorm_zero] using (continuous_enorm.tendsto (0 : ℝ)).comp hc
    simpa only [zero_mul] using
      ENNReal.Tendsto.mul h1 (Or.inr hC1_ne) tendsto_const_nhds (Or.inr ENNReal.zero_ne_top)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_tend
    (Eventually.of_forall fun _ => zero_le _) (Eventually.of_forall hconst_le)

private theorem patch_norm_tendsto_of_shifted {A : FloerTube q} {Lmin Lmax : ℝ}
    (htube : PreglueTubeCondition m₁ m₂ A Lmin)
    (d : Set.Icc Lmin Lmax → FloerGluingDiagram m₁ m₂)
    (hd : ∀ L, (d L).IsPregluing A L.1)
    (L₀ : Set.Icc Lmin Lmax)
    {U : Set (FloerParameterFiber T p r k δ)}
    (g : FloerGeometricTrivialization (preglueStage d hd L₀).includeData U)
    (hγU : ∀ L : Set.Icc Lmin Lmax, (preglueStage d hd L).includeData ∈ U)
    {p' q' : FloerEnd T} (m_side : FloerModelledDatum T p' q' k δ)
    (sign : ℝ) (v_side : m_side.Y) (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E))
    (hη_rel : m_side.tgt.rel v_side η)
    (P : FloerPatch (preglueStage d hd L₀).includeData.1.raw)
    (z₀ : PlaneCoord) (rad : ℝ) (hrad : 0 < rad) (hPreg : P.region = Metric.ball z₀ rad)
    (hU3_in : (d L₀).glued.stage.map.inPatch P.base (Metric.ball z₀ (3 * rad)))
    (hside_eq : ∀ (L : Set.Icc Lmin Lmax) (y : PlaneCoord), y ∈ Metric.ball z₀ (3 * rad) →
      (d L).glued.stage.map.outward true y = m_side.stage.map.outward true (y + !₂[0, sign * L.1]) ∧
      (d L).glued.stage.path.J (y 1) = m_side.stage.path.J (y 1 + sign * L.1))
    (dir : Fin 2) :
    Tendsto (fun L : Set.Icc Lmin Lmax =>
      chartSobolevNormVec P.region (k - 1) 2
        (P.expr (fun y =>
          ((tgtInvMap d hd L₀ g hγU L y).comp (η (y + !₂[0, sign * L.1])) -
            η (y + !₂[0, sign * L₀.1])) (planeDir dir)))) (𝓝 L₀) (𝓝 0) := by
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  haveI := T.σ.manifold
  haveI : FiniteDimensional ℝ T.E := T.σ.finite
  have hk4 : 4 ≤ k - 1 := by have := m₁.stage.small.1; omega
  have hkm1_le : k - 1 ≤ k := Nat.sub_le k 1
  set U₁ : Set PlaneCoord := Metric.ball z₀ (2 * rad)
  set U₂ : Set PlaneCoord := Metric.ball z₀ (3 * rad)
  have hPU₁ : IsChartRelCompact P.region U₁ := by
    rw [hPreg]
    exact ⟨(isCompact_closedBall z₀ rad).of_isClosed_subset isClosed_closure Metric.closure_ball_subset_closedBall,
      Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball (by linarith))⟩
  have hU₁U₂ : IsChartRelCompact U₁ U₂ :=
    ⟨(isCompact_closedBall z₀ (2 * rad)).of_isClosed_subset isClosed_closure Metric.closure_ball_subset_closedBall,
      Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball (by linarith))⟩
  have hU₁_sub_U₂ : U₁ ⊆ U₂ := subset_closure.trans hU₁U₂.2
  -- Shifted ball `U₂ + !₂[0, sign * L₀]` is a patch for `m_side`
  set V₂ : Set PlaneCoord := Metric.ball (z₀ + !₂[0, sign * L₀.1]) (3 * rad)
  have hshift_U₂ : (· + !₂[0, sign * L₀.1]) '' U₂ = V₂ := by
    ext w; constructor
    · rintro ⟨y, hy, rfl⟩; simpa [U₂, V₂, Metric.mem_ball, dist_eq_norm] using hy
    · intro hw; refine ⟨w - !₂[0, sign * L₀.1], ?_, sub_add_cancel _ _⟩
      simpa [U₂, V₂, Metric.mem_ball, dist_eq_norm, sub_eq_add_neg, add_assoc] using hw
  have hV₂_patch : m_side.stage.map.inPatch P.base (Metric.ball (z₀ + !₂[0, sign * L₀.1]) (5 / 2 * rad)) := by
    intro w hw
    have hw_sub : closure (Metric.ball (z₀ + !₂[0, sign * L₀.1]) (5 / 2 * rad)) ⊆ V₂ :=
      Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball (by linarith))
    obtain ⟨y, hy, rfl⟩ := hshift_U₂ ▸ hw_sub hw
    rw [← (hside_eq L₀ y hy).1]
    exact hU3_in (subset_closure hy)
  set V₂' : Set PlaneCoord := Metric.ball (z₀ + !₂[0, sign * L₀.1]) (5 / 2 * rad)
  set U₂' : Set PlaneCoord := Metric.ball z₀ (5 / 2 * rad)
  have hU₁_sub_U₂' : IsChartRelCompact U₁ U₂' :=
    ⟨hU₁U₂.1, Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball (by linarith))⟩
  have hshift_U₂' : (· + !₂[0, sign * L₀.1]) '' U₂' = V₂' := by
    ext w; constructor
    · rintro ⟨y, hy, rfl⟩; simpa [U₂', V₂', Metric.mem_ball, dist_eq_norm] using hy
    · intro hw; refine ⟨w - !₂[0, sign * L₀.1], ?_, sub_add_cancel _ _⟩
      simpa [U₂', V₂', Metric.mem_ball, dist_eq_norm, sub_eq_add_neg, add_assoc] using hw
  let P_side : FloerPatch m_side.stage.includeData.1.raw :=
    { base := P.base
      dim := P.dim
      frame := P.frame
      region := V₂'
      isOpen_region := isOpen_ball
      isCompact_closure := (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
        Metric.closure_ball_subset_closedBall
      inPatch := hV₂_patch }
  -- `g₁(y) = P_side.expr (η · dir) (y + !₂[0, sign * L₀])` is `W^{k-1,2}` on `U₂'`
  let g₁ : PlaneCoord → Fin P.dim → ℝ := fun y =>
    P_side.expr (fun w => η w (planeDir dir)) (y + !₂[0, sign * L₀.1])
  have hη_sob_V₂' : ∀ i : Fin P.dim, IsChartSobolev V₂' (k - 1) 2
      (fun w => P_side.expr (fun z => η z (planeDir dir)) w i) :=
    ((m_side.tgt.isRealization.rep_mem v_side η hη_rel).2.2 dir).1 P_side
  have hg₁_sob_U₂' : ∀ i : Fin P.dim, IsChartSobolev U₂' (k - 1) 2 (fun y => g₁ y i) := by
    intro i
    obtain ⟨G, hG⟩ := hη_sob_V₂' i
    refine ⟨fun ab y => G ab (y + !₂[0, sign * L₀.1]), fun ab hab => ?_⟩
    have h1 := chartWeakDerivWord_translate' !₂[0, sign * L₀.1] (chartDirectionWord ab)
      (hshift_U₂'.symm ▸ (hG ab hab).1)
    have hmp : MeasurePreserving (· + !₂[0, sign * L₀.1]) (volume.restrict U₂') (volume.restrict V₂') := by
      rw [← hshift_U₂']
      refine ⟨(measurableEmbedding_addRight _).measurable, ?_⟩
      ext s hs
      rw [Measure.map_apply (measurable_add_const _) hs,
        Measure.restrict_apply (measurable_add_const _ hs),
        Measure.restrict_apply hs, ← measure_preimage_add_right volume !₂[0, sign * L₀.1] (s ∩ _)]
      congr 1; ext y; simp
    exact ⟨h1, (hG ab hab).2.comp_measurePreserving hmp⟩
  have hg₁_sob_U₁ : ∀ i : Fin P.dim, IsChartSobolev U₁ (k - 1) 2 (fun y => g₁ y i) := fun i =>
    sob_res isOpen_ball (subset_closure.trans hU₁_sub_U₂'.2) (hg₁_sob_U₂' i)
  -- `h_L(y) = g₁(y + !₂[0, sign * (L - L₀)])` converges to `g₁` in `W^{k-1,2}(U₁)`
  let h_L : Set.Icc Lmin Lmax → PlaneCoord → Fin P.dim → ℝ := fun L y =>
    g₁ (y + !₂[0, sign * (L.1 - L₀.1)])
  have hshift_cont : Continuous (fun L : Set.Icc Lmin Lmax => (!₂[0, sign * (L.1 - L₀.1)] : PlaneCoord)) := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun j => ?_)
    fin_cases j
    · exact continuous_const
    · exact continuous_const.mul (continuous_subtype_val.sub continuous_const)
  have hshift_tend : Tendsto (fun L : Set.Icc Lmin Lmax => (!₂[0, sign * (L.1 - L₀.1)] : PlaneCoord))
      (𝓝 L₀) (𝓝 0) := by
    have h0 : (!₂[(0 : ℝ), sign * (L₀.1 - L₀.1)] : PlaneCoord) = 0 := by ext j; fin_cases j <;> simp
    rw [← h0]; exact hshift_cont.continuousAt
  have hh_tend : ∀ i : Fin P.dim, Tendsto (fun L : Set.Icc Lmin Lmax =>
      chartSobolevENorm U₁ (k - 1) 2 (fun y => h_L L y i - g₁ y i)) (𝓝 L₀) (𝓝 0) := fun i =>
    (tendsto_chartSobolevENorm_translate isOpen_ball isOpen_ball hU₁_sub_U₂'.1 hU₁_sub_U₂'.2
      (hg₁_sob_U₂' i)).comp hshift_tend
  have hh_sob_ev : ∀ᶠ L : Set.Icc Lmin Lmax in 𝓝 L₀,
      ∀ i : Fin P.dim, IsChartSobolev U₁ (k - 1) 2 (fun y => h_L L y i) := by
    have hev_r : ∀ᶠ L : Set.Icc Lmin Lmax in 𝓝 L₀, |sign * (L.1 - L₀.1)| < rad / 4 := by
      have hcont : Continuous (fun L : Set.Icc Lmin Lmax => |sign * (L.1 - L₀.1)|) :=
        continuous_abs.comp (continuous_const.mul (continuous_subtype_val.sub continuous_const))
      have h0 : |sign * (L₀.1 - L₀.1)| < rad / 4 := by simp [div_pos hrad (by norm_num : (0 : ℝ) < 4)]
      exact hcont.continuousAt.eventually (Iio_mem_nhds h0)
    filter_upwards [hev_r] with L hL i
    have hsub : (· + !₂[0, sign * (L.1 - L₀.1)]) '' U₁ ⊆ U₂' := by
      rintro _ ⟨y, hy, rfl⟩
      have h1 : ‖y - z₀‖ < 2 * rad := by simpa [U₁, Metric.mem_ball, dist_eq_norm] using hy
      have h2 : ‖(!₂[0, sign * (L.1 - L₀.1)] : PlaneCoord)‖ = |sign * (L.1 - L₀.1)| := by
        rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two, Real.sqrt_sq_eq_abs]
      change dist (y + !₂[0, sign * (L.1 - L₀.1)]) z₀ < 5 / 2 * rad
      rw [dist_eq_norm, show y + !₂[0, sign * (L.1 - L₀.1)] - z₀ =
        (y - z₀) + !₂[0, sign * (L.1 - L₀.1)] by abel]
      calc ‖(y - z₀) + !₂[0, sign * (L.1 - L₀.1)]‖
          ≤ ‖y - z₀‖ + ‖(!₂[0, sign * (L.1 - L₀.1)] : PlaneCoord)‖ := norm_add_le _ _
        _ < 2 * rad + rad / 4 := add_lt_add h1 (h2.symm ▸ hL)
        _ < 5 / 2 * rad := by linarith
    obtain ⟨G, hG⟩ := hg₁_sob_U₂' i
    refine ⟨fun ab y => G ab (y + !₂[0, sign * (L.1 - L₀.1)]), fun ab hab => ?_⟩
    have h1 := chartWeakDerivWord_translate' !₂[0, sign * (L.1 - L₀.1)] (chartDirectionWord ab)
      (chartWeakDerivWord_restrict' hsub (chartDirectionWord ab) (hG ab hab).1)
    have hmp : MeasurePreserving (· + !₂[0, sign * (L.1 - L₀.1)])
        (volume.restrict U₁) (volume.restrict ((· + !₂[0, sign * (L.1 - L₀.1)]) '' U₁)) := by
      refine ⟨(measurableEmbedding_addRight _).measurable, ?_⟩
      ext s hs
      rw [Measure.map_apply (measurable_add_const _) hs,
        Measure.restrict_apply (measurable_add_const _ hs),
        Measure.restrict_apply hs, ← measure_preimage_add_right volume !₂[0, sign * (L.1 - L₀.1)] (s ∩ _)]
      congr 1; ext y; simp
    exact ⟨h1, ((hG ab hab).2.mono_measure (Measure.restrict_mono hsub le_rfl)).comp_measurePreserving hmp⟩
  -- Build the coordinate map `v₀(y) = m_side.stage.map.coord P.base P.frame (y + !₂[0, sign * L₀])`
  let v₀ : PlaneCoord → Fin P.dim → ℝ := fun y =>
    m_side.stage.map.coord P.base P.frame (y + !₂[0, sign * L₀.1])
  have hv₀_sob_U₂' : ∀ i : Fin P.dim, IsChartSobolev U₂' (k - 1) 2 (fun y => v₀ y i) := by
    intro i
    have hvV := m_side.stage.weighted.1 P.base V₂' isOpen_ball P_side.isCompact_closure hV₂_patch P.dim P.frame i
    have hvV' := sob_mono hkm1_le hvV
    obtain ⟨G, hG⟩ := hvV'
    refine ⟨fun ab y => G ab (y + !₂[0, sign * L₀.1]), fun ab hab => ?_⟩
    have h1 := chartWeakDerivWord_translate' !₂[0, sign * L₀.1] (chartDirectionWord ab)
      (hshift_U₂'.symm ▸ (hG ab hab).1)
    have hmp : MeasurePreserving (· + !₂[0, sign * L₀.1]) (volume.restrict U₂') (volume.restrict V₂') := by
      rw [← hshift_U₂']
      refine ⟨(measurableEmbedding_addRight _).measurable, ?_⟩
      ext s hs
      rw [Measure.map_apply (measurable_add_const _) hs,
        Measure.restrict_apply (measurable_add_const _ hs),
        Measure.restrict_apply hs, ← measure_preimage_add_right volume !₂[0, sign * L₀.1] (s ∩ _)]
      congr 1; ext y; simp
    exact ⟨h1, (hG ab hab).2.comp_measurePreserving hmp⟩
  have hv₀_sob_U₁ : ∀ i : Fin P.dim, IsChartSobolev U₁ (k - 1) 2 (fun y => v₀ y i) := fun i =>
    sob_res isOpen_ball (subset_closure.trans hU₁_sub_U₂'.2) (hv₀_sob_U₂' i)
  -- Encode `(y 1 + sign * L₀, y 1 + sign * L, v₀ y, v₀ (y + !₂[0, sign * (L - L₀)]))`
  let baseM : T.M := P.base
  let frameE : T.E ≃L[ℝ] (Fin P.dim → ℝ) := P.frame
  let Bmat := stabBmat m_side.stage.path g.transport baseM frameE
  let Φ := stabPhi m_side.stage.path g.transport baseM frameE
  let W := stabDomain m_side.stage.path g.transport baseM frameE
  obtain ⟨hW_open, hΦ_sm⟩ := invComplexMatrix_smooth m_side.stage.path g.transport baseM frameE
  let f_L : Set.Icc Lmin Lmax → PlaneCoord → Fin (1 + 1 + P.dim + P.dim) → ℝ := fun L y =>
    stabJoin P.dim (y 1 + sign * L₀.1) (y 1 + sign * L.1) (v₀ y) (v₀ (y + !₂[0, sign * (L.1 - L₀.1)]))
  -- On the diagonal `L = L₀`, `Bmat (y 0, f_L L₀ y) = id` for `y ∈ closure U₁`
  have hBmat_diag : ∀ y ∈ closure U₁, (y 0, f_L L₀ y) ∈ W ∧ Bmat (y 0, f_L L₀ y) = ContinuousLinearMap.id ℝ _ := by
    intro y hy
    have hyU₂ : y ∈ U₂ := hU₁U₂.2 hy
    have hy_src : m_side.stage.map.outward true (y + !₂[0, sign * L₀.1]) ∈ (extChartAt T.I baseM).source := by
      rw [← (hside_eq L₀ y hyU₂).1]
      exact hU3_in (subset_closure hyU₂)
    have h0v : y + !₂[0, sign * (L₀.1 - L₀.1)] = y := by ext j; fin_cases j <;> simp
    have hsp : stabSplit P.dim (f_L L₀ y) = (y 1 + sign * L₀.1, y 1 + sign * L₀.1, v₀ y, v₀ y) := by
      simp only [f_L, h0v, stabSplit_join]
    have hw_eq : frameE.symm (v₀ y) = extChartAt T.I baseM (m_side.stage.map.outward true (y + !₂[0, sign * L₀.1])) :=
      frameE.symm_apply_apply _
    have hw_tgt : frameE.symm (v₀ y) ∈ (extChartAt T.I baseM).target := by
      rw [hw_eq]; exact (extChartAt T.I baseM).map_source hy_src
    have hq_eq : (extChartAt T.I baseM).symm (frameE.symm (v₀ y)) =
        m_side.stage.map.outward true (y + !₂[0, sign * L₀.1]) := by
      rw [hw_eq]; exact (extChartAt T.I baseM).left_inv hy_src
    have hB_id : Bmat (y 0, f_L L₀ y) = ContinuousLinearMap.id ℝ (Fin P.dim → ℝ) := by
      ext a i
      simp only [Bmat, stabBmat, hsp, hq_eq, g.transport.map_diag, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearEquiv.coe_coe]
      have hP1 : (T.toCoords baseM (m_side.stage.map.outward true (y + !₂[0, sign * L₀.1]))).comp
          (T.fromCoords baseM (m_side.stage.map.outward true (y + !₂[0, sign * L₀.1]))) =
          ContinuousLinearMap.id ℝ T.E := toCoords_comp_fromCoords baseM _ hy_src
      have hP_id : ∀ u : Fin P.dim → ℝ,
          frameE (T.toCoords baseM (m_side.stage.map.outward true (y + !₂[0, sign * L₀.1]))
            (T.fromCoords baseM (m_side.stage.map.outward true (y + !₂[0, sign * L₀.1])) (frameE.symm u))) = u := by
        intro u
        have := DFunLike.congr_fun hP1 (frameE.symm u)
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at this
        rw [this, frameE.apply_symm_apply]
      have hJsq : ∀ u : Fin P.dim → ℝ,
          frameE (floerChartJ (m_side.stage.path.J (y 1 + sign * L₀.1)) baseM (frameE.symm (v₀ y))
            (frameE.symm (frameE (floerChartJ (m_side.stage.path.J (y 1 + sign * L₀.1)) baseM
              (frameE.symm (v₀ y)) (frameE.symm u))))) = -u := by
        intro u
        rw [frameE.symm_apply_apply, floerChartJ_apply, floerChartJ_apply, hq_eq]
        have hft : T.fromCoords baseM (m_side.stage.map.outward true (y + !₂[0, sign * L₀.1]))
            (T.toCoords baseM (m_side.stage.map.outward true (y + !₂[0, sign * L₀.1]))
              ((m_side.stage.path.J (y 1 + sign * L₀.1)).endo
                (m_side.stage.map.outward true (y + !₂[0, sign * L₀.1]))
                (T.fromCoords baseM (m_side.stage.map.outward true (y + !₂[0, sign * L₀.1]))
                  (frameE.symm u)))) =
            (m_side.stage.path.J (y 1 + sign * L₀.1)).endo
              (m_side.stage.map.outward true (y + !₂[0, sign * L₀.1]))
              (T.fromCoords baseM (m_side.stage.map.outward true (y + !₂[0, sign * L₀.1]))
                (frameE.symm u)) :=
          DFunLike.congr_fun (fromCoords_comp_toCoords baseM
            (m_side.stage.map.outward true (y + !₂[0, sign * L₀.1])) hy_src) _
        rw [hft, (m_side.stage.path.J (y 1 + sign * L₀.1)).sq _ _, map_neg, map_neg, hP_id]
      rw [hP_id, hP_id, hJsq]
      simp only [Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, Pi.add_apply, smul_eq_mul, sub_neg_eq_add]
      ring
    refine ⟨?_, hB_id⟩
    show frameE.symm (stabSplit P.dim (f_L L₀ y)).2.2.1 ∈ (extChartAt T.I baseM).target ∧
         frameE.symm (stabSplit P.dim (f_L L₀ y)).2.2.2 ∈ (extChartAt T.I baseM).target ∧
         ((extChartAt T.I baseM).symm (frameE.symm (stabSplit P.dim (f_L L₀ y)).2.2.1),
          (extChartAt T.I baseM).symm (frameE.symm (stabSplit P.dim (f_L L₀ y)).2.2.2)) ∈ g.transport.diagNbhd ∧
         IsUnit (Bmat (y 0, f_L L₀ y))
    rw [hB_id, hsp, hq_eq]
    exact ⟨hw_tgt, hw_tgt, g.transport.diag_mem _, isUnit_one⟩
  -- Compact subset `K ⊆ W` containing `(y 0, f_L L y)` for `y ∈ closure U₁` and `L` near `L₀`
  have hv₀_cont_U₂' : ContinuousOn v₀ U₂' := by
    have hm_cont : Continuous (fun y : PlaneCoord => m_side.stage.map.outward true (y + !₂[0, sign * L₀.1])) :=
      (Tube.outward_cont m_side.stage.map true).comp (continuous_id.add continuous_const)
    refine frameE.continuous.comp_continuousOn ((continuousOn_extChartAt baseM).comp hm_cont.continuousOn ?_)
    intro y hy
    have hyV : y + !₂[0, sign * L₀.1] ∈ closure V₂' := subset_closure (hshift_U₂' ▸ ⟨y, hy, rfl⟩)
    exact hV₂_patch hyV
  have hjoin_cont : Continuous (fun q : ℝ × ℝ × (Fin P.dim → ℝ) × (Fin P.dim → ℝ) =>
      stabJoin P.dim q.1 q.2.1 q.2.2.1 q.2.2.2) := by
    refine continuous_pi fun j => ?_
    refine Fin.addCases ?_ ?_ j
    · intro j1
      refine Fin.addCases ?_ ?_ j1
      · intro j2
        refine Fin.addCases ?_ ?_ j2
        · intro _; simp only [stabJoin, Fin.addCases_left]; exact continuous_fst
        · intro _; simp only [stabJoin, Fin.addCases_left, Fin.addCases_right]
          exact continuous_fst.comp continuous_snd
      · intro i; simp only [stabJoin, Fin.addCases_left, Fin.addCases_right]
        exact (continuous_apply i).comp (continuous_fst.comp (continuous_snd.comp continuous_snd))
    · intro i; simp only [stabJoin, Fin.addCases_right]
      exact (continuous_apply i).comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
  have hf₀_cont_cl : ContinuousOn (fun y : PlaneCoord => (y 0, f_L L₀ y)) (closure U₁) := by
    have h0v : ∀ y : PlaneCoord, y + !₂[0, sign * (L₀.1 - L₀.1)] = y := fun y => by ext j; fin_cases j <;> simp
    have hcont_v : ContinuousOn v₀ (closure U₁) := hv₀_cont_U₂'.mono hU₁_sub_U₂'.2
    have harg : ContinuousOn (fun y : PlaneCoord => (y 1 + sign * L₀.1, y 1 + sign * L₀.1, v₀ y, v₀ y)) (closure U₁) :=
      (((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.add continuous_const).continuousOn.prod
        (((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.add continuous_const).continuousOn.prod
          (hcont_v.prod hcont_v)))
    refine ((EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.continuousOn.prod
      (hjoin_cont.comp_continuousOn harg)).congr fun y _ => ?_
    simp only [f_L, h0v]; rfl
  let K₀ : Set (ℝ × (Fin (1 + 1 + P.dim + P.dim) → ℝ)) := (fun y => (y 0, f_L L₀ y)) '' closure U₁
  have hK₀_cpt : IsCompact K₀ := hU₁U₂.1.image_of_continuousOn hf₀_cont_cl
  have hK₀_sub : K₀ ⊆ W := by rintro _ ⟨y, hy, rfl⟩; exact (hBmat_diag y hy).1
  obtain ⟨δK, hδK, hδK_sub⟩ := hK₀_cpt.exists_cthickening_subset_open hW_open hK₀_sub
  let K : Set (ℝ × (Fin (1 + 1 + P.dim + P.dim) → ℝ)) := Metric.cthickening (δK / 2) K₀
  have hKc : IsCompact K := hK₀_cpt.cthickening
  have hKW : K ⊆ W := (Metric.cthickening_mono (half_le_self hδK.le) K₀).trans hδK_sub
  -- Joint continuity of `(L, y) ↦ (y 0, f_L L y)` on `{L₀} × closure U₁` gives `(y 0, f_L L y) ∈ K` eventually
  have hf_joint_ev : ∀ᶠ L : Set.Icc Lmin Lmax in 𝓝 L₀,
      ContinuousOn (f_L L) U₁ ∧ ∀ y ∈ U₁, (y 0, f_L L y) ∈ K := by
    have hcont_joint : ∀ y ∈ closure U₁,
        ContinuousAt (fun z : Set.Icc Lmin Lmax × PlaneCoord => (z.2 0, f_L z.1 z.2)) (L₀, y) := by
      intro y hy
      have hyU₂' : y ∈ U₂' := hU₁_sub_U₂'.2 hy
      have hsum_at : ContinuousAt (fun z : Set.Icc Lmin Lmax × PlaneCoord =>
          z.2 + !₂[0, sign * (z.1.1 - L₀.1)]) (L₀, y) :=
        continuous_snd.continuousAt.add (hshift_cont.continuousAt.comp continuous_fst.continuousAt)
      have h0v : y + !₂[0, sign * (L₀.1 - L₀.1)] = y := by ext j; fin_cases j <;> simp
      have hv_shift : ContinuousAt (fun z : Set.Icc Lmin Lmax × PlaneCoord =>
          v₀ (z.2 + !₂[0, sign * (z.1.1 - L₀.1)])) (L₀, y) :=
        (hv₀_cont_U₂'.continuousAt (isOpen_ball.mem_nhds (h0v.symm ▸ hyU₂'))).comp hsum_at
      have hv_stat : ContinuousAt (fun z : Set.Icc Lmin Lmax × PlaneCoord => v₀ z.2) (L₀, y) :=
        ContinuousAt.comp (g := v₀) (hv₀_cont_U₂'.continuousAt (isOpen_ball.mem_nhds hyU₂'))
          continuous_snd.continuousAt
      have hs1 : ContinuousAt (fun z : Set.Icc Lmin Lmax × PlaneCoord => z.2 1 + sign * L₀.1) (L₀, y) :=
        (((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.comp continuous_snd).add continuous_const).continuousAt
      have hs2 : ContinuousAt (fun z : Set.Icc Lmin Lmax × PlaneCoord => z.2 1 + sign * z.1.1) (L₀, y) :=
        (((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.comp continuous_snd).add
          (continuous_const.mul (continuous_subtype_val.comp continuous_fst))).continuousAt
      exact (((EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.comp continuous_snd).continuousAt).prod
        (hjoin_cont.continuousAt.comp (hs1.prod (hs2.prod (hv_stat.prod hv_shift))))
    have hev_K : ∀ᶠ L : Set.Icc Lmin Lmax in 𝓝 L₀, ∀ y ∈ closure U₁, (y 0, f_L L y) ∈ K := by
      refine hU₁U₂.1.eventually_forall_of_forall_eventually fun y hy => ?_
      have hmem : (y 0, f_L L₀ y) ∈ Metric.thickening (δK / 2) K₀ :=
        Metric.self_subset_thickening (half_pos hδK) K₀ ⟨y, hy, rfl⟩
      exact ((hcont_joint y hy).eventually (Metric.isOpen_thickening.mem_nhds hmem)).mono fun _ h =>
        Metric.thickening_subset_cthickening _ _ h
    have hev_r : ∀ᶠ L : Set.Icc Lmin Lmax in 𝓝 L₀, |sign * (L.1 - L₀.1)| < rad / 4 := by
      have hcont : Continuous (fun L : Set.Icc Lmin Lmax => |sign * (L.1 - L₀.1)|) :=
        continuous_abs.comp (continuous_const.mul (continuous_subtype_val.sub continuous_const))
      have h0 : |sign * (L₀.1 - L₀.1)| < rad / 4 := by simp [div_pos hrad (by norm_num : (0 : ℝ) < 4)]
      exact hcont.continuousAt.eventually (Iio_mem_nhds h0)
    filter_upwards [hev_K, hev_r] with L hLK hLr
    refine ⟨?_, fun y hy => hLK y (subset_closure hy)⟩
    have hsub : ∀ y ∈ U₁, y + !₂[0, sign * (L.1 - L₀.1)] ∈ U₂' := fun y hy => by
      have h1 : ‖y - z₀‖ < 2 * rad := by simpa [U₁, Metric.mem_ball, dist_eq_norm] using hy
      have h2 : ‖(!₂[0, sign * (L.1 - L₀.1)] : PlaneCoord)‖ = |sign * (L.1 - L₀.1)| := by
        rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two, Real.sqrt_sq_eq_abs]
      change dist (y + !₂[0, sign * (L.1 - L₀.1)]) z₀ < 5 / 2 * rad
      rw [dist_eq_norm, show y + !₂[0, sign * (L.1 - L₀.1)] - z₀ =
        (y - z₀) + !₂[0, sign * (L.1 - L₀.1)] by abel]
      linarith [norm_add_le (y - z₀) !₂[0, sign * (L.1 - L₀.1)]]
    have hvc : ContinuousOn (fun y => v₀ (y + !₂[0, sign * (L.1 - L₀.1)])) U₁ :=
      hv₀_cont_U₂'.comp (continuous_id.add continuous_const).continuousOn hsub
    exact hjoin_cont.comp_continuousOn
      ((((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.add continuous_const).continuousOn).prod
        ((((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.add continuous_const).continuousOn).prod
          ((hv₀_cont_U₂'.mono (subset_closure.trans hU₁_sub_U₂'.2)).prod hvc)))
  -- `f_L L → f_L L₀` in `W^{k-1,2}(U₁)`
  have hf₀_sob : ∀ j : Fin (1 + 1 + P.dim + P.dim), IsChartSobolev U₁ (k - 1) 2 (fun y => f_L L₀ y j) := by
    have h0v : ∀ y : PlaneCoord, y + !₂[0, sign * (L₀.1 - L₀.1)] = y := fun y => by ext j; fin_cases j <;> simp
    intro j
    refine Fin.addCases ?_ ?_ j
    · intro j1
      refine Fin.addCases ?_ ?_ j1
      · intro j2
        refine Fin.addCases ?_ ?_ j2
        · intro _; simp only [f_L, stabJoin, Fin.addCases_left]
          exact smooth_sob isOpen_ball hU₁U₂.1
            ((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff.add contDiff_const) _
        · intro _; simp only [f_L, stabJoin, Fin.addCases_left, Fin.addCases_right]
          exact smooth_sob isOpen_ball hU₁U₂.1
            ((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff.add contDiff_const) _
      · intro i; simp only [f_L, stabJoin, Fin.addCases_left, Fin.addCases_right]
        exact hv₀_sob_U₁ i
    · intro i; simp only [f_L, stabJoin, Fin.addCases_right, h0v]
      exact hv₀_sob_U₁ i
  have hf_sum_tend : Tendsto (fun L : Set.Icc Lmin Lmax =>
      ∑ j : Fin (1 + 1 + P.dim + P.dim),
        chartSobolevENorm U₁ (k - 1) 2 (fun y => f_L L y j - f_L L₀ y j)) (𝓝 L₀) (𝓝 0) := by
    suffices hcoord : ∀ j : Fin (1 + 1 + P.dim + P.dim),
        Tendsto (fun L : Set.Icc Lmin Lmax =>
          chartSobolevENorm U₁ (k - 1) 2 (fun y => f_L L y j - f_L L₀ y j)) (𝓝 L₀) (𝓝 0) by
      simpa only [Finset.sum_const_zero] using tendsto_finset_sum Finset.univ fun j _ => hcoord j
    intro j
    refine Fin.addCases ?_ ?_ j
    · intro j1
      refine Fin.addCases ?_ ?_ j1
      · intro j2
        refine Fin.addCases ?_ ?_ j2
        · intro _
          refine tendsto_const_nhds.congr fun L => ?_
          symm
          refine (Topo.enorm_congr (Eventually.of_forall fun y => ?_)).trans (Topo.enorm_zero U₁)
          simp only [f_L, stabJoin, Fin.addCases_left, sub_self]
        · intro i0
          fin_cases i0
          have hc_tend : Tendsto (fun L : Set.Icc Lmin Lmax => sign * (L.1 - L₀.1)) (𝓝 L₀) (𝓝 0) := by
            have h0 : sign * (L₀.1 - L₀.1) = 0 := by ring
            rw [← h0]
            exact (continuous_const.mul (continuous_subtype_val.sub continuous_const)).continuousAt
          refine (chartSobolevENorm_const_tendsto U₁ isOpen_ball hU₁U₂.1 (k - 1)
            (fun L => sign * (L.1 - L₀.1)) hc_tend).congr fun L => ?_
          refine Topo.enorm_congr (Eventually.of_forall fun y => ?_)
          simp only [f_L, stabJoin, Fin.addCases_left, Fin.addCases_right]
          ring
      · intro i
        refine tendsto_const_nhds.congr fun L => ?_
        symm
        refine (Topo.enorm_congr (Eventually.of_forall fun y => ?_)).trans (Topo.enorm_zero U₁)
        simp only [f_L, stabJoin, Fin.addCases_left, Fin.addCases_right, sub_self]
    · intro i
      have htr := (tendsto_chartSobolevENorm_translate isOpen_ball isOpen_ball hU₁_sub_U₂'.1
        hU₁_sub_U₂'.2 (hv₀_sob_U₂' i)).comp hshift_tend
      refine htr.congr' (Eventually.of_forall fun L => ?_)
      refine Topo.enorm_congr (Eventually.of_forall fun y => ?_)
      have h0v : y + !₂[0, sign * (L₀.1 - L₀.1)] = y := by ext j; fin_cases j <;> simp
      simp only [f_L, stabJoin, Fin.addCases_right, h0v]
  -- Pointwise algebraic identity on `P.region`
  have hev_patch_L : ∀ᶠ L : Set.Icc Lmin Lmax in 𝓝 L₀,
      ∀ y ∈ closure U₁, (d L).glued.stage.map.outward true y ∈ (extChartAt T.I baseM).source := by
    have hcont_out := continuous_preglue_outward htube d hd
    refine hU₁U₂.1.eventually_forall_of_forall_eventually fun y hy => ?_
    exact (hcont_out.continuousAt (x := (L₀, y))).eventually
      ((isOpen_extChartAt_source baseM).mem_nhds (hU3_in (subset_closure (hU₁U₂.2 hy))))
  have hpoint_eq : ∀ᶠ L : Set.Icc Lmin Lmax in 𝓝 L₀, ∀ y ∈ P.region,
      P.expr (fun w =>
        ((tgtInvMap d hd L₀ g hγU L w).comp (η (w + !₂[0, sign * L.1])) -
          η (w + !₂[0, sign * L₀.1])) (planeDir dir)) y =
      (Φ (y 0, f_L L y) - Φ (y 0, f_L L₀ y)) (h_L L y - g₁ y) +
      (h_L L y - g₁ y) +
      (Φ (y 0, f_L L y) - Φ (y 0, f_L L₀ y)) (g₁ y) := by
    filter_upwards [hf_joint_ev, hev_patch_L] with L hLK hLpatch y hy
    have hyU₁ : y ∈ U₁ := hPU₁.2 (subset_closure hy)
    have hyU₂ : y ∈ U₂ := hU₁_sub_U₂ hyU₁
    have hΦ₀ : Φ (y 0, f_L L₀ y) = ContinuousLinearMap.id ℝ (Fin P.dim → ℝ) := by
      have hB := (hBmat_diag y (subset_closure hyU₁)).2
      dsimp only [Bmat] at hB
      dsimp only [Φ, stabPhi]
      rw [hB]
      change Ring.inverse (1 : (Fin P.dim → ℝ) →L[ℝ] (Fin P.dim → ℝ)) = 1
      exact Ring.inverse_one _
    have hsum_eq : (Φ (y 0, f_L L y) - Φ (y 0, f_L L₀ y)) (h_L L y - g₁ y) +
        (h_L L y - g₁ y) + (Φ (y 0, f_L L y) - Φ (y 0, f_L L₀ y)) (g₁ y) =
        Φ (y 0, f_L L y) (h_L L y) - g₁ y := by
      rw [hΦ₀]
      simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply, map_sub]
      abel
    rw [hsum_eq]
    have hspL : stabSplit P.dim (f_L L y) =
        (y 1 + sign * L₀.1, y 1 + sign * L.1, v₀ y, v₀ (y + !₂[0, sign * (L.1 - L₀.1)])) :=
      stabSplit_join P.dim _ _ _ _
    have hshift_sum : y + !₂[0, sign * (L.1 - L₀.1)] + !₂[0, sign * L₀.1] = y + !₂[0, sign * L.1] := by
      ext j; fin_cases j <;> simp; ring
    have huL_eq : (d L).glued.stage.map.outward true y =
        m_side.stage.map.outward true (y + !₂[0, sign * L.1]) := (hside_eq L y hyU₂).1
    have hu0_eq : (d L₀).glued.stage.map.outward true y =
        m_side.stage.map.outward true (y + !₂[0, sign * L₀.1]) := (hside_eq L₀ y hyU₂).1
    have hJL_eq : (d L).glued.stage.path.J (y 1) = m_side.stage.path.J (y 1 + sign * L.1) :=
      (hside_eq L y hyU₂).2
    have hJ0_eq : (d L₀).glued.stage.path.J (y 1) = m_side.stage.path.J (y 1 + sign * L₀.1) :=
      (hside_eq L₀ y hyU₂).2
    have hu0_src : (d L₀).glued.stage.map.outward true y ∈ (extChartAt T.I baseM).source :=
      hU3_in (subset_closure hyU₂)
    have huL_src : (d L).glued.stage.map.outward true y ∈ (extChartAt T.I baseM).source :=
      hLpatch y (subset_closure hyU₁)
    set q₁ : T.M := (d L₀).glued.stage.map.outward true y
    set q₂ : T.M := (d L).glued.stage.map.outward true y
    have hq₁_val : (extChartAt T.I baseM).symm (frameE.symm (v₀ y)) = q₁ := by
      change (extChartAt T.I baseM).symm (frameE.symm (frameE (extChartAt T.I baseM
        (m_side.stage.map.outward true (y + !₂[0, sign * L₀.1]))))) = q₁
      rw [frameE.symm_apply_apply, ← hu0_eq]
      exact (extChartAt T.I baseM).left_inv hu0_src
    have hq₂_val : (extChartAt T.I baseM).symm (frameE.symm (v₀ (y + !₂[0, sign * (L.1 - L₀.1)]))) = q₂ := by
      change (extChartAt T.I baseM).symm (frameE.symm (frameE (extChartAt T.I baseM
        (m_side.stage.map.outward true (y + !₂[0, sign * (L.1 - L₀.1)] + !₂[0, sign * L₀.1]))))) = q₂
      rw [frameE.symm_apply_apply, hshift_sum, ← huL_eq]
      exact (extChartAt T.I baseM).left_inv huL_src
    set σt : T.E ≃L[ℝ] T.E := g.toTrivialization.tgtTransport ⟨(preglueStage d hd L).includeData, hγU L⟩ y
    have hσt_eq : (σt : T.E →L[ℝ] T.E) =
        g.transport.complexMap (m_side.stage.path.J (y 1 + sign * L₀.1))
          (m_side.stage.path.J (y 1 + sign * L.1)) q₁ q₂ := by
      ext v
      have h1 := g.tgtTransport_eq ⟨(preglueStage d hd L).includeData, hγU L⟩ y v
      change σt v = g.transport.complexMap ((d L₀).glued.stage.path.J (y 1))
        ((d L).glued.stage.path.J (y 1)) q₁ q₂ v at h1
      rw [hJ0_eq, hJL_eq] at h1
      exact h1
    let toF₁ : T.E ≃L[ℝ] (Fin P.dim → ℝ) :=
      ContinuousLinearEquiv.equivOfInverse
        (frameE.toContinuousLinearMap.comp (T.toCoords baseM q₁))
        ((T.fromCoords baseM q₁).comp frameE.symm.toContinuousLinearMap)
        (fun v => by
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
            frameE.symm_apply_apply]
          exact DFunLike.congr_fun (fromCoords_comp_toCoords baseM q₁ hu0_src) v)
        (fun u => by
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
          have := DFunLike.congr_fun (toCoords_comp_fromCoords baseM q₁ hu0_src) (frameE.symm u)
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at this
          rw [this, frameE.apply_symm_apply])
    let toF₂ : T.E ≃L[ℝ] (Fin P.dim → ℝ) :=
      ContinuousLinearEquiv.equivOfInverse
        (frameE.toContinuousLinearMap.comp (T.toCoords baseM q₂))
        ((T.fromCoords baseM q₂).comp frameE.symm.toContinuousLinearMap)
        (fun v => by
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
            frameE.symm_apply_apply]
          exact DFunLike.congr_fun (fromCoords_comp_toCoords baseM q₂ huL_src) v)
        (fun u => by
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
          have := DFunLike.congr_fun (toCoords_comp_fromCoords baseM q₂ huL_src) (frameE.symm u)
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at this
          rw [this, frameE.apply_symm_apply])
    let eB : (Fin P.dim → ℝ) ≃L[ℝ] (Fin P.dim → ℝ) := (toF₁.symm.trans σt).trans toF₂
    have hB_eq : Bmat (y 0, f_L L y) = (eB : (Fin P.dim → ℝ) →L[ℝ] (Fin P.dim → ℝ)) := by
      ext u i
      simp only [Bmat, stabBmat, hspL, hq₁_val, hq₂_val, eB, toF₁, toF₂,
        ContinuousLinearEquiv.trans_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
        ContinuousLinearEquiv.coe_coe]
      change ((1 / 2 : ℝ) • (frameE (T.toCoords baseM q₂ (g.transport.map q₁ q₂ (T.fromCoords baseM q₁ (frameE.symm u)))) -
        frameE (floerChartJ (m_side.stage.path.J (y 1 + sign * L.1)) baseM
          (frameE.symm (v₀ (y + !₂[0, sign * (L.1 - L₀.1)])))
          (frameE.symm (frameE (T.toCoords baseM q₂ (g.transport.map q₁ q₂ (T.fromCoords baseM q₁
            (frameE.symm (frameE (floerChartJ (m_side.stage.path.J (y 1 + sign * L₀.1)) baseM
              (frameE.symm (v₀ y)) (frameE.symm u)))))))))))) i =
        frameE (T.toCoords baseM q₂ (σt (T.fromCoords baseM q₁ (frameE.symm u)))) i
      have h1 : σt (T.fromCoords baseM q₁ (frameE.symm u)) =
          g.transport.complexMap (m_side.stage.path.J (y 1 + sign * L₀.1))
            (m_side.stage.path.J (y 1 + sign * L.1)) q₁ q₂ (T.fromCoords baseM q₁ (frameE.symm u)) :=
        DFunLike.congr_fun hσt_eq _
      rw [h1]
      unfold FloerRealTransport.complexMap
      simp only [frameE.symm_apply_apply, floerChartJ_apply]
      rw [hq₁_val, hq₂_val]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.sub_apply, _root_.map_smul, map_sub]
      have hft1 : T.fromCoords baseM q₁ (T.toCoords baseM q₁
          ((m_side.stage.path.J (y 1 + sign * L₀.1)).endo q₁ (T.fromCoords baseM q₁ (frameE.symm u)))) =
          (m_side.stage.path.J (y 1 + sign * L₀.1)).endo q₁ (T.fromCoords baseM q₁ (frameE.symm u)) :=
        DFunLike.congr_fun (fromCoords_comp_toCoords baseM q₁ hu0_src) _
      have hft2 : T.fromCoords baseM q₂ (T.toCoords baseM q₂
          (g.transport.map q₁ q₂ ((m_side.stage.path.J (y 1 + sign * L₀.1)).endo q₁
            (T.fromCoords baseM q₁ (frameE.symm u))))) =
          g.transport.map q₁ q₂ ((m_side.stage.path.J (y 1 + sign * L₀.1)).endo q₁
            (T.fromCoords baseM q₁ (frameE.symm u))) :=
        DFunLike.congr_fun (fromCoords_comp_toCoords baseM q₂ huL_src) _
      rw [hft1, hft2]; rfl
    have hΦ_eq : Φ (y 0, f_L L y) = (eB.symm : (Fin P.dim → ℝ) →L[ℝ] (Fin P.dim → ℝ)) := by
      change Ring.inverse (Bmat (y 0, f_L L y)) = _
      rw [hB_eq]
      let u : ((Fin P.dim → ℝ) →L[ℝ] (Fin P.dim → ℝ))ˣ :=
        { val := (eB : (Fin P.dim → ℝ) →L[ℝ] (Fin P.dim → ℝ))
          inv := (eB.symm : (Fin P.dim → ℝ) →L[ℝ] (Fin P.dim → ℝ))
          val_inv := by ext w; simp [ContinuousLinearMap.mul_def]
          inv_val := by ext w; simp [ContinuousLinearMap.mul_def] }
      exact Ring.inverse_unit u
    rw [hΦ_eq]
    have hh_eq : h_L L y = toF₂ (η (y + !₂[0, sign * L.1]) (planeDir dir)) := by
      dsimp only [h_L, g₁, P_side, FloerPatch.expr, toF₂]
      rw [hshift_sum]
      change frameE (T.toCoords baseM (m_side.stage.map.outward true (y + !₂[0, sign * L.1]))
        (η (y + !₂[0, sign * L.1]) (planeDir dir))) =
        frameE (T.toCoords baseM q₂ (η (y + !₂[0, sign * L.1]) (planeDir dir)))
      rw [← huL_eq]
    have hg_eq : g₁ y = toF₁ (η (y + !₂[0, sign * L₀.1]) (planeDir dir)) := by
      dsimp only [g₁, P_side, FloerPatch.expr, toF₁]
      change frameE (T.toCoords baseM (m_side.stage.map.outward true (y + !₂[0, sign * L₀.1]))
        (η (y + !₂[0, sign * L₀.1]) (planeDir dir))) =
        frameE (T.toCoords baseM q₁ (η (y + !₂[0, sign * L₀.1]) (planeDir dir)))
      rw [← hu0_eq]
    rw [hh_eq, hg_eq]
    simp only [ContinuousLinearEquiv.coe_coe]
    have heB_apply : eB.symm (toF₂ (η (y + !₂[0, sign * L.1]) (planeDir dir))) =
        toF₁ (σt.symm (η (y + !₂[0, sign * L.1]) (planeDir dir))) := by
      simp [eB]
    rw [heB_apply, ← map_sub]
    rfl
  -- Combine the three terms via `local_continuity` + `hh_tend`
  rw [Metric.tendsto_nhds]
  intro ε hε
  set R_f : ℝ≥0∞ := ∑ j : Fin (1 + 1 + P.dim + P.dim),
    chartSobolevENorm U₁ (k - 1) 2 (fun y => f_L L₀ y j)
  have hRf_ne : R_f ≠ ⊤ := ENNReal.sum_ne_top.2 fun j _ => enorm_ne isOpen_ball (hf₀_sob j)
  set N_g : ℝ≥0∞ := ∑ i : Fin P.dim, chartSobolevENorm U₁ (k - 1) 2 (fun y => g₁ y i)
  have hNg_ne : N_g ≠ ⊤ := ENNReal.sum_ne_top.2 fun i _ => enorm_ne isOpen_ball (hg₁_sob_U₁ i)
  set ε₁ : ℝ := ε / (3 * (N_g.toReal + 1))
  have hε₁ : 0 < ε₁ := div_pos hε (by positivity)
  obtain ⟨η₁, hη₁, hloc₁⟩ := local_continuity (1 + 1 + P.dim + P.dim) P.dim P.dim (k - 1) hk4
    U₁ P.region isOpen_ball P.isOpen_region hPU₁ W K hW_open hKc hKW Φ hΦ_sm R_f hRf_ne ε₁ hε₁
  obtain ⟨η₂, hη₂, hloc₂⟩ := local_continuity (1 + 1 + P.dim + P.dim) P.dim P.dim (k - 1) hk4
    U₁ P.region isOpen_ball P.isOpen_region hPU₁ W K hW_open hKc hKW Φ hΦ_sm R_f hRf_ne 1 one_pos
  have hev_f1 := (ENNReal.tendsto_nhds_zero.1 hf_sum_tend) (ENNReal.ofReal (min η₁ η₂))
    (ENNReal.ofReal_pos.2 (lt_min hη₁ hη₂))
  have hh_sum_tend : Tendsto (fun L : Set.Icc Lmin Lmax =>
      ∑ i : Fin P.dim, chartSobolevENorm U₁ (k - 1) 2 (fun y => h_L L y i - g₁ y i)) (𝓝 L₀) (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finset_sum Finset.univ fun i _ => hh_tend i
  have hev_h := (ENNReal.tendsto_nhds_zero.1 hh_sum_tend) (ENNReal.ofReal (ε / 3))
    (ENNReal.ofReal_pos.2 (by positivity))
  have hf₀_cont_U₁ : ContinuousOn (f_L L₀) U₁ :=
    continuous_snd.comp_continuousOn (hf₀_cont_cl.mono subset_closure)
  have hf₀_K_U₁ : ∀ y ∈ U₁, (y 0, f_L L₀ y) ∈ K := fun y hy =>
    Metric.self_subset_cthickening (δ := δK / 2) _ ⟨y, subset_closure hy, rfl⟩
  filter_upwards [hf_joint_ev, hh_sob_ev, hpoint_eq, hev_f1, hev_h] with L hLK hhsob hpt hfL hhL
  have hres1 := hloc₁ (f_L L) (f_L L₀) g₁ hLK.1 hf₀_cont_U₁ hLK.2 hf₀_K_U₁ le_rfl
    (hfL.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))) hg₁_sob_U₁
  have hhdiff_sob : ∀ i : Fin P.dim, IsChartSobolev U₁ (k - 1) 2 (fun y => h_L L y i - g₁ y i) :=
    fun i => sob_sub isOpen_ball (hhsob i) (hg₁_sob_U₁ i)
  have hres2 := hloc₂ (f_L L) (f_L L₀) (fun y => h_L L y - g₁ y) hLK.1 hf₀_cont_U₁ hLK.2 hf₀_K_U₁ le_rfl
    (hfL.trans (ENNReal.ofReal_le_ofReal (min_le_right _ _))) hhdiff_sob
  have hterm3_sob : ∀ i : Fin P.dim, IsChartSobolev P.region (k - 1) 2 (fun y => h_L L y i - g₁ y i) :=
    fun i => sob_res P.isOpen_region (subset_closure.trans hPU₁.2) (hhdiff_sob i)
  have hterm3_le : (∑ i : Fin P.dim, chartSobolevENorm P.region (k - 1) 2 (fun y => h_L L y i - g₁ y i)) ≤
      ∑ i : Fin P.dim, chartSobolevENorm U₁ (k - 1) 2 (fun y => h_L L y i - g₁ y i) :=
    Finset.sum_le_sum fun i _ =>
      enorm_res isOpen_ball P.isOpen_region (subset_closure.trans hPU₁.2) (hhdiff_sob i)
  have hsum_enorm : (∑ i : Fin P.dim, chartSobolevENorm P.region (k - 1) 2
      (fun y => P.expr (fun w =>
        ((tgtInvMap d hd L₀ g hγU L w).comp (η (w + !₂[0, sign * L.1])) -
          η (w + !₂[0, sign * L₀.1])) (planeDir dir)) y i)) < ENNReal.ofReal ε := by
    have hle_sum : (∑ i : Fin P.dim, chartSobolevENorm P.region (k - 1) 2
        (fun y => P.expr (fun w =>
          ((tgtInvMap d hd L₀ g hγU L w).comp (η (w + !₂[0, sign * L.1])) -
            η (w + !₂[0, sign * L₀.1])) (planeDir dir)) y i)) ≤
        (∑ i : Fin P.dim, chartSobolevENorm P.region (k - 1) 2
          (fun y => (Φ (y 0, f_L L y) - Φ (y 0, f_L L₀ y)) (h_L L y - g₁ y) i)) +
        (∑ i : Fin P.dim, chartSobolevENorm P.region (k - 1) 2 (fun y => h_L L y i - g₁ y i)) +
        (∑ i : Fin P.dim, chartSobolevENorm P.region (k - 1) 2
          (fun y => (Φ (y 0, f_L L y) - Φ (y 0, f_L L₀ y)) (g₁ y) i)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have hcongr : chartSobolevENorm P.region (k - 1) 2
          (fun y => P.expr (fun w =>
            ((tgtInvMap d hd L₀ g hγU L w).comp (η (w + !₂[0, sign * L.1])) -
              η (w + !₂[0, sign * L₀.1])) (planeDir dir)) y i) =
          chartSobolevENorm P.region (k - 1) 2
            (fun y => ((Φ (y 0, f_L L y) - Φ (y 0, f_L L₀ y)) (h_L L y - g₁ y) i +
              (h_L L y i - g₁ y i)) + (Φ (y 0, f_L L y) - Φ (y 0, f_L L₀ y)) (g₁ y) i) := by
        refine Topo.enorm_congr ?_
        filter_upwards [ae_restrict_mem P.isOpen_region.measurableSet] with y hy
        exact congrFun (hpt y hy) i
      rw [hcongr]
      have h12 := enorm_add P.isOpen_region (hres2.1 i) (hterm3_sob i)
      have h123 := enorm_add P.isOpen_region (sob_add P.isOpen_region (hres2.1 i) (hterm3_sob i)) (hres1.1 i)
      exact h123.trans (add_le_add_right h12 _)
    have h1_lt : (∑ i : Fin P.dim, chartSobolevENorm P.region (k - 1) 2
        (fun y => (Φ (y 0, f_L L y) - Φ (y 0, f_L L₀ y)) (g₁ y) i)) < ENNReal.ofReal (ε / 3) := by
      refine lt_of_le_of_lt hres1.2 ?_
      change ENNReal.ofReal ε₁ * N_g < ENNReal.ofReal (ε / 3)
      rw [← ENNReal.ofReal_toReal hNg_ne, ← ENNReal.ofReal_mul hε₁.le]
      refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_
      dsimp only [ε₁]
      have h1 : N_g.toReal < N_g.toReal + 1 := lt_add_one _
      have h2 : 0 < 3 * (N_g.toReal + 1) := by positivity
      calc ε / (3 * (N_g.toReal + 1)) * N_g.toReal
          < ε / (3 * (N_g.toReal + 1)) * (N_g.toReal + 1) :=
            mul_lt_mul_of_pos_left h1 (div_pos hε h2)
        _ = ε / 3 := by field_simp [show N_g.toReal + 1 ≠ 0 by positivity]; ring
    have h2_le : (∑ i : Fin P.dim, chartSobolevENorm P.region (k - 1) 2
        (fun y => (Φ (y 0, f_L L y) - Φ (y 0, f_L L₀ y)) (h_L L y - g₁ y) i)) ≤
        ENNReal.ofReal (ε / 3) := by
      refine hres2.2.trans ?_
      simpa only [ENNReal.ofReal_one, one_mul] using hhL
    have h3_le : (∑ i : Fin P.dim, chartSobolevENorm P.region (k - 1) 2
        (fun y => h_L L y i - g₁ y i)) ≤ ENNReal.ofReal (ε / 3) := hterm3_le.trans hhL
    have htot := lt_of_le_of_lt (add_le_add_right (add_le_add h2_le h3_le) _)
      (ENNReal.add_lt_add_left (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩) h1_lt)
    have hε_eq : ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3) =
        ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; ring
    exact lt_of_le_of_lt hle_sum (hε_eq ▸ htot)
  have hnn : 0 ≤ chartSobolevNormVec P.region (k - 1) 2
      (P.expr (fun w =>
        ((tgtInvMap d hd L₀ g hγU L w).comp (η (w + !₂[0, sign * L.1])) -
          η (w + !₂[0, sign * L₀.1])) (planeDir dir))) :=
    Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  have hsum_ne : (∑ i : Fin P.dim, chartSobolevENorm P.region (k - 1) 2
      (fun y => P.expr (fun w =>
        ((tgtInvMap d hd L₀ g hγU L w).comp (η (w + !₂[0, sign * L.1])) -
          η (w + !₂[0, sign * L₀.1])) (planeDir dir)) y i)) ≠ ⊤ :=
    (hsum_enorm.trans ENNReal.ofReal_lt_top).ne
  have htoReal : chartSobolevNormVec P.region (k - 1) 2
      (P.expr (fun w =>
        ((tgtInvMap d hd L₀ g hγU L w).comp (η (w + !₂[0, sign * L.1])) -
          η (w + !₂[0, sign * L₀.1])) (planeDir dir))) =
      (∑ i : Fin P.dim, chartSobolevENorm P.region (k - 1) 2
        (fun y => P.expr (fun w =>
          ((tgtInvMap d hd L₀ g hγU L w).comp (η (w + !₂[0, sign * L.1])) -
            η (w + !₂[0, sign * L₀.1])) (planeDir dir)) y i)).toReal := by
    unfold chartSobolevNormVec chartSobolevNorm
    rw [ENNReal.toReal_sum fun i _ =>
      ne_top_of_le_ne_top hsum_ne (Finset.single_le_sum (fun _ _ => zero_le _) (Finset.mem_univ i))]
  rw [htoReal]
  have hlt := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hsum_enorm
  rwa [ENNReal.toReal_ofReal hε.le] at hlt

/-! ### Pulled-back stabilization and its continuity -/

/-- Canonical target model comparison `(d L).glued.Y ≃L[ℝ] g.Y` into the fixed trivialization fibre `g.Y`. -/
def pulledTgtEquiv {A : FloerTube q} {Lmin Lmax : ℝ}
    (d : Set.Icc Lmin Lmax → FloerGluingDiagram m₁ m₂)
    (hd : ∀ L, (d L).IsPregluing A L.1)
    (L₀ : Set.Icc Lmin Lmax)
    {U : Set (FloerParameterFiber T p r k δ)}
    (g : FloerGeometricTrivialization (preglueStage d hd L₀).includeData U)
    (hγU : ∀ L : Set.Icc Lmin Lmax, (preglueStage d hd L).includeData ∈ U)
    (L : Set.Icc Lmin Lmax) :
    (d L).glued.Y ≃L[ℝ] g.Y :=
  let hsec : FloerSectionAnalysis := FloerLinearization.proved.2.2.2.2.1
  let e_mod : (d L).glued.Y ≃L[ℝ] g.toTrivialization.Ys ⟨(preglueStage d hd L).includeData, hγU L⟩ :=
    Classical.choose (hsec.2.2.2.2.1 (d L).glued.stage.includeData.1 (d L).glued.Y
      (g.toTrivialization.Ys ⟨(preglueStage d hd L).includeData, hγU L⟩)
      (d L).glued.tgt (g.toTrivialization.tgtModel ⟨(preglueStage d hd L).includeData, hγU L⟩))
  e_mod.trans (g.toTrivialization.tgtIso ⟨(preglueStage d hd L).includeData, hγU L⟩).symm

theorem pulledTgtEquiv_rep {A : FloerTube q} {Lmin Lmax : ℝ}
    (d : Set.Icc Lmin Lmax → FloerGluingDiagram m₁ m₂)
    (hd : ∀ L, (d L).IsPregluing A L.1)
    (L₀ : Set.Icc Lmin Lmax)
    {U : Set (FloerParameterFiber T p r k δ)}
    (g : FloerGeometricTrivialization (preglueStage d hd L₀).includeData U)
    (hγU : ∀ L : Set.Icc Lmin Lmax, (preglueStage d hd L).includeData ∈ U)
    (L : Set.Icc Lmin Lmax) (y : (d L).glued.Y) (η : FloerForms (d L).glued.stage.includeData.1.raw)
    (hη : (d L).glued.tgt.rel y η) :
    g.toTrivialization.tgtRef.rel (pulledTgtEquiv d hd L₀ g hγU L y)
      (fun z =>
        (g.toTrivialization.tgtTransport ⟨(preglueStage d hd L).includeData, hγU L⟩ z).symm.toContinuousLinearMap.comp
          (η z)) := by
  let hsec : FloerSectionAnalysis := FloerLinearization.proved.2.2.2.2.1
  let hspec := Classical.choose_spec (hsec.2.2.2.2.1 (d L).glued.stage.includeData.1 (d L).glued.Y
    (g.toTrivialization.Ys ⟨(preglueStage d hd L).includeData, hγU L⟩)
    (d L).glued.tgt (g.toTrivialization.tgtModel ⟨(preglueStage d hd L).includeData, hγU L⟩))
  let w : g.Y := pulledTgtEquiv d hd L₀ g hγU L y
  obtain ⟨ζ, hζ⟩ := g.toTrivialization.tgtRef.isRealization.exists_rep w
  have hrep_L1 : (g.toTrivialization.tgtModel ⟨(preglueStage d hd L).includeData, hγU L⟩).rel
      (g.toTrivialization.tgtIso ⟨(preglueStage d hd L).includeData, hγU L⟩ w)
      (fun z => (g.toTrivialization.tgtTransport ⟨(preglueStage d hd L).includeData, hγU L⟩ z).toContinuousLinearMap.comp
        (ζ z)) :=
    g.toTrivialization.tgt_rep ⟨(preglueStage d hd L).includeData, hγU L⟩ w ζ hζ
  have hrep_L2 : (g.toTrivialization.tgtModel ⟨(preglueStage d hd L).includeData, hγU L⟩).rel
      (g.toTrivialization.tgtIso ⟨(preglueStage d hd L).includeData, hγU L⟩ w) η := by
    have heq : g.toTrivialization.tgtIso ⟨(preglueStage d hd L).includeData, hγU L⟩ w =
        Classical.choose (hsec.2.2.2.2.1 (d L).glued.stage.includeData.1 (d L).glued.Y
          (g.toTrivialization.Ys ⟨(preglueStage d hd L).includeData, hγU L⟩)
          (d L).glued.tgt (g.toTrivialization.tgtModel ⟨(preglueStage d hd L).includeData, hγU L⟩)) y :=
      (g.toTrivialization.tgtIso ⟨(preglueStage d hd L).includeData, hγU L⟩).apply_symm_apply _
    rw [heq]
    exact hspec.1 y η hη
  have hae := target_rel_ae_eq' _ hrep_L1 hrep_L2
  refine target_rel_congr_ae' g.toTrivialization.tgtRef hζ ?_
  filter_upwards [hae] with z hz
  ext v
  have hv := DFunLike.congr_fun hz v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] at hv ⊢
  rw [← hv, ContinuousLinearEquiv.symm_apply_apply]

/-- Construct a continuous linear map from any linear map out of `Aux n` without heavy typeclass search. -/
private def auxLinearToCLM {n : ℕ} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : Aux n →ₗ[ℝ] Y) : Aux n →L[ℝ] Y :=
  f.mkContinuous (∑ i : Fin n, ‖f (Pi.single i (1 : ℝ))‖) fun a => by
    have ha : a = ∑ i : Fin n, a i • (Pi.single i (1 : ℝ) : Aux n) := by
      funext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [ha]
    rw [map_sum]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [_root_.map_smul, norm_smul, Real.norm_eq_abs]
    have hai : |a i| ≤ ‖a‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm a i
    calc |a i| * ‖f (Pi.single i (1 : ℝ))‖
        = ‖f (Pi.single i (1 : ℝ))‖ * |a i| := mul_comm _ _
      _ ≤ ‖f (Pi.single i (1 : ℝ))‖ * ‖a‖ := mul_le_mul_of_nonneg_left hai (norm_nonneg _)

/-- The pulled-back glued stabilization operator `M(L) : Aux (C₁.n + C₂.n) →L[ℝ] g.Y`. -/
def pulledStab {A : FloerTube q} {Lmin Lmax : ℝ}
    (d : Set.Icc Lmin Lmax → FloerGluingDiagram m₁ m₂)
    (hd : ∀ L, (d L).IsPregluing A L.1)
    (C₁ : FloerCompactStabilization m₁) (C₂ : FloerCompactStabilization m₂)
    (I : AuxInnerProduct (C₁.n + C₂.n))
    (S : ∀ L, FloerStabilization (d L))
    (hSm : ∀ L, (S L).Matches C₁ C₂ I)
    (L₀ : Set.Icc Lmin Lmax)
    {U : Set (FloerParameterFiber T p r k δ)}
    (g : FloerGeometricTrivialization (preglueStage d hd L₀).includeData U)
    (hγU : ∀ L : Set.Icc Lmin Lmax, (preglueStage d hd L).includeData ∈ U)
    (L : Set.Icc Lmin Lmax) :
    Aux (C₁.n + C₂.n) →L[ℝ] g.Y :=
  auxLinearToCLM
    ((pulledTgtEquiv d hd L₀ g hγU L).toLinearMap.comp
      ((S L).L₃.comp (castAuxEquiv (by rw [(hSm L).1, (hSm L).2.1] : C₁.n + C₂.n = (S L).n₁ + (S L).n₂)).toLinearMap))

/-- Continuity of `L ↦ pulledStab ... L v` for a single vector whose shifted representative
comes from one side (`m₁` with `sign = -1` or `m₂` with `sign = 1`). -/
private theorem tendsto_pulled_single_vec {A : FloerTube q} {Lmin Lmax : ℝ}
    (htube : PreglueTubeCondition m₁ m₂ A Lmin)
    (d : Set.Icc Lmin Lmax → FloerGluingDiagram m₁ m₂)
    (hd : ∀ L, (d L).IsPregluing A L.1)
    (L₀ : Set.Icc Lmin Lmax)
    {U : Set (FloerParameterFiber T p r k δ)}
    (g : FloerGeometricTrivialization (preglueStage d hd L₀).includeData U)
    (hγU : ∀ L : Set.Icc Lmin Lmax, (preglueStage d hd L).includeData ∈ U)
    {p' q' : FloerEnd T} (m_side : FloerModelledDatum T p' q' k δ)
    (sign : ℝ) (R_stab : ℝ) (hR_nn : 0 ≤ R_stab) (hLmin_stab : R_stab + 4 ≤ Lmin)
    (v_side : m_side.Y) (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E))
    (hη_rel : m_side.tgt.rel v_side η)
    (hη_supp : ∀ y : PlaneCoord, R_stab ≤ |y 1| → η y = 0)
    (w : Set.Icc Lmin Lmax → g.Y)
    (hw_rep : ∀ L : Set.Icc Lmin Lmax,
      g.toTrivialization.tgtRef.rel (w L)
        (fun z => (tgtInvMap d hd L₀ g hγU L z).comp (η (z + !₂[0, sign * L.1]))))
    (hside_cond : ∀ (z : PlaneCoord) (rad : ℝ), 0 < rad → rad < 1 / 4 →
      (∀ L : Set.Icc Lmin Lmax, ∀ y ∈ Metric.ball z rad, η (y + !₂[0, sign * L.1]) = 0) ∨
      (∀ L : Set.Icc Lmin Lmax, ∀ y ∈ Metric.ball z (3 * rad),
        (d L).glued.stage.map.outward true y = m_side.stage.map.outward true (y + !₂[0, sign * L.1]) ∧
        (d L).glued.stage.path.J (y 1) = m_side.stage.path.J (y 1 + sign * L.1)))
    (hsign_abs : |sign| = 1) :
    Tendsto w (𝓝 L₀) (𝓝 (w L₀)) := by
  haveI := T.σ.manifold
  let x₀ := (preglueStage d hd L₀).includeData
  have hLmax_nn : 0 ≤ max Lmax 0 := le_max_right _ _
  obtain ⟨c', zc, rc, hc'_cut, hrc_bd, hrc_reg, hrc_in⟩ :=
    exists_smallBall_choice (st := preglueStage d hd L₀) g.toTrivialization.tgtRef.choice (max Lmax 0 + R_stab + 3)
  let hsec : FloerSectionAnalysis := FloerLinearization.proved.2.2.2.2.1
  obtain ⟨Y', iY₁, iY₂, _, m', hm'⟩ := hsec.2.2.1 x₀.1 c'
  obtain ⟨e, he, _⟩ := hsec.2.2.2.2.1 x₀.1 g.Y Y' g.toTrivialization.tgtRef m'
  let Δ : Set.Icc Lmin Lmax → (PlaneCoord → (PlaneCoord →L[ℝ] T.E)) := fun L z =>
    (tgtInvMap d hd L₀ g hγU L z).comp (η (z + !₂[0, sign * L.1])) - η (z + !₂[0, sign * L₀.1])
  have hrel_Δ : ∀ L : Set.Icc Lmin Lmax, g.toTrivialization.tgtRef.rel (w L - w L₀) (Δ L) := by
    intro L
    have h0_rep : g.toTrivialization.tgtRef.rel (w L₀) (fun z => η (z + !₂[0, sign * L₀.1])) := by
      refine target_rel_congr_ae' g.toTrivialization.tgtRef (hw_rep L₀) (Eventually.of_forall fun z => ?_)
      have hid := geom_tgtTransport_ref g (hγU L₀) z
      change ((g.toTrivialization.tgtTransport ⟨(preglueStage d hd L₀).includeData, hγU L₀⟩ z).symm.toContinuousLinearMap).comp _ = _
      rw [hid]; ext v; rfl
    have h1 := g.toTrivialization.tgtRef.isRealization.rel_add (w L) ((-1 : ℝ) • w L₀)
      (fun z => (tgtInvMap d hd L₀ g hγU L z).comp (η (z + !₂[0, sign * L.1])))
      ((-1 : ℝ) • fun z => η (z + !₂[0, sign * L₀.1]))
      (hw_rep L) (g.toTrivialization.tgtRef.isRealization.rel_smul (-1) (w L₀) _ h0_rep)
    have hsub1 : w L + (-1 : ℝ) • w L₀ = w L - w L₀ := by rw [neg_one_smul, sub_eq_add_neg]
    have hsub2 : (fun z => (tgtInvMap d hd L₀ g hγU L z).comp (η (z + !₂[0, sign * L.1]))) +
        (-1 : ℝ) • (fun z => η (z + !₂[0, sign * L₀.1])) = Δ L := by
      funext z; simp [Δ, sub_eq_add_neg]
    rwa [hsub1, hsub2] at h1
  have hnorm_le : ∀ L : Set.Icc Lmin Lmax,
      ‖w L - w L₀‖ ≤ ‖e.symm.toContinuousLinearMap‖ * c'.targetNorm (Δ L) := fun L => by
    have hrel' := he _ _ (hrel_Δ L)
    have hn' := m'.isRealization.norm_rep _ _ hrel'
    rw [hm'] at hn'
    calc ‖w L - w L₀‖ = ‖e.symm (e (w L - w L₀))‖ := by rw [e.symm_apply_apply]
      _ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖e (w L - w L₀)‖ := e.symm.toContinuousLinearMap.le_opNorm _
      _ = ‖e.symm.toContinuousLinearMap‖ * c'.targetNorm (Δ L) := by rw [hn']
  have htarget_zero : Tendsto (fun L : Set.Icc Lmin Lmax => c'.targetNorm (Δ L)) (𝓝 L₀) (𝓝 0) := by
    unfold FloerNormChoice.targetNorm FloerNormChoice.alongNorm
    have htail0 : ∀ (L : Set.Icc Lmin Lmax) (dir : Fin 2) (b' : Bool),
        floerTailNorm (k - 1) δ c'.cut
          (x₀.1.raw.tubeExpr b' (c'.tube b') (fun y => Δ L y (planeDir dir))) = 0 := by
      intro L dir b'
      have hzero_pt : ∀ y ∈ endStrip c'.cut,
          x₀.1.raw.tubeExpr b' (c'.tube b') (fun z => Δ L z (planeDir dir)) y = 0 := by
        intro y hy
        have hy_gt : max Lmax 0 + R_stab + 3 < y 1 :=
          lt_of_le_of_lt ((le_max_right _ _).trans hc'_cut) hy
        have hL_abs : |L.1| ≤ max Lmax 0 := abs_le.2
          ⟨by linarith [L.2.1, le_max_right Lmax 0], L.2.2.trans (le_max_left _ _)⟩
        have hL₀_abs : |L₀.1| ≤ max Lmax 0 := abs_le.2
          ⟨by linarith [L₀.2.1, le_max_right Lmax 0], L₀.2.2.trans (le_max_left _ _)⟩
        have href_abs : max Lmax 0 + R_stab + 3 < |(reflectAt b' y) 1| := by
          cases b' with
          | true => exact lt_of_lt_of_le hy_gt (le_abs_self _)
          | false =>
            have h1 : (reflectAt false y) 1 = -(y 1) := by simp [reflectAt, planeDir]; ring
            rw [h1, abs_neg]; exact lt_of_lt_of_le hy_gt (le_abs_self _)
        have h1 : R_stab ≤ |(reflectAt b' y + !₂[0, sign * L.1]) 1| := by
          have hc1 : (reflectAt b' y + !₂[0, sign * L.1]) 1 = (reflectAt b' y) 1 + sign * L.1 := by simp
          rw [hc1]
          have htri := abs_sub_abs_le_abs_sub ((reflectAt b' y) 1) (-(sign * L.1))
          rw [sub_neg_eq_add, abs_neg, abs_mul, hsign_abs, one_mul] at htri
          linarith
        have h2 : R_stab ≤ |(reflectAt b' y + !₂[0, sign * L₀.1]) 1| := by
          have hc1 : (reflectAt b' y + !₂[0, sign * L₀.1]) 1 = (reflectAt b' y) 1 + sign * L₀.1 := by simp
          rw [hc1]
          have htri := abs_sub_abs_le_abs_sub ((reflectAt b' y) 1) (-(sign * L₀.1))
          rw [sub_neg_eq_add, abs_neg, abs_mul, hsign_abs, one_mul] at htri
          linarith
        simp [FloerCylinderInput.tubeExpr, Δ, hη_supp _ h1, hη_supp _ h2]
      have hae : ∀ i, (fun y => x₀.1.raw.tubeExpr b' (c'.tube b')
          (fun z => Δ L z (planeDir dir)) y i) =ᵐ[volume.restrict (endStrip c'.cut)] fun _ => (0 : ℝ) := fun i => by
        filter_upwards [ae_restrict_mem
          (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).measurableSet] with y hy
        exact congrFun (hzero_pt y hy) i
      have hjet0 : FloerTailJet (k - 1) c'.cut
          (x₀.1.raw.tubeExpr b' (c'.tube b') (fun z => Δ L z (planeDir dir))) (fun _ _ _ => 0) :=
        fun i ab hab => ⟨word_of_ae (hae i) _ _ (Topo.word_zero (endStrip c'.cut) _),
          fun _ => rfl, aestronglyMeasurable_const⟩
      suffices hle : floerTailNorm (k - 1) δ c'.cut
          (x₀.1.raw.tubeExpr b' (c'.tube b') (fun z => Δ L z (planeDir dir))) ≤ 0 from
        le_antisymm hle ENNReal.toReal_nonneg
      unfold floerTailNorm
      have hpow0 : floerTailJetPow (k - 1) δ c'.cut
          (fun (_ : Fin (c'.tube b').n) (_ : ℕ × ℕ) (_ : PlaneCoord) => (0 : ℝ)) = 0 := by
        unfold floerTailJetPow
        simp only [sq, mul_zero, zero_mul, ENNReal.ofReal_zero, lintegral_zero, Finset.sum_const_zero]
      have hinf : (⨅ G, ⨅ (_ : FloerTailJet (k - 1) c'.cut
          (x₀.1.raw.tubeExpr b' (c'.tube b') (fun z => Δ L z (planeDir dir))) G),
          floerTailJetPow (k - 1) δ c'.cut G) = 0 :=
        nonpos_iff_eq_zero.1 ((iInf₂_le _ hjet0).trans_eq hpow0)
      rw [hinf, ENNReal.zero_rpow_of_pos (by norm_num), ENNReal.zero_toReal]
    have hpatch_zero : ∀ (dir : Fin 2) (j : Fin c'.m),
        Tendsto (fun L : Set.Icc Lmin Lmax =>
          chartSobolevNormVec (c'.patch j).region (k - 1) 2
            ((c'.patch j).expr (fun y => Δ L y (planeDir dir)))) (𝓝 L₀) (𝓝 0) := by
      intro dir j
      rcases hside_cond (zc j) (rc j) (hrc_bd j).1 (hrc_bd j).2 with hzero | hmatch
      · refine tendsto_const_nhds.congr fun L => ?_
        symm
        unfold chartSobolevNormVec chartSobolevNorm
        refine Finset.sum_eq_zero fun i _ => ?_
        have h0 : chartSobolevENorm (c'.patch j).region (k - 1) 2
            (fun y => (c'.patch j).expr (fun z => Δ L z (planeDir dir)) y i) = 0 := by
          refine (Topo.enorm_congr ?_).trans (Topo.enorm_zero _)
          filter_upwards [ae_restrict_mem (c'.patch j).isOpen_region.measurableSet] with y hy
          have hy' : y ∈ Metric.ball (zc j) (rc j) := hrc_reg j ▸ hy
          simp [FloerPatch.expr, Δ, hzero L y hy', hzero L₀ y hy']
        rw [h0, ENNReal.zero_toReal]
      · exact patch_norm_tendsto_of_shifted htube d hd L₀ g hγU m_side sign v_side η hη_rel
          (c'.patch j) (zc j) (rc j) (hrc_bd j).1 (hrc_reg j) (hrc_in j) hmatch dir
    have hdir_zero : ∀ dir : Fin 2,
        Tendsto (fun L : Set.Icc Lmin Lmax =>
          ∑ j : Fin c'.m, chartSobolevNormVec (c'.patch j).region (k - 1) 2
            ((c'.patch j).expr (fun y => Δ L y (planeDir dir))) +
          ∑ b' : Bool, floerTailNorm (k - 1) δ c'.cut
            (x₀.1.raw.tubeExpr b' (c'.tube b') (fun y => Δ L y (planeDir dir)))) (𝓝 L₀) (𝓝 0) := fun dir => by
      have h1 : Tendsto (fun L : Set.Icc Lmin Lmax =>
          ∑ j : Fin c'.m, chartSobolevNormVec (c'.patch j).region (k - 1) 2
            ((c'.patch j).expr (fun y => Δ L y (planeDir dir)))) (𝓝 L₀) (𝓝 0) := by
        simpa only [Finset.sum_const_zero] using
          tendsto_finset_sum (Finset.univ : Finset (Fin c'.m)) fun j _ => hpatch_zero dir j
      have h2 : (fun L : Set.Icc Lmin Lmax =>
          ∑ b' : Bool, floerTailNorm (k - 1) δ c'.cut
            (x₀.1.raw.tubeExpr b' (c'.tube b') (fun y => Δ L y (planeDir dir)))) = fun _ => 0 := by
        funext L; simp [htail0]
      have hsum_eq : (fun L : Set.Icc Lmin Lmax =>
          ∑ j : Fin c'.m, chartSobolevNormVec (c'.patch j).region (k - 1) 2
            ((c'.patch j).expr (fun y => Δ L y (planeDir dir))) +
          ∑ b' : Bool, floerTailNorm (k - 1) δ c'.cut
            (x₀.1.raw.tubeExpr b' (c'.tube b') (fun y => Δ L y (planeDir dir)))) =
          fun L : Set.Icc Lmin Lmax =>
            ∑ j : Fin c'.m, chartSobolevNormVec (c'.patch j).region (k - 1) 2
              ((c'.patch j).expr (fun y => Δ L y (planeDir dir))) := by
        funext L; rw [congrFun h2 L, add_zero]
      rw [hsum_eq]; exact h1
    change Tendsto (fun L : Set.Icc Lmin Lmax => ∑ dir : Fin 2,
      (∑ j : Fin c'.m, chartSobolevNormVec (c'.patch j).region (k - 1) 2
          ((c'.patch j).expr (fun y => Δ L y (planeDir dir))) +
        ∑ b' : Bool, floerTailNorm (k - 1) δ c'.cut
          (x₀.1.raw.tubeExpr b' (c'.tube b') (fun y => Δ L y (planeDir dir))))) (𝓝 L₀) (𝓝 0)
    simpa only [Finset.sum_const_zero] using
      tendsto_finset_sum (Finset.univ : Finset (Fin 2)) fun dir _ => hdir_zero dir
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) hnorm_le ?_
  simpa only [mul_zero] using tendsto_const_nhds.mul htarget_zero

private theorem heq_aux_apply {Y : Type} [AddCommGroup Y] [Module ℝ Y]
    {n₁ n₂ : ℕ} (hn : n₁ = n₂) {L₁ : Aux n₁ →ₗ[ℝ] Y} {L₂ : Aux n₂ →ₗ[ℝ] Y} (hL : HEq L₁ L₂)
    (a : Aux n₂) : L₁ (castAuxEquiv hn.symm a) = L₂ a := by
  subst hn
  have hLeq : L₁ = L₂ := eq_of_heq hL
  subst hLeq
  congr 1

private theorem abs_sub_snd_le_norm (y z : PlaneCoord) : |y 1 - z 1| ≤ ‖y - z‖ := by
  rw [EuclideanSpace.norm_eq]
  exact Real.le_sqrt_of_sq_le (by
    simpa only [Real.norm_eq_abs, sq_abs] using
      Finset.single_le_sum (f := fun j : Fin 2 => ‖(y - z) j‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ (1 : Fin 2)))

/-- Main theorem: `L ↦ pulledStab ... L` is continuous at `L₀` in `Aux (C₁.n + C₂.n) →L[ℝ] g.Y`. -/
theorem tendsto_pulledStab {A : FloerTube q} {Lmin Lmax : ℝ}
    (htube : PreglueTubeCondition m₁ m₂ A Lmin)
    (d : Set.Icc Lmin Lmax → FloerGluingDiagram m₁ m₂)
    (hd : ∀ L, (d L).IsPregluing A L.1)
    (C₁ : FloerCompactStabilization m₁) (C₂ : FloerCompactStabilization m₂)
    (I : AuxInnerProduct (C₁.n + C₂.n))
    (S : ∀ L, FloerStabilization (d L))
    (hSm : ∀ L, (S L).Matches C₁ C₂ I)
    (R_stab : ℝ) (hR_nn : 0 ≤ R_stab)
    (hR₁ : ∀ i : Fin C₁.n, ∃ η : FloerForms m₁.stage.includeData.1.raw,
      m₁.tgt.rel (C₁.L (Pi.single i 1)) η ∧ ∀ y : PlaneCoord, R_stab ≤ |y 1| → η y = 0)
    (hR₂ : ∀ j : Fin C₂.n, ∃ η : FloerForms m₂.stage.includeData.1.raw,
      m₂.tgt.rel (C₂.L (Pi.single j 1)) η ∧ ∀ y : PlaneCoord, R_stab ≤ |y 1| → η y = 0)
    (hLmin_stab : R_stab + 4 ≤ Lmin)
    (L₀ : Set.Icc Lmin Lmax)
    {U : Set (FloerParameterFiber T p r k δ)}
    (g : FloerGeometricTrivialization (preglueStage d hd L₀).includeData U)
    (hγU : ∀ L : Set.Icc Lmin Lmax, (preglueStage d hd L).includeData ∈ U) :
    Tendsto (pulledStab d hd C₁ C₂ I S hSm L₀ g hγU) (𝓝 L₀)
      (𝓝 (pulledStab d hd C₁ C₂ I S hSm L₀ g hγU L₀)) := by
  let M := pulledStab d hd C₁ C₂ I S hSm L₀ g hγU
  have hsingle : ∀ idx : Fin (C₁.n + C₂.n),
      Tendsto (fun L => M L (Pi.single idx 1)) (𝓝 L₀) (𝓝 (M L₀ (Pi.single idx 1))) := by
    intro idx
    refine Fin.addCases ?_ ?_ idx
    · intro i
      obtain ⟨η₁, hη₁_rel, hη₁_supp⟩ := hR₁ i
      have hw_rep : ∀ L : Set.Icc Lmin Lmax,
          g.toTrivialization.tgtRef.rel (M L (Pi.single (Fin.castAdd C₂.n i) 1))
            (fun z => (tgtInvMap d hd L₀ g hγU L z).comp (η₁ (z + !₂[0, (-1) * L.1]))) := by
        intro L
        obtain ⟨hn₁, hn₂, hL₁, hL₂, _⟩ := hSm L
        let a₁ : Aux (S L).n₁ := castAuxEquiv hn₁.symm (Pi.single i 1)
        have ha₁_eq : (S L).L₁ a₁ = C₁.L (Pi.single i 1) :=
          heq_aux_apply hn₁ hL₁ (Pi.single i 1)
        have hrel₁ : m₁.tgt.rel ((S L).L₁ a₁) η₁ := ha₁_eq ▸ hη₁_rel
        have hrel₂ : m₂.tgt.rel ((S L).L₂ 0) (fun _ => 0) := by
          rw [map_zero]
          have h0 := m₂.tgt.isRealization.rel_smul 0 (0 : m₂.Y) _ (Classical.choose_spec (m₂.tgt.isRealization.exists_rep 0))
          simpa using h0
        obtain ⟨η₃, hη₃_rel, hη₃_ae⟩ := (S L).Λ_glued a₁ 0 η₁ (fun _ => 0) hrel₁ hrel₂
        have he_eq : (S L).e.toLinearMap (a₁, 0) =
            castAuxEquiv (by rw [hn₁, hn₂] : C₁.n + C₂.n = (S L).n₁ + (S L).n₂)
              (Pi.single (Fin.castAdd C₂.n i) 1) := by
          ext j
          rw [(S L).e_apply]
          refine Fin.addCases ?_ ?_ j
          · intro j1
            simp only [Fin.addCases_left, castAuxEquiv, LinearEquiv.funCongrLeft_apply,
              LinearMap.funLeft_apply, a₁, Pi.single_apply]
            have hiff : finCongr hn₁ j1 = i ↔
                finCongr (by rw [hn₁, hn₂] : (S L).n₁ + (S L).n₂ = C₁.n + C₂.n) (Fin.castAdd (S L).n₂ j1) =
                  Fin.castAdd C₂.n i := by
              constructor <;> intro h <;> ext <;> simpa [Fin.ext_iff] using h
            simp only [hiff]
          · intro j2
            simp only [Fin.addCases_right, Pi.zero_apply, castAuxEquiv, LinearEquiv.funCongrLeft_apply,
              LinearMap.funLeft_apply, Pi.single_apply]
            have hne : Fin.cast (by rw [hn₁, hn₂] : (S L).n₁ + (S L).n₂ = C₁.n + C₂.n)
                (Fin.natAdd (S L).n₁ j2) ≠ Fin.castAdd C₂.n i := by
              intro h; have := congrArg Fin.val h; simp [hn₁] at this; omega
            simp [hne]
        have hM_rep := pulledTgtEquiv_rep d hd L₀ g hγU L ((S L).L₃ ((S L).e.toLinearMap (a₁, 0))) η₃ hη₃_rel
        have hM_eq : pulledTgtEquiv d hd L₀ g hγU L ((S L).L₃ ((S L).e.toLinearMap (a₁, 0))) =
            M L (Pi.single (Fin.castAdd C₂.n i) 1) := by
          change pulledTgtEquiv d hd L₀ g hγU L ((S L).L₃ ((S L).e.toLinearMap (a₁, 0))) =
            pulledTgtEquiv d hd L₀ g hγU L ((S L).L₃
              (castAuxEquiv (by rw [hn₁, hn₂] : C₁.n + C₂.n = (S L).n₁ + (S L).n₂)
                (Pi.single (Fin.castAdd C₂.n i) 1)))
          rw [he_eq]
        rw [hM_eq] at hM_rep
        refine target_rel_congr_ae' g.toTrivialization.tgtRef hM_rep ?_
        filter_upwards [hη₃_ae] with z hz
        rw [hz, (hd L).1]
        have hsh : (-1 : ℝ) * L.1 = -L.1 := by ring
        rw [hsh]
        simp only [Pi.zero_apply, smul_zero, add_zero]
        by_cases hz2 : 2 ≤ z 1
        · rw [floerCut_eq_one_of_two_le hz2, one_smul]; rfl
        · have hsupp : R_stab ≤ |(z + !₂[0, -L.1]) 1| := by
            have hc1 : (z + !₂[0, -L.1]) 1 = z 1 - L.1 := by simp [sub_eq_add_neg]
            rw [hc1]
            have hneg : z 1 - L.1 ≤ -R_stab := by linarith [L.2.1]
            rw [abs_of_nonpos (by linarith)]
            linarith
          rw [hη₁_supp _ hsupp, smul_zero]; rfl
      refine tendsto_pulled_single_vec htube d hd L₀ g hγU m₁ (-1) R_stab hR_nn hLmin_stab
        (C₁.L (Pi.single i 1)) η₁ hη₁_rel hη₁_supp
        (fun L => M L (Pi.single (Fin.castAdd C₂.n i) 1)) hw_rep (fun z rad hrad hrad4 => ?_) (by norm_num)
      by_cases hz3 : z 1 ≤ 3
      · left
        intro L y hy
        have hd1 : |y 1 - z 1| < rad :=
          lt_of_le_of_lt (abs_sub_snd_le_norm y z) (by simpa [Metric.mem_ball, dist_eq_norm] using hy)
        have hsupp : R_stab ≤ |(y + !₂[0, (-1) * L.1]) 1| := by
          have hc1 : (y + !₂[0, (-1) * L.1]) 1 = y 1 - L.1 := by simp; ring
          rw [hc1]
          have hneg : y 1 - L.1 ≤ -R_stab := by linarith [(abs_lt.1 hd1).2, L.2.1]
          rw [abs_of_nonpos (by linarith)]
          linarith
        exact hη₁_supp _ hsupp
      · right
        intro L y hy
        have hd1 : |y 1 - z 1| < 3 * rad :=
          lt_of_le_of_lt (abs_sub_snd_le_norm y z) (by simpa [Metric.mem_ball, dist_eq_norm] using hy)
        have hy1 : 1 ≤ y 1 := by linarith [(abs_lt.1 hd1).1]
        have hy0 : 0 ≤ y 1 := by linarith
        have hc0 : (y + !₂[0, (-1) * L.1]) 0 = y 0 := by simp
        have hc1 : (y + !₂[0, (-1) * L.1]) 1 = y 1 - L.1 := by simp; ring
        refine ⟨?_, ?_⟩
        · change (d L).glued.stage.map.u ((y 0 : FloerTime), y 1) =
            m₁.stage.map.u ((((y + !₂[0, (-1) * L.1]) 0 : ℝ) : FloerTime), (y + !₂[0, (-1) * L.1]) 1)
          rw [hc0, hc1]
          exact (hd L).2.2.2.2.2.1 _ _ hy1
        · rw [show y 1 + (-1) * L.1 = y 1 - L.1 by ring]
          exact ((hd L).2.2.2.1 (y 1) hy0).2
    · intro j
      obtain ⟨η₂, hη₂_rel, hη₂_supp⟩ := hR₂ j
      have hw_rep : ∀ L : Set.Icc Lmin Lmax,
          g.toTrivialization.tgtRef.rel (M L (Pi.single (Fin.natAdd C₁.n j) 1))
            (fun z => (tgtInvMap d hd L₀ g hγU L z).comp (η₂ (z + !₂[0, (1 : ℝ) * L.1]))) := by
        intro L
        obtain ⟨hn₁, hn₂, hL₁, hL₂, _⟩ := hSm L
        let a₂ : Aux (S L).n₂ := castAuxEquiv hn₂.symm (Pi.single j 1)
        have ha₂_eq : (S L).L₂ a₂ = C₂.L (Pi.single j 1) :=
          heq_aux_apply hn₂ hL₂ (Pi.single j 1)
        have hrel₁ : m₁.tgt.rel ((S L).L₁ 0) (fun _ => 0) := by
          rw [map_zero]
          have h0 := m₁.tgt.isRealization.rel_smul 0 (0 : m₁.Y) _ (Classical.choose_spec (m₁.tgt.isRealization.exists_rep 0))
          simpa using h0
        have hrel₂ : m₂.tgt.rel ((S L).L₂ a₂) η₂ := ha₂_eq ▸ hη₂_rel
        obtain ⟨η₃, hη₃_rel, hη₃_ae⟩ := (S L).Λ_glued 0 a₂ (fun _ => 0) η₂ hrel₁ hrel₂
        have he_eq : (S L).e.toLinearMap (0, a₂) =
            castAuxEquiv (by rw [hn₁, hn₂] : C₁.n + C₂.n = (S L).n₁ + (S L).n₂)
              (Pi.single (Fin.natAdd C₁.n j) 1) := by
          ext l
          rw [(S L).e_apply]
          refine Fin.addCases ?_ ?_ l
          · intro j1
            simp only [Fin.addCases_left, Pi.zero_apply, castAuxEquiv, LinearEquiv.funCongrLeft_apply,
              LinearMap.funLeft_apply, Pi.single_apply]
            have hne : Fin.cast (by rw [hn₁, hn₂] : (S L).n₁ + (S L).n₂ = C₁.n + C₂.n)
                (Fin.castAdd (S L).n₂ j1) ≠ Fin.natAdd C₁.n j := by
              intro h; have := congrArg Fin.val h; simp at this; omega
            simp [hne]
          · intro j2
            simp only [Fin.addCases_right, castAuxEquiv, LinearEquiv.funCongrLeft_apply,
              LinearMap.funLeft_apply, a₂, Pi.single_apply]
            have hiff : finCongr hn₂ j2 = j ↔
                finCongr (by rw [hn₁, hn₂] : (S L).n₁ + (S L).n₂ = C₁.n + C₂.n) (Fin.natAdd (S L).n₁ j2) =
                  Fin.natAdd C₁.n j := by
              constructor <;> intro h <;> ext <;> simpa [Fin.ext_iff, hn₁] using h
            simp only [hiff]
        have hM_rep := pulledTgtEquiv_rep d hd L₀ g hγU L ((S L).L₃ ((S L).e.toLinearMap (0, a₂))) η₃ hη₃_rel
        have hM_eq : pulledTgtEquiv d hd L₀ g hγU L ((S L).L₃ ((S L).e.toLinearMap (0, a₂))) =
            M L (Pi.single (Fin.natAdd C₁.n j) 1) := by
          change pulledTgtEquiv d hd L₀ g hγU L ((S L).L₃ ((S L).e.toLinearMap (0, a₂))) =
            pulledTgtEquiv d hd L₀ g hγU L ((S L).L₃
              (castAuxEquiv (by rw [hn₁, hn₂] : C₁.n + C₂.n = (S L).n₁ + (S L).n₂)
                (Pi.single (Fin.natAdd C₁.n j) 1)))
          rw [he_eq]
        rw [hM_eq] at hM_rep
        refine target_rel_congr_ae' g.toTrivialization.tgtRef hM_rep ?_
        filter_upwards [hη₃_ae] with z hz
        rw [hz, (hd L).1]
        have hsh : z - !₂[(0 : ℝ), -L.1] = z + !₂[0, (1 : ℝ) * L.1] := by
          ext l; fin_cases l <;> simp
        rw [hsh]
        simp only [Pi.zero_apply, smul_zero, zero_add]
        by_cases hz2 : 2 ≤ -(z 1)
        · rw [floerCut_eq_one_of_two_le hz2, one_smul]; rfl
        · have hsupp : R_stab ≤ |(z + !₂[0, (1 : ℝ) * L.1]) 1| := by
            have hc1 : (z + !₂[0, (1 : ℝ) * L.1]) 1 = z 1 + L.1 := by simp
            rw [hc1]
            have hpos : R_stab ≤ z 1 + L.1 := by linarith [L.2.1]
            exact hpos.trans (le_abs_self _)
          rw [hη₂_supp _ hsupp, smul_zero]; rfl
      refine tendsto_pulled_single_vec htube d hd L₀ g hγU m₂ 1 R_stab hR_nn hLmin_stab
        (C₂.L (Pi.single j 1)) η₂ hη₂_rel hη₂_supp
        (fun L => M L (Pi.single (Fin.natAdd C₁.n j) 1)) hw_rep (fun z rad hrad hrad4 => ?_) (by norm_num)
      by_cases hz3 : -3 ≤ z 1
      · left
        intro L y hy
        have hd1 : |y 1 - z 1| < rad :=
          lt_of_le_of_lt (abs_sub_snd_le_norm y z) (by simpa [Metric.mem_ball, dist_eq_norm] using hy)
        have hsupp : R_stab ≤ |(y + !₂[0, (1 : ℝ) * L.1]) 1| := by
          have hc1 : (y + !₂[0, (1 : ℝ) * L.1]) 1 = y 1 + L.1 := by simp
          rw [hc1]
          have hpos : R_stab ≤ y 1 + L.1 := by linarith [(abs_lt.1 hd1).1, L.2.1]
          exact hpos.trans (le_abs_self _)
        exact hη₂_supp _ hsupp
      · right
        intro L y hy
        have hd1 : |y 1 - z 1| < 3 * rad :=
          lt_of_le_of_lt (abs_sub_snd_le_norm y z) (by simpa [Metric.mem_ball, dist_eq_norm] using hy)
        have hy1 : y 1 ≤ -1 := by linarith [(abs_lt.1 hd1).2]
        have hy0 : y 1 ≤ 0 := by linarith
        have hc0 : (y + !₂[0, (1 : ℝ) * L.1]) 0 = y 0 := by simp
        have hc1 : (y + !₂[0, (1 : ℝ) * L.1]) 1 = y 1 + L.1 := by simp
        refine ⟨?_, ?_⟩
        · change (d L).glued.stage.map.u ((y 0 : FloerTime), y 1) =
            m₂.stage.map.u ((((y + !₂[0, (1 : ℝ) * L.1]) 0 : ℝ) : FloerTime), (y + !₂[0, (1 : ℝ) * L.1]) 1)
          rw [hc0, hc1]
          exact (hd L).2.2.2.2.2.2.1 _ _ hy1
        · rw [one_mul]
          exact ((hd L).2.2.2.2.1 (y 1) hy0).2
  -- Operator norm bound from basis vectors: `‖T‖ ≤ ∑ i, ‖T (Pi.single i 1)‖`
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hle : ∀ L : Set.Icc Lmin Lmax,
      ‖M L - M L₀‖ ≤ ∑ i : Fin (C₁.n + C₂.n), ‖M L (Pi.single i 1) - M L₀ (Pi.single i 1)‖ := by
    intro L
    refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun a => ?_
    have ha : a = ∑ i : Fin (C₁.n + C₂.n), a i • (Pi.single i (1 : ℝ) : Aux (C₁.n + C₂.n)) := by
      funext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [ha]
    rw [map_sum]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [_root_.map_smul, norm_smul, Real.norm_eq_abs]
    have hai : |a i| ≤ ‖a‖ := by
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm a i
    calc |a i| * ‖(M L - M L₀) (Pi.single i 1)‖
        = ‖M L (Pi.single i 1) - M L₀ (Pi.single i 1)‖ * |a i| := by
          rw [ContinuousLinearMap.sub_apply, mul_comm]
      _ ≤ ‖M L (Pi.single i 1) - M L₀ (Pi.single i 1)‖ * ‖a‖ :=
          mul_le_mul_of_nonneg_left hai (norm_nonneg _)
  have hsum_zero : Tendsto (fun L => ∑ i : Fin (C₁.n + C₂.n),
      ‖M L (Pi.single i 1) - M L₀ (Pi.single i 1)‖) (𝓝 L₀) (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finset_sum Finset.univ fun i _ => tendsto_iff_norm_sub_tendsto_zero.1 (hsingle i)
  exact squeeze_zero (fun _ => norm_nonneg _) hle hsum_zero

end StabContinuity

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Neck

end
