import ImplicitAtlas.Specs.Full.HF.FloerCalculation

noncomputable section
open scoped Classical Manifold Topology ContDiff TensorProduct DirectSum
namespace ImplicitAtlas.Full.HF
open FA MC.Comparison
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

section Actual
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [ConnectedSpace X] {M : GW.ClosedSymplectic E X}
  {Bm Cm : ℕ → Type} [∀ r, TopologicalSpace (Bm r)] [∀ r, TopologicalSpace (Cm r)]
  {EBm : ℕ → Type} [∀ r, NormedAddCommGroup (EBm r)] [∀ r, NormedSpace ℝ (EBm r)]
  {HBm : ℕ → Type} [∀ r, TopologicalSpace (HBm r)]
  {ECm : ℕ → Type} [∀ r, NormedAddCommGroup (ECm r)] [∀ r, NormedSpace ℝ (ECm r)]
  {HCm : ℕ → Type} [∀ r, TopologicalSpace (HCm r)]
  {IBm : ∀ r, ModelWithCorners ℝ (EBm r) (HBm r)} {ICm : ∀ r, ModelWithCorners ℝ (ECm r) (HCm r)}
  [∀ r, ChartedSpace (HBm r) (Bm r)] [∀ r, ChartedSpace (HCm r) (Cm r)]
  {U : ∀ r, 1 ≤ r → AN.FloerUniversalCurve r (Bm r) (Cm r) (IBm r) (ICm r)}
  {B : Ordinary.Parameter M} {D : B.Diagram} {R : Ordinary.Realization B D}
  {A : EquivariantCornerAtlas D} {orient : CornerAtlas.EquivariantCoherentOrientation D A}
  {charts : ∀ t s, Ordinary.Charts U R A t s}
  {x : X} {c : sphereGroup B.disk x →+ ℤ} {a : sphereGroup B.disk x →+ ℝ}
  {J : MC.CompatibleJ M} {f : X → ℝ}
  (W : HF08ActualCalculation U B D R A orient charts x c a J f)

local notation "φ" => hfCapRingIso B.disk x c a W.capIso
local instance : RingHomInvPair (φ).symm.toRingHom (φ).toRingHom :=
  RingHomInvPair.of_ringEquiv (φ).symm
local instance : RingHomInvPair (φ).toRingHom (φ).symm.toRingHom :=
  RingHomInvPair.of_ringEquiv (φ)

theorem hf08_actual_floerResult (hc : ChernPeriod B.disk M c) (ha : AreaPeriod B.disk M a) :
    HF08ActualFloerResult W := by
  letI : Fintype W.criticalType := W.criticalFinite
  refine ⟨hfActualGeneratorReadout W, ?_, ?_, W.morse.computation.2.1⟩
  · intro v
    obtain ⟨e,he⟩ := hf08_actual_graded_vertex W hc ha v
    refine ⟨⟨e.trans (hf08SingularTensorIso B.disk x c a), ?_⟩, hf08_actual_rankReadout W hc ha v⟩
    intro n q
    simpa only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply] using he n q
  · intro w
    obtain ⟨e,he⟩ := hf08_actual_graded_descended W hc ha w
    refine ⟨⟨e.trans (hf08SingularTensorIso B.disk x c a), ?_⟩,
      hf08_arnold_of_contractible_bound (B.F w) (B.regular w) (hf08_actual_arnold_at W hc ha w)⟩
    intro n q
    simpa only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply] using he n q
end Actual

section Connected
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [ConnectedSpace X]
  {M : GW.ClosedSymplectic E X} {H : Hamiltonian M}
attribute [local instance] HF08ConnectedArnoldWitness.topB HF08ConnectedArnoldWitness.topC
  HF08ConnectedArnoldWitness.normB HF08ConnectedArnoldWitness.realB
  HF08ConnectedArnoldWitness.topHB HF08ConnectedArnoldWitness.normC
  HF08ConnectedArnoldWitness.realC HF08ConnectedArnoldWitness.topHC
  HF08ConnectedArnoldWitness.chartB HF08ConnectedArnoldWitness.chartC

/-- Once the universal geometric small-Morse comparison is supplied
on these exact charts, the entire algebraic output follows. -/
theorem hf08_connected_floerOutput (K : HF08ConnectedArnoldWitness M H)
    (hloc : ∀ J H₀, HF06SmallMorseLocalStatement (M := M) K.U J H₀)
    (hpoint : ∀ Z J H₀, HF06SmallPointAtlasStatement (M := M) K.U Z J H₀)
    (hcalc : ∀ J H₀, HF08MFCalculationStatement K.U K.B K.D K.R K.A K.orient K.charts K.x K.c K.a J H₀) :
    HF08ConnectedFloerOutput K := by
  refine ⟨hloc,hpoint,?_⟩
  intro J H₀ F hF
  obtain ⟨δ,hδ,hsmall⟩ := hcalc J H₀ K.oriented K.cperiod K.aperiod F hF
  refine ⟨δ,hδ,?_⟩
  intro ε hε
  obtain ⟨W,hflow,hcrit,hindex⟩ := hsmall ε hε
  exact ⟨W,hflow,hcrit,hindex,hf08_actual_floerResult W K.cperiod K.aperiod⟩
end Connected

section Closed
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  (M : GW.ClosedSymplectic E X) (H : Hamiltonian M) (F : Flow H)
attribute [local instance] HF08ComponentRestrictionData.indexFinite
  HF08ComponentRestrictionData.topPiece HF08ComponentRestrictionData.chartPiece
  HF08ComponentRestrictionData.connectedPiece

theorem hf08_arnold_from_full_componentOutput (h : HF08FullComponentOutput M H F)
    (hreg : Regular F) : HF08ArnoldConclusion F ∧ HF08BettiFinite M := by
  obtain ⟨K,hK⟩ := h
  apply hf08_component_arnold M H F K hreg
  intro i _ _
  obtain ⟨W,_⟩ := (hK i).2.2.2.2
  exact ⟨W⟩

theorem hf08_actual_global_bound {flow : ℝ → X → X}
    (h : HF08GlobalExtension F flow) (hArnold : HF08ArnoldConclusion F) :
    contractibleOrbitBound E flow := by
  intro hr
  exact hf08_globalArnold F h hr hArnold

/-- The full closed statement follows from the genuine geometric
construction outputs (not an assumed Arnold inequality or an
unrelated homology module). -/
theorem hf08_closed_from_geometry
    (hcap : HF08CappedGeometry M) (hcompact : HF08CompactTrajectoryGeometry M)
    (hcont : Ordinary.Continuation M) (htraj : Ordinary.Trajectories M)
    (hneck : RevisedNeckAnalysis) (hglobal : HF08GlobalFlowStatement M)
    (hexists : ∃ (H : Hamiltonian M) (F : Flow H), Regular F)
    (hcomponents : ∀ (H : Hamiltonian M) (F : Flow H), Regular F → HF08FullComponentOutput M H F) :
    HF08ClosedFloer M := by
  obtain ⟨H₀,F₀,hr₀⟩ := hexists
  have out₀ := hcomponents H₀ F₀ hr₀
  have hbetti := (hf08_arnold_from_full_componentOutput M H₀ F₀ out₀ hr₀).2
  refine ⟨hcap,hcompact,hcont,htraj,hneck,hglobal,coordinateRegularityStatement M,
    hbetti,⟨H₀,F₀,hr₀,out₀⟩,?_⟩
  intro H₁ F₁ hr₁
  have out₁ := hcomponents H₁ F₁ hr₁
  have ha := (hf08_arnold_from_full_componentOutput M H₁ F₁ out₁ hr₁).1
  exact ⟨out₁,ha,fun _ he => hf08_actual_global_bound M H₁ F₁ he ha⟩
end Closed

end ImplicitAtlas.Full.HF
end
