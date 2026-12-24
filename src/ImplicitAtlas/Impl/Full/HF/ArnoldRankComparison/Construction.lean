import ImplicitAtlas.Impl.Full.HF.ArnoldRankComparison.Application

noncomputable section
open scoped Classical Manifold Topology ContDiff TensorProduct
namespace ImplicitAtlas.Full.HF
open FA MC.Comparison
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

section Connected
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [ConnectedSpace X]
  (M : GW.ClosedSymplectic E X) (H : Hamiltonian M)

/-- The actual connected-case construction needed for Corollary 10.7.3.
The original chart and MF existence, orientations, period maps and the
small-Morse construction are outputs of the geometric obligation, not
rank or homology assumptions imposed on an arbitrary Hamiltonian. -/
structure HF08ConnectedArnoldWitness where
  Bm : ℕ → Type
  Cm : ℕ → Type
  [topB : ∀ r, TopologicalSpace (Bm r)]
  [topC : ∀ r, TopologicalSpace (Cm r)]
  EBm : ℕ → Type
  [normB : ∀ r, NormedAddCommGroup (EBm r)]
  [realB : ∀ r, NormedSpace ℝ (EBm r)]
  HBm : ℕ → Type
  [topHB : ∀ r, TopologicalSpace (HBm r)]
  ECm : ℕ → Type
  [normC : ∀ r, NormedAddCommGroup (ECm r)]
  [realC : ∀ r, NormedSpace ℝ (ECm r)]
  HCm : ℕ → Type
  [topHC : ∀ r, TopologicalSpace (HCm r)]
  IBm : ∀ r, ModelWithCorners ℝ (EBm r) (HBm r)
  ICm : ∀ r, ModelWithCorners ℝ (ECm r) (HCm r)
  [chartB : ∀ r, ChartedSpace (HBm r) (Bm r)]
  [chartC : ∀ r, ChartedSpace (HCm r) (Cm r)]
  U : ∀ r, 1 ≤ r → AN.FloerUniversalCurve r (Bm r) (Cm r) (IBm r) (ICm r)
  universal : ∀ r h, (U r h).IsUniversal
  B : Ordinary.Parameter M
  D : B.Diagram
  R : Ordinary.Realization B D
  A : EquivariantCornerAtlas D
  orient : CornerAtlas.EquivariantCoherentOrientation D A
  charts : ∀ t s, Ordinary.Charts U R A t s
  oriented : ∀ t s, Ordinary.Oriented orient (charts t s)
  x : X
  c : sphereGroup B.disk x →+ ℤ
  a : sphereGroup B.disk x →+ ℝ
  cperiod : ChernPeriod B.disk M c
  aperiod : AreaPeriod B.disk M a
  J : MC.CompatibleJ M
  H₀ : X → ℝ
  gradient : MC.GradientFlow J H₀
  smale : MC.IsMorseSmale gradient
  calculation : HF08MFCalculationStatement U B D R A orient charts x c a J H₀
  point : B.S.cell 0
  hamiltonian : B.H point = H

attribute [local instance] HF08ConnectedArnoldWitness.topB HF08ConnectedArnoldWitness.topC
  HF08ConnectedArnoldWitness.normB HF08ConnectedArnoldWitness.realB
  HF08ConnectedArnoldWitness.topHB HF08ConnectedArnoldWitness.normC
  HF08ConnectedArnoldWitness.realC HF08ConnectedArnoldWitness.topHC
  HF08ConnectedArnoldWitness.chartB HF08ConnectedArnoldWitness.chartC

/-- The geometric output is required for each actual regular pair H,F. -/
def HF08ConnectedArnoldConstruction : Prop :=
  ∀ (F : Flow H), Regular F → Nonempty (HF08ConnectedArnoldWitness M H)

theorem hf08_fixedSet_transport {H' : Hamiltonian M} (h : H' = H)
    (F' : Flow H') (F : Flow H) (hf : FlowStatement M) :
    fixedSet F' = fixedSet F := by
  subst H'
  exact hf08_fixedSet_flow_eq F' hf F

/-- The actual small-Morse construction and algebraic computation
give the connected Arnold conclusion. No hypothesis of a bound on fixed
points or an abstract homology rank is used. -/
theorem hf08_connected_from_witness (K : HF08ConnectedArnoldWitness M H)
    (F : Flow H) (hreg : Regular F) : HF08ArnoldConclusion F ∧ HF08BettiFinite M := by
  obtain ⟨δ,hδ,hsmall⟩ := K.calculation K.oriented K.cperiod K.aperiod K.gradient K.smale
  obtain ⟨W,_,_,_⟩ := hsmall (δ/2) ⟨by linarith,by linarith⟩
  letI : Fintype W.criticalType := W.criticalFinite
  have h := hf08_actual_arnold_at W K.cperiod K.aperiod K.point
  have he := hf08_fixedSet_transport M H K.hamiltonian (K.B.F K.point) F
    W.generator_coordinates.flow
  rw [he] at h
  exact ⟨hf08_arnold_of_contractible_bound F hreg h, W.morse.computation.2.1⟩

theorem hf08_connected_arnold (K : HF08ConnectedArnoldConstruction M H)
    (F : Flow H) (hreg : Regular F) : HF08ArnoldConclusion F ∧ HF08BettiFinite M := by
  obtain ⟨W⟩ := K F hreg
  exact hf08_connected_from_witness M H W F hreg

end Connected

end ImplicitAtlas.Full.HF
end
