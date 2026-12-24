import ImplicitAtlas.Impl.Full.HF.FloerCalculation.TensorFormula

/-! The closed §10 specification. The three locked transparent
definitions are retained; the actual computation uses the degreewise
integral-homology tensors and the original MF differential module.
All geometry and MF construction are conclusions in HamiltonianFloer. -/
noncomputable section
open scoped Classical Manifold Topology ContDiff TensorProduct DirectSum
namespace ImplicitAtlas.Full.HF
open FA MC.Comparison
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

/-- The formula in the locked target. It is asserted below only for
the actual two-sided periodicized Hamiltonian flow. -/
def contractibleOrbitBound (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type} [TopologicalSpace M] [ChartedSpace E M]
    (flow : ℝ → M → M) : Prop :=
  timeOneRegular E flow →
    {x : M | flow 1 x = x}.Finite ∧
    (∑ k ∈ Finset.range (Module.finrank ℝ E + 1), Module.finrank ℚ (VFC.HQ k M)) ≤
      (contractibleFixed (flow 1) (fun x z => flow (Complex.arg z.val / (2 * Real.pi)) x)).ncard ∧
    (contractibleFixed (flow 1) (periodLoop flow)).ncard ≤ {x : M | flow 1 x = x}.ncard

/-- The ungraded tensor-product formula. The actual graded readout
below uses the direct sum of integral-homology tensors in each degree. -/
def floerModuleComparison (R : Type) [CommRing R] (F : Type) [AddCommGroup F] [Module R F]
    (H : Type) [AddCommGroup H] : Prop :=
  Nonempty (F ≃ₗ[R] TensorProduct ℤ R H)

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

local notation "Λc" => hfCapRing B.disk x c a W.capIso
local notation "G₀" => hfCapGraded B.disk x c a W.capIso
local notation "φ" => hfCapRingIso B.disk x c a W.capIso
local instance : CommRing Λc := hf08CapComm B.disk x c a W.capIso
local instance : Nontrivial Λc := hf08CapNontrivial B.disk x c a W.capIso
local instance : RingHomInvPair (φ).symm.toRingHom (φ).toRingHom :=
  RingHomInvPair.of_ringEquiv (φ).symm
local instance : RingHomInvPair (φ).toRingHom (φ).symm.toRingHom :=
  RingHomInvPair.of_ringEquiv (φ)

/-- Theorem 10.7.1 and (10.7.4)--(10.7.6) for the very same
cap-ring dg module, not an independently quantified abstract module.
The ring is identified with the sphere-indexed Novikov ring by φ.
There is no claimed canonical choice of comparison. -/
def HF08ActualFloerResult : Prop :=
  HF08ActualGeneratorReadout B D x c a W.capIso ∧
  (∀ v : (EQ.mfResolutionSemiBase W.global.F).cell 0,
    let C := W.global.Ht.vertexDg v
    (∃ e : differentialHomology C.d.toLinearMap C.d_sq ≃ₛₗ[(φ).symm.toRingHom]
        (HF08Novikov B.disk x c a ⊗[ℤ] HF08IntegralHomology X),
      ∀ n q, hf08_quotientComparison C q ∈ hfHomologyPiece C n ↔
        hfSingularDegree B.disk x c a n ((hf08SingularTensorIso B.disk x c a).symm (e q))) ∧
    HF08RankReadout (B.F (v.toSemiMap.app 0 (topStdSimplex 0))) Λc G₀ C) ∧
  (∀ w : B.S.cell 0,
    let C := W.global.descended.obj w
    (∃ e : differentialHomology C.d.toLinearMap C.d_sq ≃ₛₗ[(φ).symm.toRingHom]
        (HF08Novikov B.disk x c a ⊗[ℤ] HF08IntegralHomology X),
      ∀ n q, hf08_quotientComparison C q ∈ hfHomologyPiece C n ↔
        hfSingularDegree B.disk x c a n ((hf08SingularTensorIso B.disk x c a).symm (e q))) ∧
    HF08ArnoldConclusion (B.F w)) ∧
  HF08BettiFinite M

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

/-- The same ordinary family, charts and orientations supply all
Morse-small comparisons. The inputs to each local statement are
actual compatible J, Morse function, and gradient trajectory data.
The constructed C witnesses, rather than only an existential
isomorphism of arbitrary modules, carry the graded result. -/
def HF08ConnectedFloerOutput (K : HF08ConnectedArnoldWitness M H) : Prop :=
  (∀ J H₀, HF06SmallMorseLocalStatement (M := M) K.U J H₀) ∧
  (∀ Z J H₀, HF06SmallPointAtlasStatement (M := M) K.U Z J H₀) ∧
  ∀ (J : MC.CompatibleJ M) (H₀ : X → ℝ) (F : MC.GradientFlow J H₀), MC.IsMorseSmale F →
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) δ,
      ∃ W : HF08ActualCalculation K.U K.B K.D K.R K.A K.orient K.charts K.x K.c K.a J
        (smallMorse H₀ ε),
        (∀ t p, W.morseFlow.act t p = F.act (ε*t) p) ∧
        MC.criticalLocus E (smallMorse H₀ ε) = MC.criticalLocus E H₀ ∧
        (∀ p, MC.morseIndex E (smallMorse H₀ ε) p = MC.morseIndex E H₀ p) ∧
        HF08ActualFloerResult W

end Connected

section Closed
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  (M : GW.ClosedSymplectic E X) (H : Hamiltonian M) (F : Flow H)

attribute [local instance] HF08ComponentRestrictionData.indexFinite
  HF08ComponentRestrictionData.topPiece HF08ComponentRestrictionData.chartPiece
  HF08ComponentRestrictionData.connectedPiece

/-- The raw geometric laws, the actual finite connected component
decomposition, and one genuine ordinary and MF family on every
component. The comparison uses the sphere group of that component,
so it does not identify distinct components by a single basepoint. -/
def HF08FullComponentOutput : Prop :=
  ∃ K : HF08ComponentRestrictionData M H F,
    ∀ i, HF08CappedGeometry (K.component i) ∧ HF08CompactTrajectoryGeometry (K.component i) ∧
      Ordinary.Continuation (K.component i) ∧ Ordinary.Trajectories (K.component i) ∧
      ∃ W : HF08ConnectedArnoldWitness (K.component i) (K.ham i), HF08ConnectedFloerOutput W

/-- Full §10 statement on a given closed symplectic manifold. Existence
of a regular Hamiltonian is itself an output, so the Floer statement
cannot be obtained merely by a vacuous conditional on regularity. -/
def HF08ClosedFloer : Prop :=
  HF08CappedGeometry M ∧ HF08CompactTrajectoryGeometry M ∧
  Ordinary.Continuation M ∧ Ordinary.Trajectories M ∧ RevisedNeckAnalysis ∧
  HF08GlobalFlowStatement M ∧ HF08CoordinateRegularity M ∧ HF08BettiFinite M ∧
  (∃ (H : Hamiltonian M) (F : Flow H), Regular F ∧ HF08FullComponentOutput M H F) ∧
  ∀ (H : Hamiltonian M) (F : Flow H), Regular F →
    HF08FullComponentOutput M H F ∧ HF08ArnoldConclusion F ∧
    ∀ flow, HF08GlobalExtension F flow → contractibleOrbitBound E flow

end Closed

/-- Pardon §10, including Appendix C and the actual MF model of
§8.7.4. This is a closed SPEC proposition, not a theorem claiming
that the unresolved geometric constructions have already been proved. -/
def HamiltonianFloer : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (X : Type) [TopologicalSpace X] [ChartedSpace E X] (M : GW.ClosedSymplectic E X),
      HF08ClosedFloer M

end ImplicitAtlas.Full.HF
end
