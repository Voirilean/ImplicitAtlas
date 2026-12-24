import ImplicitAtlas.Impl.Full.HF.ArnoldRankComparison.Actual

noncomputable section
open scoped Classical Manifold Topology ContDiff TensorProduct
namespace ImplicitAtlas.Full.HF
open FA MC.Comparison
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

section Coefficients
variable {X : Type} [TopologicalSpace X] (D : DiskChain) (x : X)
  (c : sphereGroup D x →+ ℤ) (a : sphereGroup D x →+ ℝ)
  (capIso : capChangeGroup X ≃+ sphereGroup D x)

/-- A CommRing structure on the *existing* cap-coordinate convolution
ring. Its multiplication is unchanged; commutativity is the actual
convolution proof from C1. -/
def hf08CapComm : CommRing (hfCapRing D x c a capIso) :=
  { (inferInstance : Ring (hfCapRing D x c a capIso)) with
    mul_comm := hfConvComm (hfCapGrading D x c a capIso) }

/-- The same ring is nontrivial by the actual sphere-coordinate
isomorphism, not a passage to any fraction field. -/
theorem hf08CapNontrivial : Nontrivial (hfCapRing D x c a capIso) := by
  letI := hfSphereNontrivial D x c a
  let e := hfCapRingIso D x c a capIso
  exact ⟨e 0, e 1, fun h => zero_ne_one (e.injective h)⟩
end Coefficients

section Application
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X}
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

/-- The locked rank readout is constructed for the actual same MF dg
vertex after returning its semilinear sphere coordinates to ordinary
linear coordinates over the cap-indexed but isomorphic Novikov ring.
No ranks or arbitrary chain complex are supplied as hypotheses. -/
theorem hf08_actual_rankReadout [FiniteDimensional ℝ E] [ConnectedSpace X]
    (hc : ChernPeriod B.disk M c) (ha : AreaPeriod B.disk M a)
    (v : (EQ.mfResolutionSemiBase W.global.F).cell 0) :
    HF08RankReadout (B.F (v.toSemiMap.app 0 (topStdSimplex 0))) Λc G₀
      (W.global.Ht.vertexDg v) := by
  let z := v.toSemiMap.app 0 (topStdSimplex 0)
  let e := hf08_linearizeCoordinates (φ).symm (hfActualChainCoordinates W v)
  obtain ⟨h⟩ := hfActualVertexRank W hc ha v
  let h' := hf08_linearizeCoordinates (φ).symm h
  have he : (W.global.Ht.vertexDg v).toGradedModule.carrier ≃ₗ[Λc]
      (Fin ((fixedSet (B.F z)).ncard) → Λc) := by
    rw [← hf08_periodic_card (B.F z) x W.generator_coordinates.flow]
    exact e
  have hh : HF08VertexHomology (W.global.Ht.vertexDg v) ≃ₗ[Λc]
      (Fin (HF08BettiSum E X) → Λc) := by
    rw [hf08_betti_eq_mc04 E X]
    exact h'
  exact ⟨⟨he⟩, ⟨(hf08_quotientComparison (W.global.Ht.vertexDg v)).trans hh⟩⟩

include W in
theorem hf08_actual_arnold_at [FiniteDimensional ℝ E] [ConnectedSpace X]
    (hc : ChernPeriod B.disk M c) (ha : AreaPeriod B.disk M a) (w : B.S.cell 0) :
    HF08BettiSum E X ≤ (fixedSet (B.F w)).ncard := by
  obtain ⟨v,hv⟩ := hfVertexLift W.global.π W.global.boundary w
  have hz : v.toSemiMap.app 0 (topStdSimplex 0) = w :=
    (W.global.projection v).symm.trans hv
  have h := hf08_rank_readout_bound _ _ _ _ (hf08_actual_rankReadout W hc ha v)
  exact h.trans_eq (congrArg (fun z : B.S.cell 0 => (fixedSet (B.F z)).ncard) hz)

local instance : RingHomInvPair (φ).symm.toRingHom (φ).toRingHom :=
  RingHomInvPair.of_ringEquiv (φ).symm
local instance : RingHomInvPair (φ).toRingHom (φ).symm.toRingHom :=
  RingHomInvPair.of_ringEquiv (φ)

/-- The full degree-preserving calculation refers to the very same
HF07 differentialHomology quotient used in the rank comparison. -/
theorem hf08_actual_graded_vertex (hc : ChernPeriod B.disk M c) (ha : AreaPeriod B.disk M a)
    (v : (EQ.mfResolutionSemiBase W.global.F).cell 0) :
    let C := W.global.Ht.vertexDg v
    ∃ e : differentialHomology C.d.toLinearMap C.d_sq ≃ₛₗ[(φ).symm.toRingHom]
        HF08SingularSum B.disk x c a,
      ∀ n q, hf08_quotientComparison C q ∈ hfHomologyPiece C n ↔
        hfSingularDegree B.disk x c a n (e q) := by
  obtain ⟨e,he⟩ := hfActualVertexHomology W hc ha v
  exact ⟨(hf08_quotientComparison _).trans e, fun n q => he n _⟩

theorem hf08_actual_graded_descended (hc : ChernPeriod B.disk M c) (ha : AreaPeriod B.disk M a)
    (v : B.S.cell 0) :
    let C := W.global.descended.obj v
    ∃ e : differentialHomology C.d.toLinearMap C.d_sq ≃ₛₗ[(φ).symm.toRingHom]
        HF08SingularSum B.disk x c a,
      ∀ n q, hf08_quotientComparison C q ∈ hfHomologyPiece C n ↔
        hfSingularDegree B.disk x c a n (e q) := by
  obtain ⟨e,he⟩ := hfActualHomology W hc ha v
  exact ⟨(hf08_quotientComparison _).trans e, fun n q => he n _⟩

end Application

section ArnoldConclusion
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X}
  {H : Hamiltonian M}

/-- Corollary 10.7.3 for the actual Hamiltonian flow, with the stronger
contractible-orbit count followed by the full fixed-point count. -/
def HF08ArnoldConclusion (F : Flow H) : Prop :=
  {y : X | timeOne F y = y}.Finite ∧
  HF08BettiSum E X ≤ (fixedSet F).ncard ∧
  (fixedSet F).ncard ≤ {y : X | timeOne F y = y}.ncard

theorem hf08_arnold_of_contractible_bound [FiniteDimensional ℝ E]
    (F : Flow H) (hr : Regular F) (h : HF08BettiSum E X ≤ (fixedSet F).ncard) :
    HF08ArnoldConclusion F :=
  ⟨timeOne_fixed_finite F hr,h,contractibleFixed_card_le F hr⟩

theorem hf08_globalFixed_eq (F : Flow H) {flow : ℝ → X → X}
    (h : HF08GlobalExtension F flow) :
    contractibleFixed (flow 1) (periodLoop flow) = fixedSet F := by
  have ht : flow 1 = timeOne F := h.1 1 (by simp)
  ext y
  change (flow 1 y = y ∧ _) ↔ (timeOne F y = y ∧ _)
  rw [ht]
  constructor
  · rintro ⟨hy,u,hu⟩
    exact ⟨hy,u,fun z => (hu z).trans (congrFun (h.2.2.2.2 y hy) z)⟩
  · rintro ⟨hy,u,hu⟩
    exact ⟨hy,u,fun z => (hu z).trans (congrFun (h.2.2.2.2 y hy) z).symm⟩

theorem hf08_globalRegular_iff [FiniteDimensional ℝ E]
    (F : Flow H) {flow : ℝ → X → X} (h : HF08GlobalExtension F flow) :
    timeOneRegular E flow ↔ Regular F := by
  have ht : flow 1 = F.evolution 1 := h.1 1 (by simp)
  have hm : timeOneRegular E flow = timeOneRegular E F.evolution := by
    unfold timeOneRegular
    rw [ht]
  rw [hm]
  exact (coordinateRegularityStatement M H F).symm

theorem hf08_globalArnold [FiniteDimensional ℝ E] (F : Flow H) {flow : ℝ → X → X}
    (h : HF08GlobalExtension F flow) (hr : timeOneRegular E flow)
    (hArnold : HF08ArnoldConclusion F) :
    {y : X | flow 1 y = y}.Finite ∧
      HF08BettiSum E X ≤ (contractibleFixed (flow 1) (periodLoop flow)).ncard ∧
      (contractibleFixed (flow 1) (periodLoop flow)).ncard ≤ {y : X | flow 1 y = y}.ncard := by
  have ht : flow 1 = timeOne F := h.1 1 (by simp)
  rw [hf08_globalFixed_eq F h, ht]
  exact hArnold

end ArnoldConclusion

end ImplicitAtlas.Full.HF
end
