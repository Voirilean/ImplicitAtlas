import ImplicitAtlas.Impl.Full.HF.MFNovikovCalculation.Assembly

noncomputable section
open scoped Classical Manifold Topology ContDiff TensorProduct DirectSum
namespace ImplicitAtlas.Full.HF
open FA MC.Comparison
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

section Lifting
variable {T Z : SemiBase} (p : SemiMap T Z)
theorem hfVertexLift (h : boundaryLifting p) (v : Z.cell 0) :
    ∃ u : T.cell 0, p.app 0 u = v := by
  let b : LiftBoundary p v :=
    { part := fun m h _ _ => False.elim (by omega)
      part_app := fun m h _ _ => False.elim (by omega)
      part_face := fun h _ _ _ _ _ _ => False.elim (by omega) }
  obtain ⟨u, hu, _⟩ := h 0 v b
  exact ⟨u,hu⟩
end Lifting

section Actual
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

attribute [local instance] HF08ActualCalculation.criticalFinite
local notation "Λ" => HF08Novikov B.disk x c a
local notation "Γ₀" => HF08SphereGrading B.disk x c a
local notation "φ" => hfCapRingIso B.disk x c a W.capIso
local instance : RingHomInvPair (φ).symm.toRingHom (φ).toRingHom :=
  RingHomInvPair.of_ringEquiv (φ).symm
local instance : RingHomInvPair (φ).toRingHom (φ).symm.toRingHom :=
  RingHomInvPair.of_ringEquiv φ

/-- Compose the actual continuation, point restriction, open-thickening
comparison, invariant subatlas, mixed localization and resolution descent.
The last lift is obtained from boundary lifting in dimension zero. -/
theorem hfGlobalChainToFixed (w : B.S.cell 0) :
    ∃ u : (EQ.mfResolutionSemiBase W.fixedMF.F).cell 0,
      Nonempty (DgModule.H0Iso (W.global.descended.obj w) (W.fixedMF.Ht.vertexDg u)) := by
  obtain ⟨τ,hv,hw,e,_⟩ := W.continuation w
  obtain ⟨u,hu⟩ := hfVertexLift W.fixedMF.π W.fixedMF.boundary W.v
  let e₁ := W.restrictMF.descended.vertexIso W.v
  let e₂ := W.old_revised_MF.descended.vertexIso W.v
  let e₃ := W.revised_invariant_MF.descended.vertexIso W.v
  have e₄ : DgModule.H0Iso (W.invariantMF.descended.obj W.v) (W.fixedMF.descended.obj W.v) := by
    have e' := W.localization.isos.isoTotal.vertexIso W.v
    rw [W.localization.H_eq, W.localization.H₀_eq] at e'
    exact e'
  have e₅ : DgModule.H0Iso (W.fixedMF.descended.obj W.v) (W.fixedMF.Ht.vertexDg u) := by
    rw [← hu]
    exact (W.fixedMF.comparison.vertexIso u).symm
  exact ⟨u, ⟨((((e.trans e₁).trans e₂).trans e₃).trans e₄).trans e₅⟩⟩

/-- Once the explicitly stated geometry and MC04 chain comparison are
constructed, the claimed full direct-sum calculation follows algebraically.
There is no assumption of an isomorphism of Floer and singular homology. -/
theorem hfActualHomology (hc : ChernPeriod B.disk M c) (ha : AreaPeriod B.disk M a)
    (w : B.S.cell 0) :
    ∃ q : W.global.homology w ≃ₛₗ[(φ).symm.toRingHom] HF08SingularSum B.disk x c a,
      ∀ n z, z ∈ hfHomologyPiece (W.global.descended.obj w) n ↔
        hfSingularDegree B.disk x c a n (q z) := by
  obtain ⟨u,⟨e⟩⟩ := hfGlobalChainToFixed W w
  have hbase : BaseChange W.descents.data Γ₀ X (Module.finrank ℝ E) ∧
      RankFormula W.descents.data Γ₀ X (Module.finrank ℝ E) :=
    W.morse.computation.2.2 B.disk x c a hc ha
  obtain ⟨base,rank⟩ := hbase
  obtain ⟨b,hb⟩ := base.2
  let q₀ := hfH0HomologyIso e
  let q₁ := hfMorseHomologyIso B.disk x c a W.capIso W.descents.data
    (W.fixedMF.Ht.vertexDg u) (W.morse.coordinates u)
  let q₂ := hfSingularWindowIso B.disk x c a (Module.finrank ℝ E)
    W.morse.computation.2.1 W.rationalization
  refine ⟨q₀.trans (q₁.trans (b.trans q₂)), ?_⟩
  intro n z
  exact (hfH0HomologyIso_degree e n z).trans
    ((hfMorseHomologyIso_degree B.disk x c a W.capIso W.descents.data _ (W.morse.coordinates u) n (q₀ z)).trans
      ((hb n (q₁ (q₀ z))).trans
        (hfSingularWindowIso_degree B.disk x c a _ W.morse.computation.2.1 W.rationalization n
          (b (q₁ (q₀ z))))))

theorem hfActualVertexHomology (hc : ChernPeriod B.disk M c) (ha : AreaPeriod B.disk M a)
    (v : (EQ.mfResolutionSemiBase W.global.F).cell 0) :
    ∃ q : HF08VertexHomology (W.global.Ht.vertexDg v) ≃ₛₗ[(φ).symm.toRingHom]
        HF08SingularSum B.disk x c a,
      ∀ n z, z ∈ hfHomologyPiece (W.global.Ht.vertexDg v) n ↔
        hfSingularDegree B.disk x c a n (q z) := by
  obtain ⟨q,hq⟩ := hfActualHomology W hc ha (W.global.π.app 0 v)
  exact ⟨(W.global.vertexHomologyIso v).trans q, fun n z =>
    (W.global.vertexHomologyIso_degree v n z).trans (hq n _)⟩

/-- The same computation supplies actual finite free rank over the
sphere-ring through the period-preserving coefficient isomorphism. -/
theorem hfActualRank (hc : ChernPeriod B.disk M c) (ha : AreaPeriod B.disk M a)
    (w : B.S.cell 0) :
    Nonempty (W.global.homology w ≃ₛₗ[(φ).symm.toRingHom]
      (Fin (bettiSum X (Module.finrank ℝ E)) → Λ)) := by
  obtain ⟨u,⟨e⟩⟩ := hfGlobalChainToFixed W w
  have hbase : BaseChange W.descents.data Γ₀ X (Module.finrank ℝ E) ∧
      RankFormula W.descents.data Γ₀ X (Module.finrank ℝ E) :=
    W.morse.computation.2.2 B.disk x c a hc ha
  obtain ⟨_,⟨rank⟩⟩ := hbase
  exact ⟨(hfH0HomologyIso e).trans
    ((hfMorseHomologyIso B.disk x c a W.capIso W.descents.data _ (W.morse.coordinates u)).trans rank)⟩
theorem hfActualVertexRank (hc : ChernPeriod B.disk M c) (ha : AreaPeriod B.disk M a)
    (v : (EQ.mfResolutionSemiBase W.global.F).cell 0) :
    Nonempty (HF08VertexHomology (W.global.Ht.vertexDg v) ≃ₛₗ[(φ).symm.toRingHom]
      (Fin (bettiSum X (Module.finrank ℝ E)) → Λ)) := by
  obtain ⟨e⟩ := hfActualRank W hc ha (W.global.π.app 0 v)
  exact ⟨(W.global.vertexHomologyIso v).trans e⟩

/-- The actual capped generators are the cap-group torsors of all actual
periodic orbits. This equivalence uses the same cover as the MF carrier. -/
def hfActualOrbitEquiv (v : B.S.cell 0) :
    B.P.gen v ≃ Periodic (B.H v) x × sphereGroup B.disk x :=
  (W.generator v).trans (hfCappedOrbitEquiv B.disk x (B.H v) W.generator_coordinates.cover)

include W in
theorem hfActualPeriodicFinite [FiniteDimensional ℝ E] (v : B.S.cell 0) :
    Finite (Periodic (B.H v) x) :=
  hfPeriodicFinite x (B.H v) (B.F v) (B.regular v) W.generator_coordinates.flow

/-- The actual chain group has one free coordinate per genuine periodic
orbit, using the C1 Finsupp basis and its specified MF coordinate readout. -/
def hfActualChainCoordinates [FiniteDimensional ℝ E]
    (v : (EQ.mfResolutionSemiBase W.global.F).cell 0) :
    (W.global.Ht.vertexDg v).toGradedModule.carrier ≃ₛₗ[(φ).symm.toRingHom]
      (Fin (Nat.card (Periodic (B.H (v.toSemiMap.app 0 (topStdSimplex 0))) x)) → Λ) := by
  let I := Periodic (B.H (v.toSemiMap.app 0 (topStdSimplex 0))) x
  letI : Finite I := hfActualPeriodicFinite W (v.toSemiMap.app 0 (topStdSimplex 0))
  exact (W.generator_coordinates.coordinates v).trans
    ((Finsupp.linearEquivFunOnFinite Λ Λ I).trans
      (LinearEquiv.funCongrLeft Λ Λ (Finite.equivFin I).symm))

include W in
theorem hfActualGeneratorReadout :
    HF08ActualGeneratorReadout B D x c a W.capIso :=
  ⟨W.periods, W.generator, W.generator_actual, W.recaps⟩

end Actual

end ImplicitAtlas.Full.HF
end
