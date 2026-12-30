import ImplicitAtlas.Specs.Full.HF.FloerCalculation

/-!
# Flat split specification for `XT3_HAMILTONIAN_FLOER`

Decomposes `ImplicitAtlas.Full.HF.HamiltonianFloer` (Pardon, *An algebraic approach to virtual
fundamental cycles on moduli spaces of pseudo-holomorphic curves*, arXiv:1309.2370v6, §10 and
Appendices B.11, C.1–C.13, plus the MF calculation of §8.7.4) into eight mutually independent
flat `PROOF` obligations with explicit hypothesis currying and zero shared-witness quantifier
inversion:

1. `ContinuationStep` (`XT3_HF_CONTINUATION`): Pardon §10.1 (pp. 101–102) & §C.13.1 (pp. 191–192),
   `Ordinary.Continuation M`.
2. `CappedGeometryStep` (`XT3_HF_CAPPED_GEOMETRY`): Pardon Defs. 10.1.1–10.1.2, 10.2.1,
   10.2.3(i)–(iii), `HF08CappedGeometry M`.
3. `GlobalFlowStep` (`XT3_HF_GLOBAL_FLOW`): Pardon §§10.1, 10.5 & 10.8, two-sided periodicized
   Hamiltonian flow `HF08GlobalFlowStatement M` and existence of a regular Hamiltonian `(H, F)`.
4. `NeckDecayStep` (`XT3_HF_NECK_DECAY`): Pardon Props. B.11.1 & C.11.1, `RevisedNeckAnalysis`.
5. `TrajectoriesStep` (`XT3_HF_TRAJECTORIES`): Pardon Def. 10.2.3(iv)–(v) & §§B.9, C.9,
   `HF08CompactTrajectoryGeometry M ∧ Ordinary.Trajectories M`.
6. `ComponentsStep` (`XT3_HF_COMPONENTS`): Pardon §10.8, finite connected-component decomposition
   `Nonempty (HF08ComponentRestrictionData M H F)`.
7. `SmallMorseAtlasStep` (`XT3_HF_SMALL_MORSE_ATLAS`): Pardon §§10.5–10.6, small autonomous Morse
   local contracts and point atlas (`HF06SmallMorseLocalStatement` & `HF06SmallPointAtlasStatement`)
   over any universal Floer curve `U`.
8. `ConnectedCalculationStep` (`XT3_HF_CONNECTED_CALCULATION`): Pardon §§10.2–10.4, §10.7, §8.7.4 &
   Appendix C, constructing a connected Arnold witness `W : HF08ConnectedArnoldWitness M H` together
   with `∀ J H₀, HF08MFCalculationStatement W.U W.B W.D W.R W.A W.orient W.charts W.x W.c W.a J H₀`
   under the same existential witness `W` (preserving canonical degenerate-diagonal orientations).
-/

noncomputable section

open scoped Classical Manifold Topology ContDiff

namespace ImplicitAtlas.Full.HF.HamiltonianFloerSplit

open ImplicitAtlas.Full ImplicitAtlas.Full.HF

attribute [local instance]
  HF08ConnectedArnoldWitness.topB HF08ConnectedArnoldWitness.topC
  HF08ConnectedArnoldWitness.normB HF08ConnectedArnoldWitness.realB
  HF08ConnectedArnoldWitness.topHB HF08ConnectedArnoldWitness.normC
  HF08ConnectedArnoldWitness.realC HF08ConnectedArnoldWitness.topHC
  HF08ConnectedArnoldWitness.chartB HF08ConnectedArnoldWitness.chartC

/-- Uncurried continuation families and broken Morse flow-line geometry (Pardon §10.1, §C.13.1). -/
noncomputable def ContinuationAll : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (X : Type) [TopologicalSpace X] [ChartedSpace E X] (M : GW.ClosedSymplectic E X),
    Ordinary.Continuation M

/-- Uncurried capped orbit geometry, flows, covering space, periods, recapping, and cells
(Pardon Defs. 10.1.1–10.1.2, 10.2.1, 10.2.3(i)–(iii)). -/
noncomputable def CappedGeometryAll : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (X : Type) [TopologicalSpace X] [ChartedSpace E X] (M : GW.ClosedSymplectic E X),
    HF08CappedGeometry M

/-- Uncurried two-sided periodicized Hamiltonian flow and regular Hamiltonian existence
(Pardon §§10.1, 10.5, 10.8). -/
noncomputable def GlobalFlowAll : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (X : Type) [TopologicalSpace X] [ChartedSpace E X] (M : GW.ClosedSymplectic E X),
    HF08GlobalFlowStatement M ∧ ∃ (H : Hamiltonian M) (F : Flow H), Regular F

/-- Uncurried Gromov compactness and trajectory structure maps for Floer moduli spaces
(Pardon Def. 10.2.3(iv)–(v), §§B.9, C.9). -/
noncomputable def TrajectoriesAll : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (X : Type) [TopologicalSpace X] [ChartedSpace E X] (M : GW.ClosedSymplectic E X),
    HF08CompactTrajectoryGeometry M ∧ Ordinary.Trajectories M

/-- Uncurried finite connected-component decomposition of closed symplectic manifolds with
restricted Hamiltonians, flows, regular fixed points, and rational homology (Pardon §10.8). -/
noncomputable def ComponentsAll : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (X : Type) [TopologicalSpace X] [ChartedSpace E X] (M : GW.ClosedSymplectic E X)
    (H : Hamiltonian M) (F : Flow H), Regular F →
    Nonempty (HF08ComponentRestrictionData M H F)

/-- Uncurried small autonomous Morse local contracts and point atlas over any universal Floer
curve `U` on a connected closed symplectic manifold (Pardon §§10.5–10.6). -/
noncomputable def SmallMorseAtlasAll : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (X : Type) [TopologicalSpace X] [ChartedSpace E X] [ConnectedSpace X]
    (M : GW.ClosedSymplectic E X)
    {Bm Cm : ℕ → Type} [∀ r, TopologicalSpace (Bm r)] [∀ r, TopologicalSpace (Cm r)]
    {EBm : ℕ → Type} [∀ r, NormedAddCommGroup (EBm r)] [∀ r, NormedSpace ℝ (EBm r)]
    {HBm : ℕ → Type} [∀ r, TopologicalSpace (HBm r)]
    {ECm : ℕ → Type} [∀ r, NormedAddCommGroup (ECm r)] [∀ r, NormedSpace ℝ (ECm r)]
    {HCm : ℕ → Type} [∀ r, TopologicalSpace (HCm r)]
    {IBm : ∀ r, ModelWithCorners ℝ (EBm r) (HBm r)}
    {ICm : ∀ r, ModelWithCorners ℝ (ECm r) (HCm r)}
    [∀ r, ChartedSpace (HBm r) (Bm r)] [∀ r, ChartedSpace (HCm r) (Cm r)]
    (U : ∀ r, 1 ≤ r → AN.FloerUniversalCurve r (Bm r) (Cm r) (IBm r) (ICm r)),
    (∀ r h, (U r h).IsUniversal) →
    (∀ J H₀, HF06SmallMorseLocalStatement (M := M) U J H₀) ∧
    (∀ Z J H₀, HF06SmallPointAtlasStatement (M := M) U Z J H₀)

/-- Uncurried connected Floer implicit atlas witness bundled with the universal MF Novikov
calculation statement for all Morse–Smale pairs `(J, H₀)` (Pardon §§10.2–10.4, §10.7, §8.7.4). -/
noncomputable def ConnectedCalculationAll : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (X : Type) [TopologicalSpace X] [ChartedSpace E X] [ConnectedSpace X]
    (M : GW.ClosedSymplectic E X) (H : Hamiltonian M) (F : Flow H), Regular F →
    ∃ W : HF08ConnectedArnoldWitness M H,
      ∀ J H₀, HF08MFCalculationStatement W.U W.B W.D W.R W.A W.orient W.charts W.x W.c W.a J H₀

/-! ### The eight flat child obligations -/

/-- Child 1 (`XT3_HF_CONTINUATION`): Pardon §10.1 & §C.13.1. -/
noncomputable def ContinuationStep : Prop := ContinuationAll

/-- Child 2 (`XT3_HF_CAPPED_GEOMETRY`): Pardon Defs. 10.1.1–10.1.2, 10.2.1, 10.2.3(i)–(iii). -/
noncomputable def CappedGeometryStep : Prop := ContinuationAll → CappedGeometryAll

/-- Child 3 (`XT3_HF_GLOBAL_FLOW`): Pardon §§10.1, 10.5 & 10.8. -/
noncomputable def GlobalFlowStep : Prop := CappedGeometryAll → GlobalFlowAll

/-- Child 4 (`XT3_HF_NECK_DECAY`): Pardon Props. B.11.1 & C.11.1. -/
noncomputable def NeckDecayStep : Prop := RevisedNeckAnalysis

/-- Child 5 (`XT3_HF_TRAJECTORIES`): Pardon Def. 10.2.3(iv)–(v) & §§B.9, C.9. -/
noncomputable def TrajectoriesStep : Prop :=
  ContinuationAll → CappedGeometryAll → RevisedNeckAnalysis → TrajectoriesAll

/-- Child 6 (`XT3_HF_COMPONENTS`): Pardon §10.8. -/
noncomputable def ComponentsStep : Prop := CappedGeometryAll → ComponentsAll

/-- Child 7 (`XT3_HF_SMALL_MORSE_ATLAS`): Pardon §§10.5–10.6. -/
noncomputable def SmallMorseAtlasStep : Prop :=
  ContinuationAll → CappedGeometryAll → RevisedNeckAnalysis → TrajectoriesAll → SmallMorseAtlasAll

/-- Child 8 (`XT3_HF_CONNECTED_CALCULATION`): Pardon §§10.2–10.4, §10.7, §8.7.4 & Appendix C. -/
noncomputable def ConnectedCalculationStep : Prop :=
  ContinuationAll → CappedGeometryAll → RevisedNeckAnalysis → TrajectoriesAll →
    SmallMorseAtlasAll → ConnectedCalculationAll

end ImplicitAtlas.Full.HF.HamiltonianFloerSplit
end
