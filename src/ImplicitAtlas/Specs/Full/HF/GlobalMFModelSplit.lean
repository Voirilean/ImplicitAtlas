import ImplicitAtlas.Specs.Full.HF.ConnectedMFCalcSplit

/-!
# Flat 4-way split specification for `XT3_HF_GLOBAL_MF_MODEL`

Decomposes `GlobalMFModelStep` (Pardon §§7.7, 8.7.4, 10.7) into four mutually independent flat
`PROOF` subcards via an explicit structured period/generator bundle (`GlobalMFPeriodBundle`):

1. `GlobalMFPeriodsStep` (`XT3_HF_GLOBAL_MF_PERIODS`): given `OD : OrdinaryDiagramBundle M H`,
   constructs `GlobalMFPeriodBundle OD` packaging `capIso`, `generator`, `generator_actual`,
   `periods`, `recaps`, and `triangle_recaps`.
2. `GlobalMFDegenerateStep` (`XT3_HF_GLOBAL_MF_DEGENERATE`): given `OD` and `OA`, constructs
   `HF08ActualDegenerateReadout OD.D OA.A OA.orient` (Pardon Definition 7.7.6).
3. `GlobalMFResolutionStep` (`XT3_HF_GLOBAL_MF_RESOLUTION`): given `OD`, `OA`, and
   `GP : GlobalMFPeriodBundle OD`, proves `HF08MFResolutionStatement` (Pardon §8.7.4 & Prop. 8.7.11)
   for the global ordinary diagram `OD.D`, atlas `OA.A`, and orientation `OA.orient`.
4. `GlobalMFDescentModelStep` (`XT3_HF_GLOBAL_MF_DESCENT_MODEL`): given `OD`, `OA`, `GP`,
   `HF08ActualDegenerateReadout`, and `HF08MFResolutionStatement`, constructs
   `HF08MFModel` (descending the augmented MF resolution diagram to `OD.B.S.toSemiBase` and
   producing the vertex/edge comparison `DescentComparison`).
-/

noncomputable section

open scoped Classical Manifold Topology ContDiff

namespace ImplicitAtlas.Full.HF.GlobalMFModelSplit

open ImplicitAtlas.Full ImplicitAtlas.Full.HF
open ImplicitAtlas.Full.HF.HamiltonianFloerMorseMF
open ImplicitAtlas.Full.HF.ConnectedMFCalcSplit
open FA MC.Comparison

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

attribute [local instance] Ordinary.Package.norm Ordinary.Package.real Ordinary.Package.fd

section Bundles

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [ConnectedSpace X]
  {M : GW.ClosedSymplectic E X} {H : Hamiltonian M}

/-- Sub-stage 1 bundle (`XT3_HF_GLOBAL_MF_PERIODS`): cap-change isomorphism, capped-orbit
generator readout, Conley-Zehnder / action / period compatibility, and recapping identities. -/
structure GlobalMFPeriodBundle (OD : OrdinaryDiagramBundle M H) where
  capIso : capChangeGroup X ≃+ sphereGroup OD.B.disk OD.x
  generator : ∀ v, OD.B.P.gen v ≃ P_H OD.B.disk (OD.B.H v) OD.x
  generator_actual : ∀ v p,
    (generator v p).val.base.loop = (OD.B.periodic v p).val.base.loop ∧
    HEq (generator v p).val.cap (OD.B.periodic v p).val.cap ∧
    conleyZehnder OD.B.disk (OD.B.F v) (generator v p) (OD.B.P.grade v p) ∧
    actionValue OD.B.disk (generator v p) (OD.B.P.action v p)
  periods : OD.D.gen.gr = (hfCapGrading OD.B.disk OD.x OD.c OD.a capIso).gr ∧
    OD.D.gen.a = (hfCapGrading OD.B.disk OD.x OD.c OD.a capIso).a
  recaps : ∀ g v p, Recaps OD.B.disk (capIso g.toAdd)
    (generator v p).val (generator v (OD.D.gen.act v g p)).val
  triangle_recaps : ∀ v (b : capChangeGroup X) (p q : P_H OD.B.disk (OD.B.H v) OD.x),
    Recaps OD.B.disk (capIso b) p.val q.val ↔
      Recapped b (toANOrbit OD.B.disk OD.B.triangle OD.B.comparison p)
        (toANOrbit OD.B.disk OD.B.triangle OD.B.comparison q)

end Bundles

/-! ### The four flat child obligations -/

/-- Child 1 (`XT3_HF_GLOBAL_MF_PERIODS`): cap-change isomorphism, capped-orbit generator
readout, Conley-Zehnder / action / period compatibility, and recapping identities. -/
noncomputable def GlobalMFPeriodsStep : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {X : Type} [TopologicalSpace X] [ChartedSpace E X] [ConnectedSpace X]
    {M : GW.ClosedSymplectic E X} {H : Hamiltonian M}
    (OD : OrdinaryDiagramBundle M H),
    Nonempty (GlobalMFPeriodBundle OD)

/-- Child 2 (`XT3_HF_GLOBAL_MF_DEGENERATE`): actual degenerate-diagonal readout
(Pardon Definition 7.7.6) for the global ordinary diagram `OD.D`, atlas `OA.A`, and
coherent orientation `OA.orient`. -/
noncomputable def GlobalMFDegenerateStep : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {X : Type} [TopologicalSpace X] [ChartedSpace E X] [ConnectedSpace X]
    {M : GW.ClosedSymplectic E X} {H : Hamiltonian M}
    (OD : OrdinaryDiagramBundle M H) (OA : OrdinaryAtlasBundle OD),
    Nonempty (HF08ActualDegenerateReadout OD.D OA.A OA.orient)

/-- Child 3 (`XT3_HF_GLOBAL_MF_RESOLUTION`): existence of the augmented MF resolution
(Pardon §8.7.4 & Prop. 8.7.11) on `OD.D`, `OA.A`, `OA.orient` over the Novikov ring
`(hfCapGrading ..., hfCapGraded ...)`. -/
noncomputable def GlobalMFResolutionStep : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {X : Type} [TopologicalSpace X] [ChartedSpace E X] [ConnectedSpace X]
    {M : GW.ClosedSymplectic E X} {H : Hamiltonian M}
    (OD : OrdinaryDiagramBundle M H) (OA : OrdinaryAtlasBundle OD)
    (GP : GlobalMFPeriodBundle OD),
    HF08MFResolutionStatement OD.D OA.A OA.orient
      (hfCapGrading OD.B.disk OD.x OD.c OD.a GP.capIso)
      (hfCapGraded OD.B.disk OD.x OD.c OD.a GP.capIso)

/-- Child 4 (`XT3_HF_GLOBAL_MF_DESCENT_MODEL`): descends the augmented MF resolution diagram
along `π : mfResolutionSemiBase F → OD.B.S.toSemiBase` using the degenerate-diagonal readout
and resolution statement to construct `HF08MFModel`. -/
noncomputable def GlobalMFDescentModelStep : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {X : Type} [TopologicalSpace X] [ChartedSpace E X] [ConnectedSpace X]
    {M : GW.ClosedSymplectic E X} {H : Hamiltonian M}
    (OD : OrdinaryDiagramBundle M H) (OA : OrdinaryAtlasBundle OD)
    (GP : GlobalMFPeriodBundle OD),
    HF08ActualDegenerateReadout OD.D OA.A OA.orient →
    HF08MFResolutionStatement OD.D OA.A OA.orient
      (hfCapGrading OD.B.disk OD.x OD.c OD.a GP.capIso)
      (hfCapGraded OD.B.disk OD.x OD.c OD.a GP.capIso) →
    Nonempty (HF08MFModel
      (hfCapGrading OD.B.disk OD.x OD.c OD.a GP.capIso)
      (hfCapGraded OD.B.disk OD.x OD.c OD.a GP.capIso)
      OD.D OA.A OA.orient)

end ImplicitAtlas.Full.HF.GlobalMFModelSplit
end
