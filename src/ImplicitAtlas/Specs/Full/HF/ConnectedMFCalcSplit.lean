import ImplicitAtlas.Specs.Full.HF.HamiltonianFloerMorseMF

/-!
# Flat 5-way split specification for `XT3_HF_CONNECTED_MF_CALC`

Decomposes `ConnectedMFCalcStep` (Pardon §§10.2–10.4, §10.7, §8.7.4 & Appendix C) into five
mutually independent flat `PROOF` subcards via explicit structured bundles (zero shared-witness
quantifier inversion):

1. `OrdinaryDiagramStep` (`XT3_HF_ORDINARY_DIAGRAM`): constructs `OrdinaryDiagramBundle M H`,
   packaging the universal Floer curve family `U`, ordinary parameter `B`, diagram `D`,
   realization `R`, basepoint `x`, Chern/area periods `(c, a)`, reference Morse-Smale pair
   `(J, H₀, gradient, smale)`, and target vertex for `H`.
2. `OrdinaryAtlasStep` (`XT3_HF_ORDINARY_ATLAS`): given `OD : OrdinaryDiagramBundle M H`,
   constructs `OrdinaryAtlasBundle OD`, packaging the global equivariant corner atlas `A`,
   coherent orientation `orient`, ordinary chart readouts `charts`, and orientation compatibility.
3. `GlobalMFModelStep` (`XT3_HF_GLOBAL_MF_MODEL`): given `OD` and `OA`, constructs
   `GlobalMFModelBundle OD OA`, packaging `capIso`, `generator`, `global : HF08MFModel`,
   `generator_coordinates`, `global_degenerate`, and `global_descent`.
4. `PointLocalizationGeomStep` (`XT3_HF_POINT_LOCALIZATION_GEOM`): given `SmallMorseLocalAll`,
   `SmallPointAtlasAll`, `OD`, `OA`, and a Morse-Smale pair `(J, H₀, F₀)`, constructs for all
   sufficiently small `ε > 0` the geometric point-restriction and S¹-localization bundle
   `PointLocalizationGeomBundle OD OA J (smallMorse H₀ ε)`.
5. `PointMFComparisonStep` (`XT3_HF_POINT_MF_CALC`): given `OD`, `OA`, `GM`, and
   `PL : PointLocalizationGeomBundle OD OA J (smallMorse H₀ ε)` for `ε > 0`, constructs
   `PointMFComparisonBundle OD OA GM PL F₀ ε`, packaging the point/revised/invariant/fixed MF
   models, chart and zig-zag localization comparisons, Morse descent readout, rigid trajectory
   bijection, rationalization, and continuation isomorphisms.
-/

noncomputable section

open scoped Classical Manifold Topology ContDiff

namespace ImplicitAtlas.Full.HF.ConnectedMFCalcSplit

open ImplicitAtlas.Full ImplicitAtlas.Full.HF
open ImplicitAtlas.Full.HF.HamiltonianFloerMorseMF
open FA MC.Comparison

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

attribute [local instance] Ordinary.Package.norm Ordinary.Package.real Ordinary.Package.fd

section Bundles

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [ConnectedSpace X]
  (M : GW.ClosedSymplectic E X) (H : Hamiltonian M)

/-- Stage 1 bundle (`XT3_HF_ORDINARY_DIAGRAM`): universal Floer curve family, ordinary parameter
package, equivariant flow category diagram, Gromov realization, basepoint, Chern/area periods,
reference Morse-Smale pair, and target vertex for `H`. -/
structure OrdinaryDiagramBundle where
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
  x : X
  c : sphereGroup B.disk x →+ ℤ
  a : sphereGroup B.disk x →+ ℝ
  cperiod : ChernPeriod B.disk M c
  aperiod : AreaPeriod B.disk M a
  J : MC.CompatibleJ M
  H₀ : X → ℝ
  gradient : MC.GradientFlow J H₀
  smale : MC.IsMorseSmale gradient
  point : B.S.cell 0
  hamiltonian : B.H point = H

attribute [local instance]
  OrdinaryDiagramBundle.topB OrdinaryDiagramBundle.topC
  OrdinaryDiagramBundle.normB OrdinaryDiagramBundle.realB
  OrdinaryDiagramBundle.topHB OrdinaryDiagramBundle.normC
  OrdinaryDiagramBundle.realC OrdinaryDiagramBundle.topHC
  OrdinaryDiagramBundle.chartB OrdinaryDiagramBundle.chartC

variable {M H}

/-- Stage 2 bundle (`XT3_HF_ORDINARY_ATLAS`): global equivariant corner implicit atlas,
coherent orientation, ordinary chart readouts, and orientation compatibility. -/
structure OrdinaryAtlasBundle (OD : OrdinaryDiagramBundle M H) where
  A : EquivariantCornerAtlas OD.D
  orient : CornerAtlas.EquivariantCoherentOrientation OD.D A
  charts : ∀ t s, Ordinary.Charts OD.U OD.R A t s
  oriented : ∀ t s, Ordinary.Oriented orient (charts t s)

/-- Stage 3 bundle (`XT3_HF_GLOBAL_MF_MODEL`): cap-change isomorphism, capped-orbit generator
readout, global MF-Novikov model, orbit coordinates, degenerate-diagonal readout, and descent. -/
structure GlobalMFModelBundle (OD : OrdinaryDiagramBundle M H)
    (OA : OrdinaryAtlasBundle OD) where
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
  global : HF08MFModel (hfCapGrading OD.B.disk OD.x OD.c OD.a capIso)
    (hfCapGraded OD.B.disk OD.x OD.c OD.a capIso) OD.D OA.A OA.orient
  generator_coordinates : HF08OrbitCoordinates OD.x OD.B OD.c OD.a capIso global generator
  global_degenerate : HF08ActualDegenerateReadout OD.D OA.A OA.orient
  global_descent : HF08MFDescentStatement OD.D OA.A OA.orient
    (hfCapGrading OD.B.disk OD.x OD.c OD.a capIso)
    (hfCapGraded OD.B.disk OD.x OD.c OD.a capIso)

/-- Stage 4 bundle (`XT3_HF_POINT_LOCALIZATION_GEOM`): point-restriction simplicial base,
old/revised/invariant/fixed atlases, A-to-B embedding, S¹-localization partition, coherent
orientations, and degenerate-diagonal readouts for an autonomous Morse function `f`. -/
structure PointLocalizationGeomBundle (OD : OrdinaryDiagramBundle M H)
    (OA : OrdinaryAtlasBundle OD) (J : MC.CompatibleJ M) (f : X → ℝ) where
  Z : SimpBase.{0}
  j : SemiMap Z.toSemiBase OD.B.S.toSemiBase
  v : Z.cell 0
  autonomous : AutonomousMorseInput f (OD.B.H (j.app 0 v)) (OD.B.F (j.app 0 v))
  ambient : EquivariantFlowCategoryDiagram Z.toSemiBase (Generators.pullback j.toHom OD.B.P)
    (Multiplicative (capChangeGroup X))
  old : EquivariantCornerAtlas ambient
  revised : EquivariantCornerAtlas ambient
  readout : MorseRevisedBReadout OD.U revised J f
  point : HF08PointReadout OD.U OD.B OD.D OD.R OA.A j ambient old revised readout
  old_to_revised : HF08AtoBReadout OD.U OD.B OD.D OD.R OA.A OA.charts j ambient old revised
    readout point
  local_contracts : ∀ t, HF06LocalContracts J f (readout.vertexLabels t)
    ((Generators.pullback j.toHom OD.B.P).grade _ t.p)
    ((Generators.pullback j.toHom OD.B.P).grade _ t.q) (readout.package t)
  invariant : EquivariantCornerAtlas ambient
  sub : InvariantSubatlasInclusion OD.U revised readout invariant
  subatlas : EquivariantSubatlas invariant revised
  sub_labels : ∀ t s (i : cornerIndex ambient.toFlowCategoryDiagram invariant.index t s),
    sub.includeLabel t s i = ⟨i.1, subatlas.incl i.1.1.triple i.2⟩
  circ : MorseCircleLocalizationData ambient invariant
  circle_actual : sub.CircleReadout circ.circle
  invariant_coverage : ∀ t s (y : CornerSpace ambient.toFlowCategoryDiagram t s),
    ∃ I z, z ∈ (invariant.atlas t s).atlas.charts.reg I ∧
      GA.Foot (invariant.atlas t s).atlas.transitions ∅ I z ((invariant.atlas t s).atlas.base y)
  fixed_actual : ∀ t (y : ↥(ambient.X.obj t)), y ∈ (circ.partition.pieces t).pieceZero ↔
    ∃ b : StableTrajectory (readout.simplex t) (readout.minus t) (readout.plus t),
      StableTrajectory.mk b.1.2 b.property = readout.baseEquiv OD.U revised t y ∧
      b.1.2.tree.nBubble = 0 ∧ ∀ i, MorseMainComponent b.1.2 i
  oldOrient : CornerAtlas.EquivariantCoherentOrientation ambient old
  revisedOrient : CornerAtlas.EquivariantCoherentOrientation ambient revised
  invariantOrient : CornerAtlas.EquivariantCoherentOrientation ambient invariant
  orient_point : ∀ t (h : ambient.X.Supp t)
    (y : CornerSpace ambient.toFlowCategoryDiagram t (FModule.Strata.top ambient.X t h)),
    ∃ (h' : OD.D.X.Supp (FlowTriple.along j.toHom t))
      (y' : CornerSpace OD.D.toFlowCategoryDiagram (FlowTriple.along j.toHom t)
        (FModule.Strata.top OD.D.X (FlowTriple.along j.toHom t) h')),
      y'.val = point.base t y.val ∧
      ∃ e : ↥((oldOrient.O t (FModule.Strata.top ambient.X t h)).fiber y) ≃ₗ[ℤ]
        ↥((OA.orient.O (FlowTriple.along j.toHom t)
          (FModule.Strata.top OD.D.X (FlowTriple.along j.toHom t) h')).fiber y'),
        e (oldOrient.ω t h y) = OA.orient.ω (FlowTriple.along j.toHom t) h' y'
  orient_old_revised : ∀ t (h : ambient.X.Supp t)
    (y : CornerSpace ambient.toFlowCategoryDiagram t (FModule.Strata.top ambient.X t h)),
    ∃ e : ↥((oldOrient.O t (FModule.Strata.top ambient.X t h)).fiber y) ≃ₗ[ℤ]
      ↥((revisedOrient.O t (FModule.Strata.top ambient.X t h)).fiber y),
      e (oldOrient.ω t h y) = revisedOrient.ω t h y
  orient_sub : SubatlasOrientationCompat subatlas invariantOrient revisedOrient
  old_degenerate : HF08ActualDegenerateReadout ambient old oldOrient
  revised_degenerate : HF08ActualDegenerateReadout ambient revised revisedOrient
  invariant_degenerate : HF08ActualDegenerateReadout ambient invariant invariantOrient
  fixedDiagram : EquivariantFlowCategoryDiagram Z.toSemiBase (Generators.pullback j.toHom OD.B.P)
    (Multiplicative (capChangeGroup X))
  fixedInclusion : EQ.ClosedFlowInclusion circ.partition fixedDiagram
  fixedAtlas : EquivariantCornerAtlas fixedDiagram
  fixedOrient : CornerAtlas.EquivariantCoherentOrientation fixedDiagram fixedAtlas
  fixed_degenerate : HF08ActualDegenerateReadout fixedDiagram fixedAtlas fixedOrient

/-- Stage 5 bundle (`XT3_HF_POINT_MF_CALC`): point/revised/invariant/fixed MF-Novikov models,
chart and zig-zag localization comparisons, fixed Morse descent readout, rigid trajectory
bijection, rationalization, continuation isomorphisms, and small-Morse rescaling identities. -/
structure PointMFComparisonBundle (OD : OrdinaryDiagramBundle M H)
    (OA : OrdinaryAtlasBundle OD) (GM : GlobalMFModelBundle OD OA)
    {J : MC.CompatibleJ M} {H₀ : X → ℝ} (F₀ : MC.GradientFlow J H₀) (ε : ℝ)
    (PL : PointLocalizationGeomBundle OD OA J (smallMorse H₀ ε)) where
  oldMF : HF08MFModel (hfCapGrading OD.B.disk OD.x OD.c OD.a GM.capIso)
    (hfCapGraded OD.B.disk OD.x OD.c OD.a GM.capIso) PL.ambient PL.old PL.oldOrient
  revisedMF : HF08MFModel (hfCapGrading OD.B.disk OD.x OD.c OD.a GM.capIso)
    (hfCapGraded OD.B.disk OD.x OD.c OD.a GM.capIso) PL.ambient PL.revised PL.revisedOrient
  invariantMF : HF08MFModel (hfCapGrading OD.B.disk OD.x OD.c OD.a GM.capIso)
    (hfCapGraded OD.B.disk OD.x OD.c OD.a GM.capIso) PL.ambient PL.invariant PL.invariantOrient
  restrictMF : HF08MFPointComparison GM.global PL.j oldMF
  old_revised_MF : HF08MFChartComparison oldMF revisedMF
  revised_invariant_MF : HF08MFChartComparison revisedMF invariantMF
  fixedMF : HF08MFModel (hfCapGrading OD.B.disk OD.x OD.c OD.a GM.capIso)
    (hfCapGraded OD.B.disk OD.x OD.c OD.a GM.capIso) PL.fixedDiagram PL.fixedAtlas PL.fixedOrient
  localization : HF08MFLocalizationReadout PL.circ PL.fixedInclusion PL.fixedAtlas
    invariantMF fixedMF
  morseFlow : MC.GradientFlow J (smallMorse H₀ ε)
  morseSmale : MC.IsMorseSmale morseFlow
  morseFlow_eq : ∀ t p, morseFlow.act t p = F₀.act (ε * t) p
  criticalLocus_eq : MC.criticalLocus E (smallMorse H₀ ε) = MC.criticalLocus E H₀
  morseIndex_eq : ∀ p, MC.morseIndex E (smallMorse H₀ ε) p = MC.morseIndex E H₀ p
  criticalType : Type
  [criticalFinite : Fintype criticalType]
  obj : criticalType → X × capChangeGroup X
  descents : Descents J (smallMorse H₀ ε) obj
  morse : HF08FixedMorseReadout OD.B.disk OD.x OD.c OD.a GM.capIso fixedMF obj descents
  actual_cap_group : ∀ g, PL.readout.capGroup g = g
  actual_labels : ∀ t : FlowTriple (Generators.pullback PL.j.toHom OD.B.P),
    ((PL.readout.vertexLabels t).label 0 (PL.readout.minus t)).1.val =
      (obj (morse.labels _ t.p).1).1 ∧
    GM.capIso ((PL.readout.vertexLabels t).label 0 (PL.readout.minus t)).2 =
      (morse.labels _ t.p).2 ∧
    ((PL.readout.vertexLabels t).label (Fin.last t.n) (PL.readout.plus t)).1.val =
      (obj (morse.labels _ t.q).1).1 ∧
    GM.capIso ((PL.readout.vertexLabels t).label (Fin.last t.n) (PL.readout.plus t)).2 =
      (morse.labels _ t.q).2
  rigid_graph : ∀ (t : FlowTriple (Generators.pullback PL.j.toHom OD.B.P)) (_ : t.n = 0)
    (_ : t.vdim = 0) (_ : (morse.labels _ t.p).2 = (morse.labels _ t.q).2),
    ∃ h : MC.vertexIndex E (smallMorse H₀ ε) obj (morse.labels _ t.q).1 -
        MC.vertexIndex E (smallMorse H₀ ε) obj (morse.labels _ t.p).1 = 1,
      ∃ b : ↥(PL.fixedDiagram.X.obj t) ≃
          descents.data.space (morse.labels _ t.p).1 (morse.labels _ t.q).1 h,
        ∀ ξ, (∀ hSupp, orientWeight PL.fixedDiagram PL.fixedOrient
            (fun t h y => (morse.eval t h y).toLinearMap) t hSupp ξ =
              descents.data.sign _ _ h (b ξ)) ∧
          ∃ z : StableTrajectory (PL.readout.simplex t) (PL.readout.minus t) (PL.readout.plus t),
            StableTrajectory.mk z.1.2 z.property =
              PL.readout.baseEquiv OD.U PL.revised t (PL.fixedInclusion.incl t ξ).val ∧
            HEq (b ξ : MC.MorseSpace J (smallMorse H₀ ε) 0 (capChangeGroup X)
              (obj (morse.labels _ t.q).1) (obj (morse.labels _ t.p).1)).image
              (projectedFloerGraph z.1.2) ∧
            (b ξ : MC.MorseSpace J (smallMorse H₀ ε) 0 (capChangeGroup X)
              (obj (morse.labels _ t.q).1) (obj (morse.labels _ t.p).1)).pieces = z.1.1
  generator_morse : ∀ w p,
    (GM.generator (PL.j.app 0 w) p).val.base.loop = fun _ => (obj (morse.labels w p).1).1
  constant_lift : ∀ w p, (morse.labels w p).2 = 0 →
    ∃ u : Cap (GM.generator (PL.j.app 0 w) p).val.base.loop,
      capClass OD.B.disk u = (GM.generator (PL.j.app 0 w) p).val.cap ∧
      ∀ z, u.val z = (obj (morse.labels w p).1).1
  rationalization : Rationalization
  continuation : ∀ w, HF08ActualContinuation GM.global w (PL.j.app 0 PL.v)

end Bundles

/-! ### The five flat child obligations -/

/-- Child 1 (`XT3_HF_ORDINARY_DIAGRAM`): ordinary Floer universal curve family, parameter package,
flow category diagram, realization, basepoint, periods, reference Morse-Smale pair, and vertex. -/
noncomputable def OrdinaryDiagramStep : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (X : Type) [TopologicalSpace X] [ChartedSpace E X] [ConnectedSpace X]
    (M : GW.ClosedSymplectic E X) (H : Hamiltonian M) (F : Flow H), Regular F →
    Nonempty (OrdinaryDiagramBundle M H)

/-- Child 2 (`XT3_HF_ORDINARY_ATLAS`): global equivariant corner implicit atlas, coherent
orientation, ordinary chart readouts, and orientation compatibility. -/
noncomputable def OrdinaryAtlasStep : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {X : Type} [TopologicalSpace X] [ChartedSpace E X] [ConnectedSpace X]
    {M : GW.ClosedSymplectic E X} {H : Hamiltonian M}
    (OD : OrdinaryDiagramBundle M H),
    Nonempty (OrdinaryAtlasBundle OD)

/-- Child 3 (`XT3_HF_GLOBAL_MF_MODEL`): global cap-change isomorphism, capped-orbit generator
readout, MF-Novikov resolution model, orbit coordinates, degenerate readout, and descent. -/
noncomputable def GlobalMFModelStep : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {X : Type} [TopologicalSpace X] [ChartedSpace E X] [ConnectedSpace X]
    {M : GW.ClosedSymplectic E X} {H : Hamiltonian M}
    (OD : OrdinaryDiagramBundle M H) (OA : OrdinaryAtlasBundle OD),
    Nonempty (GlobalMFModelBundle OD OA)

/-- Child 4 (`XT3_HF_POINT_LOCALIZATION_GEOM`): small-Morse point restriction, old/revised/
invariant/fixed atlases, A-to-B embedding, S¹-localization partition, and coherent orientations. -/
noncomputable def PointLocalizationGeomStep : Prop :=
  SmallMorseLocalAll → SmallPointAtlasAll →
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {X : Type} [TopologicalSpace X] [ChartedSpace E X] [ConnectedSpace X]
    {M : GW.ClosedSymplectic E X} {H : Hamiltonian M}
    (OD : OrdinaryDiagramBundle M H) (OA : OrdinaryAtlasBundle OD)
    (J : MC.CompatibleJ M) (H₀ : X → ℝ) (F₀ : MC.GradientFlow J H₀),
    MC.IsMorseSmale F₀ →
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) δ,
      Nonempty (PointLocalizationGeomBundle OD OA J (smallMorse H₀ ε))

/-- Child 5 (`XT3_HF_POINT_MF_CALC`): point/revised/invariant/fixed MF-Novikov models, chart and
zig-zag localization comparisons, fixed Morse descent readout, rigid trajectory bijection,
rationalization, and continuation isomorphisms. -/
noncomputable def PointMFComparisonStep : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {X : Type} [TopologicalSpace X] [ChartedSpace E X] [ConnectedSpace X]
    {M : GW.ClosedSymplectic E X} {H : Hamiltonian M}
    (OD : OrdinaryDiagramBundle M H) (OA : OrdinaryAtlasBundle OD)
    (GM : GlobalMFModelBundle OD OA)
    (J : MC.CompatibleJ M) (H₀ : X → ℝ) (F₀ : MC.GradientFlow J H₀),
    MC.IsMorseSmale F₀ →
    ∀ (ε : ℝ), 0 < ε →
    ∀ (PL : PointLocalizationGeomBundle OD OA J (smallMorse H₀ ε)),
      Nonempty (PointMFComparisonBundle OD OA GM F₀ ε PL)

end ImplicitAtlas.Full.HF.ConnectedMFCalcSplit
end
