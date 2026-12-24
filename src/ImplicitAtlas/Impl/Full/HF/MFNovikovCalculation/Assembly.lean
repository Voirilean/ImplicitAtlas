import ImplicitAtlas.Impl.Full.HF.MFNovikovCalculation.Fixed
import ImplicitAtlas.Impl.Full.HF.MFNovikovCalculation.Orbit
import ImplicitAtlas.Impl.Full.HF.MFNovikovCalculation.Morse
import ImplicitAtlas.Impl.Full.HF.MFNovikovCalculation.DirectSum

noncomputable section
open scoped Classical Manifold Topology ContDiff TensorProduct
namespace ImplicitAtlas.Full.HF
open FA MC.Comparison
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

section Point
variable {Z Y : SemiBase.{0}} {P : Generators.{0,0} Z}
  {H : Type} [Group H] {D : EquivariantFlowCategoryDiagram Z P H}
  {A : EquivariantCornerAtlas D} {oA : CornerAtlas.EquivariantCoherentOrientation D A}
  {Γ : GradedActionGroup H} {G : GradedRingStr (NovikovRing ℚ Γ)}
  (V : HF08MFModel Γ G D A oA) (j : SemiMap Y Z)
  {D₀ : EquivariantFlowCategoryDiagram Y (Generators.pullback j.toHom P) H}
  {A₀ : EquivariantCornerAtlas D₀} {o₀ : CornerAtlas.EquivariantCoherentOrientation D₀ A₀}
  (W : HF08MFModel Γ G D₀ A₀ o₀)

/-- The point restriction uses the same global MF model over its actual
autonomous family. The common refinement compares its pulled-back
resolution with the point resolution and their descents. -/
structure HF08MFPointComparison where
  T : SemiBase.{1}
  left : SemiMap T (EQ.mfResolutionSemiBase V.F)
  right : SemiMap T (EQ.mfResolutionSemiBase W.F)
  projection : V.π.comp left = j.comp (W.π.comp right)
  right_boundary : boundaryLifting right
  right_horn : hornLifting right
  common : H0DiagramIso (V.Ht.toH0Diagram.pullback left) (W.Ht.toH0Diagram.pullback right)
  descended : H0DiagramIso (V.descended.pullback j) W.descended
  commute : ∀ v : T.cell 0,
    let h := congrArg (fun p => p.app 0 v) projection
    DgModule.ChainHomotopic
      ((descended.vertexIso (W.π.app 0 (right.app 0 v))).toFun.comp
        ((DgModule.ChainMap.cast (congrArg V.descended.obj h)).comp
          (V.comparison.vertexIso (left.app 0 v)).toFun))
      ((W.comparison.vertexIso (right.app 0 v)).toFun.comp (common.vertexIso v).toFun)

/-- Continuation is a genuine one-simplex and its actual descended edge,
not a separately supplied isomorphism of homology groups. -/
def HF08ActualContinuation (v w : Z.cell 0) : Prop :=
  ∃ (τ : Z.cell 1) (hv : Z.vertex τ = v) (hw : Z.lastVertex τ = w)
    (e : DgModule.H0Iso (V.descended.obj v) (V.descended.obj w)),
    DgModule.ChainHomotopic e.toFun
      ((DgModule.ChainMap.cast (congrArg V.descended.obj hw)).comp
        ((V.descended.edge τ).comp (DgModule.ChainMap.cast (congrArg V.descended.obj hv.symm))))

end Point

section Degenerate
variable {Z : SimpBase.{0}} {P : Generators.{0,0} Z.toSemiBase}
  {H : Type} [Group H] (E : EquivariantFlowCategoryDiagram Z.toSemiBase P H)
  (A : EquivariantCornerAtlas E) (o : CornerAtlas.EquivariantCoherentOrientation E A)

abbrev hfDiagonalTriple (v : Z.cell 0) (p : P.gen v) :=
  EQ.degenerateTriple v 1 p p (Or.inl (by decide))

/-- The single point in Definition 7.7.6 is regular in the actual empty
chart, and its orientation is evaluated through the given atlas line. -/
structure HF08ActualDegenerateReadout where
  reg : ∀ v (p : P.gen v), Set (degenerateFlowSpace E (degenerateSimplex Z v)
    (degenerateSimplex_vertex Z v) (degenerateSimplex_lastVertex Z v) 1 p p)
  sign : ∀ v (p : P.gen v), degenerateFlowSpace E (degenerateSimplex Z v)
    (degenerateSimplex_vertex Z v) (degenerateSimplex_lastVertex Z v) 1 p p → ℚ
  actual : ∀ v (p : P.gen v), degenerateFlowSpace E (degenerateSimplex Z v)
    (degenerateSimplex_vertex Z v) (degenerateSimplex_lastVertex Z v) 1 p p ≃
      ↥(E.X.obj (hfDiagonalTriple v p))
  actual_eq : ∀ v p z, HEq (actual v p z) z
  regular_orientation : ∀ v p z,
    let t := hfDiagonalTriple v p
    ∃ (h : E.X.Supp t) (y : CornerSpace E.toFlowCategoryDiagram t (FModule.Strata.top E.X t h)),
      y.val = actual v p z ∧
      (z ∈ reg v p ↔ (A.atlas t (FModule.Strata.top E.X t h)).atlas.base y ∈
        (A.atlas t (FModule.Strata.top E.X t h)).atlas.charts.reg ∅) ∧
      ∃ e : ↥((o.O t (FModule.Strata.top E.X t h)).fiber y) ≃ₗ[ℤ] ℤ,
        sign v p z = (e (o.ω t h y) : ℚ)
  conditions : ∀ v, DegenerateSystemConditions E (degenerateSimplex Z v)
    (degenerateSimplex_vertex Z v) (degenerateSimplex_lastVertex Z v) ℚ (reg v) (sign v)

end Degenerate

section Actual
attribute [local instance] Ordinary.Package.norm Ordinary.Package.real Ordinary.Package.fd
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X}
  {Bm Cm : ℕ → Type} [∀ r, TopologicalSpace (Bm r)] [∀ r, TopologicalSpace (Cm r)]
  {EBm : ℕ → Type} [∀ r, NormedAddCommGroup (EBm r)] [∀ r, NormedSpace ℝ (EBm r)]
  {HBm : ℕ → Type} [∀ r, TopologicalSpace (HBm r)]
  {ECm : ℕ → Type} [∀ r, NormedAddCommGroup (ECm r)] [∀ r, NormedSpace ℝ (ECm r)]
  {HCm : ℕ → Type} [∀ r, TopologicalSpace (HCm r)]
  {IBm : ∀ r, ModelWithCorners ℝ (EBm r) (HBm r)} {ICm : ∀ r, ModelWithCorners ℝ (ECm r) (HCm r)}
  [∀ r, ChartedSpace (HBm r) (Bm r)] [∀ r, ChartedSpace (HCm r) (Cm r)]
  (U : ∀ r, 1 ≤ r → AN.FloerUniversalCurve r (Bm r) (Cm r) (IBm r) (ICm r))
  (B : Ordinary.Parameter M) (D : B.Diagram) (R : Ordinary.Realization B D)
  (A : EquivariantCornerAtlas D) (orient : CornerAtlas.EquivariantCoherentOrientation D A)
  (charts : ∀ t s, Ordinary.Charts U R A t s)
  (x : X) (c : sphereGroup B.disk x →+ ℤ) (a : sphereGroup B.disk x →+ ℝ)
  (J : MC.CompatibleJ M) (f : X → ℝ)

/-- The geometric and MF outputs of the small-autonomous calculation.
Every atlas in this package is on the actual pullback diagram, and the
continuation starts in the global ordinary diagram.  All resolution and
chain comparison data are outputs of the construction statement below. -/
structure HF08ActualCalculation where
  capIso : capChangeGroup X ≃+ sphereGroup B.disk x
  generator : ∀ v, B.P.gen v ≃ P_H B.disk (B.H v) x
  generator_actual : ∀ v p,
    (generator v p).val.base.loop = (B.periodic v p).val.base.loop ∧
    HEq (generator v p).val.cap (B.periodic v p).val.cap ∧
    conleyZehnder B.disk (B.F v) (generator v p) (B.P.grade v p) ∧
    actionValue B.disk (generator v p) (B.P.action v p)
  periods : D.gen.gr = (hfCapGrading B.disk x c a capIso).gr ∧
    D.gen.a = (hfCapGrading B.disk x c a capIso).a
  recaps : ∀ g v p, Recaps B.disk (capIso g.toAdd)
    (generator v p).val (generator v (D.gen.act v g p)).val
  triangle_recaps : ∀ v (b : capChangeGroup X) (p q : P_H B.disk (B.H v) x),
    Recaps B.disk (capIso b) p.val q.val ↔
      Recapped b (toANOrbit B.disk B.triangle B.comparison p) (toANOrbit B.disk B.triangle B.comparison q)
  global : HF08MFModel (hfCapGrading B.disk x c a capIso) (hfCapGraded B.disk x c a capIso) D A orient
  generator_coordinates : HF08OrbitCoordinates x B c a capIso global generator
  global_degenerate : HF08ActualDegenerateReadout D A orient
  global_descent : HF08MFDescentStatement D A orient (hfCapGrading B.disk x c a capIso)
    (hfCapGraded B.disk x c a capIso)
  Z : SimpBase.{0}
  j : SemiMap Z.toSemiBase B.S.toSemiBase
  v : Z.cell 0
  autonomous : AutonomousMorseInput f (B.H (j.app 0 v)) (B.F (j.app 0 v))
  ambient : EquivariantFlowCategoryDiagram Z.toSemiBase (Generators.pullback j.toHom B.P)
    (Multiplicative (capChangeGroup X))
  old : EquivariantCornerAtlas ambient
  revised : EquivariantCornerAtlas ambient
  readout : MorseRevisedBReadout U revised J f
  point : HF08PointReadout U B D R A j ambient old revised readout
  old_to_revised : HF08AtoBReadout U B D R A charts j ambient old revised readout point
  local_contracts : ∀ t, HF06LocalContracts J f (readout.vertexLabels t)
    ((Generators.pullback j.toHom B.P).grade _ t.p)
    ((Generators.pullback j.toHom B.P).grade _ t.q) (readout.package t)
  invariant : EquivariantCornerAtlas ambient
  sub : InvariantSubatlasInclusion U revised readout invariant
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
      StableTrajectory.mk b.1.2 b.property = readout.baseEquiv U revised t y ∧
      b.1.2.tree.nBubble = 0 ∧ ∀ i, MorseMainComponent b.1.2 i
  oldOrient : CornerAtlas.EquivariantCoherentOrientation ambient old
  revisedOrient : CornerAtlas.EquivariantCoherentOrientation ambient revised
  invariantOrient : CornerAtlas.EquivariantCoherentOrientation ambient invariant
  orient_point : ∀ t (h : ambient.X.Supp t)
    (y : CornerSpace ambient.toFlowCategoryDiagram t (FModule.Strata.top ambient.X t h)),
    ∃ (h' : D.X.Supp (FlowTriple.along j.toHom t))
      (y' : CornerSpace D.toFlowCategoryDiagram (FlowTriple.along j.toHom t)
        (FModule.Strata.top D.X (FlowTriple.along j.toHom t) h')),
      y'.val = point.base t y.val ∧
      ∃ e : ↥((oldOrient.O t (FModule.Strata.top ambient.X t h)).fiber y) ≃ₗ[ℤ]
        ↥((orient.O (FlowTriple.along j.toHom t) (FModule.Strata.top D.X (FlowTriple.along j.toHom t) h')).fiber y'),
        e (oldOrient.ω t h y) = orient.ω (FlowTriple.along j.toHom t) h' y'
  orient_old_revised : ∀ t (h : ambient.X.Supp t)
    (y : CornerSpace ambient.toFlowCategoryDiagram t (FModule.Strata.top ambient.X t h)),
    ∃ e : ↥((oldOrient.O t (FModule.Strata.top ambient.X t h)).fiber y) ≃ₗ[ℤ]
      ↥((revisedOrient.O t (FModule.Strata.top ambient.X t h)).fiber y),
      e (oldOrient.ω t h y) = revisedOrient.ω t h y
  orient_sub : SubatlasOrientationCompat subatlas invariantOrient revisedOrient
  old_degenerate : HF08ActualDegenerateReadout ambient old oldOrient
  revised_degenerate : HF08ActualDegenerateReadout ambient revised revisedOrient
  invariant_degenerate : HF08ActualDegenerateReadout ambient invariant invariantOrient
  oldMF : HF08MFModel (hfCapGrading B.disk x c a capIso) (hfCapGraded B.disk x c a capIso) ambient old oldOrient
  revisedMF : HF08MFModel (hfCapGrading B.disk x c a capIso) (hfCapGraded B.disk x c a capIso) ambient revised revisedOrient
  invariantMF : HF08MFModel (hfCapGrading B.disk x c a capIso) (hfCapGraded B.disk x c a capIso) ambient invariant invariantOrient
  restrictMF : HF08MFPointComparison global j oldMF
  old_revised_MF : HF08MFChartComparison oldMF revisedMF
  revised_invariant_MF : HF08MFChartComparison revisedMF invariantMF
  fixedDiagram : EquivariantFlowCategoryDiagram Z.toSemiBase (Generators.pullback j.toHom B.P)
    (Multiplicative (capChangeGroup X))
  fixedInclusion : EQ.ClosedFlowInclusion circ.partition fixedDiagram
  fixedAtlas : EquivariantCornerAtlas fixedDiagram
  fixedOrient : CornerAtlas.EquivariantCoherentOrientation fixedDiagram fixedAtlas
  fixed_degenerate : HF08ActualDegenerateReadout fixedDiagram fixedAtlas fixedOrient
  fixedMF : HF08MFModel (hfCapGrading B.disk x c a capIso) (hfCapGraded B.disk x c a capIso) fixedDiagram fixedAtlas fixedOrient
  localization : HF08MFLocalizationReadout circ fixedInclusion fixedAtlas invariantMF fixedMF
  morseFlow : MC.GradientFlow J f
  morseSmale : MC.IsMorseSmale morseFlow
  criticalType : Type
  [criticalFinite : Fintype criticalType]
  obj : criticalType → X × capChangeGroup X
  descents : Descents J f obj
  morse : HF08FixedMorseReadout B.disk x c a capIso fixedMF obj descents
  actual_cap_group : ∀ g, readout.capGroup g = g
  actual_labels : ∀ t : FlowTriple (Generators.pullback j.toHom B.P),
    ((readout.vertexLabels t).label 0 (readout.minus t)).1.val =
      (obj (morse.labels _ t.p).1).1 ∧
    capIso ((readout.vertexLabels t).label 0 (readout.minus t)).2 = (morse.labels _ t.p).2 ∧
    ((readout.vertexLabels t).label (Fin.last t.n) (readout.plus t)).1.val =
      (obj (morse.labels _ t.q).1).1 ∧
    capIso ((readout.vertexLabels t).label (Fin.last t.n) (readout.plus t)).2 = (morse.labels _ t.q).2
  rigid_graph : ∀ (t : FlowTriple (Generators.pullback j.toHom B.P)) (_ : t.n = 0)
    (_ : t.vdim = 0) (_ : (morse.labels _ t.p).2 = (morse.labels _ t.q).2),
    ∃ h : MC.vertexIndex E f obj (morse.labels _ t.q).1 -
        MC.vertexIndex E f obj (morse.labels _ t.p).1 = 1,
      ∃ b : ↥(fixedDiagram.X.obj t) ≃ descents.data.space (morse.labels _ t.p).1 (morse.labels _ t.q).1 h,
        ∀ ξ, (∀ hSupp, orientWeight fixedDiagram fixedOrient
            (fun t h y => (morse.eval t h y).toLinearMap) t hSupp ξ =
              descents.data.sign _ _ h (b ξ)) ∧
          ∃ z : StableTrajectory (readout.simplex t) (readout.minus t) (readout.plus t),
            StableTrajectory.mk z.1.2 z.property = readout.baseEquiv U revised t (fixedInclusion.incl t ξ).val ∧
            HEq (b ξ : MC.MorseSpace J f 0 (capChangeGroup X)
              (obj (morse.labels _ t.q).1) (obj (morse.labels _ t.p).1)).image (projectedFloerGraph z.1.2) ∧
            (b ξ : MC.MorseSpace J f 0 (capChangeGroup X)
              (obj (morse.labels _ t.q).1) (obj (morse.labels _ t.p).1)).pieces = z.1.1
  generator_morse : ∀ w p,
    (generator (j.app 0 w) p).val.base.loop = fun _ => (obj (morse.labels w p).1).1
  constant_lift : ∀ w p, (morse.labels w p).2 = 0 →
    ∃ u : Cap (generator (j.app 0 w) p).val.base.loop,
      capClass B.disk u = (generator (j.app 0 w) p).val.cap ∧
      ∀ z, u.val z = (obj (morse.labels w p).1).1
  rationalization : Rationalization
  continuation : ∀ w, HF08ActualContinuation global w (j.app 0 v)

attribute [local instance] HF08ActualCalculation.criticalFinite

/-- Only genuine ordinary-geometric and Morse-Smale inputs are needed.
Actual MF resolutions, continuation comparisons, revised and invariant
atlases, fixed signed counts and base-change data are all conclusions.
This is the remaining construction obligation of Theorem 10.7.1. -/
def HF08MFCalculationStatement [ConnectedSpace X] [FiniteDimensional ℝ E]
    (H₀ : X → ℝ) : Prop :=
  (∀ t s, Ordinary.Oriented orient (charts t s)) →
  ChernPeriod B.disk M c → AreaPeriod B.disk M a →
  ∀ F : MC.GradientFlow J H₀, MC.IsMorseSmale F →
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) δ,
      ∃ C : HF08ActualCalculation U B D R A orient charts x c a J (smallMorse H₀ ε),
        (∀ t p, C.morseFlow.act t p = F.act (ε*t) p) ∧
        MC.criticalLocus E (smallMorse H₀ ε) = MC.criticalLocus E H₀ ∧
        ∀ p, MC.morseIndex E (smallMorse H₀ ε) p = MC.morseIndex E H₀ p

end Actual
end ImplicitAtlas.Full.HF
end
