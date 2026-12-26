import ImplicitAtlas.Impl.Full.HF.MFVertexHomology.Functoriality
import ImplicitAtlas.Impl.Full.HF.MFNovikovCalculation.Reindex
import ImplicitAtlas.Impl.Full.HF.AugmentedMFResolution.Basic
import ImplicitAtlas.Specs.Full.HF.OrdinaryFloerGeometry
import ImplicitAtlas.Specs.Full.HF.MorseLocalization
import ImplicitAtlas.Specs.Full.MC.MorseSingularComparison
import ImplicitAtlas.Impl.Full.FA.RegularCounting.Basic

noncomputable section
open scoped Classical Manifold Topology ContDiff TensorProduct DirectSum
namespace ImplicitAtlas.Full.HF
open FA

/-! HF08-C, Pardon Thm.10.7.1, §§7.7, 8.7.4, 10.6–10.7.
The comparison contracts below use actual MF resolution objects, not the
old resolution of §7.5, and state the remaining geometric construction
as existence obligations. -/

section Algebra
universe u
variable {S : Type} [Ring S] {G : GradedRingStr S}
  {C B : DgModule.{0,u} S G}

/-- A chain homotopy equivalence gives a genuine linear isomorphism
of the square-zero quotients. -/
def hfH0HomologyIso (e : DgModule.H0Iso C B) :
    HF08VertexHomology C ≃ₗ[S] HF08VertexHomology B :=
  LinearEquiv.ofLinear (hfHomologyMap e.toFun) (hfHomologyMap e.invFun)
    (by rw [← hfHomologyMap_comp, hfHomotopyInvariant e.right_inv, hfHomologyMap_id])
    (by rw [← hfHomologyMap_comp, hfHomotopyInvariant e.left_inv, hfHomologyMap_id])

theorem hfH0HomologyIso_degree (e : DgModule.H0Iso C B) (i : ℤ)
    (z : HF08VertexHomology C) :
    z ∈ hfHomologyPiece C i ↔ hfH0HomologyIso e z ∈ hfHomologyPiece B i := by
  constructor
  · exact hfHomologyMap_piece e.toFun
  · intro hz
    have h := hfHomologyMap_piece e.invFun hz
    change (hfH0HomologyIso e).symm ((hfH0HomologyIso e) z) ∈ _ at h
    simpa using h

end Algebra

section MF
variable {Z : SemiBase.{0}} {P : Generators.{0,0} Z}
  {H : Type} [Group H] {D : EquivariantFlowCategoryDiagram Z P H}
  {A : EquivariantCornerAtlas D}
  {o : CornerAtlas.EquivariantCoherentOrientation D A}
  (Γ : GradedActionGroup H) (G : GradedRingStr (NovikovRing ℚ Γ))

/-- The resolution, actual MF matrix, augmentation and liftings are
stored together with the descended diagram and the comparison to it. -/
structure HF08MFModel (D : EquivariantFlowCategoryDiagram Z P H)
    (A : EquivariantCornerAtlas D)
    (o : CornerAtlas.EquivariantCoherentOrientation D A) where
  F : EQ.MFResolutionFaceData (E := D) (A := A) («ω» := o) (R := ℚ)
  π : SemiMap (EQ.mfResolutionSemiBase F) Z
  Ht : DgNerveDiagram.{0,1,0} (EQ.mfResolutionSemiBase F) (NovikovRing ℚ Γ) G
  carrier : ∀ v : (EQ.mfResolutionSemiBase F).cell 0,
    (Ht.obj v).carrier ≃ novikovSubmodule ℚ
      (P.grade (v.toSemiMap.app 0 (topStdSimplex 0)))
      (P.action (v.toSemiMap.app 0 (topStdSimplex 0)))
  projection : ∀ {n} (ρ : (EQ.mfResolutionSemiBase F).cell n),
    π.app n ρ = ρ.toSemiMap.app n (topStdSimplex n)
  boundary : boundaryLifting π
  horn : hornLifting π
  carrier_actual : ∀ v, EQ.IsMFNovikovCarrier D
    (v.toSemiMap.app 0 (topStdSimplex 0)) (Ht.obj v) (carrier v)
  matrix : EQ.IsMFResolutionDiagram Ht carrier
  descended : H0Diagram.{0,0,0} Z (NovikovRing ℚ Γ) G
  comparison : DescentComparison π Ht descended

namespace HF08MFModel
variable {Γ G} (V : HF08MFModel Γ G D A o)

include V in
theorem resolution : HF08MFResolutionStatement D A o Γ G := fun _ _ =>
  ⟨V.F, V.π, V.Ht, V.carrier, V.projection, V.boundary, V.horn,
    V.carrier_actual, V.matrix⟩

abbrev homology (v : Z.cell 0) := HF08VertexHomology (V.descended.obj v)

def vertexHomologyIso (v : (EQ.mfResolutionSemiBase V.F).cell 0) :
    HF08VertexHomology (V.Ht.vertexDg v) ≃ₗ[NovikovRing ℚ Γ]
      V.homology (V.π.app 0 v) :=
  hfH0HomologyIso (V.comparison.vertexIso v)

theorem vertexHomologyIso_degree (v : (EQ.mfResolutionSemiBase V.F).cell 0)
    (n : ℤ) (z : HF08VertexHomology (V.Ht.vertexDg v)) :
    z ∈ hfHomologyPiece (V.Ht.vertexDg v) n ↔
      V.vertexHomologyIso v z ∈ hfHomologyPiece (V.descended.obj (V.π.app 0 v)) n :=
  hfH0HomologyIso_degree (V.comparison.vertexIso v) n z

end HF08MFModel
end MF


section Morse
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
open MC.Comparison
variable {X : Type} [TopologicalSpace X] (D : DiskChain) (x : X)
  (c : sphereGroup D x →+ ℤ) (a : sphereGroup D x →+ ℝ)
  (capIso : capChangeGroup X ≃+ sphereGroup D x)

def hfCapIsoMul : Multiplicative (capChangeGroup X) ≃* Multiplicative (sphereGroup D x) :=
  { toFun := fun h => Multiplicative.ofAdd (capIso h.toAdd)
    invFun := fun h => Multiplicative.ofAdd (capIso.symm h.toAdd)
    left_inv := by intro h; exact capIso.symm_apply_apply h.toAdd
    right_inv := by intro h; exact capIso.apply_symm_apply h.toAdd
    map_mul' := by intro h k; exact capIso.map_add h.toAdd k.toAdd }

abbrev hfCapGrading := hfPullGrading (hfCapIsoMul D x capIso) (HF08SphereGrading D x c a)
abbrev hfCapRing := NovikovRing ℚ (hfCapGrading D x c a capIso)
abbrev hfCapRingIso := hfPullNovikov (hfCapIsoMul D x capIso) (HF08SphereGrading D x c a)
abbrev hfCapGraded := hfGrading (hfCapGrading D x c a capIso)

theorem hfSphereGrading_morse : HF08SphereGrading D x c a = MC.Comparison.sphereGrading c a := rfl

variable {I : Type} [Fintype I] {ind : I → ℤ} (T : MC.RigidTrajectoryData I ind)
  (C : DgModule.{0,0} (hfCapRing D x c a capIso) (hfCapGraded D x c a capIso))

/-- The coordinate map identifies the actual fixed-branch MF vertex differential
with the signed MC03/MC04 matrix. The coefficient change is the exact ring
reindexing through the cap class isomorphism, not a new ring instance. -/
local instance : RingHomInvPair (hfCapRingIso D x c a capIso).symm.toRingHom
    (hfCapRingIso D x c a capIso).toRingHom := RingHomInvPair.of_ringEquiv (hfCapRingIso D x c a capIso).symm
local instance : RingHomInvPair (hfCapRingIso D x c a capIso).toRingHom
    (hfCapRingIso D x c a capIso).symm.toRingHom := RingHomInvPair.of_ringEquiv (hfCapRingIso D x c a capIso)

structure HF08MorseVertexCoordinates where
  coordinates : C.toGradedModule.carrier ≃ₛₗ[(hfCapRingIso D x c a capIso).symm.toRingHom]
    (I → HF08Novikov D x c a)
  degree : ∀ n z, z ∈ C.toGradedModule.piece n ↔
    Homogeneous (HF08SphereGrading D x c a) ind n (coordinates z)
  differential : ∀ z, coordinates (C.d.toLinearMap z) =
    up T (HF08Novikov D x c a) (coordinates z)

/-- The Morse result is about the actual integral singular homology of X,
not a vector space chosen solely to have the desired dimension.  Here the
target is exactly MC04's finite window (degrees above the dimension vanish). -/
def HF08MorseComparisonStatement (N : ℕ) : Prop :=
  ∃ q : HF08VertexHomology C ≃ₛₗ[(hfCapRingIso D x c a capIso).symm.toRingHom]
      HNov T (HF08SphereGrading D x c a),
    (∀ n z, z ∈ hfHomologyPiece C n ↔ ClassDegree T (HF08SphereGrading D x c a) n (q z)) ∧
    ∃ e : HNov T (HF08SphereGrading D x c a) ≃ₗ[HF08Novikov D x c a]
      Extended (HF08SphereGrading D x c a) X N,
      (∀ n z, ClassDegree T (HF08SphereGrading D x c a) n z ↔
        ∀ k : Fin (N+1), e z k ∈ TensorDegree (HF08SphereGrading D x c a) ↥(HZ X k.val) (n-(k.val : ℤ))) ∧
      RankFormula T (HF08SphereGrading D x c a) X N

end Morse


section Geometry
attribute [local instance] Ordinary.Package.norm Ordinary.Package.real Ordinary.Package.fd
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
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
  (A : EquivariantCornerAtlas D)
  (charts : ∀ t s, Ordinary.Charts U R A t s)

/-- All capped orbits occur, not just an injectively labelled subcollection.
The same cap class iso is used by the parameterized geometry and coefficients. -/
def HF08ActualGeneratorReadout (x : X)
    (c : sphereGroup B.disk x →+ ℤ) (a : sphereGroup B.disk x →+ ℝ)
    (capIso : capChangeGroup X ≃+ sphereGroup B.disk x) : Prop :=
  (D.gen.gr = (hfCapGrading B.disk x c a capIso).gr ∧
    D.gen.a = (hfCapGrading B.disk x c a capIso).a) ∧
  ∃ e : ∀ z, B.P.gen z ≃ P_H B.disk (B.H z) x,
    (∀ z p, (e z p).val.base.loop = (B.periodic z p).val.base.loop ∧
      HEq (e z p).val.cap (B.periodic z p).val.cap ∧
      conleyZehnder B.disk (B.F z) (e z p) (B.P.grade z p) ∧
      actionValue B.disk (e z p) (B.P.action z p)) ∧
    ∀ g z p, Recaps B.disk (capIso g.toAdd) (e z p).val (e z (D.gen.act z g p)).val

variable {Z : SimpBase.{0}} (j : SemiMap Z.toSemiBase B.S.toSemiBase)
  (D₀ : EquivariantFlowCategoryDiagram Z.toSemiBase (Generators.pullback j.toHom B.P)
    (Multiplicative (capChangeGroup X)))
  (A₀ : EquivariantCornerAtlas D₀)
  (B₀ : EquivariantCornerAtlas D₀) {J : MC.CompatibleJ M} {f : X → ℝ}
  (R₀ : MorseRevisedBReadout U B₀ J f)

/-- Restriction to the actual autonomous point of the ordinary family.
The original point atlas is identified with restrictions of the original
global charts, and the ordinary base readout is the revised base readout. -/
structure HF08PointReadout where
  one : ∀ n, Nonempty (Unique (Z.cell n))
  constant : ∀ {n} (s : Z.cell n), IsAutonomousSimplex J f (B.σ (j.app n s))
  grade : D₀.gen.gr = D.gen.gr
  area : D₀.gen.a = D.gen.a
  action : ∀ v g p, D₀.gen.act v g p = D.gen.act (j.app 0 v) g p
  stratum : ∀ t : FlowTriple (Generators.pullback j.toHom B.P),
    D₀.X.Strata t ≃o D.X.Strata (FlowTriple.along j.toHom t)
  base : ∀ t : FlowTriple (Generators.pullback j.toHom B.P),
    ↥(D₀.X.obj t) ≃ₜ ↥(D.X.obj (FlowTriple.along j.toHom t))
  simplex_actual : ∀ t, R₀.simplex t = B.σ (j.app t.n t.σ)
  minus_actual : ∀ t, HEq (R₀.minus t) (B.minus (FlowTriple.along j.toHom t))
  plus_actual : ∀ t, HEq (R₀.plus t) (B.plus (FlowTriple.along j.toHom t))
  base_level : ∀ t y, stratum t ((D₀.stratification t).level y) =
    (D.stratification (FlowTriple.along j.toHom t)).level (base t y)
  base_actual : ∀ t y, HEq (R₀.baseEquiv U B₀ t y) (R.read (FlowTriple.along j.toHom t) (base t y))
  label : ∀ t s, cornerIndex D₀.toFlowCategoryDiagram A₀.index t s ≃
    Ordinary.Labels A (FlowTriple.along j.toHom t) (stratum t s)
  chart : ∀ t s (I : Finset (cornerIndex D₀.toFlowCategoryDiagram A₀.index t s)),
    (A₀.atlas t s).atlas.charts.space I ≃ₜ
      (A.atlas (FlowTriple.along j.toHom t) (stratum t s)).atlas.charts.space (I.image (label t s))
  regular : ∀ t s I y,
    y ∈ (A₀.atlas t s).atlas.charts.reg I ↔
      chart t s I y ∈ (A.atlas (FlowTriple.along j.toHom t) (stratum t s)).atlas.charts.reg _
  coord : ∀ t s (I : Finset (cornerIndex D₀.toFlowCategoryDiagram A₀.index t s)) (i : ↥I) y,
    HEq ((A₀.atlas t s).atlas.charts.coord I i y)
      ((A.atlas (FlowTriple.along j.toHom t) (stratum t s)).atlas.charts.coord _
        ⟨label t s i.val, Finset.mem_image_of_mem _ i.property⟩ (chart t s I y))
  transition : ∀ t s I K y z,
    GA.Foot (A₀.atlas t s).atlas.transitions I K y z ↔
      GA.Foot (A.atlas (FlowTriple.along j.toHom t) (stratum t s)).atlas.transitions
        (I.image (label t s)) (K.image (label t s)) (chart t s K y) (chart t s I z)

/-- The actual ordinary point chart is compared to its revised counterpart
by the HF06 no-contraction embedding; regular lifts cover every base point.
This comparison uses the charts in the given global ordinary readout. -/
structure HF08AtoBReadout (Y : HF08PointReadout U B D R A j D₀ A₀ B₀ R₀) where
  label : ∀ t s, cornerIndex D₀.toFlowCategoryDiagram A₀.index t s ↪
    cornerIndex D₀.toFlowCategoryDiagram B₀.index t s
  geometricLabel : ∀ t s α,
    HEq ((charts (FlowTriple.along j.toHom t) (Y.stratum t s)).label (Y.label t s α))
      (R₀.label t s (label t s α))
  embed : ∀ t s (I : Finset (cornerIndex D₀.toFlowCategoryDiagram A₀.index t s)),
    (A₀.atlas t s).atlas.charts.space I →
      (B₀.atlas t s).atlas.charts.space (I.map (label t s))
  open_embedding : ∀ t s I, Continuous (embed t s I) ∧
    Function.Injective (embed t s I) ∧ IsOpenMap (embed t s I)
  actual : ∀ t s (I : Finset (cornerIndex D₀.toFlowCategoryDiagram A₀.index t s)),
    let K := (I.map (label t s)).image (R₀.label t s)
    let Q := (R₀.package t K).data
    ∃ ι : ThickenedModuli K → RevisedThickenedModuli K,
      IsRevisedOldEmbedding Q ι ∧
      HEq ((charts (FlowTriple.along j.toHom t) (Y.stratum t s)).pkg (I.image (Y.label t s))).data.md Q.md.old ∧
      ∀ y, ∃ z : ThickenedModuli K,
        HEq z ((charts (FlowTriple.along j.toHom t) (Y.stratum t s)).chart _
          (Y.chart t s I y)).val ∧
        ι z = (R₀.chart t s _ (embed t s I y)).val
  regular : ∀ t s I y, y ∈ (A₀.atlas t s).atlas.charts.reg I →
    embed t s I y ∈ (B₀.atlas t s).atlas.charts.reg _
  coverage : ∀ t s (x : CornerSpace D₀.toFlowCategoryDiagram t s),
    ∃ I y, y ∈ (A₀.atlas t s).atlas.charts.reg I ∧
      GA.Foot (A₀.atlas t s).atlas.transitions ∅ I y ((A₀.atlas t s).atlas.base x) ∧
      GA.Foot (B₀.atlas t s).atlas.transitions ∅ (I.map (label t s)) (embed t s I y)
        ((B₀.atlas t s).atlas.base x)
  transition : ∀ t s I K y z,
    GA.Foot (A₀.atlas t s).atlas.transitions I K y z →
      GA.Foot (B₀.atlas t s).atlas.transitions
        (I.map (label t s)) (K.map (label t s)) (embed t s K y) (embed t s I z)

end Geometry


section Comparison
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
variable {Z : SemiBase.{0}} {P : Generators.{0,0} Z}
  {H : Type} [Group H] {D : EquivariantFlowCategoryDiagram Z P H}
  {A B : EquivariantCornerAtlas D}
  {ωA : CornerAtlas.EquivariantCoherentOrientation D A}
  {ωB : CornerAtlas.EquivariantCoherentOrientation D B}
  {Γ : GradedActionGroup H} {G : GradedRingStr (NovikovRing ℚ Γ)}
  (V : HF08MFModel Γ G D A ωA) (W : HF08MFModel Γ G D B ωB)

/-- The new resolution comparison is through a common refinement, with
the same projections and homotopy-compatible vertex maps. No old MF
comparison or arbitrary stand-alone homology isomorphism suffices. -/
structure HF08MFChartComparison where
  T : SemiBase.{1}
  left : SemiMap T (EQ.mfResolutionSemiBase V.F)
  right : SemiMap T (EQ.mfResolutionSemiBase W.F)
  same_base : V.π.comp left = W.π.comp right
  left_boundary : boundaryLifting left
  left_horn : hornLifting left
  right_boundary : boundaryLifting right
  right_horn : hornLifting right
  common : H0DiagramIso (V.Ht.toH0Diagram.pullback left) (W.Ht.toH0Diagram.pullback right)
  descended : H0DiagramIso V.descended W.descended
  comm : ∀ v : T.cell 0,
    let h := congrArg (fun p => p.app 0 v) same_base
    DgModule.ChainHomotopic
      ((DgModule.ChainMap.cast (congrArg W.descended.obj h)).comp
        ((descended.vertexIso (V.π.app 0 (left.app 0 v))).toFun.comp
          (V.comparison.vertexIso (left.app 0 v)).toFun))
      ((W.comparison.vertexIso (right.app 0 v)).toFun.comp (common.vertexIso v).toFun)

end Comparison

section Localization
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
variable {Z : SimpBase.{0}} {P : Generators.{0,0} Z.toSemiBase}
  {H : Type} [Group H] {D : EquivariantFlowCategoryDiagram Z.toSemiBase P H}
  {A : EquivariantCornerAtlas D}
  {orient : CornerAtlas.EquivariantCoherentOrientation D A}
  (C : MorseCircleLocalizationData D A)
  {D₀ : EquivariantFlowCategoryDiagram Z.toSemiBase P H}
  (incl : EQ.ClosedFlowInclusion C.partition D₀)
  (A₀ : EquivariantCornerAtlas D₀)
  {ω₀ : CornerAtlas.EquivariantCoherentOrientation D₀ A₀}
  {Γ : GradedActionGroup H} {G : GradedRingStr (NovikovRing ℚ Γ)}
  (V : HF08MFModel Γ G D A orient) (W : HF08MFModel Γ G D₀ A₀ ω₀)

/-- The actual new MF resolutions and mixed comparison of EQ08.
The fixed atlas is the localization of the given invariant atlas. -/
structure HF08MFLocalizationReadout where
  coefficients : C.Coefficients ℚ
  localized : EQ.LocalizedCornerAtlas incl A₀
  zz : EQ.MixedResolutionZigZag.{0,0} Z (NovikovRing ℚ Γ) G
  j : SemiMap zz.Ztilde (EQ.mfResolutionSemiBase V.F)
  j₀ : SemiMap zz.Ztilde0 (EQ.mfResolutionSemiBase W.F)
  mixed : EQ.MFMixedNerveData («ω» := orient) C.partition ℚ zz
  carrier : ∀ v, EQ.IsMFNovikovCarrier D (zz.projB.app 0 v) (zz.diagB.obj v) (mixed.carrier v)
  projection : V.π.comp j = zz.proj
  projection₀ : W.π.comp j₀ = zz.proj0
  comparison : DescentComparison j zz.diag V.Ht.toH0Diagram
  comparison₀ : DescentComparison j₀ zz.diag0 W.Ht.toH0Diagram
  left_coeff : ∀ {n} (v : zz.ZtildeA.cell n),
    let ρ := j.app n (zz.mapAToBase.app n v)
    let σ := mixed.cell (zz.mapAToB.app n v)
    ρ.toSemiMap = σ.toSemiMap ∧
      HEq (EQ.mfCoefficientAt ρ (topStdSimplex n))
        (EQ.mfMixedCoefficientAt (mixed.mixed (zz.mapAToB.app n v)) (topStdSimplex n))
  right_coeff : ∀ {n} (v : zz.ZtildeC.cell n),
    let ρ := j₀.app n (zz.mapCTo0.app n v)
    let σ := mixed.cell (zz.mapCToB.app n v)
    ρ.toSemiMap = σ.toSemiMap ∧
      HEq (EQ.mfCoefficientAt ρ (topStdSimplex n))
        (EQ.mfMixedCoefficientAt (mixed.mixed (zz.mapCToB.app n v)) (topStdSimplex n))
  descent : EQ.MixedDescentComparisonStatement zz
  isos : EQ.MixedComparisonIsos zz
  horizontal : isos.HorizontalCompatible
  H_eq : isos.H = V.descended
  H₀_eq : isos.H0 = W.descended

end Localization

section FixedCounts
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
variable {Z : SemiBase.{0}} {P : Generators.{0,0} Z}
  {H : Type} [Group H] {E : EquivariantFlowCategoryDiagram Z P H}
  {A : EquivariantCornerAtlas E} (orient : CornerAtlas.EquivariantCoherentOrientation E A)
  (ev : ∀ t (h : E.X.Supp t)
    (y : CornerSpace E.toFlowCategoryDiagram t (FModule.Strata.top E.X t h)),
    ↥((orient.O t (FModule.Strata.top E.X t h)).fiber y) ≃ₗ[ℤ] ℤ)
  (finiteZero : ∀ t : FlowTriple P, t.vdim = 0 → Finite ↥(E.X.obj t))

/-- (7.8.1) requires finiteness only in virtual dimension zero.
Never ask for finiteness of a positive-dimensional regular Morse space. -/
def hfZeroRegularCount (t : FlowTriple P) : ℤ :=
  if h₀ : t.vdim = 0 then
    if h : E.X.Supp t then
      letI : Finite ↥(E.X.obj t) := finiteZero t h₀
      letI : Fintype ↥(E.X.obj t) := Fintype.ofFinite _
      ∑ y : ↥(E.X.obj t), orientWeight E orient (fun t h y => (ev t h y).toLinearMap) t h y
    else 0
  else 0

theorem hfZeroRegularCount_nonzero_dim (t : FlowTriple P) (h : t.vdim ≠ 0) :
    hfZeroRegularCount orient ev finiteZero t = 0 := by simp [hfZeroRegularCount, h]

end FixedCounts

end ImplicitAtlas.Full.HF
end
