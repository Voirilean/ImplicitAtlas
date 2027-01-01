import ImplicitAtlas.Specs.Full.HF.HamiltonianFloerMorseMF
import ImplicitAtlas.Specs.Full.HF.OrdinaryFloerGeometry

/-!
# Flat 4-way split specification for `XT3_HF_SMALL_POINT_ATLAS`

Decomposes `SmallPointAtlasStep` (Pardon §§10.5–10.6) into four mutually independent flat
`PROOF` subcards via explicit structured bundles (zero shared-witness quantifier inversion):

1. `PointDiagramStep` (`XT3_HF_POINT_DIAGRAM`): constructs `PointFlowDiagramBundle`,
   packaging the point-base equivariant flow category diagram `G`, generators `P`, orbit
   equivalences, Gromov homeomorphisms, face/product/translation compatibilities, and
   per-triple `HF06LocalContracts` packages.
2. `RevisedBAtlasStep` (`XT3_HF_REVISED_B_ATLAS`): given `W : PointFlowDiagramBundle`,
   constructs `RevisedBAtlasBundle W`, packaging the revised thickened equivariant corner
   atlas `B`, its geometric readout `R : MorseRevisedBReadout`, invariant-divisor predicate
   `invIndex`, local model, and orientation data.
3. `InvariantSubatlasStep` (`XT3_HF_INVARIANT_SUBATLAS`): given `W` and `BR`, constructs
   `InvariantSubatlasBundle W BR`, packaging the `S¹`-invariant equivariant corner subatlas `A`,
   inclusion `S : InvariantSubatlasInclusion`, circle localization data
   `C : MorseCircleLocalizationData`, rational coefficient units, covering, local models,
   orientation data, and fixed-branch Morse characterization.
4. `InvariantOrientStep` (`XT3_HF_INVARIANT_ORIENT`): given `W`, `BR`, and `Sub`, constructs
   `Nonempty (FA.CornerAtlas.EquivariantCoherentOrientation W.G Sub.A)`.
-/

noncomputable section

open scoped Classical Manifold Topology ContDiff

namespace ImplicitAtlas.Full.HF.SmallPointAtlasSplit

open ImplicitAtlas.Full ImplicitAtlas.Full.HF

section Bundles

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [ConnectedSpace X]
  {M : GW.ClosedSymplectic E X}
  {Bm Cm : ℕ → Type} [∀ r, TopologicalSpace (Bm r)] [∀ r, TopologicalSpace (Cm r)]
  {EBm : ℕ → Type} [∀ r, NormedAddCommGroup (EBm r)] [∀ r, NormedSpace ℝ (EBm r)]
  {HBm : ℕ → Type} [∀ r, TopologicalSpace (HBm r)]
  {ECm : ℕ → Type} [∀ r, NormedAddCommGroup (ECm r)] [∀ r, NormedSpace ℝ (ECm r)]
  {HCm : ℕ → Type} [∀ r, TopologicalSpace (HCm r)]
  {IBm : ∀ r, ModelWithCorners ℝ (EBm r) (HBm r)}
  {ICm : ∀ r, ModelWithCorners ℝ (ECm r) (HCm r)}
  [∀ r, ChartedSpace (HBm r) (Bm r)] [∀ r, ChartedSpace (HCm r) (Cm r)]
  (U : ∀ r, 1 ≤ r → AN.FloerUniversalCurve r (Bm r) (Cm r) (IBm r) (ICm r))
  (Z : FA.SimpBase.{0}) (J₀ : MC.CompatibleJ M) (f : X → ℝ)
  (Ham : Hamiltonian M) (flow : Flow Ham) (D : DiskChain) (x : X)
  (T : TriangleChart) (hT : TriangleStatement X)
  (c : sphereGroup D x →+ ℤ) (area : sphereGroup D x →+ ℝ)
  (capIso : capChangeGroup X ≃+ sphereGroup D x)
  (e : P_H D Ham x ≃ morseGenerator
    {p | p ∈ MC.criticalLocus E f ∧ Joined x p} (sphereGroup D x))

/-- Stage 1 bundle (`XT3_HF_POINT_DIAGRAM`): point-base equivariant flow category diagram,
Gromov homeomorphisms, face/product/translation compatibilities, and per-triple local contracts. -/
structure PointFlowDiagramBundle where
  P : FA.Generators.{0, 0} Z.toSemiBase
  G : FA.EquivariantFlowCategoryDiagram Z.toSemiBase P (Multiplicative (capChangeGroup X))
  orbit : ∀ v : Z.cell 0, P.gen v ≃ P_H D Ham x
  grade_action : ∀ v p, conleyZehnder D flow (orbit v p) (P.grade v p) ∧
    actionValue D (orbit v p) (P.action v p)
  gen_shifts : ∀ g, G.gen.gr g = 2 * c (capIso (Multiplicative.toAdd g)) ∧
    G.gen.a g = area (capIso (Multiplicative.toAdd g))
  gen_recaps : ∀ g v p, Recaps D (capIso (Multiplicative.toAdd g))
    (orbit v p).val (orbit v (G.gen.act v g p)).val
  simplex : ∀ {n : ℕ}, Z.cell n → AN.FloerHamiltonianSimplex M.symp n
  autonomous : ∀ {n : ℕ} (σ : Z.cell n), IsAutonomousSimplex J₀ f (simplex σ)
  minus : ∀ t : FA.FlowTriple P, (simplex t.σ).Orbit 0
  plus : ∀ t : FA.FlowTriple P, (simplex t.σ).Orbit (Fin.last t.n)
  vertexLabels : ∀ {n : ℕ} (σ : Z.cell n), MorseVertexLabeling f (simplex σ)
  stratum : ∀ t : FA.FlowTriple P, G.X.Strata t → AN.FloerStratum t.n (simplex t.σ).Orbit
  codim : ∀ t s, revisedStratumCodim (stratum t s) = s.codim
  endpoints_match : ∀ t : FA.FlowTriple P,
    let p := orbit (Z.toSemiBase.vertex t.σ) t.p
    let q := orbit (Z.toSemiBase.lastVertex t.σ) t.q
    HEq (minus t) (toANOrbit D T hT p) ∧
    HEq (plus t) (toANOrbit D T hT q) ∧
    ((vertexLabels t.σ).label 0 (minus t)).1.val = (e p).1.val ∧
    capIso ((vertexLabels t.σ).label 0 (minus t)).2 = (e p).2 ∧
    ((vertexLabels t.σ).label (Fin.last t.n) (plus t)).1.val = (e q).1.val ∧
    capIso ((vertexLabels t.σ).label (Fin.last t.n) (plus t)).2 = (e q).2
  package : ∀ (t : FA.FlowTriple P)
    (J : Finset (FloerThickeningIndex U (simplex t.σ) (minus t) (plus t))),
    RevisedPackageBundle J
  localContracts : ∀ t : FA.FlowTriple P,
    HF06LocalContracts J₀ f (vertexLabels t.σ)
      (P.grade (Z.toSemiBase.vertex t.σ) t.p)
      (P.grade (Z.toSemiBase.lastVertex t.σ) t.q) (package t)
  base : ∀ t : FA.FlowTriple P,
    @Homeomorph ↥(G.X.obj t) (FloerModuli (simplex t.σ) (minus t) (plus t))
      inferInstance (gromovTopology (package t ∅).data.md.old.graph)
  translate : ∀ g (t : FA.FlowTriple P) (y : ↥(G.X.obj t)) k
    (a : FloerTrajectory (simplex t.σ) (minus t) (plus t) k) (ha : a.IsStable),
    base t y = StableTrajectory.mk a ha →
    ∃ (b : FloerTrajectory (simplex t.σ) (minus (G.gen.triple g t))
        (plus (G.gen.triple g t)) k) (hb : b.IsStable),
      base (G.gen.triple g t) (G.act g t y) = StableTrajectory.mk b hb ∧
      Nonempty (FloerTrajectory.Match (σ := simplex t.σ) (σ' := simplex t.σ) (· = ·) (· = ·)
        (fun u v => ∃ h : u.1 = v.1, Recapped (Multiplicative.toAdd g) u.2 (h ▸ v.2)) a b)
  face : ∀ (t : FA.FlowTriple P) (i : Fin (t.n + 1)) h j,
    let u := t.omit i h j
    ∃ e' : AN.FloerSimplex.Face u.n t.n, IsFaceOf e' (simplex u.σ) (simplex t.σ) ∧
    (∀ v, e' v ≠ i) ∧ ∀ (y : ↥(G.X.obj u)) k
      (a : FloerTrajectory (simplex u.σ) (minus u) (plus u) k) (ha : a.IsStable),
      base u y = StableTrajectory.mk a ha →
      ∃ (b : FloerTrajectory (simplex t.σ) (minus t) (plus t) k) (hb : b.IsStable),
        base t (FA.CornerAtlas.facePoint (D := G.toFlowCategoryDiagram) t i h j y) =
          StableTrajectory.mk b hb ∧ Nonempty (FloerTrajectory.Match
            (fun x y => y = AN.FloerSimplex.faceInclusion e' x)
            (fun v w => w = e' v) (fun x y => HEq x.2 y.2) a b)
  product : ∀ (t : FA.FlowTriple P) i q h j,
    let u := t.left i q h
    let v := t.right i q j
    ∀ (x' : ↥(G.X.obj u)) (y' : ↥(G.X.obj v)) k l
      (a : FloerTrajectory (simplex u.σ) (minus u) (plus u) k) (ha : a.IsStable)
      (b : FloerTrajectory (simplex v.σ) (minus v) (plus v) l) (hb : b.IsStable),
      base u x' = StableTrajectory.mk a ha → base v y' = StableTrajectory.mk b hb →
      ∃ (c' : FloerTrajectory (simplex t.σ) (minus t) (plus t) (k + l)) (hc : c'.IsStable),
        base t (FA.CornerAtlas.prodPoint (D := G.toFlowCategoryDiagram) t i q h j x' y') =
          StableTrajectory.mk c' hc ∧
        Nonempty (FloerTrajectory.ProductMatch (initialFace t.n i) (finalFace t.n i) a b c')
  fits : ∀ (t : FA.FlowTriple P) s (y : ↥(G.X.obj t)),
    (G.stratification t).level y ≤ s ↔
    ∃ a : StableTrajectory (simplex t.σ) (minus t) (plus t),
      Quot.mk _ a = base t y ∧
      Nonempty (AN.FloerStratumFit (stratum t s) a.1.2.line a.1.2.building.orbit)

/-- Stage 2 bundle (`XT3_HF_REVISED_B_ATLAS`): revised thickened equivariant corner atlas `B`
and its geometric readout `R : MorseRevisedBReadout` over `W.G`. -/
structure RevisedBAtlasBundle
    (W : PointFlowDiagramBundle U Z J₀ f Ham flow D x T hT c area capIso e) where
  B : FA.EquivariantCornerAtlas W.G
  R : MorseRevisedBReadout U B J₀ f
  capGroup_id : ∀ g, R.capGroup g = g
  simplex_eq : ∀ t, R.simplex t = W.simplex t.σ
  minus_eq : ∀ t, HEq (R.minus t) (W.minus t)
  plus_eq : ∀ t, HEq (R.plus t) (W.plus t)
  vertexLabels_eq : ∀ t, HEq (R.vertexLabels t) (W.vertexLabels t.σ)
  stratum_eq : ∀ t s, HEq (R.stratum t s) (W.stratum t s)
  package_eq : ∀ t, HEq (R.package t) (W.package t)
  base_eq : ∀ t, HEq (R.base t) (W.base t)
  endpoints_match : ∀ t,
    let p := W.orbit (Z.toSemiBase.vertex t.σ) t.p
    let q := W.orbit (Z.toSemiBase.lastVertex t.σ) t.q
    HEq (R.minus t) (toANOrbit D T hT p) ∧
    HEq (R.plus t) (toANOrbit D T hT q) ∧
    ((R.vertexLabels t).label 0 (R.minus t)).1.val = (e p).1.val ∧
    capIso ((R.vertexLabels t).label 0 (R.minus t)).2 = (e p).2 ∧
    ((R.vertexLabels t).label (Fin.last t.n) (R.plus t)).1.val = (e q).1.val ∧
    capIso ((R.vertexLabels t).label (Fin.last t.n) (R.plus t)).2 = (e q).2
  localContracts : ∀ t,
    HF06LocalContracts J₀ f (R.vertexLabels t)
      (W.P.grade (Z.toSemiBase.vertex t.σ) t.p)
      (W.P.grade (Z.toSemiBase.lastVertex t.σ) t.q) (R.package t)
  invariantFamily : ∀ t, HF06InvariantFamily (R.package t) (R.rotation t)
  localModel : B.toCornerAtlas.LocalModelStatement
  orientData : B.toCornerAtlas.OrientationDataStatement
  invIndex : ∀ t, B.index t → Prop
  invIndex_iff : ∀ t s (a : FA.cornerIndex W.G.toFlowCategoryDiagram B.index t s),
    invIndex a.1.1.triple a.2 ↔ InvariantRevisedLabel (R.label t s a)
  barAct_inv : ∀ g t (a : B.index t),
    invIndex (W.G.gen.triple g t) (B.barAct g t a) ↔ invIndex t a

/-- Stage 3 bundle (`XT3_HF_INVARIANT_SUBATLAS`): `S¹`-invariant equivariant corner subatlas `A`,
inclusion `S`, circle localization data `C`, covering, local models, orientation data, and
fixed-branch Morse characterization. -/
structure InvariantSubatlasBundle
    (W : PointFlowDiagramBundle U Z J₀ f Ham flow D x T hT c area capIso e)
    (BR : RevisedBAtlasBundle U Z J₀ f Ham flow D x T hT c area capIso e W) where
  A : FA.EquivariantCornerAtlas W.G
  S : InvariantSubatlasInclusion U BR.B BR.R A
  C : MorseCircleLocalizationData W.G A
  circleReadout : S.CircleReadout C.circle
  coefficients : C.Coefficients ℚ
  cover : ∀ t s (x' : FA.CornerSpace W.G.toFlowCategoryDiagram t s),
    ∃ (I : Finset (FA.cornerIndex W.G.toFlowCategoryDiagram A.index t s))
      (y : (A.atlas t s).atlas.charts.space I),
      y ∈ (A.atlas t s).atlas.charts.reg I ∧
      GA.Foot (A.atlas t s).atlas.transitions ∅ I y ((A.atlas t s).atlas.base x')
  localModel : A.toCornerAtlas.LocalModelStatement
  orientData : A.toCornerAtlas.OrientationDataStatement
  pieceZero_iff : ∀ t, ∀ y : ↥(W.G.X.obj t),
    y ∈ (C.partition.pieces t).pieceZero ↔
    ∃ b : StableTrajectory (BR.R.simplex t) (BR.R.minus t) (BR.R.plus t),
      StableTrajectory.mk b.1.2 b.property = BR.R.baseEquiv U BR.B t y ∧
      b.1.2.tree.nBubble = 0 ∧ ∀ i, MorseMainComponent b.1.2 i

end Bundles

/-- Child 1 (`XT3_HF_POINT_DIAGRAM`): construct `PointFlowDiagramBundle` from the small
autonomous Morse local contracts. -/
noncomputable def PointDiagramStep : Prop :=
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
    ∀ (Z : FA.SimpBase.{0}) (J₀ : MC.CompatibleJ M) (H₀ : X → ℝ) (ε : ℝ)
      (Ham : Hamiltonian M) (flow : Flow Ham) (D : DiskChain) (x : X)
      (T : TriangleChart) (hT : TriangleStatement X)
      (c : sphereGroup D x →+ ℤ) (area : sphereGroup D x →+ ℝ)
      (capIso : capChangeGroup X ≃+ sphereGroup D x)
      (e : P_H D Ham x ≃ morseGenerator
        {p | p ∈ MC.criticalLocus E (smallMorse H₀ ε) ∧ Joined x p} (sphereGroup D x)),
      (∀ n, Nonempty (Unique (Z.cell n))) →
      AutonomousMorseInput (smallMorse H₀ ε) Ham flow →
      ChernPeriod D M c → AreaPeriod D M area →
      (∀ (a : capChangeGroup X) (p q : P_H D Ham x),
        Recaps D (capIso a) p.val q.val ↔ Recapped a (toANOrbit D T hT p) (toANOrbit D T hT q)) →
      (∀ p, p.val.base.loop = fun _ => (e p).1.val) →
      (∀ a p q, Recaps D a p.val q.val ↔
        (e p).1 = (e q).1 ∧ (e q).2 = a + (e p).2) →
      (∀ p, conleyZehnder D flow p
        ((MC.morseIndex E H₀ (e p).1.val : ℤ) + 2 * c (e p).2)) →
      (∀ (n : ℕ) (σ : AN.FloerHamiltonianSimplex M.symp n),
        IsAutonomousSimplex J₀ (smallMorse H₀ ε) σ →
        ∃ (V : MorseVertexLabeling (smallMorse H₀ ε) σ)
          (orbit : ∀ v, σ.Orbit v ≃ P_H D Ham x),
          (∀ v p, HEq p (toANOrbit D T hT (orbit v p)) ∧
            (V.label v p).1.val = (e (orbit v p)).1.val ∧
            capIso (V.label v p).2 = (e (orbit v p)).2) ∧
          ∀ (γm : σ.Orbit 0) (γp : σ.Orbit (Fin.last n)),
            let gp := HF06MorseGrade H₀ D x c capIso (smallMorse H₀ ε) V 0 γm
            let gq := HF06MorseGrade H₀ D x c capIso (smallMorse H₀ ε) V (Fin.last n) γp
            ∃ P : ∀ J : Finset (FloerThickeningIndex U σ γm γp), RevisedPackageBundle J,
              HF06LocalContracts J₀ (smallMorse H₀ ε) V gp gq P) →
      Nonempty (PointFlowDiagramBundle U Z J₀ (smallMorse H₀ ε) Ham flow D x T hT c area capIso e)

/-- Child 2 (`XT3_HF_REVISED_B_ATLAS`): construct `RevisedBAtlasBundle` on `W.G`. -/
noncomputable def RevisedBAtlasStep : Prop :=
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
    ∀ (Z : FA.SimpBase.{0}) (J₀ : MC.CompatibleJ M) (H₀ : X → ℝ) (ε : ℝ)
      (Ham : Hamiltonian M) (flow : Flow Ham) (D : DiskChain) (x : X)
      (T : TriangleChart) (hT : TriangleStatement X)
      (c : sphereGroup D x →+ ℤ) (area : sphereGroup D x →+ ℝ)
      (capIso : capChangeGroup X ≃+ sphereGroup D x)
      (e : P_H D Ham x ≃ morseGenerator
        {p | p ∈ MC.criticalLocus E (smallMorse H₀ ε) ∧ Joined x p} (sphereGroup D x)),
      (∀ n, Nonempty (Unique (Z.cell n))) →
      AutonomousMorseInput (smallMorse H₀ ε) Ham flow →
      ChernPeriod D M c → AreaPeriod D M area →
      (∀ (a : capChangeGroup X) (p q : P_H D Ham x),
        Recaps D (capIso a) p.val q.val ↔ Recapped a (toANOrbit D T hT p) (toANOrbit D T hT q)) →
      (∀ p, p.val.base.loop = fun _ => (e p).1.val) →
      (∀ a p q, Recaps D a p.val q.val ↔
        (e p).1 = (e q).1 ∧ (e q).2 = a + (e p).2) →
      ∀ W : PointFlowDiagramBundle U Z J₀ (smallMorse H₀ ε) Ham flow D x T hT c area capIso e,
        Nonempty (RevisedBAtlasBundle U Z J₀ (smallMorse H₀ ε) Ham flow D x T hT c area capIso e W)

/-- Child 3 (`XT3_HF_INVARIANT_SUBATLAS`): construct `InvariantSubatlasBundle` from `W` and `BR`. -/
noncomputable def InvariantSubatlasStep : Prop :=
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
    ∀ (Z : FA.SimpBase.{0}) (J₀ : MC.CompatibleJ M) (H₀ : X → ℝ) (ε : ℝ)
      (Ham : Hamiltonian M) (flow : Flow Ham) (D : DiskChain) (x : X)
      (T : TriangleChart) (hT : TriangleStatement X)
      (c : sphereGroup D x →+ ℤ) (area : sphereGroup D x →+ ℝ)
      (capIso : capChangeGroup X ≃+ sphereGroup D x)
      (e : P_H D Ham x ≃ morseGenerator
        {p | p ∈ MC.criticalLocus E (smallMorse H₀ ε) ∧ Joined x p} (sphereGroup D x)),
      (∀ n, Nonempty (Unique (Z.cell n))) →
      AutonomousMorseInput (smallMorse H₀ ε) Ham flow →
      ChernPeriod D M c → AreaPeriod D M area →
      ∀ (W : PointFlowDiagramBundle U Z J₀ (smallMorse H₀ ε) Ham flow D x T hT c area capIso e)
        (BR : RevisedBAtlasBundle U Z J₀ (smallMorse H₀ ε) Ham flow D x T hT c area capIso e W),
        Nonempty (InvariantSubatlasBundle U Z J₀ (smallMorse H₀ ε) Ham flow D x T hT c area capIso e W BR)

/-- Child 4 (`XT3_HF_INVARIANT_ORIENT`): construct an equivariant coherent orientation on
`Sub.A`. -/
noncomputable def InvariantOrientStep : Prop :=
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
    ∀ (Z : FA.SimpBase.{0}) (J₀ : MC.CompatibleJ M) (H₀ : X → ℝ) (ε : ℝ)
      (Ham : Hamiltonian M) (flow : Flow Ham) (D : DiskChain) (x : X)
      (T : TriangleChart) (hT : TriangleStatement X)
      (c : sphereGroup D x →+ ℤ) (area : sphereGroup D x →+ ℝ)
      (capIso : capChangeGroup X ≃+ sphereGroup D x)
      (e : P_H D Ham x ≃ morseGenerator
        {p | p ∈ MC.criticalLocus E (smallMorse H₀ ε) ∧ Joined x p} (sphereGroup D x)),
      (∀ n, Nonempty (Unique (Z.cell n))) →
      AutonomousMorseInput (smallMorse H₀ ε) Ham flow →
      ChernPeriod D M c → AreaPeriod D M area →
      ∀ (W : PointFlowDiagramBundle U Z J₀ (smallMorse H₀ ε) Ham flow D x T hT c area capIso e)
        (BR : RevisedBAtlasBundle U Z J₀ (smallMorse H₀ ε) Ham flow D x T hT c area capIso e W)
        (Sub : InvariantSubatlasBundle U Z J₀ (smallMorse H₀ ε) Ham flow D x T hT c area capIso e W BR),
        Nonempty (FA.CornerAtlas.EquivariantCoherentOrientation W.G Sub.A)

end ImplicitAtlas.Full.HF.SmallPointAtlasSplit
end
