import ImplicitAtlas.Specs.Full.HF.SmallPointAtlasSplit

/-!
# Flat 3-way split specification for `XT3_HF_POINT_DIAGRAM`

Decomposes `SmallPointAtlasSplit.PointDiagramStep` (Pardon §§10.5–10.6) into three mutually
independent flat `PROOF` subcards via explicit structured bundles:

1. `PointFModuleStep` (`XT3_HF_POINT_DIAGRAM_FMODULE`): constructs `PointFModuleBundle`,
   packaging the generators `P`, `capChangeGroup X`-action `gen`, compact Hausdorff `F`-module
   `mod : FA.FModule TopCat.{0} P`, equivariant action `act`, orbit equivalences, autonomous
   simplices, endpoint identifications, per-triple `RevisedPackageBundle` / `HF06LocalContracts`,
   Gromov homeomorphisms `base`, and translation/face/product compatibilities.
2. `PointFlowFinitenessStep` (`XT3_HF_POINT_DIAGRAM_FINITENESS`): proves
   `FlowFinitenessStatement` (Definition 7.2.1 (iv)–(v)) for any small autonomous Morse simplex
   equipped with orbit equivalences and action values.
3. `PointStrataStep` (`XT3_HF_POINT_DIAGRAM_STRATA`): given `FM : PointFModuleBundle` and
   `FA.flowFiniteness` for `FM.mod.space`, constructs `PointStrataBundle`, packaging the finite
   strata posets, VA stratifications, boundary/dimension formulas, closed-stratum homeomorphisms,
   face/product level compatibilities, equivariant strata actions, and `FloerStratumFit`
   characterizations.
-/

noncomputable section

open scoped Classical Manifold Topology ContDiff

namespace ImplicitAtlas.Full.HF.PointDiagramSplit

open ImplicitAtlas.Full ImplicitAtlas.Full.HF
open ImplicitAtlas.Full.HF.SmallPointAtlasSplit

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

/-- Child 1 bundle (`XT3_HF_POINT_DIAGRAM_FMODULE`): generators, equivariant `F`-module spaces,
Gromov homeomorphisms, translation/face/product compatibilities, and per-triple local contracts. -/
structure PointFModuleBundle where
  P : FA.Generators.{0, 0} Z.toSemiBase
  gen : FA.GeneratorAction Z.toSemiBase P (Multiplicative (capChangeGroup X))
  mod : FA.FModule TopCat.{0} P
  compactSpace : ∀ t : FA.FlowTriple P, CompactSpace ↥(mod.obj t)
  t2Space : ∀ t : FA.FlowTriple P, T2Space ↥(mod.obj t)
  act : (g : Multiplicative (capChangeGroup X)) → (t : FA.FlowTriple P) →
    ↥(mod.obj t) → ↥(mod.obj (gen.triple g t))
  act_one : ∀ (t : FA.FlowTriple P) (y : ↥(mod.obj t)),
    act 1 t y = cast (congrArg (fun t : FA.FlowTriple P => ↥(mod.obj t)) (gen.triple_one t).symm) y
  act_mul : ∀ (g h : Multiplicative (capChangeGroup X)) (t : FA.FlowTriple P) (y : ↥(mod.obj t)),
    act (g * h) t y =
      cast (congrArg (fun t : FA.FlowTriple P => ↥(mod.obj t)) (gen.triple_mul g h t).symm)
        (act g _ (act h t y))
  act_face : ∀ (g : Multiplicative (capChangeGroup X)) (T' X' : FA.FlowTriple P)
    (d : FA.FaceDatum T' X') (y : ↥(mod.obj X')),
    ∃ d' : FA.FaceDatum (gen.triple g T') (gen.triple g X'), d'.k = d.k ∧
      act g T' (mod.toFModuleData.faceMap d y) = mod.toFModuleData.faceMap d' (act g X' y)
  act_prod : ∀ (g : Multiplicative (capChangeGroup X)) (T' A B : FA.FlowTriple P)
    (d : FA.ProdDatum T' A B) (y₁ : ↥(mod.obj A)) (y₂ : ↥(mod.obj B)),
    ∃ d' : FA.ProdDatum (gen.triple g T') (gen.triple g A) (gen.triple g B),
      d'.k = d.k ∧ HEq d'.q (gen.act _ g d.q) ∧
      act g T' (mod.toFModuleData.prodMap d
        ((FA.TopCat.tensorHomeo (mod.obj A) (mod.obj B)).symm (y₁, y₂))) =
        mod.toFModuleData.prodMap d'
          ((FA.TopCat.tensorHomeo (mod.obj (gen.triple g A)) (mod.obj (gen.triple g B))).symm
            (act g A y₁, act g B y₂))
  orbit : ∀ v : Z.cell 0, P.gen v ≃ P_H D Ham x
  grade_action : ∀ v p, conleyZehnder D flow (orbit v p) (P.grade v p) ∧
    actionValue D (orbit v p) (P.action v p)
  gen_shifts : ∀ g, gen.gr g = 2 * c (capIso (Multiplicative.toAdd g)) ∧
    gen.a g = area (capIso (Multiplicative.toAdd g))
  gen_recaps : ∀ g v p, Recaps D (capIso (Multiplicative.toAdd g))
    (orbit v p).val (orbit v (gen.act v g p)).val
  simplex : ∀ {n : ℕ}, Z.cell n → AN.FloerHamiltonianSimplex M.symp n
  autonomous : ∀ {n : ℕ} (σ : Z.cell n), IsAutonomousSimplex J₀ f (simplex σ)
  minus : ∀ t : FA.FlowTriple P, (simplex t.σ).Orbit 0
  plus : ∀ t : FA.FlowTriple P, (simplex t.σ).Orbit (Fin.last t.n)
  vertexLabels : ∀ {n : ℕ} (σ : Z.cell n), MorseVertexLabeling f (simplex σ)
  orb : ∀ {n : ℕ} (σ : Z.cell n) (v : Fin (n + 1)), (simplex σ).Orbit v ≃ P_H D Ham x
  orb_an : ∀ {n : ℕ} (σ : Z.cell n) (v : Fin (n + 1)) (γ : (simplex σ).Orbit v),
    HEq γ (toANOrbit D T hT (orb σ v γ))
  orb_minus : ∀ t : FA.FlowTriple P,
    orb t.σ 0 (minus t) = orbit (Z.toSemiBase.vertex t.σ) t.p
  orb_plus : ∀ t : FA.FlowTriple P,
    orb t.σ (Fin.last t.n) (plus t) = orbit (Z.toSemiBase.lastVertex t.σ) t.q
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
    @Homeomorph ↥(mod.obj t) (FloerModuli (simplex t.σ) (minus t) (plus t))
      inferInstance (gromovTopology (package t ∅).data.md.old.graph)
  translate : ∀ g (t : FA.FlowTriple P) (y : ↥(mod.obj t)) k
    (a : FloerTrajectory (simplex t.σ) (minus t) (plus t) k) (ha : a.IsStable),
    base t y = StableTrajectory.mk a ha →
    ∃ (b : FloerTrajectory (simplex t.σ) (minus (gen.triple g t))
        (plus (gen.triple g t)) k) (hb : b.IsStable),
      base (gen.triple g t) (act g t y) = StableTrajectory.mk b hb ∧
      Nonempty (FloerTrajectory.Match (σ := simplex t.σ) (σ' := simplex t.σ) (· = ·) (· = ·)
        (fun u v => ∃ h : u.1 = v.1, Recapped (Multiplicative.toAdd g) u.2 (h ▸ v.2)) a b)
  face : ∀ (t : FA.FlowTriple P) (i : Fin (t.n + 1)) h j,
    let u := t.omit i h j
    ∃ e' : AN.FloerSimplex.Face u.n t.n, IsFaceOf e' (simplex u.σ) (simplex t.σ) ∧
    (∀ v, e' v ≠ i) ∧ ∀ (y : ↥(mod.obj u)) k
      (a : FloerTrajectory (simplex u.σ) (minus u) (plus u) k) (ha : a.IsStable),
      base u y = StableTrajectory.mk a ha →
      ∃ (b : FloerTrajectory (simplex t.σ) (minus t) (plus t) k) (hb : b.IsStable),
        base t (mod.face t i h j y) =
          StableTrajectory.mk b hb ∧ Nonempty (FloerTrajectory.Match
            (fun x y => y = AN.FloerSimplex.faceInclusion e' x)
            (fun v w => w = e' v) (fun x y => HEq x.2 y.2) a b)
  product : ∀ (t : FA.FlowTriple P) i q h j,
    let u := t.left i q h
    let v := t.right i q j
    ∀ (x' : ↥(mod.obj u)) (y' : ↥(mod.obj v)) k l
      (a : FloerTrajectory (simplex u.σ) (minus u) (plus u) k) (ha : a.IsStable)
      (b : FloerTrajectory (simplex v.σ) (minus v) (plus v) l) (hb : b.IsStable),
      base u x' = StableTrajectory.mk a ha → base v y' = StableTrajectory.mk b hb →
      ∃ (c' : FloerTrajectory (simplex t.σ) (minus t) (plus t) (k + l)) (hc : c'.IsStable),
        base t (mod.prod t i q h j
          ((FA.TopCat.tensorHomeo (mod.obj u) (mod.obj v)).symm (x', y'))) =
          StableTrajectory.mk c' hc ∧
        Nonempty (FloerTrajectory.ProductMatch (initialFace t.n i) (finalFace t.n i) a b c')

/-- Child 3 bundle (`XT3_HF_POINT_DIAGRAM_STRATA`): strata posets, VA stratifications, closed
stratum homeomorphisms, equivariant strata actions, and `FloerStratumFit` characterizations. -/
structure PointStrataBundle
    (FM : PointFModuleBundle U Z J₀ f Ham flow D x T hT c area capIso e) where
  strataFinite : ∀ t : FA.FlowTriple FM.P, Finite (FM.mod.Strata t)
  stratification : ∀ t : FA.FlowTriple FM.P, VA.Stratification ↥(FM.mod.obj t) (FM.mod.Strata t)
  stratification_boundary : ∀ t : FA.FlowTriple FM.P,
    (stratification t).boundary = {s | 0 < s.codim}
  stratification_dim : ∀ (t : FA.FlowTriple FM.P) (s : FM.mod.Strata t),
    (stratification t).dim s =
      FM.P.grade (Z.toSemiBase.lastVertex t.σ) t.q -
      FM.P.grade (Z.toSemiBase.vertex t.σ) t.p + (t.n : ℤ) - 1 - (s.codim : ℤ)
  stratumHomeo : ∀ (t : FA.FlowTriple FM.P) (s : FM.mod.Strata t),
    ∃ e' : Homeomorph ↥(FM.mod.tensorFactors s.1) ↥(VA.closedStratum (stratification t) s),
      ∀ y, (e' y : ↥(FM.mod.obj t)) = FM.mod.compose s.1 y
  level_face : ∀ (t : FA.FlowTriple FM.P) (k : Fin (t.n + 1)) (h0 : 0 < k.val) (hn : k.val < t.n)
      (y : ↥(FM.mod.obj (t.omit k h0 hn))),
      (stratification t).level (FM.mod.face t k h0 hn y) =
        FA.FModule.Strata.innerFace FM.mod t k h0 hn ((stratification (t.omit k h0 hn)).level y)
  level_prod : ∀ (t : FA.FlowTriple FM.P) (k : Fin (t.n + 1))
      (q : FM.P.gen (Z.toSemiBase.vertexAt t.σ k))
      (hl : 0 < k.val ∨ FM.P.action _ t.p < FM.P.action _ q)
      (hr : k.val < t.n ∨ FM.P.action _ q < FM.P.action _ t.q)
      (y₁ : ↥(FM.mod.obj (t.left k q hl))) (y₂ : ↥(FM.mod.obj (t.right k q hr))),
      (stratification t).level
          (FM.mod.prod t k q hl hr
            ((FA.TopCat.tensorHomeo (FM.mod.obj (t.left k q hl)) (FM.mod.obj (t.right k q hr))).symm
              (y₁, y₂))) =
        FA.FModule.Strata.product FM.mod t k q hl hr
          ((stratification (t.left k q hl)).level y₁)
          ((stratification (t.right k q hr)).level y₂)
  strataAct : (g : Multiplicative (capChangeGroup X)) → {t : FA.FlowTriple FM.P} →
    FM.mod.Strata t → FM.mod.Strata (FM.gen.triple g t)
  strataAct_one : ∀ {t : FA.FlowTriple FM.P} (s : FM.mod.Strata t),
    strataAct 1 s =
      cast (congrArg (fun t : FA.FlowTriple FM.P => FM.mod.Strata t) (FM.gen.triple_one t).symm) s
  strataAct_mul : ∀ (g h : Multiplicative (capChangeGroup X)) {t : FA.FlowTriple FM.P}
    (s : FM.mod.Strata t),
    strataAct (g * h) s =
      cast (congrArg (fun t : FA.FlowTriple FM.P => FM.mod.Strata t) (FM.gen.triple_mul g h t).symm)
        (strataAct g (strataAct h s))
  strataAct_level : ∀ (g : Multiplicative (capChangeGroup X)) (t : FA.FlowTriple FM.P)
    (y : ↥(FM.mod.obj t)),
    (stratification (FM.gen.triple g t)).level (FM.act g t y) =
      strataAct g ((stratification t).level y)
  strataAct_mono : ∀ (g : Multiplicative (capChangeGroup X)) {t : FA.FlowTriple FM.P}
    {s s' : FM.mod.Strata t}, s ≤ s' → strataAct g s ≤ strataAct g s'
  stratum : ∀ t : FA.FlowTriple FM.P, FM.mod.Strata t → AN.FloerStratum t.n (FM.simplex t.σ).Orbit
  codim : ∀ t s, revisedStratumCodim (stratum t s) = s.codim
  fits : ∀ (t : FA.FlowTriple FM.P) s (y : ↥(FM.mod.obj t)),
    (stratification t).level y ≤ s ↔
    ∃ a : StableTrajectory (FM.simplex t.σ) (FM.minus t) (FM.plus t),
      Quot.mk _ a = FM.base t y ∧
      Nonempty (AN.FloerStratumFit (stratum t s) a.1.2.line a.1.2.building.orbit)

end Bundles

/-- Child 1 (`XT3_HF_POINT_DIAGRAM_FMODULE`): construct `PointFModuleBundle`. -/
noncomputable def PointFModuleStep : Prop :=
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
      Nonempty (PointFModuleBundle U Z J₀ (smallMorse H₀ ε) Ham flow D x T hT c area capIso e)

/-- Child 2 (`XT3_HF_POINT_DIAGRAM_FINITENESS`): `FlowFinitenessStatement` for small autonomous
Morse simplices. -/
noncomputable def PointFlowFinitenessStep : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (X : Type) [TopologicalSpace X] [ChartedSpace E X] [ConnectedSpace X]
    (M : GW.ClosedSymplectic E X)
    (J₀ : MC.CompatibleJ M) (H₀ : X → ℝ) (ε : ℝ)
    (Ham : Hamiltonian M) (flow : Flow Ham) (D : DiskChain) (x : X)
    (T : TriangleChart) (hT : TriangleStatement X)
    (c : sphereGroup D x →+ ℤ) (area : sphereGroup D x →+ ℝ)
    (capIso : capChangeGroup X ≃+ sphereGroup D x)
    (e : P_H D Ham x ≃ morseGenerator
      {p | p ∈ MC.criticalLocus E (smallMorse H₀ ε) ∧ Joined x p} (sphereGroup D x)),
    AutonomousMorseInput (smallMorse H₀ ε) Ham flow →
    ChernPeriod D M c → AreaPeriod D M area →
    (∀ (a : capChangeGroup X) (p q : P_H D Ham x),
      Recaps D (capIso a) p.val q.val ↔ Recapped a (toANOrbit D T hT p) (toANOrbit D T hT q)) →
    (∀ p, p.val.base.loop = fun _ => (e p).1.val) →
    (∀ a p q, Recaps D a p.val q.val ↔
      (e p).1 = (e q).1 ∧ (e q).2 = a + (e p).2) →
    ∀ (n : ℕ) (σ : AN.FloerHamiltonianSimplex M.symp n),
      IsAutonomousSimplex J₀ (smallMorse H₀ ε) σ →
      ∀ (orb : ∀ v : Fin (n + 1), σ.Orbit v ≃ P_H D Ham x)
        (actVal : P_H D Ham x → ℝ),
        (∀ v γ, HEq γ (toANOrbit D T hT (orb v γ))) →
        (∀ p, actionValue D p (actVal p)) →
        FlowFinitenessStatement σ (fun v γ => actVal (orb v γ))

/-- Child 3 (`XT3_HF_POINT_DIAGRAM_STRATA`): construct `PointStrataBundle` over `FM`. -/
noncomputable def PointStrataStep : Prop :=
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
      ∀ (FM : PointFModuleBundle U Z J₀ (smallMorse H₀ ε) Ham flow D x T hT c area capIso e),
        (∀ (n : ℕ) (σ : Z.cell n),
          FA.flowFiniteness
            (P := FM.P.gen (Z.toSemiBase.vertex σ))
            (Q := FM.P.gen (Z.toSemiBase.lastVertex σ))
            (fun p => FM.P.action _ p) (fun q => FM.P.action _ q) (FM.mod.space σ)) →
        Nonempty (PointStrataBundle U Z J₀ (smallMorse H₀ ε) Ham flow D x T hT c area capIso e FM)

end ImplicitAtlas.Full.HF.PointDiagramSplit
end
