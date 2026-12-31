import ImplicitAtlas.Impl.Full.HF.MorseEquivariantSubatlas.Partition

/-! The abstract flow atlas and the genuine revised geometric B
thickenings have different universes. This readout pins the atlas
labels, charts, coefficients, closed strata, regular sets and
zero-index base to the HF06-B/C objects. Subatlas existence is a
conclusion and not part of the readout. -/
noncomputable section
open scoped Classical Manifold Topology
namespace ImplicitAtlas.Full.HF

section Readout
variable {E₀ : Type} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  {X : Type} [TopologicalSpace X] [ChartedSpace E₀ X]
  {M : GW.ClosedSymplectic E₀ X}
  {Bm Cm : ℕ → Type} [∀ r, TopologicalSpace (Bm r)] [∀ r, TopologicalSpace (Cm r)]
  {EBm : ℕ → Type} [∀ r, NormedAddCommGroup (EBm r)] [∀ r, NormedSpace ℝ (EBm r)]
  {HBm : ℕ → Type} [∀ r, TopologicalSpace (HBm r)]
  {ECm : ℕ → Type} [∀ r, NormedAddCommGroup (ECm r)] [∀ r, NormedSpace ℝ (ECm r)]
  {HCm : ℕ → Type} [∀ r, TopologicalSpace (HCm r)]
  {IBm : ∀ r, ModelWithCorners ℝ (EBm r) (HBm r)} {ICm : ∀ r, ModelWithCorners ℝ (ECm r) (HCm r)}
  [∀ r, ChartedSpace (HBm r) (Bm r)] [∀ r, ChartedSpace (HCm r) (Cm r)]
  (U : ∀ r, 1 ≤ r → AN.FloerUniversalCurve r (Bm r) (Cm r) (IBm r) (ICm r))
  {Z : FA.SimpBase.{0}} {P : FA.Generators.{0,0} Z.toSemiBase}
  {H : Type} [Group H] {D : FA.EquivariantFlowCategoryDiagram Z.toSemiBase P H}
  (B : FA.EquivariantCornerAtlas D)

/-- B, before restricting labels, must actually represent the
revised geometric atlas. The base diagram is over the small
autonomous Hamiltonian simplex and capped orbits. -/
structure MorseRevisedBReadout (J₀ : MC.CompatibleJ M) (f : X → ℝ) where
  simplex : ∀ t : FA.FlowTriple P, AN.FloerHamiltonianSimplex M.symp t.n
  autonomous : ∀ t, IsAutonomousSimplex J₀ f (simplex t)
  minus : ∀ t, (simplex t).Orbit 0
  plus : ∀ t, (simplex t).Orbit (Fin.last t.n)
  vertexLabels : ∀ t, MorseVertexLabeling f (simplex t)
  capGroup : H ≃* Multiplicative (capChangeGroup X)
  stratum : ∀ (t : FA.FlowTriple P), D.X.Strata t → AN.FloerStratum t.n (simplex t).Orbit
  codim : ∀ t s, revisedStratumCodim (stratum t s) = s.codim
  label : ∀ t s, FA.cornerIndex D.toFlowCategoryDiagram B.index t s →
    FloerThickeningIndex U (simplex t) (minus t) (plus t)
  label_injective : ∀ t s, Function.Injective (label t s)
  package : ∀ t (J : Finset (FloerThickeningIndex U (simplex t) (minus t) (plus t))),
    RevisedPackageBundle J
  invariant_cover : ∀ t, RevisedInvariantCoverStatement (package t) →
    ∀ (s : D.X.Strata t) (x : FA.CornerSpace D.toFlowCategoryDiagram t s),
      ∃ (I : Finset (FA.cornerIndex D.toFlowCategoryDiagram B.index t s))
        (y : (B.atlas t s).atlas.charts.space I),
        (∀ a ∈ I, InvariantRevisedLabel (label t s a)) ∧
        y ∈ (B.atlas t s).atlas.charts.reg I ∧
        GA.Foot (B.atlas t s).atlas.transitions ∅ I y ((B.atlas t s).atlas.base x)
  metric_faithful : ∀ t J, RevisedMetricFaithful J (package t J).data.md
  admissible : ∀ t s (I : Finset (FA.cornerIndex D.toFlowCategoryDiagram B.index t s)),
    RevisedAdmissibleFor (I.image (label t s)) (stratum t s)
  chart : ∀ t s (I : Finset (FA.cornerIndex D.toFlowCategoryDiagram B.index t s)),
    letI := revisedThickenedModuliTopology (package t (I.image (label t s))).data.md
    (B.atlas t s).atlas.charts.space I ≃ₜ RevisedStratumSpace (I.image (label t s)) (stratum t s)
  coord : ∀ t s (I : Finset (FA.cornerIndex D.toFlowCategoryDiagram B.index t s)) (a : ↥I) y,
    HEq ((B.atlas t s).atlas.charts.coord I a y)
      (RevisedThickenedModuli.coeffSection (I.image (label t s)) (chart t s I y).val
        ⟨label t s a.val,Finset.mem_image_of_mem _ a.property⟩)
  forget : ∀ t s (I J : Finset (FA.cornerIndex D.toFlowCategoryDiagram B.index t s)) (h : I ⊆ J),
    ∃ ψ : ↥(revisedThickenedFootprint (Finset.image_subset_image h : I.image (label t s) ⊆ J.image (label t s))) →
        RevisedThickenedModuli (I.image (label t s)),
      IsRevisedThickenedForgetMap (Finset.image_subset_image h) ψ ∧
      ∀ (y : (B.atlas t s).atlas.charts.space J) (x : (B.atlas t s).atlas.charts.space I),
        GA.Foot (B.atlas t s).atlas.transitions I J y x ↔
        ∃ hy, ψ ⟨(chart t s J y).val,hy⟩ = (chart t s I x).val
  regular : ∀ t s I y,
    y ∈ (B.atlas t s).atlas.charts.reg I ↔
      chart t s I y ∈ revisedRegularSet (package t (I.image (label t s))).data (stratum t s)
  closed : ∀ t s I y s' (h : s' ≤ s),
    (chart t s I y).val ∈ revisedStratumSet (I.image (label t s)) (stratum t s') ↔
      (B.atlas t s).chartLevel I y ≤ ⟨s',h⟩
  base : ∀ t, @Homeomorph ↥(D.X.obj t) (FloerModuli (simplex t) (minus t) (plus t))
    inferInstance (gromovTopology (package t ∅).data.md.old.graph)
  empty : ∀ t s (x : FA.CornerSpace D.toFlowCategoryDiagram t s),
    ∃ (b : StableRevisedThickened (∅ : Finset (FloerThickeningIndex U (simplex t) (minus t) (plus t))))
      (hb : b.1.2.emptyUnthickened.IsStable),
      (chart t s ∅ ((B.atlas t s).atlas.base x)).val =
        Quot.mk _ b ∧ base t x.val = StableTrajectory.mk b.1.2.emptyUnthickened hb
  rotation : ∀ t, @EQ.Rotation (FloerModuli (simplex t) (minus t) (plus t))
    (gromovTopology (package t ∅).data.md.old.graph)
  rotation_actual : ∀ t, IsFloerModuliRotation (package t ∅).data.md.old.graph (rotation t)
  fixed_cylinders : ∀ t, FixedFloerCylinderStatement (package t ∅).data.md.old.graph (rotation t)
  morse_homeo : ∀ t, FixedMorseHomeomorphismStatement J₀ f (vertexLabels t)
    (package t ∅).data.md.old.graph (rotation t)

def MorseRevisedBReadout.baseEquiv {J₀ : MC.CompatibleJ M} {f : X → ℝ}
    (R : MorseRevisedBReadout U B J₀ f) (t : FA.FlowTriple P) :
    ↥(D.X.obj t) ≃ FloerModuli (R.simplex t) (R.minus t) (R.plus t) := by
  letI : TopologicalSpace (FloerModuli (R.simplex t) (R.minus t) (R.plus t)) :=
    gromovTopology (R.package t ∅).data.md.old.graph
  exact (R.base t).toEquiv

def MorseRevisedBReadout.baseAct {J₀ : MC.CompatibleJ M} {f : X → ℝ}
    (R : MorseRevisedBReadout U B J₀ f) (t : FA.FlowTriple P)
    (r : Circle) (x : FloerModuli (R.simplex t) (R.minus t) (R.plus t)) :
    FloerModuli (R.simplex t) (R.minus t) (R.plus t) := by
  letI : TopologicalSpace (FloerModuli (R.simplex t) (R.minus t) (R.plus t)) :=
    gromovTopology (R.package t ∅).data.md.old.graph
  exact (R.rotation t).act r x

/-- An exact subatlas inclusion at every closed stratum. The selected
labels are precisely the invariant divisors of the actual B readout;
the comparison homeomorphisms preserve all atlas coordinates, group
actions, regular loci, transitions and boundaries via FA.IsRestriction. -/
structure InvariantSubatlasInclusion {J₀ : MC.CompatibleJ M} {f : X → ℝ}
    (R : MorseRevisedBReadout U B J₀ f) (A : FA.EquivariantCornerAtlas D) where
  includeLabel : ∀ t s, FA.cornerIndex D.toFlowCategoryDiagram A.index t s →
    FA.cornerIndex D.toFlowCategoryDiagram B.index t s
  range_eq : ∀ t s, Set.range (includeLabel t s) =
    {a | InvariantRevisedLabel (R.label t s a)}
  chart : ∀ t s (I : Finset (FA.cornerIndex D.toFlowCategoryDiagram A.index t s)),
    (A.atlas t s).atlas.charts.space I ≃ₜ
      (B.atlas t s).atlas.charts.space (I.image (includeLabel t s))
  isRestriction : ∀ t s,
    FA.IsRestriction (A.atlas t s).atlas.toPre (B.atlas t s).atlas.toPre
      (includeLabel t s) (fun x y => x = y) (chart t s)
  level_eq : ∀ t s I y,
    (B.atlas t s).chartLevel _ (chart t s I y) = (A.atlas t s).chartLevel I y
  restr : ∀ t (s s' : D.X.Strata t) (h : s ≤ s')
    (I : Finset (FA.cornerIndex D.toFlowCategoryDiagram A.index t s'))
    (y : (A.atlas t s').atlas.charts.space I)
    (hy : (A.atlas t s').chartLevel I y ≤ ⟨s,h⟩)
    (hy' : (B.atlas t s').chartLevel _ (chart t s' I y) ≤ ⟨s,h⟩),
    HEq (chart t s _ (A.identification.restr t s s' h I ⟨y,hy⟩))
      (B.identification.restr t s s' h (I.image (includeLabel t s')) ⟨chart t s' I y,hy'⟩)
  face : ∀ {T V : FA.FlowTriple P} (d : FA.FaceDatum T V) s I y,
    HEq (chart T (FA.faceStratum D.X d s) _ (A.identification.face d s I y))
      (B.identification.face d s (I.image (includeLabel V s)) (chart V s I y))
  prod : ∀ {T V W : FA.FlowTriple P} (d : FA.ProdDatum T V W) s u I J x y,
    HEq (chart T (FA.prodStratum D.X d s u) _ (A.identification.prod d s u I J (x,y)))
      (B.identification.prod d s u (I.image (includeLabel V s)) (J.image (includeLabel W u))
        (chart V s I x,chart W u J y))
  cap : ∀ g t s I y,
    HEq (chart (D.gen.triple g t) (D.strataAct g s) _ (A.chartAct g t s I y))
      (B.chartAct g t s (I.image (includeLabel t s)) (chart t s I y))

namespace InvariantSubatlasInclusion
variable {U B} {J₀ : MC.CompatibleJ M} {f : X → ℝ}
  {R : MorseRevisedBReadout U B J₀ f} {A : FA.EquivariantCornerAtlas D}
  (S : InvariantSubatlasInclusion U B R A)

/-- The B chart selected by an A chart. -/
abbrev selected (t : FA.FlowTriple P) (s : D.X.Strata t)
    (I : Finset (FA.cornerIndex D.toFlowCategoryDiagram A.index t s)) :=
  (I.image (S.includeLabel t s)).image (R.label t s)

/-- Every selected finite set is made from actual invariant B labels. -/
theorem selected_invariant (t : FA.FlowTriple P) (s : D.X.Strata t)
    (I : Finset (FA.cornerIndex D.toFlowCategoryDiagram A.index t s)) :
    InvariantRevisedSet (S.selected t s I) := by
  intro α
  obtain ⟨a,ha,he⟩ := Finset.mem_image.mp α.property
  obtain ⟨b,hb,hba⟩ := Finset.mem_image.mp ha
  have hmem : a ∈ Set.range (S.includeLabel t s) := ⟨b,hba⟩
  rw [S.range_eq] at hmem
  change InvariantRevisedLabel (R.label t s a) at hmem
  rw [← he]
  exact hmem

/-- Circle action on every selected chart is the actual B
postcomposition through the two comparison homeomorphisms.
The obstruction coordinates are unchanged by the explicit
representative comparison, rather than a separately chosen action. -/
def CircleReadout (C : EQ.CircleFlowStructure D A) : Prop :=
  (∀ (t : FA.FlowTriple P) (r : Circle) (x : ↥(D.X.obj t)),
    R.baseEquiv U B t ((C.rotation t).act r x) =
      R.baseAct U B t r (R.baseEquiv U B t x)) ∧
  ∀ t s I, ∃ a : RevisedCircleAction (R.package t (S.selected t s I)).data.md,
    IsRevisedCircleRotation (R.package t (S.selected t s I)).data.md a ∧
    ∀ r y,
      (R.chart t s _ (S.chart t s I ((C.atlasCircle t s).chart I |>.act r y))).val =
        a.act r (R.chart t s _ (S.chart t s I y)).val

end InvariantSubatlasInclusion

/-- Construction obligations of Def.10.6.3. Input is the actual
non-equivariant revised B readout, not an already-existing S¹
subatlas or closed partition. The output is a legitimate equivariant
corner atlas and its actual circle data. Covering uses invariant
regular lifts of every stable trajectory. -/
def MorseInvariantAtlasStatement {J₀ : MC.CompatibleJ M} {f : X → ℝ}
    (R : MorseRevisedBReadout U B J₀ f) : Prop :=
  (∀ t, RevisedInvariantCoverStatement (R.package t)) →
  ∃ (A : FA.EquivariantCornerAtlas D)
    (S : InvariantSubatlasInclusion U B R A)
    (C : MorseCircleLocalizationData D A),
    S.CircleReadout C.circle ∧ C.Coefficients ℚ ∧
    (∀ t s (x : FA.CornerSpace D.toFlowCategoryDiagram t s),
      ∃ (I : Finset (FA.cornerIndex D.toFlowCategoryDiagram A.index t s))
        (y : (A.atlas t s).atlas.charts.space I),
        y ∈ (A.atlas t s).atlas.charts.reg I ∧
        GA.Foot (A.atlas t s).atlas.transitions ∅ I y ((A.atlas t s).atlas.base x)) ∧
    A.toCornerAtlas.LocalModelStatement ∧ A.toCornerAtlas.OrientationDataStatement ∧
    (∀ t, ∀ x : ↥(D.X.obj t), x ∈ (C.partition.pieces t).pieceZero ↔
      ∃ b : StableTrajectory (R.simplex t) (R.minus t) (R.plus t),
        StableTrajectory.mk b.1.2 b.property = R.baseEquiv U B t x ∧
        b.1.2.tree.nBubble = 0 ∧ ∀ i, MorseMainComponent b.1.2 i) ∧
    Nonempty (FA.CornerAtlas.EquivariantCoherentOrientation D A)


/-- The intended global result is in the same small autonomous
Morse-Smale regime as the geometric covering. We do not assert the
fixed branch openness/regularity theorem for arbitrary autonomous H. -/
def SmallMorseInvariantAtlasStatement (J₀ : MC.CompatibleJ M) (H₀ : X → ℝ) : Prop :=
  ∀ F : MC.GradientFlow J₀ H₀, MC.IsMorseSmale F →
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) δ,
      ∀ R : MorseRevisedBReadout U B J₀ (smallMorse H₀ ε),
        MorseInvariantAtlasStatement U B R

end Readout
end ImplicitAtlas.Full.HF
end
