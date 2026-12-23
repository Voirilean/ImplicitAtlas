import ImplicitAtlas.Specs.Full.HF.MorseFixedBranch
import ImplicitAtlas.Specs.Full.HF.MorseRevisedThickening
import ImplicitAtlas.Specs.Full.HF.MorseRevisedRegularity
import ImplicitAtlas.Specs.Full.HF.MorseEquivariantSubatlas
import ImplicitAtlas.Impl.Full.HF.MorseFixedBranch.Basic
import ImplicitAtlas.Impl.Full.HF.MorseRevisedThickening.Basic
import ImplicitAtlas.Impl.Full.HF.MorseRevisedRegularity.Basic
import ImplicitAtlas.Impl.Full.HF.MorseRevisedRegularity.Compatibility
import ImplicitAtlas.Impl.Full.HF.MorseEquivariantSubatlas.Partition
import ImplicitAtlas.Impl.Full.HF.MorseEquivariantSubatlas.Basic
import ImplicitAtlas.Impl.Full.HF.MorseEquivariantSubatlas.Atlas

/-! Pardon §10.5–10.6: the four HF06 subcards in one public entry
point. The geometry and the analytic realization are obligations,
not proved by reexporting the modules. The local contracts below use
the same revised B family for the regularity and invariant covering.
The global Type-0 flow-category readout and the actual S¹ subatlas
are as in HF06-D. No old/new Floer equivalence is asserted. -/
noncomputable section
open scoped Classical Topology Manifold
namespace ImplicitAtlas.Full.HF

section Local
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
  {n : ℕ} {σ : AN.FloerHamiltonianSimplex M.symp n}
  {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}

/-- The actual inclusion of A into B and the same forgetful squares
transport the genuine regular loci. The comparison is a conclusion,
not a freely supplied embedding of unrelated spaces. -/
def HF06OldAtlasComparison
    (P : ∀ J : Finset (FloerThickeningIndex U σ γm γp), RevisedPackageBundle J)
    (A : ∀ J : Finset (FloerThickeningIndex U σ γm γp),
      RegularPackage J (P J).coeffSpace) : Prop :=
  ∃ ι : ∀ J : Finset (FloerThickeningIndex U σ γm γp),
      ThickenedModuli J → RevisedThickenedModuli J,
    (∀ J, (A J).md = (P J).data.md.old ∧
      IsRevisedOldEmbedding (P J).data (ι J) ∧
      ∀ st, RevisedAdmissibleFor J st →
        RevisedOldRegularityStatement (A J) (P J).data st (ι J)) ∧
    ∀ J J' (h : J ⊆ J'),
      ∃ (ψ : ↥(thickenedFootprint h) → ThickenedModuli J)
        (ψ' : ↥(revisedThickenedFootprint h) → RevisedThickenedModuli J),
        IsThickenedForgetMap h ψ ∧ IsRevisedThickenedForgetMap h ψ' ∧
          OldAtlasForgetCompatibility h (ι J) (ι J') ψ ψ'

 /-- The actual zero-index B comparison with the ordinary solved
Floer quotient, equivariant for the two very same rotations. -/
def HF06EmptyRotationComparison
    (P : RevisedPackageBundle (∅ : Finset (FloerThickeningIndex U σ γm γp)))
    (a : @EQ.Rotation (FloerModuli σ γm γp) (gromovTopology P.data.md.old.graph))
    (b : RevisedCircleAction P.data.md) : Prop := by
  letI := revisedThickenedModuliTopology P.data.md
  letI := gromovTopology (σ := σ) (γm := γm) (γp := γp) P.data.md.old.graph
  exact ∃ e : RevisedThickenedModuli (∅ : Finset (FloerThickeningIndex U σ γm γp)) ≃ₜ FloerModuli σ γm γp,
    (∀ x : StableRevisedThickened (∅ : Finset (FloerThickeningIndex U σ γm γp)),
      ∃ hx : x.1.2.emptyUnthickened.IsStable,
        e (Quot.mk _ x) = StableTrajectory.mk x.1.2.emptyUnthickened hx) ∧
    ∀ r x, e (b.act r x) = a.act r (e x)

/-- One genuine quotient action for each finite invariant index set.
The actual forgetful maps commute with these very actions. -/
def HF06InvariantFamily
    (P : ∀ J : Finset (FloerThickeningIndex U σ γm γp), RevisedPackageBundle J)
    (a₀ : @EQ.Rotation (FloerModuli σ γm γp) (gromovTopology (P ∅).data.md.old.graph)) : Prop :=
  ∃ a : ∀ (J : Finset (FloerThickeningIndex U σ γm γp)), InvariantRevisedSet J →
        RevisedCircleAction (P J).data.md,
    HF06EmptyRotationComparison (P ∅) a₀ (a ∅ (by intro α; exact (Finset.not_mem_empty α.val α.property).elim)) ∧
    (∀ J h, IsRevisedCircleRotation (P J).data.md (a J h) ∧
      (∀ r st x, (a J h).act r x ∈ revisedStratumSet J st ↔ x ∈ revisedStratumSet J st) ∧
      ∀ r st (x : RevisedStratumSpace J st) (hx : (a J h).act r x.val ∈ revisedStratumSet J st),
        (⟨(a J h).act r x.val,hx⟩ : RevisedStratumSpace J st) ∈ revisedRegularSet (P J).data st ↔
          x ∈ revisedRegularSet (P J).data st) ∧
    ∀ J J' (h : J ⊆ J') (h' : InvariantRevisedSet J'),
      ∃ (hr : IsRevisedCircleRotation (P J').data.md (a J' h'))
        (ψ : ↥(revisedThickenedFootprint h) → RevisedThickenedModuli J),
        IsRevisedThickenedForgetMap h ψ ∧
          RevisedCircleForgetSquare h (a J (InvariantRevisedSet.mono h h')) (a J' h') hr ψ

/-- The local conclusions of §§10.5–10.6 over ONE actual package
family. In particular the invariant covering uses the genuine B
regularity of the family on which (10.6.1) is required, rather than
another independent family. The HF06-C orientation comparison with A
and the Morse model requires its geometric comparison readouts
(RevisedOldOrientationAgreement / RevisedMorseOrientationAgreement);
these are additional obligations, not proved by this conjunction. -/
def HF06LocalContracts (J₀ : MC.CompatibleJ M) (f : X → ℝ)
    (V : MorseVertexLabeling f σ) (gp gq : ℤ)
    (P : ∀ J : Finset (FloerThickeningIndex U σ γm γp), RevisedPackageBundle J) : Prop :=
  (∀ J, RevisedMetricFaithful J (P J).data.md) ∧
  RevisedRegularityStatement P gp gq ∧
  (∀ J, RevisedAnalyticRealization (P J).data ∧ RevisedOrientationStatement (P J).data gp gq) ∧
  InvariantDomainStabilizationStatement (σ := σ) (γm := γm) (γp := γp) ∧
  InvariantStabilizingPointStatement (σ := σ) (γm := γm) (γp := γp) ∧
  RevisedInvariantCoverStatement P ∧ RevisedMorseAlreadyRegular (P ∅) ∧
  RevisedEmptyIdentificationStatement (P ∅).data.md ∧
  ∃ A : ∀ J : Finset (FloerThickeningIndex U σ γm γp), RegularPackage J (P J).coeffSpace,
    HF06OldAtlasComparison P A ∧
    ∃ a : @EQ.Rotation (FloerModuli σ γm γp) (gromovTopology (P ∅).data.md.old.graph),
      IsFloerModuliRotation (P ∅).data.md.old.graph a ∧
      FixedFloerCylinderStatement (P ∅).data.md.old.graph a ∧
      FixedMorseHomeomorphismStatement J₀ f V (P ∅).data.md.old.graph a ∧
      FixedBranchRegularity (P ∅).data.md.old.graph a (A ∅).linearization ∧
      FixedBranchCornerComparison J₀ f V (P ∅).data.md.old.graph a (A ∅).linearization ∧
      @MorseFixedBranchResult (FloerModuli σ γm γp) (gromovTopology (P ∅).data.md.old.graph)
        a (emptyThickeningRegularLocus (A ∅).linearization) ∧
      HF06InvariantFamily P a

/-- The normalized grade of a capped critical point. The cap shift is
the actual HF02 Chern period, after the comparison with the AN cap
model. That comparison must be supplied geometrically: it is not
inferred just from existence of a group isomorphism. -/
def HF06MorseGrade (H₀ : X → ℝ) (D : DiskChain) (x : X)
    (c : sphereGroup D x →+ ℤ) (capIso : capChangeGroup X ≃+ sphereGroup D x)
    (f : X → ℝ) (V : MorseVertexLabeling f σ) (v : Fin (n+1)) (p : σ.Orbit v) : ℤ :=
  (MC.morseIndex E H₀ (V.label v p).1.val : ℤ) + 2*c (capIso (V.label v p).2)

/-- Small autonomous Morse formula and the actual cap-model
comparison, simultaneously. The comparison maps HF02 disks to
the AN triangular disks by toANOrbit, preserves actual recapping,
and identifies both coordinates of the generator. This prevents
an arbitrary cap-group automorphism from changing the Chern grade. -/
def HF06SmallMorseLocalStatement [ConnectedSpace X]
    (U : ∀ r, 1 ≤ r → AN.FloerUniversalCurve r (Bm r) (Cm r) (IBm r) (ICm r))
    (J₀ : MC.CompatibleJ M) (H₀ : X → ℝ) : Prop :=
  ∀ F : MC.GradientFlow J₀ H₀, MC.IsMorseSmale F → MC.IsMorse E H₀ →
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) δ,
      ∃ (H : Hamiltonian M) (flow : Flow H),
        AutonomousMorseInput (smallMorse H₀ ε) H flow ∧
        ∀ (D : DiskChain) (x : X) (c : sphereGroup D x →+ ℤ), ChernPeriod D M c →
          ∀ (T : TriangleChart) (hT : TriangleStatement X),
            ∃ (capIso : capChangeGroup X ≃+ sphereGroup D x)
              (e : P_H D H x ≃ morseGenerator
                {p | p ∈ MC.criticalLocus E (smallMorse H₀ ε) ∧ Joined x p} (sphereGroup D x)),
              (∀ p, p.val.base.loop = fun _ => (e p).1.val) ∧
              (∀ p, (e p).2 = 0 → ∃ u : Cap p.val.base.loop,
                capClass D u = p.val.cap ∧ ∀ z : CappingDisk, u.val z = (e p).1.val) ∧
              (∀ a p q, Recaps D a p.val q.val ↔
                (e p).1 = (e q).1 ∧ (e q).2 = a + (e p).2) ∧
              (∀ (a : capChangeGroup X) (p q : P_H D H x), Recaps D (capIso a) p.val q.val ↔
                Recapped a (toANOrbit D T hT p) (toANOrbit D T hT q)) ∧
              (∀ p, conleyZehnder D flow p
                ((MC.morseIndex E H₀ (e p).1.val : ℤ) + 2*c (e p).2)) ∧
              ∀ (n : ℕ) (σ : AN.FloerHamiltonianSimplex M.symp n),
                IsAutonomousSimplex J₀ (smallMorse H₀ ε) σ →
                ∃ (V : MorseVertexLabeling (smallMorse H₀ ε) σ)
                  (orbit : ∀ v, σ.Orbit v ≃ P_H D H x),
                  (∀ v p, HEq p (toANOrbit D T hT (orbit v p)) ∧
                    (V.label v p).1.val = (e (orbit v p)).1.val ∧
                    capIso (V.label v p).2 = (e (orbit v p)).2) ∧
                  ∀ (γm : σ.Orbit 0) (γp : σ.Orbit (Fin.last n)),
                    let gp := HF06MorseGrade H₀ D x c capIso (smallMorse H₀ ε) V 0 γm
                    let gq := HF06MorseGrade H₀ D x c capIso (smallMorse H₀ ε) V (Fin.last n) γp
                    ∃ P : ∀ J : Finset (FloerThickeningIndex U σ γm γp), RevisedPackageBundle J,
                      HF06LocalContracts J₀ (smallMorse H₀ ε) V gp gq P


/-- The global assembly over the point. The input is the actual
autonomous generator comparison of HF02/HF06-A, including its
triangle-cap/recapping normalization. The underlying diagram,
its revised atlas B, and the invariant subatlas are outputs.
The grade and action on its vertices are fixed by the actual
Conley--Zehnder and actionValue predicates, and the same B
packages satisfy the local contracts. The construction statement
is used in the small regime of the preceding definition. -/
def HF06PointAtlasSpecification
    (U : ∀ r, 1 ≤ r → AN.FloerUniversalCurve r (Bm r) (Cm r) (IBm r) (ICm r))
    (Z : FA.SimpBase.{0}) (J₀ : MC.CompatibleJ M) (f : X → ℝ)
    (Ham : Hamiltonian M) (flow : Flow Ham) (D : DiskChain) (x : X)
    (T : TriangleChart) (hT : TriangleStatement X)
    (c : sphereGroup D x →+ ℤ) (area : sphereGroup D x →+ ℝ)
    (capIso : capChangeGroup X ≃+ sphereGroup D x)
    (e : P_H D Ham x ≃ morseGenerator
      {p | p ∈ MC.criticalLocus E f ∧ Joined x p} (sphereGroup D x)) : Prop :=
  (∀ n, Nonempty (Unique (Z.cell n))) →
  AutonomousMorseInput f Ham flow → ChernPeriod D M c → AreaPeriod D M area →
  (∀ (a : capChangeGroup X) (p q : P_H D Ham x),
    Recaps D (capIso a) p.val q.val ↔ Recapped a (toANOrbit D T hT p) (toANOrbit D T hT q)) →
  (∀ p, p.val.base.loop = fun _ => (e p).1.val) →
  (∀ a p q, Recaps D a p.val q.val ↔
    (e p).1 = (e q).1 ∧ (e q).2 = a + (e p).2) →
  ∃ (P : FA.Generators.{0,0} Z.toSemiBase)
    (G : FA.EquivariantFlowCategoryDiagram Z.toSemiBase P (Multiplicative (capChangeGroup X)))
    (B : FA.EquivariantCornerAtlas G)
    (R : MorseRevisedBReadout U B J₀ f)
    (orbit : ∀ v : Z.cell 0, P.gen v ≃ P_H D Ham x),
      (∀ v p, conleyZehnder D flow (orbit v p) (P.grade v p) ∧
        actionValue D (orbit v p) (P.action v p)) ∧
      (∀ g, G.gen.gr g = 2*c (capIso (Multiplicative.toAdd g)) ∧
        G.gen.a g = area (capIso (Multiplicative.toAdd g))) ∧
      (∀ g v p, Recaps D (capIso (Multiplicative.toAdd g))
        (orbit v p).val (orbit v (G.gen.act v g p)).val) ∧
      (∀ g, R.capGroup g = g) ∧
      (∀ t,
        let p := orbit (Z.toSemiBase.vertex t.σ) t.p
        let q := orbit (Z.toSemiBase.lastVertex t.σ) t.q
        HEq (R.minus t) (toANOrbit D T hT p) ∧
        HEq (R.plus t) (toANOrbit D T hT q) ∧
        ((R.vertexLabels t).label 0 (R.minus t)).1.val = (e p).1.val ∧
        capIso ((R.vertexLabels t).label 0 (R.minus t)).2 = (e p).2 ∧
        ((R.vertexLabels t).label (Fin.last t.n) (R.plus t)).1.val = (e q).1.val ∧
        capIso ((R.vertexLabels t).label (Fin.last t.n) (R.plus t)).2 = (e q).2 ∧
        HF06LocalContracts J₀ f (R.vertexLabels t)
          (P.grade (Z.toSemiBase.vertex t.σ) t.p)
          (P.grade (Z.toSemiBase.lastVertex t.σ) t.q) (R.package t)) ∧
      MorseInvariantAtlasStatement U B R


/-- The global construction has the same small positive scale
quantifier. The componentwise cap/period normalization is actually
matched before asking for the geometric point atlas. -/
def HF06SmallPointAtlasStatement [ConnectedSpace X]
    (U : ∀ r, 1 ≤ r → AN.FloerUniversalCurve r (Bm r) (Cm r) (IBm r) (ICm r))
    (Z : FA.SimpBase.{0}) (J₀ : MC.CompatibleJ M) (H₀ : X → ℝ) : Prop :=
  (∀ n, Nonempty (Unique (Z.cell n))) →
  ∀ F : MC.GradientFlow J₀ H₀, MC.IsMorseSmale F → MC.IsMorse E H₀ →
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) δ,
      ∃ (Ham : Hamiltonian M) (flow : Flow Ham),
        AutonomousMorseInput (smallMorse H₀ ε) Ham flow ∧
        ∀ (D : DiskChain) (x : X) (c : sphereGroup D x →+ ℤ) (area : sphereGroup D x →+ ℝ),
          ChernPeriod D M c → AreaPeriod D M area →
          ∀ (T : TriangleChart) (hT : TriangleStatement X),
          ∃ (capIso : capChangeGroup X ≃+ sphereGroup D x)
            (e : P_H D Ham x ≃ morseGenerator
              {p | p ∈ MC.criticalLocus E (smallMorse H₀ ε) ∧ Joined x p} (sphereGroup D x)),
            (∀ p, p.val.base.loop = fun _ => (e p).1.val) ∧
            (∀ p, (e p).2 = 0 → ∃ u : Cap p.val.base.loop,
              capClass D u = p.val.cap ∧ ∀ z : CappingDisk, u.val z = (e p).1.val) ∧
            (∀ a p q, Recaps D a p.val q.val ↔
              (e p).1 = (e q).1 ∧ (e q).2 = a + (e p).2) ∧
            (∀ (a : capChangeGroup X) (p q : P_H D Ham x),
              Recaps D (capIso a) p.val q.val ↔ Recapped a (toANOrbit D T hT p) (toANOrbit D T hT q)) ∧
            (∀ p, conleyZehnder D flow p
              ((MC.morseIndex E H₀ (e p).1.val : ℤ) + 2*c (e p).2)) ∧
            HF06PointAtlasSpecification U Z J₀ (smallMorse H₀ ε) Ham flow D x T hT c area capIso e

end Local
end ImplicitAtlas.Full.HF
end
