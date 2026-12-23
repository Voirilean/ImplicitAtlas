import ImplicitAtlas.Specs.Full.HF.MorseRevisedRegularity
import ImplicitAtlas.Impl.Full.HF.MorseRevisedRegularity.Compatibility
import ImplicitAtlas.Specs.Full.EQ.FlowLocalization

/-! Pardon Definitions 10.6.1, 10.6.3, Lemma 10.6.4 and §8.7.
Invariant divisors select the labels of the revised B atlas. Circle
rotation acts on the actual curve maps and not on coefficients;
no circle invariance of the perturbation family λ is required. -/
noncomputable section
open scoped Classical Manifold ContDiff Topology
namespace ImplicitAtlas.Full.HF

/-- The divisor is literally independent of the circle coordinate. -/
def invariantDivisor {M P : Type} (D : Set (M × LoopCircle × P)) : Prop :=
  ∀ (m : M) (p : P) (z w : LoopCircle), (m,z,p) ∈ D ↔ (m,w,p) ∈ D

def invariantRevisedIndices {ι M P : Type} (D : ι → Set (M × LoopCircle × P)) : Set ι :=
  {i | invariantDivisor (D i)}

/-- Invariant divisors are exactly inverse images of sets in M × P. -/
theorem invariantDivisor_iff_pullback {M P : Type} (D : Set (M × LoopCircle × P)) :
    invariantDivisor D ↔ ∃ D₀ : Set (M × P), D = (fun x => (x.1,x.2.2)) ⁻¹' D₀ := by
  constructor
  · intro h
    let z₀ : LoopCircle := circleModel 1
    refine ⟨{x | (x.1,z₀,x.2) ∈ D}, ?_⟩
    ext x
    exact h x.1 x.2.2 x.2.1 z₀
  · rintro ⟨D₀,rfl⟩ m p z w
    rfl

/-- The precise target data, with the same E and B in every field.
The two pieces are the actual fixed locus and its almost-free
complement, not an unrelated closed partition. -/
structure MorseCircleLocalizationData {Z : FA.SimpBase.{0}}
    {P : FA.Generators.{0,0} Z.toSemiBase} {H : Type} [Group H]
    (E : FA.EquivariantFlowCategoryDiagram Z.toSemiBase P H)
    (B : FA.EquivariantCornerAtlas E) where
  circle : EQ.CircleFlowStructure E B
  partition : EQ.ClosedFlowPartition circle
  fixed_eq : ∀ (t : FA.FlowTriple P) (x : ↥(E.X.obj t)),
    x ∈ (partition.pieces t).pieceZero ↔ ∀ r : Circle, (circle.rotation t).act r x = x

namespace MorseCircleLocalizationData
variable {Z : FA.SimpBase.{0}} {P : FA.Generators.{0,0} Z.toSemiBase}
  {H : Type} [Group H] {E : FA.EquivariantFlowCategoryDiagram Z.toSemiBase P H}
  {B : FA.EquivariantCornerAtlas E} (C : MorseCircleLocalizationData E B)

theorem moving_iff (t : FA.FlowTriple P) (x : ↥(E.X.obj t)) :
    x ∈ (C.partition.pieces t).pieceOne ↔ ∃ r : Circle, (C.circle.rotation t).act r x ≠ x := by
  rw [← not_forall, ← C.fixed_eq t x]
  change (C.partition.pieces t).side x = true ↔ ¬ (C.partition.pieces t).side x = false
  cases (C.partition.pieces t).side x <;> simp

/-- The localization hypotheses impose units only on the almost-free
part, not on the infinite circle stabilizers of fixed points. -/
def Coefficients (R : Type) [CommRing R] : Prop :=
  (∀ t s, GA.UnitsAt (B.atlas t s).atlas.lab R) ∧
    ∀ t, EQ.orbitUnits R (C.circle.rotation t) (C.partition.pieces t).pieceOne

end MorseCircleLocalizationData

section Geometry
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {B : Type} [TopologicalSpace B] {I : ModelWithCorners ℝ E B}
  {M : Type} [TopologicalSpace M] [ChartedSpace B M]
  {Bm Cm : ℕ → Type} [∀ r, TopologicalSpace (Bm r)] [∀ r, TopologicalSpace (Cm r)]
  {EBm : ℕ → Type} [∀ r, NormedAddCommGroup (EBm r)] [∀ r, NormedSpace ℝ (EBm r)]
  {HBm : ℕ → Type} [∀ r, TopologicalSpace (HBm r)]
  {ECm : ℕ → Type} [∀ r, NormedAddCommGroup (ECm r)] [∀ r, NormedSpace ℝ (ECm r)]
  {HCm : ℕ → Type} [∀ r, TopologicalSpace (HCm r)]
  {IBm : ∀ r, ModelWithCorners ℝ (EBm r) (HBm r)} {ICm : ∀ r, ModelWithCorners ℝ (ECm r) (HCm r)}
  [∀ r, ChartedSpace (HBm r) (Bm r)] [∀ r, ChartedSpace (HCm r) (Cm r)]
  {U : ∀ r, 1 ≤ r → AN.FloerUniversalCurve r (Bm r) (Cm r) (IBm r) (ICm r)}
  {symp : AN.SymplecticStructure I M} {n : ℕ} {σ : AN.FloerHamiltonianSimplex symp n}
  {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
  {J J' : Finset (FloerThickeningIndex U σ γm γp)} {k : ℕ}

/-- The actual AN divisor in the same circle model as the locked
predicate; no information about its M or simplex coordinates changes. -/
def InvariantFloerDivisor {m : ℕ} (D : AN.FloerCornerSubmanifold I M m) : Prop :=
  invariantDivisor {z : M × LoopCircle × (Fin m → ℝ) |
    (z.1,circleModel.symm z.2.1,z.2.2) ∈ D.carrier}

theorem invariantFloerDivisor_iff {m : ℕ} (D : AN.FloerCornerSubmanifold I M m) :
    InvariantFloerDivisor D ↔ ∀ (x : M) (p : Fin m → ℝ) (z w : Circle),
      (x,z,p) ∈ D.carrier ↔ (x,w,p) ∈ D.carrier := by
  constructor
  · intro h x p z w
    simpa [InvariantFloerDivisor,invariantDivisor] using h x p (circleModel z) (circleModel w)
  · intro h x p z w
    exact h x p (circleModel.symm z) (circleModel.symm w)

/-- B index selection depends ONLY on D, not on the representation
or on λ. In particular this is not the first attempt A^{S¹}. -/
def InvariantRevisedLabel (α : FloerThickeningIndex U σ γm γp) : Prop :=
  InvariantFloerDivisor α.datum.core.D

def InvariantRevisedSet (J : Finset (FloerThickeningIndex U σ γm γp)) : Prop :=
  ∀ α : J, InvariantRevisedLabel α.val

theorem InvariantRevisedSet.mono (h : J ⊆ J') (h' : InvariantRevisedSet J') :
    InvariantRevisedSet J :=
  fun α => h' ⟨α.val,h α.property⟩

/-- The actual intersections of a whole stable trajectory with a
potential invariant divisor of Definition 10.3.1(i). -/
def invariantIntersectionSet (a : FloerTrajectory σ γm γp k)
    (D : AN.FloerCornerSubmanifold I M n) : Set a.tree.Preimage :=
  {q | a.building.trajectoryMap q ∈ D.carrier}

/-- Lemma 10.6.4. A divisor, not an arbitrary subset, exists with
finitely many exact marked intersections, smoothness, transversality
and essential-boundary avoidance as in Def. 10.3.2(iv). Every remaining
unstable component is a genuine circle-independent main cylinder.
The mark count may be zero when the curve needs no stabilization. -/
def InvariantDomainStabilizationStatement : Prop :=
  ∀ (k : ℕ) (a : FloerTrajectory σ γm γp k), a.IsStable →
    ∃ (D : AN.FloerCornerSubmanifold I M n) (r : ℕ) (pts : Fin r → a.tree.Preimage),
      InvariantFloerDivisor D ∧ Function.Injective pts ∧
      Set.range pts = invariantIntersectionSet a D ∧
      (∀ q ∈ invariantIntersectionSet a D, a.tree.IsSmoothPoint q) ∧
      (∀ q ∈ invariantIntersectionSet a D,
        LinearMap.range (mfderiv 𝓘(ℝ, ℂ) (AN.floerAmbientModel I n)
          (fun z : AN.RiemannSphere =>
            a.building.trajectoryMap (q.1,z)) q.2).toLinearMap ⊔
        D.tangent (a.building.trajectoryMap q) = ⊤) ∧
      closure (Set.range (a.building.trajectoryMap)) ∩
        D.essBoundary = ∅ ∧
      (∀ c : a.tree.Branch, markedSpecialCount a.tree pts c < 3 →
        a.building.IsMorseMain c)

/-- The geometric reason for the invariant divisor construction:
after dropping the angular coordinate, a non-Morse unstable component
has a point where the remaining map has injective differential. This
is the analytic/rank-one argument of Lemma 10.6.4, not an assumption on D. -/
def InvariantStabilizingPointStatement : Prop :=
  ∀ (k : ℕ) (a : FloerTrajectory σ γm γp k), a.IsStable →
    ∀ c : a.tree.Branch,
      markedSpecialCount a.tree (fun i : Fin 0 => Fin.elim0 i) c < 3 →
      ¬ a.building.IsMorseMain c →
      ∃ (z : AN.RiemannSphere), a.tree.IsSmoothPoint (c,z) ∧
        Function.Injective (mfderiv 𝓘(ℝ, ℂ) (I.prod 𝓘(ℝ, Fin n → ℝ))
          (fun x : AN.RiemannSphere =>
            let y := a.building.trajectoryMap (c,x)
            (y.1,y.2.2)) z)

/-- Rotation of actual raw B geometry. The cylinder coordinate, not
the map into M, is rotated. The marked domain quotient, stabilized
fibre and all coefficients must remain the very same data. -/
structure RotatedRevisedTrajectory (r : Circle)
    (a b : RevisedThickenedTrajectory J k) where
  branch : a.traj.tree.Branch ≃ b.traj.tree.Branch
  piece : ∀ c, b.traj.tree.pieceOf (branch c) = a.traj.tree.pieceOf c
  main : ∀ i, branch (a.traj.tree.main i) = b.traj.tree.main i
  neg : ∀ i, b.traj.tree.negEnd i = a.traj.tree.negEnd i
  pos : ∀ i, b.traj.tree.posEnd i = a.traj.tree.posEnd i
  glue : ∀ p q : a.traj.tree.Preimage, a.traj.tree.GlueRel p q ↔
    b.traj.tree.GlueRel (branch p.1,p.2) (branch q.1,q.2)
  line : b.traj.line = a.traj.line
  orbit : HEq b.traj.building.orbit a.traj.building.orbit
  value : ∀ i c z, b.traj.building.map i (branch c) z = a.traj.building.map i c z
  angle : ∀ i c z, (b.traj.tree.cylinder i (branch c) z).1 =
    rotationAngle r + (a.traj.tree.cylinder i c z).1
  height : ∀ i c z, (b.traj.tree.cylinder i (branch c) z).2 =
    (a.traj.tree.cylinder i c z).2
  block : ∀ α c, c ∈ a.branches α ↔ branch c ∈ b.branches α
  unstable : ∀ α c, c ∈ a.unstable α ↔ branch c ∈ b.unstable α
  marks : ∀ α i, b.pts α i = (branch (a.pts α i).1,(a.pts α i).2)
  base : ∀ α, (b.ident α).base = (a.ident α).base
  point : ∀ (α : J) (q : a.traj.tree.Preimage) (h : q.1 ∈ a.branches α),
    (b.ident α).point ⟨(branch q.1,q.2),(block α q.1).mp h⟩ =
      (a.ident α).point ⟨q,h⟩
  coeff : ∀ α, b.coeff α = a.coeff α

/-- Universe-polymorphic rotation for the actual B quotient. The
analytic atlas chart is later read in Type 0 and transported to the
existing EQ.Rotation there. -/
structure RevisedCircleAction (md : RevisedMetricData J) where
  act : Circle → RevisedThickenedModuli J → RevisedThickenedModuli J
  continuous_act : letI := revisedThickenedModuliTopology md
    Continuous (fun z : Circle × RevisedThickenedModuli J => act z.1 z.2)
  act_one : ∀ x, act 1 x = x
  act_mul : ∀ r s x, act (r*s) x = act r (act s x)

/-- Actual quotient rotation admits postcomposed B representatives and
rotates the whole joint marked graph, not just the unmarked graph. -/
def IsRevisedCircleRotation (md : RevisedMetricData J) (A : RevisedCircleAction md) : Prop :=
  ∀ r (a : StableRevisedThickened J),
    ∃ (b : RevisedThickenedTrajectory J a.1.1) (hb : b.IsStable),
      Nonempty (RotatedRevisedTrajectory r a.1.2 b) ∧
      A.act r (Quot.mk _ a) = Quot.mk _ (⟨⟨a.1.1,b⟩,hb⟩ : StableRevisedThickened J) ∧
      b.traj.graph = rotateGraphPoint r '' a.1.2.traj.graph ∧
      ∀ α, b.toRevisedThickenedData.markedGraph α =
        (fun z => (rotateGraphPoint r z.1,z.2)) '' a.1.2.toRevisedThickenedData.markedGraph α

theorem revisedRotation_coeff {md : RevisedMetricData J} {A : RevisedCircleAction md}
    (H : IsRevisedCircleRotation md A) (r : Circle) (x : RevisedThickenedModuli J) :
    RevisedThickenedModuli.coeffSection J (A.act r x) = RevisedThickenedModuli.coeffSection J x := by
  obtain ⟨a,rfl⟩ := Quot.exists_rep x
  obtain ⟨b,hb,⟨m⟩,he,_,_⟩ := H r a
  rw [he]
  funext α
  exact m.coeff α

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

/-- True restriction to invariant labels, in the small autonomous
regime: regularity and boundary/stratum membership are preserved
and the genuine quotient action is constructed. -/
def RevisedCircleRotationStatement (P : RevisedRegularPackage J Z) : Prop := by
  exact InvariantRevisedSet J →
    ∃ A : RevisedCircleAction P.md, IsRevisedCircleRotation P.md A ∧
    (∀ r st x, A.act r x ∈ revisedStratumSet J st ↔ x ∈ revisedStratumSet J st) ∧
    (∀ r st (x : RevisedStratumSpace J st) (h : A.act r x.val ∈ revisedStratumSet J st),
      (⟨A.act r x.val,h⟩ : RevisedStratumSpace J st) ∈ revisedRegularSet P st ↔
        x ∈ revisedRegularSet P st)


/-- Zero complement is preserved by the actual rotation because
every obstruction coefficient is unchanged. -/
theorem revisedRotation_footprint_iff (h : J ⊆ J')
    {md : RevisedMetricData J'} {A : RevisedCircleAction md}
    (H : IsRevisedCircleRotation md A) (r : Circle) (x : RevisedThickenedModuli J') :
    A.act r x ∈ revisedThickenedFootprint h ↔ x ∈ revisedThickenedFootprint h := by
  change (∀ α : J', α.1 ∉ J → RevisedThickenedModuli.coeffSection J' (A.act r x) α = 0) ↔
    (∀ α : J', α.1 ∉ J → RevisedThickenedModuli.coeffSection J' x α = 0)
  rw [revisedRotation_coeff H]

/-- Compatibility of the genuine forgetful map with postcomposition.
The restriction domain is the same actual complementary zero fibre. -/
def RevisedCircleForgetSquare (h : J ⊆ J')
    {md : RevisedMetricData J} {md' : RevisedMetricData J'}
    (A : RevisedCircleAction md) (A' : RevisedCircleAction md')
    (H' : IsRevisedCircleRotation md' A')
    (ψ : ↥(revisedThickenedFootprint h) → RevisedThickenedModuli J) : Prop :=
  IsRevisedCircleRotation md A → IsRevisedThickenedForgetMap h ψ →
    ∀ r (x : ↥(revisedThickenedFootprint h)),
      ψ ⟨A'.act r x.val,(revisedRotation_footprint_iff h H' r x.val).mpr x.property⟩ =
        A.act r (ψ x)

/-- Compatibility with the exact B relabeling isomorphisms. It is
required of the quotient action with the given geometric twisted
representatives. -/
def RevisedCircleRelabelSquare {md : RevisedMetricData J}
    (A : RevisedCircleAction md)
    (g : (∀ α : J, α.1.datum.Γ) → (RevisedThickenedModuli J ≃ RevisedThickenedModuli J)) : Prop :=
  (∀ h (b : StableRevisedThickened J), ∃ a : StableRevisedThickened J,
      g h (Quot.mk _ b) = Quot.mk _ a ∧
      ∃ hk : a.1.1 = b.1.1,
        Nonempty (RevisedThickenedTrajectory.Twisted h b.1.2 (hk ▸ a.1.2))) →
  ∀ h r x, A.act r (g h x) = g h (A.act r x)

/-- Face equivariance on the actual representative-matching map
constructed in B/C. -/
def RevisedCircleFaceSquare {m : ℕ} (e : AN.FloerSimplex.Face m n)
    {τ : AN.FloerHamiltonianSimplex symp m} {γm' : τ.Orbit 0} {γp' : τ.Orbit (Fin.last m)}
    {K : Finset (FloerThickeningIndex U τ γm' γp')}
    (index : K ≃ J) {md : RevisedMetricData K} {md' : RevisedMetricData J}
    (A : RevisedCircleAction md) (A' : RevisedCircleAction md')
    (face : RevisedThickenedModuli K → RevisedThickenedModuli J) : Prop :=
  RevisedFaceRealizes e index face →
    ∀ r x, A'.act r (face x) = face (A.act r x)

/-- The covering construction on the actual B package: each stable
unthickened point of the chosen closed stratum is represented by
a regular B thickening using only invariant datums with actual
zero coefficients. The ordinary Morse components are not marked.
The invariant divisor lemma and transversality supply existence,
not a provided arbitrary covering map. -/
def RevisedInvariantCoverStatement
    (P : ∀ J : Finset (FloerThickeningIndex U σ γm γp), RevisedPackageBundle J) : Prop :=
  ∀ (st : AN.FloerStratum n σ.Orbit) (k : ℕ)
    (a : FloerTrajectory σ γm γp k), a.IsStable →
    Nonempty (AN.FloerStratumFit st a.line a.building.orbit) →
    ∃ (J : Finset (FloerThickeningIndex U σ γm γp)) (b : RevisedThickenedTrajectory J k),
      InvariantRevisedSet J ∧ RevisedAdmissibleFor J st ∧ b.IsStable ∧
      b.traj = a.toData ∧ (∀ α, b.coeff α = 0) ∧
      (∀ (α : J) i, ¬ b.traj.building.IsMorseMain (b.pts α i).1) ∧
      ((P J).data.lin st ⟨k,b⟩).IsRegular

/-- Lemma 10.5.4 locally supplies the transversality of the completely
Morse stable curve before adding an invariant divisor. In the empty
index solution the raw trajectory is precisely the original one. -/
def RevisedMorseAlreadyRegular
    (P : RevisedPackageBundle (∅ : Finset (FloerThickeningIndex U σ γm γp))) : Prop :=
  ∀ (st : AN.FloerStratum n σ.Orbit) (k : ℕ)
    (a : FloerTrajectory σ γm γp k), a.IsStable →
    a.tree.nBubble = 0 → (∀ i, a.building.IsMorseMain (a.tree.main i)) →
    Nonempty (AN.FloerStratumFit st a.line a.building.orbit) →
    ∃ b : RevisedThickenedTrajectory (∅ : Finset (FloerThickeningIndex U σ γm γp)) k,
      b.IsStable ∧ b.traj = a.toData ∧ (P.data.lin st ⟨k,b⟩).IsRegular

end Geometry

section SmallMorse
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

/-- Def.10.6.3 and Lem.10.6.4 over the same uniformly small autonomous
Morse-Smale regime as HF06-A. Every package is an actual C package,
and the invariant covering and circle action are in the conclusion. -/
def SmallMorseEquivariantGeometryStatement (J₀ : MC.CompatibleJ M) (H₀ : X → ℝ) : Prop :=
  ∀ F : MC.GradientFlow J₀ H₀, MC.IsMorseSmale F →
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) δ,
      ∀ (n : ℕ) (σ : AN.FloerHamiltonianSimplex M.symp n),
        IsAutonomousSimplex J₀ (smallMorse H₀ ε) σ →
        ∀ (γm : σ.Orbit 0) (γp : σ.Orbit (Fin.last n)),
          InvariantDomainStabilizationStatement (σ := σ) (γm := γm) (γp := γp) ∧
          InvariantStabilizingPointStatement (σ := σ) (γm := γm) (γp := γp) ∧
          ∃ P : ∀ J : Finset (FloerThickeningIndex U σ γm γp), RevisedPackageBundle J,
            (∀ J, RevisedMetricFaithful J (P J).data.md) ∧
            RevisedInvariantCoverStatement P ∧ RevisedMorseAlreadyRegular (P ∅) ∧
            ∀ J, RevisedCircleRotationStatement (P J).data

end SmallMorse

end ImplicitAtlas.Full.HF
end
