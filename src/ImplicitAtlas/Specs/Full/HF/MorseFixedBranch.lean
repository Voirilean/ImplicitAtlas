import ImplicitAtlas.Specs.Full.HF.FloerAtlas
import ImplicitAtlas.Specs.Full.MC.SmallHamiltonian
import ImplicitAtlas.Specs.Full.EQ.FlowLocalization
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
namespace ImplicitAtlas.Full.HF

def rotatingBranch {T : Type} (rot : LoopCircle → T → T) : Set T :=
  {x | ¬ ∀ z, rot z x = x}

def fixedMorseBranch {T : Type} (rot : LoopCircle → T → T) : Set T :=
  {x | ∀ z, rot z x = x}

def smallMorse {M : Type} (H₀ : M → ℝ) (ε : ℝ) (x : M) : ℝ := ε * H₀ x

def morseGenerator {M : Type} (crit : Set M) (PiCap : Type) : Type := ↥crit × PiCap

def MorseFixedBranchResult {T : Type} [TopologicalSpace T]
    (a : EQ.Rotation T) (reg : Set T) : Prop :=
  IsOpen (fixedMorseBranch (fun z => a.act (circleModel.symm z))) ∧
  IsClosed (fixedMorseBranch (fun z => a.act (circleModel.symm z))) ∧
  fixedMorseBranch (fun z => a.act (circleModel.symm z)) ⊆ reg ∧
  ∀ x ∈ rotatingBranch (fun z => a.act (circleModel.symm z)),
    (a.stabilizer x : Set Circle).Finite


/-! §10.5. The data of the autonomous Hamiltonian and the actual stable Floer
moduli are distinguished from the later small-Morse regularity conclusion. -/

section Autonomous

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  {M : GW.ClosedSymplectic E X}

/-- The autonomous Morse Hamiltonian premise of §10.5, before the smallness
assumption of Lemma 10.5.4. The time-one fixed set is exactly the critical set,
and not merely a set containing it. The flow is the actual HF flow. -/
def AutonomousMorseInput (f : X → ℝ) (H : Hamiltonian M) (F : Flow H) : Prop :=
  MC.IsMorse E f ∧
  (∀ x t, H.value x t = f x) ∧ Regular F ∧
  (∀ x, timeOne F x = x ↔ x ∈ MC.criticalLocus E f) ∧
  ∀ x ∈ MC.criticalLocus E f, ∀ t ∈ Set.Icc (0 : ℝ) 1, F.evolution t x = x

/-- The example in §10.5: for each Morse function, a positive smallness bound
works for every positive scale below that bound. Morse-Smale is only needed
for the separate regularity statement below. -/
def SmallAutonomousMorseStatement (M : GW.ClosedSymplectic E X) : Prop :=
  ∀ H₀ : X → ℝ, MC.IsMorse E H₀ →
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
      ∃ (H : Hamiltonian M) (F : Flow H),
        AutonomousMorseInput (smallMorse H₀ ε) H F

/-- The generator comparison on the connected component of the capped-loop
basepoint. Cap labels are the actual sphere-change group, and the Chern period
is the one used by HF02, not a freely chosen grading function. -/
def AutonomousCappedGeneratorStatement (f : X → ℝ) (H : Hamiltonian M)
    (F : Flow H) (D : DiskChain) (x : X) : Prop :=
  AutonomousMorseInput f H F →
    ∃ e : P_H D H x ≃ morseGenerator
        {p | p ∈ MC.criticalLocus E f ∧ Joined x p} (sphereGroup D x),
      (∀ p, p.val.base.loop = fun _ => (e p).1.val) ∧
      (∀ p, (e p).2 = 0 →
        ∃ u : Cap p.val.base.loop, capClass D u = p.val.cap ∧
          ∀ z : CappingDisk, u.val z = (e p).1.val) ∧
      (∀ a p q, Recaps D a p.val q.val ↔
        (e p).1 = (e q).1 ∧ (e q).2 = a + (e p).2)


/-- Index normalization for the actual small-Hamiltonian regime.
For a general autonomous Morse function with only time-one nondegenerate
critical fixed points, the linearized path can still wind additional times
at a critical point. The constant capping disk does not remove those turns.
The normalization is therefore stated under uniform positive smallness. -/
def SmallAutonomousMorseGradingStatement (M : GW.ClosedSymplectic E X) : Prop :=
  ∀ H₀ : X → ℝ, MC.IsMorse E H₀ →
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) δ,
      ∀ (H : Hamiltonian M) (F : Flow H),
      AutonomousMorseInput (smallMorse H₀ ε) H F →
      ∀ (D : DiskChain) (x : X)
        (c : sphereGroup D x →+ ℤ), ChernPeriod D M c →
        ∃ e : P_H D H x ≃ morseGenerator
            {p | p ∈ MC.criticalLocus E (smallMorse H₀ ε) ∧ Joined x p} (sphereGroup D x),
          (∀ p, p.val.base.loop = fun _ => (e p).1.val) ∧
          (∀ p, (e p).2 = 0 →
            ∃ u : Cap p.val.base.loop, capClass D u = p.val.cap ∧
              ∀ z : CappingDisk, u.val z = (e p).1.val) ∧
          (∀ a p q, Recaps D a p.val q.val ↔
            (e p).1 = (e q).1 ∧ (e q).2 = a + (e p).2) ∧
          ∀ p, conleyZehnder D F p
              ((MC.morseIndex E H₀ (e p).1.val : ℤ) + 2 * c (e p).2)

/-- The actual constant family on the simplex with Hamiltonian f and compatible J. -/
def IsAutonomousSimplex {n : ℕ} (J : MC.CompatibleJ M) (f : X → ℝ)
    (σ : AN.FloerHamiltonianSimplex M.symp n) : Prop :=
  (∀ z x t, σ.hamiltonian z x t = f x) ∧
  ∀ z, σ.almostComplex z = J.val.ac

/-- A labeling on the moduli model (HF03). It records actual capped orbits,
their loop values and the recapping relation. It is an identification datum to
be constructed, not a hypothesis of an autonomous orbit's existence. The
common cap group is the one used by the flow diagram; for disconnected
manifolds the capped-generator comparison above is componentwise. -/
structure MorseVertexLabeling {n : ℕ} (f : X → ℝ)
    (σ : AN.FloerHamiltonianSimplex M.symp n) where
  label : ∀ i, σ.Orbit i ≃ morseGenerator (MC.criticalLocus E f) (capChangeGroup X)
  loop_eq : ∀ i p t, p.loop t = (label i p).1.val
  constant_cap : ∀ i p, (label i p).2 = 0 ↔
    ∃ D : AN.FloerCap p.loop, D.toClass = p.cap ∧
      ∀ z : AN.FloerSimplex 2, D.disk z = (label i p).1.val
  recaps : ∀ i a p q, Recapped a p q ↔
    (label i p).1 = (label i q).1 ∧ (label i q).2 = a + (label i p).2


/-- Realization of the normalized vertex labeling over the autonomous
constant family; the global cap group requires a connected target. -/
def AutonomousVertexLabelingStatement [ConnectedSpace X] (J : MC.CompatibleJ M)
    (f : X → ℝ) (H : Hamiltonian M) (F : Flow H) : Prop :=
  AutonomousMorseInput f H F →
  ∀ (n : ℕ) (σ : AN.FloerHamiltonianSimplex M.symp n),
    IsAutonomousSimplex J f σ → Nonempty (MorseVertexLabeling f σ)

end Autonomous

/-! §10.5: rotation acts by postcomposition on the target cylinder coordinate.
The equation, stable quotient and Gromov topology are those of HF03. -/

section StableRotation
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  {M : GW.ClosedSymplectic E X} {n : ℕ}
  {σ : AN.FloerHamiltonianSimplex M.symp n}
  {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}

/-- A rotation angle in the actual HF cylinder's coordinate. -/
def rotationAngle (r : Circle) : AN.AngleCircle :=
  AN.unitCircleToAngle (turn.symm (circleModel r))

/-- Postcompose the time coordinate of the graph in M × S¹ × Δⁿ. -/
def rotateGraphPoint (r : Circle) (y : GraphSpace X n) : GraphSpace X n :=
  (y.1, rotationAngle r + y.2.1, y.2.2)

/-- Equality of the actual data after postcomposing the cylinder map, up to
a relabeling of the branches; the curve, its nodes, ends, the path in Δⁿ
and the M-coordinate are unchanged. Rotating graphs alone would forget
the marked domain and is not used as the definition of this relation. -/
structure RotatedFloerTrajectory {k : ℕ} (r : Circle)
    (a b : FloerTrajectory σ γm γp k) where
  branch : a.tree.Branch ≃ b.tree.Branch
  piece : ∀ c, b.tree.pieceOf (branch c) = a.tree.pieceOf c
  main : ∀ i, branch (a.tree.main i) = b.tree.main i
  neg : ∀ i, b.tree.negEnd i = a.tree.negEnd i
  pos : ∀ i, b.tree.posEnd i = a.tree.posEnd i
  glue : ∀ p q : a.tree.Preimage, a.tree.GlueRel p q ↔
    b.tree.GlueRel (branch p.1,p.2) (branch q.1,q.2)
  line : b.line = a.line
  value : ∀ i c z, b.building.map i (branch c) z = a.building.map i c z
  angle : ∀ i c z, (b.tree.cylinder i (branch c) z).1 =
    rotationAngle r + (a.tree.cylinder i c z).1
  height : ∀ i c z, (b.tree.cylinder i (branch c) z).2 =
    (a.tree.cylinder i c z).2

/-- The descended action on the actual quotient is an output. It admits
postcomposed representatives and acts on the compactified graph by the
same rotation. -/
def IsFloerModuliRotation
    (D : GraphMetric (GraphSpace X n))
    (a : @EQ.Rotation (FloerModuli σ γm γp) (gromovTopology D)) : Prop := by
  letI := gromovTopology (σ := σ) (γm := γm) (γp := γp) D
  exact ∀ r (b : StableTrajectory σ γm γp),
    ∃ (c : FloerTrajectory σ γm γp b.1.1) (hc : c.IsStable),
      Nonempty (RotatedFloerTrajectory r b.1.2 c) ∧
      a.act r (Quot.mk _ b) = StableTrajectory.mk c hc ∧
      c.graph = rotateGraphPoint r '' b.1.2.graph

def AutonomousFloerRotationStatement (J : MC.CompatibleJ M) (f : X → ℝ)
    (D : GraphMetric (GraphSpace X n)) : Prop :=
  IsAutonomousSimplex J f σ →
  ∃ a : @EQ.Rotation (FloerModuli σ γm γp) (gromovTopology D),
    IsFloerModuliRotation D a

/-- An actual main cylinder maps to a line independent of the circle
coordinate. This predicate on a specified component will also be used
by Definition 10.6.1; it does not require neighboring components to be
Morse or the whole stable trajectory to be fixed. -/
def MorseMainComponentData {k : ℕ} (a : FloerTrajectoryData σ γm γp k) (i : Fin k) : Prop :=
  ∀ t : AN.AngleCircle, ∀ s : ℝ,
    a.tree.mainCylinderMap a.building.map i (t,s) =
      a.tree.mainCylinderMap a.building.map i (0,s)

/-- The solved-trajectory predicate is the restriction of the geometric
angle-independence condition to solved trajectories. -/
def MorseMainComponent {k : ℕ} (a : FloerTrajectory σ γm γp k) (i : Fin k) : Prop :=
  MorseMainComponentData a.toData i

/-- By the proof of Lemma 10.5.3 a fixed stable trajectory has no bubbles,
and every cylinder is independent of the circle coordinate; conversely
such a trajectory is fixed. This is a geometric obligation for the
actual moduli rotation, not a characterization of arbitrary rotations. -/
def FixedFloerCylinderStatement (D : GraphMetric (GraphSpace X n))
    (a : @EQ.Rotation (FloerModuli σ γm γp) (gromovTopology D)) : Prop := by
  letI := gromovTopology (σ := σ) (γm := γm) (γp := γp) D
  exact IsFloerModuliRotation D a →
    ∀ b : StableTrajectory σ γm γp,
      Quot.mk _ b ∈ fixedMorseBranch (fun z => a.act (circleModel.symm z)) ↔
        b.1.2.tree.nBubble = 0 ∧ ∀ i, MorseMainComponent b.1.2 i

/-- The Morse complex in MC uses descending flow, while the invariant
Floer equation in MC05 gives ascending flow. Thus compare to the Morse
space for -f; equality of the geometric line is not asserted for the
opposite vector field. -/
def morseDescentPotential {X : Type} (f : X → ℝ) : X → ℝ := fun x => -f x

/-- Forget the S¹ coordinate in the actual compactified graph. -/
def projectedFloerGraph {k : ℕ} (a : FloerTrajectory σ γm γp k) :
    Set (X × AN.FloerSimplex n) :=
  (fun y : GraphSpace X n => (y.1,y.2.2)) '' a.graph

/-- Lemma 10.5.3 as a homeomorphism of the actual fixed locus and the
stable broken Morse trajectory quotient with the same labels and
projected images. The condition on the graph and number of pieces
pins the direction to the geometric comparison, rather than an
unrelated homeomorphism. -/
def FixedMorseHomeomorphismStatement (J : MC.CompatibleJ M) (f : X → ℝ)
    (L : MorseVertexLabeling f σ)
    (D : GraphMetric (GraphSpace X n))
    (a : @EQ.Rotation (FloerModuli σ γm γp) (gromovTopology D)) : Prop := by
  letI := gromovTopology (σ := σ) (γm := γm) (γp := γp) D
  let p : X × capChangeGroup X := ((L.label 0 γm).1.val, (L.label 0 γm).2)
  let q : X × capChangeGroup X := ((L.label (Fin.last n) γp).1.val, (L.label (Fin.last n) γp).2)
  let K := fixedMorseBranch (fun z => a.act (circleModel.symm z))
  exact IsAutonomousSimplex J f σ → IsFloerModuliRotation D a →
    ∃ e : ↥K ≃ₜ MC.MorseSpace J (morseDescentPotential f) n (capChangeGroup X) p q,
      ∀ (x : ↥K) (b : StableTrajectory σ γm γp), Quot.mk _ b = x.val →
        (e x).image = projectedFloerGraph b.1.2 ∧ (e x).pieces = b.1.1

end StableRotation

/-! The two external analytic inputs in Lemma 10.5.4 and Proposition 10.5.2
are distinguished, and the scaled Hamiltonian is kept in the equation. -/
section SmallMorseAnalysis
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  {M : GW.ClosedSymplectic E X}

/-- Positive scaling and reversing the Morse function relate the invariant
cylinder equation to the actual descent sign used by MC. This is a chain-rule
and vector-field comparison obligation, not a claim for unscaled u. -/
def ScaledInvariantCylinderStatement (J : MC.CompatibleJ M) (H₀ : X → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ u : ℝ → ℝ → X, MC.rotationConstant u →
    (MC.cylinderEquation J (smallMorse H₀ ε) u ↔
      MC.descentLine J (morseDescentPotential (smallMorse H₀ ε)) (fun s => u 0 s)) ∧
    (MC.gradientLine J (smallMorse H₀ ε) (fun s => u 0 s) ↔
      MC.gradientLine J H₀ (fun s => u 0 (s / ε)))

/-- The proper closed subgroups of the circle are finite. This is a standard
circle-group classification fact used in §10.7, independent of smallness. -/
def ProperClosedCircleSubgroupFinite : Prop :=
  ∀ K : Subgroup Circle, IsClosed (K : Set Circle) → K ≠ ⊤ → (K : Set Circle).Finite

end SmallMorseAnalysis


/-! §10.5.4–5 on the unthickened, actual Floer quotient. The regularity
scheme belongs to HF05. Its analytic realization is an external obligation,
not an arbitrary regularity predicate. -/
section RegularFixedBranch
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  {M : GW.ClosedSymplectic E X}
  {Bm Cm : ℕ → Type} [∀ r, TopologicalSpace (Bm r)] [∀ r, TopologicalSpace (Cm r)]
  {EBm : ℕ → Type} [∀ r, NormedAddCommGroup (EBm r)] [∀ r, NormedSpace ℝ (EBm r)]
  {HBm : ℕ → Type} [∀ r, TopologicalSpace (HBm r)]
  {ECm : ℕ → Type} [∀ r, NormedAddCommGroup (ECm r)] [∀ r, NormedSpace ℝ (ECm r)]
  {HCm : ℕ → Type} [∀ r, TopologicalSpace (HCm r)]
  {IBm : ∀ r, ModelWithCorners ℝ (EBm r) (HBm r)}
  {ICm : ∀ r, ModelWithCorners ℝ (ECm r) (HCm r)}
  [∀ r, ChartedSpace (HBm r) (Bm r)] [∀ r, ChartedSpace (HCm r) (Cm r)]
  {U : ∀ r, 1 ≤ r → AN.FloerUniversalCurve r (Bm r) (Cm r) (IBm r) (ICm r)}
  {n : ℕ} {σ : AN.FloerHamiltonianSimplex M.symp n}
  {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}

def emptyThickeningRegularLocus
    (L : LinearizationScheme (∅ : Finset (FloerThickeningIndex U σ γm γp))) :
    Set (FloerModuli σ γm γp) :=
  {x | ∃ (b : StableThickened (∅ : Finset (FloerThickeningIndex U σ γm γp)))
      (h : b.1.2.emptyUnthickened.IsStable),
    b.1.2.IsRegular (L b.1) ∧ StableTrajectory.mk b.1.2.emptyUnthickened h = x}

/-- Regularity for the concrete unthickened trajectory, at zero simplex in
the Salamon–Zehnder input and at general simplex in Lemma 10.5.4. The
scheme must be realized by the geometry; arbitrary schemes do not qualify
as analytic inputs. -/
def FixedBranchRegularity (D : GraphMetric (GraphSpace X n))
    (a : @EQ.Rotation (FloerModuli σ γm γp) (gromovTopology D))
    (L : LinearizationScheme (∅ : Finset (FloerThickeningIndex U σ γm γp))) : Prop := by
  letI := gromovTopology (σ := σ) (γm := γm) (γp := γp) D
  exact fixedMorseBranch (fun z => a.act (circleModel.symm z)) ⊆
    emptyThickeningRegularLocus L



/-- The zero-simplex external Salamon--Zehnder regularity obligation.
The regular set is defined by HF05 actual surjectivity and stabilizer
conditions, not an arbitrary set. The linearization scheme must be
constructed by the analytic theory. -/
def ZeroSimplexSZStatement (J : MC.CompatibleJ M) (H₀ : X → ℝ) : Prop :=
  ∀ F : MC.GradientFlow J H₀, MC.IsMorseSmale F →
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) δ,
      ∀ (σ : AN.FloerHamiltonianSimplex M.symp 0),
      IsAutonomousSimplex J (smallMorse H₀ ε) σ →
      ∀ (γm : σ.Orbit 0) (γp : σ.Orbit (Fin.last 0))
        (D : GraphMetric (GraphSpace X 0)),
        ∃ (a : @EQ.Rotation (FloerModuli σ γm γp) (gromovTopology D))
          (L : LinearizationScheme (∅ : Finset (FloerThickeningIndex U σ γm γp))),
          IsFloerModuliRotation D a ∧ FixedBranchRegularity D a L

/-- Same-dimensional corners on the actual fixed and regular loci, with
the identical boundary depths at each fixed point (Lemma 10.5.5).
The Morse dimension is taken from the identified endpoints, not freely
supplied integers. -/
def FixedBranchCornerComparison (J : MC.CompatibleJ M) (f : X → ℝ)
    (V : MorseVertexLabeling f σ) (D : GraphMetric (GraphSpace X n))
    (a : @EQ.Rotation (FloerModuli σ γm γp) (gromovTopology D))
    (L : LinearizationScheme (∅ : Finset (FloerThickeningIndex U σ γm γp))) : Prop := by
  letI := gromovTopology (σ := σ) (γm := γm) (γp := γp) D
  let K := fixedMorseBranch (fun z => a.act (circleModel.symm z))
  let R := emptyThickeningRegularLocus L
  let d := MC.trajectoryDimension E (morseDescentPotential f) n
    (V.label 0 γm).1.val (V.label (Fin.last n) γp).1.val
  exact ∃ h : K ⊆ R,
    (∀ x ∈ K, 0 ≤ d) ∧
    (K.Nonempty → ∃ (A : MC.TopologicalManifoldWithCorners ↥R d.toNat)
      (B : MC.TopologicalManifoldWithCorners ↥K d.toNat),
      ∀ (x : ↥K) (c : MC.CornersChart ↥R d.toNat) (hm : c ∈ A.charts) (hc : (⟨x.val,h x.property⟩ : ↥R) ∈ c.e.source)
        (b : MC.CornersChart ↥K d.toNat) (hn : b ∈ B.charts) (hb : x ∈ b.e.source),
        c.depth ⟨x.val,h x.property⟩ = b.depth x)

/-- A single positive smallness bound, prior to choosing the scale, the
simplex, endpoints or graph metric. Both the regularity scheme and rotation
are construction outputs; their analytic/geometric realization is still
an obligation. Lemma 10.5.4 is the regularity inclusion (at n=0 the external
Salamon–Zehnder input); Lemma 10.5.5 uses the corner comparison before
asserting openness. -/
def SmallMorseFixedBranchStatement (J : MC.CompatibleJ M) (H₀ : X → ℝ) : Prop :=
  ∀ F : MC.GradientFlow J H₀, MC.IsMorseSmale F →
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) δ,
      ∀ (n : ℕ) (σ : AN.FloerHamiltonianSimplex M.symp n),
      IsAutonomousSimplex J (smallMorse H₀ ε) σ →
      ∀ (V : MorseVertexLabeling (smallMorse H₀ ε) σ)
        (γm : σ.Orbit 0) (γp : σ.Orbit (Fin.last n))
        (D : GraphMetric (GraphSpace X n)),
        ∃ (a : @EQ.Rotation (FloerModuli σ γm γp) (gromovTopology D))
          (L : LinearizationScheme (∅ : Finset (FloerThickeningIndex U σ γm γp))),
          IsFloerModuliRotation D a ∧
          FixedFloerCylinderStatement D a ∧
          FixedMorseHomeomorphismStatement J (smallMorse H₀ ε) V D a ∧
          FixedBranchRegularity D a L ∧
          FixedBranchCornerComparison J (smallMorse H₀ ε) V D a L ∧
          @MorseFixedBranchResult (FloerModuli σ γm γp) (gromovTopology D)
            a (emptyThickeningRegularLocus L)

end RegularFixedBranch

end ImplicitAtlas.Full.HF
end
