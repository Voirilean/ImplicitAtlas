import ImplicitAtlas.Specs.Full.HF.MorseRevisedRegularity
import ImplicitAtlas.Impl.Full.HF.FloerAtlas.Residual
import ImplicitAtlas.Impl.Full.HF.FloerThickening.Residual
import ImplicitAtlas.Impl.Full.HF.StableTrajectories.Isomorphism
noncomputable section
open scoped TensorProduct Classical Manifold Topology ContDiff
namespace ImplicitAtlas.Full.HF
section Base
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X}


open scoped TensorProduct

def HF08CappedGeometry (M : GW.ClosedSymplectic E X) : Prop :=
  SphereImageStatement X ∧ FlowStatement M ∧ CoverStatement M ∧
  PeriodStatement M ∧ RecappingStatement M ∧ TriangleStatement X ∧
  (∀ n, CellsGiveSimplices M n)

def HF08CompactTrajectoryGeometry (M : GW.ClosedSymplectic E X) : Prop :=
  ∀ (n : ℕ) (σ : AN.FloerHamiltonianSimplex M.symp n)
    (γm : σ.Orbit 0) (γp : σ.Orbit (Fin.last n)),
    FloerModuliCompactHausdorff σ γm γp

namespace Ordinary
def Continuation (M : GW.ClosedSymplectic E X) : Prop :=
  (∀ n m k, SimplexMapLaws (n := n) (m := m) (k := k)) ∧ FamiliesClosed M ∧ FamiliesAreContractibleKan M ∧ WaveLaws ∧
  ∀ n, ShiftLineLaws n ∧ LineClassificationStatement n ∧ TranslationEquivIsEquivalence n ∧
    BrokenEquivIsEquivalence n ∧ BrokenEquivLaws n ∧ CubeParametrizationStatement n ∧
    FaceMapsStatement n

def Trajectories (M : GW.ClosedSymplectic E X) : Prop :=
  (∀ k (T : AN.FloerCylinderTree k), TreeIsMarkedCurve T) ∧
  (∀ n (σ : AN.FloerHamiltonianSimplex M.symp n) p q,
    TrajectoryIsoEquivalence σ p q ∧ GraphIsIsoInvariant (σ := σ) (γm := p) (γp := q) ∧
    (∀ k (a : FloerTrajectoryData σ p q k), RawResidualMatchesAN a) ∧
    (∀ k (a : FloerTrajectory σ p q k), ResidualMatchesAN a)) ∧
  (∀ n m (e : AN.FloerSimplex.Face m n) τ (σ : AN.FloerHamiltonianSimplex M.symp n)
    h i j a b p q u v, FaceMapStatement e τ σ h i j a b p q u v) ∧
  (∀ n m l (e : AN.FloerSimplex.Face m n) (f : AN.FloerSimplex.Face l n)
    τ υ (σ : AN.FloerHamiltonianSimplex M.symp n) h g i j k a b c d p q u v w,
    ProductMapStatement e f τ υ σ h g i j k a b c d p q u v w) ∧
  ∀ n (σ : AN.FloerHamiltonianSimplex M.symp n) g a b p q u v,
    ActionStatement σ g a b p q u v

/-- The vertex comparison is with disk classes, including the parameterization of the loop. -/
structure Parameter (M : GW.ClosedSymplectic E X) where
  S : FA.SimpBase.{0}
  cell : ∀ n, S.cell n ≃ JHCell M n
  pull : ∀ {n m} (c : S.cell m) (f : Fin (n+1) → Fin (m+1)) (h : Monotone f),
    ((cell n (S.map c f h)).1.val, (cell n (S.map c f h)).2.val) =
      (pullback f (cell m c).1.val, pullback f (cell m c).2.val)
  kan : ContractibleKan S.toSemiBase
  σ : ∀ {n}, S.cell n → AN.FloerHamiltonianSimplex M.symp n
  actual : ∀ {n} (c : S.cell n), SimplexOfCell (cell n c) (σ c)
  disk : DiskChain
  triangle : TriangleChart
  comparison : TriangleStatement X
  H : S.cell 0 → Hamiltonian M
  vertex : ∀ {n} (c : S.cell n) i, H (S.toSemiBase.vertexAt c i) = (cell n c).2.val (vertexPt i)
  F : ∀ z, Flow (H z)
  regular : ∀ z, Regular (F z)
  P : FA.Generators.{0,0} S.toSemiBase
  base : ∀ z, P.gen z → X
  periodic : ∀ z (p : P.gen z), P_H disk (H z) (base z p)
  based : ∀ z p, base z p = (periodic z p).val.base.loop (turn 0)
  grading : ∀ z p, conleyZehnder disk (F z) (periodic z p) (P.grade z p)
  action : ∀ z p, actionValue disk (periodic z p) (P.action z p)
  orbit : ∀ {n} (c : S.cell n) i, P.gen (S.toSemiBase.vertexAt c i) ≃ (σ c).Orbit i
  realizes : ∀ {n} (c : S.cell n) i p,
    HEq (orbit c i p) (toANOrbit disk triangle comparison (periodic _ p))
  finite : ∀ {n} (c : S.cell n),
    FlowFinitenessStatement (σ c) (fun i p => P.action _ ((orbit c i).symm p))

namespace Parameter
variable (B : Parameter M)
abbrev minus (t : FA.FlowTriple B.P) := B.orbit t.σ 0 t.p
abbrev plus (t : FA.FlowTriple B.P) := B.orbit t.σ (Fin.last t.n) t.q
abbrev Moduli (t : FA.FlowTriple B.P) := FloerModuli (B.σ t.σ) (B.minus t) (B.plus t)
abbrev Diagram := FA.EquivariantFlowCategoryDiagram B.S.toSemiBase B.P (Multiplicative ↥(capChangeGroup X))
end Parameter

end Ordinary
end Base
namespace Ordinary
section Local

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

variable {J K : Finset (FloerThickeningIndex U σ γm γp)} {k : ℕ}
  {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

def StratumSet (J : Finset (FloerThickeningIndex U σ γm γp))
    (st : AN.FloerStratum n σ.Orbit) : Set (ThickenedModuli J) :=
  {x | ∃ b : StableThickened J, Quot.mk _ b = x ∧
    Nonempty (AN.FloerStratumFit st b.1.2.traj.line b.1.2.traj.building.orbit)}

/-- The space over a chosen lower stratum carries its relative topology,
not the topology of the full unstratified ambient space. -/
abbrev StratumSpace (J : Finset (FloerThickeningIndex U σ γm γp))
    (st : AN.FloerStratum n σ.Orbit) := ↥(StratumSet J st)

attribute [local instance] LinearizationBundle.instCarrier LinearizationBundle.modCarrier
  LinearizationBundle.instTarget LinearizationBundle.modTarget
  LinearizationBundle.instQuotient LinearizationBundle.modQuotient

def WeightedFredholmStatement {a : ThickenedTrajectory J k}
    {V Y Q : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (L : ThickenedLinearization V Y Q a) : Prop :=
  ∃ (V' Y' : Type) (_ : NormedAddCommGroup V') (_ : NormedSpace ℝ V')
    (_ : NormedAddCommGroup Y') (_ : NormedSpace ℝ Y')
    (F : V' → Y') (D' : V' →L[ℝ] Y')
    (i : V →L[ℝ] V') (j : Y →L[ℝ] Y')
    (h : ∀ v, D' (i v) = j (L.linearized v)),
    (∀ v, F (i v) = j (L.basedSection v)) ∧
    HasFDerivAt F D' 0 ∧ Function.Injective i ∧ Function.Injective j ∧ DenseRange j ∧
    AN.EllipticLifting L.linearized D' i j ∧ AN.LinearizationFredholm L.linearized D' i j h

def ANGluingStatement (P : RegularPackage J Z)
    (st : AN.FloerStratum n σ.Orbit) (b : StableThickened J)
    (hx : Quot.mk _ b ∈ StratumSet J st)
    (L : LinearizationBundle b.1.2) (old : Submodule ℝ Z) (coeff : L.carrier →L[ℝ] Z) (paramRank : ℕ) : Prop := by
  letI := thickenedModuliTopology P.md
  let x : StratumSpace J st := ⟨Quot.mk _ b,hx⟩
  exact ∃ (D : AN.FloerMorseDeformation σ.Orbit b.1.2.traj.line b.1.2.traj.building.orbit st)
      (m : ℕ),
    let Param := AN.FloerChartParameters b.1.2.traj.tree.nBubble m D
    D.HasLocalTrajectories ∧ ∃ (p₀ : Param) (V T : Type) (_ : TopologicalSpace T)
      (f : Param → AN.GluingFiber)
      (pre : ∀ p, AN.BasedDirections L.data.basedSection → (f p).X)
      (transport : ∀ p, (f p).H →L[ℝ] (f p).X)
      (r : AN.GluingReadout f V Z)
      (realize : Param × V × Z → T) (view : T → Param × V × Z)
      (x₀ : T) (atPoint : T → AN.GluingFiber)
      (component : ∀ y, (atPoint y).X →L[ℝ] Z)
      (O : Set T) (N : Set (StratumSpace J st)),
      IsOpen O ∧ IsOpen N ∧ x₀ ∈ O ∧ x ∈ N ∧
      ∃ (e : ↥O ≃ₜ ↥N) (h₀ : x₀ ∈ O),
        (e ⟨x₀,h₀⟩).val = x ∧
        r.e₀ = P.obstructionSection (Quot.mk _ b) ∧
        p₀.1.1 = 0 ∧ p₀.1.2.val = 0 ∧
        (∃ c e : ℕ, c + e = paramRank ∧
          ∃ A : Set Param, IsOpen A ∧ p₀ ∈ A ∧
            ∃ O : Set ((Fin c → NNReal) × EuclideanSpace ℝ (Fin e)), IsOpen O ∧ Nonempty (↥A ≃ₜ ↥O)) ∧
        (∀ y : ↥O, (view y.val).2.2 = P.obstructionSection (e y).val.val) ∧
        (∀ y : ↥O, y.val ∈ AN.gluingRegularSet old atPoint component ↔
          (e y).val.val ∈ regularSet P) ∧
        AN.GluingGermStatement f L.data.basedSection pre transport r old coeff
          realize view p₀ x₀ atPoint component ∧
        AN.GraphToWeightedCorrection f r view x₀

attribute [local instance] RegularPackage.fredGroup

def MarkedSliceStatement (a : ThickenedTrajectory J k) : Prop :=
  ∀ α : J,
    ∃ (D : AN.FloerMorseDeformation σ.Orbit a.traj.line a.traj.building.orbit α.1.stratum)
      (S : AN.FloerSlices a.traj.building D Unit),
      D.fit = a.fit α ∧ S.block () = α.1.block ∧ HEq (S.thickening ()) α.1.datum.core ∧
        HEq (S.intersection.point ()) (a.pts α)

def Analysis (P : RegularPackage J Z) (st : AN.FloerStratum n σ.Orbit)
    (b : StableThickened J) (hx : Quot.mk _ b ∈ StratumSet J st)
    (old : Submodule ℝ Z) (d : ℤ) : Prop :=
  let L := P.linearization b.1
  (∃ (bubble : AN.FloerBubbleSlice b.1.2.traj.building)
     (main : AN.FloerMainSlice b.1.2.traj.building), Disjoint bubble.D.carrier main.H.carrier) ∧
  MarkedSliceStatement b.1.2 ∧ WeightedFredholmStatement L.data ∧ EL.fredholmCondition L.data.linearized ∧
  Nonempty (P.fred b.1 ≃ₗ[ℤ] EL.fredholmOrientation L.data.linearized) ∧
  ∃ (coeff : L.carrier →L[ℝ] Z) (m : ℕ),
    (∀ᶠ v in 𝓝 (0 : L.carrier), ∀ α : J,
      (L.data.vary v).coeff α = P.coordinate α (P.obstructionSection (Quot.mk _ b) + coeff v)) ∧
    Function.Surjective (fun v => (L.data.linearized v, old.mkQ (coeff v))) ∧
    (m : ℤ) + Module.finrank ℝ (LinearMap.ker L.data.linearized.toLinearMap) = d ∧
    ANGluingStatement P st b hx L old coeff m

structure Package (J : Finset (FloerThickeningIndex U σ γm γp)) where
  V : Type
  [norm : NormedAddCommGroup V]
  [real : NormedSpace ℝ V]
  [fd : FiniteDimensional ℝ V]
  data : RegularPackage J V

attribute [local instance] Package.norm Package.real Package.fd

def MetricFaithful (J : Finset (FloerThickeningIndex U σ γm γp))
    (md : ThickenedMetricData J) : Prop :=
  (∀ r, 1 ≤ r → ∃ D : GraphMetric (Bm r), letI := D.metric
    ∀ x y, md.baseDist r x y = dist x y) ∧
  ∀ α : J,
    (∀ z, 0 ≤ md.coeffNorm α z) ∧
    (∀ z, md.coeffNorm α z = 0 ↔ z = 0) ∧
    (∀ z w, md.coeffNorm α (z + w) ≤ md.coeffNorm α z + md.coeffNorm α w) ∧
    ∀ (t : ℝ) z, md.coeffNorm α (t • z) = |t| * md.coeffNorm α z

def LocalLaws (P : Package J) (gp gq : ℤ) : Prop := by
  letI := thickenedModuliTopology P.data.md
  exact MetricFaithful J P.data.md ∧ ThickenedIsoEquivalence J ∧ ThickenedActionStatement J ∧ CoeffSectionEquivariantStatement J ∧
    DomainStabilization J ∧ Continuous P.data.obstructionSection ∧
    RegularOpen P.data gp gq 0 ∧ RegularLocalModel P.data gp gq 0 ∧ RegularOriented P.data ℤ ∧
    (∀ b : StableThickened J, ∀ α : J,
      P.data.coordinate α (P.data.obstructionSection (Quot.mk _ b)) =
        ThickenedModuli.coeffSection J (Quot.mk _ b) α) ∧
    (∀ k (a : ThickenedData J k), (∀ x, a.residual x = 0) ↔ a.Equation) ∧
    (∀ k (a : ThickenedData J k) (α : J) x y,
      (a.ident α).point x = (a.ident α).point y ↔ FibreGlueRel _ _ x y) ∧
    ∀ b : StableThickened J,
      (Quot.mk _ b ∈ regularSet P.data ↔ b.1.2.IsRegular (P.data.linearization b.1)) ∧
      ∀ st (hx : Quot.mk _ b ∈ StratumSet J st), Quot.mk _ b ∈ regularSet P.data →
        Analysis P.data st b hx ⊤ (P.data.dimension gp gq (revisedStratumCodim st))

/-- Relative corner projection for the actual complementary coefficients. -/
def RelativeProjection (P : Package J) (Q : Package K) (h : J ⊆ K)
    (ψ : ↥(thickenedFootprint h) → ThickenedModuli J) (gp gq : ℤ) : Prop := by
  letI := thickenedModuliTopology Q.data.md
  exact ∃ (ρ : Q.V →L[ℝ] P.V) (W : Type) (_ : NormedAddCommGroup W)
    (_ : NormedSpace ℝ W) (_ : FiniteDimensional ℝ W)
    (C : ComplementObstructionCoordinates P.data Q.data h ρ W),
    ∀ (st : AN.FloerStratum n σ.Orbit) (x : StratumSpace K st)
      (hx : x.val ∈ thickenedFootprint h),
      ψ ⟨x.val,hx⟩ ∈ regularSet P.data →
      let d := P.data.dimension gp gq (revisedStratumCodim st)
      0 ≤ d ∧ Q.data.dimension gp gq (revisedStratumCodim st) =
        d + (Module.finrank ℝ W : ℤ) ∧
      FloerCornerProjectionAt
        (fun y : StratumSpace K st => (C.split (Q.data.obstructionSection y.val)).2)
        {y | y.val ∈ regularSet Q.data} x d.toNat

def Transition (P : Package J) (Q : Package K) (h : J ⊆ K)
    (ψ : ↥(thickenedFootprint h) → ThickenedModuli J) (gp gq : ℤ) : Prop :=
  RelativeProjection P Q h ψ gp gq ∧ RestrictionEquationStatement h ∧ ThickenedForgetStatement h ∧
  ThickenedFootprintOpenStatement h P.data.md ∧ IsThickenedForgetMap h ψ ∧
  (∃ ρ, StabilizationStatement P.data Q.data h ψ ρ gp gq 0) ∧
  ∃ (old : Submodule ℝ Q.V), (∀ z, z ∈ old ↔ ∀ α : K, α.val ∉ J → Q.data.coordinate α z = 0) ∧
    ∀ (b : StableThickened K) (hx : Quot.mk _ b ∈ thickenedFootprint h),
      ψ ⟨Quot.mk _ b,hx⟩ ∈ regularSet P.data →
      ∀ st (hs : Quot.mk _ b ∈ StratumSet K st),
        Analysis Q.data st b hs old (Q.data.dimension gp gq (revisedStratumCodim st))
end Local

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X}
open scoped TensorProduct

set_option maxHeartbeats 400000 in
structure Realization (B : Parameter M) (D : B.Diagram) where
  metric : ∀ n, GraphMetric (GraphSpace X n)
  basis : ∀ t : FA.FlowTriple B.P, BallsPresentGromov (σ := B.σ t.σ)
    (γm := B.minus t) (γp := B.plus t) (metric t.n)
  read : ∀ t : FA.FlowTriple B.P,
    @Homeomorph ↥(D.X.obj t) (B.Moduli t) inferInstance (gromovTopology (metric t.n))
  recap : ∀ {n} (c : B.S.cell n) i g p,
    Recapped (Multiplicative.toAdd g) (B.orbit c i p) (B.orbit c i (D.gen.act _ g p))
  translate : ∀ g t (x : ↥(D.X.obj t)) k
    (a : FloerTrajectory (B.σ t.σ) (B.minus t) (B.plus t) k) (ha : a.IsStable),
    read t x = StableTrajectory.mk a ha →
    ∃ (b : FloerTrajectory (B.σ t.σ) (B.minus (D.gen.triple g t)) (B.plus (D.gen.triple g t)) k)
      (hb : b.IsStable), read _ (D.act g t x) = StableTrajectory.mk b hb ∧
      Nonempty (FloerTrajectory.Match (σ := B.σ t.σ) (σ' := B.σ t.σ) (· = ·) (· = ·)
        (fun u v => ∃ h : u.1 = v.1, Recapped (Multiplicative.toAdd g) u.2 (h ▸ v.2)) a b)
  face : ∀ (t : FA.FlowTriple B.P) (i : Fin (t.n+1)) h j,
    let u := t.omit i h j
    ∃ e : AN.FloerSimplex.Face u.n t.n, IsFaceOf e (B.σ u.σ) (B.σ t.σ) ∧
    (∀ v, e v ≠ i) ∧ ∀ (x : ↥(D.X.obj u)) k
      (a : FloerTrajectory (B.σ u.σ) (B.minus u) (B.plus u) k) (ha : a.IsStable),
      read u x = StableTrajectory.mk a ha →
      ∃ (b : FloerTrajectory (B.σ t.σ) (B.minus t) (B.plus t) k) (hb : b.IsStable),
        read t (FA.CornerAtlas.facePoint (D := D.toFlowCategoryDiagram) t i h j x) =
          StableTrajectory.mk b hb ∧ Nonempty (FloerTrajectory.Match
            (fun x y => y = AN.FloerSimplex.faceInclusion e x)
            (fun v w => w = e v) (fun x y => HEq x.2 y.2) a b)
  product : ∀ (t : FA.FlowTriple B.P) i q h j,
    let u := t.left i q h
    let v := t.right i q j
    ∀ (x : ↥(D.X.obj u)) (y : ↥(D.X.obj v)) k l
      (a : FloerTrajectory (B.σ u.σ) (B.minus u) (B.plus u) k) (ha : a.IsStable)
      (b : FloerTrajectory (B.σ v.σ) (B.minus v) (B.plus v) l) (hb : b.IsStable),
      read u x = StableTrajectory.mk a ha → read v y = StableTrajectory.mk b hb →
      ∃ (c : FloerTrajectory (B.σ t.σ) (B.minus t) (B.plus t) (k+l)) (hc : c.IsStable),
        read t (FA.CornerAtlas.prodPoint (D := D.toFlowCategoryDiagram) t i q h j x y) =
          StableTrajectory.mk c hc ∧
        Nonempty (FloerTrajectory.ProductMatch (initialFace t.n i) (finalFace t.n i) a b c)
  stratum : ∀ t, D.X.Strata t → AN.FloerStratum t.n (B.σ t.σ).Orbit
  codim : ∀ t s, revisedStratumCodim (stratum t s) = s.codim
  fits : ∀ t s (x : ↥(D.X.obj t)), (D.stratification t).level x ≤ s ↔
    ∃ a : StableTrajectory (B.σ t.σ) (B.minus t) (B.plus t), Quot.mk _ a = read t x ∧
      Nonempty (AN.FloerStratumFit (stratum t s) a.1.2.line a.1.2.building.orbit)

variable {Bm Cm : ℕ → Type} [∀ r, TopologicalSpace (Bm r)] [∀ r, TopologicalSpace (Cm r)]
  {EBm : ℕ → Type} [∀ r, NormedAddCommGroup (EBm r)] [∀ r, NormedSpace ℝ (EBm r)]
  {HBm : ℕ → Type} [∀ r, TopologicalSpace (HBm r)]
  {ECm : ℕ → Type} [∀ r, NormedAddCommGroup (ECm r)] [∀ r, NormedSpace ℝ (ECm r)]
  {HCm : ℕ → Type} [∀ r, TopologicalSpace (HCm r)]
  {IBm : ∀ r, ModelWithCorners ℝ (EBm r) (HBm r)} {ICm : ∀ r, ModelWithCorners ℝ (ECm r) (HCm r)}
  [∀ r, ChartedSpace (HBm r) (Bm r)] [∀ r, ChartedSpace (HCm r) (Cm r)]
  {U : ∀ r, 1 ≤ r → AN.FloerUniversalCurve r (Bm r) (Cm r) (IBm r) (ICm r)}
variable {B : Parameter M} {D : B.Diagram}

abbrev Index (U : ∀ r, 1 ≤ r → AN.FloerUniversalCurve r (Bm r) (Cm r) (IBm r) (ICm r))
    (t : FA.FlowTriple B.P) := FloerThickeningIndex U (B.σ t.σ) (B.minus t) (B.plus t)


abbrev Labels (A : FA.EquivariantCornerAtlas D) (t : FA.FlowTriple B.P) (s : D.X.Strata t) :=
  FA.cornerIndex D.toFlowCategoryDiagram A.index t s

attribute [local instance] Package.norm Package.real Package.fd RegularPackage.fredGroup

structure Charts (U : ∀ r, 1 ≤ r → AN.FloerUniversalCurve r (Bm r) (Cm r) (IBm r) (ICm r)) (R : Realization B D)
    (A : FA.EquivariantCornerAtlas D) (t : FA.FlowTriple B.P) (s : D.X.Strata t) where
  label : Labels A t s ↪ Index U t
  position : ∀ i, let a := label i
    a.stratum.blockDim a.block = i.1.val.pos.m ∧
    ∀ (j : Fin (a.stratum.blockDim a.block + 1)) (k : Fin (i.1.val.pos.m + 1)), j.val = k.val → (a.stratum.blockFace a.block j).val = (i.1.val.pos.emb k).val
  endpoints : ∀ i, let a := label i
    HEq (a.stratum.orbit a.block.castSucc) (B.minus i.1.val.triple) ∧
    HEq (a.stratum.orbit a.block.succ) (B.plus i.1.val.triple)
  group : ∀ i, (A.atlas t s).atlas.lab.Γ i ≃* (label i).datum.Γ
  space : ∀ i, (A.atlas t s).atlas.lab.E i ≃ₗ[ℝ] (label i).datum.obstruction.carrier
  equivariant : ∀ i g z, space i ((A.atlas t s).atlas.lab.ρ i g z) =
    (label i).datum.obstruction.action (group i g) (space i z)
  pkg : ∀ I : Finset (Labels A t s), Package (I.map label)
  laws : ∀ I, LocalLaws (pkg I) (B.P.grade _ t.p) (B.P.grade _ t.q)
  chart : ∀ I, letI := thickenedModuliTopology (pkg I).data.md
    (A.atlas t s).atlas.charts.space I ≃ₜ StratumSpace (I.map label) (R.stratum t s)
  coeff : ∀ (I : Finset (Labels A t s)) (i : ↥I) y, space i.val ((A.atlas t s).atlas.charts.coord I i y) =
    ThickenedModuli.coeffSection (I.map label) ((chart I y).val)
      ⟨label i.val, Finset.mem_map_of_mem label i.property⟩
  relabel : ∀ (I : Finset (Labels A t s)) (g : GA.Gamma (A.atlas t s).atlas.lab I),
    ∃ G : ∀ α : ↥(I.map label), α.val.datum.Γ,
      (∀ i : I, HEq (G ⟨label i.val, Finset.mem_map_of_mem label i.property⟩)
        (group i.val (g i))) ∧
      ∀ y (a : StableThickened (I.map label)), Quot.mk _ a = (chart I y).val →
        ∃ b : StableThickened (I.map label),
          Quot.mk _ b = (chart I ((A.atlas t s).atlas.charts.act I g y)).val ∧
          ∃ hk : b.1.1 = a.1.1,
            Nonempty (ThickenedTrajectory.Twisted G a.1.2 (hk ▸ b.1.2))
  regular : ∀ I y, y ∈ (A.atlas t s).atlas.charts.reg I ↔
    (chart I y).val ∈ regularSet (pkg I).data
  level : ∀ I y (r : D.X.Strata t), r ≤ s →
    ((A.atlas t s).chartLevel I y).val ≤ r ↔
      (chart I y).val ∈ StratumSet (I.map label) (R.stratum t r)
  dimension : ∀ I y, y ∈ (A.atlas t s).atlas.charts.reg I →
    0 ≤ (pkg I).data.dimension (B.P.grade _ t.p) (B.P.grade _ t.q) s.codim
  forget : ∀ (I J : Finset (Labels A t s)) (h : I ⊆ J),
    let inc : I.map label ⊆ J.map label := Finset.map_subset_map.mpr h
    ∃ ψ, Transition (pkg I) (pkg J) inc ψ (B.P.grade _ t.p) (B.P.grade _ t.q) ∧
      (∀ y x, GA.Foot (A.atlas t s).atlas.transitions I J y x ↔
        ∃ hx : (chart J y).val ∈ thickenedFootprint inc, ψ ⟨_,hx⟩ = (chart I x).val) ∧
      ∀ x, x ∈ (A.atlas t s).atlas.charts.foot I J ↔
        ∃ y, GA.Foot (A.atlas t s).atlas.transitions I J y x
  empty : ∀ x, ∃ b : StableThickened ((∅ : Finset (Labels A t s)).map label),
    Quot.mk _ b = (chart ∅ ((A.atlas t s).atlas.base x)).val ∧
    ∃ a : StableTrajectory (B.σ t.σ) (B.minus t) (B.plus t),
      Quot.mk _ a = R.read t x.val ∧ HEq a.1.2.toData b.1.2.traj
  cover : ∀ x, ∃ I y, y ∈ (A.atlas t s).atlas.charts.reg I ∧
    GA.Foot (A.atlas t s).atlas.transitions ∅ I y ((A.atlas t s).atlas.base x)

attribute [local instance] LinearizationBundle.instCarrier LinearizationBundle.modCarrier
  LinearizationBundle.instTarget LinearizationBundle.modTarget
  LinearizationBundle.instQuotient LinearizationBundle.modQuotient

def Oriented {A : FA.EquivariantCornerAtlas D} {R : Realization B D}
    (orient : FA.CornerAtlas.EquivariantCoherentOrientation D A)
    {t : FA.FlowTriple B.P} {s : D.X.Strata t} (C : Charts U R A t s) : Prop :=
  ∀ x I y, GA.Foot (A.atlas t s).atlas.transitions ∅ I y ((A.atlas t s).atlas.base x) →
    y ∈ (A.atlas t s).atlas.charts.reg I →
    ∀ (b : StableThickened (I.map C.label)) (hb : Quot.mk _ b = (C.chart I y).val),
    let P := (C.pkg I).data
    let L := P.linearization b.1
    ∃ (m : ℕ) (coeff : L.carrier →L[ℝ] (C.pkg I).V), (m : ℤ) + EL.operatorIndex L.data.linearized =
      P.dimension (B.P.grade _ t.p) (B.P.grade _ t.q) s.codim ∧
      (∀ᶠ v in 𝓝 (0 : L.carrier), ∀ α : ↥(I.map C.label),
        (L.data.vary v).coeff α = P.coordinate α (P.obstructionSection (Quot.mk _ b) + coeff v)) ∧
      ANGluingStatement P (R.stratum t s) b (by
        rw [hb]
        exact (C.chart I y).property) L ⊤ coeff m ∧
      Nonempty (↥((orient.O t s).fiber x) ≃ₗ[ℤ]
        (((AN.vectorOrientation (EuclideanSpace ℝ (Fin m))).carrier ⊗[ℤ]
          EL.fredholmOrientation L.data.linearized) ⊗[ℤ]
          EL.orientationRightDual (AN.vectorOrientation (C.pkg I).V).carrier))

def Actual (U : ∀ r, 1 ≤ r → AN.FloerUniversalCurve r (Bm r) (Cm r) (IBm r) (ICm r)) (B : Parameter M) : Prop :=
  ∃ (D : B.Diagram) (R : Realization B D) (A : FA.EquivariantCornerAtlas D)
    (orient : FA.CornerAtlas.EquivariantCoherentOrientation D A),
    ∀ t s, ∃ C : Charts U R A t s, Oriented orient C

def Geometry (M : GW.ClosedSymplectic E X) : Prop :=
  HF08CappedGeometry M ∧ HF08CompactTrajectoryGeometry M ∧ Continuation M ∧
  Trajectories M ∧ RevisedNeckAnalysis ∧
  ∃ (Bm Cm : ℕ → Type) (_ : ∀ r, TopologicalSpace (Bm r)) (_ : ∀ r, TopologicalSpace (Cm r))
  (EBm : ℕ → Type) (_ : ∀ r, NormedAddCommGroup (EBm r)) (_ : ∀ r, NormedSpace ℝ (EBm r))
  (HBm : ℕ → Type) (_ : ∀ r, TopologicalSpace (HBm r))
  (ECm : ℕ → Type) (_ : ∀ r, NormedAddCommGroup (ECm r)) (_ : ∀ r, NormedSpace ℝ (ECm r))
  (HCm : ℕ → Type) (_ : ∀ r, TopologicalSpace (HCm r))
  (IBm : ∀ r, ModelWithCorners ℝ (EBm r) (HBm r)) (ICm : ∀ r, ModelWithCorners ℝ (ECm r) (HCm r))
  (_ : ∀ r, ChartedSpace (HBm r) (Bm r)) (_ : ∀ r, ChartedSpace (HCm r) (Cm r))
  (U : ∀ r, 1 ≤ r → AN.FloerUniversalCurve r (Bm r) (Cm r) (IBm r) (ICm r)),
    (∀ r h, (U r h).IsUniversal) ∧ ∃ B : Parameter M, Actual U B

end Ordinary
end ImplicitAtlas.Full.HF
end
