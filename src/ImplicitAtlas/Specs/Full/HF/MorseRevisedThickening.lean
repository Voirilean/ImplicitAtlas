import ImplicitAtlas.Specs.Full.HF.MorseFixedBranch
import ImplicitAtlas.Specs.Full.AN.Floer.SubcurveContraction

/-! Pardon Def. 10.6.1: B uses the same thickening data as A, but
contracts exactly the unstable marked Morse cylinders before identifying
the marked curve with the universal fibre. The geometric and analytic
existence assertions are stated as obligations, not assumed theorems. -/
noncomputable section
open scoped Manifold ContDiff Topology Classical
open Set
namespace ImplicitAtlas.Full.HF

/-- Abstract contraction data, retaining exactly the locked target fields.
The geometric instance below uses an actual generated quotient relation. -/
structure MorseContractionData {B P : Type} {Pst : Type}
    (branch : P → B) (unstable morse : Set B) (marks : Set P) where
  contracted : Set B
  contracted_eq : contracted = unstable
  unstable_morse : unstable ⊆ morse
  contract : P → Pst
  preserve_marks : Set.InjOn contract marks
  collapse : ∀ c ∈ contracted, ∀ x y : P, branch x = c → branch y = c →
    contract x = contract y

def revisedPerturbationDomain {P : Type} (onBlock smooth contracted : Set P) : Set P :=
  {x | (x ∈ onBlock ∧ x ∈ smooth) ∧ x ∉ contracted}

/-! The central marked subcurve at an actual trajectory. -/
section Contraction
variable {k : ℕ} (T : AN.FloerCylinderTree k) (S : Set T.Branch)
  {r : ℕ} (pts : Fin r → T.Preimage)

/-- The exact special-point count: two ends on main cylinders, zero
on bubbles, all incident bubble-node sides, and the actual new marks on
the component. It agrees with the count of AN.FloerSlices in Def.10.6.1. -/
def markedSpecialCount (c : T.Branch) : ℕ :=
  (if T.IsBubbleBranch c then 0 else 2) + T.nodeSides c +
    (Finset.univ.filter fun i : Fin r => (pts i).1 = c).card

/-- Only components in this particular block are counted as unstable. -/
def markedUnstableBranches : Set T.Branch :=
  {c | c ∈ S ∧ markedSpecialCount T pts c < 3}

abbrev MarkedBlockPoint := {q : T.Preimage // q.1 ∈ S}

abbrev SurvivingBlockPoint :=
  {q : T.Preimage // q.1 ∈ S ∧ q.1 ∉ markedUnstableBranches T S pts}

/-- The elementary relation includes the actual nodal gluing and the
collapse of each unstable component. No other identifications are added
except those forced by equivalence closure. -/
def markedCollapseRel (x y : MarkedBlockPoint T S) : Prop :=
  T.GlueRel x.val y.val ∨
    (x.val.1 = y.val.1 ∧ x.val.1 ∈ markedUnstableBranches T S pts)

def markedCollapseSetoid : Setoid (MarkedBlockPoint T S) :=
  Relation.EqvGen.setoid (markedCollapseRel T S pts)

abbrev StabilizedMarkedBlock := Quotient (markedCollapseSetoid T S pts)

def contractMarkedBlock (q : MarkedBlockPoint T S) : StabilizedMarkedBlock T S pts :=
  Quotient.mk _ q

theorem contractMarkedBlock_eq_iff (x y : MarkedBlockPoint T S) :
    contractMarkedBlock T S pts x = contractMarkedBlock T S pts y ↔
      Relation.EqvGen (markedCollapseRel T S pts) x y :=
  Quotient.eq

/-- The genuine marked points include BOTH block ends as well as all
the extra actual intersections. -/
def blockMarkedPoints (xm xp : T.Preimage) : Set (MarkedBlockPoint T S) :=
  {q | q.val = xm ∨ q.val = xp ∨ ∃ i, q.val = pts i}

def markedContraction (xm xp : T.Preimage) (morse : Set T.Branch)
    (hm : markedUnstableBranches T S pts ⊆ morse)
    (hmarks : Set.InjOn (contractMarkedBlock T S pts) (blockMarkedPoints T S pts xm xp)) :
    MorseContractionData (Pst := StabilizedMarkedBlock T S pts)
      (fun q : MarkedBlockPoint T S => q.val.1) (markedUnstableBranches T S pts)
      morse (blockMarkedPoints T S pts xm xp) where
  contracted := markedUnstableBranches T S pts
  contracted_eq := rfl
  unstable_morse := hm
  contract := contractMarkedBlock T S pts
  preserve_marks := hmarks
  collapse := by
    intro c hc x y hx hy
    apply Quotient.sound
    exact Relation.EqvGen.rel _ _ (Or.inr ⟨hx.trans hy.symm, hx ▸ hc⟩)

end Contraction

section Fibre
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {EX : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX] {HX : Type} [TopologicalSpace HX]
  {EY : Type} [NormedAddCommGroup EY] [NormedSpace ℝ EY] {HY : Type} [TopologicalSpace HY]
  {IX : ModelWithCorners ℝ EX HX} {IY : ModelWithCorners ℝ EY HY}
  [ChartedSpace HX X] [ChartedSpace HY Y]

/-- The analogue of FibreIdentification for C_alpha^st. The stable
nodal curve is the actual generated quotient of the marked block;
its normalization consists exactly of the surviving spheres. The
fibre is a fibre of the original universal 2+r marked stable curve.
This couples the quotient, the normalized holomorphic charts, gluing
and the marked points, including images of collapsed components. -/
structure StabilizedFibreIdentification {k : ℕ} (T : AN.FloerCylinderTree k)
    (S : Set T.Branch) (xm xp : T.Preimage) {r : ℕ} (Uc : AN.FloerUniversalCurve r X Y IX IY)
    (pts : Fin r → T.Preimage) where
  base : X
  iso : StabilizedMarkedBlock T S pts ≃ Uc.family.family.fibre base
  quotient : Topology.IsQuotientMap (fun q : MarkedBlockPoint T S =>
    iso (contractMarkedBlock T S pts q))
  lift : SurvivingBlockPoint T S pts ≃ (Uc.geometry.norm base).surface.carrier
  holomorphic : ∀ (c : T.Branch) (hc : c ∈ S ∧ c ∉ markedUnstableBranches T S pts),
    MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun x : AN.RiemannSphere => lift ⟨(c,x), hc⟩)
  commutes : ∀ q : SurvivingBlockPoint T S pts,
    (Uc.geometry.norm base).ν (lift q) = iso (contractMarkedBlock T S pts ⟨q.val,q.property.1⟩)
  minus_mem : xm.1 ∈ S
  plus_mem : xp.1 ∈ S
  marks_mem : ∀ i, (pts i).1 ∈ S
  minus : (iso (contractMarkedBlock T S pts ⟨xm,minus_mem⟩)).val = Uc.family.end0 base
  plus : (iso (contractMarkedBlock T S pts ⟨xp,plus_mem⟩)).val = Uc.family.end1 base
  marks : ∀ i, (iso (contractMarkedBlock T S pts ⟨pts i,marks_mem i⟩)).val = Uc.family.extra i base
  marks_preserved : Set.InjOn (contractMarkedBlock T S pts) (blockMarkedPoints T S pts xm xp)
  collapsed_special : ∀ q : MarkedBlockPoint T S, q.val.1 ∈ markedUnstableBranches T S pts →
    (iso (contractMarkedBlock T S pts q)).val ∈ Uc.special

namespace StabilizedFibreIdentification
variable {k : ℕ} {T : AN.FloerCylinderTree k} {S : Set T.Branch}
  {xm xp : T.Preimage} {r : ℕ} {Uc : AN.FloerUniversalCurve r X Y IX IY}
  {pts : Fin r → T.Preimage} (φ : StabilizedFibreIdentification T S xm xp Uc pts)

def point (q : MarkedBlockPoint T S) : Y :=
  (φ.iso (contractMarkedBlock T S pts q)).val

def survivorPoint (q : SurvivingBlockPoint T S pts) : Y :=
  ((Uc.geometry.norm φ.base).ν (φ.lift q)).val

theorem survivorPoint_eq (q : SurvivingBlockPoint T S pts) :
    φ.survivorPoint q = φ.point ⟨q.val,q.property.1⟩ := congrArg Subtype.val (φ.commutes q)

/-- The differential on surviving spheres, using the actual normalized
fibre map; the perturbation will be zero on contracted spheres. -/
def verticalDerivative (q : SurvivingBlockPoint T S pts) (w : ℂ) :
    Uc.family.family.vertical IX IY (φ.survivorPoint q) :=
  (Uc.geometry.norm φ.base).dν (φ.lift q)
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun y : AN.RiemannSphere => φ.lift ⟨(q.val.1,y),q.property⟩) q.val.2 w)

theorem point_eq_iff (q q' : MarkedBlockPoint T S) :
    φ.point q = φ.point q' ↔ Relation.EqvGen (markedCollapseRel T S pts) q q' := by
  rw [← contractMarkedBlock_eq_iff]
  exact ⟨fun h => φ.iso.injective (Subtype.ext h), fun h => congrArg (fun z => (φ.iso z).val) h⟩

end StabilizedFibreIdentification
end Fibre

section Revised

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

/-- The same datum indices and raw building as in HF04. The only
change of trajectory data is the stabilized marked-fibre identification,
with unstable branches required to be precisely a subset of Morse main
cylinders. Intersection data are the genuine HF04 geometric conditions. -/
structure RevisedThickenedData (J : Finset (FloerThickeningIndex U σ γm γp)) (k : ℕ) where
  traj : FloerTrajectoryData σ γm γp k
  fit : ∀ α : J, AN.FloerStratumFit α.1.stratum traj.line traj.building.orbit
  pts : ∀ α : J, Fin α.1.datum.core.r → traj.tree.Preimage
  ident : ∀ α : J, StabilizedFibreIdentification traj.tree (blockBranches (fit α) α.1.block traj.tree)
    (blockMinus (fit α) α.1.block traj.tree) (blockPlus (fit α) α.1.block traj.tree)
    (U α.1.datum.core.r α.1.datum.core.one_le_r) (pts α)
  coeff : ∀ α : J, α.1.datum.obstruction.carrier
  card_eq : ∀ α : J, Nat.card {q : traj.tree.Preimage //
      q.1 ∈ blockBranches (fit α) α.1.block traj.tree ∧
      traj.faceMap (α.1.stratum.blockFace α.1.block) q ∈ α.1.datum.core.D.carrier} =
    α.1.datum.core.r
  marks_range : ∀ α : J, Set.range (pts α) = {q : traj.tree.Preimage |
      q.1 ∈ blockBranches (fit α) α.1.block traj.tree ∧
      traj.faceMap (α.1.stratum.blockFace α.1.block) q ∈ α.1.datum.core.D.carrier}
  marks_injective : ∀ α : J, Function.Injective (pts α)
  smoothPoint : ∀ (α : J) (q : traj.tree.Preimage),
    q.1 ∈ blockBranches (fit α) α.1.block traj.tree →
    traj.faceMap (α.1.stratum.blockFace α.1.block) q ∈ α.1.datum.core.D.carrier →
    traj.tree.IsSmoothPoint q
  transverse : ∀ (α : J) (q : traj.tree.Preimage),
    q.1 ∈ blockBranches (fit α) α.1.block traj.tree →
    traj.faceMap (α.1.stratum.blockFace α.1.block) q ∈ α.1.datum.core.D.carrier →
    LinearMap.range (mfderiv 𝓘(ℝ, ℂ) (AN.floerAmbientModel I (α.1.stratum.blockDim α.1.block))
        (fun y : AN.RiemannSphere =>
          traj.faceMap (α.1.stratum.blockFace α.1.block) (q.1, y)) q.2).toLinearMap ⊔
      α.1.datum.core.D.tangent (traj.faceMap (α.1.stratum.blockFace α.1.block) q) = ⊤
  avoidsEss : ∀ α : J,
    closure (traj.faceMap (α.1.stratum.blockFace α.1.block) ''
      {q : traj.tree.Preimage | q.1 ∈ blockBranches (fit α) α.1.block traj.tree}) ∩
      α.1.datum.core.D.essBoundary = ∅
  only_morse_unstable : ∀ α : J,
    markedUnstableBranches traj.tree (blockBranches (fit α) α.1.block traj.tree) (pts α) ⊆
      {c | c ∈ blockBranches (fit α) α.1.block traj.tree ∧
        traj.building.IsMorseMain c}


namespace RevisedThickenedData
variable {J : Finset (FloerThickeningIndex U σ γm γp)} {k : ℕ} (d : RevisedThickenedData J k)

abbrev branches (α : J) := blockBranches (d.fit α) α.1.block d.traj.tree

def unstable (α : J) := markedUnstableBranches d.traj.tree (d.branches α) (d.pts α)

def morse (α : J) : Set d.traj.tree.Branch :=
  {c | c ∈ d.branches α ∧ d.traj.building.IsMorseMain c}

/-- The locked abstract contraction data instantiated on the actual
block of the normalized original curve, with actual mark preservation. -/
def contraction (α : J) :=
  markedContraction d.traj.tree (d.branches α) (d.pts α)
    (blockMinus (d.fit α) α.1.block d.traj.tree)
    (blockPlus (d.fit α) α.1.block d.traj.tree)
    (d.morse α) (d.only_morse_unstable α) (d.ident α).marks_preserved

/-- The revised perturbation domain in the normalization: on the
specified factor, the stabilized fibre is smooth and the component
survives. All collapsed components are excluded. -/
def termDomain (α : J) : Set (d.traj.tree.Preimage × ℂ) :=
  revisedPerturbationDomain
    {x | x.1.1 ∈ d.branches α}
    {x | ∃ h : x.1.1 ∈ d.branches α ∧ x.1.1 ∉ d.unstable α,
      (d.ident α).survivorPoint ⟨x.1,h⟩ ∈
        (U α.1.datum.core.r α.1.datum.core.one_le_r).family.family.smoothLocus
          (IBm α.1.datum.core.r) (ICm α.1.datum.core.r)}
    {x | x.1.1 ∈ d.unstable α}

/-- The term is pulled back along the actual surviving normalized
fibre isomorphism. The complex-antilinear projection is exactly as in
(10.3.1), with zero components in the cylinder factor. -/
def term (α : J) (x : ↥(d.termDomain α)) : E × (ℝ × ℝ) :=
  let H := Classical.choose x.property.1.2
  let q : SurvivingBlockPoint d.traj.tree (d.branches α) (d.pts α) := ⟨x.val.1,H⟩
  ((AN.antilinearPart (fun w : ℂ => Complex.I * w)
    ((σ.almostComplex (d.traj.line.line (d.traj.tree.pieceOf x.1.1.1)
      (d.traj.tree.cylinder (d.traj.tree.pieceOf x.1.1.1) x.1.1.1 x.1.1.2).2)).endo
        (d.traj.building.value x.1.1))
    (fun w : ℂ => α.1.datum.lam.value (d.coeff α)
      ⟨(d.ident α).survivorPoint q, Classical.choose_spec x.property.1.2⟩
      (d.traj.building.value x.1.1)
      ((d.ident α).verticalDerivative q w)) x.1.2 : E), (0,0))

def residual : d.traj.tree.Preimage × ℂ → E × (ℝ × ℝ) :=
  fun x => d.traj.dbar x + ∑ α ∈ Finset.univ, extendedTerm (d.termDomain α) (d.term α) x

def Equation : Prop := ∀ x, d.residual x = 0

/-- Literal zero extension on each contracted component. -/
theorem extendedTerm_contracted (α : J) (x : d.traj.tree.Preimage × ℂ)
    (hx : x.1.1 ∈ d.unstable α) :
    extendedTerm (d.termDomain α) (d.term α) x = 0 := by
  unfold extendedTerm
  apply dif_neg
  intro h
  exact h.2 hx

set_option maxHeartbeats 1000000 in
/-- At smooth image points of contracted components, the original
perturbation itself vanishes because the image is special. -/
theorem perturbation_contracted_zero (α : J) (q : MarkedBlockPoint d.traj.tree (d.branches α))
    (hc : q.val.1 ∈ d.unstable α)
    (hs : (d.ident α).point q ∈
      (U α.1.datum.core.r α.1.datum.core.one_le_r).family.family.smoothLocus
        (IBm α.1.datum.core.r) (ICm α.1.datum.core.r)) :
    α.1.datum.lam.value (d.coeff α) ⟨(d.ident α).point q,hs⟩
      (d.traj.building.value q.val) = 0 := by
  obtain ⟨W,ho,hspec,hzero⟩ := α.1.datum.lam.zero_near_special
  have hmem : ((d.ident α).point q, d.traj.building.value q.val) ∈ W :=
    hspec ⟨(d.ident α).collapsed_special q hc, Set.mem_univ _⟩
  exact hzero (d.coeff α) ((d.ident α).point q) hs (d.traj.building.value q.val) hmem

end RevisedThickenedData

/-- B-thickened solutions impose exactly the revised thickened equation
on the raw data, not a separate unperturbed Floer equation. -/
structure RevisedThickenedTrajectory (J : Finset (FloerThickeningIndex U σ γm γp)) (k : ℕ) extends
    RevisedThickenedData J k where
  equation : toRevisedThickenedData.Equation

structure RevisedThickenedTrajectory.Iso {J : Finset (FloerThickeningIndex U σ γm γp)} {k : ℕ}
    (a b : RevisedThickenedTrajectory J k) where
  curve : FloerTrajectoryData.Iso a.traj b.traj
  block_iff : ∀ (α : J) (c : a.traj.tree.Branch),
    c ∈ a.branches α ↔ curve.branch c ∈ b.branches α
  contracted_iff : ∀ (α : J) (c : a.traj.tree.Branch),
    c ∈ a.unstable α ↔ curve.branch c ∈ b.unstable α
  base_eq : ∀ α : J, (a.ident α).base = (b.ident α).base
  point_eq : ∀ (α : J) (q : a.traj.tree.Preimage)
    (hq : q.1 ∈ blockBranches (a.fit α) α.1.block a.traj.tree)
    (hq' : (preimageMap curve.branch curve.mob q).1 ∈
      blockBranches (b.fit α) α.1.block b.traj.tree),
    (b.ident α).point ⟨preimageMap curve.branch curve.mob q, hq'⟩ = (a.ident α).point ⟨q, hq⟩
  coeff_eq : ∀ α : J, a.coeff α = b.coeff α
  marks_eq : ∀ (α : J) (i : Fin α.1.datum.core.r),
    b.pts α i = preimageMap curve.branch curve.mob (a.pts α i)

/-- An `I`-thickened Floer trajectory is **stable** iff its automorphism group is finite. -/
def RevisedThickenedTrajectory.IsStable {J : Finset (FloerThickeningIndex U σ γm γp)} {k : ℕ}
    (a : RevisedThickenedTrajectory J k) : Prop :=
  Finite (RevisedThickenedTrajectory.Iso a a)

variable (J : Finset (FloerThickeningIndex U σ γm γp))

/-- `I`-thickened Floer trajectories with any number of pieces. -/
abbrev AnyRevisedThickened : Type 1 := Σ k : ℕ, RevisedThickenedTrajectory J k

/-- The stable `I`-thickened Floer trajectories of type `(σ, p, q)^{≤𝔰}`. -/
abbrev StableRevisedThickened : Type 1 := {a : AnyRevisedThickened J // a.2.IsStable}

/-- Isomorphism of `I`-thickened Floer trajectories of possibly different declared length. -/
def RevisedThickenedIso (a b : AnyRevisedThickened J) : Prop :=
  ∃ h : a.1 = b.1, Nonempty (RevisedThickenedTrajectory.Iso a.2 (h ▸ b.2))

/-- **The set `M̄(σ, p, q)^{≤𝔰}_I`** of isomorphism classes of stable `I`-thickened Floer trajectories. -/
def RevisedThickenedModuli : Type 1 :=
  Quot fun a b : StableRevisedThickened J => RevisedThickenedIso J a.1 b.1

/-- `RevisedThickenedIso` is an equivalence relation (statement). -/
def RevisedThickenedIsoEquivalence : Prop := Equivalence (RevisedThickenedIso J)

/-- **The section `s_I = (e_α)_{α ∈ I}`** of the thickened moduli space: the coefficients. -/
def RevisedThickenedModuli.coeffSection (x : RevisedThickenedModuli J) : ∀ α : J, α.1.datum.obstruction.carrier :=
  Quot.lift (fun a : StableRevisedThickened J => a.1.2.coeff) (by
    intro a b h
    obtain ⟨⟨k, a⟩, ha⟩ := a
    obtain ⟨⟨k', b⟩, hb⟩ := b
    obtain ⟨hk, ⟨iso⟩⟩ := h
    dsimp only at hk
    subst hk
    funext α
    exact iso.coeff_eq α) x

/-! ### Topology -/


/-- The compactified joint graph of the actual raw building and the
stabilized fibre map on the marked block. It records phi itself, not
just the base point of the universal fibre. The contracted spheres
are included via their constant image in the stabilized curve. -/
def RevisedThickenedData.markedGraph {J : Finset (FloerThickeningIndex U σ γm γp)} {k : ℕ}
    (d : RevisedThickenedData J k) (α : J) :
    Set (GraphSpace M n × Cm α.1.datum.core.r) :=
  closure {y | ∃ q : MarkedBlockPoint d.traj.tree (d.branches α),
    q.val.2 ∈ AN.cylinderDomain d.traj.tree.main d.traj.tree.negEnd d.traj.tree.posEnd
      (d.traj.tree.pieceOf q.val.1) q.val.1 ∧
    y = ((d.traj.building.value q.val,
      (d.traj.tree.cylinder (d.traj.tree.pieceOf q.val.1) q.val.1 q.val.2).1,
      d.traj.line.line (d.traj.tree.pieceOf q.val.1)
        (d.traj.tree.cylinder (d.traj.tree.pieceOf q.val.1) q.val.1 q.val.2).2),
      (d.ident α).point q)}


open Classical in
/-- Same pointwise joint readout as A, with stabilized fibre coordinates
on the actual selected blocks including contracted branches. -/
def RevisedThickenedData.jointReadout {J : Finset (FloerThickeningIndex U σ γm γp)} {k : ℕ}
    (d : RevisedThickenedData J k) (q : d.traj.tree.Preimage) : JointMarkedSpace J :=
  ((d.traj.building.value q,
      (d.traj.tree.cylinder (d.traj.tree.pieceOf q.1) q.1 q.2).1,
      d.traj.line.line (d.traj.tree.pieceOf q.1)
        (d.traj.tree.cylinder (d.traj.tree.pieceOf q.1) q.1 q.2).2),
      fun i => let α := jointLabel J i
        if h : q.1 ∈ d.branches α then
        Sum.inr ((d.ident α).point ⟨q,h⟩) else Sum.inl ())

/-- Simultaneous observation graph. -/
def RevisedThickenedData.jointMarkedGraph
    {J : Finset (FloerThickeningIndex U σ γm γp)} {k : ℕ}
    (d : RevisedThickenedData J k) : Set (JointMarkedSpace J) :=
  closure {y | ∃ q : d.traj.tree.Preimage,
    q.2 ∈ AN.cylinderDomain d.traj.tree.main d.traj.tree.negEnd d.traj.tree.posEnd
      (d.traj.tree.pieceOf q.1) q.1 ∧ y = d.jointReadout q}

/-- B uses literally the same ambient metrics as A, now applied to the
revised marked graphs. The former independent metric could not express
the comparison of A and B as an identity on the uncontracted graphs. -/
structure RevisedMetricData (J : Finset (FloerThickeningIndex U σ γm γp)) where
  old : ThickenedMetricData J

/-- Preserve the existing consumer API; the individual marked metric is
no longer independently chosen. -/
abbrev RevisedMetricData.joint {J : Finset (FloerThickeningIndex U σ γm γp)} (md : RevisedMetricData J) (α : J) :=
  md.old.joint α

/-- Shared simultaneous marked-graph metric. -/
abbrev RevisedMetricData.jointAll {J : Finset (FloerThickeningIndex U σ γm γp)} (md : RevisedMetricData J) :=
  md.old.jointAll

variable {J}

/-- Closeness of actual graphs, joint marked-fibre graphs, fibre bases
and real perturbation coefficients. -/
def revisedThickenedBall (md : RevisedMetricData J) (a : StableRevisedThickened J) (ε : ℝ) :
    Set (StableRevisedThickened J) :=
  {b | GraphClose md.old.graph a.1.2.traj.graph b.1.2.traj.graph ε ∧
    GraphClose md.jointAll (a.1.2.toRevisedThickenedData.jointMarkedGraph)
      (b.1.2.toRevisedThickenedData.jointMarkedGraph) ε ∧ ∀ α : J,
    GraphClose (md.joint α) (a.1.2.toRevisedThickenedData.markedGraph α)
      (b.1.2.toRevisedThickenedData.markedGraph α) ε ∧
    md.old.baseDist α.1.datum.core.r ((a.1.2.ident α).base) ((b.1.2.ident α).base) < ε ∧
    md.old.coeffNorm α (a.1.2.coeff α - b.1.2.coeff α) < ε}

/-- The shared auxiliary universal domain records the *uncontracted*
whole curve, even when some partial labelled fibres contract components. -/
def RevisedThickenedData.wholeJointGraph {k r : ℕ} (md : RevisedMetricData J)
    (d : RevisedThickenedData J k) (L : FloerAuxMarks d.traj.tree r) :
    Set (JointMarkedSpace J × DM.PointedClasses 0 (2+r)) :=
  L.graph md.jointAll.metric md.old.graph.curves d.jointReadout
    (fun q => q.2 ∈ AN.cylinderDomain d.traj.tree.main d.traj.tree.negEnd d.traj.tree.posEnd
      (d.traj.tree.pieceOf q.1) q.1)

def revisedThickenedAuxBall (md : RevisedMetricData J) (a : StableRevisedThickened J)
    {r : ℕ} (L : FloerAuxMarks a.1.2.traj.tree r) (ε : ℝ) : Set (StableRevisedThickened J) :=
  {b | ∃ K : FloerAuxMarks b.1.2.traj.tree r,
    metricGraphClose (FloerAuxMarks.productMetric md.old.graph.metric md.old.graph.curves r)
      (b.1.2.traj.wholeGraph md.old.graph K) (a.1.2.traj.wholeGraph md.old.graph L) ε ∧
    (J.Nonempty → b ∈ revisedThickenedBall md a ε ∧
      metricGraphClose (FloerAuxMarks.productMetric md.jointAll.metric md.old.graph.curves r)
        (b.1.2.toRevisedThickenedData.wholeJointGraph md K)
        (a.1.2.toRevisedThickenedData.wholeJointGraph md L) ε)}

def RevisedGromovOpen (md : RevisedMetricData J) (V : Set (StableRevisedThickened J)) : Prop :=
  ∀ a ∈ V, ∀ (r : ℕ) (L : FloerAuxMarks a.1.2.traj.tree r), L.Rigid →
    ∃ ε : ℝ, 0 < ε ∧ revisedThickenedAuxBall md a L ε ⊆ V

def revisedThickenedTopology (md : RevisedMetricData J) : TopologicalSpace (StableRevisedThickened J) :=
  TopologicalSpace.generateFrom {S | (∃ (a : StableRevisedThickened J) (ε : ℝ), 0 < ε ∧
    S = revisedThickenedBall md a ε) ∨ RevisedGromovOpen md S}

def revisedThickenedModuliTopology (md : RevisedMetricData J) : TopologicalSpace (RevisedThickenedModuli J) :=
  @TopologicalSpace.coinduced _ _ (Quot.mk _) (revisedThickenedTopology md)

/-- Every actual rigidification presents the same quotient filter. This
geometric requirement must be realized in the revised atlas construction. -/
def RevisedBallsPresentGromov (md : RevisedMetricData J) : Prop :=
  letI := revisedThickenedModuliTopology md
  md.old.graph.HasUniversalTopology ∧
  (∀ a : StableRevisedThickened J, ∃ (r : ℕ) (L : FloerAuxMarks a.1.2.traj.tree r), L.Rigid) ∧
  ∀ (a : StableRevisedThickened J) (r : ℕ) (L : FloerAuxMarks a.1.2.traj.tree r), L.Rigid →
    ∀ V : Set (RevisedThickenedModuli J), Quot.mk _ a ∈ interior V ↔
      ∃ ε : ℝ, 0 < ε ∧ (Quot.mk _) '' revisedThickenedAuxBall md a L ε ⊆ V

/-! ### The group action `Γ_I = ∏_{α ∈ I} S_{r_α}` -/

/-- A relabeling isomorphism by `g = (g_α) ∈ Γ_I = ∏_{α ∈ I} S_{r_α}`: an isomorphism of the Floer
trajectories under which the `r_α` marked points are permuted by `g_α` (`marks_eq`), the base point
of the fibre and the point `φ_α(q)` are moved by the action `relabel` of `S_{r_α}` on the universal
curve (`base_eq`, `point_eq`), and the coefficient is moved by the representation `E_α`
(`coeff_eq`).  For `g = 1` this is an isomorphism in the sense of `RevisedThickenedTrajectory.Iso`. -/
structure RevisedThickenedTrajectory.Twisted {J : Finset (FloerThickeningIndex U σ γm γp)} {k : ℕ}
    (g : ∀ α : J, α.1.datum.Γ) (a b : RevisedThickenedTrajectory J k) where
  curve : FloerTrajectoryData.Iso a.traj b.traj
  block_iff : ∀ (α : J) (c : a.traj.tree.Branch),
    c ∈ a.branches α ↔ curve.branch c ∈ b.branches α
  contracted_iff : ∀ (α : J) (c : a.traj.tree.Branch),
    c ∈ a.unstable α ↔ curve.branch c ∈ b.unstable α
  base_eq : ∀ α : J, (b.ident α).base =
    (U α.1.datum.core.r α.1.datum.core.one_le_r).relabel.base (g α) (a.ident α).base
  point_eq : ∀ (α : J) (q : a.traj.tree.Preimage)
    (hq : q.1 ∈ blockBranches (a.fit α) α.1.block a.traj.tree)
    (hq' : (preimageMap curve.branch curve.mob q).1 ∈
      blockBranches (b.fit α) α.1.block b.traj.tree),
    (b.ident α).point ⟨preimageMap curve.branch curve.mob q, hq'⟩ =
      (U α.1.datum.core.r α.1.datum.core.one_le_r).relabel.total (g α)
        ((a.ident α).point ⟨q, hq⟩)
  coeff_eq : ∀ α : J, b.coeff α = α.1.datum.obstruction.action (g α) (a.coeff α)
  marks_eq : ∀ (α : J) (i : Fin α.1.datum.core.r),
    b.pts α (g α i) = preimageMap curve.branch curve.mob (a.pts α i)

/-- **The action of `Γ_I` on the thickened trajectories** (statement; Definition 9.2.4 as invoked in
Definition 10.3.2): every element of `Γ_I` carries every `I`-thickened trajectory to one of its
relabelings. -/
def RevisedThickenedActionStatement (J : Finset (FloerThickeningIndex U σ γm γp)) : Prop :=
  ∀ (g : ∀ α : J, α.1.datum.Γ) {k : ℕ} (a : RevisedThickenedTrajectory J k),
    ∃ b : RevisedThickenedTrajectory J k, Nonempty (RevisedThickenedTrajectory.Twisted g a b)

/-- The section `s_I` is `Γ_I`-equivariant: relabelings move the coefficients by the representation
(statement). -/
def RevisedCoeffSectionEquivariantStatement (J : Finset (FloerThickeningIndex U σ γm γp)) : Prop :=
  ∀ (g : ∀ α : J, α.1.datum.Γ) {k : ℕ} (a b : RevisedThickenedTrajectory J k),
    Nonempty (RevisedThickenedTrajectory.Twisted g a b) →
    ∀ α : J, b.coeff α = α.1.datum.obstruction.action (g α) (a.coeff α)

def RevisedThickenedData.IsRestriction {J J' : Finset (FloerThickeningIndex U σ γm γp)} (h : J ⊆ J')
    {k : ℕ} (b : RevisedThickenedData J' k) (a : RevisedThickenedData J k) : Prop :=
  a.traj = b.traj ∧ ∀ α : J, HEq (a.fit α) (b.fit ⟨α.1, h α.2⟩) ∧
    HEq (a.pts α) (b.pts ⟨α.1, h α.2⟩) ∧ HEq (a.ident α) (b.ident ⟨α.1, h α.2⟩) ∧
    a.coeff α = b.coeff ⟨α.1, h α.2⟩

/-- **Compatibility of the equation with forgetting** (statement): if the extra coefficients
`e_α`, `α ∈ J' \ J`, vanish, the restriction of a `J'`-thickened trajectory satisfies the
`J`-thickened equation (10.3.1) (the extra terms are zero by linearity of `λ_α`). -/
def RevisedRestrictionEquationStatement {J J' : Finset (FloerThickeningIndex U σ γm γp)}
    (h : J ⊆ J') : Prop :=
  ∀ {k : ℕ} (b : RevisedThickenedTrajectory J' k) (a : RevisedThickenedData J k),
    (∀ α : J', α.1 ∉ J → b.coeff α = 0) → RevisedThickenedData.IsRestriction h b.toRevisedThickenedData a → a.Equation



/-- The domain of the revised forgetful map is exactly the full
zero fibre of the new coefficient section on the larger thickening.
Existence of a stable restriction on each point is a geometric
obligation of the actual forgetful map, not built into this set. -/
def revisedThickenedFootprint {J J' : Finset (FloerThickeningIndex U σ γm γp)}
    (h : J ⊆ J') : Set (RevisedThickenedModuli J') :=
  {x | ∀ α : J', α.1 ∉ J → RevisedThickenedModuli.coeffSection J' x α = 0}

/-- A map is the actual forgetful map if its values are the stable
restrictions on representative trajectories, keeping all old data.
This condition identifies the map, independently of any openness claim. -/
def IsRevisedThickenedForgetMap {J J' : Finset (FloerThickeningIndex U σ γm γp)}
    (h : J ⊆ J') (ψ : ↥(revisedThickenedFootprint h) → RevisedThickenedModuli J) : Prop :=
  (∀ (b : StableRevisedThickened J') (_hx : Quot.mk _ b ∈ revisedThickenedFootprint h),
    ∃ (a : RevisedThickenedTrajectory J b.1.1), a.IsStable ∧
      RevisedThickenedData.IsRestriction h b.1.2.toRevisedThickenedData a.toRevisedThickenedData) ∧
  ∀ (b : StableRevisedThickened J') (a : RevisedThickenedTrajectory J b.1.1)
      (hx : Quot.mk _ b ∈ revisedThickenedFootprint h),
    a.IsStable → RevisedThickenedData.IsRestriction h b.1.2.toRevisedThickenedData a.toRevisedThickenedData →
    ∃ (a' : StableRevisedThickened J), ψ ⟨Quot.mk _ b, hx⟩ = Quot.mk _ a' ∧ a'.1.1 = b.1.1 ∧
      HEq a'.1.2 a

/-- Existence of the geometric forgetful map on the zero-coefficient
restriction domain. -/
def RevisedThickenedForgetStatement {J J' : Finset (FloerThickeningIndex U σ γm γp)} (h : J ⊆ J') : Prop :=
  ∃ ψ : ↥(revisedThickenedFootprint h) → RevisedThickenedModuli J, IsRevisedThickenedForgetMap h ψ

/-- The true footprint U_IJ is the image in the SMALLER thickening.
The proof that this is the geometric open footprint is an obligation;
the definition does not assume openness of either subset. -/
def revisedThickenedFootprintImage {J J' : Finset (FloerThickeningIndex U σ γm γp)}
    (h : J ⊆ J') (ψ : ↥(revisedThickenedFootprint h) → RevisedThickenedModuli J) :
    Set (RevisedThickenedModuli J) := Set.range ψ

/-- Each actual stable restriction of a representative is represented in
the footprint image. In particular the openness condition is not attached
to an arbitrarily chosen image unrelated to forgetting. -/
theorem IsRevisedThickenedForgetMap.restriction_mem_image
    {J J' : Finset (FloerThickeningIndex U σ γm γp)} {h : J ⊆ J'}
    {ψ : ↥(revisedThickenedFootprint h) → RevisedThickenedModuli J}
    (H : IsRevisedThickenedForgetMap h ψ) (b : StableRevisedThickened J')
    (a : RevisedThickenedTrajectory J b.1.1) (hx : Quot.mk _ b ∈ revisedThickenedFootprint h)
    (ha : a.IsStable) (hr : RevisedThickenedData.IsRestriction h b.1.2.toRevisedThickenedData a.toRevisedThickenedData) :
    ∃ a' : StableRevisedThickened J, Quot.mk _ a' ∈ revisedThickenedFootprintImage h ψ ∧
      a'.1.1 = b.1.1 ∧ HEq a'.1.2 a := by
  obtain ⟨a', he, hk, hh⟩ := H.2 b a hx ha hr
  exact ⟨a', ⟨⟨Quot.mk _ b, hx⟩, he⟩, hk, hh⟩

/-- The representative condition determines at most one forgetful map.
Thus a different open-image map cannot be substituted for the actual
forgetful map. -/
theorem IsRevisedThickenedForgetMap.unique
    {J J' : Finset (FloerThickeningIndex U σ γm γp)} {h : J ⊆ J'}
    {ψ ψ' : ↥(revisedThickenedFootprint h) → RevisedThickenedModuli J}
    (H : IsRevisedThickenedForgetMap h ψ) (H' : IsRevisedThickenedForgetMap h ψ') : ψ = ψ' := by
  funext x
  obtain ⟨b,hb⟩ := Quot.exists_rep x.val
  have hx : Quot.mk _ b ∈ revisedThickenedFootprint h := by rw [hb]; exact x.property
  obtain ⟨a,ha,hr⟩ := H.1 b hx
  obtain ⟨a₁,he₁,hk₁,hh₁⟩ := H.2 b a hx ha hr
  obtain ⟨a₂,he₂,hk₂,hh₂⟩ := H'.2 b a hx ha hr
  have hs₁ : a₁.1 = (⟨b.1.1,a⟩ : AnyRevisedThickened J) := Sigma.ext hk₁ hh₁
  have hs₂ : a₂.1 = (⟨b.1.1,a⟩ : AnyRevisedThickened J) := Sigma.ext hk₂ hh₂
  have hs : a₁ = a₂ := Subtype.ext (hs₁.trans hs₂.symm)
  have hx' : (⟨Quot.mk _ b,hx⟩ : ↥(revisedThickenedFootprint h)) = x := Subtype.ext hb
  rw [← hx', he₁, he₂, hs]


/-- The revised zero fibre has the actual unthickened Floer equation.
The empty-index solution therefore yields the usual solved trajectory. -/
def RevisedThickenedTrajectory.emptyUnthickened {k : ℕ}
    (a : RevisedThickenedTrajectory (∅ : Finset (FloerThickeningIndex U σ γm γp)) k) :
    FloerTrajectory σ γm γp k :=
  a.traj.solve (a.traj.equation_of_dbar_zero (by
    intro x
    have h := a.equation x
    simpa [RevisedThickenedData.Equation, RevisedThickenedData.residual] using h))


/-- At empty index there is no perturbation or contraction datum. The
identification of the revised quotient with the ordinary Floer quotient
must carry each representative to the solved trajectory just constructed
from its equation and its ordinary stability witness. -/
def RevisedEmptyIdentificationStatement
    (md : RevisedMetricData (∅ : Finset (FloerThickeningIndex U σ γm γp))) : Prop :=
  RevisedBallsPresentGromov md ∧ BallsPresentGromov (σ := σ) (γm := γm) (γp := γp) md.old.graph ∧
  ∃ e : @Homeomorph
      (RevisedThickenedModuli (∅ : Finset (FloerThickeningIndex U σ γm γp)))
      (FloerModuli σ γm γp)
      (revisedThickenedModuliTopology md) (gromovTopology md.old.graph),
    ∀ b : StableRevisedThickened (∅ : Finset (FloerThickeningIndex U σ γm γp)),
      ∃ hb : b.1.2.emptyUnthickened.IsStable,
        e (Quot.mk _ b) = StableTrajectory.mk b.1.2.emptyUnthickened hb

/-- The true footprint is the open image in the smaller thickening;
this is a property to be established in the small autonomous regime. -/
def RevisedThickenedFootprintOpenStatement {J J' : Finset (FloerThickeningIndex U σ γm γp)}
    (h : J ⊆ J') (md : RevisedMetricData J) : Prop :=
  RevisedBallsPresentGromov md ∧
  ∃ ψ : ↥(revisedThickenedFootprint h) → RevisedThickenedModuli J,
    IsRevisedThickenedForgetMap h ψ ∧
    @IsOpen _ (revisedThickenedModuliTopology md) (revisedThickenedFootprintImage h ψ)

/-- The revised datum agrees with an old A datum when no component
is contracted and the actual underlying raw trajectory, old marked
points, coefficients and fibre maps agree. -/
def RevisedThickenedData.ExtendsOld {J : Finset (FloerThickeningIndex U σ γm γp)}
    {k : ℕ} (b : RevisedThickenedData J k) (a : ThickenedData J k) : Prop :=
  b.traj = a.traj ∧ ∀ α : J, HEq (b.fit α) (a.fit α) ∧
    HEq (b.pts α) (a.pts α) ∧ b.coeff α = a.coeff α ∧
    b.unstable α = ∅ ∧ (b.ident α).base = (a.ident α).base ∧
    HEq (b.ident α).point (a.ident α).point

/-- The desired inclusion of the old A space into B (construction obligation): representatives
are carried to the uncontracted datum with the same maps, and the
image is exactly the locus of uncontracted representatives. The existing
HF04 A-fibre gluing contract requires an independent correction (see notes);
this property is not assumed or asserted as a theorem for that broken model. -/
def OldAtlasOpenEmbeddingStatement (J : Finset (FloerThickeningIndex U σ γm γp))
    (md : RevisedMetricData J) : Prop :=
  ∃ ι : ThickenedModuli J → RevisedThickenedModuli J,
    Function.Injective ι ∧
    @Continuous _ _ (thickenedModuliTopology md.old) (revisedThickenedModuliTopology md) ι ∧
    @IsOpenMap _ _ (thickenedModuliTopology md.old) (revisedThickenedModuliTopology md) ι ∧
    (∀ b : StableThickened J, ∃ b' : StableRevisedThickened J,
      ι (Quot.mk _ b) = Quot.mk _ b' ∧ b'.1.1 = b.1.1 ∧
        HEq b'.1.2.traj b.1.2.traj ∧
        ∀ h : b'.1.1 = b.1.1, (h ▸ b'.1.2).toRevisedThickenedData.ExtendsOld b.1.2.toThickenedData) ∧
    Set.range ι = {x | ∃ b' : StableRevisedThickened J,
      Quot.mk _ b' = x ∧ ∀ α : J, b'.1.2.toRevisedThickenedData.unstable α = ∅}

/-- The covering comparison for A included in B is the actual forgetful
square on the two zero domains, not a set-theoretic claim about unrelated
maps. The regularity inheritance for these squares belongs to Prop.
10.6.2 (the next card). -/
def OldAtlasForgetCompatibility {J J' : Finset (FloerThickeningIndex U σ γm γp)}
    (h : J ⊆ J') (ι : ThickenedModuli J → RevisedThickenedModuli J)
    (ι' : ThickenedModuli J' → RevisedThickenedModuli J')
    (ψ : ↥(thickenedFootprint h) → ThickenedModuli J)
    (ψ' : ↥(revisedThickenedFootprint h) → RevisedThickenedModuli J) : Prop :=
  ∀ x : ↥(thickenedFootprint h), ∃ y : ↥(revisedThickenedFootprint h),
    y.val = ι' x.val ∧ ψ' y = ι (ψ x)

/-- Compatibility transports every old covering image, with membership
of the lifted domain point retained for the eventual regularity comparison. -/
theorem OldAtlasForgetCompatibility.coverage
    {J J' : Finset (FloerThickeningIndex U σ γm γp)} {h : J ⊆ J'}
    {ι : ThickenedModuli J → RevisedThickenedModuli J}
    {ι' : ThickenedModuli J' → RevisedThickenedModuli J'}
    {ψ : ↥(thickenedFootprint h) → ThickenedModuli J}
    {ψ' : ↥(revisedThickenedFootprint h) → RevisedThickenedModuli J}
    (H : OldAtlasForgetCompatibility h ι ι' ψ ψ') :
    ι '' (Set.range ψ) ⊆ Set.range ψ' := by
  rintro z ⟨_,⟨x,rfl⟩,rfl⟩
  obtain ⟨y,hy,he⟩ := H x
  exact ⟨y,he⟩


/-- Actual Gromov metric data: base distances induce the specified
base topologies, and obstruction distances arise from real norms
on the actual coefficient spaces. This rules out declaring openness
using arbitrary unrelated pseudodistances. -/
def RevisedMetricFaithful (J : Finset (FloerThickeningIndex U σ γm γp))
    (md : RevisedMetricData J) : Prop :=
  (∀ r, 1 ≤ r → ∃ D : GraphMetric (Bm r), letI := D.metric
    ∀ x y, md.old.baseDist r x y = dist x y) ∧
  ∀ α : J,
    (∀ z, 0 ≤ md.old.coeffNorm α z) ∧
    (∀ z, md.old.coeffNorm α z = 0 ↔ z = 0) ∧
    (∀ z w, md.old.coeffNorm α (z + w) ≤ md.old.coeffNorm α z + md.old.coeffNorm α w) ∧
    ∀ (t : ℝ) z, md.old.coeffNorm α (t • z) = |t| * md.old.coeffNorm α z

/-- The relabeling action on the actual quotient, with the prescribed
geometric twisted representatives and equivariance on each coefficient. -/
def RevisedRelabelingStatement (J : Finset (FloerThickeningIndex U σ γm γp)) : Prop :=
  ∃ act : (∀ α : J, α.1.datum.Γ) → (RevisedThickenedModuli J ≃ RevisedThickenedModuli J),
    (∀ x, act 1 x = x) ∧
    (∀ g h x, act (g * h) x = act g (act h x)) ∧
    (∀ g (b : StableRevisedThickened J), ∃ a : StableRevisedThickened J,
      act g (Quot.mk _ b) = Quot.mk _ a ∧
      ∃ hk : a.1.1 = b.1.1,
        Nonempty (RevisedThickenedTrajectory.Twisted g b.1.2 (hk ▸ a.1.2))) ∧
    ∀ g x α, RevisedThickenedModuli.coeffSection J (act g x) α =
      α.1.datum.obstruction.action (g α) (RevisedThickenedModuli.coeffSection J x α)

/-- An actual revised face matching: compare the raw curve and all
thickening datums attached to its factors. The correspondence of indices
must preserve the actual datum, divisor coordinates, surviving components,
contracted components, marks, and stabilized fibre maps. -/
structure RevisedThickenedFaceMatch {m k : ℕ} (e : AN.FloerSimplex.Face m n)
    {τ : AN.FloerHamiltonianSimplex symp m}
    {γm' : τ.Orbit 0} {γp' : τ.Orbit (Fin.last m)}
    {J₀ : Finset (FloerThickeningIndex U τ γm' γp')}
    {J₁ : Finset (FloerThickeningIndex U σ γm γp)}
    (index : J₀ ≃ J₁) (a : RevisedThickenedTrajectory J₀ k) (b : RevisedThickenedTrajectory J₁ k) where
  curve : FloerTrajectoryData.Match (fun x y => y = AN.FloerSimplex.faceInclusion e x)
    (fun v w => w = e v) (fun x y => HEq x.2 y.2) a.traj b.traj
  datum : ∀ α : J₀, HEq α.1.datum (index α).1.datum
  block_iff : ∀ (α : J₀) (c : a.traj.tree.Branch),
    c ∈ a.branches α ↔ curve.branch c ∈ b.branches (index α)
  unstable_iff : ∀ (α : J₀) (c : a.traj.tree.Branch),
    c ∈ a.unstable α ↔ curve.branch c ∈ b.unstable (index α)
  marks : ∀ α : J₀, HEq (fun i => preimageMap curve.branch curve.mob (a.pts α i))
    (b.pts (index α))
  coeff : ∀ α : J₀, HEq (a.coeff α) (b.coeff (index α))
  base : ∀ α : J₀, HEq (a.ident α).base (b.ident (index α)).base
  divisor_coordinates : ∀ (α : J₀) (q : a.traj.tree.Preimage), q.1 ∈ a.branches α →
    HEq (a.traj.faceMap (α.1.stratum.blockFace α.1.block) q)
      (b.traj.faceMap ((index α).1.stratum.blockFace (index α).1.block) (preimageMap curve.branch curve.mob q))
  points : ∀ (α : J₀) (q : a.traj.tree.Preimage) (h : q.1 ∈ a.branches α),
    HEq ((a.ident α).point ⟨q,h⟩)
      ((b.ident (index α)).point ⟨preimageMap curve.branch curve.mob q,(block_iff α q.1).mp h⟩)

/-- A compatible face map on revised thickened classes is a geometric
construction obligation. It is pinned to the actual face, raw curve,
and compatible thickening index correspondence. -/
def RevisedThickenedFaceStatement {m : ℕ} (e : AN.FloerSimplex.Face m n)
    (τ : AN.FloerHamiltonianSimplex symp m) (_h : IsFaceOf e τ σ)
    (_he0 : e 0 = 0) (_he1 : e (Fin.last m) = Fin.last n)
    (γm' : τ.Orbit 0) (γp' : τ.Orbit (Fin.last m))
    (_hm : HEq γm' γm) (_hp : HEq γp' γp)
    {J₀ : Finset (FloerThickeningIndex U τ γm' γp')}
    {J₁ : Finset (FloerThickeningIndex U σ γm γp)}
    (index : J₀ ≃ J₁) (md₀ : RevisedMetricData J₀) (md₁ : RevisedMetricData J₁) : Prop :=
  ∃ face : RevisedThickenedModuli J₀ → RevisedThickenedModuli J₁,
    Function.Injective face ∧
    @Continuous _ _ (revisedThickenedModuliTopology md₀) (revisedThickenedModuliTopology md₁) face ∧
    @IsClosedMap _ _ (revisedThickenedModuliTopology md₀) (revisedThickenedModuliTopology md₁) face ∧
    ∀ (k : ℕ) (a : RevisedThickenedTrajectory J₀ k) (ha : a.IsStable),
      ∃ (b : RevisedThickenedTrajectory J₁ k) (hb : b.IsStable),
        face (Quot.mk _ ⟨⟨k,a⟩,ha⟩) = Quot.mk _ ⟨⟨k,b⟩,hb⟩ ∧
          Nonempty (RevisedThickenedFaceMatch e index a b)

end Revised


/-! Openness here is restricted to the genuine small autonomous Morse
regime. The proofs of Lemma 10.5.4 and the actual Gromov comparison
remain obligations; this is not a statement about arbitrary H or metrics. -/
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

/-- The open revised footprints require the
same smallness premise as Lemma 10.5.4. The positive bound precedes
the scale, simplex and endpoints, and the topology is geometric. -/
def SmallMorseRevisedOpennessStatement (J₀ : MC.CompatibleJ M) (H₀ : X → ℝ) : Prop :=
  ∀ F : MC.GradientFlow J₀ H₀, MC.IsMorseSmale F →
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) δ,
      ∀ (n : ℕ) (σ : AN.FloerHamiltonianSimplex M.symp n),
        IsAutonomousSimplex J₀ (smallMorse H₀ ε) σ →
        ∀ (γm : σ.Orbit 0) (γp : σ.Orbit (Fin.last n))
          (J J' : Finset (FloerThickeningIndex U σ γm γp)) (h : J ⊆ J')
          (md : RevisedMetricData J), RevisedMetricFaithful J md →
          RevisedThickenedFootprintOpenStatement h md

end SmallMorse

end ImplicitAtlas.Full.HF
end


