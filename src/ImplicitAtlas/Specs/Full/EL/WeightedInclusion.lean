import ImplicitAtlas.Specs.Full.EL.CylindricalElliptic
import ImplicitAtlas.Specs.Full.EL.NormalizedElliptic

/-! Vertical arrows in Pardon (B.5.7)–(B.5.8), with the main ends of C.4 retained.
The existence and analytic estimates are statements.

Both models share the **same punctured core** `D.coreSurf` (Pardon B.5.2, C.4): the ordinary
core carriers and norms are the punctured ones of `CylindricalEllipticData`, the bubble ends of
the ordinary model are filled back by the actual disc `bubbleDisc`, and the main ends stay
weighted cylinders in both rows.  The ordinary bubble operator is a smooth elliptic operator on
the full disc extending the end operator across the centre (`CylindricalEnd.HasBubbleDiscOperator`),
an input of `WeightedInclusionStatement` only. -/
noncomputable section
namespace ImplicitAtlas.Full.EL
open MeasureTheory

/-- The missing point belongs to the ordinary chart. -/
def bubbleDisc : Set PlaneCoord := Metric.ball 0 1

/-- Sign of the outward longitudinal coordinate relative to s. -/
def EndDirection.outwardSign : EndDirection → ℝ
  | .positive => 1
  | .negative => -1

/-- t = y 0 has period one, s = y 1. The holomorphic parameter is
exp(-ε ((s-N)+2πit)), with ε = +1 on positive and -1 on negative ends. -/
def bubbleParam (dir : EndDirection) (N : ℝ) (y : PlaneCoord) : PlaneCoord :=
  let r := Real.exp (-(dir.region N).distance y)
  let θ := -dir.outwardSign * (2 * Real.pi) * y 0
  !₂[r * Real.cos θ, r * Real.sin θ]

/-- The conjugated remainder after splitting off the centre value. -/
def discRemainder (dir : EndDirection) (N δ : ℝ) (f : PlaneCoord → ℝ) (y : PlaneCoord) : ℝ :=
  Real.exp (δ * (dir.region N).distance y) * (f (bubbleParam dir N y) - f 0)

/-- Pullback of a real one-form by the full differential, in either coordinate direction. -/
def discFormPull (dir : EndDirection) (N : ℝ) (ω : Fin 2 → PlaneCoord → ℝ)
    (j : Fin 2) (y : PlaneCoord) : ℝ :=
  ∑ i, (fderiv ℝ (bubbleParam dir N) y (planeDir j)) i * ω i (bubbleParam dir N y)

/-- The estimates in the remark after (B.5.7). The continuous representative
fixes the centre value. No constant is subtracted from a one-form. -/
def PullbackNormBound : Prop :=
  (∀ δ : ℝ, IntegrableOn (fun z : PlaneCoord => ‖z‖ ^ (-2 * δ)) bubbleDisc ↔ δ < 1) ∧
  ∀ (k : ℕ), IsStandingOrder k → ∀ δ : ℝ, 0 < δ → δ < 1 →
    ∃ C : ℝ, 0 < C ∧ ∀ (dir : EndDirection) (N : ℝ),
      let r := dir.region N
      (∀ f : PlaneCoord → ℝ, ContinuousOn f bubbleDisc → IsChartSobolev bubbleDisc k 2 f →
        IsEndSobolev r k (discRemainder dir N δ f) ∧
        |f 0| + endSobolevNorm r k (discRemainder dir N δ f) ≤
          C * chartSobolevNorm bubbleDisc k 2 f ∧
        ∀ z ∈ bubbleDisc, |f z - f 0| ≤ C * chartSobolevNorm bubbleDisc k 2 f * ‖z‖) ∧
      (∀ ω : Fin 2 → PlaneCoord → ℝ, (∀ i, IsChartSobolev bubbleDisc (k - 1) 2 (ω i)) →
        let g := fun (j : Fin 2) (y : PlaneCoord) =>
          Real.exp (δ * r.distance y) * discFormPull dir N ω j y
        (∀ j, IsEndSobolev r (k - 1) (g j)) ∧
        (∑ j, endSobolevNorm r (k - 1) (g j)) ≤
          C * ∑ i, chartSobolevNorm bubbleDisc (k - 1) 2 (ω i))

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Local coefficient in a complex frame of the disc, as in
CompactNormalizedBundle.zeroOne. The input records η(∂₀), and η(∂₁) = -J η(∂₀).
The output is the value of the pulled back form on ∂s. -/
def bubbleTargetPull (dir : EndDirection) (N : ℝ) (J : Matrix ι ι ℝ)
    (f : PlaneCoord → ι → ℝ) (y : PlaneCoord) : ι → ℝ :=
  let v := fderiv ℝ (bubbleParam dir N) y (planeDir 1)
  let a := f (bubbleParam dir N y)
  v 0 • a - v 1 • J.mulVec a

variable (D : CylindricalEllipticData ι)

/-- Same shape for both ordinary tuples. On a bubble these are actual disc
coefficients. Main source entries are conjugated, main target entries are raw. -/
abbrev OrdinaryTuple := SectionFamily D.A ι × (D.E → PlaneCoord → ι → ℝ)

/-- Ordinary means no cylinder on the bubble and the unchanged main exponent. -/
def ordinaryEndModel (δb δm : ℝ) (e : D.E) : Option ℝ :=
  let w := comparisonWeights δb δm false
  match (D.endData e).spectral with
  | .bubble .. => w.1
  | .main _ => some w.2

/-- Raw source in the strip frame, used for the collar and the weak equation. -/
def ordinarySrcExpr (δb δm : ℝ) (u : OrdinaryTuple D) (e : D.E) (y : PlaneCoord) : ι → ℝ :=
  let a := D.endData e
  match ordinaryEndModel D δb δm e with
  | none => u.2 e (bubbleParam a.direction a.start y)
  | some δ => Real.exp (-δ * a.region.distance y) • u.2 e y

/-- The exact representative-level vertical map of functions. -/
def incSrcRep (δb δm : ℝ) (u : OrdinaryTuple D) : SrcTuple D :=
  (u.1, fun e => match ordinaryEndModel D δb δm e with
    | none => u.2 e 0
    | some _ => 0,
   fun e y => match ordinaryEndModel D δb δm e with
    | none => Real.exp (δb * (D.endData e).region.distance y) •
        (ordinarySrcExpr D δb δm u e y - u.2 e 0)
    | some _ => u.2 e y)

/-- The exact representative-level vertical map of (0,1)-forms. -/
def incTgtRep (η : OrdinaryTuple D) : TgtTuple D :=
  (η.1, fun e => match (D.endData e).spectral with
    | .bubble J _ => bubbleTargetPull (D.endData e).direction (D.endData e).start J (η.2 e)
    | .main _ => η.2 e)

/-- The cylinder-coordinate jet of `u ∘ bubbleParam`: the derivative in the direction
`planeDir j` is `∑ i (∂_j bubbleParam)_i • ∂_i u` (chain rule). -/
def cylinderJet {Surf A : Type} {S : ChartSystem Surf A} (e : CylindricalEnd ι S)
    (y : PlaneCoord) (dv : Fin 2 → ι → ℝ) : Fin 2 → ι → ℝ :=
  fun j => ∑ i, (fderiv ℝ (bubbleParam e.direction e.start) y (planeDir j)) i • dv i

/-- `discOp` is the **ordinary disc operator of the bubble end `e`** (Pardon (B.5.8), B.4, C.4):
a smooth elliptic first order operator on the *full* disc `bubbleDisc` (across the centre) whose
pullback along the holomorphic parameter `bubbleParam` is the end operator `e.op`, with the target
read through `bubbleTargetPull`.  This is the geometric identity on jets, not a regularity or
boundedness statement.  On a main end no disc operator is required. -/
def CylindricalEnd.HasBubbleDiscOperator {Surf A : Type} {S : ChartSystem Surf A}
    (e : CylindricalEnd ι S) (discOp : ChartFirstOrder ι) : Prop :=
  match e.spectral with
  | .bubble J _ =>
      discOp.SmoothEllipticOn bubbleDisc ∧
      ∀ y ∈ e.region.strip, ∀ (v : ι → ℝ) (dv : Fin 2 → ι → ℝ),
        e.op.onJet y v (cylinderJet e y dv) =
          bubbleTargetPull e.direction e.start J
            (fun _ => discOp.onJet (bubbleParam e.direction e.start y) v dv) y
  | .main _ => True

variable (k : ℕ) (δb δm : ℝ)

/-- The ordinary source: the **punctured** core `W^{k,2}` section (the same core as the weighted
source), the disc `W^{k,2}` functions on bubble ends, the weighted remainders on main ends, and
the collar compatibility with the ordinary expression. -/
def ordinarySrcSections : Set (OrdinaryTuple D) :=
  {u | D.IsPuncturedSobolevSection D.src k 2 u.1 ∧
    (∀ e, match ordinaryEndModel D δb δm e with
      | none => IsChartSobolevVec bubbleDisc k 2 (u.2 e) ∧ ContinuousOn (u.2 e) bubbleDisc
      | some _ => IsEndSobolevVec (D.endData e).region k (u.2 e)) ∧
    ∀ e, ∀ᵐ y ∂(volume.restrict (D.endData e).collar),
      u.1 (D.endData e).chartIdx ((D.endData e).change y) =
        ((D.endData e).srcFrame y).mulVec (ordinarySrcExpr D δb δm u e y)}

def ordinarySrcNorm (u : OrdinaryTuple D) : ℝ :=
  D.puncturedSobolevNorm k 2 u.1 + ∑ e, match ordinaryEndModel D δb δm e with
    | none => chartSobolevNormVec bubbleDisc k 2 (u.2 e)
    | some _ => endSobolevNormVec (D.endData e).region k (u.2 e)

def ordinaryTgtSections : Set (OrdinaryTuple D) :=
  {η | D.IsPuncturedSobolevSection D.tgt (k - 1) 2 η.1 ∧
    (∀ e, match ordinaryEndModel D δb δm e with
      | none => IsChartSobolevVec bubbleDisc (k - 1) 2 (η.2 e)
      | some δ => IsEndSobolevVec (D.endData e).region (k - 1)
          (fun y => Real.exp (δ * (D.endData e).region.distance y) • η.2 e y)) ∧
    ∀ e, ∀ᵐ y ∂(volume.restrict (D.endData e).collar),
      η.1 (D.endData e).chartIdx ((D.endData e).change y) =
        ((D.endData e).tgtFrame y).mulVec ((incTgtRep D η).2 e y)}

def ordinaryTgtNorm (η : OrdinaryTuple D) : ℝ :=
  D.puncturedSobolevNorm (k - 1) 2 η.1 + ∑ e, match ordinaryEndModel D δb δm e with
    | none => chartSobolevNormVec bubbleDisc (k - 1) 2 (η.2 e)
    | some δ => endSobolevNormVec (D.endData e).region (k - 1)
        (fun y => Real.exp (δ * (D.endData e).region.distance y) • η.2 e y)

/-- The **pulled-back** form of the ordinary weak equation: the weak equation `D s = η` of the
cylindrical model (Pardon (B.5.7), top row) read through the actual representative-level vertical
maps `incSrcRep`, `incTgtRep`.  Both models share the punctured core, so the core part is the
ordinary core equation; on the bubble ends it is the cylinder equation of the included
representatives on the strips, which the ordinary disc equation `IsOrdinaryDiscImage` implies by
the pullback identity of `HasBubbleDiscOperator`. Unfolding through `srcEndExpr_incSrcRep`
recovers the former explicit formula on the core charts and the punctured discs in cylinder
coordinates (`ordinaryWeakImage_iff_explicit` in `Impl/Full/EL/WeightedInclusion/Compatibility.lean`). -/
def IsOrdinaryWeakImage (u η : OrdinaryTuple D) : Prop :=
  IsWeakImage D δb δm (incSrcRep D δb δm u) (incTgtRep D η)

/-- The **ordinary disc equation** (Pardon (B.5.8), bottom row, B.4): on every bubble end the
smooth disc operator `discOp e` extended across the centre acts on the disc functions of the
ordinary tuple, weakly on the full disc `bubbleDisc`; main ends carry no disc equation (their
equation is the weighted cylinder equation of `IsOrdinaryWeakImage`). -/
def IsOrdinaryDiscImage (discOp : D.E → ChartFirstOrder ι) (u η : OrdinaryTuple D) : Prop :=
  ∀ e, match (D.endData e).spectral with
    | .bubble _ _ => (discOp e).WeakEquation bubbleDisc (u.2 e) (η.2 e)
    | .main _ => True

/-- A realization of the two rows and their actual vertical inclusions, with the ordinary disc
operators of the bubble ends. Neither Fredholmness nor lifting is a field of this structure. -/
structure ComparisonRealization : Type 1 where
  (XsOrd XtOrd XsW XtW : Type)
  [groupSOrd : NormedAddCommGroup XsOrd]
  [spaceSOrd : NormedSpace ℝ XsOrd]
  [completeSOrd : CompleteSpace XsOrd]
  [groupTOrd : NormedAddCommGroup XtOrd]
  [spaceTOrd : NormedSpace ℝ XtOrd]
  [completeTOrd : CompleteSpace XtOrd]
  [groupSW : NormedAddCommGroup XsW]
  [spaceSW : NormedSpace ℝ XsW]
  [completeSW : CompleteSpace XsW]
  [groupTW : NormedAddCommGroup XtW]
  [spaceTW : NormedSpace ℝ XtW]
  [completeTW : CompleteSpace XtW]
  relSOrd : XsOrd → OrdinaryTuple D → Prop
  relTOrd : XtOrd → OrdinaryTuple D → Prop
  relSW : XsW → SrcTuple D → Prop
  relTW : XtW → TgtTuple D → Prop
  classSOrd : IsClassRealization XsOrd relSOrd
    (ordinarySrcSections D k δb δm) (ordinarySrcNorm D k δb δm)
  classTOrd : IsClassRealization XtOrd relTOrd
    (ordinaryTgtSections D k δb δm) (ordinaryTgtNorm D k δb δm)
  classSW : IsClassRealization XsW relSW (srcSections D k δb δm) (srcNorm D k)
  classTW : IsClassRealization XtW relTW (tgtSections D k δb δm) (tgtNorm D k δb δm)
  /-- The ordinary disc operators of the bubble ends, smooth and elliptic on the full disc and
  extending the end operators (B.5.8). -/
  discOp : D.E → ChartFirstOrder ι
  discOp_extension : ∀ e, (D.endData e).HasBubbleDiscOperator (discOp e)
  opOrd : XsOrd →L[ℝ] XtOrd
  opW : XsW →L[ℝ] XtW
  /-- The ordinary operator realizes the pulled-back ordinary equation of the included
  representatives (the top row read through the vertical maps). -/
  realizesOrd : ∀ x u η, relSOrd x u → relTOrd (opOrd x) η → IsOrdinaryWeakImage D δb δm u η
  /-- The ordinary operator realizes the ordinary disc equation of the bottom row of (B.5.8). -/
  realizesOrdDisc : ∀ x u η, relSOrd x u → relTOrd (opOrd x) η →
    IsOrdinaryDiscImage D discOp u η
  realizesW : ∀ x u η, relSW x u → relTW (opW x) η → IsWeakImage D δb δm u η
  incS : XsOrd →L[ℝ] XsW
  incT : XtOrd →L[ℝ] XtW
  incS_rep : ∀ x u, relSOrd x u → relSW (incS x) (incSrcRep D δb δm u)
  incT_rep : ∀ x η, relTOrd x η → relTW (incT x) (incTgtRep D η)
  incS_injective : Function.Injective incS
  incT_injective : Function.Injective incT
  incT_dense : DenseRange incT
  commute : ∀ x, opW (incS x) = incT (opOrd x)

namespace ComparisonRealization
attribute [instance] groupSOrd spaceSOrd completeSOrd groupTOrd spaceTOrd completeTOrd
  groupSW spaceSW completeSW groupTW spaceTW completeTW
end ComparisonRealization

/-- Existence problem for the vertical maps only, with the admissibility requirements of the
cylindrical model and, as the sole additional geometric input, a smooth disc operator on every
bubble end extending the end operator across the centre (Pardon (B.5.8), B.4, C.4).  Nothing is
added to the cylindrical Fredholm statement or to the main ends. -/
def WeightedInclusionStatement : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (D : CylindricalEllipticData ι) (k : ℕ)
    (δb δm : ℝ), D.Admissible k δb δm →
    (∀ e : D.E, ∃ discOp : ChartFirstOrder ι, (D.endData e).HasBubbleDiscOperator discOp) →
    Nonempty (ComparisonRealization D k δb δm)

end ImplicitAtlas.Full.EL
end
