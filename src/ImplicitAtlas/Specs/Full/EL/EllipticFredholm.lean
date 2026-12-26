import Mathlib
import ImplicitAtlas.Specs.Full.EL.EllipticLocal
import ImplicitAtlas.Specs.Full.EL.EndSpectrum
import ImplicitAtlas.Specs.Full.EL.FredholmSquare
import ImplicitAtlas.Specs.Full.EL.NormalizedElliptic
import ImplicitAtlas.Specs.Full.EL.CylindricalElliptic
import ImplicitAtlas.Specs.Full.EL.WeightedInclusion
import ImplicitAtlas.Specs.Full.EL.LinearizedPerturbation

/-!
# Elliptic regularity, Fredholm indices and the weighted comparison
(Pardon, arXiv:1309.2370v6, Lemma B.5.2 pp. 145–146, Section C.4 p. 174, C.5 pp. 174–175, C.11
pp. 188–191)

This is the assembling module of the elliptic analysis (card EL04).  It imports the six statement
modules of the preceding cards and puts them together with the *actual* linearized operator
`D_{α,w,y}` of (C.5.3): the vector field component with the nodal matching of `C_α` and the
tangency conditions at the marked points (the subscript `D,H`), plus the finite dimensional summand
`E` and the derivative of the moving intersection points.

## What is assembled

* `IsFiniteTermImage`, `FiniteTermMap`: the finite dimensional terms (C.5.6), (C.5.8) of the
  linearized operator: `(ξ, b) ↦ λ(b) - Σᵢ dλᵢ(projᵢ ξ(xᵢ))`, a core form (`LinearizedDatum.finiteTerms`).
  It is *specified* by its action on representatives, never postulated to be anything else.
* `RowNode`: a node of `C_α` as the two rows see it; each of its two branches is a point of the
  surface core or the node which a bubble end stands for.
* `RowEvaluations`: the bounded point evaluations of a row at the nodes, at the marked points and
  at the moving intersection points, specified by `IsPointValue` (continuous representatives) on the
  core and by the end value on a bubble end.
* `fullRow`: the operator `(ξ, b) ↦ D ξ + Φ (ξ, b)` on `(nodal and tangent subspace) × E`,
  `fullInclusion`: the vertical map `(ξ, b) ↦ (incS ξ, b)` of (B.5.7).
* `RowComparisonConclusion`: both rows Fredholm; the two vertical maps are compatible; the induced
  maps on kernels and cokernels are bijective; the integer indices agree.
* `ConstrainedComparison`, `EllipticFredholmComparison`: the statement for **every** comparison
  realization of every admissible linearized datum and **every** choice of nodes and evaluations;
  `ConstrainedRowsExist` asserts that such choices exist (so that the universal statement is not
  vacuous).
* `EllipticFredholmAnalysis`: the conjunction of the local estimates and node removability
  (`LocalEllipticAnalysis`), the compact normalization (`CompactNormalizationAnalysis`), the
  cylindrical Fredholm property of Lockhart–McOwen (`CylindricalEllipticAnalysis`), the weighted
  inclusion (`WeightedInclusionStatement`), the compact zero order part and the lifting
  (`LinearizedPerturbationAnalysis`), the three abstract stability facts and the assembled
  comparison.

## Scope

Every proposition here is a **statement to be proved**; none is used as a hypothesis.  No
Fredholmness, compactness, lifting or isomorphism is a field of a structure: the structures only
record data together with its specification by representatives.  The lifting property (`D ξ` in
the image of the right vertical map forces `ξ` in the image of the left one) is *not* a
consequence of commutativity; its source is `NodalLifting` (EL04P), whose proof is the node
removability argument of (B.5.9), see `ChartNodeRemovability` (EL04L).  On main ends the weight
`δ_m` below the spectral gap is kept in both rows; only the bubble ends are compared
(weighted cylinder versus disc), see `ordinaryEndModel`.
-/

noncomputable section
namespace ImplicitAtlas.Full.EL
open MeasureTheory

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ### 1. The finite dimensional terms of the linearized operator -/

section FiniteTerms

variable (L : LinearizedDatum ι)

/-- `η` is the target tuple of the finite dimensional terms evaluated at the values `v i` of the
section at the moving intersection points and at the element `b` of `E`: on every chart it is the
core form `L.finiteTerms v b`, and it vanishes on every end (the forms are cut off in the core). -/
def IsFiniteTermImage (v : Fin L.r → ι → ℝ) (b : L.E) (η : TgtTuple L.data) : Prop :=
  (∀ a, ∀ᵐ y ∂(volume.restrict (L.data.puncturedTarget a)),
      η.1 a y = L.finiteTerms v b a y) ∧
    ∀ e, ∀ᵐ y ∂(volume.restrict (L.data.endData e).region.strip), η.2 e y = 0

/-- The finite dimensional terms of one row, as a bounded operator `X × E → Y` whose class
`toFun (x, b)` realizes (through `relT`, read in the common cylinder coordinates by `view`) the
core form of the values `cross i x` of `x` at the moving intersection points.  The operator is
only given by this specification. -/
structure FiniteTermMap {X Y T : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (relT : Y → T → Prop) (view : T → TgtTuple L.data)
    (cross : Fin L.r → X →L[ℝ] (ι → ℝ)) where
  toFun : X × L.E →L[ℝ] Y
  spec : ∀ (x : X) (b : L.E) (η : T), relT (toFun (x, b)) η →
    IsFiniteTermImage L (fun i => cross i x) b (view η)

end FiniteTerms

/-! ### 2. Nodes of `C_α`, evaluations of a row and the constrained source -/

section Nodes

variable (D : CylindricalEllipticData ι)

/-- One branch of a node of `C_α` as the two rows of (B.5.7) see it: either a point of the surface
core `D.coreSurf`, read in a chart, or the node which a bubble end `e` stands for, i.e. the centre
of the disc filling that end (Pardon Lemma B.5.2, Section C.4).  A main end is never a branch:
the weighted row has no free value there. -/
inductive RowNodeBranch : Type
  | core (pt : D.Surf) (chart : D.A) (mem : pt ∈ (D.S.chart chart).source)
      (inCore : pt ∈ D.coreSurf)
  | bubbleEnd (e : D.E) (notMain : ¬ (D.endData e).spectral.isMain)

variable {D}

/-- The point of the normalization which a branch stands for. -/
def RowNodeBranch.site : RowNodeBranch D → D.Surf ⊕ D.E
  | .core pt _ _ _ => .inl pt
  | .bubbleEnd e _ => .inr e

/-- `v` is the value at the branch of a section with core expressions `s` and end values `c`: the
value of the continuous representative (`IsPointValue`) at a core point, the end value `c e` on a
bubble end. -/
def RowNodeBranch.IsValue (b : RowNodeBranch D) (s : SectionFamily D.A ι) (c : D.E → ι → ℝ)
    (v : ι → ℝ) : Prop :=
  match b with
  | .core pt chart _ _ => IsPointValue D.S s chart pt v
  | .bubbleEnd e _ => v = c e

variable (D)

/-- A node of `C_α`: two different branches and the identification `glue` of the frame of `plus`
with the frame of `minus` through the common fibre `T_{u(n)}M` (compare `NodePair`). -/
structure RowNode : Type where
  plus : RowNodeBranch D
  minus : RowNodeBranch D
  ne : plus.site ≠ minus.site
  glue : Matrix ι ι ℝ
  isUnit_glue : IsUnit glue

/-- Core expressions and end values of a weighted representative: on a bubble end the end value
is the free constant `s.2.1 e`, the value at the node. -/
def weightedTrace (s : SrcTuple D) : SectionFamily D.A ι × (D.E → ι → ℝ) := (s.1, s.2.1)

/-- Core expressions and end values of an ordinary representative: on a bubble end the end value
is the value `u.2 e 0` of the disc representative at the centre, the constant which `incSrcRep`
splits off. -/
def ordinaryTrace (u : OrdinaryTuple D) : SectionFamily D.A ι × (D.E → ι → ℝ) :=
  (u.1, fun e => u.2 e 0)

end Nodes

section Evaluations

variable (L : LinearizedDatum ι)

/-- The bounded point evaluations of a row `X` realized through `rep` by tuples of type `T`, whose
core expressions and end values are read by `trace`: at the points `p_j`, `p'_j` carrying the
tangency conditions and at the moving intersection points (`MarkedEvaluations`, EL04P), and at the
two branches of every node `n i` of `C_α` (`RowNodeBranch.IsValue`). -/
structure RowEvaluations {T : Type} (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (rep : X → T → Prop) (trace : T → SectionFamily L.data.A ι × (L.data.E → ι → ℝ))
    {I : Type} (n : I → RowNode L.data) where
  marks : MarkedEvaluations L X (fun x s => ∃ u, rep x u ∧ (trace u).1 = s)
  plus : I → X →L[ℝ] (ι → ℝ)
  minus : I → X →L[ℝ] (ι → ℝ)
  plus_spec : ∀ i x u, rep x u → (n i).plus.IsValue (trace u).1 (trace u).2 (plus i x)
  minus_spec : ∀ i x u, rep x u → (n i).minus.IsValue (trace u).1 (trace u).2 (minus i x)

variable {T : Type} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {rep : X → T → Prop} {trace : T → SectionFamily L.data.A ι × (L.data.E → ι → ℝ)}
  {I : Type} {n : I → RowNode L.data}

/-- The subspace `W^{k,2}(C_α, u^*TM)_{D,H}` of the normalization: matching in the common fibre at
every node and tangent conditions `L.tangent j` at the marked points. -/
def RowEvaluations.subspace (E : RowEvaluations L X rep trace n) : Submodule ℝ X :=
  matchedSections (fun i => (Matrix.mulVecLin (n i).glue).comp (E.plus i).toLinearMap)
    (fun i => (E.minus i).toLinearMap) (fun j => (E.marks.ev j).toLinearMap) L.tangent

end Evaluations

/-! ### 3. The full rows -/

section Rows

variable (L : LinearizedDatum ι)
variable {X Y V Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The operator of a full row, `(ξ, b) ↦ D ξ + Φ (ξ, b)` on `S × E`, where `S` is the constrained
subspace of the source (nodes and `D,H`), `D` the operator on the vector field component and `Φ` its
finite dimensional terms. -/
def fullRow (D : X →L[ℝ] Y) (S : Submodule ℝ X) (Φ : X × L.E →L[ℝ] Y) : ↥S × L.E →L[ℝ] Y :=
  (D.comp (ContinuousLinearMap.fst ℝ X L.E) + Φ).comp
    (S.subtypeL.prodMap (ContinuousLinearMap.id ℝ L.E))

/-- The left vertical map of (B.5.7) on the full rows: `(ξ, b) ↦ (i ξ, b)`, defined once `i` maps
the constrained subspace into the constrained subspace of the other row. -/
def fullInclusion (i : X →L[ℝ] V) (S : Submodule ℝ X) (S' : Submodule ℝ V)
    (h : ∀ x ∈ S, i x ∈ S') : ↥S × L.E →L[ℝ] ↥S' × L.E :=
  ((i.comp S.subtypeL).codRestrict S' (fun x => h x.1 x.2)).prodMap
    (ContinuousLinearMap.id ℝ L.E)

end Rows

/-! ### 4. The two rows of (B.5.7) -/

section Comparison

variable (L : LinearizedDatum ι) (k : ℕ) (δb δm : ℝ)

/-- Representatives of an element of the ordinary source. -/
def ordRep (R : ComparisonRealization L.data k δb δm) :
    R.XsOrd → OrdinaryTuple L.data → Prop :=
  R.relSOrd

/-- Representatives of an element of the weighted source. -/
def wRep (R : ComparisonRealization L.data k δb δm) :
    R.XsW → SrcTuple L.data → Prop :=
  R.relSW

variable {L k δb δm}

/-- The conclusion for one pair of rows: `D_{α,w,y}` of (C.5.3) on `W^{k,2}(C_α, u^*TM)_{D,H} ⊕ E`
in the ordinary and in the weighted model.  Both are Fredholm; the vertical maps map the constrained
subspaces into each other and commute with the rows; the maps induced on the kernels and on the
cokernels are bijective; the integer indices agree.  (Pardon Lemma B.5.2, Section C.4 p. 174.) -/
def RowComparisonConclusion (R : ComparisonRealization L.data k δb δm) {I : Type}
    {n : I → RowNode L.data}
    (EO : RowEvaluations L R.XsOrd (ordRep L k δb δm R) (ordinaryTrace L.data) n)
    (EW : RowEvaluations L R.XsW (wRep L k δb δm R) (weightedTrace L.data) n)
    (FO : FiniteTermMap L R.relTOrd (incTgtRep L.data) EO.marks.evCross)
    (FW : FiniteTermMap L R.relTW (fun η => η) EW.marks.evCross) : Prop :=
  fredholmCondition (fullRow L R.opOrd EO.subspace FO.toFun) ∧
  fredholmCondition (fullRow L R.opW EW.subspace FW.toFun) ∧
  ∃ hsub : ∀ x ∈ EO.subspace, R.incS x ∈ EW.subspace,
    ∃ h : ∀ z, fullRow L R.opW EW.subspace FW.toFun
        (fullInclusion L R.incS EO.subspace EW.subspace hsub z) =
          R.incT (fullRow L R.opOrd EO.subspace FO.toFun z),
      Function.Bijective (squareKernelMap (fullRow L R.opOrd EO.subspace FO.toFun)
        (fullRow L R.opW EW.subspace FW.toFun)
        (fullInclusion L R.incS EO.subspace EW.subspace hsub) R.incT h) ∧
      Function.Bijective (squareCokernelMap (fullRow L R.opOrd EO.subspace FO.toFun)
        (fullRow L R.opW EW.subspace FW.toFun)
        (fullInclusion L R.incS EO.subspace EW.subspace hsub) R.incT h) ∧
      operatorIndex (fullRow L R.opOrd EO.subspace FO.toFun) =
        operatorIndex (fullRow L R.opW EW.subspace FW.toFun)

variable (L k δb δm)

/-- **Statement** (to be proved; Lemma B.5.2): for every comparison realization `R`, every finite
family of nodes of `C_α` and *every* choice of the evaluations and of the finite dimensional terms
specified above, the two full rows are Fredholm, the induced maps on kernels and cokernels are
bijective, and the indices agree.  The constraints at the marked points and the summand `E` are those
of `L`; the operator of the rows is the operator `R.opOrd`, `R.opW` of the realization. -/
def ConstrainedComparison (R : ComparisonRealization L.data k δb δm) : Prop :=
  ∀ (I : Type) [Finite I] (n : I → RowNode L.data)
    (EO : RowEvaluations L R.XsOrd (ordRep L k δb δm R) (ordinaryTrace L.data) n)
    (EW : RowEvaluations L R.XsW (wRep L k δb δm R) (weightedTrace L.data) n)
    (FO : FiniteTermMap L R.relTOrd (incTgtRep L.data) EO.marks.evCross)
    (FW : FiniteTermMap L R.relTW (fun η => η) EW.marks.evCross),
      RowComparisonConclusion R EO EW FO FW

/-- **Statement** (to be proved): the data of `ConstrainedComparison` exist.  For every finite family
of nodes both rows carry bounded point evaluations at the nodes, the marked points and the moving
intersection points (Sobolev embedding `W^{k,2} ↪ C⁰`, `k ≥ 6`), and for every choice of the
evaluations at the moving intersection points the core forms of the finite dimensional terms define
bounded operators into the target of either row. -/
def ConstrainedRowsExist (R : ComparisonRealization L.data k δb δm) : Prop :=
  ∀ (I : Type) [Finite I] (n : I → RowNode L.data),
    Nonempty (RowEvaluations L R.XsOrd (ordRep L k δb δm R) (ordinaryTrace L.data) n) ∧
    Nonempty (RowEvaluations L R.XsW (wRep L k δb δm R) (weightedTrace L.data) n) ∧
    (∀ cross : Fin L.r → R.XsOrd →L[ℝ] (ι → ℝ),
      Nonempty (FiniteTermMap L R.relTOrd (incTgtRep L.data) cross)) ∧
    ∀ cross : Fin L.r → R.XsW →L[ℝ] (ι → ℝ),
      Nonempty (FiniteTermMap L R.relTW (fun η => η) cross)

end Comparison

/-! ### 5. The statements -/

/-- **Statement** (to be proved; Pardon Lemma B.5.2, (B.5.7), Section C.4 p. 174 and Section C.5
pp. 174–175): for every linearized datum with its end decay, every admissible order and pair of
weights (`0 < δ_b < 1`, `0 < δ_m < 1`, `δ_m` below the spectral gap of every main end) and every
comparison realization of the weighted and of the ordinary rows, the data of the full rows exist and
the full rows with their nodal matching, `D,H` constraints and summand `E` are compared as in
`RowComparisonConclusion`.  Nothing is assumed about the realization except its specification. -/
def EllipticFredholmComparison : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L : LinearizedDatum ι) (k : ℕ) (δb δm : ℝ),
    L.data.Admissible k δb δm → L.endDecay →
      ∀ R : ComparisonRealization L.data k δb δm,
        ConstrainedRowsExist L k δb δm R ∧ ConstrainedComparison L k δb δm R

/-- **The elliptic analysis of the project** (statement to be proved; none of the conjuncts is used as
a hypothesis anywhere): the local estimates, defect vanishing and node removability of (B.5.8),
(B.5.9) (`LocalEllipticAnalysis`); the compact normalization with elliptic regularity and the
Fredholm property of the bottom row (`CompactNormalizationAnalysis`); the Fredholm property of the
cylindrical rows of [LM85] under the stated conditions (`CylindricalEllipticAnalysis`); the existence
of the weighted inclusion square (`WeightedInclusionStatement`); the compact order zero part and the
lifting after removing the node (`LinearizedPerturbationAnalysis`); the three abstract stability
facts (compact perturbation, finite dimensional extension, closed finite codimensional restriction);
and the assembled comparison of the two full rows (`EllipticFredholmComparison`). -/
def EllipticFredholmAnalysis : Prop :=
  LocalEllipticAnalysis ∧ CompactNormalizationAnalysis ∧ CylindricalEllipticAnalysis ∧
    WeightedInclusionStatement ∧ LinearizedPerturbationAnalysis ∧
    CompactPerturbationStable ∧ FiniteDimensionalExtensionStable ∧
    ClosedFiniteCodimRestrictionStable ∧ EllipticFredholmComparison

end ImplicitAtlas.Full.EL
end
