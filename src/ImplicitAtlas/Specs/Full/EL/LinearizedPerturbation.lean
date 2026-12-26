import ImplicitAtlas.Specs.Full.EL.WeightedInclusion

/-! Pardon (B.5.3), (B.5.7–9), (C.5.4–8).
The comparison square acts on the vector-field component.  The moving
intersections and the obstruction direction factor through finite spaces. -/
noncomputable section
namespace ImplicitAtlas.Full.EL
open MeasureTheory

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A compactly cut off output of λ or of a moving-point derivative, in
ordinary coordinates. The ends are taken beyond the cutoff. -/
def IsCoreForm (D : CylindricalEllipticData ι) (η : SectionFamily D.A ι) : Prop :=
  IsCompatibleFamily D.S D.tgt η ∧
  (∀ a i, IsChartClassicallySmooth (D.S.chart a).target (fun y => η a y i)) ∧
  ∀ e, ∀ y ∈ (D.endData e).collar,
    η (D.endData e).chartIdx ((D.endData e).change y) = 0

/-- A cylinder expression, split at the asymptotic model. On a main end
the limiting orbit contribution belongs to the model connection. -/
structure EndLinearization {Surf A : Type} {S : ChartSystem Surf A}
    (e : CylindricalEnd ι S) where
  scale : ℝ
  positive : 0 < scale
  J : PlaneCoord → Matrix ι ι ℝ
  sq : ∀ y ∈ e.region.strip, J y * J y = -1
  Γs : PlaneCoord → Matrix ι ι ℝ
  Γt : PlaneCoord → Matrix ι ι ℝ
  Z : PlaneCoord → Matrix ι ι ℝ
  formula : e.op = cylindricalDbar scale J Γs Γt Z
  smoothZ : ∀ i j, IsChartClassicallySmooth e.extStrip (fun y => Z y i j)
  periodicZ : ∀ y ∈ e.region.strip, Z (y + planeDir 0) = Z y
  /-- On a bubble branch, both the full operator and its order-zero
  perturbation come from the filled disc. This is geometric regularity
  of the coefficients, not a removability assumption on solutions. -/
  filled : ∀ J₀ A₀, e.spectral = .bubble J₀ A₀ →
    ∃ (P : ChartFirstOrder ι) (B : PlaneCoord → Matrix ι ι ℝ),
      P.SmoothEllipticOn bubbleDisc ∧
      (∀ i j, IsChartClassicallySmooth (closure bubbleDisc) (fun z => B z i j)) ∧
      (∀ y ∈ e.region.strip, ∀ v : ι → ℝ, (Z y).mulVec v =
        bubbleTargetPull e.direction e.start J₀ (fun z => (B z).mulVec v) y) ∧
      ∀ u : PlaneCoord → ι → ℝ, (∀ m : ℕ, ContDiffOn ℝ m u bubbleDisc) →
        ∀ y ∈ e.region.strip, e.op.applySmooth (u ∘ bubbleParam e.direction e.start) y =
          bubbleTargetPull e.direction e.start J₀ (P.applySmooth u) y

/-- Local coefficients are already projected to the (0,1) target.  Core Z
includes torsion, the local λ derivative and (in Floer theory) the variable
part of the Hamiltonian term. Point evaluations are recorded separately. -/
structure LinearizedDatum (ι : Type) [Fintype ι] [DecidableEq ι] : Type 1 where
  data : CylindricalEllipticData ι
  openOverlaps : data.S.HasOpenOverlaps
  atlas : data.S.IsSmoothAtlas
  holomorphic : data.S.IsHolomorphicAtlas
  separated : data.S.IsSeparatedAtlas
  bundle : data.src.IsSmooth
  fibre : FibreComplexStructure data.S data.src
  zeroOne : IsZeroOneCocycle data.S data.src fibre data.tgt
  connection : BundleConnection data.S data.src
  smoothConnection : connection.IsSmooth
  coreZ : data.A → PlaneCoord → Matrix ι ι ℝ
  coreFormula : ∀ a, data.op a =
    ChartFirstOrder.fromConnection connection a (fibre.J a) (coreZ a)
  naturalZ : ∀ a b, ∀ y ∈ data.S.overlap a b,
    coreZ b (data.S.change a b y) * data.src.trans a b ((data.S.chart a).symm y) =
      data.tgt.trans a b ((data.S.chart a).symm y) * coreZ a y
  ends : ∀ e, EndLinearization (data.endData e)
  collarZ : ∀ e, ∀ y ∈ (data.endData e).collar,
    coreZ (data.endData e).chartIdx ((data.endData e).change y) * (data.endData e).srcFrame y =
      (data.endData e).tgtFrame y * (ends e).Z y
  (E : Type)
  [groupE : NormedAddCommGroup E]
  [spaceE : NormedSpace ℝ E]
  [finiteE : FiniteDimensional ℝ E]
  lam : E →ₗ[ℝ] SectionFamily data.A ι
  lam_support : ∀ v, IsCoreForm data (lam v)
  r : ℕ
  crossing : Fin r → MarkedPoint data.S
  proj : Fin r → (ι → ℝ) →ₗ[ℝ] PlaneCoord
  dLam : Fin r → PlaneCoord →ₗ[ℝ] SectionFamily data.A ι
  dLam_support : ∀ i v, IsCoreForm data (dLam i v)
  nD : ℕ
  nH : ℕ
  mark : Fin nD ⊕ Fin nH → MarkedPoint data.S
  tangent : Fin nD ⊕ Fin nH → Submodule ℝ (ι → ℝ)
  /-- The marked points and the moving intersection points lie on the surface core: inside an
  excised disc the value of a section is not determined by its class. -/
  mark_mem_core : ∀ j, (mark j).pt ∈ data.coreSurf
  crossing_mem_core : ∀ i, (crossing i).pt ∈ data.coreSurf

attribute [instance] LinearizedDatum.groupE LinearizedDatum.spaceE LinearizedDatum.finiteE

variable (L : LinearizedDatum ι)

/-- Decay is tested at each allowed order and pair of weights. It is the
excess over the limiting model that must decay, not the entire B matrix. -/
def LinearizedDatum.endDecay : Prop :=
  ∀ (k : ℕ) (δb δm : ℝ), L.data.Admissible k δb δm →
    ∀ e, (∀ y ∈ (L.data.endData e).region.strip, (L.ends e).Z y = 0) ∨
      ∃ μ : ℝ, L.data.endWeight δb δm e < μ ∧
        DecaysToLimit (L.data.endData e).region k (L.ends e).Z (fun _ => 0) μ

/-- The two finite-dimensional contributions (B.5.3), (C.5.6),(C.5.8).
The projection is evaluated before applying the moving-point derivative. -/
def LinearizedDatum.finiteTerms (v : Fin L.r → ι → ℝ) (b : L.E) : SectionFamily L.data.A ι :=
  L.lam b + ∑ i, L.dLam i (-(L.proj i (v i)))

/-- Point values for a realization of either row, defined through continuous
representatives, not by evaluating an arbitrary a.e. representative. -/
structure MarkedEvaluations (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (rep : X → SectionFamily L.data.A ι → Prop) where
  ev : Fin L.nD ⊕ Fin L.nH → X →L[ℝ] (ι → ℝ)
  eval : ∀ j x u, rep x u → IsPointValue L.data.S u (L.mark j).chart (L.mark j).pt (ev j x)
  evCross : Fin L.r → X →L[ℝ] (ι → ℝ)
  evalCross : ∀ i x u, rep x u →
    IsPointValue L.data.S u (L.crossing i).chart (L.crossing i).pt (evCross i x)

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {rep : X → SectionFamily L.data.A ι → Prop}

/-- Tangency is imposed on the source only. Node matching can be intersected
with this submodule as in continuousNodalSubspace. -/
def tangencySpace (ev : MarkedEvaluations L X rep) : Submodule ℝ X :=
  ⨅ j, (L.tangent j).comap (ev.ev j).toLinearMap

/-- Remove just the extra order-zero coefficient, retaining the connection. -/
def connectionPart (P : ChartFirstOrder ι) (Z : PlaneCoord → Matrix ι ι ℝ) :
    ChartFirstOrder ι where
  A := P.A
  B y := P.B y - Z y

/-- Both rows can be read in the common strip coordinates. For the ordinary
target one must pull back as a form, not by precomposition alone. -/
def IsZeroOrderImage (u : SectionFamily L.data.A ι)
    (v : L.data.E → PlaneCoord → ι → ℝ) (η : TgtTuple L.data) : Prop :=
  (∀ a, ∀ᵐ y ∂(volume.restrict (L.data.puncturedTarget a)),
    η.1 a y = (L.coreZ a y).mulVec (u a y)) ∧
  ∀ e, ∀ᵐ y ∂(volume.restrict (L.data.endData e).region.strip),
    η.2 e y = ((L.ends e).Z y).mulVec (v e y)

def IsConnectionImage (u : SectionFamily L.data.A ι)
    (v : L.data.E → PlaneCoord → ι → ℝ) (η : TgtTuple L.data) : Prop :=
  (∀ a, (connectionPart (L.data.op a) (L.coreZ a)).WeakEquation
    (L.data.puncturedTarget a) (u a) (η.1 a)) ∧
  ∀ e, (connectionPart (L.data.endData e).op (L.ends e).Z).WeakEquation
    (L.data.endData e).region.strip (v e) (η.2 e)

variable (k : ℕ) (δb δm : ℝ) (R : ComparisonRealization L.data k δb δm)

/-- A splitting on both Banach rows with all four representative conditions. -/
structure ZeroOrderPart where
  ordinary : R.XsOrd →L[ℝ] R.XtOrd
  weighted : R.XsW →L[ℝ] R.XtW
  actsOnRepresentatives :
    (∀ x u η, R.relSOrd x u → R.relTOrd (ordinary x) η →
      IsZeroOrderImage L u.1 (ordinarySrcExpr L.data δb δm u) (incTgtRep L.data η)) ∧
    (∀ x u η, R.relSW x u → R.relTW (weighted x) η →
      IsZeroOrderImage L u.1 (srcEndExpr L.data δb δm u) η) ∧
    (∀ x u η, R.relSOrd x u → R.relTOrd ((R.opOrd - ordinary) x) η →
      IsConnectionImage L u.1 (ordinarySrcExpr L.data δb δm u) (incTgtRep L.data η)) ∧
    (∀ x u η, R.relSW x u → R.relTW ((R.opW - weighted) x) η →
      IsConnectionImage L u.1 (srcEndExpr L.data δb δm u) η)

def CompactZeroOrder (Z : ZeroOrderPart L k δb δm R) : Prop :=
  IsCompactOperator Z.ordinary ∧ IsCompactOperator Z.weighted

def NodalLifting : Prop :=
  ∀ x : R.XsW, R.opW x ∈ Set.range R.incT → x ∈ Set.range R.incS

/-- Analytic obligations only. No comparison, compactness or Fredholm
conclusion is imposed on the input data. -/
def LinearizedPerturbationAnalysis : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L : LinearizedDatum ι)
    (k : ℕ) (δb δm : ℝ), L.data.Admissible k δb δm → L.endDecay →
    ∀ R : ComparisonRealization L.data k δb δm,
      (∃ Z : ZeroOrderPart L k δb δm R, CompactZeroOrder L k δb δm R Z) ∧
      NodalLifting L k δb δm R

end ImplicitAtlas.Full.EL
end
