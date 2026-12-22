import Mathlib
import ImplicitAtlas.Specs.Full.EL.EllipticLocal
import ImplicitAtlas.Specs.Full.EL.EndSpectrum
import ImplicitAtlas.Specs.Full.EL.FredholmSquare

/-!
# Weighted Fredholm analysis on a surface with cylindrical ends

Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
pseudo-holomorphic curves* (arXiv:1309.2370v6): Lemma B.5.2, the *top row* of (B.5.7) and (B.5.8)
(pp. 144–146, with Lockhart–McOwen [LM85]); B.4 (pp. 142–143, (B.4.2)–(B.4.7)); C.1.6 (pp. 169–170,
(C.1.8)–(C.1.9), the weight `δ` below the smallest absolute eigenvalue of every orbit); C.4
(pp. 172–174, the weights over bubble and main ends, and the remark that the Fredholm index and
the kernel and cokernel are unchanged by weights in bubble ends); C.11.1 (pp. 188–189, the
asymptotic operator `J L_{X_H}`).

This module only states.  The compact normalization (the *bottom row* of (B.5.7), finite
codimension restrictions, compact terms) is the card EL04N; the vertical inclusions, the lifting
`D ξ = η ⇒ ξ ∈ W^{k,2}`, and the comparison of the two rows are made by the parent EL04.  The
concrete geometry of necks and the uniformity as the neck length tends to infinity belong to AN03.

## What is defined

1. `comparisonWeights`: the pair (bubble weight, main weight) of the weighted model, and the pair
   with the *ordinary disc model* in the bubble ends.
2. Ends: direction, region, open strip and one period; the Sobolev norm `W^{k,2}` of a periodic
   function on an end (weak derivatives on the strip, `L²` over one period), `endSobolevNorm`.
3. Geometric input `CylindricalEllipticData`: a finite chart system for the compact part, the smooth
   source and target bundles (cocycles), the (0,1)-operator in the core charts, finitely many
   half-infinite ends (possibly none; possibly only bubble or only main ends), each end glued to a
   core chart on a collar, with its own operator in cylinder coordinates, its translation-invariant
   limit (`EndLimit`) and its spectral data (`EndSpectralData`).
4. The conditions: smooth and elliptic operators, global naturality, convergence of the
   coefficients to the limit in `C^k` (exponentially fast for the zero order term on bubble ends),
   the identification of the asymptotic operator of the limit (`IsLimitAsymptoticOperator`), the
   integer spectrum on bubble ends, a fixed non-degenerate orbit with a compatible `J` and the
   gap on main ends, and the weights `0 < δ_b < 1`, `0 < δ_m < 1`, `δ_m <` gap of every orbit.
5. The weighted source and target (`srcSections`, `tgtSections` and their norms): on a bubble end
   the source contains the free constant `c ∈ ℝ^ι` and the remainder `u - c`, weighted by `e^{δ s}`;
   on a main end there is no free mode; the target is weighted without subtraction.
6. `IsClassRealization`, `CylindricalFredholmRealization`: a Banach realization of both spaces,
   a bounded operator realizing `D` by the weak equations of EL04L, and `fredholmCondition`.
7. `CylindricalEllipticAnalysis`: the statement, quantified over all data and parameters, that
   under the conditions such a realization exists.

## Scope

Nothing here is a theorem of Lockhart–McOwen or of elliptic regularity: `CylindricalEllipticAnalysis`
is a `Prop` which is to be proved.  A gap of the asymptotic operator alone (`isEndGap`) does not
imply that an arbitrary operator is Fredholm; the statement above says it only for operators whose
coefficients converge to the limit as required.  The order is `k ≥ 6` (`IsStandingOrder`) and `p = 2`.
The norms are the sums of the `W^{k,2}` norms of the cores and of the *conjugated* functions
`e^{δ s} (u - c)` over the ends, which for fixed `δ`, `k` is commensurable with the norms (B.4.3),
(B.4.6) of Pardon (the derivatives of the weight are bounded multiples of the weight).
-/

noncomputable section
namespace ImplicitAtlas.Full.EL
open MeasureTheory Filter
open scoped ENNReal Topology ContDiff Manifold RealInnerProductSpace
open ImplicitAtlas.Full.AN

/-! ### 1. The weights of the comparison -/

/-- The weights of the two rows of (B.5.7) in the notation of C.4: the first component is the
exponent `δ_b` on the bubble ends, the second the exponent `δ_m` on the main ends.  With
`weighted = true` the bubble ends are the half cylinders with weight `δ_b ∈ (0,1)`; with
`weighted = false` the bubble end is **restored to the ordinary disc model** `W^{k,2}(D²)`
(`none`); this is *not* a cylinder with exponent zero.  The main weight is kept in both. -/
def comparisonWeights (bubble main : ℝ) (weighted : Bool) : Option ℝ × ℝ :=
  match weighted with
  | true => (some bubble, main)
  | false => (none, main)

theorem comparisonWeights_true (bubble main : ℝ) :
    comparisonWeights bubble main true = (some bubble, main) := rfl

theorem comparisonWeights_false (bubble main : ℝ) :
    comparisonWeights bubble main false = (none, main) := rfl

/-! ### 2. Ends and the Sobolev norm of a periodic function on an end -/

/-- A half-infinite end goes to `s → +∞` (positive) or to `s → -∞` (negative); the longitudinal
coordinate is `s = y 1` and the angular coordinate (period one) is `t = y 0`, as in `endPeriod`. -/
inductive EndDirection where
  | positive
  | negative

/-- The closed half cylinder `s ≥ N` (positive) or `s ≤ N` (negative), as a `CylinderRegion`. -/
def EndDirection.region : EndDirection → ℝ → CylinderRegion
  | .positive, N => .positive N
  | .negative, N => .negative N

/-- The start of the enlarged region: one unit beyond the start of the end, so that the
coefficients of the operator are smooth on a neighbourhood of the closed region. -/
def EndDirection.extend : EndDirection → ℝ → ℝ
  | .positive, N => N - 1
  | .negative, N => N + 1

/-- The open strip over a region (universal cover in `t`): the domain of the weak derivatives. -/
def CylinderRegion.strip : CylinderRegion → Set PlaneCoord
  | .positive a => {x | a < x 1}
  | .negative b => {x | x 1 < b}
  | .finite a b => {x | a < x 1 ∧ x 1 < b}

theorem CylinderRegion.isOpen_strip (r : CylinderRegion) : IsOpen r.strip := by
  have h1 : Continuous fun x : PlaneCoord => x 1 := (EuclideanSpace.proj (1 : Fin 2)).continuous
  cases r with
  | positive a => exact isOpen_lt continuous_const h1
  | negative b => exact isOpen_lt h1 continuous_const
  | finite a b => exact (isOpen_lt continuous_const h1).inter (isOpen_lt h1 continuous_const)

section EndSobolev

/-- `f` is `1`-periodic in the angular coordinate `t = y 0`, almost everywhere on the strip. -/
def IsEndPeriodic (r : CylinderRegion) (f : PlaneCoord → ℝ) : Prop :=
  ∀ᵐ y ∂(volume.restrict r.strip), f (y + planeDir 0) = f y

/-- `G` is a jet of weak derivatives of `f` up to order `k` **on the open strip**, each of them
square integrable over **one period** (`p = 2`).  For a periodic function the integral over the
whole strip would be infinite. -/
def HasEndWeakJet (r : CylinderRegion) (k : ℕ) (f : PlaneCoord → ℝ)
    (G : ℕ × ℕ → PlaneCoord → ℝ) : Prop :=
  ∀ ab ∈ chartMultiIndices k, chartWeakDerivMulti r.strip ab f (G ab) ∧
    ∫⁻ y in r.period, (‖G ab y‖₊ : ℝ≥0∞) ^ (2 : ℝ) < ⊤

/-- `f ∈ W^{k,2}` of the end `[0,∞) × S¹` (or `(-∞,0] × S¹`) in the periodic coordinates. -/
def IsEndSobolev (r : CylinderRegion) (k : ℕ) (f : PlaneCoord → ℝ) : Prop :=
  IsEndPeriodic r f ∧ ∃ G, HasEndWeakJet r k f G

/-- The square of the `W^{k,2}` norm over one period of a jet. -/
def endJetNormPow (r : CylinderRegion) (k : ℕ) (G : ℕ × ℕ → PlaneCoord → ℝ) : ℝ≥0∞ :=
  ∑ ab ∈ chartMultiIndices k, ∫⁻ y in r.period, (‖G ab y‖₊ : ℝ≥0∞) ^ (2 : ℝ)

/-- The `W^{k,2}` norm of a periodic function on an end: the infimum over the jets, as in
`chartSobolevNorm` (meaningful on `IsEndSobolev`). -/
def endSobolevNorm (r : CylinderRegion) (k : ℕ) (f : PlaneCoord → ℝ) : ℝ :=
  ((⨅ (G : ℕ × ℕ → PlaneCoord → ℝ) (_ : HasEndWeakJet r k f G), endJetNormPow r k G)
    ^ (1 / 2 : ℝ)).toReal

variable {ι : Type} [Fintype ι]

/-- Componentwise `W^{k,2}` on an end. -/
def IsEndSobolevVec (r : CylinderRegion) (k : ℕ) (f : PlaneCoord → ι → ℝ) : Prop :=
  ∀ i : ι, IsEndSobolev r k fun y => f y i

/-- The sum of the component norms, as for a direct sum (Pardon B.5, p. 144). -/
def endSobolevNormVec (r : CylinderRegion) (k : ℕ) (f : PlaneCoord → ι → ℝ) : ℝ :=
  ∑ i : ι, endSobolevNorm r k fun y => f y i

end EndSobolev

/-! ### 3. Translation invariant limits and the asymptotic operator -/

section Limits

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A smooth `1`-periodic family of matrices. -/
def IsPeriodicSmoothMatrix (m : ℝ → Matrix ι ι ℝ) : Prop :=
  Function.Periodic m 1 ∧ ∀ i j, ContDiff ℝ ∞ fun t => m t i j

/-- The translation invariant limit of a first order operator `a₁ ∂_s + a₀ ∂_t + b` on an end:
the coefficients depend on the angular coordinate `t` only. -/
structure EndLimit (ι : Type) [Fintype ι] [DecidableEq ι] where
  a₁ : ℝ → Matrix ι ι ℝ
  a₀ : ℝ → Matrix ι ι ℝ
  b : ℝ → Matrix ι ι ℝ
  smooth_a₁ : IsPeriodicSmoothMatrix a₁
  smooth_a₀ : IsPeriodicSmoothMatrix a₀
  smooth_b : IsPeriodicSmoothMatrix b

/-- Matrix multiplication on `EuclideanSpace ℝ ι`, the fibre of the asymptotic operator. -/
def eucMulVec (M : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  (WithLp.equiv 2 (ι → ℝ)).symm (M.mulVec ((WithLp.equiv 2 (ι → ℝ)) v))

/-- The coefficients `m y` converge to `ℓ (y 0)` as the distance to the compact core tends to
infinity, **together with all derivatives of order at most `k`**. -/
def ConvergesToLimit (r : CylinderRegion) (k : ℕ) (m : PlaneCoord → Matrix ι ι ℝ)
    (ℓ : ℝ → Matrix ι ι ℝ) : Prop :=
  ∀ i j, ∀ n ≤ k, ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ y ∈ r.strip, R ≤ r.distance y →
    ‖iteratedFDeriv ℝ n (fun z : PlaneCoord => m z i j - ℓ (z 0) i j) y‖ ≤ ε

/-- The same with the exponential rate `μ`: `‖D^n (m - ℓ)‖ ≤ C e^{-μ · distance}` for `n ≤ k`. -/
def DecaysToLimit (r : CylinderRegion) (k : ℕ) (m : PlaneCoord → Matrix ι ι ℝ)
    (ℓ : ℝ → Matrix ι ι ℝ) (μ : ℝ) : Prop :=
  ∀ i j, ∀ n ≤ k, ∃ C : ℝ, ∀ y ∈ r.strip,
    ‖iteratedFDeriv ℝ n (fun z : PlaneCoord => m z i j - ℓ (z 0) i j) y‖ ≤
      C * Real.exp (-μ * r.distance y)

/-- `A` is the **asymptotic operator** of the limit `a₁ ∂_s + a₀ ∂_t + b`: on the weak periodic
first order domain `orbitH1`, `A u = a₁⁻¹ (a₀ u' + b u)` (an exact graph, as in
`OrbitFrame.isAsymptoticOperator` and `BubbleSpectrumClaim`).  Written with `∂_s + A`, the operator
conjugated by the weight `e^{δ s}` is `∂_s + A - δ`, so that the weight must stay out of the
spectrum of `A` (see `applySmooth_weightedConjugate` in the Impl module `Conjugation` and
`weight_not_eigenvalue` in `Spectrum`). -/
def IsLimitAsymptoticOperator (L : EndLimit ι) (A : OrbitOperator (EuclideanSpace ℝ ι)) : Prop :=
  ∀ (u : ↥(orbitH1 (EuclideanSpace ℝ ι))) (z : OrbitL2 (EuclideanSpace ℝ ι)),
    A u = z ↔ ∃ w, IsOrbitDerivative u.val w ∧ ∀ᵐ t ∂orbitMeasure,
      z t = eucMulVec (L.a₁ t)⁻¹ (eucMulVec (L.a₀ t) (w t) + eucMulVec (L.b t) (u.val t))

/-- The (0,1)-operator `(∇ ξ)^{0,1} = ½ (∇_s ξ + κ J ∇_t ξ)` in cylinder coordinates, where
`∇_s = ∂_s + Γ_s`, `∇_t = ∂_t + Γ_t`, `J` is the complex structure of the fibre, `κ > 0` converts
the angular period one to the complex structure of the cylinder (`κ = 1/(2π)` on a bubble end where
`s + 2π i t` is holomorphic), and `Z` the additional order zero terms. -/
def cylindricalDbar (κ : ℝ) (J Γs Γt Z : PlaneCoord → Matrix ι ι ℝ) : ChartFirstOrder ι where
  A y d := (1 / 2 : ℝ) • (if d = 1 then (1 : Matrix ι ι ℝ) else κ • J y)
  B y := (1 / 2 : ℝ) • (Γs y + κ • (J y * Γt y)) + Z y

end Limits

/-! ### 4. The fixed non-degenerate orbit of a main end and the spectral data of an end -/

section Spectral

variable (ι : Type) [Fintype ι] [DecidableEq ι]

/-- The spectral input of a **main end** (C.1.6, C.11.1): a symplectic manifold with a compatible
almost complex structure, a Hamiltonian, a periodic orbit with an orthonormal frame of `γ^*TM`
(`OrbitFrame.compatible`), the asymptotic operator `J L_{X_H}`, self adjoint, the orbit
non-degenerate, and `gap` the smallest absolute value of an eigenvalue. -/
structure MainOrbitData : Type 1 where
  (ME : Type)
  [normedE : NormedAddCommGroup ME]
  [spaceE : NormedSpace ℝ ME]
  (MF : Type)
  [topF : TopologicalSpace MF]
  MI : ModelWithCorners ℝ ME MF
  (MM : Type)
  [topM : TopologicalSpace MM]
  [chartedM : ChartedSpace MF MM]
  sympl : SymplecticStructure MI MM
  cplx : AlmostComplexStructure MI MM
  ham : ℝ → MM → ℝ
  orbit : ℝ → MM
  frame : OrbitFrame sympl cplx ham orbit (EuclideanSpace ℝ ι)
  A : OrbitOperator (EuclideanSpace ℝ ι)
  gap : ℝ
  isAsymptotic : frame.isAsymptoticOperator A
  selfAdjoint : OrbitSelfAdjoint A
  nonDegenerate : frame.nonDegenerate
  isGap : isEndGap (orbitH1 (EuclideanSpace ℝ ι)) A gap

attribute [instance] MainOrbitData.normedE MainOrbitData.spaceE MainOrbitData.topF
  MainOrbitData.topM MainOrbitData.chartedM

/-- The spectral data of an end: either a **bubble end** (a complex structure `J` of the fibre and
the operator `(2π)⁻¹ J ∂_t` of `BubbleSpectrumClaim`) or a **main end** (a non-degenerate orbit). -/
inductive EndSpectralData : Type 1
  | bubble (J : Matrix ι ι ℝ) (A : OrbitOperator (EuclideanSpace ℝ ι))
  | main (m : MainOrbitData ι)

variable {ι}

/-- The end is a main end. -/
def EndSpectralData.isMain : EndSpectralData ι → Prop
  | .bubble _ _ => False
  | .main _ => True

/-- The weight used on the end: `δ_b` on bubble ends, `δ_m` on main ends. -/
def EndSpectralData.weight (δb δm : ℝ) : EndSpectralData ι → ℝ
  | .bubble _ _ => δb
  | .main _ => δm

/-- The smallest absolute eigenvalue of the orbit of a main end (`1` is a dummy on bubble ends,
which are not constrained by it). -/
def EndSpectralData.gap : EndSpectralData ι → ℝ
  | .bubble _ _ => 1
  | .main m => m.gap

/-- The asymptotic operator of the end. -/
def EndSpectralData.operator : EndSpectralData ι → OrbitOperator (EuclideanSpace ℝ ι)
  | .bubble _ A => A
  | .main m => m.A

/-- Compatibility of the spectral data with the limit `L` of the operator of the end.

*Bubble end*: `J² = -1`; the limit is `½ (∂_s + (2π)⁻¹ J ∂_t)` (the parallel transport frame
(B.4.1) kills the connection form, so `b = 0`); the asymptotic operator is `(2π)⁻¹ J ∂_t`; its real
spectrum is exactly `ℤ` (B.5.2, p. 145: the powers `z^n`, zero mode included); and the zero order
coefficient decays at an exponential rate `μ > δ_b` (this is why `δ_b < 1` is needed: the
constants must be mapped into the weighted target).
*Main end*: the asymptotic operator of the limit is `J L_{X_H}` of the orbit. -/
def EndSpectralData.Consistent (L : EndLimit ι) (δb : ℝ) (r : CylinderRegion) (k : ℕ)
    (op : ChartFirstOrder ι) : EndSpectralData ι → Prop
  | .bubble J A =>
      J * J = -1 ∧
      (∀ t, L.a₁ t = (1 / 2 : ℝ) • (1 : Matrix ι ι ℝ) ∧
        L.a₀ t = ((1 / 2 : ℝ) * (2 * Real.pi)⁻¹) • J ∧ L.b t = 0) ∧
      IsLimitAsymptoticOperator L A ∧
      endEigenvalues (orbitH1 (EuclideanSpace ℝ ι)) A = Set.range (fun n : ℤ => (n : ℝ)) ∧
      ∃ μ : ℝ, δb < μ ∧ DecaysToLimit r k (fun y => op.B y) (fun _ => 0) μ
  | .main m => IsLimitAsymptoticOperator L m.A

end Spectral

/-! ### 5. The geometric input -/

section Geometry

variable (ι : Type) [Fintype ι] [DecidableEq ι]

/-- One half-infinite end of the surface: glued to the core chart `chartIdx` along the collar
`collar` of the strip by the smooth embedding `change`, with the frame changes `srcFrame` of the
source bundle and `tgtFrame` of the target bundle; with the operator `op` in the cylinder
coordinates, its limit `limit` and its spectral data. -/
structure CylindricalEnd {Surf A : Type} (S : ChartSystem Surf A) : Type 1 where
  direction : EndDirection
  start : ℝ
  chartIdx : A
  collar : Set PlaneCoord
  isOpen_collar : IsOpen collar
  collar_sub : collar ⊆ (direction.region start).strip
  change : PlaneCoord → PlaneCoord
  change_mem : ∀ y ∈ collar, change y ∈ (S.chart chartIdx).target
  contDiffOn_change : ContDiffOn ℝ S.regularity change collar
  srcFrame : PlaneCoord → Matrix ι ι ℝ
  tgtFrame : PlaneCoord → Matrix ι ι ℝ
  contDiffOn_srcFrame : ContDiffOn ℝ S.regularity (fun y => fun i j => srcFrame y i j) collar
  contDiffOn_tgtFrame : ContDiffOn ℝ S.regularity (fun y => fun i j => tgtFrame y i j) collar
  isUnit_srcFrame : ∀ y ∈ collar, IsUnit (srcFrame y)
  isUnit_tgtFrame : ∀ y ∈ collar, IsUnit (tgtFrame y)
  op : ChartFirstOrder ι
  limit : EndLimit ι
  spectral : EndSpectralData ι

/-- The **geometric input** of the analysis: a compact part given by the finite chart system `S`
(relatively compact cores), the smooth bundle of sources (`src`, frames in the charts) and the
bundle of targets (`tgt`, `Ω^{0,1} ⊗ V`, same real rank), the operator `op a` in the core chart
`a`, and finitely many ends (the type `E` may be empty: compact case; all ends of one kind:
only bubble or only main ends). -/
structure CylindricalEllipticData : Type 1 where
  Surf : Type
  (A : Type)
  [fintypeA : Fintype A]
  S : ChartSystem Surf A
  src : BundleCocycle S ι
  tgt : BundleCocycle S ι
  op : A → ChartFirstOrder ι
  (E : Type)
  [fintypeE : Fintype E]
  endData : E → CylindricalEnd ι S

attribute [instance] CylindricalEllipticData.fintypeA CylindricalEllipticData.fintypeE

variable {ι}

/-- The closed region of the end. -/
def CylindricalEnd.region {Surf A : Type} {S : ChartSystem Surf A} (e : CylindricalEnd ι S) :
    CylinderRegion :=
  e.direction.region e.start

/-- The open strip of the end enlarged by one unit towards the compact part: the coefficients of
the operator of the end are smooth and elliptic there, hence bounded with all derivatives on every
bounded piece of the end (no blow up at the start of the end). -/
def CylindricalEnd.extStrip {Surf A : Type} {S : ChartSystem Surf A} (e : CylindricalEnd ι S) :
    Set PlaneCoord :=
  (e.direction.region (e.direction.extend e.start)).strip

/-- The exponent of the weight on the end. -/
def CylindricalEllipticData.endWeight (D : CylindricalEllipticData ι) (δb δm : ℝ) (e : D.E) : ℝ :=
  (D.endData e).spectral.weight δb δm

/-- The operator is a *global* operator: it takes smooth compatible sections of `src` to
compatible sections of `tgt`. -/
def CylindricalEllipticData.OperatorIsNatural (D : CylindricalEllipticData ι) : Prop :=
  ∀ s : SectionFamily D.A ι, IsCompatibleFamily D.S D.src s →
    (∀ a (m : ℕ), ContDiffOn ℝ m (s a) (D.S.chart a).target) →
    IsCompatibleFamily D.S D.tgt (fun a => (D.op a).applySmooth (s a))

/-- The operators of the ends agree with the operator of the core chart on the collars: if a smooth
`sc` in the core chart and a smooth `se` on the strip correspond on the collar, then the images
correspond with the frame change of the target. -/
def CylindricalEllipticData.EndOperatorsGlue (D : CylindricalEllipticData ι) : Prop :=
  ∀ (e : D.E) (sc se : PlaneCoord → ι → ℝ),
    (∀ m : ℕ, ContDiffOn ℝ m sc (D.S.chart (D.endData e).chartIdx).target) →
    (∀ m : ℕ, ContDiffOn ℝ m se (D.endData e).region.strip) →
    (∀ y ∈ (D.endData e).collar,
      sc ((D.endData e).change y) = ((D.endData e).srcFrame y).mulVec (se y)) →
    ∀ y ∈ (D.endData e).collar,
      (D.op (D.endData e).chartIdx).applySmooth sc ((D.endData e).change y) =
        ((D.endData e).tgtFrame y).mulVec ((D.endData e).op.applySmooth se y)

/-- The conditions on one end. -/
structure CylindricalEnd.Admissible {Surf A : Type} {S : ChartSystem Surf A}
    (e : CylindricalEnd ι S) (k : ℕ) (δb : ℝ) : Prop where
  elliptic : e.op.SmoothEllipticOn e.extStrip
  periodic_A : ∀ y ∈ e.region.strip, ∀ d, e.op.A (y + planeDir 0) d = e.op.A y d
  periodic_B : ∀ y ∈ e.region.strip, e.op.B (y + planeDir 0) = e.op.B y
  limit_elliptic : ∀ t, ∀ ξ : PlaneCoord, ξ ≠ 0 →
    Function.Bijective (ξ 0 • e.limit.a₀ t + ξ 1 • e.limit.a₁ t).mulVec
  converges_a₁ : ConvergesToLimit e.region k (fun y => e.op.A y 1) e.limit.a₁
  converges_a₀ : ConvergesToLimit e.region k (fun y => e.op.A y 0) e.limit.a₀
  converges_b : ConvergesToLimit e.region k (fun y => e.op.B y) e.limit.b
  spectral : e.spectral.Consistent e.limit δb e.region k e.op

/-- All the hypotheses on the geometric input, the order `k` and the weights. -/
structure CylindricalEllipticData.Admissible (D : CylindricalEllipticData ι) (k : ℕ)
    (δb δm : ℝ) : Prop where
  order : IsStandingOrder k
  core_elliptic : ∀ a, (D.op a).SmoothEllipticOn (D.S.chart a).target
  natural : D.OperatorIsNatural
  glue_natural : D.EndOperatorsGlue
  ends : ∀ e, (D.endData e).Admissible k δb
  weights : AdmissibleEndWeights
    (I := {e : D.E // (D.endData e).spectral.isMain})
    (fun e => (D.endData e.1).spectral.gap) δb δm

end Geometry

/-! ### 6. The weighted source and target -/

section Weighted

variable {ι : Type} [Fintype ι] [DecidableEq ι] (D : CylindricalEllipticData ι)

/-- An element of the source: the expressions of the section in the core charts, the free constants
of the ends (zero on main ends), and the **remainders** on the ends. -/
abbrev SrcTuple : Type := SectionFamily D.A ι × (D.E → ι → ℝ) × (D.E → PlaneCoord → ι → ℝ)

/-- An element of the target: the core expressions and the expressions on the ends. -/
abbrev TgtTuple : Type := SectionFamily D.A ι × (D.E → PlaneCoord → ι → ℝ)

variable (k : ℕ) (δb δm : ℝ)

/-- The section on the end `e`: the free constant plus the remainder times `e^{-δ · distance}`
(for the source of Pardon (B.4.3), (C.4.1): `ξ = ξ(n) + e^{-δ s} ρ` with
`ρ = e^{δ s}(ξ - ξ(n))`; main ends have `c = 0`). -/
def srcEndExpr (s : SrcTuple D) (e : D.E) (y : PlaneCoord) : ι → ℝ :=
  s.2.1 e + Real.exp (-(D.endWeight δb δm e) * (D.endData e).region.distance y) • s.2.2 e y

/-- The weighted source `W^{k,2,δ}`: the core expressions are a `W^{k,2}` section; the constants
vanish on main ends (**no free mode**); the remainders lie in `W^{k,2}` of the ends; and the
expression on every end agrees with the core chart on the collar. -/
def srcSections : Set (SrcTuple D) :=
  {s | IsSobolevSection D.S D.src k 2 s.1 ∧
    (∀ e, (D.endData e).spectral.isMain → s.2.1 e = 0) ∧
    (∀ e, IsEndSobolevVec (D.endData e).region k (s.2.2 e)) ∧
    ∀ e, ∀ᵐ y ∂(volume.restrict (D.endData e).collar),
      s.1 (D.endData e).chartIdx ((D.endData e).change y) =
        ((D.endData e).srcFrame y).mulVec (srcEndExpr D δb δm s e y)}

/-- The expression of a target element on the end multiplied by the weight (no subtraction: the
target has no free mode, also on bubble ends). -/
def tgtWeighted (η : TgtTuple D) (e : D.E) (y : PlaneCoord) : ι → ℝ :=
  Real.exp (D.endWeight δb δm e * (D.endData e).region.distance y) • η.2 e y

/-- The weighted target `W^{k-1,2,δ}` of `(0,1)`-forms with values in the bundle. -/
def tgtSections : Set (TgtTuple D) :=
  {η | IsSobolevSection D.S D.tgt (k - 1) 2 η.1 ∧
    (∀ e, IsEndSobolevVec (D.endData e).region (k - 1) (tgtWeighted D δb δm η e)) ∧
    ∀ e, ∀ᵐ y ∂(volume.restrict (D.endData e).collar),
      η.1 (D.endData e).chartIdx ((D.endData e).change y) =
        ((D.endData e).tgtFrame y).mulVec (η.2 e y)}

/-- The norm of the source: the norm of the core `W^{k,2}`, plus for every end the absolute values
of the constants (a norm of the finite dimensional space, commensurable with the Euclidean one)
and the `W^{k,2}` norm of the remainder (Pardon (B.4.3): `|ξ(n)|²` and the integral of
`|ξ - ξ(n)|² + ∑|D^jξ|²` times `e^{2δs}`). -/
def srcNorm (s : SrcTuple D) : ℝ :=
  sobolevNorm D.S k 2 s.1 +
    ∑ e, ((∑ i, |s.2.1 e i|) + endSobolevNormVec (D.endData e).region k (s.2.2 e))

/-- The norm of the target ((B.4.6): the integral of `∑_{j ≤ k-1} |D^j η|² e^{2δs}`). -/
def tgtNorm (η : TgtTuple D) : ℝ :=
  sobolevNorm D.S (k - 1) 2 η.1 +
    ∑ e, endSobolevNormVec (D.endData e).region (k - 1) (tgtWeighted D δb δm η e)

/-- `η` is the image of `s` under the operator, in the sense of distributions in every chart and
on every end (the weak equations of `ChartFirstOrder.WeakEquation`): `D s = η`. -/
def IsWeakImage (s : SrcTuple D) (η : TgtTuple D) : Prop :=
  (∀ a, (D.op a).WeakEquation (D.S.chart a).target (s.1 a) (η.1 a)) ∧
    ∀ e, (D.endData e).op.WeakEquation (D.endData e).region.strip
      (srcEndExpr D δb δm s e) (η.2 e)

end Weighted

/-! ### 7. Banach realization and the statement -/

/-- `X` is a realization of a space of classes of representatives `carrier ⊆ T` with the seminorm
`nrm` by the relation `rel`: every element has a representative, every representative lies in the
carrier and has the norm of `X`; `rel` is additive and homogeneous, every element of the carrier
represents an element, and a representative determines the element.  Since the sections are
defined only almost everywhere, nothing is said about `T` being a normed space itself (an
almost everywhere null representative has norm `0`, hence represents `0`). -/
structure IsClassRealization {T : Type} [AddCommGroup T] [Module ℝ T] (X : Type)
    [NormedAddCommGroup X] [NormedSpace ℝ X] (rel : X → T → Prop) (carrier : Set T)
    (nrm : T → ℝ) : Prop where
  exists_rep : ∀ x, ∃ t, rel x t
  rep_mem : ∀ x t, rel x t → t ∈ carrier
  norm_rep : ∀ x t, rel x t → ‖x‖ = nrm t
  rel_add : ∀ x y s t, rel x s → rel y t → rel (x + y) (s + t)
  rel_smul : ∀ (c : ℝ) x t, rel x t → rel (c • x) (c • t)
  surj : ∀ t ∈ carrier, ∃ x, rel x t
  unique : ∀ x y t, rel x t → rel y t → x = y

/-- The conclusion for given data, order and weights: Banach spaces realizing the weighted source
and the weighted target (both complete), and a **bounded** linear operator between them which
realizes `D` by the weak equations and satisfies `fredholmCondition`. -/
structure CylindricalFredholmRealization {ι : Type} [Fintype ι] [DecidableEq ι]
    (D : CylindricalEllipticData ι) (k : ℕ) (δb δm : ℝ) : Type 1 where
  (Xs : Type)
  (Xt : Type)
  [normedS : NormedAddCommGroup Xs]
  [spaceS : NormedSpace ℝ Xs]
  [completeS : CompleteSpace Xs]
  [normedT : NormedAddCommGroup Xt]
  [spaceT : NormedSpace ℝ Xt]
  [completeT : CompleteSpace Xt]
  relS : Xs → SrcTuple D → Prop
  relT : Xt → TgtTuple D → Prop
  isRealizationS : IsClassRealization Xs relS (srcSections D k δb δm) (srcNorm D k)
  isRealizationT : IsClassRealization Xt relT (tgtSections D k δb δm) (tgtNorm D k δb δm)
  op : Xs →L[ℝ] Xt
  realizes : ∀ x s η, relS x s → relT (op x) η → IsWeakImage D δb δm s η
  fredholm : fredholmCondition op

/-- **Statement** (to be proved; Lockhart–McOwen [LM85], Pardon B.5.2 p. 145, C.4, C.11.1):
for every geometric input with finitely many half-infinite cylindrical ends (compact case,
only bubble ends, only main ends and mixed cases included), every order `k ≥ 6` and weights
`0 < δ_b < 1`, `0 < δ_m < 1`, `δ_m <` the gap of every orbit, satisfying the conditions of
`CylindricalEllipticData.Admissible` (smooth elliptic operators, convergence of the coefficients to
the translation invariant limit, integer spectrum on bubble ends, non-degenerate orbits with
compatible `J` and gap on main ends), the weighted spaces are Banach spaces and the operator is a
bounded Fredholm operator between them.  This does **not** follow from the gap of the asymptotic
operator alone. -/
def CylindricalEllipticAnalysis : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (D : CylindricalEllipticData ι) (k : ℕ) (δb δm : ℝ),
    D.Admissible k δb δm → Nonempty (CylindricalFredholmRealization D k δb δm)

end ImplicitAtlas.Full.EL
end
