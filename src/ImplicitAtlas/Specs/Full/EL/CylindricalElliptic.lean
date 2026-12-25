import Mathlib
import ImplicitAtlas.Specs.Full.EL.EllipticLocal
import ImplicitAtlas.Specs.Full.EL.EndSpectrum
import ImplicitAtlas.Specs.Full.EL.FredholmSquare
import ImplicitAtlas.Specs.Full.EL.NormalizedElliptic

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
2. Ends: direction, region, open strip, full period-one collar strips (`collarStrip`,
   `extCollarStrip`, `levelSet`) and one period; the Sobolev norm `W^{k,2}` of a periodic function
   on an end (weak derivatives on the strip, `L²` over one period), `endSobolevNorm`.
3. Geometric input `CylindricalEllipticData`: a finite chart system `S` for the compact disc
   compactification `Surf`, the smooth source and target bundles (cocycles), the (0,1)-operator in
   the core charts, and finitely many half-infinite ends (possibly none; possibly only bubble or
   only main ends).  Each end carries an excised inner closed disc `excised ⊆ (S.chart chartIdx).target`
   whose removal from `Surf` yields the true punctured surface core `coreSurf = Surf \ ⋃ e, K_e`,
   glued along the full period-one cylindrical collar annulus `collar` to the half-infinite end so
   that core, annulus, and ends form one smooth manifold without boundary.
4. The conditions (`ValidCollarGluing`, `CylindricalEnd.Admissible`,
   `CylindricalEllipticData.Admissible`): smooth separated core atlas and smooth bundle cocycles,
   full period-one collar quotient diffeomorphic onto the punctured-disc annulus with smooth
   periodic invertible frames, exact separation of the excised inner disc with the core edge
   `frontier excised` covered by the interior of the end strip, pairwise disjoint filled discs for
   distinct ends, smooth elliptic operators, global naturality on the punctured core, collar
   operator gluing, convergence of the end coefficients to the limit in `C^k` (exponentially fast
   for the zero order term on bubble ends), the identification of the asymptotic operator of the
   limit (`IsLimitAsymptoticOperator`), integer spectrum on bubble ends, a fixed non-degenerate
   orbit with a compatible `J` and the gap on main ends, and weights `0 < δ_b < 1`, `0 < δ_m < 1`,
   `δ_m <` gap of every orbit.
5. The weighted source and target (`srcSections`, `tgtSections`, `srcNorm`, `tgtNorm`,
   `IsWeakImage`) on the single glued surface: Sobolev regularity, compatibility, norms, and weak
   equations on the punctured core `puncturedCore` / `puncturedTarget` / `puncturedOverlap` glued
   along the collars to the weighted ends (free constant `c ∈ ℝ^ι` + weighted remainder on bubble
   ends; no free mode on main ends; weighted target without subtraction).
6. `IsClassRealization`, `CylindricalFredholmRealization`: a Banach realization of both spaces,
   a bounded operator realizing `D` by the weak equations of EL04L, and `fredholmCondition`.
7. `CylindricalEllipticAnalysis`: the statement, quantified over all data and parameters, that
   under the conditions such a realization exists.

## Scope

Nothing here is a theorem of Lockhart–McOwen or of elliptic regularity: `CylindricalEllipticAnalysis`
is a `Prop` which is to be proved.  A gap of the asymptotic operator alone (`isEndGap`) does not
imply that an arbitrary operator is Fredholm; the statement above says it only for operators whose
coefficients converge to the limit as required.  The order is `k ≥ 6` (`IsStandingOrder`) and `p = 2`.
The norms are the sums of the `W^{k,2}` norms of the punctured cores and of the *conjugated*
functions `e^{δ s} (u - c)` over the ends, which for fixed `δ`, `k` is commensurable with the norms
(B.4.3), (B.4.6) of Pardon (the derivatives of the weight are bounded multiples of the weight).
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

/-- Continuity of the longitudinal distance function of a cylinder region. -/
theorem CylinderRegion.continuous_distance (r : CylinderRegion) : Continuous r.distance := by
  have h1 : Continuous fun x : PlaneCoord => x 1 := (EuclideanSpace.proj (1 : Fin 2)).continuous
  cases r with
  | positive a => exact h1.sub continuous_const
  | negative b => exact continuous_const.sub h1
  | finite a b => exact (h1.sub continuous_const).min (continuous_const.sub h1)

/-- The longitudinal distance is invariant under angular shifts along `planeDir 0`. -/
theorem CylinderRegion.distance_add_period (r : CylinderRegion) (y : PlaneCoord) (c : ℝ) :
    r.distance (y + c • planeDir 0) = r.distance y := by
  have h1 : (y + c • planeDir 0) 1 = y 1 := by
    simp [planeDir, EuclideanSpace.single_apply]
  cases r <;> simp [CylinderRegion.distance, h1]

/-- The open full-period collar strip `{y | 0 < r.distance y < w}` of positive width `w` at the
start of the end `r`.  Its quotient by `y ↦ y + planeDir 0` is the open cylinder `S¹ × (0, w)`. -/
def CylinderRegion.collarStrip (r : CylinderRegion) (w : ℝ) : Set PlaneCoord :=
  {y | 0 < r.distance y ∧ r.distance y < w}

/-- The enlarged open collar strip `{y | -ε < r.distance y < w + ε}` extending `ε` units across
both the start edge `{distance = 0}` and the inner core edge `{distance = w}`. -/
def CylinderRegion.extCollarStrip (r : CylinderRegion) (w ε : ℝ) : Set PlaneCoord :=
  {y | -ε < r.distance y ∧ r.distance y < w + ε}

/-- The longitudinal level circle `{y | r.distance y = c}` (universal cover of `S¹ × {c}`). -/
def CylinderRegion.levelSet (r : CylinderRegion) (c : ℝ) : Set PlaneCoord :=
  {y | r.distance y = c}

theorem CylinderRegion.isOpen_collarStrip (r : CylinderRegion) (w : ℝ) :
    IsOpen (r.collarStrip w) :=
  (isOpen_lt continuous_const r.continuous_distance).inter
    (isOpen_lt r.continuous_distance continuous_const)

theorem CylinderRegion.isOpen_extCollarStrip (r : CylinderRegion) (w ε : ℝ) :
    IsOpen (r.extCollarStrip w ε) :=
  (isOpen_lt continuous_const r.continuous_distance).inter
    (isOpen_lt r.continuous_distance continuous_const)

theorem CylinderRegion.collarStrip_subset_strip (dir : EndDirection) (N w : ℝ) :
    (dir.region N).collarStrip w ⊆ (dir.region N).strip := by
  intro y hy
  cases dir <;> simpa [EndDirection.region, CylinderRegion.strip, CylinderRegion.distance,
    sub_pos] using hy.1

theorem CylinderRegion.collarStrip_subset_extCollarStrip (r : CylinderRegion) {w ε : ℝ}
    (hε : 0 < ε) : r.collarStrip w ⊆ r.extCollarStrip w ε := by
  intro y hy
  exact ⟨by linarith [hy.1], by linarith [hy.2]⟩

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
`collar` of the strip by the smooth coordinate map `change`, with excised inner closed disc
`excised ⊆ (S.chart chartIdx).target` removed from the compactification `Surf`, frame changes
`srcFrame` of the source bundle and `tgtFrame` of the target bundle, the operator `op` in the
cylinder coordinates, its limit `limit` and its spectral data. -/
structure CylindricalEnd {Surf A : Type} (S : ChartSystem Surf A) : Type 1 where
  direction : EndDirection
  start : ℝ
  chartIdx : A
  collar : Set PlaneCoord
  isOpen_collar : IsOpen collar
  collar_sub : collar ⊆ (direction.region start).strip
  excised : Set PlaneCoord
  isCompact_excised : IsCompact excised
  excised_sub : excised ⊆ (S.chart chartIdx).target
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

/-- The **geometric input** of the analysis: a compact disc compactification given by the finite
chart system `S` (relatively compact cores), the smooth bundle of sources (`src`, frames in the
charts) and the bundle of targets (`tgt`, `Ω^{0,1} ⊗ V`, same real rank), the operator `op a` in
the core chart `a`, and finitely many ends (the type `E` may be empty: compact case; all ends of
one kind: only bubble or only main ends).  Excising the inner closed disc `(endData e).excised`
of every end from `Surf` and gluing along the collars yields the punctured surface on which the
weighted analysis takes place. -/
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

/-- The filled disc `e.excised ∪ e.change '' e.collar` in the chart `e.chartIdx`: the excised
inner closed disc together with its surrounding collar annulus. -/
def CylindricalEnd.filledDisc {Surf A : Type} {S : ChartSystem Surf A} (e : CylindricalEnd ι S) :
    Set PlaneCoord :=
  e.excised ∪ e.change '' e.collar

/-- The excised inner closed disc of end `e`, viewed as a subset of `Surf`. -/
def CylindricalEnd.excisedSurf {Surf A : Type} {S : ChartSystem Surf A} (e : CylindricalEnd ι S) :
    Set Surf :=
  (S.chart e.chartIdx).symm '' e.excised

/-- The filled disc of end `e`, viewed as a subset of `Surf`. -/
def CylindricalEnd.filledDiscSurf {Surf A : Type} {S : ChartSystem Surf A}
    (e : CylindricalEnd ι S) : Set Surf :=
  (S.chart e.chartIdx).symm '' e.filledDisc

/-- The union of all excised inner closed discs on `D.Surf`. -/
def CylindricalEllipticData.excisedSurf (D : CylindricalEllipticData ι) : Set D.Surf :=
  ⋃ e : D.E, (D.endData e).excisedSurf

/-- The true punctured surface core `Σ_core = D.Surf \ ⋃ e, K_e`, obtained by removing the
excised inner closed disc of every cylindrical end from the compactification `D.Surf`. -/
def CylindricalEllipticData.coreSurf (D : CylindricalEllipticData ι) : Set D.Surf :=
  (D.excisedSurf)ᶜ

/-- The punctured chart target in chart `a`: coordinates in `(D.S.chart a).target` of points in
`D.coreSurf`. -/
def CylindricalEllipticData.puncturedTarget (D : CylindricalEllipticData ι) (a : D.A) :
    Set PlaneCoord :=
  {y ∈ (D.S.chart a).target | (D.S.chart a).symm y ∉ D.excisedSurf}

/-- The punctured chart core in chart `a`: coordinates in `D.S.core a` of points in
`D.coreSurf`. -/
def CylindricalEllipticData.puncturedCore (D : CylindricalEllipticData ι) (a : D.A) :
    Set PlaneCoord :=
  {y ∈ D.S.core a | (D.S.chart a).symm y ∉ D.excisedSurf}

/-- The punctured chart overlap from chart `a` to chart `b`: coordinates in `D.S.overlap a b` of
points in `D.coreSurf`. -/
def CylindricalEllipticData.puncturedOverlap (D : CylindricalEllipticData ι) (a b : D.A) :
    Set PlaneCoord :=
  {y ∈ D.S.overlap a b | (D.S.chart a).symm y ∉ D.excisedSurf}

/-- Compatibility of local expressions of a section of `T` on the punctured overlaps
`D.puncturedOverlap a b` (the true punctured surface core `D.coreSurf`). -/
def CylindricalEllipticData.IsPuncturedCompatible (D : CylindricalEllipticData ι)
    (T : BundleCocycle D.S ι) (s : SectionFamily D.A ι) : Prop :=
  ∀ a b, ∀ᵐ y ∂(volume.restrict (D.puncturedOverlap a b)),
    s b (D.S.chart b ((D.S.chart a).symm y)) =
      Matrix.mulVec (T.trans a b ((D.S.chart a).symm y)) (s a y)

/-- A `W^{k,p}` section of the bundle `T` on the punctured surface core `D.coreSurf`: compatible on
punctured chart overlaps and `W^{k,p}` on every punctured chart core `D.puncturedCore a`. -/
def CylindricalEllipticData.IsPuncturedSobolevSection (D : CylindricalEllipticData ι)
    (T : BundleCocycle D.S ι) (k : ℕ) (p : ℝ≥0∞) (s : SectionFamily D.A ι) : Prop :=
  D.IsPuncturedCompatible T s ∧ ∀ a, IsChartSobolevVec (D.puncturedCore a) k p (s a)

/-- The `W^{k,p}` norm on the punctured surface core `D.coreSurf`: the sum of the chart norms over
the punctured cores `D.puncturedCore a`.  When `D.E` is empty, this coincides with
`sobolevNorm D.S k p s`. -/
def CylindricalEllipticData.puncturedSobolevNorm (D : CylindricalEllipticData ι)
    (k : ℕ) (p : ℝ≥0∞) (s : SectionFamily D.A ι) : ℝ :=
  ∑ a : D.A, chartSobolevNormVec (D.puncturedCore a) k p (s a)

/-- The exponent of the weight on the end. -/
def CylindricalEllipticData.endWeight (D : CylindricalEllipticData ι) (δb δm : ℝ) (e : D.E) : ℝ :=
  (D.endData e).spectral.weight δb δm

/-- The operator is a *global* operator on the punctured core: it takes smooth compatible sections
of `src` on `D.puncturedTarget` to compatible sections of `tgt` on `D.puncturedOverlap`. -/
def CylindricalEllipticData.OperatorIsNatural (D : CylindricalEllipticData ι) : Prop :=
  ∀ s : SectionFamily D.A ι, D.IsPuncturedCompatible D.src s →
    (∀ a (m : ℕ), ContDiffOn ℝ m (s a) (D.puncturedTarget a)) →
    D.IsPuncturedCompatible D.tgt (fun a => (D.op a).applySmooth (s a))

/-- The operators of the ends agree with the operator of the core chart on the collars: if a smooth
`sc` on the punctured core chart target and a smooth `se` on the strip correspond on the collar,
then the images correspond with the frame change of the target. -/
def CylindricalEllipticData.EndOperatorsGlue (D : CylindricalEllipticData ι) : Prop :=
  ∀ (e : D.E) (sc se : PlaneCoord → ι → ℝ),
    (∀ m : ℕ, ContDiffOn ℝ m sc (D.puncturedTarget (D.endData e).chartIdx)) →
    (∀ m : ℕ, ContDiffOn ℝ m se (D.endData e).region.strip) →
    (∀ y ∈ (D.endData e).collar,
      sc ((D.endData e).change y) = ((D.endData e).srcFrame y).mulVec (se y)) →
    ∀ y ∈ (D.endData e).collar,
      (D.op (D.endData e).chartIdx).applySmooth sc ((D.endData e).change y) =
        ((D.endData e).tgtFrame y).mulVec ((D.endData e).op.applySmooth se y)

/-- **Punctured-core collar gluing contract** for one cylindrical end (Pardon B.5.2 pp. 145–146,
C.4, Lockhart–McOwen [LM85]):

There exist collar width `w > 0` and extension margin `0 < ε ≤ 1` such that:
* `e.collar` is the full open period-one strip `0 < distance < w` (never empty, never a partial
  angular slice, invariant under `y ↦ y + planeDir 0`);
* on the enlarged open strip `extCollar = {-ε < distance < w + ε}` (contained in `e.extStrip`),
  `e.change` maps into `(S.chart e.chartIdx).target`, is `C^∞`, has bijective differential
  everywhere, and identifies two points if and only if they differ by an integer period
  `m • planeDir 0` (so it descends to a smooth diffeomorphism from the period-one quotient
  `S¹ × (-ε, w + ε)` onto an open annulus in `(S.chart e.chartIdx).target`, with smooth inverse and
  uniformly bounded derivatives on the closed collar);
* `e.srcFrame` and `e.tgtFrame` are `C^∞`, `1`-periodic in `y 0`, and invertible on `extCollar`;
* `e.change` separates the excised inner disc from the punctured core with the right orientation:
  `e.change y ∈ e.excised ↔ w ≤ e.region.distance y` on `extCollar`, and
  `frontier e.excised ⊆ e.change '' e.region.levelSet w` (so the core edge `frontier e.excised` is
  completely covered by the interior of the end strip, leaving no uncovered boundary and no extra
  branch). -/
def CylindricalEnd.ValidCollarGluing {Surf A : Type} {S : ChartSystem Surf A}
    (e : CylindricalEnd ι S) : Prop :=
  ∃ w ε : ℝ, 0 < w ∧ 0 < ε ∧ ε ≤ 1 ∧
    let extCollar := e.region.extCollarStrip w ε
    e.collar = e.region.collarStrip w ∧
    (∀ y ∈ extCollar, e.change y ∈ (S.chart e.chartIdx).target) ∧
    (∀ m : ℕ, ContDiffOn ℝ m e.change extCollar) ∧
    (∀ y ∈ extCollar, Function.Bijective (fderiv ℝ e.change y)) ∧
    (∀ y₁ ∈ extCollar, ∀ y₂ ∈ extCollar,
      e.change y₁ = e.change y₂ ↔ ∃ m : ℤ, y₁ = y₂ + (m : ℝ) • planeDir 0) ∧
    (∀ m : ℕ, ContDiffOn ℝ m (fun y => fun i j => e.srcFrame y i j) extCollar) ∧
    (∀ m : ℕ, ContDiffOn ℝ m (fun y => fun i j => e.tgtFrame y i j) extCollar) ∧
    (∀ y ∈ extCollar, IsUnit (e.srcFrame y)) ∧
    (∀ y ∈ extCollar, IsUnit (e.tgtFrame y)) ∧
    (∀ y ∈ extCollar, e.srcFrame (y + planeDir 0) = e.srcFrame y) ∧
    (∀ y ∈ extCollar, e.tgtFrame (y + planeDir 0) = e.tgtFrame y) ∧
    (∀ y ∈ extCollar, e.change y ∈ e.excised ↔ w ≤ e.region.distance y) ∧
    frontier e.excised ⊆ e.change '' e.region.levelSet w

/-- The conditions on one end. -/
structure CylindricalEnd.Admissible {Surf A : Type} {S : ChartSystem Surf A}
    (e : CylindricalEnd ι S) (k : ℕ) (δb : ℝ) : Prop where
  collar_gluing : e.ValidCollarGluing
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
  openOverlaps : D.S.HasOpenOverlaps
  smoothAtlas : D.S.IsSmoothAtlas
  separatedAtlas : D.S.IsSeparatedAtlas
  smoothSrc : D.src.IsSmooth
  smoothTgt : D.tgt.IsSmooth
  core_elliptic : ∀ a, (D.op a).SmoothEllipticOn (D.S.chart a).target
  natural : D.OperatorIsNatural
  glue_natural : D.EndOperatorsGlue
  ends : ∀ e, (D.endData e).Admissible k δb
  ends_disjoint : Pairwise fun e₁ e₂ =>
    Disjoint (D.endData e₁).filledDiscSurf (D.endData e₂).filledDiscSurf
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

/-- The weighted source `W^{k,2,δ}` on the glued punctured surface: the core expressions are a
`W^{k,2}` section on the punctured core `D.coreSurf`; the constants vanish on main ends (**no free
mode**); the remainders lie in `W^{k,2}` of the ends; and the expression on every end agrees with
the punctured core chart on the collar annulus. -/
def srcSections : Set (SrcTuple D) :=
  {s | D.IsPuncturedSobolevSection D.src k 2 s.1 ∧
    (∀ e, (D.endData e).spectral.isMain → s.2.1 e = 0) ∧
    (∀ e, IsEndSobolevVec (D.endData e).region k (s.2.2 e)) ∧
    ∀ e, ∀ᵐ y ∂(volume.restrict (D.endData e).collar),
      s.1 (D.endData e).chartIdx ((D.endData e).change y) =
        ((D.endData e).srcFrame y).mulVec (srcEndExpr D δb δm s e y)}

/-- The expression of a target element on the end multiplied by the weight (no subtraction: the
target has no free mode, also on bubble ends). -/
def tgtWeighted (η : TgtTuple D) (e : D.E) (y : PlaneCoord) : ι → ℝ :=
  Real.exp (D.endWeight δb δm e * (D.endData e).region.distance y) • η.2 e y

/-- The weighted target `W^{k-1,2,δ}` of `(0,1)`-forms with values in the bundle on the glued
punctured surface. -/
def tgtSections : Set (TgtTuple D) :=
  {η | D.IsPuncturedSobolevSection D.tgt (k - 1) 2 η.1 ∧
    (∀ e, IsEndSobolevVec (D.endData e).region (k - 1) (tgtWeighted D δb δm η e)) ∧
    ∀ e, ∀ᵐ y ∂(volume.restrict (D.endData e).collar),
      η.1 (D.endData e).chartIdx ((D.endData e).change y) =
        ((D.endData e).tgtFrame y).mulVec (η.2 e y)}

/-- The norm of the source: the norm of the punctured core `W^{k,2}`, plus for every end the
absolute values of the constants (a norm of the finite dimensional space, commensurable with the
Euclidean one) and the `W^{k,2}` norm of the remainder (Pardon (B.4.3): `|ξ(n)|²` and the integral
of `|ξ - ξ(n)|² + ∑|D^jξ|²` times `e^{2δs}`). -/
def srcNorm (s : SrcTuple D) : ℝ :=
  D.puncturedSobolevNorm k 2 s.1 +
    ∑ e, ((∑ i, |s.2.1 e i|) + endSobolevNormVec (D.endData e).region k (s.2.2 e))

/-- The norm of the target ((B.4.6): the punctured core norm plus the integral of
`∑_{j ≤ k-1} |D^j η|² e^{2δs}` over each end). -/
def tgtNorm (η : TgtTuple D) : ℝ :=
  D.puncturedSobolevNorm (k - 1) 2 η.1 +
    ∑ e, endSobolevNormVec (D.endData e).region (k - 1) (tgtWeighted D δb δm η e)

/-- `η` is the image of `s` under the operator, in the sense of distributions on every punctured
core chart target and on every end strip (the weak equations of `ChartFirstOrder.WeakEquation`):
`D s = η` on the glued punctured surface. -/
def IsWeakImage (s : SrcTuple D) (η : TgtTuple D) : Prop :=
  (∀ a, (D.op a).WeakEquation (D.puncturedTarget a) (s.1 a) (η.1 a)) ∧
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
`CylindricalEllipticData.Admissible` (smooth separated compactification, smooth bundles, full
period-one collar gluing around pairwise disjoint excised discs, smooth elliptic operators,
convergence of the coefficients to the translation invariant limit, integer spectrum on bubble
ends, non-degenerate orbits with compatible `J` and gap on main ends), the weighted spaces are
Banach spaces and the operator is a bounded Fredholm operator between them.  This does **not**
follow from the gap of the asymptotic operator alone. -/
def CylindricalEllipticAnalysis : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (D : CylindricalEllipticData ι) (k : ℕ) (δb δm : ℝ),
    D.Admissible k δb δm → Nonempty (CylindricalFredholmRealization D k δb δm)

end ImplicitAtlas.Full.EL
end
