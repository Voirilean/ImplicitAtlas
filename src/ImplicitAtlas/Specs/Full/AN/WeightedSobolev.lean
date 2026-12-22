import Mathlib
import ImplicitAtlas.Specs.Full.EL.CylindricalElliptic
import ImplicitAtlas.Specs.Full.AN.NodeResolution

/-!
# Weighted Sobolev spaces on ends and necks

Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
pseudo-holomorphic curves* (arXiv:1309.2370v6): Appendix B.4 (pp. 142–143, Definitions B.4.1–B.4.3,
(B.4.1)–(B.4.7)), C.1.6 (pp. 169–170, (C.1.8)–(C.1.9)) and C.4 (pp. 172–174, Definitions
C.4.1–C.4.3, (C.4.1)–(C.4.6), Remark C.4.2).  Card AN03.

## What is defined

1. `admissibleWeight`, `admissibleWeights`, `IsOrbitGapFamily`: the standing hypotheses `k ≥ 6`,
   `0 < δ < 1`, `δ` below the smallest absolute eigenvalue of every non-degenerate orbit, with the
   weight of the bubble ends and necks kept separate from the weight of the main ends and necks.
2. `neckDistance`, `weightedFinite`, `weightedIntegral`, `HasWeightedNormSq`: the weight
   `e^{2δ min(s - N, 6S - N - s)}` and the weighted integral of `∑_{j ≤ k} (jets j)²`.  Finiteness
   (Bochner integrability) is demanded *before* the integral is read: a non-integrable function is
   never given the value `0`.
3. `chartWeakCovDeriv`, `chartWeakCovWord`, `HasCovJet`, `covTensorNormSq`: weak covariant
   derivatives `∇_d = ∂_d + Γ_d` in a frame (the fixed connections on `γ_i^* TM`, C.4.1 p. 173) and
   the norm of the `j`-th derivative tensor with respect to the standard flat metric of the
   cylinder.
4. `PieceKind`, `PieceKind.region`, `PieceKind.weight`, `PieceKind.IsConstant`: the four kinds of
   cylindrical pieces (bubble end `[0, ∞) × S¹`, bubble neck `[0, 6S] × S¹`, main end `[N, ∞) × S¹`
   resp. `(-∞, -N] × S¹`, main neck `[N, 6S - N] × S¹`), with the constant mode which is
   subtracted from the zero order term of the *source* on bubble ends (the node value `ξ(n)`) and
   bubble necks (the circle average at `s = 3S`) and is not subtracted on main pieces.
5. `HasPieceNormSq`: the exact contribution to the squared norm of one piece, (B.4.3), (B.4.6),
   (B.4.7), (C.4.1)–(C.4.6): `|c|² + ∫ (|ξ - c|² + ∑_{1 ≤ j ≤ k} |D^j ξ|²) e^{2 δ dist}`; for the
   target the constant is `0` and the order is `k - 1`.
6. `WeightedCurveData`: the geometric input (the compact part, the pieces, the node pairs), the
   weighted source `WeightedSrcNormSq` and target `WeightedTgtNormSq`, the closed `(0,1)` subspace
   `IsZeroOneTuple`, normalized node matching.
7. The asymptotic conditions (C.1.8)–(C.1.9) on maps and on forms over main ends.
8. The comparison with the compact normalization and with the unweighted norms: necks, bubble
   ends, main ends.

## Scope

Nothing here is a Sobolev embedding, a completeness theorem or an estimate: every such claim is a
`Prop`-valued definition (`NeckNormEquivalence`, `OrdinaryIntoWeighted`, `WeightedSpacesBanach`,
...) which is to be proved by later cards.  No quantity is assumed finite: every norm is a
relation which states finiteness first.
-/

noncomputable section
namespace ImplicitAtlas.Full.AN

open MeasureTheory
open ImplicitAtlas.Full.EL

/-! ### 1. The standing hypotheses on the order and the weights -/

/-- The standing hypotheses of Pardon B.4 (p. 142), C.1.6 (p. 169), C.4 (p. 172): the Sobolev order
`k ≥ 6` (so `W^{k,2} ↪ C^{k-2}`), the weight `0 < δ < 1`, and `δ` strictly below the smallest
absolute eigenvalue `gap i` of the asymptotic operator of every non-degenerate orbit `i`. -/
def admissibleWeight {I : Type} (k : ℕ) (δ : ℝ) (gap : I → ℝ) : Prop :=
  6 ≤ k ∧ 0 < δ ∧ δ < 1 ∧ ∀ i, δ < gap i

/-- The same with the weight of the bubble ends and necks `δb` kept separate from the weight of
the main ends and necks `δm` (the notation `W^{k,2,δ,δ}` of Pardon C.4): the bubble weight only
has to lie in `(0,1)` (the spectrum of the bubble end operator is `ℤ`, B.5.2), the main weight
has to lie below the gap of every orbit. -/
def admissibleWeights {I : Type} (k : ℕ) (δb δm : ℝ) (gap : I → ℝ) : Prop :=
  6 ≤ k ∧ (0 < δb ∧ δb < 1) ∧ 0 < δm ∧ δm < 1 ∧ ∀ i, δm < gap i

/-- `gap i` *is* the smallest absolute eigenvalue of the (real, densely defined) asymptotic operator
`A i` of the orbit `i` (`isEndGap`: the least element of the absolute values of the real point
spectrum is attained and positive).  This ties `admissibleWeight` to actual spectral data. -/
def IsOrbitGapFamily {I : Type} {V : I → Type} [∀ i, NormedAddCommGroup (V i)]
    [∀ i, InnerProductSpace ℝ (V i)] (A : ∀ i, OrbitOperator (V i)) (gap : I → ℝ) : Prop :=
  ∀ i, isEndGap (orbitH1 (V i)) (A i) (gap i)

/-- The weight `δ` is admissible for the orbits with asymptotic operators `A`: `gap` is the family
of smallest absolute eigenvalues, and `admissibleWeight k δ gap` holds. -/
def AdmissibleOrbitWeight {I : Type} {V : I → Type} [∀ i, NormedAddCommGroup (V i)]
    [∀ i, InnerProductSpace ℝ (V i)] (k : ℕ) (δ : ℝ) (A : ∀ i, OrbitOperator (V i))
    (gap : I → ℝ) : Prop :=
  IsOrbitGapFamily A gap ∧ admissibleWeight k δ gap

/-! ### 2. The weight and the weighted integral -/

/-- The distance to the boundary of the neck `[N, 6S - N]`, `min (s - N, 6S - N - s)`: the exponent
of the weight of (C.4.4) (`N = 0` is (C.4.2), the bubble neck `[0, 6S]`, p. 143 (B.4.7)).  It is
the distance function of `CylinderRegion.finite N (6S - N)`. -/
def neckDistance (N S s : ℝ) : ℝ := min (s - N) (6 * S - N - s)

/-- The weighted integrand `(∑_{j ≤ k} (jets x j)²) e^{2δ dist x}`; `jets x j` is the norm of the
`j`-th derivative at `x` (order `0`: the zero order term). -/
def weightedIntegrand {Ω : Type*} (k : ℕ) (δ : ℝ) (dist : Ω → ℝ) (jets : Ω → ℕ → ℝ) (x : Ω) : ℝ :=
  (∑ j ∈ Finset.range (k + 1), (jets x j) ^ 2) * Real.exp (2 * δ * dist x)

/-- The weighted integrand is Bochner integrable.  This is the first half of "the contribution
to the norm squared is `∫ ...`": the integrability is *required*, it is not recovered from the
value of the integral. -/
def weightedFinite {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (k : ℕ) (δ : ℝ)
    (dist : Ω → ℝ) (jets : Ω → ℕ → ℝ) : Prop :=
  Integrable (fun x => (∑ j ∈ Finset.range (k + 1), (jets x j) ^ 2) *
    Real.exp (2 * δ * dist x)) μ

/-- The weighted integral itself.  Its value means something only when `weightedFinite` holds
(a non-integrable function has Bochner integral `0`): use `HasWeightedNormSq`. -/
def weightedIntegral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (k : ℕ) (δ : ℝ)
    (dist : Ω → ℝ) (jets : Ω → ℕ → ℝ) : ℝ :=
  ∫ x, (∑ j ∈ Finset.range (k + 1), (jets x j) ^ 2) * Real.exp (2 * δ * dist x) ∂μ

/-- `v` is the contribution `cSq + ∫ ...` to the norm squared: the integrand is integrable
(`weightedFinite`) and `v` is the constant term `cSq` (the squared modulus of the constant mode, `0`
if none) plus the integral. -/
def HasWeightedNormSq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (k : ℕ) (δ : ℝ)
    (dist : Ω → ℝ) (cSq : ℝ) (jets : Ω → ℕ → ℝ) (v : ℝ) : Prop :=
  weightedFinite μ k δ dist jets ∧ v = cSq + weightedIntegral μ k δ dist jets

/-! ### 3. Weak covariant derivatives and the norm of the derivative tensor -/

section CovariantJets

variable {ι : Type*} [Fintype ι]

/-- `g` is the weak covariant derivative `∇_d f = ∂_d f + Γ_d f` on `U` of the vector valued function
`f` (a section in a frame) for the connection form `Γ` (`Γ x d` is the matrix of `Γ_d` at `x`): the
partial derivative `∂_d f` exists weakly (`chartWeakDerivVec`, with local integrability) and
`g = ∂_d f + Γ_d f` almost everywhere on `U`.  In the frames (B.4.1) on bubble pieces `Γ = 0`; on a
main end `Γ` is the connection form of the fixed connection on `γ_i^* TM` (C.4.1, p. 173). -/
def chartWeakCovDeriv (U : Set PlaneCoord) (Γ : PlaneCoord → Fin 2 → Matrix ι ι ℝ) (d : Fin 2)
    (f g : PlaneCoord → ι → ℝ) : Prop :=
  ∃ h : PlaneCoord → ι → ℝ, chartWeakDerivVec U (planeDir d) f h ∧
    g =ᵐ[volume.restrict U] fun x => h x + (Γ x d).mulVec (f x)

/-- Iterated weak covariant derivative along a word of coordinate directions: `[d₁, …, dₙ]` stands
for `∇_{d₁} ⋯ ∇_{dₙ} f` (the last letter acts first); the empty word means `g = f` almost
everywhere on `U`.  The metric of the cylinder is flat, so these are the iterates `D^j f`. -/
def chartWeakCovWord (U : Set PlaneCoord) (Γ : PlaneCoord → Fin 2 → Matrix ι ι ℝ) :
    List (Fin 2) → (PlaneCoord → ι → ℝ) → (PlaneCoord → ι → ℝ) → Prop
  | [], f, g => f =ᵐ[volume.restrict U] g
  | d :: w, f, g => ∃ h, chartWeakCovWord U Γ w f h ∧ chartWeakCovDeriv U Γ d h g

/-- `G` is a *jet of weak covariant derivatives* of `f` up to order `k` on `U`: for every word `w` of
directions of length at most `k`, `G w` is the iterated weak covariant derivative along `w`.  The
jet is determined only up to almost everywhere equality. -/
def HasCovJet (U : Set PlaneCoord) (Γ : PlaneCoord → Fin 2 → Matrix ι ι ℝ) (k : ℕ)
    (f : PlaneCoord → ι → ℝ) (G : List (Fin 2) → PlaneCoord → ι → ℝ) : Prop :=
  ∀ w : List (Fin 2), w.length ≤ k → chartWeakCovWord U Γ w f (G w)

/-- The squared norm of a vector in a fixed orthonormal frame of the fibre.  Pardon fixes a metric
on the fibre for the norms (B.4, C.4); by Remark C.4.2 another choice changes the norms by a
uniform factor, so the frames are taken orthonormal. -/
def frameNormSq (v : ι → ℝ) : ℝ := ∑ i, (v i) ^ 2

/-- The squared norm of the `j`-th covariant derivative tensor at `y`: the sum over all `2^j` words
of directions of length `j` of the squared frame norms, `∑ |∇_{d₁} ⋯ ∇_{dⱼ} f|²`. -/
def covTensorNormSq (G : List (Fin 2) → PlaneCoord → ι → ℝ) (j : ℕ) (y : PlaneCoord) : ℝ :=
  ∑ w : Fin j → Fin 2, frameNormSq (G (List.ofFn w) y)

/-- The jets of the weighted integral on a piece: order `0` is the zero order term with the constant
mode `c` **subtracted**, `|ξ - c|`; order `j ≥ 1` is `|D^j ξ|`, the norm of the `j`-th derivative
tensor (for a constant mode `c ≠ 0` the connection form is `0`, so `D^j (ξ - c) = D^j ξ`). -/
def pieceJets (c : ι → ℝ) (ξ : PlaneCoord → ι → ℝ)
    (G : List (Fin 2) → PlaneCoord → ι → ℝ) (y : PlaneCoord) : ℕ → ℝ
  | 0 => Real.sqrt (frameNormSq (ξ y - c))
  | j + 1 => Real.sqrt (covTensorNormSq G (j + 1) y)

/-- The contribution of one cylindrical piece with region `r` to the norm squared: there is a jet of
weak covariant derivatives of `ξ` up to order `k` on the open strip of `r`, and
`v = |c|² + ∫_{one period of r} (|ξ - c|² + ∑_{1 ≤ j ≤ k} |D^j ξ|²) e^{2δ dist}`
with `dist = r.distance` (`s` on `[0,∞)`, `s - N` on `[N,∞)`, `N - s`-reversed on negative ends,
`min` on necks) and integrability demanded first (`weightedFinite`).  With `c = 0` this is the
contribution of a main piece or of a target (no subtraction, no constant term); with `δ = 0, c = 0`
the usual unweighted `W^{k,2}` contribution of the piece. -/
def HasPieceNormSq (r : CylinderRegion) (Γ : PlaneCoord → Fin 2 → Matrix ι ι ℝ) (k : ℕ) (δ : ℝ)
    (c : ι → ℝ) (ξ : PlaneCoord → ι → ℝ) (v : ℝ) : Prop :=
  ∃ G : List (Fin 2) → PlaneCoord → ι → ℝ, HasCovJet r.strip Γ k ξ G ∧
    HasWeightedNormSq (volume.restrict r.period) k δ r.distance (frameNormSq c)
      (pieceJets c ξ G) v

end CovariantJets

/-! ### 4. The pieces of the curve: ends and necks, weights and constant modes -/

/-- The four kinds of cylindrical pieces of the curve `C_α` (Pardon B.2.1–B.2.4, C.1.3, C.3), in
coordinates `(t, s)` with `t` of period one and the longitudinal coordinate `s = y 1`:

* `bubbleEnd`: the end `[0, ∞) × S¹` at a node which is **not** smoothed (`N = 0`);
* `bubbleNeck S`: the neck `[0, 6S] × S¹` replacing a smoothed bubble node;
* `mainEnd positive N`: the positive main end `[N, ∞) × S¹` (`positive = true`) or the negative one
  `(-∞, -N] × S¹` (`positive = false`, the case "completely analogous", C.4 p. 172: reversed);
* `mainNeck positive N S`: the main neck `[N, 6S - N] × S¹` (`positive = true`) resp. its negative
  copy `[-6S + N, -N] × S¹` (`NodeResolution.PregluedMainMapSmooth`). -/
inductive PieceKind where
  | bubbleEnd
  | bubbleNeck (S : ℝ)
  | mainEnd (positive : Bool) (N : ℝ)
  | mainNeck (positive : Bool) (N S : ℝ)

namespace PieceKind

/-- The closed region of the piece in the coordinates `(t, s)`. -/
def region : PieceKind → CylinderRegion
  | bubbleEnd => .positive 0
  | bubbleNeck S => .finite 0 (6 * S)
  | mainEnd true N => .positive N
  | mainEnd false N => .negative (-N)
  | mainNeck true N S => .finite N (6 * S - N)
  | mainNeck false N S => .finite (-(6 * S) + N) (-N)

/-- The piece is a main end or a main neck (a piece of a Floer cylinder along a periodic orbit). -/
def isMain : PieceKind → Prop
  | bubbleEnd => False
  | bubbleNeck _ => False
  | mainEnd _ _ => True
  | mainNeck _ _ _ => True

/-- The exponent `δ` of the piece: `δb` on bubble ends and necks, `δm` on main ends and necks
(the two weights of `W^{k,2,δ,δ}` are kept apart). -/
def weight (δb δm : ℝ) : PieceKind → ℝ
  | bubbleEnd => δb
  | bubbleNeck _ => δb
  | mainEnd _ _ => δm
  | mainNeck _ _ _ => δm

/-- The geometric conditions of a piece: the bubble neck has `S > 0`, the main neck satisfies
`0 ≤ N < 3S` (so that the weight `min (s - N, 6S - N - s)` is the distance to the boundary of a
non-empty interval centered at `3S`, `IsNeckFamily`). -/
def WellFormed : PieceKind → Prop
  | bubbleEnd => True
  | bubbleNeck S => 0 < S
  | mainEnd _ _ => True
  | mainNeck _ N S => 0 ≤ N ∧ N < 3 * S

/-- `c` is the **constant mode** of `ξ` on the piece, the quantity which is subtracted from the
zero order term of the source and whose squared modulus is added to the norm squared:

* bubble end (B.4.3, C.4.1): `c = ξ(n)`, the node value, i.e. the uniform limit of `ξ(t, s)` as
  `s → ∞` (the value of the continuous representative at the node of the compact curve);
* bubble neck (B.4.2, C.4.2): `c = ∫_{S¹} ξ(t, 3S) dt`, the circle average at `s = 3S`;
  `t ↦ ξ(t, 3S)` must be integrable over one period *before* the integral is taken;
* main end and main neck: `c = 0`, nothing is subtracted (C.4.3, C.4.4). -/
def IsConstant {ι : Type*} [Fintype ι] :
    PieceKind → (PlaneCoord → ι → ℝ) → (ι → ℝ) → Prop
  | bubbleEnd, ξ, c => ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ y : PlaneCoord, 0 < y 1 → R ≤ y 1 →
      ‖ξ y - c‖ < ε
  | bubbleNeck S, ξ, c => 0 < S ∧ IntegrableOn (fun t : ℝ => ξ !₂[t, 3 * S]) (Set.Ioc 0 1) ∧
      c = ∫ t in Set.Ioc (0 : ℝ) 1, ξ !₂[t, 3 * S]
  | mainEnd _ _, _, c => c = 0
  | mainNeck _ _ _, _, c => c = 0

end PieceKind

/-! ### 5. The geometric input -/

section Geometry

variable (ι : Type) [Fintype ι] [DecidableEq ι]

/-- The gluing of a piece to the compact part along one **collar**: a smooth change of coordinates
from the open set `collar` of the piece into a chart `chartIdx` of the compact part, and the frame
changes `srcFrame` of `u_α^* TM` (between the trivialization of the piece, (B.4.1) resp. the one
near `γ_i(t)` of C.4.1, and the frame of the chart) and `tgtFrame` of the pair bundle
`T^* C̃ ⊗ u_α^* TM` (in the basis `∂_t, ∂_s`).  A neck has two collars, an end one. -/
structure CollarGlue {Surf A : Type} (S : ChartSystem Surf A) where
  chartIdx : A
  collar : Set PlaneCoord
  isOpen_collar : IsOpen collar
  change : PlaneCoord → PlaneCoord
  change_mem : ∀ y ∈ collar, change y ∈ (S.chart chartIdx).target
  contDiffOn_change : ContDiffOn ℝ S.regularity change collar
  srcFrame : PlaneCoord → Matrix ι ι ℝ
  tgtFrame : PlaneCoord → Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ
  contDiffOn_srcFrame : ContDiffOn ℝ S.regularity (fun y => fun i j => srcFrame y i j) collar
  contDiffOn_tgtFrame : ContDiffOn ℝ S.regularity (fun y => fun i j => tgtFrame y i j) collar
  isUnit_srcFrame : ∀ y ∈ collar, IsUnit (srcFrame y)
  isUnit_tgtFrame : ∀ y ∈ collar, IsUnit (tgtFrame y)

/-- One cylindrical piece (end or neck) of `C_α` with its fixed trivialization data:

* `kind` determines the region, the weight and the constant mode;
* `conn` is the connection form of the fixed connection on the trivialized bundle: `0` on bubble
  pieces (the parallel transport frame (B.4.1) kills it), and on main pieces the form of the fixed
  connection on `γ_i^* TM` (C.4.1 p. 173), in the coordinates `(t, s)` (only `t`-dependent);
* `glue`: its collars (finitely many) and `collar_sub`: they lie in the open strip of the piece;
* `kappa`, `J`: the complex structure of the cylinder, `j ∂_s = kappa ∂_t`
  (`kappa = (2π)⁻¹` on bubble pieces where `s + 2π i t` is holomorphic), and the almost complex
  structure `J` of the fibre in the trivialization along the piece. -/
structure WeightedPiece {Surf A : Type} (S : ChartSystem Surf A) : Type 1 where
  kind : PieceKind
  conn : PlaneCoord → Fin 2 → Matrix ι ι ℝ
  (Gl : Type)
  [fintypeGl : Fintype Gl]
  glue : Gl → CollarGlue ι S
  collar_sub : ∀ g, (glue g).collar ⊆ kind.region.strip
  kappa : ℝ
  J : PlaneCoord → Matrix ι ι ℝ

attribute [instance] WeightedPiece.fintypeGl

/-- The **geometric input** of the weighted spaces for one fixed curve `C_α`:

* the compact part given by a finite chart system `S` (relatively compact cores; these are the
  parts "away from the ends/necks", where the usual norm is used), with the bundle `src` of
  `u_α^* TM` and the bundle `tgt` of `T^* C̃_α ⊗_R u_α^* TM` (real rank `2 · rank`, frame
  `(∂_x, ∂_y) ⊗ frame`), and the almost complex structure `JCore` of the fibre in the core frames;
* finitely many pieces (bubble ends, bubble necks, main ends, main necks);
* the **nodes** which are not smoothed: pairs `plusEnd n`, `minusEnd n` of bubble ends over the same
  node `n ∈ C_α`, whose node values are identified through the common fibre `T_{u(n)} X`:
  `c(minusEnd n) = nodeGlue n · c(plusEnd n)` (normalized node matching, cf. `NodePair`). -/
structure WeightedCurveData : Type 1 where
  Surf : Type
  (A : Type)
  [fintypeA : Fintype A]
  S : ChartSystem Surf A
  src : BundleCocycle S ι
  tgt : BundleCocycle S (Fin 2 × ι)
  JCore : A → PlaneCoord → Matrix ι ι ℝ
  (P : Type)
  [fintypeP : Fintype P]
  piece : P → WeightedPiece ι S
  (NN : Type)
  [fintypeNN : Fintype NN]
  plusEnd : NN → P
  minusEnd : NN → P
  nodeGlue : NN → Matrix ι ι ℝ

attribute [instance] WeightedCurveData.fintypeA WeightedCurveData.fintypeP
  WeightedCurveData.fintypeNN

variable {ι}

/-- The standard complex structure of a holomorphic core chart, `j ∂_x = ∂_y`, `j ∂_y = -∂_x`
(row `a` = the coordinates of `j ∂_a`). -/
def stdCplx : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]

/-- The complex structure of a cylinder in the coordinates `(∂_t, ∂_s)` (indices `0, 1`): `j ∂_s =
kappa ∂_t`, hence `j ∂_t = -kappa⁻¹ ∂_s`. -/
def cylCplx (kappa : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![0, -kappa⁻¹; kappa, 0]

/-- Holomorphic coordinate changes: `d φ` commutes with the standard complex structure
`j (v₀, v₁) = (-v₁, v₀)`. -/
def HolomorphicChanges {Surf A : Type} (S : ChartSystem Surf A) : Prop :=
  ∀ a b, ∀ y ∈ ((S.chart a).symm.trans (S.chart b)).source, ∀ v : PlaneCoord,
    fderiv ℝ (fun z => S.chart b ((S.chart a).symm z)) y !₂[-(v 1), v 0] =
      !₂[-(fderiv ℝ (fun z => S.chart b ((S.chart a).symm z)) y v 1),
        fderiv ℝ (fun z => S.chart b ((S.chart a).symm z)) y v 0]

/-- The conditions on the geometric input: the pieces are well formed, `kappa > 0` (and `kappa =
(2π)⁻¹` on bubble pieces, where `s + 2π i t` is holomorphic, as for `endToDisc`), `J² = -1`
along the pieces and in the core charts, the core charts are holomorphic and `J` is natural for the
frame changes of `src`, the connection forms vanish on bubble pieces, and the nodes join two
distinct bubble ends with an invertible identification. -/
structure WeightedCurveData.WellFormed (X : WeightedCurveData ι) : Prop where
  piece_wellFormed : ∀ p, (X.piece p).kind.WellFormed
  kappa_pos : ∀ p, 0 < (X.piece p).kappa
  kappa_bubble : ∀ p, ¬ (X.piece p).kind.isMain → (X.piece p).kappa = (2 * Real.pi)⁻¹
  J_sq_piece : ∀ p y, (X.piece p).J y * (X.piece p).J y = -1
  J_sq_core : ∀ a y, X.JCore a y * X.JCore a y = -1
  holomorphic : HolomorphicChanges X.S
  J_natural : ∀ a b, ∀ y ∈ ((X.S.chart a).symm.trans (X.S.chart b)).source,
    X.src.trans a b ((X.S.chart a).symm y) * X.JCore a y =
      X.JCore b (X.S.chart b ((X.S.chart a).symm y)) * X.src.trans a b ((X.S.chart a).symm y)
  conn_zero : ∀ p, ¬ (X.piece p).kind.isMain → ∀ y d, (X.piece p).conn y d = 0
  node_bubbleEnd : ∀ n, (X.piece (X.plusEnd n)).kind = PieceKind.bubbleEnd ∧
    (X.piece (X.minusEnd n)).kind = PieceKind.bubbleEnd
  node_ne : ∀ n, X.plusEnd n ≠ X.minusEnd n
  isUnit_nodeGlue : ∀ n, IsUnit (X.nodeGlue n)

end Geometry

/-! ### 6. The weighted source and target -/

section Weighted

variable {ι : Type} [Fintype ι] [DecidableEq ι] (X : WeightedCurveData ι)

/-- An element of the source space: the local expressions of the section of `u_α^* TM` in the charts
of the compact part, and its expression `ξ_p` on every piece, in the trivialization of the piece
(for the bubble pieces the function `ξ : [0,∞) × S¹ → T_{u_0(n)} X` of Definition B.4.1). -/
abbrev WSrc : Type := SectionFamily X.A ι × (X.P → PlaneCoord → ι → ℝ)

/-- An element of the target space: the local expressions of the section of `T^* C̃_α ⊗_R u_α^* TM`
in the charts of the compact part, and the pair of functions `η = (η_t, η_s)` on every piece
(index `0` for `∂_t`, `1` for `∂_s`; `C.4.3`: "the section `η` is simply a pair of functions"). -/
abbrev WTgt : Type := SectionFamily X.A (Fin 2 × ι) × (X.P → PlaneCoord → (Fin 2 × ι) → ℝ)

/-- `f` is `1`-periodic in the angular coordinate `t = y 0`, almost everywhere on the strip of the
region `r` (vector valued version of `IsEndPeriodic`). -/
def IsPeriodicIn {κ : Type*} (r : CylinderRegion) (f : PlaneCoord → κ → ℝ) : Prop :=
  ∀ᵐ y ∂(volume.restrict r.strip), f (y + planeDir 0) = f y

/-- The block diagonal connection form on the pair bundle `T^* C̃ ⊗ u^* TM` in the basis `∂_t, ∂_s`:
the flat connection on the cylinder tensored with the connection `Γ` of the fibre. -/
def pairConn (Γ : PlaneCoord → Fin 2 → Matrix ι ι ℝ) :
    PlaneCoord → Fin 2 → Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ :=
  fun y d => Matrix.of fun a b => if a.1 = b.1 then Γ y d a.2 b.2 else 0

/-- Compatibility of the expression `ξ_p` on the piece `p` with the expressions of the compact part
on every collar (almost everywhere on the collar). -/
def SrcCollarCompatible (s : WSrc X) (p : X.P) : Prop :=
  ∀ g : (X.piece p).Gl, ∀ᵐ y ∂(volume.restrict ((X.piece p).glue g).collar),
    s.1 ((X.piece p).glue g).chartIdx (((X.piece p).glue g).change y) =
      (((X.piece p).glue g).srcFrame y).mulVec (s.2 p y)

/-- The same for the target. -/
def TgtCollarCompatible (η : WTgt X) (p : X.P) : Prop :=
  ∀ g : (X.piece p).Gl, ∀ᵐ y ∂(volume.restrict ((X.piece p).glue g).collar),
    η.1 ((X.piece p).glue g).chartIdx (((X.piece p).glue g).change y) =
      (((X.piece p).glue g).tgtFrame y).mulVec (η.2 p y)

/-- **The weighted source** `W^{k,2,δ,δ}(C_α, u_α^* TM)` with its norm (B.4.2–B.4.3, C.4.1):
`v` *is* the norm squared of `s`.  The conditions are, in this order:

1. the expressions of the compact part form a `W^{k,2}` section (`IsSobolevSection`), and the
   contribution of the compact part to the norm squared is the square of its usual `(k,2)` norm;
2. on every piece the expression is periodic and **continuous** (the continuous representative,
   `k ≥ 6`), and agrees with the compact part on the collars;
3. there are constant modes `c p` (node values on bubble ends, circle averages on bubble necks,
   `0` on main pieces) satisfying `IsConstant`, and **normalized node matching** at the nodes which
   are not smoothed: `c (minusEnd n) = nodeGlue n · c (plusEnd n)`;
4. every piece has contribution `f p = |c p|² + ∫ (|ξ - c|² + ∑_{1 ≤ j ≤ k} |D^j ξ|²) e^{2δ dist}`
   (`HasPieceNormSq`, integrability first) with the weight `δb` or `δm` of its kind;
5. `v` is the sum of the compact contribution and of the contributions of the pieces. -/
def WeightedSrcNormSq (k : ℕ) (δb δm : ℝ) (s : WSrc X) (v : ℝ) : Prop :=
  IsSobolevSection X.S X.src k 2 s.1 ∧
  (∀ p, IsPeriodicIn (X.piece p).kind.region (s.2 p) ∧
    ContinuousOn (s.2 p) (X.piece p).kind.region.strip) ∧
  (∀ p, SrcCollarCompatible X s p) ∧
  ∃ c : X.P → ι → ℝ,
    (∀ p, (X.piece p).kind.IsConstant (s.2 p) (c p)) ∧
    (∀ n, c (X.minusEnd n) = (X.nodeGlue n).mulVec (c (X.plusEnd n))) ∧
    ∃ f : X.P → ℝ,
      (∀ p, HasPieceNormSq (X.piece p).kind.region (X.piece p).conn k
        ((X.piece p).kind.weight δb δm) (c p) (s.2 p) (f p)) ∧
      v = (sobolevNorm X.S k 2 s.1) ^ 2 + ∑ p, f p

/-- **The weighted target** `W^{k-1,2,δ,δ}(C̃_α, T^* C̃_α ⊗_R u_α^* TM)` with its norm
(B.4.3, (B.4.6)–(B.4.7), C.4.3, (C.4.5)–(C.4.6)): the compact part is a `W^{k-1,2}` section of the
pair bundle, every piece carries the pair `η = (η_t, η_s)` with the contribution
`∫ ∑_{0 ≤ j ≤ k-1} |D^j η|² e^{2δ dist}`: **no subtraction and no constant term** (also on bubble
ends), the order is `k - 1`. -/
def WeightedTgtNormSq (k : ℕ) (δb δm : ℝ) (η : WTgt X) (v : ℝ) : Prop :=
  IsSobolevSection X.S X.tgt (k - 1) 2 η.1 ∧
  (∀ p, IsPeriodicIn (X.piece p).kind.region (η.2 p)) ∧
  (∀ p, TgtCollarCompatible X η p) ∧
  ∃ f : X.P → ℝ,
    (∀ p, HasPieceNormSq (X.piece p).kind.region (pairConn (X.piece p).conn) (k - 1)
      ((X.piece p).kind.weight δb δm) 0 (η.2 p) (f p)) ∧
    v = (sobolevNorm X.S (k - 1) 2 η.1) ^ 2 + ∑ p, f p

/-- The source sections: those with a finite norm squared. -/
def weightedSrcSections (k : ℕ) (δb δm : ℝ) : Set (WSrc X) :=
  {s | ∃ v, WeightedSrcNormSq X k δb δm s v}

/-- The target sections `T^* C̃ ⊗_R u^* TM` of class `W^{k-1,2,δ,δ}`. -/
def weightedTgtSections (k : ℕ) (δb δm : ℝ) : Set (WTgt X) :=
  {η | ∃ v, WeightedTgtNormSq X k δb δm η v}

open Classical in
/-- The norm squared of a source section: the value `v` with `WeightedSrcNormSq` if there is one
(it is unique, `PieceNormSqUnique`), `0` outside the space. -/
def weightedSrcNormSq (k : ℕ) (δb δm : ℝ) (s : WSrc X) : ℝ :=
  if h : ∃ v, WeightedSrcNormSq X k δb δm s v then h.choose else 0

open Classical in
/-- The norm squared of a target section, `0` outside the space. -/
def weightedTgtNormSq (k : ℕ) (δb δm : ℝ) (η : WTgt X) : ℝ :=
  if h : ∃ v, WeightedTgtNormSq X k δb δm η v then h.choose else 0

/-- The norm of a source section. -/
def weightedSrcNorm (k : ℕ) (δb δm : ℝ) (s : WSrc X) : ℝ :=
  Real.sqrt (weightedSrcNormSq X k δb δm s)

/-- The norm of a target section. -/
def weightedTgtNorm (k : ℕ) (δb δm : ℝ) (η : WTgt X) : ℝ :=
  Real.sqrt (weightedTgtNormSq X k δb δm η)

/-- The value of a pair `v = (v_∂t, v_∂s)` of vectors, the values of a form on `∂_t, ∂_s`, is a
`(0,1)`-form for the complex structure `j` (row `a` of `jm` = the coordinates of `j ∂_a`) and the
almost complex structure `J` of the fibre: `η ∘ j = -J ∘ η`, i.e. `η(j ∂_a) = -J η(∂_a)` for
`a = ∂_t, ∂_s`. -/
def IsZeroOneValue (jm : Matrix (Fin 2) (Fin 2) ℝ) (J : Matrix ι ι ℝ) (v : Fin 2 × ι → ℝ) :
    Prop :=
  ∀ a : Fin 2, (∑ b : Fin 2, jm a b • fun i => v (b, i)) = -(J.mulVec fun i => v (a, i))

/-- The tuple `η` takes values in `Ω^{0,1}_{C̃_α, j} ⊗_C u_α^* T M_J` (a *closed* subspace of
`T^* C̃_α ⊗_R u_α^* TM`, C.4 p. 174): almost everywhere in every core chart (holomorphic
coordinates, `stdCplx`) and on every piece (`cylCplx kappa`), the pointwise condition
`IsZeroOneValue` holds. -/
def IsZeroOneTuple (η : WTgt X) : Prop :=
  (∀ a, ∀ᵐ y ∂(volume.restrict (X.S.chart a).target),
      IsZeroOneValue stdCplx (X.JCore a y) (η.1 a y)) ∧
    ∀ p, ∀ᵐ y ∂(volume.restrict (X.piece p).kind.region.strip),
      IsZeroOneValue (cylCplx (X.piece p).kappa) ((X.piece p).J y) (η.2 p y)

/-- The closed subspace `W^{k-1,2,δ,δ}(C̃_α, Ω^{0,1}_{C̃_α, j} ⊗_C u_α^* TM_J)`, with the
restriction of the norm of the ambient space (C.4 p. 174). -/
def weightedZeroOneSections (k : ℕ) (δb δm : ℝ) : Set (WTgt X) :=
  {η | η ∈ weightedTgtSections X k δb δm ∧ IsZeroOneTuple X η}

end Weighted

/-! ### 7. The asymptotic conditions on main ends, (C.1.8)–(C.1.9) -/

section Asymptotic

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- (C.1.8): `u : S¹ × [N', ∞) → M` (positive end) resp. `S¹ × (-∞, -N'] → M` (negative end), in
a coordinate patch, is asymptotic to the periodic orbit `γ`: for some `N'` the function
`(t, s) ↦ exp_{γ(t)}^{-1} u(t, s)` has weak derivatives of order `≤ k` and
`∫ ∑_{j ≤ k} |D^j exp_{γ(t)}^{-1} u(t, s)|² e^{2sδ} dt ds < ∞`; the weight is `e^{2δ(s - N')}` on
`[N', ∞)` (the factor `e^{2δN'}` does not change finiteness) and reversed on the negative end.  The
orbit `γ` is `1`-periodic.  Independent of the choice of the metric and connection (Pardon). -/
def IsAsymptoticMainMap (E : ExpTransportData ι) (γ : ℝ → ι → ℝ) (δ : ℝ)
    (k : ℕ) (positive : Bool) (u : PlaneCoord → ι → ℝ) : Prop :=
  (∀ t, γ (t + 1) = γ t) ∧ ∃ N' : ℝ, ∃ v : ℝ,
    HasPieceNormSq (PieceKind.mainEnd positive N').region (fun _ _ => 0) k δ 0
      (fun y => E.log (γ (y 0)) (u y)) v

/-- (C.1.9): the section `η` of `Ω^{0,1} ⊗ u^* TM`, with values in the pair `(η_t, η_s)`, is
transported to the fibre at `γ(t)` by parallel transport, `PT_{u(t,s) → γ(t)} η(t, s)` (on both
components), and for some `N'`
`∫ ∑_{j ≤ k-1} |D^j PT_{u(t,s) → γ_i(t)} η(t,s)|² e^{2sδ} dt ds < ∞`. -/
def IsAsymptoticMainForm (E : ExpTransportData ι) (γ : ℝ → ι → ℝ) (δ : ℝ)
    (k : ℕ) (positive : Bool) (u : PlaneCoord → ι → ℝ) (η : PlaneCoord → Fin 2 × ι → ℝ) : Prop :=
  (∀ t, γ (t + 1) = γ t) ∧ ∃ N' : ℝ, ∃ v : ℝ,
    HasPieceNormSq (ι := Fin 2 × ι) (PieceKind.mainEnd positive N').region (fun _ _ => 0)
      (k - 1) δ 0
      (fun y (a : Fin 2 × ι) => ((E.pt (u y) (γ (y 0))).mulVec (fun i => η y (a.1, i))) a.2) v

end Asymptotic


/-! ### 8. The compact normalization and the comparison maps -/

section Comparison

/-- The open unit disc, the holomorphic coordinate `z` centered at the node in the compact
normalization `C̃`: a bubble end of `C_0` is the punctured disc `0 < |z| < 1`. -/
def nodeDisc : Set PlaneCoord := Metric.ball 0 1

/-- The cylinder coordinates of the bubble end as functions of the disc coordinate:
`z = e^{-(s + 2π i t)}`, i.e. `z = e^{-s} (cos 2πt, -sin 2πt)`.  Then `s + 2π i t` is holomorphic
(`j ∂_s = (2π)⁻¹ ∂_t`, `kappa = (2π)⁻¹`), the node `z = 0` is `s = ∞`. -/
def endToDisc (y : PlaneCoord) : PlaneCoord :=
  !₂[Real.exp (-(y 1)) * Real.cos (2 * Real.pi * y 0),
    -(Real.exp (-(y 1)) * Real.sin (2 * Real.pi * y 0))]

/-- The **comparison map of functions** (sections in the parallel transport frame (B.4.1)): the
pullback of a function `f` on the disc to the end, `ξ(t, s) = f(e^{-(s + 2π i t)})`. -/
def pullToEnd {κ : Type*} (f : PlaneCoord → κ → ℝ) : PlaneCoord → κ → ℝ :=
  fun y => f (endToDisc y)

/-- The **comparison map of forms**: a pair `ω = (ω(∂_x), ω(∂_y))` of values of a one form on the
disc is sent to the pair `(η_t, η_s) = (ω(∂_t z), ω(∂_s z))` of the pullback to the end, with
`∂_s z = -z = -(x, y)` and `∂_t z = -2π i z = 2π (y, -x)`.  Nothing is subtracted. -/
def formToEnd {ι : Type*} (ω : PlaneCoord → Fin 2 × ι → ℝ) : PlaneCoord → Fin 2 × ι → ℝ :=
  fun y a =>
    if a.1 = 0 then
      2 * Real.pi * ((endToDisc y) 1 * ω (endToDisc y) (0, a.2) -
        (endToDisc y) 0 * ω (endToDisc y) (1, a.2))
    else -((endToDisc y) 0 * ω (endToDisc y) (0, a.2) + (endToDisc y) 1 * ω (endToDisc y) (1, a.2))

variable {ι : Type} [Fintype ι] [DecidableEq ι] (X : WeightedCurveData ι)

/-- A piece with a plain contribution: periodic, continuous, and `HasPieceNormSq` with no constant
mode and the weight `δ` (`δ = 0`: the usual unweighted `W^{k,2}` norm of the piece). -/
def PlainPieceNormSq {κ : Type} [Fintype κ] (r : CylinderRegion)
    (Γ : PlaneCoord → Fin 2 → Matrix κ κ ℝ) (k : ℕ) (δ : ℝ) (ξ : PlaneCoord → κ → ℝ) (v : ℝ) :
    Prop :=
  IsPeriodicIn r ξ ∧ ContinuousOn ξ r.strip ∧ HasPieceNormSq r Γ k δ 0 ξ v

/-- The source representatives of the **compact normalization** (the *ordinary model*): bubble ends
carry a function on the disc `nodeDisc`, continuous at the node and in `W^{k,2}(nodeDisc)`;
bubble necks carry the usual unweighted norm; the main pieces keep the weight `δm` (the main ends of
C.4 are retained, `ordinaryEndModel`). -/
def OrdPieceNormSq (k : ℕ) (δm : ℝ) (p : X.P) (ξ : PlaneCoord → ι → ℝ) (v : ℝ) : Prop :=
  match (X.piece p).kind with
  | PieceKind.bubbleEnd =>
      IsChartSobolevVec nodeDisc k 2 ξ ∧ ContinuousOn ξ nodeDisc ∧
        v = (chartSobolevNormVec nodeDisc k 2 ξ) ^ 2
  | PieceKind.bubbleNeck _ =>
      PlainPieceNormSq (X.piece p).kind.region (X.piece p).conn k 0 ξ v
  | PieceKind.mainEnd _ _ =>
      PlainPieceNormSq (X.piece p).kind.region (X.piece p).conn k δm ξ v
  | PieceKind.mainNeck _ _ _ =>
      PlainPieceNormSq (X.piece p).kind.region (X.piece p).conn k δm ξ v

/-- The target representatives of the compact normalization: bubble ends carry the pair `(ω_x, ω_y)`
of a one form on the disc in `W^{k-1,2}(nodeDisc)` (nothing is subtracted, no continuity at the
node is required). -/
def OrdPieceNormSqT (k : ℕ) (δm : ℝ) (p : X.P) (η : PlaneCoord → Fin 2 × ι → ℝ) (v : ℝ) :
    Prop :=
  match (X.piece p).kind with
  | PieceKind.bubbleEnd =>
      IsChartSobolevVec nodeDisc (k - 1) 2 η ∧ v = (chartSobolevNormVec nodeDisc (k - 1) 2 η) ^ 2
  | PieceKind.bubbleNeck _ =>
      PlainPieceNormSq (X.piece p).kind.region (pairConn (X.piece p).conn) (k - 1) 0 η v
  | PieceKind.mainEnd _ _ =>
      PlainPieceNormSq (X.piece p).kind.region (pairConn (X.piece p).conn) (k - 1) δm η v
  | PieceKind.mainNeck _ _ _ =>
      PlainPieceNormSq (X.piece p).kind.region (pairConn (X.piece p).conn) (k - 1) δm η v

/-- The comparison map on source tuples: the bubble end pieces are pulled back from the disc, all
other pieces and the compact part are unchanged. -/
def ordToWeightedSrc (s : WSrc X) : WSrc X :=
  (s.1, fun p => match (X.piece p).kind with
    | PieceKind.bubbleEnd => pullToEnd (s.2 p)
    | _ => s.2 p)

/-- The comparison map on target tuples: the bubble end pieces are pulled back as forms. -/
def ordToWeightedTgt (η : WTgt X) : WTgt X :=
  (η.1, fun p => match (X.piece p).kind with
    | PieceKind.bubbleEnd => formToEnd (η.2 p)
    | _ => η.2 p)

/-- The squared norm of a source tuple of the compact normalization `W^{k,2}(C̃_α, u_α^* TM)`: the
usual norm on the compact part, on the discs and on the necks; node matching of the node values
`ξ(n) = ξ_p(0)`; the expressions on the collars glued to the compact part through the pullback. -/
def OrdinarySrcNormSq (k : ℕ) (δm : ℝ) (s : WSrc X) (v : ℝ) : Prop :=
  IsSobolevSection X.S X.src k 2 s.1 ∧
  (∀ p, SrcCollarCompatible X (ordToWeightedSrc X s) p) ∧
  (∀ n, s.2 (X.minusEnd n) 0 = (X.nodeGlue n).mulVec (s.2 (X.plusEnd n) 0)) ∧
  ∃ f : X.P → ℝ, (∀ p, OrdPieceNormSq X k δm p (s.2 p) (f p)) ∧
    v = (sobolevNorm X.S k 2 s.1) ^ 2 + ∑ p, f p

/-- The squared norm of a target tuple of the compact normalization
`W^{k-1,2}(C̃_α, T^* C̃_α ⊗_R u_α^* TM)`. -/
def OrdinaryTgtNormSq (k : ℕ) (δm : ℝ) (η : WTgt X) (v : ℝ) : Prop :=
  IsSobolevSection X.S X.tgt (k - 1) 2 η.1 ∧
  (∀ p, TgtCollarCompatible X (ordToWeightedTgt X η) p) ∧
  ∃ f : X.P → ℝ, (∀ p, OrdPieceNormSqT X k δm p (η.2 p) (f p)) ∧
    v = (sobolevNorm X.S (k - 1) 2 η.1) ^ 2 + ∑ p, f p

end Comparison

/-! ### 9. Statements (to be proved) -/

section Statements

/-- **Statement.**  The norm contribution of a piece is well defined: two values `v, v'` with
`HasPieceNormSq` for the same data coincide (weak derivatives are unique almost everywhere on the
open strip, so all jets give the same integrand almost everywhere). -/
def PieceNormSqUnique : Prop :=
  ∀ (ι : Type) [Fintype ι] (r : CylinderRegion) (Γ : PlaneCoord → Fin 2 → Matrix ι ι ℝ) (k : ℕ)
    (δ : ℝ) (c : ι → ℝ) (ξ : PlaneCoord → ι → ℝ) (v v' : ℝ),
    HasPieceNormSq r Γ k δ c ξ v → HasPieceNormSq r Γ k δ c ξ v' → v = v'

/-- **Statement.**  The weighted spaces are vector spaces: the spaces of finite norm contain `0`,
and are closed under sums and real multiples (and so is the closed subspace of `(0,1)`-forms). -/
def WeightedSpacesLinear : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (X : WeightedCurveData ι), X.WellFormed →
    ∀ (k : ℕ) (δb δm : ℝ), 6 ≤ k → 0 < δb → 0 < δm →
      (0 ∈ weightedSrcSections X k δb δm ∧
        (∀ s ∈ weightedSrcSections X k δb δm, ∀ t ∈ weightedSrcSections X k δb δm,
          s + t ∈ weightedSrcSections X k δb δm) ∧
        ∀ (c : ℝ), ∀ s ∈ weightedSrcSections X k δb δm, c • s ∈ weightedSrcSections X k δb δm) ∧
      (0 ∈ weightedTgtSections X k δb δm ∧
        (∀ η ∈ weightedTgtSections X k δb δm, ∀ θ ∈ weightedTgtSections X k δb δm,
          η + θ ∈ weightedTgtSections X k δb δm) ∧
        ∀ (c : ℝ), ∀ η ∈ weightedTgtSections X k δb δm, c • η ∈ weightedTgtSections X k δb δm) ∧
      (0 ∈ weightedZeroOneSections X k δb δm ∧
        (∀ η ∈ weightedZeroOneSections X k δb δm, ∀ θ ∈ weightedZeroOneSections X k δb δm,
          η + θ ∈ weightedZeroOneSections X k δb δm) ∧
        ∀ (c : ℝ), ∀ η ∈ weightedZeroOneSections X k δb δm,
          c • η ∈ weightedZeroOneSections X k δb δm)

/-- Banach realizations of the weighted source `W^{k,2,δ,δ}(C_α, u_α^* TM)`, of the weighted
target `W^{k-1,2,δ,δ}(C̃_α, T^* C̃_α ⊗_R u_α^* TM)` and of its closed subspace of `(0,1)`-forms with
the restricted norm: complete normed spaces `Xs, Xt, Xz` whose elements are the classes of
representatives of finite norm, carrying exactly the norms `weightedSrcNorm`, `weightedTgtNorm`
(`IsClassRealization`). -/
structure WeightedBanachRealization {ι : Type} [Fintype ι] [DecidableEq ι]
    (X : WeightedCurveData ι) (k : ℕ) (δb δm : ℝ) : Type 1 where
  (Xs : Type)
  (Xt : Type)
  (Xz : Type)
  [normedS : NormedAddCommGroup Xs]
  [spaceS : NormedSpace ℝ Xs]
  [completeS : CompleteSpace Xs]
  [normedT : NormedAddCommGroup Xt]
  [spaceT : NormedSpace ℝ Xt]
  [completeT : CompleteSpace Xt]
  [normedZ : NormedAddCommGroup Xz]
  [spaceZ : NormedSpace ℝ Xz]
  [completeZ : CompleteSpace Xz]
  relS : Xs → WSrc X → Prop
  relT : Xt → WTgt X → Prop
  relZ : Xz → WTgt X → Prop
  isRealizationS : IsClassRealization Xs relS (weightedSrcSections X k δb δm)
    (weightedSrcNorm X k δb δm)
  isRealizationT : IsClassRealization Xt relT (weightedTgtSections X k δb δm)
    (weightedTgtNorm X k δb δm)
  isRealizationZ : IsClassRealization Xz relZ (weightedZeroOneSections X k δb δm)
    (weightedTgtNorm X k δb δm)

/-- **Statement** (the weighted spaces are Banach spaces, Pardon B.4, C.4): for every well formed
geometric input and the standing hypotheses on the order and on the weights, the weighted source,
the weighted target and the closed subspace of `(0,1)`-forms are Banach spaces with the exact norms
of Definitions B.4.1–B.4.3, C.4.1, C.4.3. -/
def WeightedSpacesBanach : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (X : WeightedCurveData ι), X.WellFormed →
    ∀ (k : ℕ) (δb δm : ℝ), 6 ≤ k → 0 < δb → δb < 1 → 0 < δm → δm < 1 →
      Nonempty (WeightedBanachRealization X k δb δm)

/-- **Statement** (Pardon p. 143: "for fixed `α` this norm is equivalent to not weighting the necks,
though the two norms are not uniformly equivalent as `α → 0`"): on a **fixed** neck the weighted and
the unweighted contributions are finite simultaneously and comparable with constants depending on
the neck.  *Bubble neck* `[0, 6S] × S¹` (`1 ≤ k`, the constant is the circle average): `∃ C > 0`
with `v ≤ C v₀`, `v₀ ≤ C v`.  *Main neck* `[N, 6S - N] × S¹` (resp. its negative copy, no constant):
`v₀ ≤ v ≤ e^{δ (6S - 2N)} v₀`, an explicit constant which grows with the length of the neck. -/
def NeckNormEquivalence : Prop :=
  ∀ (ι : Type) [Fintype ι] (k : ℕ) (δ : ℝ), 1 ≤ k → 0 < δ →
    (∀ S : ℝ, 0 < S → ∃ C : ℝ, 0 < C ∧ ∀ (ξ : PlaneCoord → ι → ℝ) (c : ι → ℝ),
      (PieceKind.bubbleNeck S).IsConstant ξ c →
      IsPeriodicIn (PieceKind.bubbleNeck S).region ξ →
      ContinuousOn ξ (PieceKind.bubbleNeck S).region.strip →
      ((∃ v, HasPieceNormSq (PieceKind.bubbleNeck S).region (fun _ _ => 0) k δ c ξ v) ↔
        ∃ v₀, HasPieceNormSq (PieceKind.bubbleNeck S).region (fun _ _ => 0) k 0 0 ξ v₀) ∧
      ∀ v v₀, HasPieceNormSq (PieceKind.bubbleNeck S).region (fun _ _ => 0) k δ c ξ v →
        HasPieceNormSq (PieceKind.bubbleNeck S).region (fun _ _ => 0) k 0 0 ξ v₀ →
        v ≤ C * v₀ ∧ v₀ ≤ C * v) ∧
    (∀ (positive : Bool) (N S : ℝ), 0 ≤ N → N < 3 * S →
      ∀ (Γ : PlaneCoord → Fin 2 → Matrix ι ι ℝ) (ξ : PlaneCoord → ι → ℝ),
      ((∃ v, HasPieceNormSq (PieceKind.mainNeck positive N S).region Γ k δ 0 ξ v) ↔
        ∃ v₀, HasPieceNormSq (PieceKind.mainNeck positive N S).region Γ k 0 0 ξ v₀) ∧
      ∀ v v₀, HasPieceNormSq (PieceKind.mainNeck positive N S).region Γ k δ 0 ξ v →
        HasPieceNormSq (PieceKind.mainNeck positive N S).region Γ k 0 0 ξ v₀ →
        v₀ ≤ v ∧ v ≤ Real.exp (δ * (6 * S - 2 * N)) * v₀)

/-- **Statement** (the norms are *not* uniformly equivalent as the neck length `6S → ∞`): for no
constant `C` is `v₀ ≤ C v` true for all bubble necks `[0, 6S] × S¹`, `S > 0` (the constant
function `ξ ≡ e ≠ 0` has `v = |e|²` and `v₀ = 6S |e|²`).  This is why the weight in the necks is
essential for estimates which are uniform as `α → 0`. -/
def NeckNormNotUniform : Prop :=
  ∀ (ι : Type) [Fintype ι] [Nonempty ι] (k : ℕ) (δ : ℝ), 1 ≤ k → 0 < δ →
    ¬ ∃ C : ℝ, ∀ S : ℝ, 0 < S → ∀ (ξ : PlaneCoord → ι → ℝ) (c : ι → ℝ) (v v₀ : ℝ),
      (PieceKind.bubbleNeck S).IsConstant ξ c →
      IsPeriodicIn (PieceKind.bubbleNeck S).region ξ →
      ContinuousOn ξ (PieceKind.bubbleNeck S).region.strip →
      HasPieceNormSq (PieceKind.bubbleNeck S).region (fun _ _ => 0) k δ c ξ v →
      HasPieceNormSq (PieceKind.bubbleNeck S).region (fun _ _ => 0) k 0 0 ξ v₀ →
      v₀ ≤ C * v

/-- **Statement** (comparison of a bubble end with the compact normalization, the remark after
(B.5.7)): for `k ≥ 6` and `0 < δ < 1` there is a constant `C` such that the pullback of every
function `f ∈ W^{k,2}(nodeDisc)` continuous at the node has the constant mode `f(0)`, finite
weighted norm, and `v ≤ C ‖f‖²`.  (Since `|z| = e^{-s}`, the weight is `e^{2δ s} = |z|^{-2δ}` and
the decay `|f(z) - f(0)| ≲ |z|` is integrable against it, in the area `|z|^{-2} dA` of the end,
iff `δ < 1`.) -/
def BubbleEndPullbackBound : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (k : ℕ) (δ : ℝ), 6 ≤ k → 0 < δ → δ < 1 →
    ∃ C : ℝ, 0 < C ∧ ∀ f : PlaneCoord → ι → ℝ, IsChartSobolevVec nodeDisc k 2 f →
      ContinuousOn f nodeDisc →
      PieceKind.bubbleEnd.IsConstant (pullToEnd f) (f 0) ∧
      IsPeriodicIn PieceKind.bubbleEnd.region (pullToEnd f) ∧
      ContinuousOn (pullToEnd f) PieceKind.bubbleEnd.region.strip ∧
      ∃ v, HasPieceNormSq PieceKind.bubbleEnd.region (fun _ _ => 0) k δ (f 0) (pullToEnd f) v ∧
        v ≤ C * (chartSobolevNormVec nodeDisc k 2 f) ^ 2

/-- **Statement** (the same for one forms, (B.4.6), no subtraction): for `k ≥ 6`, `0 < δ < 1` there
is a constant `C` such that for every pair `ω ∈ W^{k-1,2}(nodeDisc)` the pullback `formToEnd ω` has
finite weighted norm `v ≤ C ‖ω‖²`. -/
def BubbleEndFormPullbackBound : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (k : ℕ) (δ : ℝ), 6 ≤ k → 0 < δ → δ < 1 →
    ∃ C : ℝ, 0 < C ∧ ∀ ω : PlaneCoord → Fin 2 × ι → ℝ,
      IsChartSobolevVec nodeDisc (k - 1) 2 ω →
      IsPeriodicIn PieceKind.bubbleEnd.region (formToEnd ω) ∧
      ∃ v, HasPieceNormSq (ι := Fin 2 × ι) PieceKind.bubbleEnd.region (fun _ _ => 0) (k - 1) δ 0
          (formToEnd ω) v ∧ v ≤ C * (chartSobolevNormVec nodeDisc (k - 1) 2 ω) ^ 2

/-- **Statement** (the comparison maps are bounded, for fixed `α`): for every well formed geometric
input and `k ≥ 6`, `0 < δb, δm < 1`, there is a constant `C` such that the comparison map
`ordToWeightedSrc` (resp. `ordToWeightedTgt`) sends every tuple of the compact normalization with
finite norm squared `v` to a tuple of the weighted space with finite norm squared `v' ≤ C v`.  The
constant depends on the geometric input (through the lengths of the necks). -/
def OrdinaryIntoWeighted : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (X : WeightedCurveData ι), X.WellFormed →
    ∀ (k : ℕ) (δb δm : ℝ), 6 ≤ k → 0 < δb → δb < 1 → 0 < δm → δm < 1 →
      ∃ C : ℝ, 0 < C ∧
        (∀ (s : WSrc X) (v : ℝ), OrdinarySrcNormSq X k δm s v →
          ∃ v', WeightedSrcNormSq X k δb δm (ordToWeightedSrc X s) v' ∧ v' ≤ C * v) ∧
        (∀ (η : WTgt X) (v : ℝ), OrdinaryTgtNormSq X k δm η v →
          ∃ v', WeightedTgtNormSq X k δb δm (ordToWeightedTgt X η) v' ∧ v' ≤ C * v)

/-- **The analysis of the weighted Sobolev spaces** (AN03; statements to be proved, none is used as
a hypothesis anywhere): the uniqueness of the norm contribution, the linear structure, the Banach
property of the weighted source, target and `(0,1)`-subspace, the equivalence on fixed necks and
its failure to be uniform, and the boundedness of the comparison maps with the compact
normalization.  Pardon B.4 pp. 142–143, C.1.6 pp. 169–170, C.4 pp. 172–174. -/
def WeightedSobolevAnalysis : Prop :=
  PieceNormSqUnique ∧ WeightedSpacesLinear ∧ WeightedSpacesBanach ∧ NeckNormEquivalence ∧
    NeckNormNotUniform ∧ BubbleEndPullbackBound ∧ BubbleEndFormPullbackBound ∧
    OrdinaryIntoWeighted

end Statements

end ImplicitAtlas.Full.AN
end
