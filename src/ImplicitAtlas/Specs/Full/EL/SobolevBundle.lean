import Mathlib
import ImplicitAtlas.Specs.Full.EL.WeakDerivatives

/-!
# Banach bundles of Sobolev sections, normalized matching and tangent constraints

Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
pseudo-holomorphic curves* (arXiv:1309.2370v6): Appendix B.1 (pp. 137–138, (B.1.4)–(B.1.8)),
B.4 (pp. 142–143), C.1.6 (pp. 169–170, (C.1.8)–(C.1.10)) and C.4 (pp. 172–174).

This module continues `WeakDerivatives` (card EL01).  There, the Sobolev spaces `W^{k,p}` are
defined for functions on subsets of the coordinate plane `PlaneCoord` by weak derivatives.  Here
those local spaces are assembled into **spaces of sections of vector bundles over a surface** and
the **linear conditions** which cut out the tangent spaces of the Banach manifolds of Pardon are
defined.  Nothing below is a Sobolev embedding, completeness, regularity or transversality
*theorem*: every such statement is recorded as a definition of a `Prop` (to be proved later) or
left to later cards.

## Contents

1. Numerical orders: `evaluationOrder` (`(k - ℓ) p > 2` and `1 < p`), the standing hypothesis
   `k ≥ 6` (`IsStandingOrder`), and the three notions of "highly differentiable".
2. Chart systems, bundle cocycles and connections (`ChartSystem`, `BundleCocycle`,
   `BundleConnection`): the base surface `C̃` (normalization) is a set with plane charts; the
   bundles `u^*TX` and `Ω^{0,1} ⊗ u^*TX` are given by **frames and transition matrices** in each
   chart (the fixed trivializations of Pardon B.4 (B.4.1)), with a linear connection `∇ = d + Γ`
   in the frames.
3. Sections: `SectionFamily`, `IsCompatibleFamily` (agreement of the local expressions on chart
   overlaps, almost everywhere), `IsSobolevSection`, `sobolevSections`, `sobolevNorm` (a finite
   sum of the EL01 norms on relatively compact cores, determined up to commensurability, as
   Pardon says on p. 142), and the statements `SobolevSectionsLinear`, `SobolevSectionsComplete`.
4. The generic linear matching conditions `matchedSections` of the target of this card.
5. Point values, nodes of the normalization and matching *in the same fibre*:
   `IsPointValue`, `IsPointEvaluation`, `NodePair`, `SatisfiesNodeMatching`, `nodeLeft`,
   `nodalMatchedSections`.
   Matching is a condition on the (continuous representatives of the) *source* sections only.
   The right-hand side `W^{k-1,p}(C̃, Ω^{0,1} ⊗ u^*TX)` has no point values and is defined on the
   normalization: `fibreModel`.
6. Constraints at the marked points: the true tangent space of the constraint submanifold
   (`IsEmbeddedSubmanifoldAt`, `trueTangentSpace`), the tangent conditions `D` and `D,H`.
7. Main breaking points: the asymptotic orbit condition (C.1.8) `IsAsymptoticToOrbit`.
   There is no matching of two free end values at a main break; the fixed orbit `γ` is data.
8. Exponential charts and translation: `ExpTransportData`, `expChart`, `ptToBase`.
9. Transverse moving intersection points (B.1.7, C.1.10) and local Banach bundle sections
   (B.1.8, C.1.6): `IsMovingIntersection`, `LocalBanachSection`, `IsRegularAt`, `IsFredholmAt`.

## Scope

*   Every manifold is seen through coordinate charts: the base surface by plane charts (as in
    EL01), the target manifold `X` (or `M`) by a coordinate patch `ι → ℝ` carrying its exponential
    map and parallel transport as data (`ExpTransportData`).  A section of `u^*TX` is expressed
    in a frame.  The choice of metric, connection and trivialization is part of the data; by
    Pardon (B.1, C.1.6) and Remark C.4.2 the resulting spaces and norms are independent of it up
    to equivalence, which is a statement not assumed here.
*   Weighted spaces on ends and necks (B.4.1–3, C.4.1–3) are the subject of a later card (AN03).
    The asymptotic orbit condition (C.1.8) is included here because it is the definition of the
    maps on main ends.
-/

noncomputable section
namespace ImplicitAtlas.Full.EL

open MeasureTheory
open scoped ENNReal

/-! ### 1. Numerical orders -/

/-- The order condition of Pardon B.1 (pp. 137–138): for `1 < p < ∞`, the embedding
`W^{k,p} ↪ C^ℓ` on a surface holds iff `(k - ℓ) p > 2`.  This is the condition under which the
evaluation of `W^{k,p}` sections at points and the `ℓ`-fold differentiability of the moving
intersection points (B.1.7) are meaningful; the embedding itself is not part of the
definition.  The exponent is a real number here; `evaluationOrder_iff_pointwise` compares with
`ChartSobolevPointwiseCondition` of EL01. -/
def evaluationOrder (k l : ℕ) (p : ℝ) : Prop :=
  1 < p ∧ 2 < ((k : ℝ) - (l : ℝ)) * p

/-- The standing hypothesis `k ∈ ℤ_{≥6}` of Pardon B.4 (p. 142) and C.1.6 (p. 169): with
`p = 2` it gives `W^{k,2} ↪ C^{k-2}`; it is only a hypothesis on the integer `k`. -/
def IsStandingOrder (k : ℕ) : Prop := 6 ≤ k

/-- The orders `evaluationOrder` of Pardon, in the notation of EL01: for `1 < p`, the order
condition is `ChartSobolevPointwiseCondition k ℓ (ENNReal.ofReal p)`. -/
theorem evaluationOrder_iff_pointwise (k l : ℕ) (p : ℝ) :
    evaluationOrder k l p ↔
      1 < p ∧ ChartSobolevPointwiseCondition k l (ENNReal.ofReal p) := by
  unfold evaluationOrder ChartSobolevPointwiseCondition
  constructor
  · rintro ⟨h1, h2⟩
    have hp : 0 ≤ p := by linarith
    exact ⟨h1, by rwa [ENNReal.toReal_ofReal hp]⟩
  · rintro ⟨h1, h2⟩
    have hp : 0 ≤ p := by linarith
    exact ⟨h1, by rwa [ENNReal.toReal_ofReal hp] at h2⟩

/-- "Highly differentiable" in the sense of Pardon B.1 (p. 137, after (B.1.7)): a family of
maps `f k : W k → Z` between normed spaces (the Banach models of order `k`) is highly
differentiable at the base points `w₀ k` if for every `ℓ < ∞` the map `f k` is of class `C^ℓ`
at `w₀ k` provided `k ≥ k₀(ℓ)`. -/
def IsHighlyDifferentiable {W : ℕ → Type*} {Z : Type*} [∀ k, NormedAddCommGroup (W k)]
    [∀ k, NormedSpace ℝ (W k)] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (f : ∀ k, W k → Z) (w₀ : ∀ k, W k) : Prop :=
  ∀ l : ℕ, ∃ k₀ : ℕ, ∀ k, k₀ ≤ k → ContDiffAt ℝ l (f k) (w₀ k)

/-- The sharper form of Pardon (after (B.1.8)): the map `f k` is of class `C^ℓ` as soon as
`W^{k,p} ↪ C^ℓ`, i.e. as soon as `evaluationOrder k ℓ p`.  This is a statement to be proved for
the actual intersection points; it is not assumed. -/
def IsDifferentiableUnderEvaluationOrder {W : ℕ → Type*} {Z : Type*}
    [∀ k, NormedAddCommGroup (W k)] [∀ k, NormedSpace ℝ (W k)] [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] (p : ℝ) (f : ∀ k, W k → Z) (w₀ : ∀ k, W k) : Prop :=
  ∀ k l : ℕ, evaluationOrder k l p → ContDiffAt ℝ l (f k) (w₀ k)

/-! ### 2. Chart systems and bundle cocycles -/

/-- A system of plane charts on a set `Surf` (the normalization `C̃` of a nodal curve, a bubble
component, a neck, an end, ...), together with a *core* in every chart used to define norms.

*   `chart a` is a bijection between the source `⊆ Surf` and an **open** subset
    `(chart a).target` of `PlaneCoord`; the sources cover `Surf`.
*   `core a ⊆ (chart a).target` is open and relatively compact (EL01 `IsChartRelCompact`),
    and the cores cover `Surf`.  This is the finite atlas with cutoff (the "metric used to define
    the norms") of Pardon p. 142: the norms depend on it only up to commensurability.
*   Every chart change `chart b ∘ (chart a).symm` is of class `C^regularity` on its (open) domain.

No topology on `Surf` is used: all analysis is done in the charts. -/
structure ChartSystem (Surf A : Type*) where
  /-- the plane charts -/
  chart : A → PartialEquiv Surf PlaneCoord
  isOpen_target : ∀ a, IsOpen (chart a).target
  cover : ∀ x : Surf, ∃ a, x ∈ (chart a).source
  /-- the cores on which the norms are computed -/
  core : A → Set PlaneCoord
  isOpen_core : ∀ a, IsOpen (core a)
  relCompact_core : ∀ a, IsChartRelCompact (core a) (chart a).target
  core_cover : ∀ x : Surf, ∃ a, ∃ _ : x ∈ (chart a).source, chart a x ∈ core a
  /-- the differentiability class of the chart changes -/
  regularity : ℕ
  contDiffOn_change : ∀ a b, ContDiffOn ℝ regularity
    (fun y => chart b ((chart a).symm y)) ((chart a).symm.trans (chart b)).source

/-- A real vector bundle of rank `ι` over the surface of a `ChartSystem`, given by a **frame in
every chart** and the transition matrices between the frames, i.e. by a cocycle.  The frame of the
chart `a` is the fixed trivialization of Pardon B.4 (B.4.1) (parallel transport from the center of
the node) or the trivialization `∂_s, ∂_t` of the cotangent bundle on a cylinder (B.4.3).

`trans a b x` expresses the coordinates in the frame of `a` as coordinates in the frame of `b`
at the point `x`: `v_b = trans a b x * v_a`.  The cocycle conditions are the identity and the
composition law on the overlaps; the entries are of class `C^regularity` in the coordinates of
the chart `a`. -/
structure BundleCocycle {Surf A : Type*} (S : ChartSystem Surf A) (ι : Type*) [Fintype ι]
    [DecidableEq ι] where
  trans : A → A → Surf → Matrix ι ι ℝ
  trans_self : ∀ a x, x ∈ (S.chart a).source → trans a a x = 1
  trans_comp : ∀ a b c x, x ∈ (S.chart a).source → x ∈ (S.chart b).source →
    x ∈ (S.chart c).source → trans b c x * trans a b x = trans a c x
  contDiffOn_trans : ∀ a b, ContDiffOn ℝ S.regularity
    (fun y => fun i j => trans a b ((S.chart a).symm y) i j)
    ((S.chart a).symm.trans (S.chart b)).source

/-! ### 3. Sections of a bundle given by a cocycle -/

/-- The local expressions of a section: for every chart `a` a function on the coordinate plane
with values in the frame coordinates `ι → ℝ` (only its restriction to `(chart a).target` matters).
-/
abbrev SectionFamily (A ι : Type*) : Type _ := A → PlaneCoord → ι → ℝ

section Sections

variable {Surf A ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The local expressions of a section of the bundle with cocycle `T` agree on the overlaps of
the charts: for almost every `y` in the domain of the chart change `a → b`,
`s_b(chart b (chart a⁻¹ y)) = trans a b · s_a(y)`.  This is the chart transformation of
sections; for Sobolev classes the relation can only hold almost everywhere. -/
def IsCompatibleFamily (S : ChartSystem Surf A) (T : BundleCocycle S ι)
    (s : SectionFamily A ι) : Prop :=
  ∀ a b, ∀ᵐ y ∂(volume.restrict ((S.chart a).symm.trans (S.chart b)).source),
    s b (S.chart b ((S.chart a).symm y)) =
      Matrix.mulVec (T.trans a b ((S.chart a).symm y)) (s a y)

/-- `f ∈ W^{k,p}(U; ℝ^ι)`: every component lies in `W^{k,p}(U)` of EL01. -/
def IsChartSobolevVec (U : Set PlaneCoord) (k : ℕ) (p : ℝ≥0∞) (f : PlaneCoord → ι → ℝ) : Prop :=
  ∀ i : ι, IsChartSobolev U k p fun x => f x i

/-- The chart norm of a vector valued function: the sum of the norms of the components, as for a
direct sum of normed spaces (Pardon B.5, p. 144: `‖a ⊕ b‖ := ‖a‖ + ‖b‖`). -/
def chartSobolevNormVec (U : Set PlaneCoord) (k : ℕ) (p : ℝ≥0∞) (f : PlaneCoord → ι → ℝ) : ℝ :=
  ∑ i : ι, chartSobolevNorm U k p fun x => f x i

/-- `s` is a section of class `W^{k,p}` of the bundle `T` over the surface of `S`: the local
expressions are compatible on the overlaps and lie in `W^{k,p}` of every core.  Since the cores
cover the surface and the chart changes and the transition functions are smooth, this is the
space `W^{k,p}(C̃, u^*TX)` of Pardon B.1 and B.4. -/
def IsSobolevSection (S : ChartSystem Surf A) (T : BundleCocycle S ι) (k : ℕ) (p : ℝ≥0∞)
    (s : SectionFamily A ι) : Prop :=
  IsCompatibleFamily S T s ∧ ∀ a, IsChartSobolevVec (S.core a) k p (s a)

/-- The set `W^{k,p}(C̃, E)` of Sobolev sections (local expressions in all charts). -/
def sobolevSections (S : ChartSystem Surf A) (T : BundleCocycle S ι) (k : ℕ) (p : ℝ≥0∞) :
    Set (SectionFamily A ι) :=
  {s | IsSobolevSection S T k p s}

/-- The norm of `W^{k,p}(C̃, E)`: the sum of the chart norms on the cores.  Pardon fixes the
norm only up to commensurability (p. 142); this is one such choice, for a finite atlas. -/
def sobolevNorm [Fintype A] (S : ChartSystem Surf A) (k : ℕ) (p : ℝ≥0∞)
    (s : SectionFamily A ι) : ℝ :=
  ∑ a : A, chartSobolevNormVec (S.core a) k p (s a)

/-- **Statement** (to be proved): the Sobolev sections of a bundle form a real vector space
(sums and real multiples of sections in `W^{k,p}` are again in `W^{k,p}`). -/
def SobolevSectionsLinear (S : ChartSystem Surf A) (T : BundleCocycle S ι) (k : ℕ)
    (p : ℝ≥0∞) : Prop :=
  (0 : SectionFamily A ι) ∈ sobolevSections S T k p ∧
    (∀ s ∈ sobolevSections S T k p, ∀ t ∈ sobolevSections S T k p,
      s + t ∈ sobolevSections S T k p) ∧
    ∀ (c : ℝ), ∀ s ∈ sobolevSections S T k p, c • s ∈ sobolevSections S T k p

/-- **Statement** (to be proved): the space `W^{k,p}(C̃, E)` is complete for `sobolevNorm`:
every sequence of Sobolev sections which is Cauchy for `sobolevNorm` converges to a Sobolev
section.  Here `p` is a real exponent in `(1, ∞)`. -/
def SobolevSectionsComplete [Fintype A] (S : ChartSystem Surf A) (T : BundleCocycle S ι)
    (k : ℕ) (p : ℝ) : Prop :=
  1 < p → ∀ s : ℕ → SectionFamily A ι, (∀ n, s n ∈ sobolevSections S T k (ENNReal.ofReal p)) →
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m n, N ≤ m → N ≤ n →
      sobolevNorm S k (ENNReal.ofReal p) (s m - s n) < ε) →
    ∃ s' ∈ sobolevSections S T k (ENNReal.ofReal p), ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n, N ≤ n →
      sobolevNorm S k (ENNReal.ofReal p) (s n - s') < ε

end Sections

/-! ### 3b. Linear connections on a bundle given by a cocycle -/

section Connections

variable {Surf A ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A **linear connection** on the bundle `T`, in the frames: in the chart `a` it is
`∇ = d + Γ_a`, where `Γ_a(y)(v) = ∑_d v_d Γ_a(y)_d` and `gamma a y d` is the matrix of `Γ_a(y)` on
the coordinate vector `∂_d`.  The **transformation law**
`Γ_b(φ y)(dφ_y v) · g = g · Γ_a(y)(v) - d g_y (v)`, where `g = trans a b` (at the point over `y`)
and `φ = chart b ∘ (chart a)⁻¹` is the chart change, says that `∇` is one and the same operator in
all frames: `∇_b (g ξ_a) = g ∇_a ξ_a`.  Pardon fixes connections on the bundles `γ_i^* TM` over
`S¹` (C.4.1, p. 173) and uses the covariant derivative `∇ξ` in the linearized operator
(Lemma B.5.1, p. 144, (B.5.3)). -/
structure BundleConnection (S : ChartSystem Surf A) (T : BundleCocycle S ι) where
  gamma : A → PlaneCoord → Fin 2 → Matrix ι ι ℝ
  contDiffOn_gamma : ∀ a, ContDiffOn ℝ S.regularity
    (fun y => fun (d : Fin 2) (i j : ι) => gamma a y d i j) (S.chart a).target
  transformation : ∀ a b, ∀ y ∈ ((S.chart a).symm.trans (S.chart b)).source, ∀ v : PlaneCoord,
    (∑ d : Fin 2, (fderiv ℝ (fun z => S.chart b ((S.chart a).symm z)) y v) d •
        gamma b (S.chart b ((S.chart a).symm y)) d) * T.trans a b ((S.chart a).symm y) =
      T.trans a b ((S.chart a).symm y) * (∑ d : Fin 2, v d • gamma a y d) -
        Matrix.of (fderiv ℝ (fun z => fun i j => T.trans a b ((S.chart a).symm z) i j) y v)

/-- The **covariant derivative** in the direction `v` of the local expression `s` (in the frame of
the chart `a`) at the coordinate point `y`: `∇_v s = d s (v) + Γ_a(y)(v) · s(y)`. -/
def BundleConnection.covariantDeriv {S : ChartSystem Surf A} {T : BundleCocycle S ι}
    (Γ : BundleConnection S T) (a : A) (s : PlaneCoord → ι → ℝ) (y v : PlaneCoord) : ι → ℝ :=
  fderiv ℝ s y v + Matrix.mulVec (∑ d : Fin 2, v d • Γ.gamma a y d) (s y)

end Connections

/-! ### 4. The linear matching conditions -/

/-- The **matched sections**: the linear subspace of the vector space `W` of sections cut out by

* the matching conditions `a i ξ = b i ξ` (`i ∈ I`): the values of two (evaluation) linear maps
  into the same fibre `V` coincide; for a node of a curve, `a i` and `b i` are the evaluations of
  the continuous representative of `ξ` at the two points of the normalization over the node, both
  taken in the fibre `T_{u(n)} X` (`nodeMatchingMaps`);
* the tangent conditions `m j ξ ∈ T j` (`j ∈ J`): the value of `ξ` at a marked point lies in a
  prescribed subspace of the fibre, for the constraints `u(p_j) ∈ D` or `H` this is the true
  tangent space of the submanifold (`trueTangentSpace`).

This is the tangent space of the Banach manifold of Pardon B.1.6 and C.1.6 (the subscripts `D` and
`D, H` of `W^{k,2,δ}(C_α, u^* TM)_{D,H}`).  No conditions are placed on the fibre
`W^{k-1,p}(C̃, Ω^{0,1} ⊗ u^*TX)` of the right-hand side (see `fibreModel`). -/
def matchedSections {W V I J : Type*} [AddCommGroup W] [Module ℝ W] [AddCommGroup V]
    [Module ℝ V] (a b : I → W →ₗ[ℝ] V) (m : J → W →ₗ[ℝ] V) (T : J → Submodule ℝ V) :
    Submodule ℝ W where
  carrier := {ξ | (∀ i, a i ξ = b i ξ) ∧ ∀ j, m j ξ ∈ T j}
  add_mem' := by
    rintro ξ η ⟨h1, h2⟩ ⟨h3, h4⟩
    refine ⟨fun i => ?_, fun j => ?_⟩
    · simp only [map_add, h1 i, h3 i]
    · simp only [map_add]
      exact (T j).add_mem (h2 j) (h4 j)
  zero_mem' := ⟨fun i => by simp, fun j => by simp⟩
  smul_mem' := by
    rintro c ξ ⟨h1, h2⟩
    refine ⟨fun i => ?_, fun j => ?_⟩
    · simp only [_root_.map_smul, h1 i]
    · simp only [_root_.map_smul]
      exact (T j).smul_mem c (h2 j)

theorem mem_matchedSections {W V I J : Type*} [AddCommGroup W] [Module ℝ W] [AddCommGroup V]
    [Module ℝ V] (a b : I → W →ₗ[ℝ] V) (m : J → W →ₗ[ℝ] V) (T : J → Submodule ℝ V) (ξ : W) :
    ξ ∈ matchedSections a b m T ↔ (∀ i, a i ξ = b i ξ) ∧ ∀ j, m j ξ ∈ T j := Iff.rfl


/-! ### 5. Point values, nodes of the normalization, matching in the same fibre -/

section Nodes

variable {Surf A ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `v` is the **value at the point `z` of the section `s` in the frame of the chart `a`**: `z`
lies in the chart `a` and the local expression `s a` has a representative `F` which is continuous
on an open neighbourhood `V` of the coordinate of `z` inside the chart, with `F (chart a z) = v`.
Because two continuous functions which agree almost everywhere on an open set agree everywhere
on it, `v` is unique (a statement not used here).  This is the "continuous representative" of
Pardon B.4 (p. 142): a `W^{k,p}` section with `(k - 0) p > 2` has a continuous representative. -/
def IsPointValue (S : ChartSystem Surf A) (s : SectionFamily A ι) (a : A) (z : Surf)
    (v : ι → ℝ) : Prop :=
  z ∈ (S.chart a).source ∧
    ∃ (F : PlaneCoord → ι → ℝ) (V : Set PlaneCoord), IsOpen V ∧ S.chart a z ∈ V ∧
      V ⊆ (S.chart a).target ∧ ContinuousOn F V ∧ s a =ᵐ[volume.restrict V] F ∧
      F (S.chart a z) = v

/-- `ev` is the **point evaluation** at `z` (in the frame of the chart `a`) on a linear model `W`
of the sections, whose elements are realised as families of local expressions by `sec`: the
value of `ev` at `w` is the value of `sec w` at `z`.  Existence of such a linear map on a Sobolev
model of order `(k, p)` with `evaluationOrder k 0 p` is a statement to be proved; this is only
the specification which pins the map down. -/
def IsPointEvaluation {W : Type*} [AddCommGroup W] [Module ℝ W] (S : ChartSystem Surf A)
    (sec : W → SectionFamily A ι) (a : A) (z : Surf) (ev : W →ₗ[ℝ] (ι → ℝ)) : Prop :=
  ∀ w, IsPointValue S (sec w) a z (ev w)

/-- A **node of the normalization**: the two points `plus`, `minus` of the normalization `C̃`
(with charts containing them) which the normalization map `C̃ → C` identifies to a node `n`.
Both fibres `E_plus`, `E_minus` of `u^*TX` over `C̃` are the same space `T_{u(n)} X`, because
`u(plus) = u(minus) = u(n)`; `glue` is the identification of the frame of `plusChart` with the
frame of `minusChart` through this common fibre (the identity if the same frame, e.g. parallel
transport from `u(n)`, is used on both sides; in general an invertible matrix). -/
structure NodePair (S : ChartSystem Surf A) (ι : Type*) [Fintype ι] [DecidableEq ι] where
  plus : Surf
  minus : Surf
  plusChart : A
  minusChart : A
  mem_plus : plus ∈ (S.chart plusChart).source
  mem_minus : minus ∈ (S.chart minusChart).source
  ne : plus ≠ minus
  glue : Matrix ι ι ℝ
  isUnit_glue : IsUnit glue

/-- A **marked point** of the surface together with a chart containing it: a point
`p_{n+i}` at which `u(p_{n+i}) ∈ D` is imposed, or a point `p'_i` with `u(p'_i) ∈ H`. -/
structure MarkedPoint (S : ChartSystem Surf A) where
  pt : Surf
  chart : A
  mem : pt ∈ (S.chart chart).source

/-- **Matching at a node, in the same fibre.**  A section `s` of `u^*TX` over the nodal curve is a
section over the normalization `C̃` whose *continuous representatives* take, at the two points
over the node, values that are identified in the common fibre `T_{u(n)} X`:
`value(minus) = glue · value(plus)`.  This is the description of `W^{k,2}(C_α, u_α^* TX)` in
Pardon B.4 (p. 142): "`W^{k,2}` sections over `C̃_α` which coincide on each pair of points
identified in `C̃_α → C_α`".  Nothing is imposed on the derivatives. -/
def SatisfiesNodeMatching (S : ChartSystem Surf A) (s : SectionFamily A ι)
    (n : NodePair S ι) : Prop :=
  ∃ v : ι → ℝ, IsPointValue S s n.plusChart n.plus v ∧
    IsPointValue S s n.minusChart n.minus (Matrix.mulVec n.glue v)

/-- The tangent condition at a marked point: the value of `s` at the point lies in the
subspace `T` of the fibre. -/
def SatisfiesTangentCondition (S : ChartSystem Surf A) (s : SectionFamily A ι)
    (q : MarkedPoint S) (T : Submodule ℝ (ι → ℝ)) : Prop :=
  ∃ v : ι → ℝ, IsPointValue S s q.chart q.pt v ∧ v ∈ T

variable {W I J : Type*} [AddCommGroup W] [Module ℝ W]

/-- The first family of matching maps of the nodes: the value at the `plus` point, taken
in the frame of the `minus` point through the common fibre. -/
def nodeLeft (n : I → NodePair S ι) (evP : I → W →ₗ[ℝ] (ι → ℝ)) : I → W →ₗ[ℝ] (ι → ℝ) :=
  fun i => (Matrix.mulVecLin (n i).glue) ∘ₗ evP i

/-- The **matched sections of a nodal curve**: matching at all nodes `n i` (maps
`nodeLeft n evP` and `evM`) and the tangent conditions at the marked points `q j` with spaces
`T j`.  `evP i`, `evM i`, `evQ j` are the point evaluations at the points over the nodes and at the
marked points. -/
def nodalMatchedSections (n : I → NodePair S ι) (evP evM : I → W →ₗ[ℝ] (ι → ℝ))
    (evQ : J → W →ₗ[ℝ] (ι → ℝ)) (T : J → Submodule ℝ (ι → ℝ)) : Submodule ℝ W :=
  matchedSections (nodeLeft n evP) evM evQ T

/-- **Statement** (to be proved, using the uniqueness of continuous representatives): if `evP`,
`evM`, `evQ` are the point evaluations at the points over the nodes and at the marked points on
the model `W` with realisation `sec`, then `nodalMatchedSections` is exactly the set of sections
which satisfy the node matching and the tangent conditions of the geometric definition. -/
def NodalMatchedSectionsAreGeometric (S : ChartSystem Surf A) (sec : W → SectionFamily A ι)
    (n : I → NodePair S ι) (q : J → MarkedPoint S) (evP evM : I → W →ₗ[ℝ] (ι → ℝ))
    (evQ : J → W →ₗ[ℝ] (ι → ℝ)) (T : J → Submodule ℝ (ι → ℝ)) : Prop :=
  (∀ i, IsPointEvaluation S sec (n i).plusChart (n i).plus (evP i)) →
  (∀ i, IsPointEvaluation S sec (n i).minusChart (n i).minus (evM i)) →
  (∀ j, IsPointEvaluation S sec (q j).chart (q j).pt (evQ j)) →
    ∀ ξ : W, ξ ∈ nodalMatchedSections n evP evM evQ T ↔
      (∀ i, SatisfiesNodeMatching S (sec ξ) (n i)) ∧
        ∀ j, SatisfiesTangentCondition S (sec ξ) (q j) (T j)

/-- The fibre of the Banach bundle `ℰ` over a base point (Pardon B.1 (B.1.6), p. 137):
`W^{k-1,p}(C̃, Ω^{0,1} ⊗ u^*TX) ⊕ E / E'`.  The first summand is a space of sections over the
**normalization** `C̃`, in the bundle `F` of (0,1)-forms with values in `u^*TX`; no point values
are involved and **no matching is imposed** on the right-hand side, even at the nodes.  The order
is `k - 1` (natural subtraction; `IsStandingOrder k` makes it a genuine decrease). -/
def fibreModel {κ : Type*} [Fintype κ] [DecidableEq κ] (S : ChartSystem Surf A)
    (F : BundleCocycle S κ) (k : ℕ) (p : ℝ≥0∞) (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] (E' : Submodule ℝ E) : Set (SectionFamily A κ × (E ⧸ E')) :=
  {x | x.1 ∈ sobolevSections S F (k - 1) p}

/-- The norm of the fibre `W^{k-1,p} ⊕ E/E'`: the sum of the norms (Pardon B.5, p. 144,
`‖a ⊕ b‖ := ‖a‖ + ‖b‖`). -/
def fibreModelNorm {κ : Type*} [Fintype κ] [DecidableEq κ] [Fintype A] (S : ChartSystem Surf A)
    (k : ℕ) (p : ℝ≥0∞) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (E' : Submodule ℝ E) (x : SectionFamily A κ × (E ⧸ E')) : ℝ :=
  sobolevNorm S (k - 1) p x.1 + ‖x.2‖

/-- A map `u` into a coordinate patch of the target, given by its local expressions in all charts,
is **one map**: the local expressions agree almost everywhere on the overlaps of the charts. -/
def IsMapFamily (S : ChartSystem Surf A) (u : SectionFamily A ι) : Prop :=
  ∀ a b, ∀ᵐ y ∂(volume.restrict ((S.chart a).symm.trans (S.chart b)).source),
    u b (S.chart b ((S.chart a).symm y)) = u a y

/-- `u ∈ W^{k,p}(C̃, X)` for maps into a coordinate patch of `X` (Pardon B.1, p. 137): one map
whose local expressions lie in `W^{k,p}` of every core. -/
def IsSobolevMapFamily (S : ChartSystem Surf A) (k : ℕ) (p : ℝ≥0∞) (u : SectionFamily A ι) :
    Prop :=
  IsMapFamily S u ∧ ∀ a, IsChartSobolevVec (S.core a) k p (u a)

/-- The base space of the Banach manifold `𝔅` of Pardon (B.1.6), without the factor `E`: maps
`u ∈ W^{k,p}(C̃, X)` with `u(p_j) ∈ D_j°` at the marked points `q j`; the open parts `D_j°` are
the sets `D j`.  The condition `u(p_j) ∈ D_j` is a condition on the value of the continuous
representative of `u` at `p_j`. -/
def sobolevMapsThrough (S : ChartSystem Surf A) (k : ℕ) (p : ℝ≥0∞) {J : Type*}
    (q : J → MarkedPoint S) (D : J → Set (ι → ℝ)) : Set (SectionFamily A ι) :=
  {u | IsSobolevMapFamily S k p u ∧
    ∀ j, ∃ v : ι → ℝ, IsPointValue S u (q j).chart (q j).pt v ∧ v ∈ D j}

end Nodes

/-! ### 6. The true tangent space of the constraint submanifold -/

section Tangent

variable {ι : Type*} [Fintype ι]

/-- `D ⊆ ℝ^ι` is, near `x`, an **embedded submanifold of class `C^r`** (`r ≥ 1`) of codimension
`κ`: the zero set of a `C^r` submersion `g : N → ℝ^κ` on an open neighbourhood `N` of `x`.
The submanifolds `D_i`, `D`, `H` of Pardon are of this form in a coordinate patch (of
codimension two for `D_i` in `X`). -/
def IsEmbeddedSubmanifoldAt (r : ℕ) (κ : Type*) [Fintype κ] (D : Set (ι → ℝ))
    (x : ι → ℝ) : Prop :=
  1 ≤ r ∧ ∃ (N : Set (ι → ℝ)) (g : (ι → ℝ) → κ → ℝ), IsOpen N ∧ x ∈ N ∧
    ContDiffOn ℝ r g N ∧ (∀ y ∈ N, y ∈ D ↔ g y = 0) ∧
      ∀ y ∈ N, Function.Surjective (fderiv ℝ g y)

/-- The **true tangent space** `T_x D` of the constraint set `D` at the point `x`: the linear
span of the tangent cone of `D` at `x` (Mathlib `tangentConeAt`, the set of limits of
`c_n (y_n - x)` with `y_n ∈ D`, `y_n → x`, `|c_n| → ∞`).  It is intrinsic to the set `D`, and is
not an arbitrary subspace given as data; for an embedded submanifold it is the kernel of the
differential of any defining submersion (`TrueTangentSpaceIsKernel`). -/
def trueTangentSpace (D : Set (ι → ℝ)) (x : ι → ℝ) : Submodule ℝ (ι → ℝ) :=
  Submodule.span ℝ (tangentConeAt ℝ D x)

/-- **Statement** (to be proved): at a point of `D` which is a zero of a `C^r` submersion `g`
(`r ≥ 1`) with `D = {g = 0}` near the point, the tangent cone is a linear subspace and equals the
kernel of `dg`, so `trueTangentSpace D x = ker (dg x)`. -/
def TrueTangentSpaceIsKernel (r : ℕ) (κ : Type*) [Fintype κ] (D : Set (ι → ℝ))
    (x : ι → ℝ) : Prop :=
  1 ≤ r → x ∈ D → ∀ (N : Set (ι → ℝ)) (g : (ι → ℝ) → κ → ℝ), IsOpen N → x ∈ N →
    ContDiffOn ℝ r g N → (∀ y ∈ N, y ∈ D ↔ g y = 0) →
    (∀ y ∈ N, Function.Surjective (fderiv ℝ g y)) →
      tangentConeAt ℝ D x = (trueTangentSpace D x : Set (ι → ℝ)) ∧
        (trueTangentSpace D x : Set (ι → ℝ)) =
          (LinearMap.ker ((fderiv ℝ g x : (ι → ℝ) →L[ℝ] (κ → ℝ)) :
            (ι → ℝ) →ₗ[ℝ] (κ → ℝ)) : Set (ι → ℝ))

/-- The subspace `T_{u(p)} D` of the fibre at a marked point, in the frame of the chart: the
true tangent space of `D` at the coordinate value `x = u(p)` of the map, transported to the
frame of the fibre by the matrix `Φ` from coordinates to the frame (the identity if the
frame is the coordinate frame of the patch).  This is the subspace in the tangent conditions
`ξ(p_j) ∈ T_{u(p_j)} D_j` (subscripts `D` and `D, H` in Pardon B.1 and C.1.6). -/
def tangentSubspaceAt (D : Set (ι → ℝ)) (x : ι → ℝ) [DecidableEq ι] (Φ : Matrix ι ι ℝ) :
    Submodule ℝ (ι → ℝ) :=
  (trueTangentSpace D x).map (Matrix.mulVecLin Φ)

end Tangent

/-! ### 7. Exponential charts, parallel translation and totally geodesic constraints -/

/-- The **exponential map and parallel transport** of the target in a coordinate patch `ℝ^ι`
(Pardon B.5 (B.5.4), C.3, p. 171): the tangent space at a point is `ℝ^ι` in coordinates, `exp x ξ`
is the point reached from `x` along the geodesic with initial velocity `ξ`, `log` its local
inverse, and `pt x y` the parallel transport from `x` to `y` along the shortest geodesic.  Only the
properties used for the chart `ξ ↦ exp_u ξ` and for the translation `PT_{exp_u ξ → u}` are recorded:
`exp x 0 = x`, `d exp_x (0) = id`, `log` is the inverse of `exp` near the zero section, `exp`,
`log`, `pt` are of class `C^regularity` on open sets, `pt x x = id`.  That `exp` is the exponential
map of a *metric* is not part of the data (it is data of the target `X`, GW01). -/
structure ExpTransportData (ι : Type*) [Fintype ι] [DecidableEq ι] where
  expDom : Set ((ι → ℝ) × (ι → ℝ))
  logDom : Set ((ι → ℝ) × (ι → ℝ))
  exp : (ι → ℝ) → (ι → ℝ) → (ι → ℝ)
  log : (ι → ℝ) → (ι → ℝ) → (ι → ℝ)
  pt : (ι → ℝ) → (ι → ℝ) → Matrix ι ι ℝ
  regularity : ℕ
  isOpen_expDom : IsOpen expDom
  isOpen_logDom : IsOpen logDom
  zero_mem : ∀ x, (x, (0 : ι → ℝ)) ∈ expDom
  self_mem : ∀ x, (x, x) ∈ logDom
  exp_zero : ∀ x, exp x 0 = x
  hasFDerivAt_exp : ∀ x, HasFDerivAt (exp x) (ContinuousLinearMap.id ℝ (ι → ℝ)) 0
  log_exp : ∀ x ξ, (x, ξ) ∈ expDom → log x (exp x ξ) = ξ
  exp_log : ∀ x y, (x, y) ∈ logDom → (x, log x y) ∈ expDom ∧ exp x (log x y) = y
  pt_self : ∀ x, pt x x = 1
  contDiffOn_exp : ContDiffOn ℝ regularity
    (fun q : (ι → ℝ) × (ι → ℝ) => exp q.1 q.2) expDom
  contDiffOn_log : ContDiffOn ℝ regularity
    (fun q : (ι → ℝ) × (ι → ℝ) => log q.1 q.2) logDom
  contDiffOn_pt : ContDiffOn ℝ regularity
    (fun q : (ι → ℝ) × (ι → ℝ) => fun i j => pt q.1 q.2 i j) logDom

section Exp

variable {Surf A ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The **exponential chart** of the Banach manifold of maps at `u`: the section `ξ` of `u^*TX`
(in coordinates) corresponds to the map `exp_u ξ`, `(exp_u ξ)_a (y) = exp_{u_a(y)} ξ_a(y)`
(Pardon B.1, B.5.4, C.5.1).  The map `u` and `ξ` are given by local expressions. -/
def expChart (E : ExpTransportData ι) (u ξ : SectionFamily A ι) : SectionFamily A ι :=
  fun a y => E.exp (u a y) (ξ a y)

/-- The **translation** `PT_{exp_u ξ → u}` of a section `η` of `(exp_u ξ)^* TX` to a section of
`u^*TX`, pointwise in the coordinates of every chart (Pardon (B.5.4), (C.5.1)). -/
def ptToBase (E : ExpTransportData ι) (u ξ η : SectionFamily A ι) : SectionFamily A ι :=
  fun a y => Matrix.mulVec (E.pt (E.exp (u a y) (ξ a y)) (u a y)) (η a y)

/-- The submanifold `D` is **totally geodesic** for the exponential map `E`: the geodesics with
initial velocity tangent to `D` stay in `D` (the metric of Pardon C.3, p. 171, for which `D` and
`H` are totally geodesic and `exp` preserves them). -/
def IsTotallyGeodesic (E : ExpTransportData ι) (D : Set (ι → ℝ)) : Prop :=
  ∀ x ∈ D, ∀ ξ ∈ trueTangentSpace D x, (x, ξ) ∈ E.expDom → E.exp x ξ ∈ D

end Exp

/-! ### 8. Main breaking points: the asymptotic orbit -/

section Asymptotics

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The half cylinder `ℝ × (N, ∞)` in the coordinates `(t, s) = (y 0, y 1)` (the universal cover
in `t` of the positive main end `S¹ × (N, ∞)`). -/
def endStrip (N : ℝ) : Set PlaneCoord := {y | N < y 1}

/-- One period `[0, 1) × [N, ∞)` of the main end `S¹ × [N, ∞)`, on which the weighted integrals
are taken. -/
def endPeriod (N : ℝ) : Set PlaneCoord := {y | 0 ≤ y 0 ∧ y 0 < 1 ∧ N ≤ y 1}

/-- **The asymptotic orbit condition at a main end** (Pardon C.1.6, (C.1.8), p. 169).  On the main
end with coordinates `(t, s)` (`t` periodic of period one, `s ≥ N`) the map `u` is asymptotic to
the **fixed** periodic orbit `γ` and decays exponentially with the weight `δ`: all weak
derivatives of order `≤ k` of `exp_{γ(t)}^{-1} u(t, s)` exist and
`∫_{S¹ × [N,∞)} ∑_{j ≤ k} |D^j exp_{γ(t)}^{-1} u(t,s)|² e^{2 s δ} dt ds < ∞`.
The orbit `γ` is **data** of the main end: the two sides of a main breaking point are not
identified by matching two free end values, they are both asymptotic to `γ` (the identification
of the ends is the business of gluing, later cards). -/
def IsAsymptoticToOrbit (E : ExpTransportData ι) (γ : ℝ → ι → ℝ) (δ : ℝ) (k : ℕ) (N : ℝ)
    (u : PlaneCoord → ι → ℝ) : Prop :=
  (∀ t, γ (t + 1) = γ t) ∧
    ∀ i : ι, ∃ G : ℕ × ℕ → PlaneCoord → ℝ,
      (∀ ab ∈ chartMultiIndices k,
        chartWeakDerivMulti (endStrip N) ab (fun y => E.log (γ (y 0)) (u y) i) (G ab)) ∧
      ∫⁻ y in endPeriod N, (∑ ab ∈ chartMultiIndices k, (‖G ab y‖₊ : ℝ≥0∞) ^ 2) *
        ENNReal.ofReal (Real.exp (2 * δ * y 1)) < ⊤

end Asymptotics

/-! ### 9. Transverse moving intersection points and local Banach bundle sections -/

section BanachSections

variable {W Z : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The **moving transverse intersection point** of Pardon (B.1.7), (C.1.10): near the base point
`w₀` of the Banach chart `W` (a section `ξ` of `u₀^*TX`, together with `e`), the map `uOf w`
(`= exp_{u₀} ξ` in a chart of the surface) meets the submanifold `D` transversally at the point
`x w` of the surface, `x` is continuous, `x w₀ = x₀` is the given intersection point, and
`uOf w (x w) ∈ D`.  *Transversality* is `T_x C + T_{u(x)} D = T_{u(x)} X` (the surjectivity of
`du ⊕ id` of Pardon p. 137), with `T_{u(x)} D` the true tangent space.

This is a property of a given `x`; uniqueness and the differentiability class are separate
definitions: `IsMovingIntersectionUnique`, `IsDifferentiableUnderEvaluationOrder`. -/
def IsMovingIntersection {ι : Type*} [Fintype ι] (uOf : W → PlaneCoord → ι → ℝ)
    (D : Set (ι → ℝ)) (x : W → PlaneCoord) (w₀ : W) (x₀ : PlaneCoord) (Ω : Set W) : Prop :=
  IsOpen Ω ∧ w₀ ∈ Ω ∧ x w₀ = x₀ ∧ ContinuousOn x Ω ∧ (∀ w ∈ Ω, uOf w (x w) ∈ D) ∧
    ∀ w ∈ Ω, DifferentiableAt ℝ (uOf w) (x w) ∧
      LinearMap.range ((fderiv ℝ (uOf w) (x w) : PlaneCoord →L[ℝ] (ι → ℝ)) :
          PlaneCoord →ₗ[ℝ] (ι → ℝ)) ⊔ trueTangentSpace D (uOf w (x w)) = ⊤

/-- **Uniqueness** of the moving intersection point (Pardon (B.1.7): "unique continuous
functions defined in a neighbourhood of `(u₀, e₀)` which coincide with `xᵢ⁰` at `(u₀, e₀)`"):
every function `x'` which is continuous at `w₀`, has the same value at `w₀` and meets `D` near
`w₀` agrees with `x` near `w₀`.  A statement about the germ, to be proved for the actual maps. -/
def IsMovingIntersectionUnique {ι : Type*} [Fintype ι] (uOf : W → PlaneCoord → ι → ℝ)
    (D : Set (ι → ℝ)) (x : W → PlaneCoord) (w₀ : W) : Prop :=
  ∀ x' : W → PlaneCoord, ContinuousAt x' w₀ → x' w₀ = x w₀ →
    (∀ᶠ w in nhds w₀, uOf w (x' w) ∈ D) → ∀ᶠ w in nhds w₀, x' w = x w

/-- A **local Banach bundle section** in a local trivialization (Pardon B.1 (B.1.8), C.1.6): on an
open set `dom` of the Banach space `W` (the model of the Banach manifold, e.g.
`W^{k,p}(C̃, u₀^*TX)_D × E`), a map `toFun` into the Banach space `Z` (the model of the fibre,
`W^{k-1,p}(C̃, Ω^{0,1} ⊗ u₀^*TX) ⊕ E/E'`, `fibreModel`), of class `C^regularity`
(the paper has regularity `k - 2`, from the dependence of the intersection points on `u`), with a
distinguished base point. -/
structure LocalBanachSection (W Z : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z] where
  dom : Set W
  isOpen_dom : IsOpen dom
  base : W
  base_mem : base ∈ dom
  toFun : W → Z
  regularity : ℕ
  contDiffOn : ContDiffOn ℝ regularity toFun dom

/-- The section is **transverse to the zero section** at the base point (the regularity of
Pardon B.1 (after (B.1.8)) and C.1.6): `σ(base) = 0` and the vertical differential at `base`
is onto.  This is the condition `(s₀, u₀, {xᵢ⁰}, e₀) ∈ M̄(X)^reg`. -/
def LocalBanachSection.IsRegularAt [CompleteSpace W] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [CompleteSpace Z] (σ : LocalBanachSection W Z) : Prop :=
  1 ≤ σ.regularity ∧ σ.toFun σ.base = 0 ∧
    Function.Surjective (fderiv ℝ σ.toFun σ.base)

/-- A continuous linear operator between Banach spaces is **Fredholm**: finite dimensional kernel,
closed range of finite codimension. -/
def IsFredholmOperator [NormedAddCommGroup Z] [NormedSpace ℝ Z] (L : W →L[ℝ] Z) : Prop :=
  FiniteDimensional ℝ (LinearMap.ker (L : W →ₗ[ℝ] Z)) ∧
    IsClosed (LinearMap.range (L : W →ₗ[ℝ] Z) : Set Z) ∧
      FiniteDimensional ℝ (Z ⧸ LinearMap.range (L : W →ₗ[ℝ] Z))

/-- The section is **Fredholm** at the base point: its vertical differential is a Fredholm
operator (Pardon C.1.6: "by results of Lockhart–McOwen this section is Fredholm for
`δ > 0`"; this is a statement to be proved for the actual sections). -/
def LocalBanachSection.IsFredholmAt [CompleteSpace W] [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] [CompleteSpace Z] (σ : LocalBanachSection W Z) : Prop :=
  IsFredholmOperator (fderiv ℝ σ.toFun σ.base)

end BanachSections

end ImplicitAtlas.Full.EL
end
