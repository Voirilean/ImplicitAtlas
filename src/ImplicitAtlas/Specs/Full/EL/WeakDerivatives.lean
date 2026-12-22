import Mathlib

/-!
# Weak derivatives and local Sobolev coefficients in two-dimensional charts

Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
pseudo-holomorphic curves* (arXiv:1309.2370v6): Appendix B.1 (pp. 137–138: the spaces
`W^{k,p}`, the condition `(k - ℓ) p > 2` for `W^{k,p} ↪ C^ℓ`), B.4 (pp. 142–143: the
`W^{k,2}` norms in cylindrical coordinates) and C.1.6 (pp. 169–170: maps "locally of class
`W^{k,2}`").  The normalized curve `C̃` and the cylinders `[0,∞) × S¹` are two-dimensional
manifolds; every statement about their Sobolev spaces is made in a local coordinate chart, that
is, on a subset `U` of the coordinate plane `PlaneCoord`.

## Contents

* `PlaneCoord`, `planeDir`: the coordinate plane with its Euclidean structure and coordinate
  directions (`∂_s, ∂_t` on a cylinder, `∂_x, ∂_y` on a holomorphic chart).
* `IsChartTestFunction`, `chartWeakDeriv`: the integration by parts definition of the weak
  derivative of a locally integrable real function; the test functions are smooth, compactly
  supported, and their **closed** support (`tsupport`) lies in the domain `U`.  The domain is an
  arbitrary set here; all uses in Pardon take `U` open.
* `chartWeakDerivVec`: the componentwise version for vector valued functions.
* `chartWeakDerivWord`, `chartWeakDerivMulti`: iterated weak derivatives, defined by iterating the
  one step relation along a word of directions, and the base case "equal almost everywhere on `U`".
* `HasChartWeakJet`, `IsChartSobolev`, `chartSobolevNormPow`, `chartSobolevENorm`,
  `chartSobolevNorm`: `W^{k,p}(U)`, `1 < p < ∞`, and its chart norm
  `(∑_{a + b ≤ k} ‖∂_0^a ∂_1^b f‖_{L^p(U)}^p)^{1/p}`.
* `ChartSobolevClasses`: the same space as a set of almost everywhere equivalence classes
  (`AEEqFun`).
* `IsChartSobolevLoc`: `W^{k,p}_loc(U)`, membership of the restriction to every open `V` with
  compact closure inside `U`; the local norms are `chartSobolevNorm V k p`.
* `ChartSobolevPointwiseCondition`: the numerical condition `(k - ℓ) p > 2` of B.1.
* `HasChartContinuousRepresentative`, `HasChartCkRepresentative`, `IsChartClassicallySmooth`:
  the three notions which must not be confused: existence of weak derivatives (a property of an
  almost everywhere class), existence of a continuous or `C^ℓ` representative, and classical
  smoothness of an honest function.

Nothing here is a Sobolev embedding or elliptic regularity statement.  Those are theorems about
the notions above, to be proved in later cards; no definition below depends on them.
-/

noncomputable section
namespace ImplicitAtlas.Full.EL

open MeasureTheory
open scoped ENNReal

/-! ### The coordinate plane and weak derivatives -/

/-- The two-dimensional coordinate plane with its Euclidean norm and Lebesgue measure `volume`.
Charts of the normalized curve and the cylindrical coordinates `(s, t)` of Pardon's gluing
analysis are open subsets of it. -/
abbrev PlaneCoord : Type := EuclideanSpace ℝ (Fin 2)

/-- The `i`-th coordinate direction `∂_i` of `PlaneCoord`. -/
def planeDir (i : Fin 2) : PlaneCoord := EuclideanSpace.single i 1

/-- Test functions for the domain `U`: smooth, with compact support whose closure `tsupport φ`
is contained in `U`. -/
def IsChartTestFunction (U : Set PlaneCoord) (φ : PlaneCoord → ℝ) : Prop :=
  (∀ m : ℕ, ContDiff ℝ m φ) ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U

/-- `g` is the weak derivative of `f` in the direction `v` on `U`: both are (real valued)
locally integrable on `U` and `∫_U f ∂_v φ = - ∫_U g φ` for every test function `φ`. -/
def chartWeakDeriv (U : Set PlaneCoord) (v : PlaneCoord) (f g : PlaneCoord → ℝ) : Prop :=
  LocallyIntegrableOn f U volume ∧ LocallyIntegrableOn g U volume ∧
    ∀ φ : PlaneCoord → ℝ, IsChartTestFunction U φ →
      (∫ x in U, f x * (fderiv ℝ φ x) v) = -(∫ x in U, g x * φ x)

/-- Componentwise weak derivative of a function with values in a finite real coordinate
family `ι → ℝ` (the trivialized fibre of a bundle): every real component is weakly
differentiable. -/
def chartWeakDerivVec {ι : Type*} (U : Set PlaneCoord) (v : PlaneCoord)
    (f g : PlaneCoord → ι → ℝ) : Prop :=
  ∀ i : ι, chartWeakDeriv U v (fun x => f x i) (fun x => g x i)

/-! ### Iterated weak derivatives -/

/-- `g` is the iterated weak derivative of `f` on `U` along the word `w` of directions: the
word `[v₁, …, vₙ]` stands for `∂_{v₁} ⋯ ∂_{vₙ} f`, so the last letter acts first.  The empty
word means `g = f` almost everywhere on `U`. -/
def chartWeakDerivWord (U : Set PlaneCoord) :
    List PlaneCoord → (PlaneCoord → ℝ) → (PlaneCoord → ℝ) → Prop
  | [], f, g => f =ᵐ[volume.restrict U] g
  | v :: w, f, g => ∃ h : PlaneCoord → ℝ, chartWeakDerivWord U w f h ∧ chartWeakDeriv U v h g

/-- Multi-indices `(a, b)` of order `a + b ≤ k`, standing for `∂_0^a ∂_1^b`. -/
def chartMultiIndices (k : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter fun ab => ab.1 + ab.2 ≤ k

/-- The word of directions of the multi-index `(a, b)`: `a` letters `∂_0` and `b` letters `∂_1`. -/
def chartDirectionWord (ab : ℕ × ℕ) : List PlaneCoord :=
  List.replicate ab.1 (planeDir 0) ++ List.replicate ab.2 (planeDir 1)

/-- `g` is the weak derivative `∂_0^a ∂_1^b f` on `U` for the multi-index `ab = (a, b)`. -/
def chartWeakDerivMulti (U : Set PlaneCoord) (ab : ℕ × ℕ) (f g : PlaneCoord → ℝ) : Prop :=
  chartWeakDerivWord U (chartDirectionWord ab) f g

/-! ### The spaces `W^{k,p}` and their chart norms -/

/-- The exponent range `1 < p < ∞` of Pardon B.1. -/
def IsSobolevExponent (p : ℝ≥0∞) : Prop := 1 < p ∧ p < ∞

/-- `G` is a *jet of weak derivatives* of `f` up to order `k` with values in `L^p(U)`: for every
multi-index of order at most `k`, `G ab` is the corresponding iterated weak derivative of `f`
on `U` and is `p`-integrable over `U`.  The jet is determined only up to almost everywhere
equality. -/
def HasChartWeakJet (U : Set PlaneCoord) (k : ℕ) (p : ℝ≥0∞) (f : PlaneCoord → ℝ)
    (G : ℕ × ℕ → PlaneCoord → ℝ) : Prop :=
  ∀ ab ∈ chartMultiIndices k,
    chartWeakDerivMulti U ab f (G ab) ∧ Memℒp (G ab) p (volume.restrict U)

/-- `f ∈ W^{k,p}(U)` as a property of the function `f`: all weak derivatives of order at most
`k` exist and lie in `L^p(U)`. -/
def IsChartSobolev (U : Set PlaneCoord) (k : ℕ) (p : ℝ≥0∞) (f : PlaneCoord → ℝ) : Prop :=
  ∃ G : ℕ × ℕ → PlaneCoord → ℝ, HasChartWeakJet U k p f G

/-- The `p`-th power of the sum of the `L^p(U)` norms (to the power `p`) of a jet, with the
exponent `p.toReal`. -/
def chartJetNormPow (U : Set PlaneCoord) (k : ℕ) (p : ℝ≥0∞) (G : ℕ × ℕ → PlaneCoord → ℝ) :
    ℝ≥0∞ :=
  ∑ ab ∈ chartMultiIndices k, ∫⁻ x in U, (‖G ab x‖₊ : ℝ≥0∞) ^ p.toReal

/-- The `p`-th power of the chart norm of `f`: the infimum of `chartJetNormPow` over all jets of
weak derivatives of `f`.  It is `⊤` exactly when `f` has no jet in `L^p`, and every jet gives the
same value because weak derivatives are unique almost everywhere (a statement to be proved, not
used in the definition). -/
def chartSobolevNormPow (U : Set PlaneCoord) (k : ℕ) (p : ℝ≥0∞) (f : PlaneCoord → ℝ) : ℝ≥0∞ :=
  ⨅ (G : ℕ × ℕ → PlaneCoord → ℝ) (_ : HasChartWeakJet U k p f G), chartJetNormPow U k p G

/-- The chart norm of `f ∈ W^{k,p}(U)`,
`(∑_{a+b ≤ k} ‖∂_0^a ∂_1^b f‖_{L^p(U)}^p)^{1/p}`, with values in `[0, ∞]`. -/
def chartSobolevENorm (U : Set PlaneCoord) (k : ℕ) (p : ℝ≥0∞) (f : PlaneCoord → ℝ) : ℝ≥0∞ :=
  chartSobolevNormPow U k p f ^ (1 / p.toReal)

/-- The real valued chart norm, meaningful on `W^{k,p}(U)` (value `0` outside it). -/
def chartSobolevNorm (U : Set PlaneCoord) (k : ℕ) (p : ℝ≥0∞) (f : PlaneCoord → ℝ) : ℝ :=
  (chartSobolevENorm U k p f).toReal

/-- `W^{k,p}(U)` as a set of almost everywhere equivalence classes of measurable functions on
`U`: the weak derivatives are taken of the chosen representative; the answer depends only on
the class because all integrals are taken over `U`. -/
def ChartSobolevClasses (U : Set PlaneCoord) (k : ℕ) (p : ℝ≥0∞) :
    Set (PlaneCoord →ₘ[volume.restrict U] ℝ) :=
  {F | IsChartSobolev U k p F}

/-- The chart norm of an equivalence class. -/
def chartSobolevClassNorm (U : Set PlaneCoord) (k : ℕ) (p : ℝ≥0∞)
    (F : PlaneCoord →ₘ[volume.restrict U] ℝ) : ℝ :=
  chartSobolevNorm U k p F

/-! ### Local versions -/

/-- `V` is relatively compact in `U`: `closure V` is compact and contained in `U`. -/
def IsChartRelCompact (V U : Set PlaneCoord) : Prop :=
  IsCompact (closure V) ∧ closure V ⊆ U

/-- `W^{k,p}_loc(U)`: the restriction of `f` to every open `V` with compact closure in `U` lies
in `W^{k,p}(V)`.  The local norms of `f` are the numbers `chartSobolevNorm V k p f`. -/
def IsChartSobolevLoc (U : Set PlaneCoord) (k : ℕ) (p : ℝ≥0∞) (f : PlaneCoord → ℝ) : Prop :=
  ∀ V : Set PlaneCoord, IsOpen V → IsChartRelCompact V U → IsChartSobolev V k p f

/-- Local weak differentiability for vector valued functions, componentwise. -/
def IsChartSobolevLocVec {ι : Type*} (U : Set PlaneCoord) (k : ℕ) (p : ℝ≥0∞)
    (f : PlaneCoord → ι → ℝ) : Prop :=
  ∀ i : ι, IsChartSobolevLoc U k p fun x => f x i

/-! ### The numerical condition, representatives and classical smoothness -/

/-- The condition `(k - ℓ) p > 2` of Pardon B.1, equivalent in dimension two to the
embedding `W^{k,p} ↪ C^ℓ`.  This is only the numerical condition: the embedding itself is not
part of the definition. -/
def ChartSobolevPointwiseCondition (k ℓ : ℕ) (p : ℝ≥0∞) : Prop :=
  2 < ((k : ℝ) - ℓ) * p.toReal

/-- `f` agrees almost everywhere on `U` with a continuous function on `U`. -/
def HasChartContinuousRepresentative (U : Set PlaneCoord) (f : PlaneCoord → ℝ) : Prop :=
  ∃ F : PlaneCoord → ℝ, ContinuousOn F U ∧ f =ᵐ[volume.restrict U] F

/-- `f` agrees almost everywhere on `U` with a function of class `C^ℓ` on `U`. -/
def HasChartCkRepresentative (U : Set PlaneCoord) (ℓ : ℕ) (f : PlaneCoord → ℝ) : Prop :=
  ∃ F : PlaneCoord → ℝ, ContDiffOn ℝ ℓ F U ∧ f =ᵐ[volume.restrict U] F

/-- The function `f` itself (not only its class) is classically smooth on `U`. -/
def IsChartClassicallySmooth (U : Set PlaneCoord) (f : PlaneCoord → ℝ) : Prop :=
  ∀ m : ℕ, ContDiffOn ℝ m f U

end ImplicitAtlas.Full.EL
end
