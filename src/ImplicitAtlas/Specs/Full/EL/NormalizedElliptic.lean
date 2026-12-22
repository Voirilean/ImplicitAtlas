import Mathlib
import ImplicitAtlas.Specs.Full.EL.SobolevBundle
import ImplicitAtlas.Specs.Full.EL.EllipticLocal
import ImplicitAtlas.Specs.Full.EL.FredholmSquare

/-!
# The compact normalization: Banach realizations and the lower row of (B.5.8)

Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
pseudo-holomorphic curves* (arXiv:1309.2370v6): Appendix B.4 (pp. 142–143), B.5 (pp. 144–146),
Lemma B.5.2, the *bottom row* of the square (B.5.7) and the diagram (B.5.8).

For a smooth complex vector bundle `V` with a smooth connection `∇` over a nodal Riemann surface
`C` with normalization `C̃`, the bottom row of (B.5.8) is

`W^{k,2}(C, V) --(∇ξ)^{0,1}--> W^{k-1,2}(C̃, Ω^{0,1}_{C̃,j} ⊗_ℂ V)`,   `k ≥ 6`.

Pardon: "`W^{k,2}(C, V)` lies inside `W^{k,2}(C̃, V)` as a closed subspace of finite codimension,
and `∇^{0,1} : W^{k,2}(C̃, V) → W^{k-1,2}(C̃, Ω^{0,1} ⊗ V)` is Fredholm by elliptic regularity on
the compact Riemann surface `C̃`."

This module makes the *input* and the *statements* of that argument explicit, in the real
coordinate frames of EL02 (`ChartSystem`, `BundleCocycle`, `BundleConnection`) and with the local
operators of EL04L (`ChartFirstOrder`).  Nothing analytic is proved here, and nothing analytic is
assumed: the existence of the Banach models, of the continuous extension of `∇^{0,1}`, elliptic
regularity on the compact surface, the closed finite codimension of the nodal matching subspace and
the Fredholm property are all recorded as `Prop`s (`CompactNormalizationAnalysis`) to be proved.

## Contents

1. `restrictedOperator`: restriction of a bounded operator to a subspace.
2. Atlas conditions on the normalization: open overlaps, smooth and holomorphic chart changes,
   separation (Hausdorff), the finite atlas of relatively compact cores (compactness, no boundary).
3. The bundle data: complex structure on the fibres, smooth connection, the cocycle of
   `Ω^{0,1} ⊗_ℂ V` and its compatibility with the `(0,1)` projection
   (`IsZeroOneCocycle`), the local operator `∇^{0,1}` in each chart
   (`CompactNormalizedBundle.localOperator`) and the statement that the local expressions are
   compatible (`LocalOperatorsCompatible`).
4. Banach realizations of the Sobolev section spaces, exactly up to representatives
   (`SobolevRealization`) and the actual action of an operator by weak derivatives
   (`ActsAsOperator`).
5. The statements to be proved and their conjunction `CompactNormalizationAnalysis`.
-/

noncomputable section
namespace ImplicitAtlas.Full.EL

open MeasureTheory
open scoped ENNReal

/-! ### 1. Restriction of an operator -/

section Restriction

variable {W Y : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The restriction `D|_L : L → Y` of a bounded operator `D : W → Y` to a linear subspace `L`
(with the induced norm).  In (B.5.8) `W = W^{k,2}(C̃, V)` and `L = W^{k,2}(C, V)` is the subspace of
sections which take identified values at the two points over every node. -/
def restrictedOperator (D : W →L[ℝ] Y) (L : Submodule ℝ W) : L →L[ℝ] Y :=
  D.comp L.subtypeL

@[simp] theorem restrictedOperator_apply (D : W →L[ℝ] Y) (L : Submodule ℝ W) (x : L) :
    restrictedOperator D L x = D x.val := rfl

theorem restrictedOperator_ker (D : W →L[ℝ] Y) (L : Submodule ℝ W) (x : L) :
    x ∈ LinearMap.ker (restrictedOperator D L).toLinearMap ↔ D x.val = 0 := by
  simp [LinearMap.mem_ker]

end Restriction


/-! ### 2. Atlas conditions on the normalization -/

section Atlas

variable {Surf A : Type*}

/-- The overlap `φ_ab`-domain: the coordinates `y` in the chart `a` whose point lies in the chart `b`,
i.e. the source of `chart b ∘ (chart a)⁻¹`. -/
def ChartSystem.overlap (S : ChartSystem Surf A) (a b : A) : Set PlaneCoord :=
  ((S.chart a).symm.trans (S.chart b)).source

/-- The chart change `φ_ab = chart b ∘ (chart a)⁻¹`. -/
def ChartSystem.change (S : ChartSystem Surf A) (a b : A) : PlaneCoord → PlaneCoord :=
  fun y => S.chart b ((S.chart a).symm y)

/-- The chart changes are of class `C^m` for every `m` (smooth structure on the surface). -/
def ChartSystem.IsSmoothAtlas (S : ChartSystem Surf A) : Prop :=
  ∀ (m : ℕ) (a b : A), ContDiffOn ℝ m (S.change a b) (S.overlap a b)

/-- The overlaps of the charts are open (the charts define a topology on the surface). -/
def ChartSystem.HasOpenOverlaps (S : ChartSystem Surf A) : Prop :=
  ∀ a b : A, IsOpen (S.overlap a b)

/-- The charts are **holomorphic coordinates**: the derivative of every chart change is complex
linear for the standard complex structure `∂₀ ↦ ∂₁`, `∂₁ ↦ -∂₀` of the coordinate plane (the
Cauchy–Riemann equations).  In such a chart the complex structure `j` of the surface is
`j ∂₀ = ∂₁`. -/
def ChartSystem.IsHolomorphicAtlas (S : ChartSystem Surf A) : Prop :=
  ∀ a b : A, ∀ y ∈ S.overlap a b,
    (fderiv ℝ (S.change a b) y (planeDir 1)) 0 = -(fderiv ℝ (S.change a b) y (planeDir 0)) 1 ∧
    (fderiv ℝ (S.change a b) y (planeDir 1)) 1 = (fderiv ℝ (S.change a b) y (planeDir 0)) 0

/-- **Hausdorff separation** of the surface obtained by gluing the charts: the set of pairs of
coordinates `(y, y')` in the targets of the charts `a`, `b` which are the coordinates of one and the
same point is closed.  (For a surface covered by finitely many charts this is exactly the
condition that makes it a Hausdorff space.) -/
def ChartSystem.IsSeparatedAtlas (S : ChartSystem Surf A) : Prop :=
  ∀ a b : A, IsClosed
    {p : (S.chart a).target × (S.chart b).target | (S.chart a).symm p.1 = (S.chart b).symm p.2}

/-- The matrix entries of the transition functions are of class `C^m` for every `m`. -/
def BundleCocycle.IsSmooth {S : ChartSystem Surf A} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : BundleCocycle S ι) : Prop :=
  ∀ (m : ℕ) (a b : A), ContDiffOn ℝ m
    (fun y => fun i j => T.trans a b ((S.chart a).symm y) i j) (S.overlap a b)

/-- The connection coefficients are of class `C^m` for every `m` on every chart. -/
def BundleConnection.IsSmooth {S : ChartSystem Surf A} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : BundleCocycle S ι} (Γ : BundleConnection S T) : Prop :=
  ∀ (m : ℕ) (a : A), ContDiffOn ℝ m
    (fun y => fun (d : Fin 2) (i j : ι) => Γ.gamma a y d i j) (S.chart a).target

end Atlas

/-! ### 3. The complex bundle, the connection and the operator `∇^{0,1}` -/

section Bundle

variable {Surf A : Type*} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A **complex structure on the fibres** of the real bundle `T` (a complex vector bundle `V` of
real rank `ι`): in the frame of the chart `a` it is the matrix `J a y` with `J² = -1`, smooth, and
the transition matrices commute with it (they are complex linear). -/
structure FibreComplexStructure (S : ChartSystem Surf A) (T : BundleCocycle S ι) where
  J : A → PlaneCoord → Matrix ι ι ℝ
  sq : ∀ a, ∀ y ∈ (S.chart a).target, J a y * J a y = -1
  smooth : ∀ (m : ℕ) (a : A), ContDiffOn ℝ m (fun y => fun i j => J a y i j) (S.chart a).target
  commute : ∀ a b, ∀ y ∈ S.overlap a b,
    T.trans a b ((S.chart a).symm y) * J a y = J b (S.change a b y) * T.trans a b ((S.chart a).symm y)

/-- **The cocycle of `Ω^{0,1}_{C̃,j} ⊗_ℂ V` is compatible with the `(0,1)` projection.**
A `(0,1)`-form `η` with values in `V` is `η(j v) = -J η(v)`; it is trivialised in the chart `a` by
its value `η(∂₀)` on the coordinate vector (Pardon B.4: "we trivialize `(T C̃_α, j_y)` by the basis
vector `∂/∂s`").  If `dφ_{ab} ∂₀ = c₀ ∂₀ + c₁ ∂₁` (`φ_{ab}` the chart change) then
`η_a(∂₀) = ...` transforms by `(c₀ - c₁ J_b) · F_{ab} = T_{ab}`, which determines the transition
matrices `F_{ab}` of the target bundle `F` from the data of the source bundle, the complex
structure and the charts. -/
def IsZeroOneCocycle (S : ChartSystem Surf A) (T : BundleCocycle S ι)
    (Jv : FibreComplexStructure S T) (F : BundleCocycle S ι) : Prop :=
  ∀ a b : A, ∀ y ∈ S.overlap a b,
    ((fderiv ℝ (S.change a b) y (planeDir 0)) 0 • (1 : Matrix ι ι ℝ) -
        (fderiv ℝ (S.change a b) y (planeDir 0)) 1 • Jv.J b (S.change a b y)) *
      F.trans a b ((S.chart a).symm y) = T.trans a b ((S.chart a).symm y)

variable (Surf A ι) in
/-- **The geometric input of the lower row of (B.5.8).**  A compact Riemann surface without
boundary `C̃` (the normalization), given by a finite atlas of holomorphic charts of class `C^∞`
whose overlaps are open, which is separated (Hausdorff), and which is covered by the relatively
compact cores of the charts (`ChartSystem.relCompact_core`, `core_cover`): the surface is a finite
union of images of compact subsets of the plane, hence compact; the charts have *open* targets,
hence there is no boundary.  On it a smooth complex vector bundle `V` of real rank `ι` (the
cocycle `T` with the complex structure `J`) with a smooth connection `Γ`, and the cocycle `F` of the
bundle `Ω^{0,1}_{C̃,j} ⊗_ℂ V` of the target, tied to `T` by the `(0,1)` projection
(`IsZeroOneCocycle`).  Nothing about the analysis of `∇^{0,1}` is part of the data. -/
structure CompactNormalizedBundle [Fintype A] where
  S : ChartSystem Surf A
  hasOpenOverlaps : S.HasOpenOverlaps
  smoothAtlas : S.IsSmoothAtlas
  holomorphicAtlas : S.IsHolomorphicAtlas
  separatedAtlas : S.IsSeparatedAtlas
  T : BundleCocycle S ι
  smoothT : T.IsSmooth
  J : FibreComplexStructure S T
  Γ : BundleConnection S T
  smoothΓ : Γ.IsSmooth
  F : BundleCocycle S ι
  zeroOne : IsZeroOneCocycle S T J F

variable [Fintype A]

/-- **Ellipticity of the symbol.**  The symbol of `½ (∂₀ + J ∂₁)` at a covector `ξ ≠ 0` is the
matrix `½ (ξ₀ + J ξ₁)`, which is invertible because `J² = -1` (its inverse is
`2 (ξ₀² + ξ₁²)⁻¹ (ξ₀ - J ξ₁)`). -/
theorem symbol_bijective_of_sq (J : Matrix ι ι ℝ) (hJ : J * J = -1) (ξ : PlaneCoord) (hξ : ξ ≠ 0) :
    Function.Bijective
      (∑ d : Fin 2, ξ d • ((1 / 2 : ℝ) • (if d = 0 then (1 : Matrix ι ι ℝ) else J))).mulVec := by
  have hc : ξ 0 ^ 2 + ξ 1 ^ 2 ≠ 0 := by
    intro h
    apply hξ
    have h0 : ξ 0 = 0 := by nlinarith [sq_nonneg (ξ 0), sq_nonneg (ξ 1)]
    have h1 : ξ 1 = 0 := by nlinarith [sq_nonneg (ξ 0), sq_nonneg (ξ 1)]
    ext i
    fin_cases i <;> simp [h0, h1]
  have key1 : (ξ 0 • (1 : Matrix ι ι ℝ) + ξ 1 • J) * (ξ 0 • 1 - ξ 1 • J) =
      (ξ 0 ^ 2 + ξ 1 ^ 2) • (1 : Matrix ι ι ℝ) := by
    simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, hJ, smul_neg, smul_smul, sub_neg_eq_add, add_smul, sq]
    module
  have key2 : (ξ 0 • (1 : Matrix ι ι ℝ) - ξ 1 • J) * (ξ 0 • 1 + ξ 1 • J) =
      (ξ 0 ^ 2 + ξ 1 ^ 2) • (1 : Matrix ι ι ℝ) := by
    simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, hJ, smul_neg, smul_smul, sub_neg_eq_add, add_smul, sq]
    module
  have hMeq : (∑ d : Fin 2, ξ d • ((1 / 2 : ℝ) • (if d = 0 then (1 : Matrix ι ι ℝ) else J))) =
      (1 / 2 : ℝ) • (ξ 0 • (1 : Matrix ι ι ℝ) + ξ 1 • J) := by
    simp [Fin.sum_univ_two, smul_smul, smul_add, mul_comm]
  set M : Matrix ι ι ℝ := ∑ d : Fin 2, ξ d • ((1 / 2 : ℝ) • (if d = 0 then (1 : Matrix ι ι ℝ) else J)) with hM
  set N : Matrix ι ι ℝ := (2 / (ξ 0 ^ 2 + ξ 1 ^ 2)) • (ξ 0 • (1 : Matrix ι ι ℝ) - ξ 1 • J) with hN
  have hscal1 : (1 / 2 : ℝ) * (2 / (ξ 0 ^ 2 + ξ 1 ^ 2)) * (ξ 0 ^ 2 + ξ 1 ^ 2) = 1 := by
    field_simp
  have hMN : M * N = 1 := by
    rw [hMeq, hN, Matrix.smul_mul, Matrix.mul_smul, key1, smul_smul, smul_smul, hscal1, one_smul]
  have hNM : N * M = 1 := by
    rw [hMeq, hN, Matrix.mul_smul, Matrix.smul_mul, key2, smul_smul, smul_smul, hscal1, one_smul]
  refine ⟨?_, ?_⟩
  · intro v w h
    have := congrArg N.mulVec h
    simpa [Matrix.mulVec_mulVec, hNM] using this
  · intro w
    refine ⟨N.mulVec w, ?_⟩
    simp [Matrix.mulVec_mulVec, hMN]


/-- The `(0,1)` projection of a `V`-valued `1`-form `ω` in the chart frame (`ω i = ω(∂ᵢ)`, with
`j ∂₀ = ∂₁`): `ω^{0,1} = ½ (ω + J ∘ ω ∘ j)`, trivialised by its value on `∂₀`, is
`½ (ω(∂₀) + J ω(∂₁))`. -/
def zeroOneProjection (J : Matrix ι ι ℝ) (ω : Fin 2 → ι → ℝ) : ι → ℝ :=
  (1 / 2 : ℝ) • (ω 0 + Matrix.mulVec J (ω 1))

/-- The operator `ξ ↦ (∇ξ)^{0,1}` in the chart `a`, in the frames of `V` and of `Ω^{0,1} ⊗ V`:
`η(∂₀) = ½ (∇_{∂₀} ξ + J ∇_{∂₁} ξ)` (the order-zero term `Z` of (B.5.3) is absent in (B.5.8)).
This is `ChartFirstOrder.fromConnection` of EL04L with `Z = 0`. -/
def CompactNormalizedBundle.localOperator (B : CompactNormalizedBundle Surf A ι) (a : A) :
    ChartFirstOrder ι :=
  ChartFirstOrder.fromConnection B.Γ a (B.J.J a) (fun _ => 0)

/-- The local operator is, on classical sections, the `(0,1)` projection of the covariant derivative:
`D_a u = (∇u)^{0,1}(∂₀)` with `∇u = du + Γ_a u` (EL02 `BundleConnection.covariantDeriv`). -/
theorem CompactNormalizedBundle.localOperator_applySmooth (B : CompactNormalizedBundle Surf A ι)
    (a : A) (u : PlaneCoord → ι → ℝ) (y : PlaneCoord) :
    (B.localOperator a).applySmooth u y =
      zeroOneProjection (B.J.J a y) fun d => B.Γ.covariantDeriv a u y (planeDir d) := by
  have e00 : (planeDir 0) 0 = 1 := by simp [planeDir]
  have e01 : (planeDir 0) 1 = 0 := by simp [planeDir]
  have e10 : (planeDir 1) 0 = 0 := by simp [planeDir]
  have e11 : (planeDir 1) 1 = 1 := by simp [planeDir]
  simp only [CompactNormalizedBundle.localOperator, ChartFirstOrder.applySmooth,
    ChartFirstOrder.onJet, ChartFirstOrder.fromConnection, zeroOneProjection,
    BundleConnection.covariantDeriv, Fin.sum_univ_two, e00, e01, e10, e11, one_smul, zero_smul,
    add_zero, zero_add]
  simp only [if_pos, Fin.one_eq_zero_iff, if_neg, Nat.succ_ne_self, not_false_eq_true, ite_true,
    ite_false, one_ne_zero]
  ext i
  simp [Matrix.mulVec_add, Matrix.add_mulVec, Matrix.smul_mulVec_assoc, Matrix.mulVec_smul,
    ← Matrix.mulVec_mulVec]
  ring

/-- The local operator `∇^{0,1}` of every chart is a **smooth elliptic** first order operator on the
core of the chart (EL04L `ChartFirstOrder.SmoothEllipticOn`): its coefficients are built from the
smooth data `J`, `Γ`, and its symbol is invertible by `J² = -1`.  (A theorem, not an assumption.) -/
theorem CompactNormalizedBundle.localOperator_smoothElliptic (B : CompactNormalizedBundle Surf A ι)
    (a : A) : (B.localOperator a).SmoothEllipticOn (B.S.core a) := by
  have hsub : B.S.core a ⊆ (B.S.chart a).target :=
    subset_closure.trans (B.S.relCompact_core a).2
  have hJ : ∀ (m : ℕ) (i j : ι), ContDiffOn ℝ m (fun x => B.J.J a x i j) (B.S.core a) :=
    fun m i j => (contDiffOn_pi.mp (contDiffOn_pi.mp (B.J.smooth m a) i) j).mono hsub
  have hΓ : ∀ (m : ℕ) (d : Fin 2) (i j : ι),
      ContDiffOn ℝ m (fun x => B.Γ.gamma a x d i j) (B.S.core a) :=
    fun m d i j =>
      (contDiffOn_pi.mp (contDiffOn_pi.mp (contDiffOn_pi.mp (B.smoothΓ m a) d) i) j).mono hsub
  refine ⟨fun d i j m => ?_, fun i j m => ?_, fun x hx ξ hξ => ?_⟩
  · show ContDiffOn ℝ m
      (fun x => ((1 / 2 : ℝ) • (if d = 0 then (1 : Matrix ι ι ℝ) else B.J.J a x)) i j) _
    by_cases hd : d = 0
    · simp only [hd, if_true, Matrix.smul_apply, smul_eq_mul]
      exact contDiffOn_const
    · simp only [hd, if_false, Matrix.smul_apply, smul_eq_mul]
      exact contDiffOn_const.mul (hJ m i j)
  · have h2 : ContDiffOn ℝ m (fun x => ∑ k, B.J.J a x i k * B.Γ.gamma a x 1 k j) (B.S.core a) :=
      ContDiffOn.sum fun k _ => (hJ m i k).mul (hΓ m 1 k j)
    show ContDiffOn ℝ m (fun x => ((1 / 2 : ℝ) • (B.Γ.gamma a x 0 + B.J.J a x * B.Γ.gamma a x 1) +
      (0 : Matrix ι ι ℝ)) i j) _
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.zero_apply,
      smul_eq_mul, add_zero]
    exact contDiffOn_const.mul ((hΓ m 0 i j).add h2)
  · exact symbol_bijective_of_sq (B.J.J a x) (B.J.sq a x (hsub hx)) ξ hξ

/-- **Statement** (to be proved): the local operators are the local expressions of one operator.
For a smooth section of `V` (compatible local expressions of class `C^∞`) the local expressions
`η_a = D_a ξ_a` of the classical `∇^{0,1}ξ` are compatible local expressions of a section of
`Ω^{0,1} ⊗ V`, i.e. they satisfy the transformation law of the cocycle `F`.  The proof uses the
transformation law of the connection (EL02 `BundleConnection.transformation`), the holomorphy of
the chart changes, `J² = -1` and the complex linearity of the transition matrices. -/
def LocalOperatorsCompatible (B : CompactNormalizedBundle Surf A ι) : Prop :=
  ∀ s : SectionFamily A ι, IsCompatibleFamily B.S B.T s →
    (∀ (m : ℕ) (a : A), ContDiffOn ℝ m (s a) (B.S.chart a).target) →
      IsCompatibleFamily B.S B.F fun a y => (B.localOperator a).applySmooth (s a) y

end Bundle

/-! ### 4. Banach realizations and the actual action of the operator -/

section Realization

variable {Surf A : Type*} [Fintype A] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **A Banach realization of `W^{k,p}(C̃, E)`**, exactly up to representatives.  The normed space
`W` is realised on the sections of the bundle `T` by a *linear* choice of representatives
`sec : W → (families of local expressions)` such that

* `mem`: every element is realised by a Sobolev section (`sobolevSections`);
* `inj`: an element whose realization vanishes almost everywhere on all cores is zero;
* `surj`: **every** Sobolev section is realised up to almost everywhere equality on the cores
  (the whole space, not a subspace);
* `norm_equiv`: the norm of `W` is equivalent to the chart norm `sobolevNorm` of the realization.

Completeness of `W` is *not* part of the structure (the Banach property is the typeclass
`CompleteSpace W`, assumed or asserted separately).  Nothing about closed range, kernels or
estimates of operators is included. -/
structure SobolevRealization (S : ChartSystem Surf A) (T : BundleCocycle S ι) (k : ℕ) (p : ℝ≥0∞)
    (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] where
  sec : W →ₗ[ℝ] SectionFamily A ι
  mem : ∀ ξ, sec ξ ∈ sobolevSections S T k p
  inj : ∀ ξ, (∀ a, sec ξ a =ᵐ[volume.restrict (S.core a)] 0) → ξ = 0
  surj : ∀ s ∈ sobolevSections S T k p, ∃ ξ, ∀ a, sec ξ a =ᵐ[volume.restrict (S.core a)] s a
  norm_equiv : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
    ∀ ξ, c₁ * ‖ξ‖ ≤ sobolevNorm S k p (sec ξ) ∧ sobolevNorm S k p (sec ξ) ≤ c₂ * ‖ξ‖

/-- **The operator `D : W → Y` acts as `∇^{0,1}`**: for every `ξ ∈ W` and every chart `a`, the
local expression of `D ξ` is the distributional image of the local expression of `ξ` under the
local operator `D_a`, on the core of the chart (weak derivatives, `ChartFirstOrder.WeakEquation`).
The source is a realization of `W^{k,2}(C̃, V)`, the target a realization of
`W^{k-1,2}(C̃, Ω^{0,1} ⊗ V)`. -/
def ActsAsOperator (B : CompactNormalizedBundle Surf A ι) (k : ℕ) {W Y : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (RW : SobolevRealization B.S B.T k 2 W) (RY : SobolevRealization B.S B.F (k - 1) 2 Y)
    (D : W →L[ℝ] Y) : Prop :=
  ∀ (ξ : W) (a : A),
    (B.localOperator a).WeakEquation (B.S.core a) (RW.sec ξ a) (RY.sec (D ξ) a)

end Realization


/-! ### 5. The statements to be proved -/

section Statements

variable {Surf A : Type*} [Fintype A] {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype A] in
/-- The **linear constraints** of `W^{k,2}(C, V)_{D}` inside `W^{k,2}(C̃, V)`, for *continuous*
point evaluations: at every node the values at the two points of the normalization over it are
identified in the **same fibre** (`value(minus) = glue · value(plus)`, `NodePair`), and at every
marked point the value lies in the prescribed subspace of the fibre.  This is EL02's
`nodalMatchedSections`; no condition is imposed on the target of the operator. -/
def continuousNodalSubspace {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {S : ChartSystem Surf A} {I J : Type*} (n : I → NodePair S ι)
    (evP evM : I → W →L[ℝ] (ι → ℝ)) (evQ : J → W →L[ℝ] (ι → ℝ)) (T : J → Submodule ℝ (ι → ℝ)) :
    Submodule ℝ W :=
  nodalMatchedSections n (fun i => (evP i).toLinearMap) (fun i => (evM i).toLinearMap)
    (fun j => (evQ j).toLinearMap) T

omit [Fintype A] in
theorem mem_continuousNodalSubspace {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {S : ChartSystem Surf A} {I J : Type*} (n : I → NodePair S ι)
    (evP evM : I → W →L[ℝ] (ι → ℝ)) (evQ : J → W →L[ℝ] (ι → ℝ)) (T : J → Submodule ℝ (ι → ℝ))
    (ξ : W) :
    ξ ∈ continuousNodalSubspace n evP evM evQ T ↔
      (∀ i, Matrix.mulVec (n i).glue (evP i ξ) = evM i ξ) ∧ ∀ j, evQ j ξ ∈ T j := Iff.rfl

omit [Fintype A] in
/-- **Statement** (to be proved): the nodal subspace is a **closed subspace of finite codimension**
(`W^{k,2}(C, V) ⊆ W^{k,2}(C̃, V)`, Pardon p. 145).  It is cut out by finitely many bounded linear
conditions with values in the finite dimensional fibre. -/
def NodalSubspaceClosedFiniteCodim {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {S : ChartSystem Surf A} {I J : Type*} (n : I → NodePair S ι)
    (evP evM : I → W →L[ℝ] (ι → ℝ)) (evQ : J → W →L[ℝ] (ι → ℝ)) (T : J → Submodule ℝ (ι → ℝ)) :
    Prop :=
  IsClosed (continuousNodalSubspace n evP evM evQ T : Set W) ∧
    FiniteDimensional ℝ (W ⧸ continuousNodalSubspace n evP evM evQ T)

/-- **Statement 1** (to be proved): the Banach models exist.  For `k ≥ 6` there are real Banach
spaces realizing, exactly up to representatives, the space `W^{k,2}(C̃, V)` of the source and the
space `W^{k-1,2}(C̃, Ω^{0,1} ⊗ V)` of the target, whole spaces with equivalent norms. -/
def BanachRealizationExists (B : CompactNormalizedBundle Surf A ι) (k : ℕ) : Prop :=
  IsStandingOrder k →
    (∃ (W : Type) (_ : NormedAddCommGroup W) (_ : NormedSpace ℝ W), CompleteSpace W ∧
        Nonempty (SobolevRealization B.S B.T k 2 W)) ∧
    ∃ (Y : Type) (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y), CompleteSpace Y ∧
        Nonempty (SobolevRealization B.S B.F (k - 1) 2 Y)

/-- **Statement 2** (to be proved; Sobolev embedding `W^{k,2} ↪ C⁰` for `k ≥ 6`): on every Banach
realization of `W^{k,2}(C̃, V)` the evaluation at a point `z` of the surface, in the frame of any
chart containing it, is a *bounded* linear map `W → ℝ^ι` which is the value of the continuous
representative (`IsPointEvaluation`). -/
def PointEvaluationsExist (B : CompactNormalizedBundle Surf A ι) (k : ℕ) : Prop :=
  IsStandingOrder k →
    ∀ (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
      (R : SobolevRealization B.S B.T k 2 W) (a : A) (z : Surf), z ∈ (B.S.chart a).source →
        ∃ ev : W →L[ℝ] (ι → ℝ), IsPointEvaluation B.S R.sec a z ev.toLinearMap

/-- **Statement 3** (to be proved): `∇^{0,1}` extends to a *bounded* operator
`W^{k,2}(C̃, V) → W^{k-1,2}(C̃, Ω^{0,1} ⊗ V)` between any Banach realizations, acting by weak
derivatives on every element, and the extension is unique. -/
def ContinuousExtensionExists (B : CompactNormalizedBundle Surf A ι) (k : ℕ) : Prop :=
  IsStandingOrder k →
    ∀ (W Y : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
      (RW : SobolevRealization B.S B.T k 2 W) (RY : SobolevRealization B.S B.F (k - 1) 2 Y),
      ∃! D : W →L[ℝ] Y, ActsAsOperator B k RW RY D

/-- **Statement 4** (to be proved): **elliptic regularity on the compact Riemann surface** `C̃`.
There is a constant such that every `L²` section `s` of `V` whose distributional `∇^{0,1}s` (on the
core of every chart) is an element `η` of `W^{k-1,2}(C̃, Ω^{0,1} ⊗ V)` lies in `W^{k,2}`, with
`‖s‖_{k,2} ≤ C (‖s‖_{0,2} + ‖η‖_{k-1,2})`. -/
def CompactEllipticRegularity (B : CompactNormalizedBundle Surf A ι) (k : ℕ) : Prop :=
  IsStandingOrder k →
    ∃ C : ℝ, 0 < C ∧ ∀ s η : SectionFamily A ι,
      s ∈ sobolevSections B.S B.T 0 2 → η ∈ sobolevSections B.S B.F (k - 1) 2 →
      (∀ a, (B.localOperator a).WeakEquation (B.S.core a) (s a) (η a)) →
        s ∈ sobolevSections B.S B.T k 2 ∧
          sobolevNorm B.S k 2 s ≤ C * (sobolevNorm B.S 0 2 s + sobolevNorm B.S (k - 1) 2 η)

/-- **Statement 5** (to be proved): the lower row of (B.5.8).  Let `D` be the bounded extension of
`∇^{0,1}` between Banach realizations of `W^{k,2}(C̃, V)` and `W^{k-1,2}(C̃, Ω^{0,1} ⊗ V)`.
Then `D` is Fredholm; and for every finite family of nodes (matching in the same fibre) and marked
points (tangent conditions) with bounded point evaluations, the nodal subspace `L` (the model of
`W^{k,2}(C, V)`) is the geometric one (`NodalMatchedSectionsAreGeometric`), is closed of finite
codimension in `W`, and the restriction `D|_L` is Fredholm. -/
def LowerRowFredholm (B : CompactNormalizedBundle Surf A ι) (k : ℕ) : Prop :=
  IsStandingOrder k →
    ∀ (W Y : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
      (RW : SobolevRealization B.S B.T k 2 W) (RY : SobolevRealization B.S B.F (k - 1) 2 Y)
      (D : W →L[ℝ] Y), ActsAsOperator B k RW RY D →
      fredholmCondition D ∧
        ∀ (I J : Type) [Finite I] [Finite J] (n : I → NodePair B.S ι) (q : J → MarkedPoint B.S)
          (T : J → Submodule ℝ (ι → ℝ)) (evP evM : I → W →L[ℝ] (ι → ℝ))
          (evQ : J → W →L[ℝ] (ι → ℝ)),
          (∀ i, IsPointEvaluation B.S RW.sec (n i).plusChart (n i).plus (evP i).toLinearMap) →
          (∀ i, IsPointEvaluation B.S RW.sec (n i).minusChart (n i).minus (evM i).toLinearMap) →
          (∀ j, IsPointEvaluation B.S RW.sec (q j).chart (q j).pt (evQ j).toLinearMap) →
            NodalMatchedSectionsAreGeometric B.S RW.sec n q (fun i => (evP i).toLinearMap)
                (fun i => (evM i).toLinearMap) (fun j => (evQ j).toLinearMap) T ∧
              NodalSubspaceClosedFiniteCodim n evP evM evQ T ∧
              fredholmCondition (restrictedOperator D (continuousNodalSubspace n evP evM evQ T))

/-- **The analysis of the compact normalization** (Pardon B.4–B.5, Lemma B.5.2, bottom row of
(B.5.7)/(B.5.8)), quantified over all geometric input `CompactNormalizedBundle` and all orders
`k ≥ 6` (with `p = 2`): the local operators are the local expressions of one operator; the Banach
models exist; bounded point evaluations exist; `∇^{0,1}` has a unique bounded extension acting by
weak derivatives; elliptic regularity holds on the compact surface; the extension is Fredholm and
so is its restriction to the (closed, finite codimensional) nodal subspace.  A statement to be
proved: none of its conjuncts is used as a hypothesis anywhere. -/
def CompactNormalizationAnalysis : Prop :=
  ∀ (Surf A ι : Type) [Fintype A] [Fintype ι] [DecidableEq ι]
    (B : CompactNormalizedBundle Surf A ι) (k : ℕ), IsStandingOrder k →
      LocalOperatorsCompatible B ∧ BanachRealizationExists B k ∧ PointEvaluationsExist B k ∧
        ContinuousExtensionExists B k ∧ CompactEllipticRegularity B k ∧ LowerRowFredholm B k

end Statements

end ImplicitAtlas.Full.EL
end
