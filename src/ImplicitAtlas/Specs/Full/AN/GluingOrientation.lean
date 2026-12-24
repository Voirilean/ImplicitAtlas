import ImplicitAtlas.Specs.Full.AN.GluingGerm
import ImplicitAtlas.Specs.Full.EL.IntegralOrientation

/-!
# AN08 · Gluing orientation: Pardon, Theorem B.1.1, B.13 and Proposition C.13.2

This module collects the conclusions of Appendices B / C of Pardon (arXiv:1309.2370 v6) that the
gluing analysis of AN01–AN07 has to deliver for every geometric realization (GW06, HF05):

* B.1.1 (i)–(iii): the regular set is open, a topological manifold of dimension
  `dim M_{g,n+ℓ} + (1 − g) dim X + 2⟨c₁(X), β⟩ + dim E − 2ℓ`, and projects to `E/E′` as a
  topological submersion (`gwRegularDimension`, `LocallyEuclideanAt`, `TopologicalSubmersionAt`,
  `RegularSetIsManifold`, `GluingGermGivesChart`, `GluingChartDimension`);
* B.1.1 (iv), B.13: the orientation line of the regular set is the orientation line of the
  kernel of the linearization and is `o_E ⊗ ⨂_{i=1}^ℓ o∨ N_{D_i/X}`; the nodal locus has
  codimension two (`OrientationLine`, `gwOrientationTarget`, `GluingOrientationIdentification`,
  `CodimensionTwo`);
* C.13 (footnote 54): the integer orientation line `o_σ` of a simplex, the standard generators of
  Remark C.13.1, the signs `(−1)^(k+1)` of (C.13.2) and `(−1)^k` of (C.13.3), the identification
  `o_{p,q} ≅ o_D` (C.13.4), the kernel projection (C.13.18) and the Floer–Hofer gluing (C.13.5)
  (`simplexOrientation`, `standardGenerator`, `concatSign`, `deletionSign`,
  `FloerOrientationIdentification`, `kernelProjection`, `FloerHoferGluing`);
* Proposition C.13.2: under `o_{M(σ,p,q)} ≅ o_σ ⊗ o_{p,q}` the boundary maps of the moduli spaces
  are the maps (C.13.8), (C.13.9) (`ModuliConcatenationCompatibility`, `ModuliDeletionCompatibility`).

Everything is stated over the concrete analytic data of AN07 (`GluingFiber`, `BasedDirections`,
`GluingReadout`) and over the Fredholm / orientation lines of EL05.  All existence, estimate,
orientation and compatibility claims are propositions to be proved; none is assumed.
-/

open scoped TensorProduct
open ImplicitAtlas.Full.EL (integralOrientation orientationRightDual orientationTensor
  orientationEval orientationEvalEquiv orientationRightPairing orientationRightPairing_generator
  fredholmOrientation orientationTransport operatorKernel topRealForms determinantParity
  stabilizedValue fredholmCondition)

noncomputable section

namespace ImplicitAtlas.Full.AN

/-! ### Theorem B.1.1 (ii): the dimension of the regular moduli space -/

/-- Theorem B.1.1 (ii): `M(X)^reg` has dimension
`dim M_{g,n+ℓ} + (1 − g) dim X + 2 ⟨c₁(X), β⟩ + dim E − 2 ℓ`. -/
def gwRegularDimension (m g d c e l : ℤ) : ℤ := m + (1 - g) * d + 2 * c + e - 2 * l

/-- B.1.1 (ii): `x` has an open neighbourhood inside `S` homeomorphic to `ℝ^n`. -/
def LocallyEuclideanAt {M : Type} [TopologicalSpace M] (S : Set M) (x : M) (n : ℕ) : Prop :=
  ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ U ⊆ S ∧ Nonempty (↥U ≃ₜ EuclideanSpace ℝ (Fin n))

/-- B.1.1 (ii): `S` is locally Euclidean of dimension `n` (Hausdorff and second countable are
inherited from the ambient `M(X)`, which is a metric space). -/
def LocallyEuclideanOfDimension {M : Type} [TopologicalSpace M] (S : Set M) (n : ℕ) : Prop :=
  ∀ x ∈ S, LocallyEuclideanAt S x n

/-- B.1.1 (iii): `π : M → Z` is a topological submersion along `S` at `x`: on an open
neighbourhood `U ⊆ S` of `x` there is a chart onto an open subset of `ℝ^n × ℝ^m`
in which `π` is the first projection, followed by a fixed linear isomorphism `ℝ^n ≅ Z`
(`Z = E/E′`, `n = dim E/E′`, `m = dim_{(ii)} − n`). -/
def TopologicalSubmersionAt {M Z : Type} [TopologicalSpace M] [AddCommGroup Z] [Module ℝ Z]
    [TopologicalSpace Z] (π : M → Z) (S : Set M) (x : M) (n m : ℕ) : Prop :=
  ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ U ⊆ S ∧
    ∃ e : ↥U → (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)),
      ∃ φ : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] Z,
        Topology.IsOpenEmbedding e ∧ ∀ t : ↥U, π t = φ (e t).1

/-! ### From the gluing charts (B.12.1 / C.12, AN07) to B.1.1 (i)–(iii) -/

/-- The chart source is, near `q₀`, a product `ℝ^n × ℝ^m` in which the projection `a` is a fixed
linear isomorphism on the first factor (for (B.10.3) / (C.10.3) this is the `E/E′`-component
`[e₀ + proj_E κ]` of the source projection). -/
def SourceProductStructure {Q Z : Type} [TopologicalSpace Q] [AddCommGroup Z] [Module ℝ Z]
    [TopologicalSpace Z] (a : Q → Z) (q₀ : Q) (n m : ℕ) : Prop :=
  ∃ U : Set Q, IsOpen U ∧ q₀ ∈ U ∧
    ∃ e : ↥U ≃ₜ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)),
      ∃ φ : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] Z, ∀ t : ↥U, a t = φ (e t).1

/-- The conclusion of Lemma B.12.1 / C.12 (`projectedChart`, AN07) together with the product
structure of the source required by B.1.1 (iii). -/
def ProductProjectedChart {M Z : Type} [TopologicalSpace M] [AddCommGroup Z] [Module ℝ Z]
    [TopologicalSpace Z] {Q : Type} [TopologicalSpace Q] (g : Q → M) (q₀ : Q) (x : M) (reg : Set M)
    (a : Q → Z) (b : M → Z) (n m : ℕ) : Prop :=
  projectedChart g q₀ x reg a b ∧ SourceProductStructure a q₀ n m

/-- Theorem B.1.1 (i)–(iii): if every point of `reg` is covered by a product-projected gluing
chart (source `Q`, map `g`), then `reg` is open, a topological `(n + m)`-manifold, and `b` is a
topological submersion along `reg`. -/
def RegularSetIsManifold {M Z : Type} [instM : TopologicalSpace M] [instZ : AddCommGroup Z]
    [instRZ : Module ℝ Z] [instTZ : TopologicalSpace Z] (reg : Set M) (b : M → Z) (n m : ℕ) : Prop :=
  (∀ x ∈ reg, ∃ Q : Type, ∃ topology : TopologicalSpace Q, ∃ g : Q → M, ∃ q₀ : Q, ∃ a : Q → Z,
      @ProductProjectedChart M Z instM instZ instRZ instTZ Q topology g q₀ x reg a b n m) →
  IsOpen reg ∧ LocallyEuclideanOfDimension reg (n + m) ∧
    ∀ x ∈ reg, TopologicalSubmersionAt b reg x n m

section GluingGermBridge

variable {P W Y U E M : Type} [TopologicalSpace P] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M]
variable (f : P → GluingFiber) (F₀ : W → Y) (pre : ∀ p, BasedDirections F₀ → (f p).X)
  (T : ∀ p, (f p).H →L[ℝ] (f p).X) (r : GluingReadout f U E) (E' : Submodule ℝ E)
  (coef : W →L[ℝ] E) (realize : P × U × E → M) (view : M → P × U × E) (p₀ : P) (x₀ : M)
  (atPoint : M → GluingFiber) (component : ∀ x, (atPoint x).X →L[ℝ] E)

/-- The `E/E′`-component of the source projection (B.10.3), (C.10.3): `κ ↦ [e₀ + proj_E κ]`. -/
def sourceModuliCoefficient (F₀ : W → Y) (E' : Submodule ℝ E) (coef : W →L[ℝ] E) (e₀ : E)
    (q : P × BasedDirections F₀) : E ⧸ E' := (sourceGluingProjection F₀ E' coef e₀ q).2

/-- The `E/E′`-component of the projection of the moduli space (B.10.3), (C.10.3). -/
def moduliCoefficient (E' : Submodule ℝ E) (view : M → P × U × E) (x : M) : E ⧸ E' :=
  (moduliGluingProjection E' view x).2

/-- The germ of AN07 (`GluingGermStatement`: Lemma B.12.1 / C.12 and the chart (C.2.1), which
commutes with the projection to the stratified parameters `P` and to `E/E′` and has image in the
regular set) yields the product-projected chart of B.1.1 (iii) as soon as the `E/E′`-component of
the source projection has the product structure of dimension `n = dim E/E′` near `(p₀, 0)`. -/
def GluingGermGivesChart (n m : ℕ) : Prop :=
  GluingGermStatement f F₀ pre T r E' coef realize view p₀ x₀ atPoint component →
    SourceProductStructure (sourceModuliCoefficient F₀ E' coef r.e₀) (p₀, 0) n m →
    ProductProjectedChart (gluingGerm f F₀ pre T r realize) (p₀, 0) x₀
      (gluingRegularSet E' atPoint component)
      (sourceModuliCoefficient F₀ E' coef r.e₀) (moduliCoefficient E' view) n m

/-- B.1.1 (ii)–(iii) at a regular point `x₀` covered by the gluing chart: the chart has dimension
`n + m`, and B.1.1 (ii) identifies this number with `gwRegularDimension`; the identification
(Riemann–Roch for the linearized operator) is the geometric input of GW06 / HF05. -/
def GluingChartDimension (n m : ℕ) (mg dX cE dE ℓ : ℤ) : Prop :=
  GluingGermStatement f F₀ pre T r E' coef realize view p₀ x₀ atPoint component →
    SourceProductStructure (sourceModuliCoefficient F₀ E' coef r.e₀) (p₀, 0) n m →
    ((n + m : ℤ) = gwRegularDimension mg dX cE dE ℓ) →
    LocallyEuclideanAt (gluingRegularSet E' atPoint component) x₀ (n + m) ∧
      TopologicalSubmersionAt (moduliCoefficient E' view)
        (gluingRegularSet E' atPoint component) x₀ n m

end GluingGermBridge

/-! ### B.1.1 (iv) and B.13: the orientation line of the regular set -/

/-- An integer orientation line in the sense of C.13 (footnote 54): a ℤ/2-graded free ℤ-module of
rank one; `degree` records the grading. -/
structure OrientationLine : Type 1 where
  /-- The underlying additive group. -/
  carrier : Type
  [group : AddCommGroup carrier]
  /-- The ℤ/2-degree. -/
  degree : ZMod 2

attribute [instance] OrientationLine.group

/-- Being a line: free of rank one over `ℤ`. -/
def IsOrientationLine (L : OrientationLine) : Prop := Nonempty (L.carrier ≃ₗ[ℤ] ℤ)

/-- The orientation line `o_V` of a finite-dimensional real vector space `V`: the orientation
lattice of its top exterior power (EL05); graded by `dim V mod 2`. -/
def vectorOrientation (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] :
    OrientationLine :=
  OrientationLine.mk (integralOrientation (topRealForms V)) (Module.finrank ℝ V : ZMod 2)

/-- `⨂_{i=1}^{ℓ} o∨_L`, the tensor power of the right-dual orientation line of `L` (EL05); the
right dual of a line of ℤ/2-degree `p` has degree `p`. -/
def dualTensorPower (L : OrientationLine) : ℕ → OrientationLine
  | 0 => OrientationLine.mk ℤ 0
  | ℓ + 1 => OrientationLine.mk (orientationTensor (orientationRightDual L.carrier) (dualTensorPower L ℓ).carrier)
      (L.degree + (dualTensorPower L ℓ).degree)

/-- B.1.1 (iv): `o_E ⊗ ⨂_{i=1}^{ℓ} o∨ N_{D/X}` — the orientation line of the perturbation space
`E` tensored with the duals of the orientation lines of the normals of the divisors `D_i` at the
marked points (here a single normal line `N`; distinct `D_i` give the tensor over `i`). -/
def gwOrientationTarget (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (N : Type) [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N] (ℓ : ℕ) :
    OrientationLine :=
  OrientationLine.mk (orientationTensor (vectorOrientation E).carrier
    (dualTensorPower (vectorOrientation N) ℓ).carrier)
    ((vectorOrientation E).degree + (dualTensorPower (vectorOrientation N) ℓ).degree)

/-- B.1.1 (iv) and B.13: the orientation line of the regular set near a regular point is the
orientation line `oK` of the kernel of the linearization (B.13: `M(X)^reg → M` is a submersion,
so the orientation sheaf is the orientation sheaf of the fibres, i.e. of the kernel), and `oK` is
identified with `o_E ⊗ ⨂_{i=1}^{ℓ} o∨ N_{D/X}`; the target is a line. -/
def GluingOrientationIdentification (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (N : Type) [NormedAddCommGroup N] [NormedSpace ℝ N]
    [FiniteDimensional ℝ N] (ℓ : ℕ) (oReg oK : OrientationLine) : Prop :=
  IsOrientationLine oReg → IsOrientationLine oK →
    IsOrientationLine (gwOrientationTarget E N ℓ) ∧
    Nonempty (oReg.carrier ≃ₗ[ℤ] oK.carrier) ∧
    Nonempty (oK.carrier ≃ₗ[ℤ] (gwOrientationTarget E N ℓ).carrier)

/-- B.13: the nodal locus of the regular set `S` has codimension two (in charts of dimension `n`
it is a linear subspace `ℝ^{n−2} × {0}`), so the orientation identification defined on the
smooth-domain locus extends uniquely. -/
def CodimensionTwo {M : Type} [TopologicalSpace M] (S nodal : Set M) (n : ℕ) : Prop :=
  ∀ x ∈ nodal, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ U ⊆ S ∧
    ∃ e : ↥U ≃ₜ (EuclideanSpace ℝ (Fin (n - 2)) × EuclideanSpace ℝ (Fin 2)),
      ∀ t : ↥U, (e t).2 = (0 : EuclideanSpace ℝ (Fin 2)) ↔ (t : M) ∈ nodal

/-! ### C.13 (footnote 54): the integer orientation line of a simplex -/

/-- Remark C.13.1: the standard generator `[ℝ] ∈ o_ℝ`. -/
def standardReal : integralOrientation ℝ :=
  (orientationEvalEquiv (Module.finrank_self ℝ) 1 one_ne_zero).symm 1

/-- C.13.1: the integer orientation line `o_σ` of a simplex of dimension `n`,
`o_σ := ⨂_{i=1}^{n−1} o_ℝ` for `n > 0` and `o_σ := o_ℝ^∨` for `n = 0`, built from the tensor
product and the right dual of EL05; it is ℤ/2-graded with `degree = (n − 1) mod 2`.  Remark C.13.1:
the standard generator is `[ℝ]₁ ⊗ ⋯ ⊗ [ℝ]_{n−1}` (`n > 0`) and `[ℝ]^∨ = orientationEval 1 ∈ o_ℝ^∨`
(`n = 0`).  Line and generator are defined simultaneously. -/
def simplexOriented : (n : ℕ) → Σ L : OrientationLine, L.carrier
  | 0 => ⟨OrientationLine.mk (orientationRightDual (integralOrientation ℝ)) 1, orientationEval (1 : ℝ)⟩
  | n + 1 => ⟨OrientationLine.mk (orientationTensor (integralOrientation ℝ) (simplexOriented n).1.carrier)
      (n : ZMod 2), standardReal ⊗ₜ[ℤ] (simplexOriented n).2⟩

/-- C.13.1: `o_σ` for `dim σ = n`. -/
abbrev simplexOrientation (n : ℕ) : OrientationLine := (simplexOriented n).1

/-- `o_σ` for `dim σ = n`, as a ℤ-module. -/
abbrev simplexOrientationLine (n : ℕ) : Type := (simplexOrientation n).carrier

/-- Remark C.13.1: the standard generator of `o_σ`, `dim σ = n`. -/
abbrev standardGenerator (n : ℕ) : simplexOrientationLine n := (simplexOriented n).2

/-- Remark C.13.1: `[ℝ] · [ℝ]^∨ = 1` (the right dual of EL05). -/
theorem standardReal_rightDual :
    orientationRightPairing (integralOrientation ℝ)
      (standardReal ⊗ₜ[ℤ] orientationEval (1 : ℝ)) = 1 :=
  orientationRightPairing_generator (Module.finrank_self ℝ) 1 one_ne_zero

/-- Remark C.13.1: with the standard generators the boundary map (C.13.2) is `(−1)^(k+1)`. -/
def concatSign (n : ℕ) (i : Fin (n + 1)) : ℤ := (-1) ^ (i.val + 1)

/-- Remark C.13.1: with the standard generators the boundary map (C.13.3) is `(−1)^k`. -/
def deletionSign (n : ℕ) (i : {j : Fin (n + 1) // 0 < j.val ∧ j.val < n}) : ℤ := (-1) ^ i.val.val

/-- (C.13.2): the odd boundary map `o_σ → o_{σ|[0…k]} ⊗ o_{σ|[k…n]}` (`dim σ = n`, `0 ≤ k ≤ n`)
is the tensor-splitting isomorphism; by Remark C.13.1 it is `concatSign n k = (−1)^(k+1)` on the
standard generators (any permutation of tensor factors carries its own Koszul sign). -/
def ConcatenationLaw (n : ℕ) (k : Fin (n + 1))
    (β : simplexOrientationLine n ≃ₗ[ℤ] simplexOrientationLine k.val ⊗[ℤ]
      simplexOrientationLine (n - k.val)) : Prop :=
  β (standardGenerator n) = concatSign n k • (standardGenerator k.val ⊗ₜ[ℤ] standardGenerator (n - k.val))

/-- (C.13.3): the odd boundary map `o_σ → o_{σ|[0…k̂…n]}` (`0 < k < n`) is `deletionSign n k = (−1)^k`
on the standard generators. -/
def DeletionLaw (n : ℕ) (k : {j : Fin (n + 1) // 0 < j.val ∧ j.val < n})
    (δ : simplexOrientationLine n ≃ₗ[ℤ] simplexOrientationLine (n - 1)) : Prop :=
  δ (standardGenerator n) = deletionSign n k • standardGenerator (n - 1)

/-! ### C.13.2–C.13.5: Fredholm orientation lines and the kernel projection (C.13.18) -/

/-- (C.13.18): the Newton–Picard correction `w ↦ w − Q D w` (`D` the linearization at the glued
point, `Q` a right inverse of `D`); applied to a preglued kernel element `preglue κ`. -/
def kernelProjection {W Y : Type} [AddCommGroup W] (D : W → Y) (Q : Y → W) : W → W :=
  fun w => w - Q (D w)

/-- (C.13.18) on the pregluing kernel `K`. -/
def kernelProjectionOnKernel {K W Y : Type} [AddCommGroup W] (D : W → Y) (Q : Y → W)
    (preglue : K → W) : K → W := fun κ => kernelProjection D Q (preglue κ)

/-- (C.13.18): with a right inverse `Q` of `D`, the correction lands in the kernel. -/
theorem kernelProjection_mem_kernel {K W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (D : W →L[ℝ] Y) (Q : Y →L[ℝ] W)
    (hQ : ∀ y, D (Q y) = y) (preglue : K → W) (κ : K) :
    D (kernelProjection ⇑D ⇑Q (preglue κ)) = 0 := by
  simp only [kernelProjection, map_sub, hQ, sub_self]

/-- A finite-dimensional stabilization of the operator `D` making it surjective (EL05,
`stabilizedValue`): the stabilization `F` with its structure and the map `L : F → Y`. -/
structure FredholmStabilization {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (D : W →L[ℝ] Y) : Type 1 where
  /-- The finite-dimensional stabilization space. -/
  carrier : Type
  [group : AddCommGroup carrier]
  [module : Module ℝ carrier]
  [finite : FiniteDimensional ℝ carrier]
  /-- The stabilization map `L : F → Y`. -/
  map : carrier →ₗ[ℝ] Y
  /-- `w ↦ D w + L(·)` is surjective. -/
  surjective : Function.Surjective (stabilizedValue D map)

attribute [instance] FredholmStabilization.group FredholmStabilization.module
  FredholmStabilization.finite

/-- C.13.2: the Floer orientation line `o_{p,q}` (trivial over the paths of data `(H, J, u)`,
Floer–Hofer) has degree `ind D` and is identified with the Fredholm orientation line `o_D` of the
linearized operator (C.13.4). -/
def FloerOrientationIdentification {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (o : OrientationLine) (D : W →L[ℝ] Y) : Prop :=
  o.degree = determinantParity D ∧ IsOrientationLine o ∧
    Nonempty (o.carrier ≃ₗ[ℤ] fredholmOrientation D)

/-- (C.13.5) through (C.13.18): the Floer–Hofer gluing isomorphism
`τ : o_{p,q} ⊗ o_{q,r} ≅ o_{p,r}` is obtained by stabilizing so that `D₁`, `D₂` are surjective
with kernels `K₁ = ker D₁`, `K₂ = ker D₂`, pregluing `K₁ × K₂ → W`, and the `L²`-orthogonal
projection onto `K₃ = ker D`, which under (C.13.18) is `κ ↦ κ − Q D κ`; `τ` is the transport of
this kernel identification on orientation lines (`j` is the direct-sum identification of EL05). -/
def FloerHoferGluing {W1 Y1 W2 Y2 W Y : Type} [NormedAddCommGroup W1] [NormedSpace ℝ W1]
    [NormedAddCommGroup Y1] [NormedSpace ℝ Y1] [NormedAddCommGroup W2] [NormedSpace ℝ W2]
    [NormedAddCommGroup Y2] [NormedSpace ℝ Y2] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (D1 : W1 →L[ℝ] Y1) (D2 : W2 →L[ℝ] Y2) (D : W →L[ℝ] Y)
    (Q : Y →L[ℝ] W) (preglue : operatorKernel D1 × operatorKernel D2 → W)
    (τ : fredholmOrientation D1 ⊗[ℤ] fredholmOrientation D2 ≃ₗ[ℤ] fredholmOrientation D) : Prop :=
  (∀ y, D (Q y) = y) →
    ∃ e : (operatorKernel D1 × operatorKernel D2) ≃ₗ[ℝ] operatorKernel D,
      (∀ κ, ((⇑e κ : operatorKernel D) : W) = kernelProjection ⇑D ⇑Q (preglue κ)) ∧
      ∃ (eta : integralOrientation (operatorKernel D) ≃ₗ[ℤ] fredholmOrientation D)
          (eta1 : fredholmOrientation D1 ≃ₗ[ℤ] integralOrientation (operatorKernel D1))
          (eta2 : fredholmOrientation D2 ≃ₗ[ℤ] integralOrientation (operatorKernel D2))
          (j : integralOrientation (operatorKernel D1) ⊗[ℤ] integralOrientation (operatorKernel D2) →ₗ[ℤ]
            integralOrientation (operatorKernel D1 × operatorKernel D2)),
        ∀ a b, τ (a ⊗ₜ[ℤ] b) = eta (orientationTransport e (j (eta1 a ⊗ₜ[ℤ] eta2 b)))

/-! ### Proposition C.13.2: the boundary maps of the moduli spaces -/

/-- Proposition C.13.2 for the concatenation boundary (C.13.6)–(C.13.8): under the
identifications `o_{M(σ,p,q)} ≅ o_σ ⊗ o_{p,q}` (`iota`, `iota1`, `iota2`), the boundary map
induced by `M(σ|[0…k], p, q) × M(σ|[k…n], q, r) → ∂ M(σ, p, r)` is (C.13.8), i.e. (C.13.2) ⊗ (C.13.5)
followed by the interchange `π` of the second and third tensor factors, whose Koszul sign `ε` is
accounted for separately. -/
def ModuliConcatenationCompatibility (n : ℕ) (k : Fin (n + 1)) (ε : ℤ)
    (Lpq Lqr Lpr Mpq Mqr Mpr : Type) [AddCommGroup Lpq] [AddCommGroup Lqr] [AddCommGroup Lpr]
    [AddCommGroup Mpq] [AddCommGroup Mqr] [AddCommGroup Mpr]
    (iota1 : Mpq ≃ₗ[ℤ] simplexOrientationLine k.val ⊗[ℤ] Lpq)
    (iota2 : Mqr ≃ₗ[ℤ] simplexOrientationLine (n - k.val) ⊗[ℤ] Lqr)
    (iota : Mpr ≃ₗ[ℤ] simplexOrientationLine n ⊗[ℤ] Lpr)
    (boundary : Mpr →ₗ[ℤ] Mpq ⊗[ℤ] Mqr)
    (τ : Lpq ⊗[ℤ] Lqr ≃ₗ[ℤ] Lpr)
    (β : simplexOrientationLine n ≃ₗ[ℤ] simplexOrientationLine k.val ⊗[ℤ]
      simplexOrientationLine (n - k.val)) : Prop :=
  ConcatenationLaw n k β ∧
  ∃ π : (simplexOrientationLine k.val ⊗[ℤ] simplexOrientationLine (n - k.val)) ⊗[ℤ] (Lpq ⊗[ℤ] Lqr) ≃ₗ[ℤ]
      (simplexOrientationLine k.val ⊗[ℤ] Lpq) ⊗[ℤ] (simplexOrientationLine (n - k.val) ⊗[ℤ] Lqr),
    (∀ (a : simplexOrientationLine k.val) (b : simplexOrientationLine (n - k.val)) (x : Lpq) (z : Lqr),
        π ((a ⊗ₜ[ℤ] b) ⊗ₜ[ℤ] (x ⊗ₜ[ℤ] z)) = ε • ((a ⊗ₜ[ℤ] x) ⊗ₜ[ℤ] (b ⊗ₜ[ℤ] z))) ∧
    ∀ (a : simplexOrientationLine n) (y : Lpr),
      boundary (iota.symm (a ⊗ₜ[ℤ] y)) =
        (TensorProduct.congr iota1 iota2).symm (π ((β a) ⊗ₜ[ℤ] τ.symm y))

/-- Proposition C.13.2 for the deletion boundary (C.13.7)–(C.13.9): under the identifications, the
boundary map induced by `M(σ|[0…k̂…n], p, q) → ∂ M(σ, p, q)` is (C.13.9), i.e. (C.13.3) tensored
with the identity on `o_{p,q}`. -/
def ModuliDeletionCompatibility (n : ℕ) (k : {j : Fin (n + 1) // 0 < j.val ∧ j.val < n})
    (Lpq M Mdel : Type) [AddCommGroup Lpq] [AddCommGroup M] [AddCommGroup Mdel]
    (iota : M ≃ₗ[ℤ] simplexOrientationLine n ⊗[ℤ] Lpq)
    (iota' : Mdel ≃ₗ[ℤ] simplexOrientationLine (n - 1) ⊗[ℤ] Lpq)
    (boundary : M →ₗ[ℤ] Mdel)
    (δ : simplexOrientationLine n ≃ₗ[ℤ] simplexOrientationLine (n - 1)) : Prop :=
  DeletionLaw n k δ ∧
  ∀ (a : simplexOrientationLine n) (y : Lpq),
    boundary (iota.symm (a ⊗ₜ[ℤ] y)) = iota'.symm (δ a ⊗ₜ[ℤ] y)

/-! ### The aggregate statement -/

/-- The gluing analysis of Appendices B / C (AN01–AN08), as far as it is a statement about the
abstract analytic data: the universally valid implications (B.1.1 (i)–(iii) from the charts,
the AN07 germ as a chart of B.1.1 (iii) and (C.2.1), the existence of the simplex boundary maps
with the signs of Remark C.13.1, the rank of the orientation lines, the Fredholm determinant line
of a Fredholm operator and its finite-dimensional stabilization).  The geometric instances —
`o_{M(X)^reg} ≅ o_E ⊗ ⨂ o∨ N_{D/X}`, the codimension-two nodal locus, the Floer–Hofer gluing and
Proposition C.13.2 for the moduli spaces — are the contracts `GluingOrientationIdentification`,
`CodimensionTwo`, `FloerOrientationIdentification`, `FloerHoferGluing`,
`ModuliConcatenationCompatibility` and `ModuliDeletionCompatibility`, to be instantiated by GW06
and HF05. -/
def GluingAnalysis : Prop :=
  (∀ (M Z : Type) [TopologicalSpace M] [AddCommGroup Z] [Module ℝ Z] [TopologicalSpace Z] (reg : Set M)
      (b : M → Z) (n m : ℕ), RegularSetIsManifold reg b n m) ∧
  (∀ (P W Y U E M : Type) [TopologicalSpace P] [NormedAddCommGroup W] [NormedSpace ℝ W]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [TopologicalSpace M]
      (f : P → GluingFiber) (F₀ : W → Y) (pre : ∀ p, BasedDirections F₀ → (f p).X)
      (T : ∀ p, (f p).H →L[ℝ] (f p).X) (r : GluingReadout f U E) (E' : Submodule ℝ E)
      (coef : W →L[ℝ] E) (realize : P × U × E → M) (view : M → P × U × E) (p₀ : P) (x₀ : M)
      (atPoint : M → GluingFiber) (component : ∀ x, (atPoint x).X →L[ℝ] E) (n m : ℕ),
      GluingGermGivesChart f F₀ pre T r E' coef realize view p₀ x₀ atPoint component n m ∧
      ∀ mg dX cE dE ℓ : ℤ,
        GluingChartDimension f F₀ pre T r E' coef realize view p₀ x₀ atPoint component n m
          mg dX cE dE ℓ) ∧
  (∀ (n : ℕ), IsOrientationLine (simplexOrientation n)) ∧
  (∀ (n : ℕ) (k : Fin (n + 1)), ∃ β, ConcatenationLaw n k β) ∧
  (∀ (n : ℕ) (k : {j : Fin (n + 1) // 0 < j.val ∧ j.val < n}), ∃ δ, DeletionLaw n k δ) ∧
  (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (N : Type) [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N] (ℓ : ℕ)
      (oReg oK : OrientationLine), GluingOrientationIdentification E N ℓ oReg oK) ∧
  (∀ (W Y : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      (D : W →L[ℝ] Y), fredholmCondition D →
      IsOrientationLine ⟨fredholmOrientation D, determinantParity D⟩ ∧
      Nonempty (FredholmStabilization D))

end ImplicitAtlas.Full.AN

end
