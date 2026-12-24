/-
VO01EZ（SPEC）· Pardon [Pa] Remark 4.2.2（p.35）、附录 A.7.2：奇异相对链乘积的带符号单形细分。

内容：
* `relativeShuffle R A B p q`：在任意交换环 `R` 上，相对奇异链的双线性乘积
  `C_p(X, A) →ₗ C_q(Y, B) →ₗ C_{p+q}(X × Y, A × Y ∪ X × B)`：对每条格路 `π : LatticePath p q`，
  用重心坐标沿两个投影合并得到标准单形仿射映射 `Δ[p+q] → Δp × Δq`，取 `(σ, τ)` 的乘积单形并乘以
  Koszul 符号 `(-1) ^ π.invCount`，求和后经 `HA.singularPairProj` 余核下降到相对链；
* `RelativeShuffleLeibniz R`、`RelativeShuffleNaturality R`、`RelativeShuffleSymmetry R`：待证命题（均为 `Prop`）。
-/
import ImplicitAtlas.Specs.Full.HA.HomotopyTensor
import ImplicitAtlas.Specs.Full.HA.RelativeDuality

/-! # 奇异相对链的带符号 shuffle 乘积（Pardon 4.2.2 / A.7.2） -/

open CategoryTheory CategoryTheory.Limits AlgebraicTopology TopologicalSpace

namespace ImplicitAtlas.Full.HA

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1600000

noncomputable section

/-- 标准单形 `Δ[n]`，作为拓扑空间。 -/
def stdSimplex (n : ℕ) : Type := SimplexCategory.toTop.obj (SimplexCategory.mk n)

instance (n : ℕ) : TopologicalSpace (stdSimplex n) :=
  inferInstanceAs (TopologicalSpace (SimplexCategory.toTop.obj (SimplexCategory.mk n)))

local notation "Δ[" n "]" => stdSimplex n

/-! ## 沿满射下降双线性映射 -/

section Descend

/-- 沿满射 `f : N →ₗ N'` 下降线性映射 `g`：条件为 `ker f ⊆ ker g`（逐元素形式）。 -/
def descendAlong {R N N' P : Type} [CommRing R] [AddCommGroup N] [Module R N]
    [AddCommGroup N'] [Module R N'] [AddCommGroup P] [Module R P] (f : N →ₗ[R] N')
    (hf : Function.Surjective f) (g : N →ₗ[R] P) (hg : ∀ y, f y = 0 → g y = 0) : N' →ₗ[R] P where
  toFun q := g ((hf q).choose)
  map_add' := by
    intro q₁ q₂
    have h1 : f ((hf q₁).choose) = q₁ := (hf q₁).choose_spec
    have h2 : f ((hf q₂).choose) = q₂ := (hf q₂).choose_spec
    have h3 : f ((hf (q₁ + q₂)).choose) = q₁ + q₂ := (hf (q₁ + q₂)).choose_spec
    have hz : f ((hf (q₁ + q₂)).choose - ((hf q₁).choose + (hf q₂).choose)) = 0 := by
      rw [map_sub, h3, map_add, h1, h2, sub_self]
    have hk := hg _ hz
    rw [map_sub, sub_eq_zero] at hk
    show g ((hf (q₁ + q₂)).choose) = g ((hf q₁).choose) + g ((hf q₂).choose)
    rw [hk, map_add]
  map_smul' := by
    intro c q
    have h1 : f ((hf q).choose) = q := (hf q).choose_spec
    have hc : f ((hf (c • q)).choose) = c • q := (hf (c • q)).choose_spec
    have hz : f ((hf (c • q)).choose - c • (hf q).choose) = 0 := by
      rw [map_sub, hc, map_smul, h1, sub_self]
    have hk := hg _ hz
    rw [map_sub, sub_eq_zero] at hk
    show g ((hf (c • q)).choose) = c • g ((hf q).choose)
    rw [hk, map_smul]

theorem descendAlong_apply {R N N' P : Type} [CommRing R] [AddCommGroup N] [Module R N]
    [AddCommGroup N'] [Module R N'] [AddCommGroup P] [Module R P] (f : N →ₗ[R] N')
    (hf : Function.Surjective f) (g : N →ₗ[R] P) (hg : ∀ y, f y = 0 → g y = 0) (y : N) :
    descendAlong f hf g hg (f y) = g y := by
  have h1 : f ((hf (f y)).choose) = f y := (hf (f y)).choose_spec
  have hz : f ((hf (f y)).choose - y) = 0 := by rw [map_sub, h1, sub_self]
  have hk := hg _ hz
  rw [map_sub, sub_eq_zero] at hk
  exact hk

/-- 用线性映射后复合双线性映射的取值。 -/
def postcomp2 {R : Type} [CommRing R] {M N P P' : Type} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P] [AddCommGroup P'] [Module R P']
    (f : P →ₗ[R] P') (L : M →ₗ[R] N →ₗ[R] P) : M →ₗ[R] N →ₗ[R] P' :=
  LinearMap.mk₂ R (fun x y => f (L x y)) (by intro x x' y; simp) (by intro a x y; simp)
    (by intro x y y'; simp) (by intro x a y; simp)

/-- 用线性映射前复合双线性映射的第一变量。 -/
def precomp1 {R : Type} [CommRing R] {M M' N P : Type} [AddCommGroup M] [Module R M]
    [AddCommGroup M'] [Module R M'] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
    (g : M' →ₗ[R] M) (L : M →ₗ[R] N →ₗ[R] P) : M' →ₗ[R] N →ₗ[R] P :=
  LinearMap.mk₂ R (fun x y => L (g x) y) (by intro x x' y; simp) (by intro a x y; simp)
    (by intro x y y'; simp) (by intro x a y; simp)

/-- 用线性映射前复合双线性映射的第二变量。 -/
def precomp2 {R : Type} [CommRing R] {M N N' P : Type} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup N'] [Module R N'] [AddCommGroup P] [Module R P]
    (g : N' →ₗ[R] N) (L : M →ₗ[R] N →ₗ[R] P) : M →ₗ[R] N' →ₗ[R] P :=
  LinearMap.mk₂ R (fun x y => L x (g y)) (by intro x x' y; simp) (by intro a x y; simp)
    (by intro x y y'; simp) (by intro x a y; simp)

theorem postcomp2_apply {R : Type} [CommRing R] {M N P P' : Type} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P] [AddCommGroup P'] [Module R P']
    (f : P →ₗ[R] P') (L : M →ₗ[R] N →ₗ[R] P) (x : M) (y : N) : postcomp2 f L x y = f (L x y) := rfl

theorem precomp1_apply {R : Type} [CommRing R] {M M' N P : Type} [AddCommGroup M] [Module R M]
    [AddCommGroup M'] [Module R M'] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
    (g : M' →ₗ[R] M) (L : M →ₗ[R] N →ₗ[R] P) (x : M') (y : N) : precomp1 g L x y = L (g x) y := rfl

theorem precomp2_apply {R : Type} [CommRing R] {M N N' P : Type} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup N'] [Module R N'] [AddCommGroup P] [Module R P]
    (g : N' →ₗ[R] N) (L : M →ₗ[R] N →ₗ[R] P) (x : M) (y : N') : precomp2 g L x y = L x (g y) := rfl

/-- 双线性映射 `L : M → N → P` 在第二变量上沿满射 `f` 下降（逐 `x` 固定）。 -/
def descendBilinear {R M N N' P : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup N'] [Module R N'] [AddCommGroup P] [Module R P]
    (f : N →ₗ[R] N') (hf : Function.Surjective f) (L : M →ₗ[R] N →ₗ[R] P)
    (h : ∀ x y, f y = 0 → L x y = 0) (x : M) : N' →ₗ[R] P :=
  descendAlong f hf (L x) (h x)

theorem descendBilinear_apply {R M N N' P : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup N'] [Module R N'] [AddCommGroup P] [Module R P]
    (f : N →ₗ[R] N') (hf : Function.Surjective f) (L : M →ₗ[R] N →ₗ[R] P)
    (h : ∀ x y, f y = 0 → L x y = 0) (x : M) (y : N) :
    descendBilinear f hf L h x (f y) = L x y :=
  descendAlong_apply f hf _ (h x) y

/-- 双线性映射在第二变量上的整体下降（仍是 `M → N' → P` 的线性映射）。 -/
def descendBilinearLi {R M N N' P : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup N'] [Module R N'] [AddCommGroup P] [Module R P]
    (f : N →ₗ[R] N') (hf : Function.Surjective f) (L : M →ₗ[R] N →ₗ[R] P)
    (h : ∀ x y, f y = 0 → L x y = 0) : M →ₗ[R] N' →ₗ[R] P where
  toFun := descendBilinear f hf L h
  map_add' x₁ x₂ := by
    ext q
    obtain ⟨y, hy⟩ := hf q
    simp only [← hy, LinearMap.add_apply, descendBilinear_apply]
    exact congrArg (fun g : N →ₗ[R] P => g y) (map_add L x₁ x₂)
  map_smul' c x := by
    ext q
    obtain ⟨y, hy⟩ := hf q
    simp only [← hy, LinearMap.smul_apply, descendBilinear_apply]
    exact congrArg (fun g : N →ₗ[R] P => g y) (map_smul L c x)

theorem descendBilinearLi_apply {R M N N' P : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup N'] [Module R N'] [AddCommGroup P] [Module R P]
    (f : N →ₗ[R] N') (hf : Function.Surjective f) (L : M →ₗ[R] N →ₗ[R] P)
    (h : ∀ x y, f y = 0 → L x y = 0) (x : M) (y : N) :
    descendBilinearLi f hf L h x (f y) = L x y :=
  descendBilinear_apply f hf L h x y

/-- 由单个生成元上的取值判断 `Finsupp` 上的线性映射为零。 -/
theorem linearMap_ext_single {R : Type} [CommRing R] {S M : Type} [AddCommGroup M] [Module R M]
    (f : (S →₀ R) →ₗ[R] M) (h : ∀ s b, f (Finsupp.single s b) = 0) : f = 0 := by
  refine LinearMap.ext fun g => ?_
  induction g using Finsupp.induction with
  | h0 => simp
  | ha a b g _ _ hg => rw [map_add, h a b, hg, zero_add]; simp

/-- 商映射 `mkQ` 的核。 -/
theorem mkQ_eq_zero {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (K : Submodule R M)
    (x : M) : K.mkQ x = 0 ↔ x ∈ K := by
  constructor
  · intro h
    have h' : x ∈ LinearMap.ker K.mkQ := LinearMap.mem_ker.mpr h
    rwa [Submodule.ker_mkQ] at h'
  · intro h
    have h' : x ∈ LinearMap.ker K.mkQ := by rw [Submodule.ker_mkQ]; exact h
    exact LinearMap.mem_ker.mp h'

end Descend

/-! ## 格路细分与乘积单形 -/

section Shuffle

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- 格路 `π`（权函数 `w : Fin (p+q+1) → Fin (r+1)`）下第 `i` 个重心坐标：
`u` 在「第 `k` 个顶点的权为 `i`」的那些顶点上的坐标之和。 -/
def pathBary {p q r : ℕ} (_π : LatticePath p q) (w : Fin (p + q + 1) → Fin (r + 1)) (i : Fin (r + 1))
    (u : Δ[p + q]) : NNReal :=
  ∑ k : Fin (p + q + 1), u.val k * (if w k = i then 1 else 0)

theorem pathBary_sum {p q r : ℕ} (π : LatticePath p q) (w : Fin (p + q + 1) → Fin (r + 1))
    (u : Δ[p + q]) : (∑ i : Fin (r + 1), pathBary π w i u) = 1 := by
  have hu : (∑ i : Fin (p + q + 1), u.val i) = 1 := u.2
  unfold pathBary
  rw [Finset.sum_comm]
  have h : ∀ k : Fin (p + q + 1), (∑ i : Fin (r + 1), u.val k * (if w k = i then (1 : NNReal) else 0)) = u.val k := by
    intro k
    rw [← Finset.mul_sum]
    simp [Finset.sum_ite_eq]
  simp only [h]
  exact hu

theorem continuous_pathBary {p q r : ℕ} (π : LatticePath p q) (w : Fin (p + q + 1) → Fin (r + 1))
    (i : Fin (r + 1)) : Continuous (fun u : Δ[p + q] => pathBary π w i u) :=
  continuous_finset_sum _ fun k _ =>
    ((continuous_apply k).comp continuous_subtype_val).mul continuous_const

/-- 格路 `π` 给出的标准单形仿射映射 `Δ[p+q] → Δp × Δq`（重心坐标沿两个投影合并）。 -/
def pathSimplex {p q : ℕ} (π : LatticePath p q) (u : Δ[p + q]) : Δ[p] × Δ[q] :=
  (⟨fun i => pathBary π (fun k => (π.pos k).1) i u, pathBary_sum π _ u⟩,
   ⟨fun j => pathBary π (fun k => (π.pos k).2) j u, pathBary_sum π _ u⟩)

theorem continuous_pathSimplex {p q : ℕ} (π : LatticePath p q) : Continuous (pathSimplex π) :=
  continuous_prod_mk.mpr
    ⟨(continuous_pi fun i => continuous_pathBary π _ i).subtype_mk fun u => pathBary_sum π _ u,
      (continuous_pi fun j => continuous_pathBary π _ j).subtype_mk fun u => pathBary_sum π _ u⟩

/-- 格路 `π` 的顶点映射（连续）。 -/
def shuffleVertexMap {p q : ℕ} (π : LatticePath p q) : C(Δ[p + q], Δ[p] × Δ[q]) :=
  ⟨pathSimplex π, continuous_pathSimplex π⟩

/-- 两个连续奇异单形沿格路 `π` 的乘积单形 `(σ × τ) ∘ shuffleVertexMap π`。 -/
def shuffleSimplex {p q : ℕ} (π : LatticePath p q) (σ : C(Δ[p], X)) (τ : C(Δ[q], Y)) :
    C(Δ[p + q], X × Y) :=
  (ContinuousMap.prodMap σ τ).comp (shuffleVertexMap π)

end Shuffle

/-! ## 绝对链层面的带符号 shuffle 乘积 -/

/-- `X` 的 `n` 次奇异链群（系数环 `R`）。 -/
abbrev singularChain (R : Type) [CommRing R] (X : Type) [TopologicalSpace X] (n : ℕ) : Type :=
  ↑(((singularFunctor R).obj (TopCat.of X)).X n)

/-- 相对乘积的目标相对集 `A × Y ∪ X × B`。 -/
def relativeShuffleSet {X Y : Type} (A : Set X) (B : Set Y) : Set (X × Y) :=
  A ×ˢ (Set.univ : Set Y) ∪ ((Set.univ : Set X) ×ˢ B)

section RawChain

variable (R : Type) [CommRing R] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- 由 `Finsupp.lift` 给出的线性映射（类型参数显式）。 -/
def liftAlong {S M : Type} [AddCommGroup M] [Module R M] (f : S → M) : (S →₀ R) →ₗ[R] M :=
  Finsupp.lift M R S f

theorem liftAlong_single {S M : Type} [AddCommGroup M] [Module R M] (f : S → M) (s : S) (a : R) :
    liftAlong R f (Finsupp.single s a) = a • f s := by
  unfold liftAlong
  simp [Finsupp.lift_apply, Finsupp.sum_single_index]

/-- 单条格路 `π` 的未归一化内部链乘积（横先纵，符号 `(-1) ^ π.invCount`）。标准相对乘积在下降后归一化。 -/
def shuffleChainRaw {p q : ℕ} (π : LatticePath p q) :
    singularChain R X p →ₗ[R] singularChain R Y q →ₗ[R] singularChain R (X × Y) (p + q) :=
  liftAlong R fun σ => liftAlong R fun τ =>
    Finsupp.single (shuffleSimplex π σ τ) ((-1 : R) ^ π.invCount)

theorem shuffleChainRaw_single {p q : ℕ} (π : LatticePath p q) (σ : C(Δ[p], X)) (τ : C(Δ[q], Y))
    (a b : R) :
    shuffleChainRaw R π (Finsupp.single σ a) (Finsupp.single τ b) =
      Finsupp.single (shuffleSimplex π σ τ) (a * b * (-1) ^ π.invCount) := by
  have h : shuffleChainRaw R π (Finsupp.single σ a) =
      a • (liftAlong R (S := C(Δ[q], Y)) fun τ => Finsupp.single (shuffleSimplex π σ τ) ((-1 : R) ^ π.invCount)) := by
    show liftAlong R _ (Finsupp.single σ a) = _
    exact liftAlong_single R _ σ a
  rw [h]
  show a • ((liftAlong R (S := C(Δ[q], Y)) fun τ' => Finsupp.single (shuffleSimplex π σ τ') ((-1 : R) ^ π.invCount))
      (Finsupp.single τ b)) = _
  rw [liftAlong_single, smul_smul, Finsupp.smul_single, smul_eq_mul]

/-- 内部未归一化格路求和：对所有格路 `π : LatticePath p q` 求和。不是标准链映射。 -/
def shuffleChain (p q : ℕ) :
    singularChain R X p →ₗ[R] singularChain R Y q →ₗ[R] singularChain R (X × Y) (p + q) :=
  ∑ π : LatticePath p q, shuffleChainRaw R π

theorem shuffleChain_apply_single (p q : ℕ) (σ : C(Δ[p], X)) (τ : C(Δ[q], Y)) (a b : R) :
    shuffleChain R p q (Finsupp.single σ a) (Finsupp.single τ b) =
      ∑ π : LatticePath p q, Finsupp.single (shuffleSimplex π σ τ) (a * b * (-1) ^ π.invCount) := by
  simp [shuffleChain, LinearMap.sum_apply, shuffleChainRaw_single]

theorem shuffleSimplex_mem_right (A : Set X) (B : Set Y) {p q : ℕ} (π : LatticePath p q)
    (σ : C(Δ[p], X)) (τ₀ : C(Δ[q], ↥B)) :
    ∀ u, shuffleSimplex π σ ((⟨Subtype.val, continuous_subtype_val⟩ : C(↥B, Y)).comp τ₀) u ∈
      relativeShuffleSet A B := by
  intro u
  show (σ _, Subtype.val (τ₀ _)) ∈ relativeShuffleSet A B
  exact Set.mem_union_right _ (Set.mem_prod.mpr ⟨Set.mem_univ _, (τ₀ _).2⟩)

theorem shuffleSimplex_mem_left (A : Set X) (B : Set Y) {p q : ℕ} (π : LatticePath p q)
    (σ₀ : C(Δ[p], ↥A)) (τ : C(Δ[q], Y)) :
    ∀ u, shuffleSimplex π ((⟨Subtype.val, continuous_subtype_val⟩ : C(↥A, X)).comp σ₀) τ u ∈
      relativeShuffleSet A B := by
  intro u
  show (Subtype.val (σ₀ _), τ _) ∈ relativeShuffleSet A B
  exact Set.mem_union_left _ (Set.mem_prod.mpr ⟨(σ₀ _).2, Set.mem_univ _⟩)

end RawChain

/-! ## 相对链余核的逐次数描述 -/

section Pointwise

variable (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]

/-- 子空间链在绝对链中的像（逐次数）。 -/
def subspaceSubmodule (A : Set X) (n : ℕ) : Submodule R (singularChain R X n) :=
  LinearMap.range ((subspaceChain R A).f n).hom'

/-- 奇异微分把 `A`-值链的像送进下一次数的像。 -/
theorem subspaceSubmodule_map_le (A : Set X) (n : ℕ) :
    subspaceSubmodule R A (n + 1) ≤
      Submodule.comap (((singularFunctor R).obj (TopCat.of X)).d (n + 1) n).hom'
        (subspaceSubmodule R A n) := by
  refine SetLike.le_def.mpr fun y hy => Submodule.mem_comap.mpr ?_
  obtain ⟨z, hz⟩ := LinearMap.mem_range.mp hy
  subst hz
  refine LinearMap.mem_range.mpr ⟨((singularFunctor R).obj (TopCat.of ↥A)).d (n + 1) n z, ?_⟩
  exact (congrArg (fun u => u z)
    ((subspaceChain R A).comm' (n + 1) n (by simp [ComplexShape.down_Rel]))).symm

/-- 逐次数商上的微分。 -/
def quotientDifferential (A : Set X) (n : ℕ) :
    (singularChain R X (n + 1) ⧸ subspaceSubmodule R A (n + 1)) →ₗ[R]
      (singularChain R X n ⧸ subspaceSubmodule R A n) :=
  Submodule.mapQ _ _ _ (subspaceSubmodule_map_le R A n)

theorem quotientDifferential_eq_mapQ (A : Set X) (n : ℕ) :
    quotientDifferential R A n =
      Submodule.mapQ (subspaceSubmodule R A (n + 1)) (subspaceSubmodule R A n)
        (((singularFunctor R).obj (TopCat.of X)).d (n + 1) n).hom' (subspaceSubmodule_map_le R A n) :=
  rfl

theorem quotientDifferential_sq (A : Set X) (n : ℕ) :
    ModuleCat.ofHom (quotientDifferential R A (n + 1)) ≫ ModuleCat.ofHom (quotientDifferential R A n) = 0 := by
  refine ModuleCat.Hom.ext (LinearMap.ext fun x => ?_)
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have h2 : (((singularFunctor R).obj (TopCat.of X)).d (n + 1) n).hom'
      ((((singularFunctor R).obj (TopCat.of X)).d (n + 1 + 1) (n + 1)).hom' y) = 0 := by
    have h : (((singularFunctor R).obj (TopCat.of X)).d (n + 1) n).hom'
        ((((singularFunctor R).obj (TopCat.of X)).d (n + 1 + 1) (n + 1)).hom' y) =
        ((0 : ((singularFunctor R).obj (TopCat.of X)).X (n + 1 + 1) ⟶
          ((singularFunctor R).obj (TopCat.of X)).X n).hom' y) :=
      congrArg (fun u => u.hom' y)
        (((singularFunctor R).obj (TopCat.of X)).d_comp_d (n + 1 + 1) (n + 1) n)
    rw [h]
    rfl
  show quotientDifferential R A n (quotientDifferential R A (n + 1)
    (Submodule.mkQ (subspaceSubmodule R A (n + 1 + 1)) y)) = 0
  show Submodule.mkQ (subspaceSubmodule R A n)
    ((((singularFunctor R).obj (TopCat.of X)).d (n + 1) n).hom'
      ((((singularFunctor R).obj (TopCat.of X)).d (n + 1 + 1) (n + 1)).hom' y)) = 0
  rw [h2, map_zero]

/-- 逐次数商 `C_n(X) / C_n(A)` 组成的链复形。 -/
def quotientComplex (A : Set X) : ChainComplex (ModuleCat R) ℕ :=
  ChainComplex.of (fun n => ModuleCat.of R (singularChain R X n ⧸ subspaceSubmodule R A n))
    (fun n => ModuleCat.ofHom (quotientDifferential R A n)) (fun n => quotientDifferential_sq R A n)

theorem quotientComplex_d (A : Set X) (n : ℕ) :
    (quotientComplex R A).d (n + 1) n = ModuleCat.ofHom (quotientDifferential R A n) :=
  ChainComplex.of_d _ _ _ n

/-- 商映射 `C(X) → C(X)/C(A)`，是链映射。 -/
def quotientMap (A : Set X) : (singularFunctor R).obj (TopCat.of X) ⟶ quotientComplex R A where
  f n := ModuleCat.ofHom (Submodule.mkQ (subspaceSubmodule R A n))
  comm' i j hij := by
    have hi : j + 1 = i := by simpa only [ComplexShape.down_Rel] using hij
    subst hi
    rw [quotientComplex_d]
    refine ModuleCat.Hom.ext (LinearMap.ext fun x => ?_)
    show quotientDifferential R A j (Submodule.mkQ (subspaceSubmodule R A (j + 1)) x) =
      Submodule.mkQ (subspaceSubmodule R A j)
        ((((singularFunctor R).obj (TopCat.of X)).d (j + 1) j).hom' x)
    rfl

theorem quotientMap_comp (A : Set X) : (subspaceChain R A) ≫ quotientMap R A = 0 := by
  refine HomologicalComplex.Hom.ext (funext fun n => ?_)
  show ((subspaceChain R A).f n ≫ (quotientMap R A).f n) = 0
  refine ModuleCat.Hom.ext (LinearMap.ext fun x => ?_)
  show Submodule.mkQ (subspaceSubmodule R A n) (((subspaceChain R A).f n).hom' x) = 0
  exact (mkQ_eq_zero _ _).mpr (LinearMap.mem_range.mpr ⟨x, rfl⟩)

/-- 投影 `singularPairProj` 的核包含于子空间链的像（逐次数）。 -/
theorem singularPairProj_ker_le_range (A : Set X) (n : ℕ) (x : singularChain R X n)
    (hx : ((singularPairProj R A).f n).hom' x = 0) : ∃ z, ((subspaceChain R A).f n).hom' z = x := by
  have h1 : ((cokernel.desc (subspaceChain R A) (quotientMap R A) (quotientMap_comp R A)).f n).hom'
      (((singularPairProj R A).f n).hom' x) = Submodule.mkQ (subspaceSubmodule R A n) x := by
    have h := congrArg (fun u : (singularFunctor R).obj (TopCat.of X) ⟶ quotientComplex R A => (u.f n).hom' x)
      (cokernel.π_desc (subspaceChain R A) (quotientMap R A) (quotientMap_comp R A))
    simp only [HomologicalComplex.comp_f] at h
    exact h
  rw [hx, map_zero] at h1
  refine LinearMap.mem_range.mp ((mkQ_eq_zero _ _).mp h1.symm)

theorem subspaceChain_apply_single (A : Set X) (n : ℕ) (ρ : C(Δ[n], ↥A)) (s : R) :
    ((subspaceChain R A).f n).hom' (Finsupp.single ρ s) =
      Finsupp.single ((⟨Subtype.val, continuous_subtype_val⟩ : C(↥A, X)).comp ρ) s := by
  unfold subspaceChain singularFunctor
  try simp only [AlternatingFaceMapComplex.map_f]
  show Finsupp.lmapDomain R R _ (Finsupp.single ρ s) = _
  rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  rfl

theorem singularPairProj_apply_subspaceChain (A : Set X) (n : ℕ)
    (x : ↑(((singularFunctor R).obj (TopCat.of ↥A)).X n)) :
    ((singularPairProj R A).f n).hom' (((subspaceChain R A).f n).hom' x) = 0 :=
  congrArg (fun u : (singularFunctor R).obj (TopCat.of ↥A) ⟶ (singularPair R A) => (u.f n).hom' x)
    (cokernel.condition _)

/-- 投影 `singularPairProj` 的核恰为子空间链的像（逐次数）。 -/
theorem singularPairProj_ker_eq_range (A : Set X) (n : ℕ) :
    LinearMap.ker ((singularPairProj R A).f n).hom' = LinearMap.range ((subspaceChain R A).f n).hom' := by
  refine Submodule.ext fun x => ⟨fun hx => LinearMap.mem_range.mp
      (singularPairProj_ker_le_range R A n x (LinearMap.mem_ker.mp hx)), fun hx => ?_⟩
  obtain ⟨z, hz⟩ := LinearMap.mem_range.mp hx
  rw [← hz]
  exact LinearMap.mem_ker.mpr (singularPairProj_apply_subspaceChain R A n z)

/-- 像落在相对集 `C` 内的单形在相对链中为零。 -/
theorem singularPairProj_single_of_mem (C : Set X) (n : ℕ) (ρ : C(Δ[n], X)) (hρ : ∀ u, ρ u ∈ C)
    (s : R) : ((singularPairProj R C).f n).hom' (Finsupp.single ρ s) = 0 := by
  let ρ' : C(Δ[n], ↥C) := ⟨fun u => ⟨ρ u, hρ u⟩, Continuous.subtype_mk ρ.2 fun u => hρ u⟩
  have eρ : ((⟨Subtype.val, continuous_subtype_val⟩ : C(↥C, X)).comp ρ') = ρ := by
    ext u
    rfl
  have e : (((subspaceChain R C).f n).hom' (Finsupp.single ρ' s)) = Finsupp.single ρ s := by
    rw [subspaceChain_apply_single R C n ρ' s, eρ]
  rw [← e]
  exact singularPairProj_apply_subspaceChain R C n _

theorem singularPairProj_surjective (A : Set X) (n : ℕ) :
    Function.Surjective ((singularPairProj R A).f n).hom' :=
  (ModuleCat.epi_iff_surjective _).mp inferInstance

end Pointwise

/-! ## 下降到相对链的 shuffle 乘积 -/

section Relative

variable (R : Type) [CommRing R] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- 右因子取自 `B`-值子空间链时，乘积链在相对链中的投影为零。 -/
theorem shuffleChain_comp_subspaceChain_right (A : Set X) (B : Set Y) (p q : ℕ)
    (c : singularChain R X p) (z : singularChain R ↥B q) :
    ((singularPairProj R (relativeShuffleSet A B)).f (p + q)).hom'
      (shuffleChain R p q c (((subspaceChain R B).f q).hom' z)) = 0 := by
  have key : ∀ (σ : C(Δ[p], X)) (τ₀ : C(Δ[q], ↥B)) (a b : R),
      ((singularPairProj R (relativeShuffleSet A B)).f (p + q)).hom'
        (shuffleChain R p q (Finsupp.single σ a)
          (((subspaceChain R B).f q).hom' (Finsupp.single τ₀ b))) = 0 := by
    intro σ τ₀ a b
    rw [subspaceChain_apply_single R B q τ₀ b, shuffleChain_apply_single, map_sum]
    refine Finset.sum_eq_zero fun π _ => ?_
    exact singularPairProj_single_of_mem R (relativeShuffleSet A B) (p + q) _
      (shuffleSimplex_mem_right A B π σ τ₀) _
  obtain ⟨W, hW⟩ : ∃ W : singularChain R X p →ₗ[R] singularChain R ↥B q →ₗ[R]
      ↑((singularPair R (relativeShuffleSet A B)).X (p + q)),
      W = precomp2 ((subspaceChain R B).f q).hom'
        (postcomp2 ((singularPairProj R (relativeShuffleSet A B)).f (p + q)).hom'
          (shuffleChain R p q)) :=
    ⟨_, rfl⟩
  have hWz : W = 0 :=
    linearMap_ext_single W fun σ a => linearMap_ext_single _ fun τ₀ b => by
      rw [hW]
      show ((singularPairProj R (relativeShuffleSet A B)).f (p + q)).hom'
        (shuffleChain R p q (Finsupp.single σ a) (((subspaceChain R B).f q).hom' (Finsupp.single τ₀ b))) = 0
      exact key σ τ₀ a b
  have h0 : ((singularPairProj R (relativeShuffleSet A B)).f (p + q)).hom'
      (shuffleChain R p q c (((subspaceChain R B).f q).hom' z)) = W c z := by
    rw [hW]
    rfl
  rw [h0, hWz]
  rfl

/-- 左因子取自 `A`-值子空间链时，乘积链在相对链中的投影为零。 -/
theorem shuffleChain_comp_subspaceChain_left (A : Set X) (B : Set Y) (p q : ℕ)
    (w : singularChain R ↥A p) (c : singularChain R Y q) :
    ((singularPairProj R (relativeShuffleSet A B)).f (p + q)).hom'
      (shuffleChain R p q (((subspaceChain R A).f p).hom' w) c) = 0 := by
  have key : ∀ (σ₀ : C(Δ[p], ↥A)) (τ : C(Δ[q], Y)) (a b : R),
      ((singularPairProj R (relativeShuffleSet A B)).f (p + q)).hom'
        (shuffleChain R p q (((subspaceChain R A).f p).hom' (Finsupp.single σ₀ a))
          (Finsupp.single τ b)) = 0 := by
    intro σ₀ τ a b
    rw [subspaceChain_apply_single R A p σ₀ a, shuffleChain_apply_single, map_sum]
    refine Finset.sum_eq_zero fun π _ => ?_
    exact singularPairProj_single_of_mem R (relativeShuffleSet A B) (p + q) _
      (shuffleSimplex_mem_left A B π σ₀ τ) _
  obtain ⟨W, hW⟩ : ∃ W : singularChain R ↥A p →ₗ[R] singularChain R Y q →ₗ[R]
      ↑((singularPair R (relativeShuffleSet A B)).X (p + q)),
      W = precomp1 ((subspaceChain R A).f p).hom'
        (postcomp2 ((singularPairProj R (relativeShuffleSet A B)).f (p + q)).hom'
          (shuffleChain R p q)) :=
    ⟨_, rfl⟩
  have hWz : W = 0 :=
    linearMap_ext_single W fun σ₀ a => linearMap_ext_single _ fun τ b => by
      rw [hW]
      show ((singularPairProj R (relativeShuffleSet A B)).f (p + q)).hom'
        (shuffleChain R p q (((subspaceChain R A).f p).hom' (Finsupp.single σ₀ a)) (Finsupp.single τ b)) = 0
      exact key σ₀ τ a b
  have h0 : ((singularPairProj R (relativeShuffleSet A B)).f (p + q)).hom'
      (shuffleChain R p q (((subspaceChain R A).f p).hom' w) c) = W w c := by
    rw [hW]
    rfl
  rw [h0, hWz]
  rfl

/-- 链层面乘积经投影后关于第二变量的下降条件。 -/
theorem relativeShuffle_cond_right (A : Set X) (B : Set Y) (p q : ℕ) :
    ∀ x : singularChain R X p, ∀ y : singularChain R Y q, ((singularPairProj R B).f q).hom' y = 0 →
      (postcomp2 ((singularPairProj R (relativeShuffleSet A B)).f (p + q)).hom'
        (shuffleChain R p q)) x y = 0 := by
  intro x y hy
  obtain ⟨z, rfl⟩ := singularPairProj_ker_le_range R B q y hy
  exact shuffleChain_comp_subspaceChain_right R A B p q x z

/-- 关于第一变量的下降条件（第二变量已下降）。 -/
theorem relativeShuffle_cond_left (A : Set X) (B : Set Y) (p q : ℕ) (x : singularChain R X p)
    (y : ↑((singularPair R B).X q)) (hx : ((singularPairProj R A).f p).hom' x = 0) :
    ((LinearMap.flip (descendBilinearLi ((singularPairProj R B).f q).hom' (singularPairProj_surjective R B q)
      (postcomp2 ((singularPairProj R (relativeShuffleSet A B)).f (p + q)).hom'
        (shuffleChain R p q))
      (relativeShuffle_cond_right R A B p q))) y) x = 0 := by
  obtain ⟨w, rfl⟩ := singularPairProj_ker_le_range R A p x hx
  obtain ⟨y', hy'⟩ := singularPairProj_surjective R B q y
  rw [← hy', LinearMap.flip_apply, descendBilinearLi_apply, postcomp2_apply]
  exact shuffleChain_comp_subspaceChain_left R A B p q w y'

/-- 相对奇异链的未归一化格路构造（横步先于纵步的逆序计数；并非标准链映射）：
`C_p(X, A) →ₗ C_q(Y, B) →ₗ C_{p+q}(X × Y, A × Y ∪ X × B)`。
链层面乘积 `shuffleChain` 经 `singularPairProj` 投影后，依次沿 `singularPairProj B`、`singularPairProj A`
的余核下降到两输入的相对链。 -/
def relativeShuffleReverse (A : Set X) (B : Set Y) (p q : ℕ) :
    ((singularPair R A).X p) →ₗ[R] ((singularPair R B).X q) →ₗ[R]
      ((singularPair R ((A ×ˢ (Set.univ : Set Y)) ∪ ((Set.univ : Set X) ×ˢ B))).X (p + q)) :=
  LinearMap.flip
    (descendBilinearLi ((singularPairProj R A).f p).hom' (singularPairProj_surjective R A p)
      (LinearMap.flip
        (descendBilinearLi ((singularPairProj R B).f q).hom' (singularPairProj_surjective R B q)
          (postcomp2 ((singularPairProj R (relativeShuffleSet A B)).f (p + q)).hom'
            (shuffleChain R p q))
          (relativeShuffle_cond_right R A B p q)))
      (fun y x hx => relativeShuffle_cond_left R A B p q x y hx))

/-- 在生成元上的显式公式：对每条格路取乘积单形、乘 Koszul 符号，再投影到相对链。 -/
theorem relativeShuffleReverse_apply_single (A : Set X) (B : Set Y) (p q : ℕ) (σ : C(Δ[p], X))
    (τ : C(Δ[q], Y)) (a b : R) :
    relativeShuffleReverse R A B p q (((singularPairProj R A).f p).hom' (Finsupp.single σ a))
      (((singularPairProj R B).f q).hom' (Finsupp.single τ b)) =
      ∑ π : LatticePath p q, ((singularPairProj R (relativeShuffleSet A B)).f (p + q)).hom'
        (Finsupp.single (shuffleSimplex π σ τ) (a * b * (-1) ^ π.invCount)) := by
  simp only [relativeShuffleReverse, LinearMap.flip_apply, descendBilinearLi_apply, postcomp2_apply,
    shuffleChain_apply_single, map_sum]
  rfl


/-- The standard oriented Eilenberg–Zilber product, Pardon Remark 4.2.2.
The old raw horizontal-before-vertical sign must be multiplied by `(-1)^(p*q)`.
This convention leaves the homotopy-diagram lattice-path count untouched. -/
def relativeShuffle (A : Set X) (B : Set Y) (p q : ℕ) :
    ((singularPair R A).X p) →ₗ[R] ((singularPair R B).X q) →ₗ[R]
      ((singularPair R ((A ×ˢ (Set.univ : Set Y)) ∪ ((Set.univ : Set X) ×ˢ B))).X (p + q)) :=
  (-1 : R) ^ (p*q) • relativeShuffleReverse R A B p q

/-- The formerly corrected product is definitionally the standard public product. -/
theorem relativeShuffle_eq_normalizedReverse (A : Set X) (B : Set Y) (p q : ℕ) :
    relativeShuffle R A B p q = (-1 : R) ^ (p*q) • relativeShuffleReverse R A B p q := rfl

/-- Standard oriented product on actual projected simplices. -/
theorem relativeShuffle_apply_single (A : Set X) (B : Set Y) (p q : ℕ) (σ : C(Δ[p], X))
    (τ : C(Δ[q], Y)) (a b : R) :
    relativeShuffle R A B p q (((singularPairProj R A).f p).hom' (Finsupp.single σ a))
      (((singularPairProj R B).f q).hom' (Finsupp.single τ b)) =
      ∑ π : LatticePath p q, ((singularPairProj R (relativeShuffleSet A B)).f (p + q)).hom'
        (Finsupp.single (shuffleSimplex π σ τ) (a * b * (-1) ^ (p*q + π.invCount))) := by
  change ((-1 : R) ^ (p*q)) •
    (relativeShuffleReverse R A B p q (((singularPairProj R A).f p).hom' (Finsupp.single σ a))
      (((singularPairProj R B).f q).hom' (Finsupp.single τ b))) = _
  rw [relativeShuffleReverse_apply_single, Finset.smul_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  refine (map_smul ((singularPairProj R (relativeShuffleSet A B)).f (p+q)).hom'
    ((-1 : R)^(p*q))
    (Finsupp.single (shuffleSimplex π σ τ) (a*b*(-1)^π.invCount))).symm.trans ?_
  rw [Finsupp.smul_single, smul_eq_mul, pow_add]
  congr 2 <;> ring

end Relative

/-! ## 诱导的相对链映射与待证命题 -/

section Maps

/-- 连续映射 `f : X → X'` 在子空间上的限制 `↥A → ↥A'`。 -/
def restrictMap {X X' : Type} [TopologicalSpace X] [TopologicalSpace X'] (f : C(X, X')) (A : Set X)
    (A' : Set X') (h : Set.MapsTo f A A') : TopCat.of ↥A ⟶ TopCat.of ↥A' :=
  ⟨fun x : ↥A => ⟨f x, h x.2⟩,
    Continuous.subtype_mk (f.2.comp continuous_subtype_val) fun x : ↥A => h x.2⟩

/-- 子空间链映射与 `(singularFunctor R).map f` 交换（自然性）。 -/
theorem subspaceChain_comp (R : Type) [CommRing R] {X X' : Type} [TopologicalSpace X] [TopologicalSpace X']
    (f : C(X, X')) (A : Set X) (A' : Set X') (h : Set.MapsTo f A A') :
    (subspaceChain R A) ≫ (singularFunctor R).map (X := TopCat.of X) (Y := TopCat.of X') f =
      (singularFunctor R).map (X := TopCat.of ↥A) (Y := TopCat.of ↥A') (restrictMap f A A' h) ≫
        (subspaceChain R A') := by
  have hsA : subspaceChain R A =
      (singularFunctor R).map (X := TopCat.of ↥A) (Y := TopCat.of X)
        (⟨Subtype.val, continuous_subtype_val⟩ : C(↥A, X)) := rfl
  have hsA' : subspaceChain R A' =
      (singularFunctor R).map (X := TopCat.of ↥A') (Y := TopCat.of X')
        (⟨Subtype.val, continuous_subtype_val⟩ : C(↥A', X')) := rfl
  have hi : ((⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of ↥A ⟶ TopCat.of X) ≫
      (f : TopCat.of X ⟶ TopCat.of X')) =
      (restrictMap f A A' h) ≫
      (⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of ↥A' ⟶ TopCat.of X') := by
    ext x
    rfl
  rw [hsA, hsA', ← Functor.map_comp, ← Functor.map_comp, hi]

/-- 连续映射 `f : X → X'`（`f(A) ⊆ A'`）诱导的相对链映射。 -/
def relativeChainMap (R : Type) [CommRing R] {X X' : Type} [TopologicalSpace X] [TopologicalSpace X']
    (A : Set X) (A' : Set X') (f : C(X, X')) (h : Set.MapsTo f A A') (n : ℕ) :
    ↑((singularPair R A).X n) →ₗ[R] ↑((singularPair R A').X n) :=
  ((cokernel.desc (subspaceChain R A)
    ((singularFunctor R).map (X := TopCat.of X) (Y := TopCat.of X') f ≫ singularPairProj R A')
    (by
      have hc : (subspaceChain R A') ≫ (singularPairProj R A') = 0 := cokernel.condition _
      rw [← Category.assoc, subspaceChain_comp R f A A' h, Category.assoc, hc, comp_zero])).f n).hom'

/-- 乘积映射把相对集 `A × Y ∪ X × B` 送进 `A' × Y' ∪ X' × B'`。 -/
theorem relativeShuffleSet_mapsTo {X Y X' Y' : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace X'] [TopologicalSpace Y'] {A : Set X} {B : Set Y} {A' : Set X'} {B' : Set Y'}
    (f : C(X, X')) (g : C(Y, Y')) (hA : Set.MapsTo f A A') (hB : Set.MapsTo g B B') :
    Set.MapsTo (ContinuousMap.prodMap f g) (relativeShuffleSet A B) (relativeShuffleSet A' B') := by
  intro z hz
  obtain ⟨x, y⟩ := z
  rw [relativeShuffleSet] at hz
  rcases hz with hx | hx
  · show ((f x, g y) ∈ A' ×ˢ (Set.univ : Set Y')) ∨ _
    exact Or.inl (Set.mem_prod.mpr ⟨hA hx.1, Set.mem_univ _⟩)
  · show _ ∨ ((f x, g y) ∈ (Set.univ : Set X') ×ˢ B')
    exact Or.inr (Set.mem_prod.mpr ⟨Set.mem_univ _, hB hx.2⟩)

/-- 交换因子把相对集 `A × Y ∪ X × B` 送进 `B × X ∪ Y × A`。 -/
theorem relativeShuffleSet_swap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (A : Set X) (B : Set Y) :
    Set.MapsTo (⟨Prod.swap, continuous_prod_mk.mpr ⟨continuous_snd, continuous_fst⟩⟩ : C(X × Y, Y × X))
      (relativeShuffleSet A B) (relativeShuffleSet B A) := by
  intro z hz
  obtain ⟨x, y⟩ := z
  rw [relativeShuffleSet] at hz
  show ((y, x) ∈ B ×ˢ (Set.univ : Set X)) ∨ ((y, x) ∈ (Set.univ : Set Y) ×ˢ A)
  rcases hz with hx | hx
  · exact Or.inr (Set.mem_prod.mpr ⟨Set.mem_univ _, hx.1⟩)
  · exact Or.inl (Set.mem_prod.mpr ⟨hx.2, Set.mem_univ _⟩)

/-- 同一类型之间的恒等转运（次数指标改写用）。 -/
def relCast (R : Type) [CommRing R] {M N : ModuleCat R} (h : M = N) : ↑M →ₗ[R] ↑N :=
  (eqToHom h).hom'

end Maps

/-! ## 待证命题 -/

/-- **Leibniz 律**（Pardon A.7.2 中 shuffle 乘积的微分公式，逐次数值形式）：
`∂(a × b) = ∂a × b + (-1)^p a × ∂b`，其中 `p` 为 `a` 的次数。
次数转运（`p + 1 + q` 与 `p + q + 1`）由 `relCast` 显式给出；逐一处理 `p = 0` 与 `q = 0`。 -/
def RelativeShuffleLeibniz (R : Type) [CommRing R] : Prop :=
  ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (A : Set X) (B : Set Y),
    (∀ (p q : ℕ) (a : ↑((singularPair R A).X (p + 1))) (b : ↑((singularPair R B).X (q + 1))),
        ((singularPair R (relativeShuffleSet A B)).d (p + 1 + (q + 1)) (p + 1 + q)).hom'
          (relativeShuffle R A B (p + 1) (q + 1) a b)
        = (relCast R (congrArg (singularPair R ((A ×ˢ (Set.univ : Set Y)) ∪ ((Set.univ : Set X) ×ˢ B))).X
              ((Nat.add_assoc p q 1).symm.trans (Nat.add_right_comm p 1 q).symm))
            (relativeShuffle R A B p (q + 1) (((singularPair R A).d (p + 1) p).hom' a) b) :
            ↑((singularPair R ((A ×ˢ (Set.univ : Set Y)) ∪ ((Set.univ : Set X) ×ˢ B))).X (p + 1 + q)))
          + (-1 : R) ^ (p + 1) •
            relativeShuffle R A B (p + 1) q a (((singularPair R B).d (q + 1) q).hom' b))
    ∧ (∀ (q : ℕ) (a : ↑((singularPair R A).X 0)) (b : ↑((singularPair R B).X (q + 1))),
        ((singularPair R (relativeShuffleSet A B)).d (0 + (q + 1)) (0 + q)).hom'
          (relativeShuffle R A B 0 (q + 1) a b)
        = relativeShuffle R A B 0 q a (((singularPair R B).d (q + 1) q).hom' b))
    ∧ (∀ (p : ℕ) (a : ↑((singularPair R A).X (p + 1))) (b : ↑((singularPair R B).X 0)),
        ((singularPair R (relativeShuffleSet A B)).d (p + 1 + 0) p).hom'
          (relativeShuffle R A B (p + 1) 0 a b)
        = relCast R (congrArg (singularPair R ((A ×ˢ (Set.univ : Set Y)) ∪ ((Set.univ : Set X) ×ˢ B))).X (Nat.add_zero p))
            (relativeShuffle R A B p 0 (((singularPair R A).d (p + 1) p).hom' a) b))

/-- **自然性**（Pardon 4.2.2）：连续映射 `f : X → X'`、`g : Y → Y'`（`f(A) ⊆ A'`、`g(B) ⊆ B'`）诱导的
相对链映射与 shuffle 乘积交换。 -/
def RelativeShuffleNaturality (R : Type) [CommRing R] : Prop :=
  ∀ {X Y X' Y' : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X'] [TopologicalSpace Y'],
    ∀ (A : Set X) (B : Set Y) (A' : Set X') (B' : Set Y') (f : C(X, X')) (g : C(Y, Y'))
      (hA : Set.MapsTo f A A') (hB : Set.MapsTo g B B') (p q : ℕ)
      (a : ↑((singularPair R A).X p)) (b : ↑((singularPair R B).X q)),
    relativeChainMap R (relativeShuffleSet A B) (relativeShuffleSet A' B') (ContinuousMap.prodMap f g)
      (relativeShuffleSet_mapsTo f g hA hB) (p + q) (relativeShuffle R A B p q a b)
      = relativeShuffle R A' B' p q (relativeChainMap R A A' f hA p a) (relativeChainMap R B B' g hB q b)

/-- **交换律**（Pardon (4.2.2)）：交换因子给出 `b × a = (-1)^(p q) · swap(a × b)`。 -/
def RelativeShuffleSymmetry (R : Type) [CommRing R] : Prop :=
  ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (A : Set X) (B : Set Y) (p q : ℕ)
    (a : ↑((singularPair R A).X p)) (b : ↑((singularPair R B).X q)),
    relativeChainMap R (relativeShuffleSet A B) (relativeShuffleSet B A)
      (⟨Prod.swap, continuous_prod_mk.mpr ⟨continuous_snd, continuous_fst⟩⟩ : C(X × Y, Y × X))
      (relativeShuffleSet_swap A B) (p + q) (relativeShuffle R A B p q a b)
      = (-1 : R) ^ (p * q) • relCast R
          (congrArg (singularPair R (relativeShuffleSet B A)).X (Nat.add_comm q p))
          (relativeShuffle R B A q p b a)


end
