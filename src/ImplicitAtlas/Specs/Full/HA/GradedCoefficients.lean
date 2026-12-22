/-
HA01 · Pardon, Appendix A: Conventions A.0.1–4, A.1.1–2, A.2.1 (pp. 113–117).
一般系数、ℤ/2-分次与 Koszul 符号、移次与截断、有限列总复形、锥、逐对象拟同构、
奇微分/偶链映射、超张量 / Hom / 交换符号与作用符号、K-预层取值于复形、单点茎、
有理特化到 PhaseOne 的 `KPresheaf` 的桥接。局部紧 Hausdorff 仅在需要处出现 (A.0.1)。

SPEC 卡：只给定义与陈述；不断言待证结论、不证明数学命题、不加 axiom。
-/
import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.CoefficientMap

open CategoryTheory CategoryTheory.Limits

noncomputable section

namespace ImplicitAtlas.Full.HA

/-! ## A.0.3 ℤ/2-分次与 Koszul 符号 -/

/-- 整数次数的奇偶 (mod 2)。奇偶分次 **不能** 总设成次数 mod 2 (Pardon A.0.3)。 -/
def parityOf (i : ℤ) : ZMod 2 := (i : ZMod 2)

theorem parityOf_succ (i : ℤ) : parityOf (i + 1) = parityOf i + 1 := by
  simp [parityOf]

theorem parityOf_neg_one : parityOf (-1) = (1 : ZMod 2) := by decide

/-- `exchangeSign R a b = (-1)^{a·b}`：超对称括号里的交换符号。 -/
def exchangeSign (R : Type) [CommRing R] (a b : ZMod 2) : R :=
  if a = 1 ∧ b = 1 then (-1 : R) else 1

theorem isUnit_exchangeSign (R : Type) [CommRing R] (a b : ZMod 2) : IsUnit (exchangeSign R a b) := by
  unfold exchangeSign
  split <;> simp

/-- ℤ/2-分次 R-模 (对象部分)。 -/
abbrev GradedModuleCat (R : Type) [CommRing R] := ZMod 2 → ModuleCat R

/-- 超张量积 `(A ⊗ B)_c := A_0 ⊗ B_c ⊕ A_1 ⊗ B_{c+1}`。 -/
def superTensorObj {R : Type} [CommRing R] (A B : GradedModuleCat R) (c : ZMod 2) : ModuleCat R :=
  biprod (ModuleCat.of R (TensorProduct R ↥(A 0) ↥(B c)))
    (ModuleCat.of R (TensorProduct R ↥(A 1) ↥(B (c + 1))))

/-- 超张量映射 `(f ⊗ g)(a ⊗ b) = (-1)^{|g||a|} f(a) ⊗ g(b)`；
`εg` 是 g 的奇偶，`εa` 是被作用元素的奇偶。 -/
def superTensorMap {R : Type} [CommRing R] {A B C D : ModuleCat R}
    (εg εa : ZMod 2) (f : A ⟶ B) (g : C ⟶ D) :
    ModuleCat.of R (TensorProduct R ↥A ↥C) ⟶ ModuleCat.of R (TensorProduct R ↥B ↥D) :=
  ModuleCat.ofHom (exchangeSign R εg εa • TensorProduct.map f.hom g.hom)

/-- 超交换 `A ⊗ B ≅ B ⊗ A`，`a ⊗ b ↦ (-1)^{|a||b|} b ⊗ a`。 -/
def superFlip {R : Type} [CommRing R] (A B : ModuleCat.{0} R) (εa εb : ZMod 2) :
    ModuleCat.of R (TensorProduct R ↥A ↥B) ⟶ ModuleCat.of R (TensorProduct R ↥B ↥A) :=
  ModuleCat.ofHom (exchangeSign R εa εb •
    TensorProduct.lift (LinearMap.flip (TensorProduct.mk R ↥B ↥A)))

/-- 作用 `(A → B) ⊗ A → B`，`f ⊗ a ↦ f(a)` (A.0.3: "fix Hom(A,B) ⊗ A → B as f ⊗ a ↦ f(a)")。 -/
def superEval {R : Type} [CommRing R] (A B : ModuleCat.{0} R) :
    ModuleCat.of R (TensorProduct R (↥A →ₗ[R] ↥B) ↥A) ⟶ B :=
  ModuleCat.ofHom (TensorProduct.lift (LinearMap.id : (↥A →ₗ[R] ↥B) →ₗ[R] ↥A →ₗ[R] ↥B))

/-- 陈述：交换符号在纯张量上的取值 (待证)。 -/
def SuperFlipPureTensor (R : Type) [CommRing R] : Prop :=
  ∀ (A B : ModuleCat.{0} R) (εa εb : ZMod 2) (a : ↥A) (b : ↥B),
    superFlip A B εa εb (TensorProduct.tmul R a b) =
      exchangeSign R εa εb • TensorProduct.tmul R b a

/-- 陈述：作用在纯张量上的取值 (待证)。 -/
def SuperEvalPureTensor (R : Type) [CommRing R] : Prop :=
  ∀ (A B : ModuleCat.{0} R) (f : ↥A →ₗ[R] ↥B) (a : ↥A),
    superEval A B (TensorProduct.tmul R f a) = f a

/-- 双分次 (ℤ, ℤ/2) 预复形：`X^i_ε`，微分总为奇 (`d : X^i_ε → X^{i+1}_{ε+1}`)。 -/
structure BigradedComplex (R : Type) [CommRing R] where
  X : ℤ → ZMod 2 → ModuleCat R
  d : ∀ (i : ℤ) (ε : ZMod 2), X i ε ⟶ X (i + 1) (ε + 1)
  d_squared : ∀ (i : ℤ) (ε : ZMod 2), d i ε ≫ d (i + 1) (ε + 1) = 0

/-- 双分次映射，链映射总为偶：`f^i_ε : X^i_ε → Y^i_ε`。 -/
structure BigradedArrow (R : Type) [CommRing R] (F G : BigradedComplex R) where
  app : ∀ (i : ℤ) (ε : ZMod 2), F.X i ε ⟶ G.X i ε
  naturality : ∀ (i : ℤ) (ε : ZMod 2), F.d i ε ≫ app (i + 1) (ε + 1) = app i ε ≫ G.d i ε

/-! ## A.0.2 上链复形、移次、截断、零调、拟同构 -/

/-- 整数上链复形 (取值于 R-模)。 -/
abbrev ComplexOf (R : Type) [CommRing R] := CochainComplex (ModuleCat.{0} R) ℤ

/-- `(-1)^n ∈ R`，用于移次微分符号。 -/
def shiftSign (R : Type) [CommRing R] (n : ℤ) : R := if parityOf n = 0 then (1 : R) else (-1 : R)

theorem shiftSign_neg_one (R : Type) [CommRing R] : shiftSign R (-1) = (-1 : R) := by
  simp only [shiftSign, parityOf_neg_one]
  rw [if_neg (by decide : ¬ (1 : ZMod 2) = 0)]

theorem shiftSign_one (R : Type) [CommRing R] : shiftSign R 1 = (-1 : R) := by
  simp only [shiftSign, parityOf]
  rw [if_neg (by decide : ¬ ((1 : ℤ) : ZMod 2) = 0)]

/-- 数乘自同态 `x ↦ r • x`。 -/
abbrev scalarHom {R : Type} [CommRing R] (r : R) (M : ModuleCat R) : M ⟶ M :=
  ModuleCat.ofHom
    { toFun := fun x => r • x, map_add' := by intro a b; simp,
      map_smul' := by intro c a; simp [smul_smul, mul_comm] }

theorem scalarHom_apply {R : Type} [CommRing R] (r : R) (M : ModuleCat R) (x : ↥M) :
    scalarHom r M x = r • x := rfl

theorem scalarHom_hom_apply {R : Type} [CommRing R] (r : R) (M : ModuleCat R) (x : ↥M) :
    (scalarHom r M).hom x = r • x := rfl

/-- `scalarHom` 在 `ModuleCat.Hom.hom` 形式下的逐元素公式（`simp` 归一后的形状）。 -/
theorem scalarHom_Mhom_apply {R : Type} [CommRing R] (r : R) (M : ModuleCat R) (x : ↥M) :
    ModuleCat.Hom.hom (scalarHom r M) x = r • x := rfl

theorem homNeg_apply {R : Type} [CommRing R] {M N : ModuleCat R} (f : M ⟶ N) (x : ↥M) :
    (-f) x = -(f x) := rfl

theorem homAdd_apply {R : Type} [CommRing R] {M N : ModuleCat R} (f g : M ⟶ N) (x : ↥M) :
    (f + g) x = f x + g x := rfl

/-- 移次 `(C[n])^i = C^{i+n}`，微分取标准符号 `d_{C[n]} = (-1)^n · d_C`。 -/
def shiftComplex {R : Type} [CommRing R] (C : ComplexOf R) (n : ℤ) : ComplexOf R :=
  CochainComplex.of (fun i => C.X (i + n))
    (fun i => C.d (i + n) (i + 1 + n) ≫ scalarHom (shiftSign R n) (C.X (i + 1 + n)))
    (fun i => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      have h : ∀ y : C.X (i + n), C.d (i + 1 + n) (i + 1 + 1 + n) (C.d (i + n) (i + 1 + n) y) = 0 :=
        fun y => congrArg (fun f : C.X (i + n) ⟶ C.X (i + 1 + 1 + n) => f y)
          (C.d_comp_d (i + n) (i + 1 + n) (i + 1 + 1 + n))
      simp [ModuleCat.comp_apply, scalarHom_apply, map_smul, h])

theorem shiftComplex_X {R : Type} [CommRing R] (C : ComplexOf R) (n i : ℤ) :
    (shiftComplex C n).X i = C.X (i + n) := rfl

theorem shiftComplex_d {R : Type} [CommRing R] (C : ComplexOf R) (n i : ℤ) :
    (shiftComplex C n).d i (i + 1) =
      C.d (i + n) (i + 1 + n) ≫ scalarHom (shiftSign R n) (C.X (i + 1 + n)) :=
  CochainComplex.of_d _ _ _ i

/-- 移次链映射。 -/
def shiftMap {R : Type} [CommRing R] {C D : ComplexOf R} (u : C ⟶ D) (n : ℤ) :
    shiftComplex C n ⟶ shiftComplex D n where
  f i := u.f (i + n)
  comm' := by
    intro i j h
    rw [ComplexShape.up_Rel] at h
    subst h
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rw [shiftComplex_d, shiftComplex_d]
    simp only [ModuleCat.comp_apply]
    show scalarHom (shiftSign R n) (D.X (i + 1 + n)) (D.d (i + n) (i + 1 + n) (u.f (i + n) x)) =
      u.f (i + 1 + n) (scalarHom (shiftSign R n) (C.X (i + 1 + n)) (C.d (i + n) (i + 1 + n) x))
    rw [scalarHom_apply, scalarHom_apply, map_smul]
    have hc : D.d (i + n) (i + 1 + n) (u.f (i + n) x) =
        u.f (i + 1 + n) (C.d (i + n) (i + 1 + n) x) :=
      congrArg (fun f : C.X (i + n) ⟶ D.X (i + 1 + n) => f x) (u.comm (i + n) (i + 1 + n))
    rw [hc]

theorem shiftMap_id {R : Type} [CommRing R] (C : ComplexOf R) (n : ℤ) :
    shiftMap (𝟙 C) n = 𝟙 (shiftComplex C n) :=
  HomologicalComplex.hom_ext _ _ fun _ => rfl

theorem shiftMap_comp {R : Type} [CommRing R] {C D E : ComplexOf R} (u : C ⟶ D) (v : D ⟶ E) (n : ℤ) :
    shiftMap (u ≫ v) n = shiftMap u n ≫ shiftMap v n :=
  HomologicalComplex.hom_ext _ _ fun _ => rfl

/-- 良好截断 `τ_{≥ i} C` (复用 Mathlib)。 -/
abbrev truncGEComplex {R : Type} [CommRing R] (C : ComplexOf R) (i : ℤ) : ComplexOf R := C.truncGE i

/-- 良好截断 `τ_{≤ i} C` (复用 Mathlib)。 -/
abbrev truncLEComplex {R : Type} [CommRing R] (C : ComplexOf R) (i : ℤ) : ComplexOf R := C.truncLE i

/-- 在次数 q 处零调：闭链都可打回原像。 -/
def AcyclicAt {R : Type} [CommRing R] (C : ComplexOf R) (q : ℤ) : Prop :=
  ∀ z : C.X q, C.d q (q + 1) z = 0 → ∃ y : C.X (q - 1), C.d (q - 1) q y = z

/-- 零调复形。 -/
def Acyclic {R : Type} [CommRing R] (C : ComplexOf R) : Prop := ∀ q, AcyclicAt C q

/-- 陈述：零调 ↔ 上同调全为零 (待证)。 -/
def acyclic_iff_homology_isZero {R : Type} [CommRing R] (C : ComplexOf R) : Prop :=
  Acyclic C ↔ ∀ q, Limits.IsZero (C.homology q)

/-- 拟同构：逐次数诱导上同调双射。 -/
def isQuasiIso {R : Type} [CommRing R] {C D : ComplexOf R} (u : C ⟶ D) : Prop :=
  ∀ q, Function.Bijective (HomologicalComplex.homologyMap u q)

/-! ## A.0.2 有限列总复形与映射锥 -/

/-- 有限列双复形的列部分：列 `A_p` (`p ∈ ℤ`) 与竖直微分 `v_p : A_p → A_{p+1}`。 -/
structure ColumnComplex (R : Type) [CommRing R] where
  col : ℤ → ComplexOf R
  v : ∀ p : ℤ, col p ⟶ col (p + 1)
  v_squared : ∀ p, v p ≫ v (p + 1) = 0

/-- 列集中在 `0..n`。 -/
def ColumnComplex.Concentrated {R : Type} [CommRing R] (A : ColumnComplex R) (n : ℕ) : Prop :=
  ∀ p : ℤ, p < 0 ∨ (n : ℤ) < p → Limits.IsZero (A.col p)

/-- 陈述：`T` 是列复形 `A` (集中在 `0..n`) 的总复形 `[A_0 → ⋯ → A_n]`：
`T^m ≅ ⊕_p A_p^{m-p}`，横微分带符号 `(-1)^p`，竖微分不带符号 (待证各 field)。 -/
structure TotalComplexOf {R : Type} [CommRing R] (A : ColumnComplex R) (n : ℕ) (T : ComplexOf R) where
  concentrated : A.Concentrated n
  ι : ∀ (m : ℤ) (p : ℕ) (_hp : p ≤ n), (A.col (p : ℤ)).X (m - p) ⟶ T.X m
  π : ∀ (m : ℤ) (p : ℕ) (_hp : p ≤ n), T.X m ⟶ (A.col (p : ℤ)).X (m - p)
  π_ι_self : ∀ (m : ℤ) (p : ℕ) (hp : p ≤ n), π m p hp ≫ ι m p hp = 𝟙 _
  ι_π_ne : ∀ (m : ℤ) (p q : ℕ) (hp : p ≤ n) (hq : q ≤ n), p ≠ q → ι m p hp ≫ π m q hq = 0
  direct_uniqueness : ∀ (m : ℤ) (Z : ModuleCat R) (f : T.X m ⟶ Z),
      (∀ (p : ℕ) (hp : p ≤ n), ι m p hp ≫ f = 0) → f = 0
  direct_existence : ∀ (m : ℤ) (Z : ModuleCat R) (g : ∀ (p : ℕ) (_hp : p ≤ n), (A.col (p : ℤ)).X (m - p) ⟶ Z),
      ∃ f : T.X m ⟶ Z, ∀ (p : ℕ) (hp : p ≤ n), ι m p hp ≫ f = g p hp
  horizontal : ∀ (m : ℤ) (p : ℕ) (hp : p + 1 ≤ n),
      ι m p (by omega) ≫ T.d m (m + 1) ≫ π (m + 1) (p + 1) hp =
        exchangeSign R (parityOf (p : ℤ)) 1 • ((A.v p).f (m - p) ≫
          eqToHom (congrArg (A.col ((p + 1 : ℕ) : ℤ)).X
            (show m - p = m + 1 - ((p + 1 : ℕ) : ℤ) from by omega)))
  vertical : ∀ (m : ℤ) (p : ℕ) (hp : p ≤ n),
      ι m p hp ≫ T.d m (m + 1) ≫ π (m + 1) p (by omega) =
        (A.col (p : ℤ)).d (m - p) (m - p + 1) ≫
          eqToHom (congrArg (A.col (p : ℤ)).X (show m - p + 1 = m + 1 - p from by omega))

/-- 映射锥 (Pardon A.0.2 的 `[A → B^{-1}]`，此处取其 `[1]` 移次的形状以免指标转换)：
`cone(u)^m = A^{m+1} × B^m`，微分 `(a, b) ↦ (-d_A a, u^{m+1}(a) + d_B b)`。 -/
def coneObj {R : Type} [CommRing R] {A B : ComplexOf R} (_u : A ⟶ B) (m : ℤ) : ModuleCat R :=
  ModuleCat.of R (↥(A.X (m + 1)) × ↥(B.X m))

def coneD {R : Type} [CommRing R] {A B : ComplexOf R} (u : A ⟶ B) (m : ℤ) :
    coneObj u m ⟶ coneObj u (m + 1) :=
  ModuleCat.ofHom (LinearMap.prod
    (((scalarHom (shiftSign R 1) (A.X (m + 1 + 1))).hom ∘ₗ (A.d (m + 1) (m + 1 + 1)).hom) ∘ₗ
      LinearMap.fst R ↥(A.X (m + 1)) ↥(B.X m))
    ((u.f (m + 1)).hom ∘ₗ LinearMap.fst R ↥(A.X (m + 1)) ↥(B.X m) +
      (B.d m (m + 1)).hom ∘ₗ LinearMap.snd R ↥(A.X (m + 1)) ↥(B.X m)))

/-- 锥微分的逐元素公式。 -/
theorem coneD_apply {R : Type} [CommRing R] {A B : ComplexOf R} (u : A ⟶ B) (m : ℤ)
    (a : ↥(A.X (m + 1))) (b : ↥(B.X m)) :
    coneD u m (a, b) =
      ((shiftSign R 1 • A.d (m + 1) (m + 1 + 1) a, u.f (m + 1) a + B.d m (m + 1) b) :
        ↥(A.X (m + 1 + 1)) × ↥(B.X (m + 1))) := rfl

theorem cone_key {R : Type} [CommRing R] {A B : ComplexOf R} (u : A ⟶ B) (m : ℤ) :
    (shiftComplex A 1).d m (m + 1) ≫ u.f (m + 1 + 1) = -(u.f (m + 1) ≫ B.d (m + 1) (m + 1 + 1)) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rw [shiftComplex_d, ModuleCat.comp_apply]
  show u.f (m + 1 + 1) (scalarHom (shiftSign R 1) (A.X (m + 1 + 1)) (A.d (m + 1) (m + 1 + 1) x)) =
    -(B.d (m + 1) (m + 1 + 1) (u.f (m + 1) x))
  rw [scalarHom_apply, shiftSign_one, neg_one_smul, map_neg]
  have hc : B.d (m + 1) (m + 1 + 1) (u.f (m + 1) x) =
      u.f (m + 1 + 1) (A.d (m + 1) (m + 1 + 1) x) :=
    congrArg (fun f : A.X (m + 1) ⟶ B.X (m + 1 + 1) => f x) (u.comm (m + 1) (m + 1 + 1))
  rw [hc]

theorem coneD_squared {R : Type} [CommRing R] {A B : ComplexOf R} (u : A ⟶ B) (m : ℤ) :
    coneD u m ≫ coneD u (m + 1) = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨a, b⟩ := x
  have hA : ∀ y : A.X (m + 1), A.d (m + 1 + 1) (m + 1 + 1 + 1) (A.d (m + 1) (m + 1 + 1) y) = 0 :=
    fun y => congrArg (fun f : A.X (m + 1) ⟶ A.X (m + 1 + 1 + 1) => f y)
      (A.d_comp_d (m + 1) (m + 1 + 1) (m + 1 + 1 + 1))
  have hB : ∀ y : B.X m, B.d (m + 1) (m + 1 + 1) (B.d m (m + 1) y) = 0 :=
    fun y => congrArg (fun f : B.X m ⟶ B.X (m + 1 + 1) => f y)
      (B.d_comp_d m (m + 1) (m + 1 + 1))
  have hc : ∀ y : A.X (m + 1), B.d (m + 1) (m + 1 + 1) (u.f (m + 1) y) =
      u.f (m + 1 + 1) (A.d (m + 1) (m + 1 + 1) y) :=
    fun y => congrArg (fun f : A.X (m + 1) ⟶ B.X (m + 1 + 1) => f y) (u.comm (m + 1) (m + 1 + 1))
  rw [ModuleCat.comp_apply, coneD_apply, coneD_apply]
  simp [shiftSign_one, neg_one_smul, map_neg, map_add, map_smul, hA, hB, hc, neg_add_cancel,
    Prod.ext_iff, Prod.fst_zero, Prod.snd_zero]

/-- 映射锥复形。 -/
def cone {R : Type} [CommRing R] {A B : ComplexOf R} (u : A ⟶ B) : ComplexOf R :=
  CochainComplex.of (coneObj u) (coneD u) (coneD_squared u)

theorem cone_X {R : Type} [CommRing R] {A B : ComplexOf R} (u : A ⟶ B) (m : ℤ) :
    (cone u).X m = coneObj u m := rfl

theorem cone_d {R : Type} [CommRing R] {A B : ComplexOf R} (u : A ⟶ B) (m : ℤ) :
    (cone u).d m (m + 1) = coneD u m := CochainComplex.of_d _ _ _ m

/-- Pardon 原始约定 `[A → B^{-1}]`：`(cone u)[-1]`，其第 m 项为 `A^m ⊕ B^{m-1}`。 -/
def pardonCone {R : Type} [CommRing R] {A B : ComplexOf R} (u : A ⟶ B) : ComplexOf R :=
  shiftComplex (cone u) (-1)

/-- `B → cone(u)`，`b ↦ (0, b)`。 -/
def coneIncl {R : Type} [CommRing R] {A B : ComplexOf R} (u : A ⟶ B) : B ⟶ cone u :=
  HomologicalComplex.Hom.mk
    (fun m => ModuleCat.ofHom (LinearMap.inr R ↥(A.X (m + 1)) ↥(B.X m))) (by
    intro i j h
    rw [ComplexShape.up_Rel] at h
    subst h
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro y
    rw [cone_d]
    simp only [ModuleCat.comp_apply]
    show coneD u i ((0, y) : ↥(A.X (i + 1)) × ↥(B.X i)) = (0, B.d i (i + 1) y)
    rw [coneD_apply]
    simp [map_zero, add_zero, Prod.mk.injEq])

/-- `coneIncl` 的逐元素公式。 -/
theorem coneIncl_apply {R : Type} [CommRing R] {A B : ComplexOf R} (u : A ⟶ B) (m : ℤ)
    (y : ↥(B.X m)) : (coneIncl u).f m y = ((0, y) : ↥(A.X (m + 1)) × ↥(B.X m)) := rfl

/-- `cone(u) → A[1]`，`(a, b) ↦ a`。 -/
def coneProj {R : Type} [CommRing R] {A B : ComplexOf R} (u : A ⟶ B) : cone u ⟶ shiftComplex A 1 :=
  HomologicalComplex.Hom.mk
    (fun m => ModuleCat.ofHom (LinearMap.fst R ↥(A.X (m + 1)) ↥(B.X m))) (by
    intro i j h
    rw [ComplexShape.up_Rel] at h
    subst h
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro y
    obtain ⟨a, b⟩ := y
    rw [cone_d, shiftComplex_d]
    simp only [ModuleCat.comp_apply]
    show scalarHom (shiftSign R 1) (A.X (i + 1 + 1)) (A.d (i + 1) (i + 1 + 1) a) = (coneD u i (a, b)).1
    rw [coneD_apply]
    rfl)

/-- `coneProj` 的逐元素公式。 -/
theorem coneProj_apply {R : Type} [CommRing R] {A B : ComplexOf R} (u : A ⟶ B) (m : ℤ)
    (a : ↥(A.X (m + 1))) (b : ↥(B.X m)) : (coneProj u).f m (a, b) = a := rfl

theorem coneIncl_comp_coneProj {R : Type} [CommRing R] {A B : ComplexOf R} (u : A ⟶ B) :
    coneIncl u ≫ coneProj u = 0 := by
  apply HomologicalComplex.hom_ext
  intro i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro y
  rw [HomologicalComplex.comp_f, ModuleCat.comp_apply]
  show ((0, y) : ↥(A.X (i + 1)) × ↥(B.X i)).1 = (0 : ↥(A.X (i + 1)))
  rfl

/-- 陈述：`0 → B → cone(u) → A[1] → 0` 正合 (Pardon A.0.2) (待证)。 -/
def cone_exact {R : Type} [CommRing R] {A B : ComplexOf R} (u : A ⟶ B) : Prop :=
  (ShortComplex.mk (coneIncl u) (coneProj u) (coneIncl_comp_coneProj u)).Exact

/-- 陈述：`u` 拟同构 ↔ cone(u) 零调 (Pardon A.0.2) (待证)。 -/
def cone_acyclic_iff {R : Type} [CommRing R] {A B : ComplexOf R} (u : A ⟶ B) : Prop :=
  isQuasiIso u ↔ Acyclic (cone u)

/-! ## A.1.1 / A.2.1 K-预层取值于复形 (一般系数) -/

/-- 紧集预层取值于 `R`-模上链复形 (PhaseOne `KPresheaf` 的一般系数版)：
`F.obj K : CochainComplex (ModuleCat R) ℤ`，`F.res K L h : F(K) → F(L)` (`h : L ⊆ K`)。 -/
structure KComplex (R : Type) [CommRing R] (X : Type) [TopologicalSpace X] where
  obj : KSet X → CochainComplex (ModuleCat.{0} R) ℤ
  res : ∀ (K L : KSet X), L.1 ⊆ K.1 → (obj K ⟶ obj L)
  res_id : ∀ (K : KSet X), res K K (Set.Subset.refl _) = 𝟙 (obj K)
  res_comp : ∀ (K L M : KSet X) (h : L.1 ⊆ K.1) (g : M.1 ⊆ L.1),
    res K L h ≫ res L M g = res K M (g.trans h)

/-- K-预层之间的态射：自然变换 (逐对象链映射，与限制映射交换)。 -/
structure KArrow {R : Type} [CommRing R] {X : Type} [TopologicalSpace X] (F G : KComplex R X) where
  app : ∀ (K : KSet X), F.obj K ⟶ G.obj K
  naturality : ∀ (K L : KSet X) (h : L.1 ⊆ K.1), F.res K L h ≫ app L = app K ≫ G.res K L h

@[ext] theorem KArrow.ext {R : Type} [CommRing R] {X : Type} [TopologicalSpace X]
    {F G : KComplex R X} (u v : KArrow F G) (h : ∀ K : KSet X, u.app K = v.app K) : u = v := by
  obtain ⟨a, ha⟩ := u
  obtain ⟨b, hb⟩ := v
  have hab : a = b := funext h
  subst hab
  rfl

/-- 恒等态射。 -/
def KArrow.id {R : Type} [CommRing R] {X : Type} [TopologicalSpace X] (F : KComplex R X) : KArrow F F where
  app _ := 𝟙 _
  naturality K L h := by simp

/-- 复合态射。 -/
def KArrow.comp {R : Type} [CommRing R] {X : Type} [TopologicalSpace X] {F G H : KComplex R X}
    (u : KArrow F G) (v : KArrow G H) : KArrow F H where
  app K := u.app K ≫ v.app K
  naturality K L h := by
    dsimp only
    rw [Category.assoc (u.app K) (v.app K) (H.res K L h), ← v.naturality K L h,
      ← Category.assoc (u.app K) (G.res K L h) (v.app L), ← u.naturality K L h,
      Category.assoc (F.res K L h) (u.app L) (v.app L)]

theorem KArrow.id_comp {R : Type} [CommRing R] {X : Type} [TopologicalSpace X] {F G : KComplex R X}
    (u : KArrow F G) : KArrow.comp (KArrow.id F) u = u :=
  KArrow.ext _ _ fun K => by simp [KArrow.comp, KArrow.id]

theorem KArrow.comp_id {R : Type} [CommRing R] {X : Type} [TopologicalSpace X] {F G : KComplex R X}
    (u : KArrow F G) : KArrow.comp u (KArrow.id G) = u :=
  KArrow.ext _ _ fun K => by simp [KArrow.comp, KArrow.id]

theorem KArrow.assoc {R : Type} [CommRing R] {X : Type} [TopologicalSpace X]
    {F G H I : KComplex R X} (u : KArrow F G) (v : KArrow G H) (w : KArrow H I) :
    KArrow.comp (KArrow.comp u v) w = KArrow.comp u (KArrow.comp v w) :=
  KArrow.ext _ _ fun K => by simp [KArrow.comp, Category.assoc]

/-- `KComplex R X` 的范畴结构 (态射为 `KArrow`)。 -/
instance instCategoryKComplex {R : Type} [CommRing R] {X : Type} [TopologicalSpace X] :
    Category (KComplex R X) :=
  { toCategoryStruct := { Hom := KArrow, id := KArrow.id, comp := KArrow.comp },
    id_comp := by intro F G u; exact @KArrow.id_comp R _ X _ F G u,
    comp_id := by intro F G u; exact @KArrow.comp_id R _ X _ F G u,
    assoc := by intro F G H I u v w; exact @KArrow.assoc R _ X _ F G H I u v w }

/-- A.2.1 逐对象拟同构：每个紧集上的链映射诱导各阶上同调双射。 -/
def objectwiseIso {R : Type} [CommRing R] {X : Type} [TopologicalSpace X] {F G : KComplex R X}
    (u : KArrow F G) : Prop :=
  ∀ (K : KSet X) (q : ℤ), Function.Bijective (HomologicalComplex.homologyMap (u.app K) q)

/-- 陈述：逐对象拟同构 ↔ 每个对象上的锥零调 (Pardon A.0.2) (待证)。 -/
def objectwiseIso_iff_cone {R : Type} [CommRing R] {X : Type} [TopologicalSpace X]
    {F G : KComplex R X} (u : KArrow F G) : Prop :=
  objectwiseIso u ↔ ∀ K : KSet X, Acyclic (cone (u.app K))

/-- A.1.2 单点茎：`F_p := F({p})`。 -/
def pointValue {R : Type} [CommRing R] {X : Type} [TopologicalSpace X]
    (F : KComplex R X) (x : X) : ComplexOf R :=
  F.obj ⟨{x}, isCompact_singleton⟩

/-- A.2.1 单点茎上逐阶拟同构。 -/
def stalkQuasiIso {R : Type} [CommRing R] {X : Type} [TopologicalSpace X]
    {F G : KComplex R X} (u : KArrow F G) : Prop :=
  ∀ (x : X) (q : ℤ),
    Function.Bijective (HomologicalComplex.homologyMap (u.app ⟨{x}, isCompact_singleton⟩) q)

/-- 复形在紧集 K 上的第 i 阶零调。 -/
def KComplex.vanishes {R : Type} [CommRing R] {X : Type} [TopologicalSpace X]
    (F : KComplex R X) (K : KSet X) (i : ℤ) : Prop := AcyclicAt (F.obj K) i

/-- 逐对象零调。 -/
def objectwiseAcyclic {R : Type} [CommRing R] {X : Type} [TopologicalSpace X]
    (F : KComplex R X) : Prop := ∀ K : KSet X, Acyclic (F.obj K)

/-- 逐对象移次 `(F[n])(K) := F(K)[n]`。 -/
def objectwiseShift {R : Type} [CommRing R] {X : Type} [TopologicalSpace X]
    (F : KComplex R X) (n : ℤ) : KComplex R X where
  obj K := shiftComplex (F.obj K) n
  res K L h := shiftMap (F.res K L h) n
  res_id K := by
    dsimp only
    rw [F.res_id]
    exact shiftMap_id (F.obj K) n
  res_comp K L M h g := by
    dsimp only
    rw [← F.res_comp K L M h g]
    exact (shiftMap_comp (F.res K L h) (F.res L M g) n).symm

/-! ## 有理特化与到 PhaseOne `KPresheaf` 的桥接 -/

/-- 有理系数 `KComplex ℚ X` 即 PhaseOne 的 `KPresheaf X`。 -/
def toKPresheaf {X : Type} [TopologicalSpace X] (F : KComplex ℚ X) : KPresheaf X where
  obj := F.obj
  res := F.res
  res_id := F.res_id
  res_comp := F.res_comp

def ofKPresheaf {X : Type} [TopologicalSpace X] (F : KPresheaf X) : KComplex ℚ X where
  obj := F.obj
  res := F.res
  res_id := F.res_id
  res_comp := F.res_comp

theorem toKPresheaf_obj {X : Type} [TopologicalSpace X] (F : KComplex ℚ X) (K : KSet X) :
    (toKPresheaf F).obj K = F.obj K := rfl

theorem ofKPresheaf_obj {X : Type} [TopologicalSpace X] (F : KPresheaf X) (K : KSet X) :
    (ofKPresheaf F).obj K = F.obj K := rfl

/-- 桥接态射。 -/
def toKPresheafMap {X : Type} [TopologicalSpace X] {F G : KComplex ℚ X} (u : KArrow F G) :
    KMap (toKPresheaf F) (toKPresheaf G) where
  app := u.app
  naturality := u.naturality

def ofKPresheafMap {X : Type} [TopologicalSpace X] {F G : KPresheaf X} (u : KMap F G) :
    KArrow (ofKPresheaf F) (ofKPresheaf G) where
  app := u.app
  naturality := u.naturality

theorem toKPresheafMap_app {X : Type} [TopologicalSpace X] {F G : KComplex ℚ X} (u : KArrow F G)
    (K : KSet X) : (toKPresheafMap u).app K = u.app K := rfl

/-- A.2.1 逐对象上同调 K-预层 `H^n(F)(K) := H^n(F(K))` (有理系数)。 -/
noncomputable def homologyKComplex {X : Type} [TopologicalSpace X] (F : KComplex ℚ X) (n : ℤ) :
    KPresheaf X where
  obj K := (CochainComplex.singleFunctor (ModuleCat.{0} ℚ) 0).obj ((F.obj K).homology n)
  res K L h := (CochainComplex.singleFunctor (ModuleCat.{0} ℚ) 0).map
    (HomologicalComplex.homologyMap (F.res K L h) n)
  res_id K := by
    dsimp only
    rw [F.res_id, HomologicalComplex.homologyMap_id]
    simp
  res_comp K L M h g := by
    dsimp only
    rw [← F.res_comp K L M h g, HomologicalComplex.homologyMap_comp]
    simp

theorem homologyKComplex_res {X : Type} [TopologicalSpace X] (F : KComplex ℚ X) (n : ℤ)
    (K L : KSet X) (h : L.1 ⊆ K.1) :
    (homologyKComplex F n).res K L h = (CochainComplex.singleFunctor (ModuleCat.{0} ℚ) 0).map
      (HomologicalComplex.homologyMap (F.res K L h) n) := rfl

/-- 上同调 K-预层上的诱导态射。 -/
noncomputable def homologyKComplexArrow {X : Type} [TopologicalSpace X] {F G : KComplex ℚ X}
    (u : KArrow F G) (n : ℤ) : KMap (homologyKComplex F n) (homologyKComplex G n) where
  app K := (CochainComplex.singleFunctor (ModuleCat.{0} ℚ) 0).map
    (HomologicalComplex.homologyMap (u.app K) n)
  naturality K L h := by
    dsimp only
    rw [homologyKComplex_res, homologyKComplex_res]
    simp only [← Functor.map_comp, ← HomologicalComplex.homologyMap_comp]
    rw [u.naturality K L h]

end ImplicitAtlas.Full.HA

end
