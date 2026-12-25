import ImplicitAtlas.Specs.Full.HA.RelativeDuality

/-!
# Pardon, Appendix A.6.4 · 相对链复形的列（九引理的列输入）

对 `W ⊆ X`，相对奇异链的短正合列 `0 → C_•(W) → C_•(X) → C_•(X,W) → 0` 给出三列复形：
位置 `p = 0, 1, 2` 在总链次数 `j` 分别是 `C_j(W)`、`C_{j+1}(X)`、`C_{j+2}(X,W)`。
本文件定义三列总复形与 `relColumnSquare R m X W`：三列经 `regradeFunctor R m`
重定次为 `ComplexOf R`（链次数 `k` 落在上链次数 `m - k`，其馀补零），
`tot` 是其总复形 `tot^q = colW^{q+2} × colX^{q+1} × colRel^q`
（取移位 `2` 的总复形：链次数 `j = m - q - 2` 时三个分量恰为
`C_j(W)`、`C_{j+1}(X)`、`C_{j+2}(X,W)`），
列 `p` 的内微分带符号 `(-1)^p`，列结构映射不带符号。
-/

open CategoryTheory CategoryTheory.Limits

noncomputable section

namespace ImplicitAtlas.Full.HA

/-! ## `ModuleCat` 的小工具 -/

namespace RelColumnAux

section ModuleCatTools

variable {R : Type} [CommRing R]

/-- 复合的逐元素公式（`hom'` 形式）。 -/
theorem hom_comp_apply {M N O : ModuleCat R} (f : M ⟶ N) (g : N ⟶ O) (x : ↥M) :
    (f ≫ g).hom' x = g.hom' (f.hom' x) := ModuleCat.comp_apply f g x

/-- 复合为零时逐元素为零。 -/
theorem hom_comp_eq_zero {A B C : ComplexOf R} {f : A ⟶ B} {g : B ⟶ C}
    (h : f ≫ g = 0) (k : ℤ) (x : ↥(A.X k)) : (g.f k).hom' ((f.f k).hom' x) = 0 := by
  have h1 : f.f k ≫ g.f k = 0 := by
    have h2 := congrArg (fun u : A ⟶ C => u.f k) h
    simpa [HomologicalComplex.comp_f] using h2
  rw [← hom_comp_apply, h1]
  rfl

/-- `ModuleCat.ofHom` 的逐元素公式（`hom'` 形式）。 -/
theorem ofHom_hom'_apply {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) (x : M) : (ModuleCat.ofHom f).hom' x = f x := rfl

/-- 零模中的元素都是零。 -/
theorem eq_zero_of_isZero {M : ModuleCat R} (hM : IsZero M) (x : ↥M) : x = 0 := by
  have h1 : (𝟙 M : M ⟶ M) = 0 := hM.eq_of_src _ _
  have h2 := congrArg (fun f : M ⟶ M => f.hom' x) h1
  simpa using h2

end ModuleCatTools

end RelColumnAux

open RelColumnAux

/-! ## 三列总复形 -/

section ThreeColumn

variable (R : Type) [CommRing R] {A B C : ComplexOf R}

/-- 三列 `[A → B → C]` 的总复形（移位 `2`）在次数 `q` 的对象 `A^{q+2} × B^{q+1} × C^q`。 -/
def threeColumnObj (A B C : ComplexOf R) (q : ℤ) : ModuleCat R :=
  ModuleCat.of R (↥(A.X (q + 1 + 1)) × ↥(B.X (q + 1)) × ↥(C.X q))

/-- 三元组的第一分量（线性映射）。 -/
private def tripleFst (q : ℤ) :
    ↥(A.X (q + 1 + 1)) × ↥(B.X (q + 1)) × ↥(C.X q) →ₗ[R] ↥(A.X (q + 1 + 1)) :=
  LinearMap.fst R _ _

/-- 三元组的第二分量（线性映射）。 -/
private def tripleSnd (q : ℤ) :
    ↥(A.X (q + 1 + 1)) × ↥(B.X (q + 1)) × ↥(C.X q) →ₗ[R] ↥(B.X (q + 1)) :=
  LinearMap.fst R _ _ ∘ₗ LinearMap.snd R _ _

/-- 三元组的第三分量（线性映射）。 -/
private def tripleThd (q : ℤ) :
    ↥(A.X (q + 1 + 1)) × ↥(B.X (q + 1)) × ↥(C.X q) →ₗ[R] ↥(C.X q) :=
  LinearMap.snd R _ _ ∘ₗ LinearMap.snd R _ _

/-- 三列总复形的微分（线性映射形式）：
`(a, b, c) ↦ (∂a, ι a − ∂b, ∂c + π b)`，列 `p` 的内微分带符号 `(-1)^p`。 -/
def threeColumnDLinear (i : A ⟶ B) (p : B ⟶ C) (q : ℤ) :
    ↥(A.X (q + 1 + 1)) × ↥(B.X (q + 1)) × ↥(C.X q) →ₗ[R]
      ↥(A.X (q + 1 + 1 + 1)) × ↥(B.X (q + 1 + 1)) × ↥(C.X (q + 1)) :=
  LinearMap.prod ((A.d (q + 1 + 1) (q + 1 + 1 + 1)).hom' ∘ₗ tripleFst R q)
    (LinearMap.prod
      ((i.f (q + 1 + 1)).hom' ∘ₗ tripleFst R q - (B.d (q + 1) (q + 1 + 1)).hom' ∘ₗ tripleSnd R q)
      ((C.d q (q + 1)).hom' ∘ₗ tripleThd R q + (p.f (q + 1)).hom' ∘ₗ tripleSnd R q))

@[simp] theorem threeColumnDLinear_apply (i : A ⟶ B) (p : B ⟶ C) (q : ℤ)
    (a : ↥(A.X (q + 1 + 1))) (b : ↥(B.X (q + 1))) (c : ↥(C.X q)) :
    threeColumnDLinear R i p q (a, b, c) =
      ((A.d (q + 1 + 1) (q + 1 + 1 + 1)).hom' a, (i.f (q + 1 + 1)).hom' a - (B.d (q + 1) (q + 1 + 1)).hom' b,
        (C.d q (q + 1)).hom' c + (p.f (q + 1)).hom' b) := by
  simp [threeColumnDLinear, tripleFst, tripleSnd, tripleThd]

/-- 三列总复形的微分。 -/
def threeColumnD (i : A ⟶ B) (p : B ⟶ C) (q : ℤ) :
    threeColumnObj R A B C q ⟶ threeColumnObj R A B C (q + 1) :=
  ModuleCat.ofHom (threeColumnDLinear R i p q)

@[simp] theorem threeColumnD_apply (i : A ⟶ B) (p : B ⟶ C) (q : ℤ)
    (a : ↥(A.X (q + 1 + 1))) (b : ↥(B.X (q + 1))) (c : ↥(C.X q)) :
    (threeColumnD R i p q).hom' (a, b, c) =
      ((A.d (q + 1 + 1) (q + 1 + 1 + 1)).hom' a, (i.f (q + 1 + 1)).hom' a - (B.d (q + 1) (q + 1 + 1)).hom' b,
        (C.d q (q + 1)).hom' c + (p.f (q + 1)).hom' b) :=
  threeColumnDLinear_apply R i p q a b c

/-- 三列总复形微分的平方为零（需要 `i ≫ p = 0`）。 -/
theorem threeColumnD_sq (i : A ⟶ B) (p : B ⟶ C) (hip : i ≫ p = 0) (q : ℤ) :
    threeColumnD R i p q ≫ threeColumnD R i p (q + 1) = 0 := by
  apply ModuleCat.Hom.ext
  apply LinearMap.ext
  intro z
  obtain ⟨a, b, c⟩ := z
  simp only [hom_comp_apply, threeColumnD_apply]
  have hA : (A.d (q + 1 + 1 + 1) (q + 1 + 1 + 1 + 1)).hom'
      ((A.d (q + 1 + 1) (q + 1 + 1 + 1)).hom' a) = 0 :=
    congrArg (fun f : A.X (q + 1 + 1) ⟶ A.X (q + 1 + 1 + 1 + 1) => f.hom' a)
      (A.d_comp_d (q + 1 + 1) (q + 1 + 1 + 1) (q + 1 + 1 + 1 + 1))
  have hB : (B.d (q + 1 + 1) (q + 1 + 1 + 1)).hom' ((B.d (q + 1) (q + 1 + 1)).hom' b) = 0 :=
    congrArg (fun f : B.X (q + 1) ⟶ B.X (q + 1 + 1 + 1) => f.hom' b)
      (B.d_comp_d (q + 1) (q + 1 + 1) (q + 1 + 1 + 1))
  have hC : (C.d (q + 1) (q + 1 + 1)).hom' ((C.d q (q + 1)).hom' c) = 0 :=
    congrArg (fun f : C.X q ⟶ C.X (q + 1 + 1) => f.hom' c) (C.d_comp_d q (q + 1) (q + 1 + 1))
  have hi : (B.d (q + 1 + 1) (q + 1 + 1 + 1)).hom' ((i.f (q + 1 + 1)).hom' a) =
      (i.f (q + 1 + 1 + 1)).hom' ((A.d (q + 1 + 1) (q + 1 + 1 + 1)).hom' a) :=
    congrArg (fun f : A.X (q + 1 + 1) ⟶ B.X (q + 1 + 1 + 1) => f.hom' a)
      (i.comm' (q + 1 + 1) (q + 1 + 1 + 1) (by simp [ComplexShape.up_Rel]))
  have hp : (C.d (q + 1) (q + 1 + 1)).hom' ((p.f (q + 1)).hom' b) =
      (p.f (q + 1 + 1)).hom' ((B.d (q + 1) (q + 1 + 1)).hom' b) :=
    congrArg (fun f : B.X (q + 1) ⟶ C.X (q + 1 + 1) => f.hom' b)
      (p.comm' (q + 1) (q + 1 + 1) (by simp [ComplexShape.up_Rel]))
  have hip' : (p.f (q + 1 + 1)).hom' ((i.f (q + 1 + 1)).hom' a) = 0 := by
    have h : i.f (q + 1 + 1) ≫ p.f (q + 1 + 1) = 0 := by
      have h1 := congrArg (fun f : A ⟶ C => f.f (q + 1 + 1)) hip
      simpa [HomologicalComplex.comp_f] using h1
    rw [← hom_comp_apply, h]
    rfl
  have e2 : (i.f (q + 1 + 1 + 1)).hom' ((A.d (q + 1 + 1) (q + 1 + 1 + 1)).hom' a) -
      (B.d (q + 1 + 1) (q + 1 + 1 + 1)).hom'
        ((i.f (q + 1 + 1)).hom' a - (B.d (q + 1) (q + 1 + 1)).hom' b) = 0 := by
    rw [map_sub, hi, hB]
    abel
  have e3 : (C.d (q + 1) (q + 1 + 1)).hom' ((C.d q (q + 1)).hom' c + (p.f (q + 1)).hom' b) +
      (p.f (q + 1 + 1)).hom' ((i.f (q + 1 + 1)).hom' a - (B.d (q + 1) (q + 1 + 1)).hom' b) = 0 := by
    rw [map_add, map_sub, hC, hp, hip']
    abel
  exact Prod.ext hA (Prod.ext e2 e3)

/-- 三列 `[A → B → C]` 的总复形（移位 `2`）。 -/
def threeColumnTotal (i : A ⟶ B) (p : B ⟶ C) (hip : i ≫ p = 0) : ComplexOf R :=
  CochainComplex.of (threeColumnObj R A B C) (threeColumnD R i p)
    (threeColumnD_sq R i p hip)

@[simp] theorem threeColumnTotal_X (i : A ⟶ B) (p : B ⟶ C) (hip : i ≫ p = 0) (q : ℤ) :
    (threeColumnTotal R i p hip).X q = threeColumnObj R A B C q := rfl

@[simp] theorem threeColumnTotal_d (i : A ⟶ B) (p : B ⟶ C) (hip : i ≫ p = 0) (q : ℤ) :
    (threeColumnTotal R i p hip).d q (q + 1) = threeColumnD R i p q :=
  CochainComplex.of_d _ _ _ q

end ThreeColumn

/-! ## 相对链列方块 -/

section RelColumnSquare

variable (R : Type) [CommRing R]

/-- 子空间含入与商投影的复合为零（重定次后）。 -/
theorem relColumnSquare_comp (R : Type) [CommRing R] (m : ℤ) (X : Type) [TopologicalSpace X]
    (W : Set X) :
    (regradeFunctor R m).map (subspaceChain R W) ≫ (regradeFunctor R m).map (singularPairProj R W)
      = 0 := by
  haveI : (regradeFunctor R m).PreservesZeroMorphisms := by
    unfold regradeFunctor
    infer_instance
  have h : (subspaceChain R W ≫ singularPairProj R W) = 0 := cokernel.condition _
  rw [← Functor.map_comp, h]
  simp

/-- 相对链列方块：三列 `C_•(W) → C_•(X) → C_•(X,W)`（重定次后）与列结构映射，以及总复形 `tot`。 -/
structure RelColumnSquare (R : Type) [CommRing R] (m : ℤ) (X : Type) [TopologicalSpace X]
    (W : Set X) where
  /-- 列 0：`C_{m-•}(W)`（`W` 上的奇异链，经 `regradeFunctor R m` 重定次）。 -/
  colW : ComplexOf R
  /-- 列 1：`C_{m-•}(X)`。 -/
  colX : ComplexOf R
  /-- 列 2：`C_{m-•}(X,W)`（相对奇异链 `cokernel (C_•(W) → C_•(X))`）。 -/
  colRel : ComplexOf R
  /-- 列结构映射 `C_•(W) → C_•(X)`（子空间含入诱导）。 -/
  inclMap : colW ⟶ colX
  /-- 列结构映射 `C_•(X) → C_•(X,W)`（商投影）。 -/
  projMap : colX ⟶ colRel
  /-- 三列的总复形（移位 `2`）：`tot^q = colW^{q+2} × colX^{q+1} × colRel^q`。 -/
  tot : ComplexOf R

/-- Pardon A.6.4 的列方块：对 `W ⊆ X`，相对奇异链短正合列
`0 → C_•(W) → C_•(X) → C_•(X,W) → 0` 经 `regradeFunctor R m` 重定次后的三列及其总复形。 -/
def relColumnSquare (R : Type) [CommRing R] (m : ℤ) (X : Type) [TopologicalSpace X] (W : Set X) :
    RelColumnSquare R m X W where
  colW := (regradeFunctor R m).obj ((singularFunctor R).obj (TopCat.of ↥W))
  colX := (regradeFunctor R m).obj ((singularFunctor R).obj (TopCat.of X))
  colRel := (regradeFunctor R m).obj (singularPair R W)
  inclMap := (regradeFunctor R m).map (subspaceChain R W)
  projMap := (regradeFunctor R m).map (singularPairProj R W)
  tot := threeColumnTotal R ((regradeFunctor R m).map (subspaceChain R W))
    ((regradeFunctor R m).map (singularPairProj R W)) (relColumnSquare_comp R m X W)

@[simp] theorem relColumnSquare_colW (R : Type) [CommRing R] (m : ℤ) (X : Type) [TopologicalSpace X]
    (W : Set X) :
    (relColumnSquare R m X W).colW = (regradeFunctor R m).obj ((singularFunctor R).obj (TopCat.of ↥W)) :=
  rfl

@[simp] theorem relColumnSquare_colX (R : Type) [CommRing R] (m : ℤ) (X : Type) [TopologicalSpace X]
    (W : Set X) :
    (relColumnSquare R m X W).colX = (regradeFunctor R m).obj ((singularFunctor R).obj (TopCat.of X)) :=
  rfl

@[simp] theorem relColumnSquare_colRel (R : Type) [CommRing R] (m : ℤ) (X : Type) [TopologicalSpace X]
    (W : Set X) :
    (relColumnSquare R m X W).colRel = (regradeFunctor R m).obj (singularPair R W) := rfl

@[simp] theorem relColumnSquare_incl (R : Type) [CommRing R] (m : ℤ) (X : Type) [TopologicalSpace X]
    (W : Set X) :
    (relColumnSquare R m X W).inclMap = (regradeFunctor R m).map (subspaceChain R W) := rfl

@[simp] theorem relColumnSquare_proj (R : Type) [CommRing R] (m : ℤ) (X : Type) [TopologicalSpace X]
    (W : Set X) :
    (relColumnSquare R m X W).projMap = (regradeFunctor R m).map (singularPairProj R W) := rfl

@[simp] theorem relColumnSquare_tot (R : Type) [CommRing R] (m : ℤ) (X : Type) [TopologicalSpace X]
    (W : Set X) :
    (relColumnSquare R m X W).tot =
      threeColumnTotal R ((regradeFunctor R m).map (subspaceChain R W))
        ((regradeFunctor R m).map (singularPairProj R W)) (relColumnSquare_comp R m X W) := rfl

end RelColumnSquare

/-! ## 次数搬移与 `eqToHom` -/

namespace RelColumnAux

section Transport

variable {R : Type} [CommRing R]

/-- `eqToHom` 在元素上的作用就是类型的 `cast`。 -/
theorem eqToHom_hom'_apply {M N : ModuleCat R} (e : M = N) (w : ↥M) :
    (CategoryTheory.eqToHom e).hom' w = cast (congrArg (fun X : ModuleCat R => ↥X) e) w := by
  subst e
  rfl

/-- 同构的 `hom` 与 `inv` 在元素上互逆。 -/
theorem iso_hom_inv_apply {M N : ModuleCat R} (e : M ≅ N) (x : ↥M) :
    (e.inv).hom' ((e.hom).hom' x) = x := by
  have h2 := congrArg (fun f : M ⟶ M => f.hom' x) e.hom_inv_id
  exact h2

/-- 同构的 `inv` 与 `hom` 在元素上互逆。 -/
theorem iso_inv_hom_apply {M N : ModuleCat R} (e : M ≅ N) (y : ↥N) :
    (e.hom).hom' ((e.inv).hom' y) = y := by
  have h2 := congrArg (fun f : N ⟶ N => f.hom' y) e.inv_hom_id
  exact h2

/-- 沿次数相等搬移链元素的线性映射。 -/
def castLin (K : ComplexOf R) {j j' : ℤ} (h : j = j') : ↥(K.X j) →ₗ[R] ↥(K.X j') :=
  (CategoryTheory.eqToHom (congrArg (fun k => K.X k) h)).hom'

theorem castLin_apply (K : ComplexOf R) {j j' : ℤ} (h : j = j') (x : ↥(K.X j)) :
    castLin K h x = cast (congrArg (fun k => ↥(K.X k)) h) x :=
  eqToHom_hom'_apply _ _

/-- 沿次数相等搬移元素与微分可交换。 -/
theorem castLin_d (K : ComplexOf R) {j j' : ℤ} (h : j = j') (x : ↥(K.X j)) :
    (K.d j' (j' + 1)).hom' (castLin K h x) =
      castLin K (show j + 1 = j' + 1 from by omega) ((K.d j (j + 1)).hom' x) := by
  subst h
  rfl

/-- 沿次数相等搬移元素与链映射可交换。 -/
theorem castLin_f {A B : ComplexOf R} (g : A ⟶ B) {j j' : ℤ} (h : j = j') (x : ↥(A.X j)) :
    (g.f j').hom' (castLin A h x) = castLin B h ((g.f j).hom' x) := by
  subst h
  rfl

/-- 乘积类型上的 `congrArg` 搬移可以逐分量进行。 -/
theorem cast_congrArg_prod3 {f₁ f₂ f₃ : ℤ → Type} {j j' : ℤ} (h : j = j')
    (x₁ : f₁ j) (x₂ : f₂ j) (x₃ : f₃ j) :
    cast (congrArg (fun k => f₁ k × f₂ k × f₃ k) h) (x₁, x₂, x₃) =
      (cast (congrArg f₁ h) x₁, cast (congrArg f₂ h) x₂, cast (congrArg f₃ h) x₃) := by
  subst h
  rfl

/-- `congrArg` 搬移与其逆互逆。 -/
theorem cast_congrArg_symm {f : ℤ → Type} {j j' : ℤ} (h : j = j') (x : f j') :
    cast (congrArg f h) (cast (congrArg f h).symm x) = x := by
  subst h
  rfl

/-- 总复形微分在次数对 `(q - 1, q)` 上的公式。 -/
theorem threeColumnTotal_d_prev {A B C : ComplexOf R} (i : A ⟶ B) (p : B ⟶ C) (hip : i ≫ p = 0)
    (q : ℤ) :
    (threeColumnTotal R i p hip).d (q - 1) q =
      threeColumnD R i p (q - 1) ≫ CategoryTheory.eqToHom
        (congrArg (fun j => (threeColumnTotal R i p hip).X j) (show q - 1 + 1 = q by omega)) := by
  apply ModuleCat.Hom.ext
  apply LinearMap.ext
  intro y
  show (dite (q - 1 + 1 = q) (fun h => threeColumnD R i p (q - 1) ≫
      CategoryTheory.eqToHom (congrArg (fun j => (threeColumnTotal R i p hip).X j) h)) (fun _ => 0)).hom' y = _
  rw [dif_pos (show q - 1 + 1 = q by omega)]
  rfl

end Transport

end RelColumnAux

end ImplicitAtlas.Full.HA
