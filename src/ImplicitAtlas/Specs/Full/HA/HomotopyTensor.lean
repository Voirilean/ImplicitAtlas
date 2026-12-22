/-
HA07 · Pardon, Appendix A.7 (p. 128): Definitions A.7.1–A.7.2, Lemmas A.7.3–A.7.4, Definition A.7.5
and the Eilenberg–Zilber map (A.7.2).

一般交换环 `R` 系数的有限偏序同伦图、同伦余极限 (A.7.1)、顶点包含与右端缩小/锥、
同伦图态射及其诱导的总映射、复形张量积 (Koszul 符号)、乘积偏序上的张量图，
以及由乘积细分 (晶格路径 / shuffle) 诱导的 Eilenberg–Zilber 箭头 (A.7.2)。

SPEC 卡：只给定义与待证陈述；同伦图本身不带任何拟同构假设。
-/
import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.HA.GradedCoefficients

open CategoryTheory CategoryTheory.Limits

noncomputable section

namespace ImplicitAtlas.Full.HA

open scoped Classical DirectSum

/-! ## A.7.1 同伦图 -/

/-- 有限偏序 `S` 上的同伦图 (Pardon, Definition A.7.1)：对 `a ≤ b` 给复形 `obj a b h`，
对 `a ≤ c ≤ d ≤ b` 给相容态射 `obj a b → obj c d`。只要求恒等与复合律；不要求任何
态射是拟同构 (该假设只出现在引理 A.7.3/A.7.4)。 -/
structure Diagram (R : Type) [CommRing R] (S : Type) [PartialOrder S] [Fintype S] where
  obj (a b : S) (h : a ≤ b) : ComplexOf R
  map {a b c d : S} (h : a ≤ b) (i : c ≤ d) (l : a ≤ c) (r : d ≤ b) : obj a b h ⟶ obj c d i
  map_id {a b : S} (h : a ≤ b) : map h h le_rfl le_rfl = 𝟙 (obj a b h)
  map_comp {a b c d e f : S} (h : a ≤ b) (i : c ≤ d) (j : e ≤ f)
      (l : a ≤ c) (r : d ≤ b) (l' : c ≤ e) (r' : f ≤ d) :
    map h i l r ≫ map i j l' r' = map h j (l.trans l') (r'.trans r)

section Core

variable {R : Type} [CommRing R] {S : Type} [PartialOrder S] [Fintype S]

/-- 常值复形 (恒等结构映射) 是同伦图。 -/
def Diagram.const (C : ComplexOf R) : Diagram R S where
  obj _ _ _ := C
  map _ _ _ _ := 𝟙 C
  map_id _ := rfl
  map_comp _ _ _ _ _ _ _ := Category.id_comp _

/-- 严格链 `s₀ < ⋯ < s_p` (nerve 的非退化 `p`-单形)，脚注 45。 -/
abbrev BarFlag (S : Type) [PartialOrder S] (p : ℕ) := Fin (p + 1) ↪o S

/-- 删去严格链的第 `i` 项。 -/
def flagFace {p : ℕ} (σ : BarFlag S (p + 1)) (i : Fin (p + 2)) : BarFlag S p :=
  (Fin.succAboveOrderEmb i).trans σ

/-- (A.7.1) 中链 `σ` 对应的被加项：首末两项的复形 `A_{s₀, s_p}`。 -/
def flagValue (F : Diagram R S) {p : ℕ} (σ : BarFlag S p) : ComplexOf R :=
  F.obj (σ 0) (σ (Fin.last p)) (σ.monotone (Fin.zero_le _))

/-- 删去第 `i` 项诱导的被加项之间的映射 (收缩区间的结构映射)。 -/
def flagFaceMap (F : Diagram R S) {p : ℕ} (σ : BarFlag S (p + 1)) (i : Fin (p + 2)) :
    flagValue F σ ⟶ flagValue F (flagFace σ i) :=
  F.map (σ.monotone (Fin.zero_le (Fin.last (p + 1))))
    ((flagFace σ i).monotone (Fin.zero_le (Fin.last p)))
    (σ.monotone (Fin.zero_le (i.succAbove 0)))
    (σ.monotone (Fin.le_last (i.succAbove (Fin.last p))))

/-! ## A.7.2 同伦余极限 (A.7.1)：第 `p` 列、水平微分、内部微分 -/

/-- 第 `p` 列在内部次数 `q`：对长 `p+1` 的严格链求和。 -/
abbrev flagColumn (F : Diagram R S) (p : ℕ) (q : ℤ) : Type :=
  ⨁ σ : BarFlag S p, ↥((flagValue F σ).X q)

/-- 链 `σ` 对应被加项的入射。 -/
def flagIn (F : Diagram R S) (p : ℕ) (q : ℤ) (σ : BarFlag S p) :
    ↥((flagValue F σ).X q) →ₗ[R] flagColumn F p q :=
  DirectSum.lof R (BarFlag S p) (fun τ => ↥((flagValue F τ).X q)) σ

/-- 水平微分 (减小 `p`)：删一项的交替和，符号 `(-1)^i`，`i` 自零计起。 -/
def flagHorizontal (F : Diagram R S) (p : ℕ) (q : ℤ) :
    flagColumn F (p + 1) q →ₗ[R] flagColumn F p q :=
  DirectSum.toModule R (BarFlag S (p + 1)) (flagColumn F p q) fun σ =>
    ∑ i : Fin (p + 2), ((-1 : R) ^ i.val) •
      (flagIn F p q (flagFace σ i)).comp ((flagFaceMap F σ i).f q).hom

/-- 内部微分：逐被加项取 `A_{s,t}` 的微分。 -/
def flagInternal (F : Diagram R S) (p : ℕ) (a b : ℤ) : flagColumn F p a →ₗ[R] flagColumn F p b :=
  DirectSum.toModule R (BarFlag S p) (flagColumn F p b) fun σ =>
    (flagIn F p b σ).comp ((flagValue F σ).d a b).hom


variable (F : Diagram R S) (p : ℕ) (q : ℤ)

/-- The differential on a summand. -/
theorem flagHorizontal_in (σ : BarFlag S (p + 1)) (x : (flagValue F σ).X q) :
    flagHorizontal F p q (flagIn F (p + 1) q σ x) =
      ∑ i : Fin (p + 2), ((-1 : R) ^ i.val) •
        flagIn F p q (flagFace σ i) ((flagFaceMap F σ i).f q x) := by
  simp only [flagHorizontal, flagIn, DirectSum.toModule_lof, LinearMap.coeFn_sum,
    Finset.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply]

/-! ### Simplicial identity for two deletions -/

omit [Fintype S] in
/-- Deleting `σ_i` and then the `j`-th remaining entry, for `j < i`, deletes the same two entries
as deleting `σ_j` and then the `(i-1)`-st remaining entry. -/
theorem flagFace_flagFace_of_lt (σ : BarFlag S (p + 2)) (i : Fin (p + 3)) (j : Fin (p + 2))
    (i' : Fin (p + 3)) (j' : Fin (p + 2)) (hj : j.val < i.val) (hi' : i'.val = j.val)
    (hj' : j'.val + 1 = i.val) :
    flagFace (flagFace σ i) j = flagFace (flagFace σ i') j' := by
  refine DFunLike.ext _ _ fun k => ?_
  show σ (i.succAbove (j.succAbove k)) = σ (i'.succAbove (j'.succAbove k))
  rw [fin_succAbove_succAbove_of_lt i j i' j' k hj hi' hj']

/-! ### Equal flags give equal terms -/

/-- Two flags that are equal contribute the same term, whichever proofs are used for the
contracted interval. -/
theorem flagIn_map_congr {τ τ' : BarFlag S p} (hτ : τ = τ') {a b : S} (h0 : a ≤ b)
    (l : a ≤ τ 0) (r : τ (Fin.last p) ≤ b) (l' : a ≤ τ' 0) (r' : τ' (Fin.last p) ≤ b)
    (x : (F.obj a b h0).X q) :
    flagIn F p q τ ((F.map h0 (τ.monotone (Fin.zero_le _)) l r).f q x) =
      flagIn F p q τ' ((F.map h0 (τ'.monotone (Fin.zero_le _)) l' r').f q x) := by
  subst hτ
  rfl

/-- The term of the double deletion `σ ↦ σ ∖ σ_i ↦ (σ ∖ σ_i) ∖ (σ ∖ σ_i)_j`. -/
def flagDoubleFace (σ : BarFlag S (p + 2)) (y : (flagValue F σ).X q) (i : Fin (p + 3))
    (j : Fin (p + 2)) : flagColumn F p q :=
  flagIn F p q (flagFace (flagFace σ i) j)
    ((flagFaceMap F (flagFace σ i) j).f q ((flagFaceMap F σ i).f q y))

/-- The composite of the two face maps is the structure map of the doubly contracted interval. -/
theorem flagDoubleFace_eq (σ : BarFlag S (p + 2)) (y : (flagValue F σ).X q) (i : Fin (p + 3))
    (j : Fin (p + 2)) :
    flagDoubleFace F p q σ y i j =
      flagIn F p q (flagFace (flagFace σ i) j)
        ((F.map (σ.monotone (Fin.zero_le (Fin.last (p + 2))))
          ((flagFace (flagFace σ i) j).monotone (Fin.zero_le (Fin.last p)))
          (σ.monotone (Fin.zero_le (i.succAbove (j.succAbove 0))))
          (σ.monotone (Fin.le_last (i.succAbove (j.succAbove (Fin.last p)))))).f q y) := by
  have h := F.map_comp (σ.monotone (Fin.zero_le (Fin.last (p + 2))))
    ((flagFace σ i).monotone (Fin.zero_le (Fin.last (p + 1))))
    ((flagFace (flagFace σ i) j).monotone (Fin.zero_le (Fin.last p)))
    (σ.monotone (Fin.zero_le (i.succAbove 0)))
    (σ.monotone (Fin.le_last (i.succAbove (Fin.last (p + 1)))))
    ((flagFace σ i).monotone (Fin.zero_le (j.succAbove 0)))
    ((flagFace σ i).monotone (Fin.le_last (j.succAbove (Fin.last p))))
  exact congrArg (fun m : flagValue F σ ⟶ flagValue F (flagFace (flagFace σ i) j) =>
    flagIn F p q (flagFace (flagFace σ i) j) (m.f q y)) h

/-- The two deletions `(i, j)` and `(i', j')` with `j < i`, `i' = j` and `j' = i - 1` give the same
term. -/
theorem flagDoubleFace_pair (σ : BarFlag S (p + 2)) (y : (flagValue F σ).X q) (i : Fin (p + 3))
    (j : Fin (p + 2)) (i' : Fin (p + 3)) (j' : Fin (p + 2)) (hj : j.val < i.val)
    (hi' : i'.val = j.val) (hj' : j'.val + 1 = i.val) :
    flagDoubleFace F p q σ y i j = flagDoubleFace F p q σ y i' j' := by
  rw [flagDoubleFace_eq, flagDoubleFace_eq]
  exact flagIn_map_congr F p q (flagFace_flagFace_of_lt p σ i j i' j' hj hi' hj') _ _ _ _ _ y

/-! ### The square vanishes -/

/-- The signed terms of the pair `(i, j)`, `(j, i - 1)` cancel. -/
theorem flagDoubleFace_cancel (σ : BarFlag S (p + 2)) (y : (flagValue F σ).X q) (i : Fin (p + 3))
    (j : Fin (p + 2)) (i' : Fin (p + 3)) (j' : Fin (p + 2)) (hj : j.val < i.val)
    (hi' : i'.val = j.val) (hj' : j'.val + 1 = i.val) :
    (((-1 : R) ^ i.val) * ((-1 : R) ^ j.val)) • flagDoubleFace F p q σ y i j +
      (((-1 : R) ^ i'.val) * ((-1 : R) ^ j'.val)) • flagDoubleFace F p q σ y i' j' = 0 := by
  rw [← flagDoubleFace_pair F p q σ y i j i' j' hj hi' hj', ← add_smul]
  have h1 : i.val = j'.val + 1 := by omega
  have h2 : (-1 : R) ^ i.val * (-1) ^ j.val + (-1) ^ i'.val * (-1) ^ j'.val = 0 := by
    rw [h1, hi']
    ring
  rw [h2, zero_smul]

/-- The double sum over all pairs of deleted positions vanishes. -/
theorem flagDoubleFace_sum_zero (σ : BarFlag S (p + 2)) (y : (flagValue F σ).X q) :
    ∑ a : Fin (p + 3) × Fin (p + 2),
      (((-1 : R) ^ a.1.val) * ((-1 : R) ^ a.2.val)) • flagDoubleFace F p q σ y a.1 a.2 = 0 := by
  refine Finset.sum_involution (fun a _ => barPairInv p a) ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩ _
    by_cases hij : j.val < i.val
    · have e1 := barPairInv_fst_of_lt p (a := (i, j)) hij
      have e2 := barPairInv_snd_of_lt p (a := (i, j)) hij
      exact flagDoubleFace_cancel F p q σ y i j (barPairInv p (i, j)).1 (barPairInv p (i, j)).2
        hij e1 (by simp only at e2; omega)
    · have e1 := barPairInv_fst_of_ge p (a := (i, j)) hij
      have e2 := barPairInv_snd_of_ge p (a := (i, j)) hij
      rw [add_comm]
      exact flagDoubleFace_cancel F p q σ y (barPairInv p (i, j)).1 (barPairInv p (i, j)).2 i j
        (by simp only at e1 e2 hij ⊢; omega) (by simp only at e2 ⊢; omega)
        (by simp only at e1 ⊢; omega)
  · intro a _ _
    exact barPairInv_ne p a
  · intro a _
    exact Finset.mem_univ _
  · intro a _
    exact barPairInv_barPairInv p a

/-- Two consecutive horizontal differentials vanish on a summand. -/
theorem flagHorizontal_sq_in (σ : BarFlag S (p + 2)) (y : (flagValue F σ).X q) :
    flagHorizontal F p q (flagHorizontal F (p + 1) q (flagIn F (p + 2) q σ y)) = 0 := by
  have h1 : flagHorizontal F (p + 1) q (flagIn F (p + 2) q σ y) =
      ∑ i : Fin (p + 3), ((-1 : R) ^ i.val) •
        flagIn F (p + 1) q (flagFace σ i) ((flagFaceMap F σ i).f q y) :=
    flagHorizontal_in F (p + 1) q σ y
  rw [h1, map_sum]
  have h2 : ∀ i : Fin (p + 3), flagHorizontal F p q (((-1 : R) ^ i.val) •
        flagIn F (p + 1) q (flagFace σ i) ((flagFaceMap F σ i).f q y)) =
      ∑ j : Fin (p + 2), (((-1 : R) ^ i.val) * ((-1 : R) ^ j.val)) • flagDoubleFace F p q σ y i j :=
    fun i => by
      rw [map_smul, flagHorizontal_in, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_smul]
      rfl
  rw [Finset.sum_congr rfl fun i _ => h2 i]
  exact (Fintype.sum_prod_type fun a : Fin (p + 3) × Fin (p + 2) =>
    (((-1 : R) ^ a.1.val) * ((-1 : R) ^ a.2.val)) • flagDoubleFace F p q σ y a.1 a.2).symm.trans
    (flagDoubleFace_sum_zero F p q σ y)

/-- Two consecutive horizontal differentials compose to zero. -/
theorem flagHorizontal_sq (x : flagColumn F (p + 2) q) :
    flagHorizontal F p q (flagHorizontal F (p + 1) q x) = 0 := by
  have key : (flagHorizontal F p q).comp (flagHorizontal F (p + 1) q) = 0 := by
    refine DirectSum.linearMap_ext R fun σ => LinearMap.ext fun y => ?_
    exact flagHorizontal_sq_in F p q σ y
  exact LinearMap.congr_fun key x


/-- The term of total degree `q`: in column `p` the internal degree is `q + p`. -/
abbrev flagSum (q : ℤ) : Type := ⨁ p : ℕ, flagColumn F p (q + (p : ℤ))

/-- The inclusion of the column `p` into the term of total degree `q`. -/
def flagSumIn (p : ℕ) (q : ℤ) : flagColumn F p (q + (p : ℤ)) →ₗ[R] flagSum F q :=
  DirectSum.lof R ℕ (fun r => flagColumn F r (q + (r : ℤ))) p

theorem flagInternal_in (p : ℕ) (a b : ℤ) (σ : BarFlag S p) (x : (flagValue F σ).X a) :
    flagInternal F p a b (flagIn F p a σ x) = flagIn F p b σ ((flagValue F σ).d a b x) := by
  simp only [flagInternal, flagIn, DirectSum.toModule_lof, LinearMap.comp_apply]

theorem flagInternal_sq (p : ℕ) (a b c : ℤ) (y : flagColumn F p a) :
    flagInternal F p b c (flagInternal F p a b y) = 0 := by
  have key : (flagInternal F p b c).comp (flagInternal F p a b) = 0 := by
    refine DirectSum.linearMap_ext R fun σ => LinearMap.ext fun x => ?_
    show flagInternal F p b c (flagInternal F p a b (flagIn F p a σ x)) = 0
    rw [flagInternal_in, flagInternal_in]
    have h0 : ((flagValue F σ).d b c) (((flagValue F σ).d a b) x) = 0 := by
      rw [← ModuleCat.comp_apply, HomologicalComplex.d_comp_d]
      rfl
    rw [h0, map_zero]
  exact LinearMap.congr_fun key y

theorem flagFaceMap_comm {p : ℕ} (σ : BarFlag S (p + 1)) (i : Fin (p + 2)) (a b : ℤ)
    (y : (flagValue F σ).X a) :
    (flagValue F (flagFace σ i)).d a b ((flagFaceMap F σ i).f a y) =
      (flagFaceMap F σ i).f b ((flagValue F σ).d a b y) := by
  rw [← ModuleCat.comp_apply, HomologicalComplex.Hom.comm, ModuleCat.comp_apply]

/-- The horizontal differential commutes with the internal one. -/
theorem flagInternal_flagHorizontal (p : ℕ) (a b : ℤ) (x : flagColumn F (p + 1) a) :
    flagInternal F p a b (flagHorizontal F p a x) =
      flagHorizontal F p b (flagInternal F (p + 1) a b x) := by
  have key : (flagInternal F p a b).comp (flagHorizontal F p a) =
      (flagHorizontal F p b).comp (flagInternal F (p + 1) a b) := by
    refine DirectSum.linearMap_ext R fun σ => LinearMap.ext fun y => ?_
    show flagInternal F p a b (flagHorizontal F p a (flagIn F (p + 1) a σ y)) =
      flagHorizontal F p b (flagInternal F (p + 1) a b (flagIn F (p + 1) a σ y))
    rw [flagHorizontal_in, flagInternal_in, map_sum, flagHorizontal_in]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, flagInternal_in, flagFaceMap_comm]
  exact LinearMap.congr_fun key x

/-! ### Regraded horizontal step -/

/-- The horizontal differential with an explicit identification of internal degrees. -/
def flagHStep (p : ℕ) {a b : ℤ} (e : a = b) : flagColumn F (p + 1) a →ₗ[R] flagColumn F p b := by
  subst e
  exact flagHorizontal F p a

theorem flagHStep_apply (p : ℕ) {a b : ℤ} (e : a = b) (x : flagColumn F (p + 1) a) :
    flagHStep F p e x = cast (congrArg (flagColumn F p) e) (flagHorizontal F p a x) := by
  subst e
  rfl

theorem flagHStep_sq (p : ℕ) {a b c : ℤ} (e : a = b) (e' : b = c) (x : flagColumn F (p + 2) a) :
    flagHStep F p e' (flagHStep F (p + 1) e x) = 0 := by
  subst e
  subst e'
  exact flagHorizontal_sq F p a x

theorem flagInternal_flagHStep (p : ℕ) {a b a' b' : ℤ} (e : a = b) (e' : a' = b')
    (x : flagColumn F (p + 1) a) :
    flagInternal F p b b' (flagHStep F p e x) = flagHStep F p e' (flagInternal F (p + 1) a a' x) := by
  subst e
  subst e'
  exact flagInternal_flagHorizontal F p a a' x

/-- Column degrees match: `q + (p + 1) = (q + 1) + p`. -/
theorem flag_succ_eq (q : ℤ) (p : ℕ) : q + ((p + 1 : ℕ) : ℤ) = q + 1 + (p : ℤ) := by omega

/-! ### The total differential -/

/-- The horizontal part, column by column. -/
def flagHorComp (q : ℤ) : (p : ℕ) → flagColumn F p (q + (p : ℤ)) →ₗ[R] flagSum F (q + 1)
  | 0 => 0
  | p + 1 => (flagSumIn F p (q + 1)).comp (flagHStep F p (flag_succ_eq q p))

/-- The internal part, column by column, with the sign `(-1)^p`. -/
def flagVerComp (q : ℤ) (p : ℕ) : flagColumn F p (q + (p : ℤ)) →ₗ[R] flagSum F (q + 1) :=
  (flagSumIn F p (q + 1)).comp (((-1 : R) ^ p) • flagInternal F p (q + (p : ℤ)) (q + 1 + (p : ℤ)))

/-- The horizontal part of the total differential. -/
def flagHor (q : ℤ) : flagSum F q →ₗ[R] flagSum F (q + 1) :=
  DirectSum.toModule R ℕ (flagSum F (q + 1)) (flagHorComp F q)

/-- The internal part of the total differential. -/
def flagVer (q : ℤ) : flagSum F q →ₗ[R] flagSum F (q + 1) :=
  DirectSum.toModule R ℕ (flagSum F (q + 1)) (flagVerComp F q)

/-- The total differential. -/
def flagD (q : ℤ) : flagSum F q →ₗ[R] flagSum F (q + 1) := flagHor F q + flagVer F q

theorem flagHor_in_zero (q : ℤ) (y : flagColumn F 0 (q + ((0 : ℕ) : ℤ))) :
    flagHor F q (flagSumIn F 0 q y) = 0 := by
  simp only [flagHor, flagSumIn, DirectSum.toModule_lof]
  rfl

theorem flagHor_in_succ (q : ℤ) (p : ℕ) (y : flagColumn F (p + 1) (q + ((p + 1 : ℕ) : ℤ))) :
    flagHor F q (flagSumIn F (p + 1) q y) =
      flagSumIn F p (q + 1) (flagHStep F p (flag_succ_eq q p) y) := by
  simp only [flagHor, flagSumIn, DirectSum.toModule_lof]
  rfl

theorem flagVer_in (q : ℤ) (p : ℕ) (y : flagColumn F p (q + (p : ℤ))) :
    flagVer F q (flagSumIn F p q y) =
      ((-1 : R) ^ p) • flagSumIn F p (q + 1)
        (flagInternal F p (q + (p : ℤ)) (q + 1 + (p : ℤ)) y) := by
  simp only [flagVer, flagSumIn, DirectSum.toModule_lof]
  simp [flagVerComp, flagSumIn]

theorem flagHor_hor (q : ℤ) (x : flagSum F q) :
    flagHor F (q + 1) (flagHor F q x) = 0 := by
  have key : (flagHor F (q + 1)).comp (flagHor F q) = 0 := by
    refine DirectSum.linearMap_ext R fun p => LinearMap.ext fun y => ?_
    show flagHor F (q + 1) (flagHor F q (flagSumIn F p q y)) = 0
    cases p with
    | zero => rw [flagHor_in_zero, map_zero]
    | succ p =>
      rw [flagHor_in_succ]
      cases p with
      | zero => rw [flagHor_in_zero]
      | succ p => rw [flagHor_in_succ, flagHStep_sq, map_zero]
  exact LinearMap.congr_fun key x

theorem flagVer_ver (q : ℤ) (x : flagSum F q) :
    flagVer F (q + 1) (flagVer F q x) = 0 := by
  have key : (flagVer F (q + 1)).comp (flagVer F q) = 0 := by
    refine DirectSum.linearMap_ext R fun p => LinearMap.ext fun y => ?_
    show flagVer F (q + 1) (flagVer F q (flagSumIn F p q y)) = 0
    rw [flagVer_in, map_smul, flagVer_in, flagInternal_sq, map_zero, smul_zero, smul_zero]
  exact LinearMap.congr_fun key x

theorem flagHor_ver (q : ℤ) (x : flagSum F q) :
    flagHor F (q + 1) (flagVer F q x) + flagVer F (q + 1) (flagHor F q x) = 0 := by
  have key : (flagHor F (q + 1)).comp (flagVer F q) + (flagVer F (q + 1)).comp (flagHor F q) = 0 := by
    refine DirectSum.linearMap_ext R fun p => LinearMap.ext fun y => ?_
    show flagHor F (q + 1) (flagVer F q (flagSumIn F p q y)) +
      flagVer F (q + 1) (flagHor F q (flagSumIn F p q y)) = 0
    cases p with
    | zero => rw [flagVer_in, map_smul, flagHor_in_zero, flagHor_in_zero, smul_zero, map_zero, add_zero]
    | succ p =>
      rw [flagVer_in, map_smul, flagHor_in_succ, flagHor_in_succ, flagVer_in,
        flagInternal_flagHStep F p (flag_succ_eq q p) (flag_succ_eq (q + 1) p),
        ← add_smul]
      have h : ((-1 : R) ^ (p + 1) + (-1 : R) ^ p) = 0 := by ring
      rw [h, zero_smul]
  exact LinearMap.congr_fun key x

theorem flagD_sq (q : ℤ) (x : flagSum F q) : flagD F (q + 1) (flagD F q x) = 0 := by
  have h := flagHor_ver F q x
  simp only [flagD, LinearMap.add_apply, map_add, flagHor_hor, flagVer_ver, zero_add, add_zero]
  exact (add_comm _ _).trans h

/-- The total complex of the homotopy colimit of a diagram `F : S ⥤ Ch(R)` over a finite
poset: degree `q` is the direct sum of the columns `p ↦ (flagValue F σ).X (q + p)`. -/
def totalDiagram : ComplexOf R :=
  CochainComplex.of (fun q => ModuleCat.of R (flagSum F q))
    (fun q => ModuleCat.ofHom (flagD F q))
    (by
      intro q
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact flagD_sq F q x)

theorem totalDiagram_d (q : ℤ) : (totalDiagram F).d q (q + 1) = ModuleCat.ofHom (flagD F q) :=
  CochainComplex.of_d _ _ _ q

theorem totalDiagram_zero (q : ℤ) (σ : BarFlag S 0) (x : (flagValue F σ).X (q + ((0 : ℕ) : ℤ))) :
    (totalDiagram F).d q (q + 1) (flagSumIn F 0 q (flagIn F 0 _ σ x)) =
      flagSumIn F 0 (q + 1) (flagIn F 0 _ σ
        ((flagValue F σ).d (q + ((0 : ℕ) : ℤ)) (q + 1 + ((0 : ℕ) : ℤ)) x)) := by
  rw [totalDiagram_d]
  show flagD F q _ = _
  rw [flagD, LinearMap.add_apply, flagHor_in_zero, flagVer_in, flagInternal_in, pow_zero, one_smul,
    zero_add]

theorem totalDiagram_succ (q : ℤ) (p : ℕ) (σ : BarFlag S (p + 1))
    (x : (flagValue F σ).X (q + ((p + 1 : ℕ) : ℤ))) :
    (totalDiagram F).d q (q + 1) (flagSumIn F (p + 1) q (flagIn F (p + 1) _ σ x)) =
      flagSumIn F p (q + 1)
        (cast (congrArg (flagColumn F p)
          (show q + ((p + 1 : ℕ) : ℤ) = q + 1 + (p : ℤ) by omega))
          (flagHorizontal F p _ (flagIn F (p + 1) _ σ x))) +
      ((-1 : R) ^ (p + 1)) • flagSumIn F (p + 1) (q + 1)
        (flagIn F (p + 1) _ σ ((flagValue F σ).d (q + ((p + 1 : ℕ) : ℤ))
          (q + 1 + ((p + 1 : ℕ) : ℤ)) x)) := by
  rw [totalDiagram_d]
  show flagD F q _ = _
  rw [flagD, LinearMap.add_apply, flagHor_in_succ, flagVer_in, flagInternal_in, flagHStep_apply]


theorem totalDiagram_obj (q : ℤ) : (totalDiagram F).X q = ModuleCat.of R (flagSum F q) := rfl


/-! ## 次数转移、顶点包含与右端缩小/锥 -/

/-- 相等次数之间复形项的恒等线性映射。 -/
def castX (C : ComplexOf R) {a b : ℤ} (h : a = b) : ↥(C.X a) →ₗ[R] ↥(C.X b) :=
  (eqToHom (congrArg C.X h)).hom

theorem castX_d (C : ComplexOf R) {a a' b b' : ℤ} (ha : a = a') (hb : b = b') (x : ↥(C.X a)) :
    C.d a' b' (castX C ha x) = castX C hb (C.d a b x) := by
  subst ha
  subst hb
  simp [castX]

/-- 长度 0 的链：顶点 `s`。 -/
def vertexFlag (s : S) : BarFlag S 0 :=
  OrderEmbedding.ofStrictMono (fun _ => s)
    (fun a b h => by
      have h1 := Fin.eq_zero a
      have h2 := Fin.eq_zero b
      rw [h1, h2] at h
      exact absurd h (lt_irrefl _))

theorem flagValue_vertexFlag (s : S) : flagValue F (vertexFlag s) = F.obj s s le_rfl := rfl

/-- 顶点 `s` 处 `A_{s,s}` 到第 0 列的入射 (次数 `q` 的线性映射)。 -/
def vertexInclAux (s : S) (q : ℤ) : ↥((F.obj s s le_rfl).X q) →ₗ[R] flagSum F q :=
  (flagSumIn F 0 q).comp ((flagIn F 0 (q + ((0 : ℕ) : ℤ)) (vertexFlag s)).comp
    (castX (flagValue F (vertexFlag s)) (by simp : q = q + ((0 : ℕ) : ℤ))))

theorem flagD_zero_in (q : ℤ) (y : flagColumn F 0 (q + ((0 : ℕ) : ℤ))) :
    flagD F q (flagSumIn F 0 q y) =
      flagSumIn F 0 (q + 1) (flagInternal F 0 (q + ((0 : ℕ) : ℤ)) (q + 1 + ((0 : ℕ) : ℤ)) y) := by
  rw [flagD, LinearMap.add_apply, flagHor_in_zero, flagVer_in, pow_zero, one_smul, zero_add]

theorem flagD_succ_in (q : ℤ) (p : ℕ) (y : flagColumn F (p + 1) (q + ((p + 1 : ℕ) : ℤ))) :
    flagD F q (flagSumIn F (p + 1) q y) =
      flagSumIn F p (q + 1) (flagHStep F p (flag_succ_eq q p) y) +
      ((-1 : R) ^ (p + 1)) • flagSumIn F (p + 1) (q + 1)
        (flagInternal F (p + 1) (q + ((p + 1 : ℕ) : ℤ)) (q + 1 + ((p + 1 : ℕ) : ℤ)) y) := by
  rw [flagD, LinearMap.add_apply, flagHor_in_succ, flagVer_in]

/-- 顶点包含 `A_{s,s} → hocolim A`：嵌入第 0 列、链 `(s)` 的被加项 (Lemma A.7.3 的自然箭头)。 -/
def vertexIncl (s : S) : F.obj s s le_rfl ⟶ totalDiagram F where
  f q := ModuleCat.ofHom (vertexInclAux F s q)
  comm' := by
    intro i j hij
    rw [ComplexShape.up_Rel] at hij
    subst hij
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rw [totalDiagram_d]
    show flagD F i (vertexInclAux F s i x) = vertexInclAux F s (i + 1) ((F.obj s s le_rfl).d i (i + 1) x)
    simp only [vertexInclAux, LinearMap.comp_apply]
    rw [flagD_zero_in, flagInternal_in]
    have := castX_d (flagValue F (vertexFlag s)) (by simp : i = i + ((0 : ℕ) : ℤ))
      (by simp : i + 1 = i + 1 + ((0 : ℕ) : ℤ)) x
    exact congrArg (fun z => flagSumIn F 0 (i + 1) (flagIn F 0 (i + 1 + ((0 : ℕ) : ℤ)) (vertexFlag s) z)) this

/-- 右端缩小 `A_{s,t} → A_{s,t'}` (`s ≼ t' ≼ t`)：同伦图的结构映射 (Lemma A.7.3 的假设箭头)。 -/
def rightShrink {s t t' : S} (h : s ≤ t) (h' : s ≤ t') (r : t' ≤ t) :
    F.obj s t h ⟶ F.obj s t' h' :=
  F.map h h' le_rfl r

/-- 右端缩小的映射锥 `[A^{•+1}_{s,t} → A^•_{s,t'}]` (A.7.3 证明中缀数商的直和项)。 -/
def rightShrinkCone {s t t' : S} (h : s ≤ t) (h' : s ≤ t') (r : t' ≤ t) : ComplexOf R :=
  cone (rightShrink F h h' r)

/-- 锥到 `A_{s,t'}` 的包含箭头 (`B → cone`)。 -/
def rightShrinkConeIncl {s t t' : S} (h : s ≤ t) (h' : s ≤ t') (r : t' ≤ t) :
    F.obj s t' h' ⟶ rightShrinkCone F h h' r :=
  coneIncl (rightShrink F h h' r)

/-- Lemma A.7.3 的假设：每个右端缩小 `A_{s,t} → A_{s,t'}` 都是拟同构。 -/
def RightShrinkQuasiIso : Prop :=
  ∀ {s t t' : S} (h : s ≤ t) (h' : s ≤ t') (r : t' ≤ t), isQuasiIso (rightShrink F h h' r)

/-- 每个右端缩小的锥零调 (上一假设的锥形式)。 -/
def RightShrinkConeAcyclic : Prop :=
  ∀ {s t t' : S} (h : s ≤ t) (h' : s ≤ t') (r : t' ≤ t), Acyclic (rightShrinkCone F h h' r)

variable (R S) in
/-- Lemma A.7.3 (Terminal object for hocolim)：`S` 有唯一极大元 `top`，且右端缩小都是拟同构时，
自然包含 `A_{top,top} → hocolim A` 是拟同构 (待证)。 -/
def HocolimTerminalStatement : Prop :=
  ∀ (F : Diagram R S) (top : S), IsMax top → (∀ s : S, IsMax s → s = top) →
    RightShrinkQuasiIso F → isQuasiIso (vertexIncl F top)

/-! ## A.7.4 同伦图态射与诱导的总映射 -/

/-- 同伦图之间的相容态射：逐区间的链映射，且与结构映射交换。 -/
structure DiagramHom (F G : Diagram R S) where
  app (a b : S) (h : a ≤ b) : F.obj a b h ⟶ G.obj a b h
  naturality {a b c d : S} (h : a ≤ b) (i : c ≤ d) (l : a ≤ c) (r : d ≤ b) :
    F.map h i l r ≫ app c d i = app a b h ≫ G.map h i l r

variable {F} {G : Diagram R S}

/-- 逐列诱导的线性映射。 -/
def flagColumnMap (u : DiagramHom F G) (p : ℕ) (a : ℤ) : flagColumn F p a →ₗ[R] flagColumn G p a :=
  DirectSum.toModule R (BarFlag S p) (flagColumn G p a) fun σ =>
    (flagIn G p a σ).comp
      ((u.app (σ 0) (σ (Fin.last p)) (σ.monotone (Fin.zero_le _))).f a).hom

theorem flagColumnMap_in (u : DiagramHom F G) (p : ℕ) (a : ℤ) (σ : BarFlag S p)
    (x : (flagValue F σ).X a) :
    flagColumnMap u p a (flagIn F p a σ x) =
      flagIn G p a σ ((u.app (σ 0) (σ (Fin.last p)) (σ.monotone (Fin.zero_le _))).f a x) := by
  simp only [flagColumnMap, flagIn, DirectSum.toModule_lof, LinearMap.comp_apply]
  rfl

theorem flagColumnMap_internal (u : DiagramHom F G) (p : ℕ) (a b : ℤ) (x : flagColumn F p a) :
    flagInternal G p a b (flagColumnMap u p a x) = flagColumnMap u p b (flagInternal F p a b x) := by
  have key : (flagInternal G p a b).comp (flagColumnMap u p a) =
      (flagColumnMap u p b).comp (flagInternal F p a b) := by
    refine DirectSum.linearMap_ext R fun σ => LinearMap.ext fun y => ?_
    show flagInternal G p a b (flagColumnMap u p a (flagIn F p a σ y)) =
      flagColumnMap u p b (flagInternal F p a b (flagIn F p a σ y))
    rw [flagColumnMap_in, flagInternal_in, flagInternal_in, flagColumnMap_in]
    congr 1
    exact congrArg (fun m => ModuleCat.Hom.hom m y)
      (HomologicalComplex.Hom.comm (u.app (σ 0) (σ (Fin.last p)) (σ.monotone (Fin.zero_le _))) a b)
  exact LinearMap.congr_fun key x

theorem flagColumnMap_horizontal (u : DiagramHom F G) (p : ℕ) (a : ℤ) (x : flagColumn F (p + 1) a) :
    flagHorizontal G p a (flagColumnMap u (p + 1) a x) =
      flagColumnMap u p a (flagHorizontal F p a x) := by
  have key : (flagHorizontal G p a).comp (flagColumnMap u (p + 1) a) =
      (flagColumnMap u p a).comp (flagHorizontal F p a) := by
    refine DirectSum.linearMap_ext R fun σ => LinearMap.ext fun y => ?_
    show flagHorizontal G p a (flagColumnMap u (p + 1) a (flagIn F (p + 1) a σ y)) =
      flagColumnMap u p a (flagHorizontal F p a (flagIn F (p + 1) a σ y))
    rw [flagColumnMap_in, flagHorizontal_in, flagHorizontal_in, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, flagColumnMap_in]
    congr 2
    have h := u.naturality (σ.monotone (Fin.zero_le (Fin.last (p + 1))))
      ((flagFace σ i).monotone (Fin.zero_le (Fin.last p)))
      (σ.monotone (Fin.zero_le (i.succAbove 0)))
      (σ.monotone (Fin.le_last (i.succAbove (Fin.last p))))
    have h' := congrArg (fun m => HomologicalComplex.Hom.f m a) h
    simp only [HomologicalComplex.comp_f] at h'
    exact (congrArg (fun m => ModuleCat.Hom.hom m y) h').symm
  exact LinearMap.congr_fun key x

/-- 逐总次数诱导的线性映射。 -/
def flagSumMap (u : DiagramHom F G) (q : ℤ) : flagSum F q →ₗ[R] flagSum G q :=
  DirectSum.toModule R ℕ (flagSum G q) fun p =>
    (flagSumIn G p q).comp (flagColumnMap u p (q + (p : ℤ)))

theorem flagSumMap_in (u : DiagramHom F G) (q : ℤ) (p : ℕ) (y : flagColumn F p (q + (p : ℤ))) :
    flagSumMap u q (flagSumIn F p q y) = flagSumIn G p q (flagColumnMap u p (q + (p : ℤ)) y) := by
  simp only [flagSumMap, flagSumIn, DirectSum.toModule_lof, LinearMap.comp_apply]

theorem flagColumnMap_hstep (u : DiagramHom F G) (p : ℕ) {a b : ℤ} (e : a = b)
    (x : flagColumn F (p + 1) a) :
    flagHStep G p e (flagColumnMap u (p + 1) a x) = flagColumnMap u p b (flagHStep F p e x) := by
  subst e
  exact flagColumnMap_horizontal u p a x

theorem flagSumMap_comm (u : DiagramHom F G) (q : ℤ) (x : flagSum F q) :
    flagD G q (flagSumMap u q x) = flagSumMap u (q + 1) (flagD F q x) := by
  have key : (flagD G q).comp (flagSumMap u q) = (flagSumMap u (q + 1)).comp (flagD F q) := by
    refine DirectSum.linearMap_ext R fun p => LinearMap.ext fun y => ?_
    show flagD G q (flagSumMap u q (flagSumIn F p q y)) =
      flagSumMap u (q + 1) (flagD F q (flagSumIn F p q y))
    cases p with
    | zero =>
      rw [flagSumMap_in, flagD_zero_in, flagD_zero_in, flagSumMap_in, flagColumnMap_internal]
    | succ p =>
      rw [flagSumMap_in, flagD_succ_in, flagD_succ_in, map_add, map_smul, flagSumMap_in,
        flagSumMap_in, flagColumnMap_hstep u p (flag_succ_eq q p), flagColumnMap_internal]
  exact LinearMap.congr_fun key x

/-- 同伦图态射诱导的总复形链映射 (A.7.4 中的 `hocolim A → hocolim B`)。 -/
def totalMap (u : DiagramHom F G) : totalDiagram F ⟶ totalDiagram G where
  f q := ModuleCat.ofHom (flagSumMap u q)
  comm' := by
    intro i j hij
    rw [ComplexShape.up_Rel] at hij
    subst hij
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rw [totalDiagram_d, totalDiagram_d]
    exact flagSumMap_comm u i x

variable (R S) in
/-- Lemma A.7.4 (hocolim preserves quasi-isomorphisms)：相容的逐区间拟同构诱导总复形拟同构 (待证)。 -/
def HocolimQuasiIsoStatement : Prop :=
  ∀ {F G : Diagram R S} (u : DiagramHom F G),
    (∀ (a b : S) (h : a ≤ b), isQuasiIso (u.app a b h)) → isQuasiIso (totalMap u)


end Core

/-! ## A.7.5 复形张量积 (Koszul 符号) 与乘积偏序上的张量图 -/

section Tensor

variable {R : Type} [CommRing R]

/-- 次数 `n` 的张量指标：`i + j = n` 的整数对。 -/
abbrev TensorIdx (n : ℤ) : Type := {ij : ℤ × ℤ // ij.1 + ij.2 = n}

/-- 复形张量积的次数 `n` 项：`⨁_{i+j=n} A^i ⊗ B^j`。 -/
abbrev tensorTerm (A B : ComplexOf R) (n : ℤ) : Type :=
  ⨁ ij : TensorIdx n, TensorProduct R ↥(A.X ij.1.1) ↥(B.X ij.1.2)

/-- `(i, j)` 分量的入射。 -/
def tensorIn (A B : ComplexOf R) (n i j : ℤ) (h : i + j = n) :
    TensorProduct R ↥(A.X i) ↥(B.X j) →ₗ[R] tensorTerm A B n :=
  DirectSum.lof R (TensorIdx n) (fun ij => TensorProduct R ↥(A.X ij.1.1) ↥(B.X ij.1.2)) ⟨(i, j), h⟩

theorem shiftSign_succ (i : ℤ) : shiftSign R (i + 1) = - shiftSign R i := by
  unfold shiftSign
  have e1 : ¬ ((1 : ZMod 2) = 0) := by decide
  rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (parityOf i) with h | h
  · have h' : parityOf (i + 1) = 1 := by rw [parityOf_succ, h]; decide
    rw [h', h, if_neg e1, if_pos rfl]
  · have h' : parityOf (i + 1) = 0 := by rw [parityOf_succ, h]; decide
    rw [h', h, if_pos rfl, if_neg e1]
    simp

/-- 张量积复形的微分 (Koszul 符号)：`d(a ⊗ b) = da ⊗ b + (-1)^{|a|} a ⊗ db`。 -/
def tensorD (A B : ComplexOf R) (n : ℤ) : tensorTerm A B n →ₗ[R] tensorTerm A B (n + 1) :=
  DirectSum.toModule R (TensorIdx n) (tensorTerm A B (n + 1)) fun ij =>
    (tensorIn A B (n + 1) (ij.1.1 + 1) ij.1.2 (by have := ij.2; omega)).comp
        (TensorProduct.map (A.d ij.1.1 (ij.1.1 + 1)).hom LinearMap.id) +
      (shiftSign R ij.1.1) •
        (tensorIn A B (n + 1) ij.1.1 (ij.1.2 + 1) (by have := ij.2; omega)).comp
          (TensorProduct.map LinearMap.id (B.d ij.1.2 (ij.1.2 + 1)).hom)

theorem tensorD_in (A B : ComplexOf R) (n i j : ℤ) (h : i + j = n) (a : ↥(A.X i)) (b : ↥(B.X j)) :
    tensorD A B n (tensorIn A B n i j h (a ⊗ₜ[R] b)) =
      tensorIn A B (n + 1) (i + 1) j (by omega) (A.d i (i + 1) a ⊗ₜ[R] b) +
        shiftSign R i • tensorIn A B (n + 1) i (j + 1) (by omega) (a ⊗ₜ[R] B.d j (j + 1) b) := by
  simp only [tensorD, tensorIn, DirectSum.toModule_lof, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply]

theorem tensorD_sq (A B : ComplexOf R) (n : ℤ) (x : tensorTerm A B n) :
    tensorD A B (n + 1) (tensorD A B n x) = 0 := by
  have key : (tensorD A B (n + 1)).comp (tensorD A B n) = 0 := by
    refine DirectSum.linearMap_ext R fun ij => ?_
    refine TensorProduct.ext' fun a b => ?_
    have hij := ij.2
    show tensorD A B (n + 1) (tensorD A B n (tensorIn A B n ij.1.1 ij.1.2 ij.2 (a ⊗ₜ[R] b))) = 0
    rw [tensorD_in, map_add, map_smul, tensorD_in, tensorD_in]
    have hA : ∀ y : A.X ij.1.1, A.d (ij.1.1 + 1) (ij.1.1 + 1 + 1) (A.d ij.1.1 (ij.1.1 + 1) y) = 0 :=
      fun y => congrArg (fun f : A.X ij.1.1 ⟶ A.X (ij.1.1 + 1 + 1) => f y)
        (A.d_comp_d ij.1.1 (ij.1.1 + 1) (ij.1.1 + 1 + 1))
    have hB : ∀ y : B.X ij.1.2, B.d (ij.1.2 + 1) (ij.1.2 + 1 + 1) (B.d ij.1.2 (ij.1.2 + 1) y) = 0 :=
      fun y => congrArg (fun f : B.X ij.1.2 ⟶ B.X (ij.1.2 + 1 + 1) => f y)
        (B.d_comp_d ij.1.2 (ij.1.2 + 1) (ij.1.2 + 1 + 1))
    rw [hA, hB, TensorProduct.zero_tmul, TensorProduct.tmul_zero, map_zero, map_zero, smul_zero,
      shiftSign_succ]
    simp [neg_smul]
  exact LinearMap.congr_fun key x

/-- 复形张量积 `A ⊗ B` (微分带 Koszul 符号 `(-1)^{|a|}`)。 -/
def tensorCx (A B : ComplexOf R) : ComplexOf R :=
  CochainComplex.of (fun n => ModuleCat.of R (tensorTerm A B n))
    (fun n => ModuleCat.ofHom (tensorD A B n))
    (fun n => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact tensorD_sq A B n x)

theorem tensorCx_X (A B : ComplexOf R) (n : ℤ) :
    (tensorCx A B).X n = ModuleCat.of R (tensorTerm A B n) := rfl

theorem tensorCx_d (A B : ComplexOf R) (n : ℤ) :
    (tensorCx A B).d n (n + 1) = ModuleCat.ofHom (tensorD A B n) :=
  CochainComplex.of_d _ _ _ n

/-- 张量积的函子性：`f ⊗ g`。 -/
def tensorMapAux {A A' B B' : ComplexOf R} (f : A ⟶ A') (g : B ⟶ B') (n : ℤ) :
    tensorTerm A B n →ₗ[R] tensorTerm A' B' n :=
  DirectSum.toModule R (TensorIdx n) (tensorTerm A' B' n) fun ij =>
    (tensorIn A' B' n ij.1.1 ij.1.2 ij.2).comp
      (TensorProduct.map (f.f ij.1.1).hom (g.f ij.1.2).hom)

theorem tensorMapAux_in {A A' B B' : ComplexOf R} (f : A ⟶ A') (g : B ⟶ B') (n i j : ℤ)
    (h : i + j = n) (a : ↥(A.X i)) (b : ↥(B.X j)) :
    tensorMapAux f g n (tensorIn A B n i j h (a ⊗ₜ[R] b)) =
      tensorIn A' B' n i j h (f.f i a ⊗ₜ[R] g.f j b) := by
  simp only [tensorMapAux, tensorIn, DirectSum.toModule_lof, LinearMap.comp_apply,
    TensorProduct.map_tmul]

theorem tensorMapAux_comm {A A' B B' : ComplexOf R} (f : A ⟶ A') (g : B ⟶ B') (n : ℤ)
    (x : tensorTerm A B n) :
    tensorD A' B' n (tensorMapAux f g n x) = tensorMapAux f g (n + 1) (tensorD A B n x) := by
  have key : (tensorD A' B' n).comp (tensorMapAux f g n) =
      (tensorMapAux f g (n + 1)).comp (tensorD A B n) := by
    refine DirectSum.linearMap_ext R fun ij => ?_
    refine TensorProduct.ext' fun a b => ?_
    show tensorD A' B' n (tensorMapAux f g n (tensorIn A B n ij.1.1 ij.1.2 ij.2 (a ⊗ₜ[R] b))) =
      tensorMapAux f g (n + 1) (tensorD A B n (tensorIn A B n ij.1.1 ij.1.2 ij.2 (a ⊗ₜ[R] b)))
    rw [tensorMapAux_in, tensorD_in, tensorD_in, map_add, map_smul, tensorMapAux_in,
      tensorMapAux_in]
    have hf : A'.d ij.1.1 (ij.1.1 + 1) (f.f ij.1.1 a) = f.f (ij.1.1 + 1) (A.d ij.1.1 (ij.1.1 + 1) a) := by
      rw [← ModuleCat.comp_apply, HomologicalComplex.Hom.comm f, ModuleCat.comp_apply]
    have hg : B'.d ij.1.2 (ij.1.2 + 1) (g.f ij.1.2 b) = g.f (ij.1.2 + 1) (B.d ij.1.2 (ij.1.2 + 1) b) := by
      rw [← ModuleCat.comp_apply, HomologicalComplex.Hom.comm g, ModuleCat.comp_apply]
    rw [hf, hg]
  exact LinearMap.congr_fun key x

/-- 张量积的函子性 (链映射 `f ⊗ g`)。 -/
def tensorMap {A A' B B' : ComplexOf R} (f : A ⟶ A') (g : B ⟶ B') : tensorCx A B ⟶ tensorCx A' B' where
  f n := ModuleCat.ofHom (tensorMapAux f g n)
  comm' := by
    intro i j hij
    rw [ComplexShape.up_Rel] at hij
    subst hij
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rw [tensorCx_d, tensorCx_d]
    exact tensorMapAux_comm f g i x

theorem tensorMapAux_id (A B : ComplexOf R) (n : ℤ) (x : tensorTerm A B n) :
    tensorMapAux (𝟙 A) (𝟙 B) n x = x := by
  have key : (tensorMapAux (𝟙 A) (𝟙 B) n) = LinearMap.id := by
    refine DirectSum.linearMap_ext R fun ij => ?_
    refine TensorProduct.ext' fun a b => ?_
    show tensorMapAux (𝟙 A) (𝟙 B) n (tensorIn A B n ij.1.1 ij.1.2 ij.2 (a ⊗ₜ[R] b)) =
      tensorIn A B n ij.1.1 ij.1.2 ij.2 (a ⊗ₜ[R] b)
    rw [tensorMapAux_in]
    rfl
  exact LinearMap.congr_fun key x

theorem tensorMapAux_comp {A A' A'' B B' B'' : ComplexOf R} (f : A ⟶ A') (f' : A' ⟶ A'')
    (g : B ⟶ B') (g' : B' ⟶ B'') (n : ℤ) (x : tensorTerm A B n) :
    tensorMapAux (f ≫ f') (g ≫ g') n x =
      tensorMapAux f' g' n (tensorMapAux f g n x) := by
  have key : tensorMapAux (f ≫ f') (g ≫ g') n =
      (tensorMapAux f' g' n).comp (tensorMapAux f g n) := by
    refine DirectSum.linearMap_ext R fun ij => ?_
    refine TensorProduct.ext' fun a b => ?_
    show tensorMapAux (f ≫ f') (g ≫ g') n (tensorIn A B n ij.1.1 ij.1.2 ij.2 (a ⊗ₜ[R] b)) =
      tensorMapAux f' g' n (tensorMapAux f g n (tensorIn A B n ij.1.1 ij.1.2 ij.2 (a ⊗ₜ[R] b)))
    rw [tensorMapAux_in, tensorMapAux_in, tensorMapAux_in]
    rfl
  exact LinearMap.congr_fun key x

theorem tensorMap_id (A B : ComplexOf R) : tensorMap (𝟙 A) (𝟙 B) = 𝟙 (tensorCx A B) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact tensorMapAux_id A B n x

theorem tensorMap_comp {A A' A'' B B' B'' : ComplexOf R} (f : A ⟶ A') (f' : A' ⟶ A'')
    (g : B ⟶ B') (g' : B' ⟶ B'') :
    tensorMap (f ≫ f') (g ≫ g') = tensorMap f g ≫ tensorMap f' g' := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact tensorMapAux_comp f f' g g' n x

variable {S T : Type} [PartialOrder S] [Fintype S] [PartialOrder T] [Fintype T]

/-- 乘积偏序 `S × T` 上的张量同伦图 (Definition A.7.5)：`(A ⊗ B)_{(s,t),(s',t')} = A_{s,s'} ⊗ B_{t,t'}`。 -/
def Diagram.tensor (F : Diagram R S) (G : Diagram R T) : Diagram R (S × T) where
  obj a b h := tensorCx (F.obj a.1 b.1 h.1) (G.obj a.2 b.2 h.2)
  map h i l r := tensorMap (F.map h.1 i.1 l.1 r.1) (G.map h.2 i.2 l.2 r.2)
  map_id h := by
    show tensorMap (F.map h.1 h.1 _ _) (G.map h.2 h.2 _ _) = 𝟙 (tensorCx (F.obj _ _ h.1) (G.obj _ _ h.2))
    rw [F.map_id, G.map_id, tensorMap_id]
  map_comp h i j l r l' r' := by
    rw [← tensorMap_comp, F.map_comp, G.map_comp]

end Tensor


/-! ## A.7.2 乘积细分诱导的 Eilenberg–Zilber 映射 -/

section EZ

variable {R : Type} [CommRing R] {S T : Type} [PartialOrder S] [Fintype S]
  [PartialOrder T] [Fintype T]

/-- 双直和上的双线性映射：逐对分量 `φ i j : M i → N j → P` 拼成 `(⨁ M) → (⨁ N) → P`。 -/
def biDirectSum {ι ι' : Type} [DecidableEq ι] [DecidableEq ι'] {M : ι → Type} {N : ι' → Type}
    {P : Type} [∀ i, AddCommMonoid (M i)] [∀ j, AddCommMonoid (N j)] [AddCommMonoid P]
    [∀ i, Module R (M i)] [∀ j, Module R (N j)] [Module R P]
    (φ : ∀ i j, M i →ₗ[R] N j →ₗ[R] P) : (⨁ i, M i) →ₗ[R] (⨁ j, N j) →ₗ[R] P :=
  DirectSum.toModule R ι ((⨁ j, N j) →ₗ[R] P) fun i =>
    (DirectSum.toModule R ι' (M i →ₗ[R] P) fun j => (φ i j).flip).flip

/-- 晶格路径 (Δ^p × Δ^q 的一个 `(p+q)`-单形，即 `(p,q)`-shuffle)：格点序列 `(a_k, b_k)`，
自 `(0,0)` 到 `(p,q)`，每一步恰有一个坐标加一。乘积 nerve 的细分由它们覆盖 (A.7.2)。 -/
structure LatticePath (p q : ℕ) where
  pos : Fin (p + q + 1) → Fin (p + 1) × Fin (q + 1)
  start : pos 0 = (0, 0)
  stop : pos (Fin.last (p + q)) = (Fin.last p, Fin.last q)
  step : ∀ k : Fin (p + q),
    ((pos k.succ).1.val = (pos k.castSucc).1.val + 1 ∧
        (pos k.succ).2.val = (pos k.castSucc).2.val) ∨
      ((pos k.succ).1.val = (pos k.castSucc).1.val ∧
        (pos k.succ).2.val = (pos k.castSucc).2.val + 1)

instance LatticePath.instFintype (p q : ℕ) : Fintype (LatticePath p q) :=
  Fintype.ofInjective LatticePath.pos (by
    intro a b h
    cases a
    cases b
    simp only at h
    subst h
    rfl)

omit [Fintype S] [Fintype T] in
/-- 晶格路径沿链 `σ`、`τ` 给出 `S × T` 中的严格链。 -/
theorem LatticePath.strictMono {p q : ℕ} (π : LatticePath p q) (σ : BarFlag S p)
    (τ : BarFlag T q) :
    StrictMono (fun k : Fin (p + q + 1) => (σ (π.pos k).1, τ (π.pos k).2)) := by
  rw [Fin.strictMono_iff_lt_succ]
  intro k
  rcases π.step k with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have e2 : (π.pos k.succ).2 = (π.pos k.castSucc).2 := Fin.ext h2
    show (σ (π.pos k.castSucc).1, τ (π.pos k.castSucc).2) <
      (σ (π.pos k.succ).1, τ (π.pos k.succ).2)
    rw [e2, Prod.lt_iff]
    left
    exact ⟨σ.strictMono (Fin.lt_def.mpr (by omega)), le_refl _⟩
  · have e1 : (π.pos k.succ).1 = (π.pos k.castSucc).1 := Fin.ext h1
    show (σ (π.pos k.castSucc).1, τ (π.pos k.castSucc).2) <
      (σ (π.pos k.succ).1, τ (π.pos k.succ).2)
    rw [e1, Prod.lt_iff]
    right
    exact ⟨le_refl _, τ.strictMono (Fin.lt_def.mpr (by omega))⟩

omit [Fintype S] [Fintype T] in
/-- 晶格路径对应的 `S × T` 中严格链 `((σ_{a_k}, τ_{b_k}))_k`。 -/
def LatticePath.flag {p q : ℕ} (π : LatticePath p q) (σ : BarFlag S p) (τ : BarFlag T q) :
    BarFlag (S × T) (p + q) :=
  OrderEmbedding.ofStrictMono (fun k : Fin (p + q + 1) => (σ (π.pos k).1, τ (π.pos k).2))
    (π.strictMono σ τ)

/-- shuffle 的逆序数：`S` 步先于 `T` 步的对数 (逐个 `T` 步之前已走的 `S` 步数之和)。 -/
def LatticePath.invCount {p q : ℕ} (π : LatticePath p q) : ℕ :=
  ∑ k : Fin (p + q),
    if (π.pos k.succ).2.val = (π.pos k.castSucc).2.val + 1 then (π.pos k.castSucc).1.val else 0

/-- 张量图在区间 `[(σ₀,τ₀), (σ_p,τ_q)]` 收缩到路径首末项的结构映射 (对晶格路径为恒等收缩)。 -/
def LatticePath.embed (F : Diagram R S) (G : Diagram R T) {p q : ℕ} (π : LatticePath p q)
    (σ : BarFlag S p) (τ : BarFlag T q) :
    (F.tensor G).obj (σ 0, τ 0) (σ (Fin.last p), τ (Fin.last q))
        ⟨σ.monotone (Fin.zero_le _), τ.monotone (Fin.zero_le _)⟩ ⟶
      flagValue (F.tensor G) (π.flag σ τ) :=
  (F.tensor G).map ⟨σ.monotone (Fin.zero_le _), τ.monotone (Fin.zero_le _)⟩
    ((π.flag σ τ).monotone (Fin.zero_le _))
    ⟨σ.monotone (Fin.zero_le _), τ.monotone (Fin.zero_le _)⟩
    ⟨σ.monotone (Fin.le_last _), τ.monotone (Fin.le_last _)⟩

/-- 链对 `(σ, τ)` 上的 Eilenberg–Zilber 项：
`x ⊗ y ↦ ∑_π (-1)^{i q + inv(π)} ι_π(x ⊗ y)`，`π` 过 `(p,q)`-shuffle (晶格路径)，
`i` 为 `x` 的总次数，`q` 为 `τ` 的单形维数 (Koszul 符号 `(-1)^{iq}` 与 shuffle 符号 `(-1)^{inv}`)。 -/
def ezTerm (F : Diagram R S) (G : Diagram R T) (n i j : ℤ) (h : i + j = n) {p q : ℕ}
    (σ : BarFlag S p) (τ : BarFlag T q) :
    TensorProduct R ↥((flagValue F σ).X (i + (p : ℤ))) ↥((flagValue G τ).X (j + (q : ℤ))) →ₗ[R]
      flagColumn (F.tensor G) (p + q) (n + ((p + q : ℕ) : ℤ)) :=
  ∑ π : LatticePath p q,
    (exchangeSign R (parityOf i) (parityOf (q : ℤ)) * (-1 : R) ^ π.invCount) •
      ((flagIn (F.tensor G) (p + q) (n + ((p + q : ℕ) : ℤ)) (π.flag σ τ)).comp
        ((π.embed F G σ τ).f (n + ((p + q : ℕ) : ℤ))).hom ∘ₗ
          tensorIn (flagValue F σ) (flagValue G τ) (n + ((p + q : ℕ) : ℤ)) (i + (p : ℤ))
            (j + (q : ℤ)) (by omega))

/-- 第 `p`、`q` 列之间的 Eilenberg–Zilber 双线性映射。 -/
def ezColumn (F : Diagram R S) (G : Diagram R T) (n i j : ℤ) (h : i + j = n) (p q : ℕ) :
    flagColumn F p (i + (p : ℤ)) →ₗ[R] flagColumn G q (j + (q : ℤ)) →ₗ[R]
      flagColumn (F.tensor G) (p + q) (n + ((p + q : ℕ) : ℤ)) :=
  biDirectSum fun σ τ => TensorProduct.curry (ezTerm F G n i j h σ τ)

/-- 总次数 `i`、`j` 的 `hocolim F`、`hocolim G` 元素到 `hocolim (F ⊗ G)` 的 Eilenberg–Zilber 双线性映射。 -/
def ezBilin (F : Diagram R S) (G : Diagram R T) (n i j : ℤ) (h : i + j = n) :
    flagSum F i →ₗ[R] flagSum G j →ₗ[R] flagSum (F.tensor G) n :=
  biDirectSum fun p q =>
    LinearMap.compr₂ (ezColumn F G n i j h p q) (flagSumIn (F.tensor G) (p + q) n)

/-- (A.7.2) `hocolim F ⊗ hocolim G → hocolim (F ⊗ G)` 的逐次数线性映射 (乘积细分诱导的 shuffle 映射)。 -/
def ezMap (F : Diagram R S) (G : Diagram R T) (n : ℤ) :
    tensorTerm (totalDiagram F) (totalDiagram G) n →ₗ[R] flagSum (F.tensor G) n :=
  DirectSum.toModule R (TensorIdx n) (flagSum (F.tensor G) n) fun ij =>
    TensorProduct.lift (ezBilin F G n ij.1.1 ij.1.2 ij.2)

/-- (A.7.2) 的链映射性质 (待证)：`ezMap` 与两侧总微分 (含 Koszul 符号) 交换。 -/
def EZCommutes (F : Diagram R S) (G : Diagram R T) : Prop :=
  ∀ (n : ℤ) (x : tensorTerm (totalDiagram F) (totalDiagram G) n),
    flagD (F.tensor G) n (ezMap F G n x) =
      ezMap F G (n + 1) (tensorD (totalDiagram F) (totalDiagram G) n x)

/-- 在 `EZCommutes` 之下，(A.7.2) 的实际自然箭头 `hocolim F ⊗ hocolim G ⟶ hocolim (F ⊗ G)`。 -/
def ezArrow {F : Diagram R S} {G : Diagram R T} (h : EZCommutes F G) :
    tensorCx (totalDiagram F) (totalDiagram G) ⟶ totalDiagram (F.tensor G) where
  f n := ModuleCat.ofHom (ezMap F G n)
  comm' := by
    intro i j hij
    rw [ComplexShape.up_Rel] at hij
    subst hij
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rw [tensorCx_d, totalDiagram_d]
    exact h i x

variable (R S T) in
/-- (A.7.2) 对所有同伦图都是链映射 (待证)。 -/
def EZCommutesStatement : Prop :=
  ∀ (F : Diagram R S) (G : Diagram R T), EZCommutes F G

variable (R S T) in
/-- 脚注 46：(A.7.2) 总是拟同构 (待证)。 -/
def EZQuasiIsoStatement : Prop :=
  ∀ (F : Diagram R S) (G : Diagram R T), ∃ h : EZCommutes F G, isQuasiIso (ezArrow h)

end EZ


end ImplicitAtlas.Full.HA

end
