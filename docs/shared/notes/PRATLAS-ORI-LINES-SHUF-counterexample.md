# PRATLAS-ORI-LINES-SHUF：`HA.RelativeShuffleLeibniz` 在 `2 ≠ 0` 时为假

## 原因

`Specs/Full/HA/RelativeShuffle.lean` 中每条格路的符号是 `(-1) ^ π.invCount`。`invCount`
（`Specs/Full/HA/HomotopyTensor.lean`）数的是“横步排在纵步之前”的对数，而 Eilenberg–Zilber
shuffle 的符号数的是反过来的对数，两者之和是 `p * q`（`VA.latticePath_invCount_add_coinv`）。
所以 `relativeShuffle = (-1)^(p q) · EZ`，它满足

    ∂(a × b) = (-1)^q ∂a × b + a × ∂b          (deg a = p, deg b = q)

而规格要求 `∂a × b + (-1)^p a × ∂b`。`p, q` 同为奇数时两式相差一个整体负号。
主线的 `VA.shuffle_positive_generators` 用 `(-1)^(p q) · relativeShuffle` 表述，与上式一致。

## 影响

* `GA.NormalProductLaws` 的字段 `leibniz : HA.RelativeShuffleLeibniz R` 在 `R = ℚ` 时没有实例。
* 以 `l : HA.RelativeShuffleLeibniz R` 为参数的声明（`LocalHomologyProduct.closed/boundary_*`、
  `GA.inverseCross`、`SA.IsCanonicalSectionFrame`、`SA.KernelSignIdentification` 等）在 `2 ≠ 0` 时空真。
* 依赖本卡的下游卡片无法按现状完成。

## 两种修复（需维护卡，由管理员决定）

1. 改定义、保留目标（与论文约定一致）：`shuffleChainRaw` 的符号改为 `(-1) ^ (p * q + π.invCount)`，
   同步改三条生成元公式和使用它们的 Impl 证明（`VA/ShuffleFaces/*` 等）。交换律与结合律的形式不变。
2. 改规格：把 `RelativeShuffleLeibniz` 正次数一支改为上面的公式。改动面小，`p = 0` 与 `q = 0` 两支不变。

## 经内核检查的反例

公理：`propext`、`Classical.choice`、`Quot.sound`。放在 `scratch/` 下用 `check --kind LEAN` 即可复现。

```lean
import ImplicitAtlas.Impl.Full.VA.ShuffleFaces.OnGenerators

/-! Counterexample: the Leibniz statement of PRATLAS-ORI-LINES-SHUF fails over `ℚ`. -/

open CategoryTheory AlgebraicTopology
open ImplicitAtlas.Full ImplicitAtlas.Full.HA
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000

namespace ScratchRefute

abbrev I : Type := HA.stdSimplex 1

def vtx (n : ℕ) (j : Fin (n+1)) : HA.stdSimplex n :=
  ⟨fun k : Fin (n+1) => if k = j then 1 else 0, by
    show (∑ k : Fin (n+1), (if k = j then (1 : NNReal) else 0)) = 1
    simp⟩

theorem pathBary_vtx {p q r : ℕ} (π : LatticePath p q) (w : Fin (p+q+1) → Fin (r+1))
    (i : Fin (r+1)) (j : Fin (p+q+1)) :
    pathBary π w i (vtx (p+q) j) = if w j = i then 1 else 0 := by
  show (∑ k : Fin (p+q+1), (if k = j then (1 : NNReal) else 0) * (if w k = i then 1 else 0)) = _
  rw [Finset.sum_eq_single j]
  · rw [if_pos rfl, one_mul]
  · intro k _ hk
    rw [if_neg hk, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ j) h

theorem face_point (i : Fin 2) (p : HA.stdSimplex 0) :
    SimplexCategory.toTop.map (SimplexCategory.δ i) p = vtx 1 (i.succAbove 0) := by
  have hp : p.val (0 : Fin 1) = 1 := by
    have h : (∑ k : Fin 1, p.val k) = 1 := p.2
    simpa using h
  refine Subtype.ext (funext fun j : Fin 2 => ?_)
  rw [ImplicitAtlas.Full.VA.AffineFaces.toTop_val]
  show (∑ k ∈ Finset.univ.filter (fun k : Fin 1 => i.succAbove k = j), p.val k) =
    if j = i.succAbove 0 then 1 else 0
  rw [Finset.sum_filter, Fin.sum_univ_one, hp]
  simp [eq_comm]

def path10 : LatticePath 1 0 where
  pos := ![(0, 0), (1, 0)]
  start := rfl
  stop := rfl
  step := fun k => by
    fin_cases k
    exact Or.inl ⟨rfl, rfl⟩

def path01 : LatticePath 0 1 where
  pos := ![(0, 0), (0, 1)]
  start := rfl
  stop := rfl
  step := fun k => by
    fin_cases k
    exact Or.inr ⟨rfl, rfl⟩

theorem sub10 : Subsingleton (LatticePath 1 0) := ⟨fun a b => by
  have h : a.pos = b.pos := by
    funext k
    have hk : ∀ k : Fin (1+0+1), k = 0 ∨ k = Fin.last (1+0) := by decide
    rcases hk k with rfl | rfl
    · rw [a.start, b.start]
    · rw [a.stop, b.stop]
  cases a; cases b; simp only at h; subst h; rfl⟩

theorem sub01 : Subsingleton (LatticePath 0 1) := ⟨fun a b => by
  have h : a.pos = b.pos := by
    funext k
    have hk : ∀ k : Fin (0+1+1), k = 0 ∨ k = Fin.last (0+1) := by decide
    rcases hk k with rfl | rfl
    · rw [a.start, b.start]
    · rw [a.stop, b.stop]
  cases a; cases b; simp only at h; subst h; rfl⟩

theorem vtx_ne : vtx 1 1 ≠ vtx 1 0 := fun h => by
  have := congrArg (fun z : HA.stdSimplex 1 => z.val (1 : Fin 2)) h
  simp [vtx] at this

abbrev E : Set I := ∅

def σ : C(HA.stdSimplex (0+1), I) := ContinuousMap.id _

def τ (i : Fin 2) : C(HA.stdSimplex 0, I) := σ.comp (SimplexCategory.toTop.map (SimplexCategory.δ i))

def sU (i : Fin 2) : C(HA.stdSimplex (0+1+0), I × I) := shuffleSimplex (p := 0) (q := 1) path01 (τ i) σ

def sW (i : Fin 2) : C(HA.stdSimplex (0+1+0), I × I) := shuffleSimplex (p := 1) (q := 0) path10 σ (τ i)

open Classical in
def χ (s : C(HA.stdSimplex (0+1+0), I × I)) : ℚ := if ∀ u, (s u).2 = vtx 1 0 then 1 else 0

theorem χ_sU (i : Fin 2) : χ (sU i) = 0 := by
  unfold χ
  rw [if_neg]
  intro h
  have h1 : (pathSimplex path01 (vtx (0+1) 1)).2 = vtx 1 0 := h (vtx (0+1) 1)
  have h2 := congrArg (fun z : HA.stdSimplex 1 => z.val (1 : Fin 2)) h1
  have h3 : pathBary path01 (fun k => (path01.pos k).2) (1 : Fin 2) (vtx (0+1) 1) =
      (vtx 1 0).val (1 : Fin 2) := h2
  rw [pathBary_vtx] at h3
  simp [path01, vtx] at h3

theorem χ_sW (i : Fin 2) : χ (sW i) = if i = 1 then 1 else 0 := by
  have hpt : ∀ u, ((sW i) u).2 = vtx 1 (i.succAbove 0) := by
    intro u
    show SimplexCategory.toTop.map (SimplexCategory.δ i) (pathSimplex path10 u).2 = _
    exact face_point i _
  unfold χ
  fin_cases i
  · rw [if_neg, if_neg (by decide)]
    intro h
    have h1 := (hpt (vtx _ 0)).symm.trans (h (vtx _ 0))
    exact vtx_ne h1
  · rw [if_pos, if_pos (by decide)]
    intro u
    exact hpt u

theorem prC_injective (n : ℕ) (x : HA.singularChain ℚ (I × I) n)
    (hx : ((singularPairProj ℚ (relativeShuffleSet E E)).f n).hom' x = 0) : x = 0 := by
  obtain ⟨z, rfl⟩ := singularPairProj_ker_le_range ℚ (relativeShuffleSet E E) n x hx
  have he : IsEmpty C(HA.stdSimplex n, ↥(relativeShuffleSet E E)) := ⟨fun f => by
    have := (f (vtx n 0)).2
    simp [relativeShuffleSet, E] at this⟩
  have hz : z = 0 := by
    have : Subsingleton (HA.singularChain ℚ ↥(relativeShuffleSet E E) n) :=
      inferInstanceAs (Subsingleton (C(HA.stdSimplex n, ↥(relativeShuffleSet E E)) →₀ ℚ))
    exact Subsingleton.elim _ _
  rw [hz, map_zero]

abbrev prA (n : ℕ) (x : HA.singularChain ℚ I n) : ↑((singularPair ℚ E).X n) :=
  ((singularPairProj ℚ E).f n).hom' x

abbrev prC (n : ℕ) (x : HA.singularChain ℚ (I × I) n) :
    ↑((singularPair ℚ (relativeShuffleSet E E)).X n) :=
  ((singularPairProj ℚ (relativeShuffleSet E E)).f n).hom' x

abbrev a : ↑((singularPair ℚ E).X (0+1)) := prA (0+1) (Finsupp.single σ 1)

theorem da : ((singularPair ℚ E).d (0+1) 0).hom' a =
    prA 0 (Finsupp.single (τ 0) 1) - prA 0 (Finsupp.single (τ 1) 1) := by
  refine (ImplicitAtlas.Full.VA.OnGenerators.pair_d_single ℚ E 0 σ 1).trans ?_
  rw [Fin.sum_univ_two]
  simp [sub_eq_add_neg, τ]

theorem inv01 : path01.invCount = 0 := by
  unfold LatticePath.invCount
  simp [path01]

theorem inv10 : path10.invCount = 0 := by
  unfold LatticePath.invCount
  simp [path10]

theorem relU (i : Fin 2) :
    relativeShuffle ℚ E E 0 (0+1) (prA 0 (Finsupp.single (τ i) 1)) a =
      prC (0+(0+1)) (Finsupp.single (sU i) 1) := by
  haveI := sub01
  refine (relativeShuffle_apply_single ℚ E E 0 (0+1) (τ i) σ 1 1).trans ?_
  rw [Fintype.sum_subsingleton _ path01, inv01, pow_zero, mul_one, mul_one]
  rfl

theorem relW (i : Fin 2) :
    relativeShuffle ℚ E E (0+1) 0 a (prA 0 (Finsupp.single (τ i) 1)) =
      prC (0+1+0) (Finsupp.single (sW i) 1) := by
  haveI := sub10
  refine (relativeShuffle_apply_single ℚ E E (0+1) 0 σ (τ i) 1 1).trans ?_
  rw [Fintype.sum_subsingleton _ path10, inv10, pow_zero, mul_one, mul_one]
  rfl

def cU : C(HA.stdSimplex (0+1+0), I × I) →₀ ℚ := Finsupp.single (sU 0) 1 - Finsupp.single (sU 1) 1

def cW : C(HA.stdSimplex (0+1+0), I × I) →₀ ℚ := Finsupp.single (sW 0) 1 - Finsupp.single (sW 1) 1

theorem not_relativeShuffleLeibniz_rat : ¬ HA.RelativeShuffleLeibniz ℚ := by
  intro h
  have h1 := (h (X := I) (Y := I) E E).1 0 0 a a
  have h2 := ImplicitAtlas.Full.VA.shuffle_positive_generators ℚ (X := I) (Y := I) E E 0 0 σ σ 1 1
  simp only [zero_add, mul_one, mul_zero, zero_mul, pow_zero, pow_one, LinearMap.smul_apply,
    one_smul, neg_one_smul, map_neg, LinearMap.neg_apply] at h1 h2
  have hDD := eq_neg_iff_add_eq_zero.mp (h1.trans h2.symm)
  rw [h1] at hDD
  have hU : relCast ℚ (congrArg (singularPair ℚ ((E ×ˢ (Set.univ : Set I)) ∪ ((Set.univ : Set I) ×ˢ E))).X
        ((Nat.add_assoc 0 0 1).symm.trans (Nat.add_right_comm 0 1 0).symm))
      (relativeShuffle ℚ E E 0 (0+1) (((singularPair ℚ E).d (0+1) 0).hom' a) a) =
      prC (0+1+0) cU := by
    change relativeShuffle ℚ E E 0 (0+1) (((singularPair ℚ E).d (0+1) 0).hom' a) a = _
    rw [da, map_sub, LinearMap.sub_apply, relU, relU]
    exact (map_sub ((singularPairProj ℚ (relativeShuffleSet E E)).f (0+1+0)).hom'
      (Finsupp.single (sU 0) 1) (Finsupp.single (sU 1) 1)).symm
  have hW : relativeShuffle ℚ E E (0+1) 0 a (((singularPair ℚ E).d (0+1) 0).hom' a) =
      prC (0+1+0) cW := by
    rw [da, map_sub, relW, relW]
    exact (map_sub ((singularPairProj ℚ (relativeShuffleSet E E)).f (0+1+0)).hom'
      (Finsupp.single (sW 0) 1) (Finsupp.single (sW 1) 1)).symm
  have e : prC (0+1+0) (cU - cW) = prC (0+1+0) cU + -prC (0+1+0) cW := by
    rw [← sub_eq_add_neg]
    exact map_sub ((singularPairProj ℚ (relativeShuffleSet E E)).f (0+1+0)).hom' cU cW
  have key2 : prC (0+1+0) (cU - cW) + prC (0+1+0) (cU - cW) = 0 := by
    rw [e, ← hU, ← hW]
    exact hDD
  have h0 : (cU - cW) + (cU - cW) = 0 :=
    prC_injective (0+1+0) ((cU - cW) + (cU - cW))
      ((map_add ((singularPairProj ℚ (relativeShuffleSet E E)).f (0+1+0)).hom'
        (cU - cW) (cU - cW)).trans key2)
  have h3 := congrArg (fun z : C(HA.stdSimplex (0+1+0), I × I) →₀ ℚ =>
    Finsupp.linearCombination ℚ χ z) h0
  simp [cU, cW, χ_sU, χ_sW, Finsupp.linearCombination_single] at h3

end ScratchRefute
end

#print axioms ScratchRefute.not_relativeShuffleLeibniz_rat
```
