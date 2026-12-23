# 缺陷记录：`EQ.CircleLocalization` 当前可证伪

发现于 EQ08 会话（2026-12-23）。需要维护卡修复，否则任何要求证明 `CircleLocalization`（含 `XP.ProjectTheorem`）的卡都不可完成。

## 原因

`Specs/Full/EQ/BorelDress.lean` 的 `ModelComputesBorel b` 缺少前提 `IsES1 b`
（同文件的 `Lemma812`、`Lemma813`、`Lemma814`、`GysinSequence` 都带这个前提），而
`LocalizationStatement.lean` 的 `CircleGysinStatement` 对任意空间 `E` 和任意旋转 `b` 断言它。

## 反例

`E = X = PUnit`，平凡旋转，`A = ∅`，`k = 0`。Dress 复形每个 `(p,q)` 只有一个生成元；
`C^{S¹}_0` 由 `g_{0,1}` 张成，且 `d g_{0,2} = g_{0,1}`，故 `H^{S¹}_0 = 0`；
而轨道空间是一个点，`H_0 = ℤ`。

## 建议修复（未在 Lean 中验证修复后的命题可证）

```lean
def ModelComputesBorel {E : Type} [TopologicalSpace E] (b : Rotation E) : Prop :=
  IsES1 b → ∃ θ : ... -- 其余不变
```

该定义目前只有 `CircleGysinStatement` 一处使用。其余合取项本次未逐一审计。

## 机器验证

下面的文件在 `scratch/` 中编译通过（job 07ca2e28-35a7-4e47-a707-db921dbaff74），
两个定理只依赖 `propext`、`Classical.choice`、`Quot.sound`。

```lean
import ImplicitAtlas.Specs.Full.EQ.LocalizationStatement

open scoped Classical
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000
namespace ImplicitAtlas.Full.EQ

/-- `ModelComputesBorel` has no `IsES1` premise, and fails for the trivial action on a point. -/
theorem scratch_not_modelComputesBorel : ¬ ModelComputesBorel (Rotation.trivial PUnit) := by
  rintro ⟨θ, -⟩
  generalize ha : Rotation.trivial PUnit = a at θ
  have hB : Subsingleton (BorelSpace a a) := ⟨fun x y => by
    induction x using Quot.ind
    induction y using Quot.ind
    exact congrArg _ (Subsingleton.elim _ _)⟩
  have hsq : ∀ p q, Subsingleton (DressSquare (borelProjection a a) p q) := fun p q =>
    ⟨fun s t => by
      have h1 : s.total = t.total := ContinuousMap.ext fun x => Subsingleton.elim _ _
      have h2 : s.base = t.base := ContinuousMap.ext fun x => Subsingleton.elim _ _
      cases s
      cases t
      simp only at h1 h2
      subst h1 h2
      rfl⟩
  let sq : ∀ p q, DressSquare (borelProjection a a) p q := fun p q =>
    { total := ContinuousMap.const _ (PUnit.unit, PUnit.unit)
      base := ContinuousMap.const _ (borelProjection a a (PUnit.unit, PUnit.unit))
      comm := fun _ _ => rfl }
  let g01 : DressGen (borelProjection a a) 1 := ⟨0, 1, rfl, sq 0 1⟩
  let g02 : DressGen (borelProjection a a) 2 := ⟨0, 2, rfl, sq 0 2⟩
  have hd : ∀ c : ℤ, dressDiff (borelProjection a a) 1 (Finsupp.single g02 c) =
      Finsupp.single g01 c := by
    intro c
    have hface : ∀ j : Fin 3, (sq 0 2).faceQ j = sq 0 1 := fun j =>
      (hsq 0 1).elim _ _
    have h1 : dressDiff (borelProjection a a) 1 (Finsupp.single g02 1) =
        Finsupp.single g01 1 := by
      simp only [dressDiff, Finsupp.linearCombination_single, one_smul]
      show 0 + ((-1 : ℤ) ^ 0) • ∑ j : Fin 3, ((-1 : ℤ) ^ (j : ℕ)) •
        Finsupp.single (⟨0, 1, rfl, (sq 0 2).faceQ j⟩ : DressGen (borelProjection a a) 1)
          (1 : ℤ) = Finsupp.single g01 1
      simp only [hface, Fin.sum_univ_three, pow_zero, one_smul, zero_add]
      show ((-1 : ℤ) ^ 0) • Finsupp.single g01 (1 : ℤ) + ((-1 : ℤ) ^ 1) • Finsupp.single g01 1 +
        ((-1 : ℤ) ^ 2) • Finsupp.single g01 1 = Finsupp.single g01 1
      simp
    rw [← Finsupp.smul_single_one g02 c, map_smul, h1, Finsupp.smul_single_one]
  have hmem : ∀ c : ℤ, Finsupp.single g02 c ∈ equivChain (borelProjection a a) 1 := by
    intro c
    refine ⟨?_, ?_⟩
    · show qZeroPart (borelProjection a a) 2 (Finsupp.single g02 c) = 0
      rw [qZeroPart, Finsupp.linearCombination_single, if_neg (show g02.q ≠ 0 from two_ne_zero),
        smul_zero]
    · show qZeroPart (borelProjection a a) 1
        (dressDiff (borelProjection a a) 1 (Finsupp.single g02 c)) = 0
      rw [hd, qZeroPart, Finsupp.linearCombination_single,
        if_neg (show g01.q ≠ 0 from one_ne_zero), smul_zero]
  have key : ∀ (w : DressChain (borelProjection a a) 1) (g : DressGen (borelProjection a a) 1),
      g.q = 0 → qZeroPart (borelProjection a a) 1 w g = w g := by
    intro w g hg
    induction w using Finsupp.induction_linear
    · simp
    · rename_i x y hx hy
      simp only [map_add, Finsupp.add_apply, hx, hy]
    · rename_i h c
      rw [qZeroPart, Finsupp.linearCombination_single]
      by_cases hh : h.q = 0
      · rw [if_pos hh, Finsupp.smul_single_one]
      · have hne : h ≠ g := fun e => hh (e ▸ hg)
        rw [if_neg hh, smul_zero, Finsupp.zero_apply, Finsupp.single_eq_of_ne hne]
  have hL : ∀ x : equivHomology (borelProjection a a)
      (overSubspace (E := PUnit) (∅ : Set PUnit)) 0, x = 0 := by
    intro x
    induction x using Submodule.Quotient.induction_on with
    | _ z =>
      rw [Submodule.Quotient.mk_eq_zero]
      obtain ⟨z, hz⟩ := z
      have hz' : z ∈ equivChain (borelProjection a a) 0 := hz
      have h0 : qZeroPart (borelProjection a a) 1 z = 0 := hz'.1
      have hsingle : z = Finsupp.single g01 (z g01) := by
        refine Finsupp.eq_single_iff.mpr ⟨fun g hg => ?_, rfl⟩
        rw [Finset.mem_singleton]
        have hgq : g.q ≠ 0 := by
          intro hq
          have := key z g hq
          rw [h0, Finsupp.zero_apply] at this
          exact Finsupp.mem_support_iff.mp hg this.symm
        obtain ⟨p, q, hn, s⟩ := g
        simp only at hgq
        obtain rfl : p = 0 := by omega
        obtain rfl : q = 1 := by omega
        rw [(hsq 0 1).elim s (sq 0 1)]
      refine Submodule.mem_sup_left ?_
      exact ⟨Finsupp.single g02 (z g01), hmem _, (hd _).trans hsingle.symm⟩
  have e := θ PUnit a ∅ 0
  let pt : BorelSpace a a := borelProjection a a (PUnit.unit, PUnit.unit)
  let σ : SingChain (BorelSpace a a) 0 := Finsupp.single (ContinuousMap.const _ pt) 1
  have hσ : σ ∈ pairCycles (M := SingChain (BorelSpace a a)) (singDiff _) (fun _ => ⊤)
      (singSub _ (borelSubspace a a ∅)) 0 := Submodule.mem_top
  have h0 : (Submodule.Quotient.mk ⟨σ, hσ⟩ :
      singHomology (BorelSpace a a) (borelSubspace a a ∅) 0) = 0 := by
    exact (e.apply_symm_apply _).symm.trans ((congrArg e (hL _)).trans (LinearEquiv.map_zero e))
  rw [Submodule.Quotient.mk_eq_zero] at h0
  let ε : SingChain (BorelSpace a a) 0 →ₗ[ℤ] ℤ :=
    Finsupp.linearCombination ℤ fun _ => (1 : ℤ)
  have hle : pairBoundaries (M := SingChain (BorelSpace a a)) (singDiff _) (fun _ => ⊤)
      (singSub _ (borelSubspace a a ∅)) 0 ≤ LinearMap.ker ε := by
    refine sup_le ?_ ?_
    · rintro _ ⟨w, -, rfl⟩
      rw [LinearMap.mem_ker]
      induction w using Finsupp.induction_linear
      · simp
      · rename_i x y hx hy
        rw [map_add, map_add, hx, hy, add_zero]
      · simp [ε, singDiff, Finsupp.linearCombination_single, Fin.sum_univ_two]
    · intro w hw
      have hw' : w ∈ singSub (BorelSpace a a) (borelSubspace a a ∅) 0 := hw.2
      have hset : {τ : C(Simplex 0, BorelSpace a a) |
          Set.range τ ⊆ borelSubspace a a ∅} = ∅ := by
        refine Set.eq_empty_iff_forall_not_mem.2 fun τ hτ => ?_
        have := hτ ⟨Simplex.vertex 0, rfl⟩
        simp [borelSubspace, overSubspace] at this
      rw [singSub, Finsupp.mem_supported, hset, Set.subset_empty_iff, Finset.coe_eq_empty,
        Finsupp.support_eq_empty] at hw'
      rw [hw']
      exact Submodule.zero_mem _
  have h1 : ε σ = 0 := hle h0
  simp [ε, σ] at h1

theorem scratch_not_circleLocalization : ¬ CircleLocalization := fun h =>
  scratch_not_modelComputesBorel (h.1.2.2.2.1 PUnit (Rotation.trivial PUnit)).1

end ImplicitAtlas.Full.EQ

#print axioms ImplicitAtlas.Full.EQ.scratch_not_modelComputesBorel
#print axioms ImplicitAtlas.Full.EQ.scratch_not_circleLocalization
```

## EQ08 汇合模块

`FlowLocalization.lean`（引入三个子模块并给出乘积/面规则、分裂增厚等接口引理）在本会话中已通过
全量 CHECK（job d78be2d6-552e-4c50-8a6f-69484502ec15），正文如下，修复后可直接复用。

```lean
import ImplicitAtlas.Specs.Full.EQ.LocalizationStatement

/-!
Pardon, arXiv:1309.2370v6, §8.7, Theorem 8.7.13, (8.7.36)–(8.7.54).

Public entry point of the circle-localization group. The closed partitions, the product
and face rules and the split thickening are in `ClosedPieces`; the mixed augmented chain
complexes with `id ⊕ π!` and `id ⊕ 0` in `MixedComplex`; the comparison of the
decompositions and the transparent proposition `CircleLocalization` in
`LocalizationStatement`. This file only records consequences of the stated data for
consumers. No part of `CircleLocalization` is assumed or proved here.
-/

noncomputable section
open scoped Classical
namespace ImplicitAtlas.Full.EQ
set_option maxHeartbeats 1000000

/-- `CircleLocalization` unfolds to the five statement groups of §8: Gysin sequences,
vanishing of the quotient pushforward, quotient comparison, MF models and Theorem 8.7.13. -/
theorem circleLocalization_iff :
    CircleLocalization ↔
      CircleGysinStatement ∧ CircleVanishingStatement ∧ CircleQuotientComparisonStatement ∧
        CircleMFStatement ∧ CircleLocalizationStatement :=
  Iff.rfl

section FlowPartition
variable {Z : FA.SimpBase.{0}} {P : FA.Generators.{0,0} Z.toSemiBase}
  {H : Type} [Group H]
  {E : FA.EquivariantFlowCategoryDiagram Z.toSemiBase P H}
  {A : FA.EquivariantCornerAtlas E} {C : CircleFlowStructure E A}

/-- (8.7.37): products of points of the first pieces lie in the first piece. -/
theorem ClosedFlowPartition.prod_mem_pieceZero (B : ClosedFlowPartition C)
    (t : FA.FlowTriple P) (k : Fin (t.n+1)) (q : P.gen (Z.toSemiBase.vertexAt t.σ k))
    (hl : 0 < k.val ∨ P.action _ t.p < P.action _ q)
    (hr : k.val < t.n ∨ P.action _ q < P.action _ t.q)
    {x : ↥(E.X.obj (t.left k q hl))} {y : ↥(E.X.obj (t.right k q hr))}
    (hx : x ∈ (B.pieces (t.left k q hl)).pieceZero)
    (hy : y ∈ (B.pieces (t.right k q hr)).pieceZero) :
    E.X.prod t k q hl hr
        ((FA.TopCat.tensorHomeo (E.X.obj (t.left k q hl))
          (E.X.obj (t.right k q hr))).symm (x, y)) ∈
      (B.pieces t).pieceZero :=
  productPieces_false_false (B.productRules t k q hl hr) hx hy

/-- (8.7.38)–(8.7.40): a product with a factor in the second piece lies in the second
piece. -/
theorem ClosedFlowPartition.prod_mem_pieceOne (B : ClosedFlowPartition C)
    (t : FA.FlowTriple P) (k : Fin (t.n+1)) (q : P.gen (Z.toSemiBase.vertexAt t.σ k))
    (hl : 0 < k.val ∨ P.action _ t.p < P.action _ q)
    (hr : k.val < t.n ∨ P.action _ q < P.action _ t.q)
    {x : ↥(E.X.obj (t.left k q hl))} {y : ↥(E.X.obj (t.right k q hr))}
    (h : x ∈ (B.pieces (t.left k q hl)).pieceOne ∨
      y ∈ (B.pieces (t.right k q hr)).pieceOne) :
    E.X.prod t k q hl hr
        ((FA.TopCat.tensorHomeo (E.X.obj (t.left k q hl))
          (E.X.obj (t.right k q hr))).symm (x, y)) ∈
      (B.pieces t).pieceOne := by
  refine (B.productRules t k q hl hr x y).trans ?_
  rcases h with h | h
  · change (B.pieces (t.left k q hl)).side x = true at h
    rw [h, Bool.true_or]
  · change (B.pieces (t.right k q hr)).side y = true at h
    rw [h, Bool.or_true]

/-- (8.7.41): a face map preserves and reflects membership in the first piece. -/
theorem ClosedFlowPartition.face_mem_pieceZero_iff (B : ClosedFlowPartition C)
    (t : FA.FlowTriple P) (k : Fin (t.n+1)) (h0 : 0 < k.val) (hn : k.val < t.n)
    (x : ↥(E.X.obj (t.omit k h0 hn))) :
    E.X.face t k h0 hn x ∈ (B.pieces t).pieceZero ↔
      x ∈ (B.pieces (t.omit k h0 hn)).pieceZero :=
  facePieces_eq_false_iff (B.faceRules t k h0 hn) x

/-- (8.7.42): a face map preserves and reflects membership in the second piece. -/
theorem ClosedFlowPartition.face_mem_pieceOne_iff (B : ClosedFlowPartition C)
    (t : FA.FlowTriple P) (k : Fin (t.n+1)) (h0 : 0 < k.val) (hn : k.val < t.n)
    (x : ↥(E.X.obj (t.omit k h0 hn))) :
    E.X.face t k h0 hn x ∈ (B.pieces t).pieceOne ↔
      x ∈ (B.pieces (t.omit k h0 hn)).pieceOne :=
  facePieces_eq_true_iff (B.faceRules t k h0 hn) x

/-- The circle action preserves the second (almost free) piece. -/
theorem ClosedFlowPartition.act_mem_pieceOne_iff (B : ClosedFlowPartition C)
    (t : FA.FlowTriple P) (r : Circle) (x : ↥(E.X.obj t)) :
    (C.rotation t).act r x ∈ (B.pieces t).pieceOne ↔ x ∈ (B.pieces t).pieceOne := by
  change (B.pieces t).side ((C.rotation t).act r x) = true ↔ (B.pieces t).side x = true
  rw [B.circleInvariant]

/-- Theorem 8.7.13, degeneracy hypothesis: if the first piece over a vertex is empty for
`p ≠ q`, then it is empty over every completely degenerate simplex. -/
theorem ClosedFlowPartition.degenerate_pieceOne (B : ClosedFlowPartition C) (v : Z.cell 0)
    {p q : P.gen v} (hpq : p ≠ q)
    (h0 : ∀ (h : 0 < 0 ∨ P.action v p < P.action v q)
      (x : ↥(E.X.obj (degenerateTriple v 0 p q h))),
      x ∈ (B.pieces (degenerateTriple v 0 p q h)).pieceOne)
    (n : ℕ) (h : 0 < n ∨ P.action v p < P.action v q)
    (x : ↥(E.X.obj (degenerateTriple v n p q h))) :
    x ∈ (B.pieces (degenerateTriple v n p q h)).pieceOne :=
  zeroDegeneracy_eq_true (B.zeroDegenerate v) hpq (fun y => h0 y.1.down y.2) n ⟨⟨h⟩, x⟩

end FlowPartition

section SplitModel
variable {I I' X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}
  {A : GA.Atlas X ι d} {B : ClosedPieces X} {Y : MFSet I} {Yc : CircleMFSet I'}
  {Jdx R : Type} [CommRing R]

/-- (8.7.43): the charts of a split local model are the two summands of the split
thickening of the original chart, the first removing `X₁` and the second removing `X₀`. -/
def MFSplitLocalModel.chartEquiv (M : MFSplitLocalModel A B Y Yc Jdx R) (U : Finset ι) :
    M.A0.charts.space U ⊕ M.A1.charts.space U ≃
      splitThickening (mfRemoved A B false U) (mfRemoved A B true U) :=
  Equiv.sumCongr (M.chart0 U).toEquiv (M.chart1 U).toEquiv

end SplitModel

end ImplicitAtlas.Full.EQ
end
```
