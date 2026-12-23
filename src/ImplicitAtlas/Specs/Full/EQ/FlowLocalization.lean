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
