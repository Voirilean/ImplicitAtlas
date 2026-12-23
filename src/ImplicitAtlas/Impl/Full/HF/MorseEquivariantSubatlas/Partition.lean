import ImplicitAtlas.Specs.Full.HF.MorseEquivariantSubatlas
import ImplicitAtlas.Impl.Full.HF.MorseFixedBranch.Basic

noncomputable section
open scoped Classical
open Set
namespace ImplicitAtlas.Full.HF

/-- The indicator is constructed from the fixed locus, not supplied
by the geometric model. Openness of that locus is essential to
closedness of the moving complement. -/
def fixedClosedPieces {X : Type} [TopologicalSpace X] (a : EQ.Rotation X)
    (hc : IsClosed {x : X | ∀ r : Circle, a.act r x = x})
    (ho : IsOpen {x : X | ∀ r : Circle, a.act r x = x}) : EQ.ClosedPieces X where
  side x := if ∀ r : Circle, a.act r x = x then false else true
  closed_zero := by
    convert hc using 1
    ext x
    change (if ∀ r : Circle, a.act r x = x then false else true) = false ↔ _
    by_cases h : ∀ r : Circle, a.act r x = x <;> simp [h]
  closed_one := by
    convert ho.isClosed_compl using 1
    ext x
    change (if ∀ r : Circle, a.act r x = x then false else true) = true ↔ ¬ _
    by_cases h : ∀ r : Circle, a.act r x = x <;> simp [h]

@[simp] theorem fixedClosedPieces_zero {X : Type} [TopologicalSpace X] (a : EQ.Rotation X)
    {hc ho} (x : X) :
    (fixedClosedPieces a hc ho).side x = false ↔ ∀ r : Circle, a.act r x = x := by
  simp [fixedClosedPieces]

@[simp] theorem fixedClosedPieces_one {X : Type} [TopologicalSpace X] (a : EQ.Rotation X)
    {hc ho} (x : X) :
    (fixedClosedPieces a hc ho).side x = true ↔ ¬ ∀ r : Circle, a.act r x = x := by
  simp [fixedClosedPieces]

/-- Fixedness is invariant under the circle action itself. -/
theorem circleFixed_act_iff {X : Type} [TopologicalSpace X] (a : EQ.Rotation X)
    (r : Circle) (x : X) :
    (∀ s : Circle, a.act s (a.act r x) = a.act r x) ↔ (∀ s : Circle, a.act s x = x) := by
  constructor
  · intro h s
    apply (a.homeo r).injective
    change a.act r (a.act s x) = a.act r x
    rw [← a.act_mul, mul_comm r s, a.act_mul]
    exact h s
  · intro h s
    rw [h r,h s]

section Flow
variable {Z : FA.SimpBase.{0}} {P : FA.Generators.{0,0} Z.toSemiBase}
  {H : Type} [Group H] {E : FA.EquivariantFlowCategoryDiagram Z.toSemiBase P H}
  {B : FA.EquivariantCornerAtlas E}

/-- The geometric fixed-branch facts on the actual flow diagram:
clopen fixed locus (Lemma 10.5.5), the proper-subgroup classification,
and the actual face, product and cap-change maps. The degeneracy
hypothesis is the exact p≠q implication of Theorem 8.7.13, not the
stronger assertion that no Morse trajectories occur over a vertex. -/
structure FixedFlowGeometry (C : EQ.CircleFlowStructure E B) where
  closed_fixed : ∀ t, IsClosed {x | ∀ r : Circle, (C.rotation t).act r x = x}
  open_fixed : ∀ t, IsOpen {x | ∀ r : Circle, (C.rotation t).act r x = x}
  moving_finite : ∀ t x, (¬ ∀ r : Circle, (C.rotation t).act r x = x) →
    ((C.rotation t).stabilizer x : Set Circle).Finite
  cap_fixed : ∀ g t x,
    (∀ r : Circle, (C.rotation (E.gen.triple g t)).act r (E.act g t x) = E.act g t x) ↔
      ∀ r : Circle, (C.rotation t).act r x = x
  face_fixed : ∀ (t : FA.FlowTriple P) (k : Fin (t.n+1)) (h0 : 0<k.val) (hn : k.val<t.n) x,
    (∀ r : Circle, (C.rotation t).act r (E.X.face t k h0 hn x) = E.X.face t k h0 hn x) ↔
      ∀ r : Circle, (C.rotation (t.omit k h0 hn)).act r x = x
  prod_fixed : ∀ (t : FA.FlowTriple P) (k : Fin (t.n+1))
    (q : P.gen (Z.toSemiBase.vertexAt t.σ k))
    (hl : 0 < k.val ∨ P.action _ t.p < P.action _ q)
    (hr : k.val < t.n ∨ P.action _ q < P.action _ t.q) x y,
    (∀ r : Circle, (C.rotation t).act r
      (E.X.prod t k q hl hr
        ((FA.TopCat.tensorHomeo (E.X.obj (t.left k q hl)) (E.X.obj (t.right k q hr))).symm (x,y))) =
      E.X.prod t k q hl hr
        ((FA.TopCat.tensorHomeo (E.X.obj (t.left k q hl)) (E.X.obj (t.right k q hr))).symm (x,y))) ↔
      (∀ r : Circle, (C.rotation (t.left k q hl)).act r x = x) ∧
      (∀ r : Circle, (C.rotation (t.right k q hr)).act r y = y)
  degenerate_fixed : ∀ (v : Z.cell 0) (p q : P.gen v), p ≠ q →
    (∀ (h₀ : 0 < 0 ∨ P.action v p < P.action v q)
      (x : ↥(E.X.obj (EQ.degenerateTriple v 0 p q h₀))),
      ¬ ∀ r : Circle, (C.rotation (EQ.degenerateTriple v 0 p q h₀)).act r x = x) →
    ∀ n (h : 0 < n ∨ P.action v p < P.action v q)
      (x : ↥(E.X.obj (EQ.degenerateTriple v n p q h))),
      ¬ ∀ r : Circle, (C.rotation (EQ.degenerateTriple v n p q h)).act r x = x

/-- Construction of the actual EQ partition from the geometric facts.
No output partition is assumed. -/
def FixedFlowGeometry.partition {C : EQ.CircleFlowStructure E B}
    (G : FixedFlowGeometry C) : EQ.ClosedFlowPartition C where
  pieces t := fixedClosedPieces (C.rotation t) (G.closed_fixed t) (G.open_fixed t)
  circleInvariant t r x := by
    change (if ∀ s : Circle, (C.rotation t).act s ((C.rotation t).act r x) = (C.rotation t).act r x
      then false else true) = (if ∀ s : Circle, (C.rotation t).act s x = x then false else true)
    rw [circleFixed_act_iff]
  HInvariant g t x := by
    change (if ∀ r : Circle, (C.rotation (E.gen.triple g t)).act r (E.act g t x) = E.act g t x
      then false else true) = (if ∀ r : Circle, (C.rotation t).act r x = x then false else true)
    rw [G.cap_fixed]
  almostFree t x hx := G.moving_finite t x ((fixedClosedPieces_one _ _).mp hx)
  productRules t k q hl hr := by
    intro x y
    change (if ∀ r : Circle, (C.rotation t).act r _ = _ then false else true) = _
    rw [G.prod_fixed t k q hl hr x y]
    by_cases hx : ∀ r : Circle, (C.rotation (t.left k q hl)).act r x = x <;>
      by_cases hy : ∀ r : Circle, (C.rotation (t.right k q hr)).act r y = y <;>
      simp [fixedClosedPieces,hx,hy]
  faceRules t k h0 hn := by
    intro x
    change (if ∀ r : Circle, (C.rotation t).act r (E.X.face t k h0 hn x) = E.X.face t k h0 hn x
      then false else true) = _
    rw [G.face_fixed t k h0 hn x]
    rfl
  zeroDegenerate v p q hpq h n x := by
    have h₀ : ∀ (h₀ : 0 < 0 ∨ P.action v p < P.action v q)
        (y : ↥(E.X.obj (EQ.degenerateTriple v 0 p q h₀))),
        ¬ ∀ r : Circle, (C.rotation (EQ.degenerateTriple v 0 p q h₀)).act r y = y := by
      intro h₀ y hf
      exact h ⟨⟨h₀⟩,y⟩ ((fixedClosedPieces_zero _ _).mpr hf)
    intro hf
    exact G.degenerate_fixed v p q hpq h₀ n x.1.down x.2
      ((fixedClosedPieces_zero _ _).mp hf)

def FixedFlowGeometry.localization {C : EQ.CircleFlowStructure E B}
    (G : FixedFlowGeometry C) : MorseCircleLocalizationData E B where
  circle := C
  partition := G.partition
  fixed_eq t x := fixedClosedPieces_zero (C.rotation t) (hc := G.closed_fixed t) (ho := G.open_fixed t) x

end Flow
end ImplicitAtlas.Full.HF
end
