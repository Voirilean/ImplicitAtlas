import ImplicitAtlas.Specs.Full.HF.MorseEquivariantSubatlas
noncomputable section
namespace ImplicitAtlas.Full.HF
example {M P : Type} (D : Set (M × LoopCircle × P)) :
    invariantDivisor D ↔ ∀ (m : M) (p : P) (z w : LoopCircle),
      (m,z,p) ∈ D ↔ (m,w,p) ∈ D := Iff.rfl
example {ι M P : Type} (D : ι → Set (M × LoopCircle × P)) (i : ι) :
    i ∈ invariantRevisedIndices D ↔ invariantDivisor (D i) := Iff.rfl
example {Z : FA.SimpBase.{0}} {P : FA.Generators.{0,0} Z.toSemiBase} {H : Type} [Group H]
    {E : FA.EquivariantFlowCategoryDiagram Z.toSemiBase P H}
    {B : FA.EquivariantCornerAtlas E} (C : MorseCircleLocalizationData E B)
    (t : FA.FlowTriple P) (x : ↥(E.X.obj t)) :
    x ∈ (C.partition.pieces t).pieceZero ↔ ∀ r : Circle, (C.circle.rotation t).act r x = x :=
  C.fixed_eq t x
example {Z : FA.SimpBase.{0}} {P : FA.Generators.{0,0} Z.toSemiBase} {H : Type} [Group H]
    {E : FA.EquivariantFlowCategoryDiagram Z.toSemiBase P H}
    {B : FA.EquivariantCornerAtlas E} (C : MorseCircleLocalizationData E B)
    (t : FA.FlowTriple P) (x : ↥(E.X.obj t))
    (hx : x ∈ (C.partition.pieces t).pieceOne) :
    ((C.circle.rotation t).stabilizer x : Set Circle).Finite :=
  C.partition.almostFree t x hx
end ImplicitAtlas.Full.HF
end
