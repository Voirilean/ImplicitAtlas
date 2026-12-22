import ImplicitAtlas.Impl.Full.FA.FactorBlocks.Face.Geometry.Main

noncomputable section
namespace ImplicitAtlas.Full.FA
open CategoryTheory MonoidalCategory FlowFactors TensorBlocks
universe v u
variable {Z : SemiBase} {P : Generators Z} {t : FlowTriple P}
variable {a b d : FlowFactors t}
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (W : FModule C P)

example (e : Coarsens a b) (he : e.IsFace) (c : Coarsens b d)
    (i : Fin d.m) (B : c.Block i) (A : (e.trans c).Block i) :
    (A.word = B.word ∧ ∀ j : Fin (c.width i),
      (c.sourceIndex i j) ≠ (e.facePosition he).slot) ∨
    ∃ (x : Coarsens A.word B.word) (hx : x.IsFace),
      c.cut i.val + (x.facePosition hx).slot.val = (e.facePosition he).slot.val ∧
      (x.facePosition hx).datum.k.val = (e.facePosition he).datum.k.val :=
    FlowFactors.Coarsens.face_block_cases e he c i B A
end ImplicitAtlas.Full.FA
end
