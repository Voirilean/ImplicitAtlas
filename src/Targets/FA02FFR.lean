import ImplicitAtlas.Impl.Full.FA.FactorBlocks.Face.Regroup.Main

noncomputable section
namespace ImplicitAtlas.Full.FA
open CategoryTheory MonoidalCategory FlowFactors TensorBlocks
universe v u
variable {Z : SemiBase} {P : Generators Z} {t : FlowTriple P}
variable {a b d : FlowFactors t}
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (W : FModule C P)

example (e : Coarsens a b) (he : e.IsFace) (c : Coarsens b d)
    (h : (e.trans c).cut = c.cut)
    (g : ∀ n, W.blockEntry a n ⟶ W.blockEntry b n)
    (hg : ∀ j : Fin b.m, g j.val =
      eqToHom (W.blockEntry_at a (j.cast he.1)) ≫ W.faceComponent (e.facePosition he) j ≫
      eqToHom (W.blockEntry_at b j).symm) :
    W.elemStep e (Or.inr he) ≫ (W.regroup c).hom =
    (W.regroup (e.trans c)).hom ≫
    tensorFamMap d.m
      (X := fun i => parts (W.blockEntry a) (e.trans c).cut i.val)
      (Y := fun i => parts (W.blockEntry b) c.cut i.val)
      (fun i => eqToHom (congrArg (fun p => parts (W.blockEntry a) p i.val) h) ≫
      tensorFamMap (c.width i)
        (X := fun k => W.blockEntry a (c.cut i.val + k.val))
        (Y := fun k => W.blockEntry b (c.cut i.val + k.val))
        (fun k => g (c.cut i.val + k.val))) :=
    FModule.face_regroup W e he c h g hg
end ImplicitAtlas.Full.FA
end
