import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.FModule.CellIndex
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.FModule.CellTriple
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.FModule.Products
noncomputable section

open CategoryTheory MonoidalCategory
namespace ImplicitAtlas.Full.FA.AugmentedCoherence.FM
open AugmentedFlow ResolutionPinning

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {D : FlowCategoryDiagram Z P}
  {A : CornerAtlas D} [∀ t, Finite (A.index t)] {R : Type} [CommRing R]
  {data : AugmentationData A R}
open ResolutionPullback.Atlas FaceObs ActObs ProdNatural VA
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 500000


open scoped TensorProduct DirectSum
open HA VA.ExteriorDual CycleProduct Enlarge
open ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Reindex (comapHom)
variable {T X Y : FlowTriple P}

open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Associator
section
variable {T X Y X' T' : FlowTriple P}
  (d : ProdDatum T X Y) (e : FaceDatum X X') (d' : ProdDatum T' X' Y) (e' : FaceDatum T T')
  (h₁ : e'.k.val = e.k.val) (h₂ : d'.k.val + 1 = d.k.val)
include h₁ h₂


theorem leftCell (pin : ProductInput data d) (pin' : ProductInput data d')
    (w : Cell data X') (v : Cell data Y) :
    HEq (Cell.pm d' pin' w v ≫ (Cell.p d' pin' w v).fm e')
      (HA.tensorMap (w.fm e) (𝟙 _) ≫ Cell.pm d pin (w.f e) v) := by
  have ez : Cell.p d pin (w.f e) v = (Cell.p d' pin' w v).f e' :=
    Cell.ext' _ (leftStage d e d' e' h₁ h₂ w.B v.B)
      (leftFin d e d' e' h₁ h₂ pin pin' w.B v.B w.I v.I)
      (leftFin d e d' e' h₁ h₂ pin pin' w.B v.B w.J v.J)
  refine Cell.mixed ez (leftIdx (A:=A) d e d' e' h₁ h₂ w.B.t v.B.t)
    (w.faceAdds e) v.idAdds (Cell.realizes d pin (w.f e) v)
    (Cell.realizes d' pin' w v) ((Cell.p d' pin' w v).faceAdds e') ?_
  intro x y E F G H K
  refine (Cell.product_chart d pin (w.f e) v _ _ G).trans ?_
  refine (prod_congr data d (w.B.fi_image e w.J) rfl (w.faceChart e x E) HEq.rfl).trans ?_
  refine (data.ident.prod_face_left d e d' e' h₁ h₂ w.B.t v.B.t w.J v.J
    (x.val.2.2.val,y.val.2.2.val)).trans ?_
  exact (((Cell.p d' pin' w v).faceChart e' _ K).trans
    (FaceExtendGeom.face_congr R data e' _ (joint_image data d' pin' w.B.h v.B.h w.J v.J) _ _
      (Cell.product_chart d' pin' w v x y H))).symm
end
section
variable {T X Y Y' T' : FlowTriple P}
  (d : ProdDatum T X Y) (e : FaceDatum Y Y') (d' : ProdDatum T' X Y') (e' : FaceDatum T T')
  (h₁ : d'.k.val = d.k.val) (h₂ : e'.k.val = d.k.val + e.k.val)
include h₁ h₂


theorem rightCell (pin : ProductInput data d) (pin' : ProductInput data d')
    (w : Cell data X) (v : Cell data Y') :
    HEq (Cell.pm d' pin' w v ≫ (Cell.p d' pin' w v).fm e')
      (HA.tensorMap (𝟙 _) (v.fm e) ≫ Cell.pm d pin w (v.f e)) := by
  have ez : Cell.p d pin w (v.f e) = (Cell.p d' pin' w v).f e' :=
    Cell.ext' _ (rightStage d e d' e' h₁ h₂ w.B v.B)
      (rightFin d e d' e' h₁ h₂ pin pin' w.B v.B w.I v.I)
      (rightFin d e d' e' h₁ h₂ pin pin' w.B v.B w.J v.J)
  refine Cell.mixed ez (rightIdx (A:=A) d e d' e' h₁ h₂ w.B.t v.B.t)
    w.idAdds (v.faceAdds e) (Cell.realizes d pin w (v.f e))
    (Cell.realizes d' pin' w v) ((Cell.p d' pin' w v).faceAdds e') ?_
  intro x y E F G H K
  refine (Cell.product_chart d pin w (v.f e) _ _ G).trans ?_
  refine (prod_congr data d rfl (v.B.fi_image e v.J) HEq.rfl (v.faceChart e y F)).trans ?_
  refine (data.ident.prod_face_right d e d' e' h₁ h₂ w.B.t v.B.t w.J v.J
    (x.val.2.2.val,y.val.2.2.val)).trans ?_
  exact (((Cell.p d' pin' w v).faceChart e' _ K).trans
    (FaceExtendGeom.face_congr R data e' _ (joint_image data d' pin' w.B.h v.B.h w.J v.J) _ _
      (Cell.product_chart d' pin' w v x y H))).symm
end
section
variable {T₁ T₂ A₁ B C : FlowTriple P} (d₁ : ProdDatum T₁ A₁ B)
  (d₂ : ProdDatum T T₁ C) (d₃ : ProdDatum T₂ B C) (d₄ : ProdDatum T A₁ T₂)

theorem tripleCell (p₁ : ProductInput data d₁) (p₂ : ProductInput data d₂)
    (p₃ : ProductInput data d₃) (p₄ : ProductInput data d₄)
    (w : Cell data A₁) (v : Cell data B) (u : Cell data C) :
    HEq ((assocIso w.cx v.cx u.cx).inv ≫ HA.tensorMap (Cell.pm d₁ p₁ w v) (𝟙 _) ≫
        Cell.pm d₂ p₂ (Cell.p d₁ p₁ w v) u)
      (HA.tensorMap (𝟙 _) (Cell.pm d₃ p₃ v u) ≫ Cell.pm d₄ p₄ w (Cell.p d₃ p₃ v u)) := by
  have ez : Cell.p d₂ p₂ (Cell.p d₁ p₁ w v) u = Cell.p d₄ p₄ w (Cell.p d₃ p₃ v u) :=
    Cell.ext' _ (tripleStage d₁ d₂ d₃ d₄ w.B v.B u.B)
      (tripleFin d₁ d₂ d₃ d₄ p₁ p₂ p₃ p₄ w.B v.B u.B w.I v.I u.I)
      (tripleFin d₁ d₂ d₃ d₄ p₁ p₂ p₃ p₄ w.B v.B u.B w.J v.J u.J)
  refine Cell.triple ez
    (idxA (A:=A) d₁ d₂ d₃ d₄ w.B.t v.B.t u.B.t)
    (idxB (A:=A) d₁ d₂ d₃ d₄ w.B.t v.B.t u.B.t)
    (idxC (A:=A) d₁ d₂ d₃ d₄ w.B.t v.B.t u.B.t)
    (Cell.realizes d₁ p₁ w v) (Cell.realizes d₂ p₂ (Cell.p d₁ p₁ w v) u)
    (Cell.realizes d₃ p₃ v u) (Cell.realizes d₄ p₄ w (Cell.p d₃ p₃ v u)) ?_
  intro x y z E F G H
  refine (Cell.product_chart d₂ p₂ (Cell.p d₁ p₁ w v) u _ _ F).trans ?_
  refine (prod_congr data d₂ (joint_image data d₁ p₁ w.B.h v.B.h w.J v.J) rfl
    (Cell.product_chart d₁ p₁ w v x y E) HEq.rfl).trans ?_
  refine (data.ident.prod_assoc d₁ d₂ d₃ d₄ w.B.t v.B.t u.B.t w.J v.J u.J
      x.val.2.2.val y.val.2.2.val z.val.2.2.val).trans ?_
  exact ((Cell.product_chart d₄ p₄ w (Cell.p d₃ p₃ v u) _ _ H).trans
    (prod_congr data d₄ rfl (joint_image data d₃ p₃ v.B.h u.B.h v.J u.J)
      HEq.rfl (Cell.product_chart d₃ p₃ v u y z G))).symm
end
end ImplicitAtlas.Full.FA.AugmentedCoherence.FM
end
