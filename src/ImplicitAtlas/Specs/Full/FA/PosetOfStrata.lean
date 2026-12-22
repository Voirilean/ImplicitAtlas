import ImplicitAtlas.Specs.Full.FA.FModuleStrata
import ImplicitAtlas.Impl.Full.FA.PartOrdCartesian.Basic
import ImplicitAtlas.Impl.Full.FA.StrataAssoc.Assoc
import ImplicitAtlas.Impl.Full.FA.StrataFaceFace.FaceFace
import ImplicitAtlas.Impl.Full.FA.StrataPosetMaps.Monotone
import ImplicitAtlas.Impl.Full.FA.StrataProdFace.ProdFace

/-! # The poset-valued F-module of strata
Pardon, Definitions 7.1.4 and 7.1.7. The chain in the image of an inner face
still skips the omitted ambient vertex. In the product the two copies of the
common endpoint of the chosen chains are identified.
-/

noncomputable section
namespace ImplicitAtlas.Full.FA.FModule
open CategoryTheory MonoidalCategory

universe v u w w'
variable {Z : SemiBase.{w}} {P : Generators.{w', w} Z} {C : Type u}
  [Category.{v} C] [MonoidalCategory C] (W : FModule C P)

namespace Strata

/-- Product of supported decompositions, keeping all original factors. -/
def product (t : FlowTriple P) (k : Fin (t.n+1)) (q : P.gen (Z.vertexAt t.σ k))
    (hl : 0 < k.val ∨ P.action _ t.p < P.action _ q)
    (hr : k.val < t.n ∨ P.action _ q < P.action _ t.q)
    (a : Strata W (t.left k q hl)) (b : Strata W (t.right k q hr)) : Strata W t :=
  ⟨FlowFactors.concat t k q hl hr a.1 b.1,
    (FlowFactors.concat_forall_factor_iff t k q hl hr a.1 b.1 W.Supp).2 ⟨a.2,b.2⟩⟩

/-- Inner-face map on strata, induced by the face embedding. -/
def innerFace (t : FlowTriple P) (k : Fin (t.n+1)) (h0 : 0 < k.val) (hn : k.val < t.n)
    (a : Strata W (t.omit k h0 hn)) : Strata W t :=
  ⟨FlowFactors.insertVertex t k h0 hn a.1,
    FlowFactors.insertVertex_all t k h0 hn a.1 W.Supp a.2⟩

end Strata

/-- (7.1.1) and (7.1.2) as monotone maps for the induced partial order. -/
def strataData : FModuleData PartOrd.{w'} P where
  obj t := PartOrd.of (Strata W t)
  prod t k q hl hr :=
    let e := PartOrd.tensorEquiv (PartOrd.of (Strata W (t.left k q hl)))
      (PartOrd.of (Strata W (t.right k q hr)))
    (⟨fun x => Strata.product W t k q hl hr (e x).1 (e x).2, by
      intro x y h
      exact FlowFactors.concat_mono (e.monotone h).1 (e.monotone h).2⟩ :
        _ →o Strata W t)
  face t k h0 hn :=
    (⟨Strata.innerFace W t k h0 hn, fun _ _ h => FlowFactors.insertVertex_mono h⟩ :
      Strata W (t.omit k h0 hn) →o Strata W t)

namespace Strata

/-- Forget the support proof, for computing the two transported maps. -/
def factors {t : FlowTriple P} (x : ↥(W.strataData.obj t)) : FlowFactors t :=
  (show Strata W t from x).1

theorem map_ext {X : PartOrd.{w'}} {t : FlowTriple P}
    {f g : X ⟶ W.strataData.obj t}
    (h : ∀ x, factors W (PartOrd.asOrderHom f x) = factors W (PartOrd.asOrderHom g x)) :
    f = g := by
  apply OrderHom.ext
  funext x
  exact Subtype.ext (h x)

theorem factors_prod {T A B : FlowTriple P} (d : ProdDatum T A B)
    (x : ↥(W.strataData.obj A ⊗ W.strataData.obj B)) :
    factors W (PartOrd.asOrderHom (W.strataData.prodMap d) x) =
      FlowFactors.concat T d.k d.q d.hl d.hr
        (cast (congrArg FlowFactors d.left_eq.symm)
          (factors W (PartOrd.tensorEquiv (W.strataData.obj A) (W.strataData.obj B) x).1))
        (cast (congrArg FlowFactors d.right_eq.symm)
          (factors W (PartOrd.tensorEquiv (W.strataData.obj A) (W.strataData.obj B) x).2)) := by
  obtain ⟨k,q,hl,hr,rfl,rfl⟩ := d
  simp [FModuleData.prodMap]
  rfl

theorem factors_face {T X : FlowTriple P} (e : FaceDatum T X)
    (x : ↥(W.strataData.obj X)) :
    factors W (PartOrd.asOrderHom (W.strataData.faceMap e) x) =
      FlowFactors.insertVertex T e.k e.h0 e.hn
        (cast (congrArg FlowFactors e.omit_eq.symm) (factors W x)) := by
  obtain ⟨k,h0,hn,rfl⟩ := e
  rfl

end Strata

open Strata in
/-- The F-module poset of Definition 7.1.7, with the Cartesian tensor. -/
def strataModule : FModule PartOrd.{w'} P where
  toFModuleData := W.strataData
  assoc d1 d2 d3 d4 := by
    apply map_ext W
    intro x
    simp only [PartOrd.asOrderHom_comp, factors_prod, PartOrd.whiskerRight_apply,
      PartOrd.whiskerLeft_apply]
    simp only [PartOrd.tensorEquiv_apply, PartOrd.associator_fst,
      PartOrd.associator_snd_fst, PartOrd.associator_snd_snd]
    exact FlowFactors.concat_assoc d1 d2 d3 d4 _ _ _
  face_face a b c d h1 h2 h3 := by
    apply map_ext W
    intro x
    simp only [PartOrd.asOrderHom_comp, factors_face]
    exact FlowFactors.insertVertex_insertVertex a b c d h1 h2 h3 _
  prod_face_left d e d' e' h1 h2 := by
    apply map_ext W
    intro x
    simp only [PartOrd.asOrderHom_comp, factors_prod, factors_face, PartOrd.whiskerRight_apply]
    exact FlowFactors.concat_insertVertex_left d e d' e' h1 h2 _ _
  prod_face_right d e d' e' h1 h2 := by
    apply map_ext W
    intro x
    simp only [PartOrd.asOrderHom_comp, factors_prod, factors_face, PartOrd.whiskerLeft_apply]
    exact FlowFactors.concat_insertVertex_right d e d' e' h1 h2 _ _

theorem strataModule_obj (t : FlowTriple P) : ↥(W.strataModule.obj t) = Strata W t := rfl

end ImplicitAtlas.Full.FA.FModule
end
