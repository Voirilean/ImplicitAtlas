import ImplicitAtlas.Specs.Full.FA.ResolutionPinning
import ImplicitAtlas.Specs.Full.FA.ResolutionChainData
import ImplicitAtlas.Specs.Full.FA.MappingCylinderTerm
import ImplicitAtlas.Impl.Full.EQ.MFFundLift.Main

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 4000000

open CategoryTheory MonoidalCategory
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.FA
open scoped Classical

theorem verify_EQ_MF_FUNDAMENTAL_LIFT
    {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]
    {F : EquivariantFlowCategoryDiagram Z P H} {R : Type} [CommRing R]
    (W : FModule (SuperComplex R) P)
    (obsA : ∀ (g : H) (t : FlowTriple P), W.obj t ⟶ W.obj (F.gen.triple g t))
    (r : FModule.CofibrantReplacement W)
    (act : ∀ (g : H) (t : FlowTriple P), r.Q.obj t ⟶ r.Q.obj (F.gen.triple g t))
    (e : ∀ t : FlowTriple P, (W.obj t).X 0)
    (hsupp : ∀ t, W.Supp t → F.X.Supp t)
    (hretr : ∀ t, F.X.Supp t → ∃ (φ : (W.obj t).X 0 →ₗ[R] R)
        (k : ∀ j i : ℤ, (W.obj t).X j →ₗ[R] (W.obj t).X i),
      ((W.obj t).d 0 1).hom (e t) = 0 ∧
      (∀ y : (W.obj t).X (-1), φ (((W.obj t).d (-1) 0).hom y) = 0) ∧
      φ (e t) = 1 ∧
      (∀ x : (W.obj t).X 0, x = φ x • e t + ((W.obj t).d (-1) 0).hom (k 0 (-1) x) +
        k 1 0 (((W.obj t).d 0 1).hom x)) ∧
      (∀ i j l : ℤ, j ≠ 0 → i + 1 = j → j + 1 = l → ∀ x : (W.obj t).X j,
        x = ((W.obj t).d i j).hom (k j i x) + k l j (((W.obj t).d j l).hom x)))
    (hprod : ∀ {T X Y : FlowTriple P} (d : ProdDatum T X Y),
      F.X.Supp X → F.X.Supp Y → F.X.Supp T →
      ∃ y : (W.obj T).X (-1),
        ((W.toFModuleData.prodMap d).f 0).hom
            (FreeResolution.tensorElem _ _ 0 0 0 rfl (e X) (e Y)) - e T =
          ((W.obj T).d (-1) 0).hom y)
    (hface : ∀ {T X : FlowTriple P} (d : FaceDatum T X), F.X.Supp X → F.X.Supp T →
      ∃ y : (W.obj T).X (-1),
        ((W.toFModuleData.faceMap d).f 0).hom (e X) - e T = ((W.obj T).d (-1) 0).hom y)
    (hcycle : ∀ (g : H) (t : FlowTriple P), F.X.Supp t → F.X.Supp (F.gen.triple g t) →
      ∃ y : (W.obj (F.gen.triple g t)).X (-1),
        ((obsA g t).f 0).hom (e t) - e (F.gen.triple g t) =
          ((W.obj (F.gen.triple g t)).d (-1) 0).hom y)
    (hone : (∀ t, HEq (act 1 t) (𝟙 (r.Q.obj t))))
    (hmul : (∀ g h t, HEq (act (g * h) t) (act h t ≫ act g (F.gen.triple h t))))
    (hπ : (∀ g t, r.π.app t ≫ obsA g t = act g t ≫ r.π.app (F.gen.triple g t)))
    (hfa : (∀ (g : H) (T U : FlowTriple P) (d : FaceDatum T U)
        (d' : FaceDatum (F.gen.triple g T) (F.gen.triple g U)), d'.k.val = d.k.val →
        r.Q.toFModuleData.faceMap d ≫ act g T = act g U ≫ r.Q.toFModuleData.faceMap d'))
    (hpr : (∀ (g : H) (T U V : FlowTriple P) (d : ProdDatum T U V)
        (d' : ProdDatum (F.gen.triple g T) (F.gen.triple g U) (F.gen.triple g V)),
        d'.k.val = d.k.val → HEq d'.q (F.gen.act _ g d.q) →
        r.Q.toFModuleData.prodMap d ≫ act g T =
          (act g U ⊗ act g V) ≫ r.Q.toFModuleData.prodMap d')) :
      ∃ (const : FModule (SuperComplex R) P)
        (constIso : ∀ t : FlowTriple P, R ≃ₗ[R] (const.obj t).X 0)
        (fm : FModule.Hom r.Q const),
        (∀ (t : FlowTriple P) (i : ℤ), i ≠ 0 → Subsingleton ↥((const.obj t).X i)) ∧
        (∀ (t : FlowTriple P) (k : Fin (t.n + 1)) (q : P.gen (SemiBase.vertexAt _ t.σ k))
          (hl : 0 < k.val ∨ P.action _ t.p < P.action _ q)
          (hr : k.val < t.n ∨ P.action _ q < P.action _ t.q) (a b : R),
          ((const.prod t k q hl hr).f 0).hom
              (FreeResolution.tensorElem _ _ 0 0 0 rfl ((constIso (t.left k q hl)) a)
                ((constIso (t.right k q hr)) b)) =
            (constIso t) (a * b)) ∧
        (∀ (t : FlowTriple P) (k : Fin (t.n + 1)) (h0 : 0 < k.val) (hn : k.val < t.n) (a : R),
          ((const.face t k h0 hn).f 0).hom ((constIso (t.omit k h0 hn)) a) = (constIso t) a) ∧
        (∀ (t : FlowTriple P) (_ : F.X.Supp t) (w : ↥((r.Q.obj t).X 0)),
          ((r.Q.obj t).d 0 1).hom w = 0 → ((r.π.app t).f 0).hom w = e t →
            ((fm.app t).f 0).hom w = (constIso t) 1) ∧
        (∀ (g : H) (t : FlowTriple P) (w : ↥((r.Q.obj t).X 0)),
          ((constIso (F.gen.triple g t)).symm)
              (((fm.app (F.gen.triple g t)).f 0).hom (((act g t).f 0).hom w)) =
            ((constIso t).symm) (((fm.app t).f 0).hom w)) :=
  ImplicitAtlas.Full.EQ.MFFundLift.fundamental_lift W obsA r act e hsupp hretr hprod hface
    hcycle hone hmul hπ hfa hpr
