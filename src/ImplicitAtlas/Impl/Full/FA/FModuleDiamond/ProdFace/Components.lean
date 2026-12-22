import ImplicitAtlas.Specs.Full.FA.FModuleStep
import ImplicitAtlas.Impl.Full.FA.FModuleDiamond.ProdFace.Natural

/-! # Component calculus for the product-face square (support for FA02DM)
Pardon §7.1, (7.1.1), (7.1.2), (7.1.6): the components of the elementary operations
`productStep` and `faceStep` at the various factors, in terms of transports and the F-module
maps `prodMap`, `faceMap`; and the transport of these maps along equalities of triples. -/

noncomputable section
namespace ImplicitAtlas.Full.FA.ProdFaceDiamond
open CategoryTheory MonoidalCategory ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.FlowFactors
universe v u w
variable {Z : SemiBase} {P : Generators Z} {t : FlowTriple P}
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

theorem eq_mpr_heq' {A B : Sort w} (e : A = B) (b : B) : HEq (e.mpr b) b := by cases e; rfl

theorem pickYes {p : Prop} {m : Decidable p → Sort w} {d : Decidable p}
    {no : ∀ h, m (.isFalse h)} {yes : ∀ h, m (.isTrue h)} (h : p) :
    HEq (Decidable.casesOn (motive := m) d no yes) (yes h) := by
  cases d <;> first | contradiction | rfl

theorem pickNo {p : Prop} {m : Decidable p → Sort w} {d : Decidable p}
    {no : ∀ h, m (.isFalse h)} {yes : ∀ h, m (.isTrue h)} (h : ¬ p) :
    HEq (Decidable.casesOn (motive := m) d no yes) (no h) := by
  cases d <;> first | contradiction | rfl

omit [MonoidalCategory C] in
theorem hom_of_heq {X Y X' : C} (h : X = X') {f : X ⟶ Y} {g : X' ⟶ Y} (e : HEq f g) :
    f = eqToHom h ≫ g := by
  subst h
  simpa using eq_of_heq e

section Components
variable (W : FModule C P) {a b : FlowFactors t} {c : Coarsens a b} {h : c.IsProd}
    (p : c.ProductPosition h)

theorem prodComp_lt {i : Fin b.m} (hi : i < p.slot) :
    W.productComponent p i =
      eqToHom (pairFam_lt (fun j : Fin (b.m + 1) => W.obj (a.factor (j.cast h.1))) hi) ≫
        eqToHom (congrArg W.obj (p.before i hi).symm) := by
  refine hom_of_heq _ ?_
  unfold FModule.productComponent
  simp only [id_eq]
  apply HEq.trans (pickYes hi)
  exact eq_mpr_heq' _ _

theorem prodComp_gt {i : Fin b.m} (hi : p.slot < i) :
    W.productComponent p i =
      eqToHom (pairFam_gt (fun j : Fin (b.m + 1) => W.obj (a.factor (j.cast h.1))) hi) ≫
        eqToHom (congrArg W.obj (p.after i hi).symm) := by
  refine hom_of_heq _ ?_
  unfold FModule.productComponent
  simp only [id_eq]
  apply HEq.trans (pickNo (not_lt.mpr hi.le))
  apply HEq.trans (eq_mpr_heq' _ _)
  apply HEq.trans (pickNo (Ne.symm (ne_of_lt hi)))
  exact eq_mpr_heq' _ _

theorem prodComp_slot :
    W.productComponent p p.slot =
      eqToHom (pairFam_eq (fun j : Fin (b.m + 1) => W.obj (a.factor (j.cast h.1))) p.slot) ≫
        W.toFModuleData.prodMap p.datum := by
  refine hom_of_heq _ ?_
  unfold FModule.productComponent
  simp only [id_eq]
  apply HEq.trans (pickNo (lt_irrefl _))
  apply HEq.trans (eq_mpr_heq' _ _)
  apply HEq.trans (pickYes rfl)
  exact eq_mpr_heq' _ _

end Components

section FaceComponents
variable (W : FModule C P) {a b : FlowFactors t} {c : Coarsens a b} {h : c.IsFace}
    (p : c.FacePosition h)

theorem faceComp_slot : W.faceComponent p p.slot = W.toFModuleData.faceMap p.datum := by
  simp [FModule.faceComponent]

theorem faceComp_off {i : Fin b.m} (hi : i ≠ p.slot) :
    W.faceComponent p i = eqToHom (congrArg W.obj (p.other i hi).symm) := by
  simp [FModule.faceComponent, hi]

end FaceComponents

section Transport
variable (W : FModule C P)

theorem faceMap_transport {A B D E : FlowTriple P}
    (f : FaceDatum B A) (g : FaceDatum E D)
    (h : B = E) (l : A = D) (k : f.k.val = g.k.val) :
    W.toFModuleData.faceMap f ≫ eqToHom (congrArg W.obj h) =
      eqToHom (congrArg W.obj l) ≫ W.toFModuleData.faceMap g := by
  subst E
  subst D
  have he : f.k = g.k := Fin.ext k
  have eq : f = g := by cases f; cases g; cases he; rfl
  subst g
  simp

theorem prodMap_transport {T A B T' A' B' : FlowTriple P} (d : ProdDatum T A B)
    (d' : ProdDatum T' A' B') (t0 : T = T') (a0 : A = A') (b0 : B = B')
    (cut : d.k.val = d'.k.val) (mid : (⟨_, d.q⟩ : P.total) = ⟨_, d'.q⟩) :
    W.toFModuleData.prodMap d ≫ eqToHom (congrArg W.obj t0) =
      (eqToHom (congrArg W.obj a0) ⊗ eqToHom (congrArg W.obj b0)) ≫
        W.toFModuleData.prodMap d' := by
  subst T' A' B'
  have k : d.k = d'.k := Fin.ext cut
  have dd : d = d' := by
    cases d
    cases d'
    cases k
    cases eq_of_heq (Sigma.mk.inj_iff.mp mid).2
    rfl
  subst d'
  simp

end Transport


section AtIndex
variable (W : FModule C P)

theorem faceComp_at {a b : FlowFactors t} {c : Coarsens a b} {h : c.IsFace}
    (p : c.FacePosition h) {i : Fin b.m} (hi : i.val = p.slot.val) :
    ∃ d : FaceDatum (b.factor i) (a.factor (i.cast h.1)), d.k.val = p.datum.k.val ∧
      W.faceComponent p i = W.toFModuleData.faceMap d := by
  have e : i = p.slot := Fin.ext hi
  subst e
  exact ⟨p.datum, rfl, faceComp_slot W p⟩

theorem prodComp_at {a b : FlowFactors t} {c : Coarsens a b} {h : c.IsProd}
    (p : c.ProductPosition h) {i : Fin b.m} (hi : i.val = p.slot.val) :
    ∃ d : ProdDatum (b.factor i) (a.factor (i.castSucc.cast h.1)) (a.factor (i.succ.cast h.1)),
      d.k.val = p.datum.k.val ∧ (⟨_, d.q⟩ : P.total) = ⟨_, p.datum.q⟩ ∧
      ∃ e : pairFam (fun j : Fin (b.m + 1) => W.obj (a.factor (j.cast h.1))) p.slot i =
          W.obj (a.factor (i.castSucc.cast h.1)) ⊗ W.obj (a.factor (i.succ.cast h.1)),
        W.productComponent p i = eqToHom e ≫ W.toFModuleData.prodMap d := by
  have e : i = p.slot := Fin.ext hi
  subst e
  exact ⟨p.datum, rfl, rfl, pairFam_eq _ _, prodComp_slot W p⟩

/-- Pardon (7.1.1), (7.1.2), Definition 7.1.4 (iii-a): a product followed by a face map in the
right factor, versus the face map in the left factor followed by a product. -/
theorem core_left {T A B A' T' B' : FlowTriple P}
    (d : ProdDatum T A B) (e : FaceDatum A A') (d' : ProdDatum T' A' B') (e' : FaceDatum T T')
    (hB : B' = B) (k1 : e'.k.val = e.k.val) (k2 : d'.k.val + 1 = d.k.val) :
    (W.toFModuleData.faceMap e ⊗ eqToHom (congrArg W.obj hB)) ≫ W.toFModuleData.prodMap d =
      W.toFModuleData.prodMap d' ≫ W.toFModuleData.faceMap e' := by
  subst hB
  simp only [eqToHom_refl, MonoidalCategory.tensorHom_id]
  exact W.prod_face_left d e d' e' k1 k2

/-- Definition 7.1.4 (iii-b). -/
theorem core_right {T A B B' T' A' : FlowTriple P}
    (d : ProdDatum T A B) (e : FaceDatum B B') (d' : ProdDatum T' A' B') (e' : FaceDatum T T')
    (hA : A' = A) (k1 : d'.k.val = d.k.val) (k2 : e'.k.val = d.k.val + e.k.val) :
    (eqToHom (congrArg W.obj hA) ⊗ W.toFModuleData.faceMap e) ≫ W.toFModuleData.prodMap d =
      W.toFModuleData.prodMap d' ≫ W.toFModuleData.faceMap e' := by
  subst hA
  simp only [eqToHom_refl, MonoidalCategory.id_tensorHom]
  exact W.prod_face_right d e d' e' k1 k2

end AtIndex

end ImplicitAtlas.Full.FA.ProdFaceDiamond
end
