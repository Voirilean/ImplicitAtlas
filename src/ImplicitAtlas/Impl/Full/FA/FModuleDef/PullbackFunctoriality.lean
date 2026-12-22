import Mathlib
import ImplicitAtlas.Specs.Full.FA.FlowIndex
import ImplicitAtlas.Specs.Full.FA.FlowFactorsCore
import ImplicitAtlas.Specs.Full.FA.FModuleDef

noncomputable section
namespace ImplicitAtlas.Full.FA
open CategoryTheory MonoidalCategory

universe v u

/-
FA02A (proofs) · functoriality of the pullback of F-modules (Pardon Def. 7.1.4): `id*W ≅ W` and
`f*(g*W) ≅ (g∘f)*W`, canonically.  The comparison maps are `eqToHom`s along equalities of triples;
that they commute with the structure maps follows from the uniqueness of product decompositions
(`ProdDatum.eq_of`) and the transport lemmas `prodMap_congr`, `faceMap_congr`.
-/

section PullbackFunctoriality

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A product decomposition `T = A ⊗ B` is unique: the position `k` is the dimension of `A`, and the
middle generator `q` is read off the last generator of `A`.  (A face decomposition is *not* unique
in general, whence the position hypotheses in the face axioms.) -/
theorem ProdDatum.eq_of {Z : SemiBase} {P : Generators Z} {T A B : FlowTriple P}
    (d d' : ProdDatum T A B) : d = d' := by
  obtain ⟨k, q, hl, hr, e1, e2⟩ := d
  obtain ⟨k', q', hl', hr', e1', e2'⟩ := d'
  have hk : k = k' := Fin.ext
    ((congrArg FlowTriple.n e1 : k.val = A.n).trans (congrArg FlowTriple.n e1' : k'.val = A.n).symm)
  subst hk
  have hq : q = q' := by
    have h1 := (FlowTriple.left_q_total T k q hl).symm.trans
      ((congrArg (fun s : FlowTriple P => (⟨_, s.q⟩ : P.total)) (e1.trans e1'.symm)).trans
        (FlowTriple.left_q_total T k q' hl'))
    exact eq_of_heq (Sigma.mk.inj_iff.1 h1).2
  subst hq
  rfl

/-- The tautological product decomposition `t = (σ|[0…k]) ⊗ (σ|[k…n])`. -/
def ProdDatum.self {Z : SemiBase} {P : Generators Z} (t : FlowTriple P) (k : Fin (t.n + 1))
    (q : P.gen (Z.vertexAt t.σ k)) (hl : 0 < k.val ∨ P.action _ t.p < P.action _ q)
    (hr : k.val < t.n ∨ P.action _ q < P.action _ t.q) :
    ProdDatum t (t.left k q hl) (t.right k q hr) :=
  ⟨k, q, hl, hr, rfl, rfl⟩

/-- The tautological face decomposition. -/
def FaceDatum.self {Z : SemiBase} {P : Generators Z} (t : FlowTriple P) (k : Fin (t.n + 1))
    (h0 : 0 < k.val) (hn : k.val < t.n) : FaceDatum t (t.omit k h0 hn) :=
  ⟨k, h0, hn, rfl⟩

theorem FModuleData.prodMap_self {Z : SemiBase} {P : Generators Z} (W : FModuleData C P)
    (t : FlowTriple P) (k : Fin (t.n + 1)) (q : P.gen (Z.vertexAt t.σ k))
    (hl : 0 < k.val ∨ P.action _ t.p < P.action _ q)
    (hr : k.val < t.n ∨ P.action _ q < P.action _ t.q) :
    W.prodMap (ProdDatum.self t k q hl hr) = W.prod t k q hl hr := by
  simp only [FModuleData.prodMap, ProdDatum.self, eqToHom_refl, tensor_id, Category.id_comp]

theorem FModuleData.faceMap_self {Z : SemiBase} {P : Generators Z} (W : FModuleData C P)
    (t : FlowTriple P) (k : Fin (t.n + 1)) (h0 : 0 < k.val) (hn : k.val < t.n) :
    W.faceMap (FaceDatum.self t k h0 hn) = W.face t k h0 hn := by
  simp only [FModuleData.faceMap, FaceDatum.self, eqToHom_refl, Category.id_comp]

/-- Transport of a product map along equalities of the three triples (the `ProdDatum`s are unique). -/
theorem FModuleData.prodMap_congr {Z : SemiBase} {P : Generators Z} (W : FModuleData C P)
    {T A B T' A' B' : FlowTriple P} (hT : T = T') (hA : A = A') (hB : B = B')
    (d : ProdDatum T A B) (d' : ProdDatum T' A' B') :
    (eqToHom (congrArg W.obj hA) ⊗ eqToHom (congrArg W.obj hB)) ≫ W.prodMap d' =
      W.prodMap d ≫ eqToHom (congrArg W.obj hT) := by
  subst hT hA hB
  rw [ProdDatum.eq_of d d']
  simp

/-- Transport of a face map along equalities of the two triples (for decompositions at the same
position). -/
theorem FModuleData.faceMap_congr {Z : SemiBase} {P : Generators Z} (W : FModuleData C P)
    {T X T' X' : FlowTriple P} (hT : T = T') (hX : X = X')
    (d : FaceDatum T X) (d' : FaceDatum T' X') (hk : d.k.val = d'.k.val) :
    eqToHom (congrArg W.obj hX) ≫ W.faceMap d' = W.faceMap d ≫ eqToHom (congrArg W.obj hT) := by
  subst hT hX
  obtain ⟨k, h0, hn, e⟩ := d
  obtain ⟨k', h0', hn', e'⟩ := d'
  have hk' : k = k' := Fin.ext hk
  subst hk'
  simp

/-- A morphism of F-modules which is componentwise invertible is an isomorphism. -/
def FModule.isoOfAppIsIso {Z : SemiBase} {P : Generators Z} {W W' : FModule C P} (φ : W ⟶ W')
    [∀ t, IsIso (φ.app t)] : W ≅ W' where
  hom := φ
  inv :=
    { app := fun t => inv (φ.app t)
      comm_prod := fun t k q hl hr => by
        have h := φ.comm_prod t k q hl hr
        rw [← cancel_mono (φ.app t)]
        simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
        rw [← h, ← Category.assoc, ← tensor_comp, IsIso.inv_hom_id, IsIso.inv_hom_id, tensor_id,
          Category.id_comp]
      comm_face := fun t k h0 hn => by
        have h := φ.comm_face t k h0 hn
        rw [← cancel_mono (φ.app t)]
        simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
        rw [← h, ← Category.assoc, IsIso.inv_hom_id, Category.id_comp] }
  hom_inv_id := FModule.hom_ext fun t => by simp
  inv_hom_id := FModule.hom_ext fun t => by simp

section Id

variable {Z : SemiBase} {P : Generators Z}

/-- Pullback along the identity does not change triples. -/
theorem FlowTriple.along_id (t : FlowTriple P) :
    FlowTriple.along (SemiBase.Hom.id Z) (P := P) t = t := rfl

/-- The canonical comparison `(id)*W → W`. -/
def FModule.pullbackIdHom (W : FModule C P) : W.pullback (SemiBase.Hom.id Z) ⟶ W where
  app t := eqToHom (congrArg W.obj (FlowTriple.along_id t))
  comm_prod t k q hl hr := by
    have key := FModuleData.prodMap_congr W.toFModuleData
      (FlowTriple.along_id t) (FlowTriple.along_id (t.left k q hl))
      (FlowTriple.along_id (t.right k q hr))
      ((ProdDatum.self t k q hl hr).along (SemiBase.Hom.id Z)) (ProdDatum.self t k q hl hr)
    have e1 : (W.pullback (SemiBase.Hom.id Z)).toFModuleData.prodMap (ProdDatum.self t k q hl hr) =
        W.toFModuleData.prodMap ((ProdDatum.self t k q hl hr).along (SemiBase.Hom.id Z)) :=
      FModuleData.pullback_prodMap (SemiBase.Hom.id Z) W.toFModuleData (ProdDatum.self t k q hl hr)
    have hX := FModuleData.prodMap_self (W.pullback (SemiBase.Hom.id Z)).toFModuleData t k q hl hr
    have hY := FModuleData.prodMap_self W.toFModuleData t k q hl hr
    rw [← hX, e1, ← hY]
    exact key
  comm_face t k h0 hn := by
    have key := FModuleData.faceMap_congr W.toFModuleData
      (FlowTriple.along_id t) (FlowTriple.along_id (t.omit k h0 hn))
      ((FaceDatum.self t k h0 hn).along (SemiBase.Hom.id Z)) (FaceDatum.self t k h0 hn) rfl
    have e1 : (W.pullback (SemiBase.Hom.id Z)).toFModuleData.faceMap (FaceDatum.self t k h0 hn) =
        W.toFModuleData.faceMap ((FaceDatum.self t k h0 hn).along (SemiBase.Hom.id Z)) :=
      FModuleData.pullback_faceMap (SemiBase.Hom.id Z) W.toFModuleData (FaceDatum.self t k h0 hn)
    have hX := FModuleData.faceMap_self (W.pullback (SemiBase.Hom.id Z)).toFModuleData t k h0 hn
    have hY := FModuleData.faceMap_self W.toFModuleData t k h0 hn
    rw [← hX, e1, ← hY]
    exact key

instance (W : FModule C P) (t : FlowTriple (Generators.pullback (SemiBase.Hom.id Z) P)) :
    IsIso ((FModule.pullbackIdHom W).app t) := by
  dsimp only [FModule.pullbackIdHom]; infer_instance

/-- **Functoriality of pullback, identity**: `(id)*W ≅ W`, canonically (by the identity maps of
`W(σ,p,q)`; `id*P = P` and `id(σ) = σ` hold on the nose). -/
def FModule.pullback_id (W : FModule C P) : W.pullback (SemiBase.Hom.id Z) ≅ W :=
  FModule.isoOfAppIsIso (FModule.pullbackIdHom W)

end Id

section Comp

variable {X Y Z : SemiBase} {P : Generators Z} (f : SemiBase.Hom X Y) (g : SemiBase.Hom Y Z)

/-- Iterated pullback of triples: `(f*g*P)`-triples map to `P`-triples through `g ∘ f`. -/
theorem FlowTriple.along_comp (t : FlowTriple (Generators.pullback f (Generators.pullback g P))) :
    (t.along f).along g = FlowTriple.along (g.comp f) (P := P) t := by
  apply FlowTriple.ext_total
  · rfl
  · exact (FlowTriple.along_p_total g (t.along f)).trans
      ((congrArg (Generators.pullbackTotal g) (FlowTriple.along_p_total f t)).trans
        (FlowTriple.along_p_total (g.comp f) (P := P) t).symm)
  · exact (FlowTriple.along_q_total g (t.along f)).trans
      ((congrArg (Generators.pullbackTotal g) (FlowTriple.along_q_total f t)).trans
        (FlowTriple.along_q_total (g.comp f) (P := P) t).symm)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The canonical comparison `f*(g*W) → (g∘f)*W`. -/
def FModule.pullbackCompHom (W : FModule C P) :
    (W.pullback g).pullback f ⟶ W.pullback (g.comp f) where
  app t := eqToHom (congrArg W.obj (FlowTriple.along_comp f g t))
  comm_prod t k q hl hr := by
    have key := FModuleData.prodMap_congr W.toFModuleData
      (FlowTriple.along_comp f g t) (FlowTriple.along_comp f g (t.left k q hl))
      (FlowTriple.along_comp f g (t.right k q hr))
      (((ProdDatum.self t k q hl hr).along f).along g)
      ((ProdDatum.self t k q hl hr).along (g.comp f))
    have e1 : ((W.pullback g).pullback f).toFModuleData.prodMap (ProdDatum.self t k q hl hr) =
        W.toFModuleData.prodMap (((ProdDatum.self t k q hl hr).along f).along g) :=
      (FModuleData.pullback_prodMap f (W.pullback g).toFModuleData (ProdDatum.self t k q hl hr)).trans
        (FModuleData.pullback_prodMap g W.toFModuleData ((ProdDatum.self t k q hl hr).along f))
    have e2 : (W.pullback (g.comp f)).toFModuleData.prodMap (ProdDatum.self t k q hl hr) =
        W.toFModuleData.prodMap ((ProdDatum.self t k q hl hr).along (g.comp f)) :=
      FModuleData.pullback_prodMap (g.comp f) W.toFModuleData (ProdDatum.self t k q hl hr)
    have hX := FModuleData.prodMap_self ((W.pullback g).pullback f).toFModuleData t k q hl hr
    have hY := FModuleData.prodMap_self (W.pullback (g.comp f)).toFModuleData t k q hl hr
    rw [← hX, ← hY, e1, e2]
    exact key
  comm_face t k h0 hn := by
    have key := FModuleData.faceMap_congr W.toFModuleData
      (FlowTriple.along_comp f g t) (FlowTriple.along_comp f g (t.omit k h0 hn))
      (((FaceDatum.self t k h0 hn).along f).along g)
      ((FaceDatum.self t k h0 hn).along (g.comp f)) rfl
    have e1 : ((W.pullback g).pullback f).toFModuleData.faceMap (FaceDatum.self t k h0 hn) =
        W.toFModuleData.faceMap (((FaceDatum.self t k h0 hn).along f).along g) :=
      (FModuleData.pullback_faceMap f (W.pullback g).toFModuleData (FaceDatum.self t k h0 hn)).trans
        (FModuleData.pullback_faceMap g W.toFModuleData ((FaceDatum.self t k h0 hn).along f))
    have e2 : (W.pullback (g.comp f)).toFModuleData.faceMap (FaceDatum.self t k h0 hn) =
        W.toFModuleData.faceMap ((FaceDatum.self t k h0 hn).along (g.comp f)) :=
      FModuleData.pullback_faceMap (g.comp f) W.toFModuleData (FaceDatum.self t k h0 hn)
    have hX := FModuleData.faceMap_self ((W.pullback g).pullback f).toFModuleData t k h0 hn
    have hY := FModuleData.faceMap_self (W.pullback (g.comp f)).toFModuleData t k h0 hn
    rw [← hX, ← hY, e1, e2]
    exact key

instance (W : FModule C P) (t : FlowTriple (Generators.pullback f (Generators.pullback g P))) :
    IsIso ((FModule.pullbackCompHom f g W).app t) := by
  dsimp only [FModule.pullbackCompHom]; infer_instance

/-- **Functoriality of pullback, composition**: `f*(g*W) ≅ (g∘f)*W`, canonically (by the transport
maps `W(f g σ) = W((g∘f) σ)` along the equality of triples `along_comp`). -/
def FModule.pullback_comp (W : FModule C P) :
    (W.pullback g).pullback f ≅ W.pullback (g.comp f) :=
  FModule.isoOfAppIsIso (FModule.pullbackCompHom f g W)

end Comp

end PullbackFunctoriality

end ImplicitAtlas.Full.FA
end
