import ImplicitAtlas.Impl.Full.EQ.MFCellRel.Laws
import ImplicitAtlas.Impl.Full.EQ.MFCellRel.Casts

/-! Pardon, arXiv:1309.2370v6, §7.3: on every term of the stratum diagrams the face and product
morphisms of an augmented resolution cell are the canonical atlas steps, moved past the degree
shifts by the codimension and the virtual dimension. -/
noncomputable section
open CategoryTheory MonoidalCategory
open scoped TensorProduct Classical
namespace ImplicitAtlas.Impl.Full.EQ.MFCellRel

open ImplicitAtlas.Full ImplicitAtlas.Full.EQ ImplicitAtlas.Full.FA
open ImplicitAtlas.Full.FA.AugmentedFlow ImplicitAtlas.Full.FA.ResolutionPinning
open ImplicitAtlas.Full.FA.AugmentedCoherence
open ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Reindex (comapHom)
set_option linter.all false
set_option linter.unusedVariables false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 2000000

variable {Z : FA.SemiBase.{0}} {P : FA.Generators.{0,0} Z} {H : Type} [Group H]
  {E : FA.EquivariantFlowCategoryDiagram Z P H} {A : FA.EquivariantCornerAtlas E}
  {ω : FA.CornerAtlas.EquivariantCoherentOrientation E A} {R : Type} [CommRing R] {n : ℕ}
  (c : MFCellPreData E A ω R n)

/-! ### Shift bookkeeping -/

theorem addHom_zero (a : ℤ) (C : HA.ComplexOf R) (h : a + -0 = a) :
    shiftCxAddHom a (-0) C ≫ eqToHom (congrArg (fun k => shiftCx k C) h) =
      shiftMap (shiftCxZeroIso C).hom a := by
  refine HomologicalComplex.Hom.ext (funext fun q => ModuleCat.hom_ext (LinearMap.ext fun x => ?_))
  rw [HomologicalComplex.comp_f, HomologicalComplex.eqToHom_f]
  have key : ∀ {i j k : ℤ} (h1 : i = j) (h2 : C.X j = C.X k) (h3 : i = k) (y : C.X i),
      (eqToHom (C := ModuleCat R) h2).hom (HA.castX C h1 y) = HA.castX C h3 y := by
    intro i j k h1 h2 h3 y
    subst h1
    subst h3
    rfl
  exact key (i := q - a - -0) (j := q - (a + -0)) (k := q - a) (by omega) (by rw [h])
    (by omega) x

theorem shift_face_decomp {P0 C0 D Q' : HA.ComplexOf R} (a c1 t c2 : ℤ) (h1 : c1 = -1 + c2)
    (h2 : t = a + -1) (h3 : a + c1 = t + c2) (f0 : P0 ⟶ shiftCx c1 C0) (g : C0 ⟶ D)
    (e : shiftCx c2 D ⟶ Q') :
    shiftMap (f0 ≫ shiftMap g c1 ≫ shiftCast (-1) c2 c1 h1 D ≫ shiftMap e (-1)) a ≫
        unshiftCast a (-1) t h2 Q' =
      shiftMap f0 a ≫ mv a c1 t c2 h3 g ≫ shiftMap e t := by
  simp only [shiftMap_comp, Category.assoc]
  rw [shiftMap_unshiftCast]
  rw [← shiftCast_unshiftCast a c1 t c2 h1 h2 h3 g]
  simp only [Category.assoc]

theorem shift_prod_decomp {P1 P2 C1 C2 D Q' : HA.ComplexOf R} (a b c1 c2 t e : ℤ)
    (h1 : c1 + c2 = -1 + e) (h2 : t = a + b + -1) (f1 : P1 ⟶ shiftCx c1 C1)
    (f2 : P2 ⟶ shiftCx c2 C2) (g : HA.tensorCx C1 C2 ⟶ D) (w : shiftCx e D ⟶ Q') :
    shiftTensor a b P1 P2 ≫
        shiftMap (HA.tensorMap f1 f2 ≫ shiftTensor c1 c2 C1 C2 ≫ shiftMap g (c1 + c2) ≫
          shiftCast (-1) e (c1 + c2) h1 D ≫ shiftMap w (-1)) (a + b) ≫
          unshiftCast (a + b) (-1) t h2 Q' =
      HA.tensorMap (shiftMap f1 a) (shiftMap f2 b) ≫ mvP a b c1 c2 t e h1 h2 g ≫
        shiftMap w t := by
  unfold mvP
  simp only [shiftMap_comp, Category.assoc]
  rw [← Category.assoc (shiftTensor a b P1 P2), ← FM.tensorShiftNaturality, Category.assoc,
    shiftMap_unshiftCast]

/-! ### The canonical steps on the terms -/

section Terms
variable {T X Y : FA.FlowTriple (FA.Generators.pullback c.toSemiMap.toHom P)}

/-- The canonical face step on a stratum term. -/
def tF (d : FA.FaceDatum T X) (s u : (Dg c).X.Strata X) (h : s ≤ u) :
    (c.localModel X s u h).virtualRel ⟶
      (c.localModel T (FA.faceStratum (W := (Dg c).X) d s)
        (FA.faceStratum (W := (Dg c).X) d u) (faceStratum_mono (Dg c).X d h)).virtualRel :=
  (c.relFaceStep d s u h).totalRel _ _ _ ≫ (shiftCxZeroIso _).hom

/-- The canonical product step on a pair of stratum terms. -/
def tP (d : FA.ProdDatum T X Y) (x x' : (Dg c).X.Strata X) (h : x ≤ x')
    (y y' : (Dg c).X.Strata Y) (k : y ≤ y') :
    HA.tensorCx (c.localModel X x x' h).virtualRel (c.localModel Y y y' k).virtualRel ⟶
      (c.localModel T (FA.prodStratum (W := (Dg c).X) d x y)
        (FA.prodStratum (W := (Dg c).X) d x' y') (prodStratum_mono (Dg c).X d h k)).virtualRel :=
  (c.relProdStep d x x' h y y' k).total

/-- The boundary term of a stratum pair which is not the top pair. -/
def eb (t : FA.FlowTriple (FA.Generators.pullback c.toSemiMap.toHom P))
    (s u : (Dg c).X.Strata t) (h : s ≤ u) (hnt : ¬ (s.codim = 0 ∧ u.codim = 0)) :
    (c.bdDiag t).obj s u h ≅ shiftCx (s.codim : ℤ) (c.localModel t s u h).virtualRel :=
  (c.bdTermIso t s u h).trans (eqToIso (if_neg hnt))

theorem uApp_app (t : FA.FlowTriple (FA.Generators.pullback c.toSemiMap.toHom P))
    (s u : (Dg c).X.Strata t) (h : s ≤ u) (hnt : ¬ (s.codim = 0 ∧ u.codim = 0)) :
    (uApp c t).app s u h =
      shiftMap ((eb c t s u h hnt).hom ≫ (c.relTermIso t s u h).inv) (-t.vdim) := by
  have key : (c.bdNatural t).app s u h =
      (eb c t s u h hnt).hom ≫ (c.relTermIso t s u h).inv := by
    have H := c.bdNatural_pinned_nonTop h hnt
    change (eb c t s u h hnt).inv ≫ (c.bdNatural t).app s u h ≫ (c.relTermIso t s u h).hom =
      𝟙 _ at H
    rw [Iso.inv_comp_eq, Category.comp_id, ← Iso.eq_comp_inv] at H
    exact H
  exact congrArg (fun z => shiftMap z (-t.vdim)) key

theorem bF_app (d : FA.FaceDatum T X) (s u : (Dg c).X.Strata X) (h : s ≤ u) :
    (bF c d).app s u h =
      shiftMap (c.relTermIso X s u h).hom (-X.vdim) ≫
        mv (-X.vdim) (s.codim : ℤ) (-T.vdim) ((FA.faceStratum (W := (Dg c).X) d s).codim : ℤ)
          (by rw [codim_faceStratum, vdim_face d]; push_cast; ring) (tF c d s u h) ≫
        shiftMap (eb c T _ _ (faceStratum_mono (Dg c).X d h)
          (not_topPair_faceStratum d s u)).inv (-T.vdim) := by
  have e0 : (c.faceHom d).app s u h =
      (c.relTermIso X s u h).hom ≫ shiftMap (tF c d s u h) (s.codim : ℤ) ≫
        shiftCast (-1) ((FA.faceStratum (W := (Dg c).X) d s).codim : ℤ) (s.codim : ℤ)
          (by rw [codim_faceStratum]; push_cast; ring) _ ≫
        shiftMap (eb c T _ _ (faceStratum_mono (Dg c).X d h)
          (not_topPair_faceStratum d s u)).inv (-1) := by
    rw [c.faceHom_pinned]
    unfold ImplicitAtlas.Full.EQ.totalAt
    rw [addHom_zero _ _ (by simp), ← shiftMap_comp]
    rfl
  change shiftMap ((c.faceHom d).app s u h) (-X.vdim) ≫
    unshiftCast (-X.vdim) (-1) (-T.vdim) (by rw [vdim_face d]; ring) _ = _
  rw [e0]
  exact shift_face_decomp _ _ _ _ _ _ _ _ _ _

theorem rF_app (d : FA.FaceDatum T X) (s u : (Dg c).X.Strata X) (h : s ≤ u) :
    (rF c d).app s u h =
      shiftMap (c.relTermIso X s u h).hom (-X.vdim) ≫
        mv (-X.vdim) (s.codim : ℤ) (-T.vdim) ((FA.faceStratum (W := (Dg c).X) d s).codim : ℤ)
          (by rw [codim_faceStratum, vdim_face d]; push_cast; ring) (tF c d s u h) ≫
        shiftMap (c.relTermIso T _ _ (faceStratum_mono (Dg c).X d h)).inv (-T.vdim) := by
  change (bF c d).app s u h ≫ (uApp c T).app _ _ (faceStratum_mono (Dg c).X d h) = _
  rw [bF_app, uApp_app c T _ _ _ (not_topPair_faceStratum d s u), shiftMap_comp]
  simp only [Category.assoc]
  rw [shiftMap_iso_cancel]

theorem bP_app (d : FA.ProdDatum T X Y) (x x' : (Dg c).X.Strata X) (h : x ≤ x')
    (y y' : (Dg c).X.Strata Y) (k : y ≤ y') :
    (bP c d).app (x, y) (x', y') ⟨h, k⟩ =
      HA.tensorMap (shiftMap (c.relTermIso X x x' h).hom (-X.vdim))
          (shiftMap (c.relTermIso Y y y' k).hom (-Y.vdim)) ≫
        mvP (-X.vdim) (-Y.vdim) (x.codim : ℤ) (y.codim : ℤ) (-T.vdim)
          ((FA.prodStratum (W := (Dg c).X) d x y).codim : ℤ)
          (by rw [codim_prodStratum]; push_cast; ring) (by rw [vdim_prod d]; ring)
          (tP c d x x' h y y' k) ≫
        shiftMap (eb c T _ _ (prodStratum_mono (Dg c).X d h k)
          (not_topPair_prodStratum d x x' y y')).inv (-T.vdim) := by
  change shiftTensor (-X.vdim) (-Y.vdim) _ _ ≫
      shiftMap ((c.prodHom d).app (x, y) (x', y') ⟨h, k⟩) (-X.vdim + -Y.vdim) ≫
      unshiftCast (-X.vdim + -Y.vdim) (-1) (-T.vdim) (by rw [vdim_prod d]; ring) _ = _
  rw [c.prodHom_pinned]
  exact shift_prod_decomp _ _ _ _ _ _ _ _ _ _ _ _

theorem rP_app (d : FA.ProdDatum T X Y) (x x' : (Dg c).X.Strata X) (h : x ≤ x')
    (y y' : (Dg c).X.Strata Y) (k : y ≤ y') :
    (rP c d).app (x, y) (x', y') ⟨h, k⟩ =
      HA.tensorMap (shiftMap (c.relTermIso X x x' h).hom (-X.vdim))
          (shiftMap (c.relTermIso Y y y' k).hom (-Y.vdim)) ≫
        mvP (-X.vdim) (-Y.vdim) (x.codim : ℤ) (y.codim : ℤ) (-T.vdim)
          ((FA.prodStratum (W := (Dg c).X) d x y).codim : ℤ)
          (by rw [codim_prodStratum]; push_cast; ring) (by rw [vdim_prod d]; ring)
          (tP c d x x' h y y' k) ≫
        shiftMap (c.relTermIso T _ _ (prodStratum_mono (Dg c).X d h k)).inv (-T.vdim) := by
  change (bP c d).app (x, y) (x', y') ⟨h, k⟩ ≫
    (uApp c T).app _ _ (prodStratum_mono (Dg c).X d h k) = _
  rw [bP_app, uApp_app c T _ _ _ (not_topPair_prodStratum d x x' y y'), shiftMap_comp]
  simp only [Category.assoc]
  rw [shiftMap_iso_cancel]

end Terms

end ImplicitAtlas.Impl.Full.EQ.MFCellRel
end
