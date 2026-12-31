import ImplicitAtlas.Impl.Full.FA.AugmentedFlow.Shift
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.FModule.VShift
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Associator.Basic

/-! Pardon, arXiv:1309.2370v6, §7.3 writes the augmented complexes with the terms shifted by the
codimension and the whole complex shifted by the virtual dimension.  This file collects the
elementary calculus of these degree shifts: transport of a map between two splittings of the same
total shift, the shifted bilinear maps on tensor generators, and the sign identities. -/
noncomputable section
open CategoryTheory MonoidalCategory
open scoped TensorProduct DirectSum Classical
namespace ImplicitAtlas.Impl.Full.EQ.MFCellRel

open ImplicitAtlas.Full ImplicitAtlas.Full.FA
open ImplicitAtlas.Full.FA.AugmentedFlow ImplicitAtlas.Full.FA.AugmentedCoherence
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Associator
set_option linter.all false
set_option linter.unusedVariables false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 2000000

variable {R : Type} [CommRing R]

/-! ### Degree casts -/

theorem castX_castX (C : HA.ComplexOf R) {a b c : ℤ} (h : a = b) (h' : b = c) (x : C.X a) :
    HA.castX C h' (HA.castX C h x) = HA.castX C (h.trans h') x := by
  subst h; subst h'; rfl

theorem castX_hom {C D : HA.ComplexOf R} (f : C ⟶ D) {i j : ℤ} (h : i = j) (x : C.X i) :
    (f.f j).hom (HA.castX C h x) = HA.castX D h ((f.f i).hom x) := by
  subst h; rfl

theorem map_in_cast {C1 C2 D : HA.ComplexOf R} (F : HA.tensorCx C1 C2 ⟶ D) {m m' p p' q q' : ℤ}
    (hm : m = m') (hp : p = p') (hq : q = q') (h : p + q = m) (h' : p' + q' = m') (x : C1.X p)
    (y : C2.X q) :
    (F.f m').hom (HA.tensorIn C1 C2 m' p' q' h' (HA.castX C1 hp x ⊗ₜ[R] HA.castX C2 hq y)) =
      HA.castX D hm ((F.f m).hom (HA.tensorIn C1 C2 m p q h (x ⊗ₜ[R] y))) := by
  subst hm; subst hp; subst hq; rfl

theorem xiso_natural {C D : HA.ComplexOf R} (f : C ⟶ D) {i j : ℤ} (h : i = j) :
    (C.XIsoOfEq h).hom ≫ f.f j = f.f i ≫ (D.XIsoOfEq h).hom := by
  subst h; simp [HomologicalComplex.XIsoOfEq]

/-! ### Transport between two splittings of a total shift -/

/-- A map of complexes, carried between two ways of splitting the same total shift. -/
def mv {C D : HA.ComplexOf R} (a b t e : ℤ) (h : a + b = t + e) (f : C ⟶ D) :
    shiftCx a (shiftCx b C) ⟶ shiftCx t (shiftCx e D) :=
  unshiftCast a b (a + b) rfl C ≫ shiftMap f (a + b) ≫ shiftCast t e (a + b) h D

theorem mv_in {C D : HA.ComplexOf R} (a b t e : ℤ) (h : a + b = t + e) (f : C ⟶ D) (n : ℤ)
    (x : C.X (n - a - b)) :
    ((mv a b t e h f).f n).hom x =
      HA.castX D (show n - a - b = n - t - e by omega) ((f.f (n - a - b)).hom x) := by
  change HA.castX D (show n - (a + b) = n - t - e by omega)
      ((f.f (n - (a + b))).hom (HA.castX C (show n - a - b = n - (a + b) by omega) x)) = _
  rw [castX_hom, castX_castX]

theorem shiftMap_unshiftCast {C D : HA.ComplexOf R} (a b c : ℤ) (h : c = a + b) (f : C ⟶ D) :
    shiftMap (shiftMap f b) a ≫ unshiftCast a b c h D = unshiftCast a b c h C ≫ shiftMap f c := by
  refine HomologicalComplex.Hom.ext (funext fun q => ?_)
  change f.f (q - a - b) ≫ (D.XIsoOfEq (show q - a - b = q - c by omega)).hom =
    (C.XIsoOfEq (show q - a - b = q - c by omega)).hom ≫ f.f (q - c)
  exact (xiso_natural f _).symm

/-- A face term map between shifted complexes is the transport `mv`. -/
theorem shiftCast_unshiftCast {C D : HA.ComplexOf R} (a c1 t c2 : ℤ) (h1 : c1 = -1 + c2)
    (h2 : t = a + -1) (h3 : a + c1 = t + c2) (g : C ⟶ D) :
    shiftMap (shiftMap g c1) a ≫ shiftMap (shiftCast (-1) c2 c1 h1 D) a ≫
      unshiftCast a (-1) t h2 (shiftCx c2 D) = mv a c1 t c2 h3 g := by
  refine HomologicalComplex.Hom.ext (funext fun q => ModuleCat.hom_ext (LinearMap.ext fun x => ?_))
  refine Eq.trans ?_ (mv_in a c1 t c2 h3 g q x).symm
  change HA.castX D (show q - a - (-1) - c2 = q - t - c2 by omega)
      (HA.castX D (show q - a - c1 = q - a - (-1) - c2 by omega) ((g.f (q - a - c1)).hom x)) = _
  rw [castX_castX]

theorem shiftMap_iso_cancel {P Q W : HA.ComplexOf R} (i : P ≅ Q) (k : ℤ)
    (g : shiftCx k Q ⟶ W) : shiftMap i.inv k ≫ shiftMap i.hom k ≫ g = g := by
  rw [← Category.assoc, ← shiftMap_comp, i.inv_hom_id, shiftMap_id, Category.id_comp]

theorem shiftMap_iso_cancel' {P Q W : HA.ComplexOf R} (i : P ≅ Q) (k : ℤ)
    (g : shiftCx k P ⟶ W) : shiftMap i.hom k ≫ shiftMap i.inv k ≫ g = g := by
  rw [← Category.assoc, ← shiftMap_comp, i.hom_inv_id, shiftMap_id, Category.id_comp]

theorem mv_comp_mv {C D E : HA.ComplexOf R} (a b t e u v : ℤ) (h : a + b = t + e)
    (h' : t + e = u + v) (f : C ⟶ D) (g : D ⟶ E) :
    mv a b t e h f ≫ mv t e u v h' g = mv a b u v (h.trans h') (f ≫ g) := by
  refine HomologicalComplex.Hom.ext (funext fun q => ModuleCat.hom_ext (LinearMap.ext fun x => ?_))
  change ((mv t e u v h' g).f q).hom (((mv a b t e h f).f q).hom x) = _
  refine Eq.trans ?_ (mv_in a b u v (h.trans h') (f ≫ g) q x).symm
  refine Eq.trans (congrArg ((mv t e u v h' g).f q).hom (mv_in a b t e h f q x)) ?_
  refine Eq.trans (mv_in t e u v h' g q _) ?_
  refine Eq.trans (congrArg (HA.castX E (show q - t - e = q - u - v by omega))
    (castX_hom g _ _)) ?_
  exact castX_castX E _ _ _

/-! ### Shifted bilinear maps -/

/-- The product map between shifted complexes obtained from a map on the unshifted tensor
product: two shifts of each factor are moved outside, with the Koszul signs. -/
def mvP {C1 C2 C3 : HA.ComplexOf R} (a b c1 c2 t e : ℤ) (h1 : c1 + c2 = -1 + e)
    (h2 : t = a + b + -1) (f : HA.tensorCx C1 C2 ⟶ C3) :
    HA.tensorCx (shiftCx a (shiftCx c1 C1)) (shiftCx b (shiftCx c2 C2)) ⟶
      shiftCx t (shiftCx e C3) :=
  shiftTensor a b (shiftCx c1 C1) (shiftCx c2 C2) ≫
    shiftMap (shiftTensor c1 c2 C1 C2) (a + b) ≫
      shiftMap (shiftMap f (c1 + c2)) (a + b) ≫
        shiftMap (shiftCast (-1) e (c1 + c2) h1 C3) (a + b) ≫
          unshiftCast (a + b) (-1) t h2 (shiftCx e C3)

theorem mvP_in {C1 C2 C3 : HA.ComplexOf R} (a b c1 c2 t e : ℤ) (h1 : c1 + c2 = -1 + e)
    (h2 : t = a + b + -1) (f : HA.tensorCx C1 C2 ⟶ C3) (n i j m : ℤ) (h : i + j = n)
    (hm : (i - a - c1) + (j - b - c2) = m) (x : C1.X (i - a - c1)) (y : C2.X (j - b - c2)) :
    ((mvP a b c1 c2 t e h1 h2 f).f n).hom
        (HA.tensorIn (shiftCx a (shiftCx c1 C1)) (shiftCx b (shiftCx c2 C2)) n i j h
          (x ⊗ₜ[R] y)) =
      HA.shiftSign R (a * (j - b) + c1 * (j - b - c2)) •
        HA.castX C3 (show m = n - t - e by omega)
          ((f.f m).hom (HA.tensorIn C1 C2 m (i - a - c1) (j - b - c2) hm (x ⊗ₜ[R] y))) := by
  subst hm
  have e1 := shiftTensorAux_in a b (shiftCx c1 C1) (shiftCx c2 C2) n i j h x y
  have e2 := shiftTensorAux_in c1 c2 C1 C2 (n - (a + b)) (i - a) (j - b) (by omega) x y
  let K : HA.tensorTerm C1 C2 (n - (a + b) - (c1 + c2)) →ₗ[R]
      C3.X (n - t - e) :=
    (HA.castX C3 (show n - (a + b) - -1 - e = n - t - e by omega)).comp
      ((HA.castX C3 (show n - (a + b) - (c1 + c2) = n - (a + b) - -1 - e by omega)).comp
        (f.f (n - (a + b) - (c1 + c2))).hom)
  change K (shiftTensorAux c1 c2 C1 C2 (n - (a + b))
      (shiftTensorAux a b (shiftCx c1 C1) (shiftCx c2 C2) n
        (HA.tensorIn (shiftCx a (shiftCx c1 C1)) (shiftCx b (shiftCx c2 C2)) n i j h
          (x ⊗ₜ[R] y)))) = _
  rw [e1]
  erw [map_smul, e2]
  erw [map_smul, map_smul]
  rw [smul_smul, GA.shiftSign_mul]
  refine congrArg (HA.shiftSign R _ • ·) ?_
  change HA.castX C3 _ (HA.castX C3 _ ((f.f (n - (a + b) - (c1 + c2))).hom
    (HA.tensorIn C1 C2 (n - (a + b) - (c1 + c2)) (i - a - c1) (j - b - c2) _ (x ⊗ₜ[R] y)))) = _
  rw [castX_castX]
  have key : ∀ (m0 : ℤ) (h0 : m0 = (i - a - c1) + (j - b - c2)) (hp : (i - a - c1) +
        (j - b - c2) = m0) (h3 : m0 = n - t - e),
      HA.castX C3 h3 ((f.f m0).hom
          (HA.tensorIn C1 C2 m0 (i - a - c1) (j - b - c2) hp (x ⊗ₜ[R] y))) =
        HA.castX C3 (show (i - a - c1) + (j - b - c2) = n - t - e by omega)
          ((f.f ((i - a - c1) + (j - b - c2))).hom
            (HA.tensorIn C1 C2 ((i - a - c1) + (j - b - c2)) (i - a - c1) (j - b - c2) rfl
              (x ⊗ₜ[R] y))) := by
    intro m0 h0 hp h3
    subst h0
    rfl
  exact key _ (by omega) _ _

/-! ### Signs -/

theorem shiftSign_congr {s t : ℤ} (h : s = t) : HA.shiftSign R s = HA.shiftSign R t := by rw [h]

theorem shiftSign_add_two_mul (s k : ℤ) : HA.shiftSign R (s + 2 * k) = HA.shiftSign R s := by
  have hp : HA.parityOf (s + 2 * k) = 0 ↔ HA.parityOf s = 0 := by
    rw [GA.parityOf_eq_zero_iff, GA.parityOf_eq_zero_iff, Int.add_mul_emod_self_left]
  unfold HA.shiftSign
  simp only [hp]

/-! ### Associator naturality and morphism identities -/

theorem assoc_inv_natural {A A' B B' C C' : HA.ComplexOf R} (f : A ⟶ A') (g : B ⟶ B')
    (c : C ⟶ C') :
    (assocIso A B C).inv ≫ HA.tensorMap (HA.tensorMap f g) c =
      HA.tensorMap f (HA.tensorMap g c) ≫ (assocIso A' B' C').inv := by
  refine HomologicalComplex.Hom.ext (funext fun n => ModuleCat.hom_ext (LinearMap.ext fun w => ?_))
  exact (bwdAux_natural f g c n w).symm

theorem tensor_cancel_left {P Q Q' S S' U : HA.ComplexOf R} (k : ℤ) (i : Q ≅ Q')
    (f : P ⟶ shiftCx k Q') (g : S ⟶ S') (m : HA.tensorCx (shiftCx k Q') S' ⟶ U) :
    HA.tensorMap (f ≫ shiftMap i.inv k) (𝟙 S) ≫ HA.tensorMap (shiftMap i.hom k) g ≫ m =
      HA.tensorMap f g ≫ m := by
  rw [← Category.assoc, ← HA.tensorMap_comp, Category.assoc, ← shiftMap_comp, i.inv_hom_id,
    shiftMap_id, Category.comp_id, Category.id_comp]

theorem tensor_cancel_right {P Q Q' S S' U : HA.ComplexOf R} (k : ℤ) (i : Q ≅ Q')
    (f : P ⟶ shiftCx k Q') (g : S ⟶ S') (m : HA.tensorCx S' (shiftCx k Q') ⟶ U) :
    HA.tensorMap (𝟙 S) (f ≫ shiftMap i.inv k) ≫ HA.tensorMap g (shiftMap i.hom k) ≫ m =
      HA.tensorMap g f ≫ m := by
  rw [← Category.assoc, ← HA.tensorMap_comp, Category.assoc, ← shiftMap_comp, i.inv_hom_id,
    shiftMap_id, Category.comp_id, Category.id_comp]

theorem comp_heq_comp {P Q W W' : HA.ComplexOf R} (p : P ⟶ Q) (f : Q ⟶ W) (g : Q ⟶ W')
    (hW : W = W') (h : HEq f g) : HEq (p ≫ f) (p ≫ g) := by
  subst hW; cases (eq_of_heq h); rfl

theorem mv_heq {C D D' : HA.ComplexOf R} (a b t e e' : ℤ) (h : a + b = t + e)
    (h' : a + b = t + e') (he : e = e') (hD : D = D') (f : C ⟶ D) (f' : C ⟶ D') (hf : HEq f f') :
    HEq (mv a b t e h f) (mv a b t e' h' f') := by
  subst he; subst hD; cases (eq_of_heq hf); rfl

end ImplicitAtlas.Impl.Full.EQ.MFCellRel
