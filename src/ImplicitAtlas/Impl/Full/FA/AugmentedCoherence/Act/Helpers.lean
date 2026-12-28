import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.ActProd.Main
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.ActSStar.Main
import ImplicitAtlas.Impl.Full.FA.TwistedRelations.Coefficients

/-!
Helper lemmas for `XT3_FLOER_AUG_ACT`: transport of morphisms along equalities,
the shifted face/product squares, and the monoidal tensor product extension principle.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open ImplicitAtlas.Full ImplicitAtlas.Full.FA
open ImplicitAtlas.Full.HA
open ImplicitAtlas.Full.FA.AugmentedFlow

namespace ImplicitAtlas.Full.FA.AugmentedCoherence.Act

section Basics

variable {C : Type*} [Category C]

theorem eqToHom_self {X : C} (h : X = X) : eqToHom h = 𝟙 X := by
  rw [Subsingleton.elim h rfl]
  simp

theorem heq_of_comp_eqToHom {X Y Z : C} (f : X ⟶ Y) (g : X ⟶ Z) (h : Y = Z)
    (hf : f ≫ eqToHom h = g) : HEq f g :=
  (comp_eqToHom_heq f h).symm.trans (heq_of_eq hf)

theorem comp_eqToHom_eq_of_heq {X Y Z : C} (f : X ⟶ Y) (g : X ⟶ Z) (h : Y = Z)
    (hf : HEq f g) : f ≫ eqToHom h = g := by
  cases h
  simpa using (heq_iff_eq.mp hf)

theorem iso_inv_eqToHom {S : Type} {X Y : S → C}
    (e : ∀ s, X s ≅ Y s) {s s' : S} (h : s = s') :
    (e s).inv ≫ eqToHom (congrArg X h) = eqToHom (congrArg Y h) ≫ (e s').inv := by
  cases h
  simp

theorem iso_hom_eqToHom {S : Type} {X Y : S → C}
    (e : ∀ s, X s ≅ Y s) {s s' : S} (h : s = s') :
    (e s).hom ≫ eqToHom (congrArg Y h) = eqToHom (congrArg X h) ≫ (e s').hom := by
  cases h
  simp

end Basics

section Complex

variable {R : Type} [CommRing R]

theorem XIsoOfEq_naturality {C D : HA.ComplexOf R} (f : C ⟶ D) {i j : ℤ} (h : i = j)
    (x : C.X i) :
    (f.f j).hom ((C.XIsoOfEq h).hom.hom x) = (D.XIsoOfEq h).hom.hom ((f.f i).hom x) := by
  cases h
  simp

theorem unshiftCast_shiftMap {C C' : HA.ComplexOf R} (f : C ⟶ C') (a b c : ℤ) (h : c = a + b) :
    AugmentedFlow.unshiftCast a b c h C ≫ AugmentedFlow.shiftMap f c =
      AugmentedFlow.shiftMap (AugmentedFlow.shiftMap f b) a ≫
        AugmentedFlow.unshiftCast a b c h C' := by
  refine HomologicalComplex.hom_ext _ _ ?_
  intro q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have hnat := XIsoOfEq_naturality f (show q - a - b = q - c by omega) x
  simpa [AugmentedFlow.unshiftCast, AugmentedFlow.shiftMap, HomologicalComplex.comp_f,
    ModuleCat.comp_apply] using hnat

theorem shiftTensor_natural' {C D C' D' : HA.ComplexOf R} (f : C ⟶ C') (g : D ⟶ D') (a b : ℤ) :
    HA.tensorMap (AugmentedFlow.shiftMap f a) (AugmentedFlow.shiftMap g b) ≫
        AugmentedFlow.shiftTensor a b C' D' =
      AugmentedFlow.shiftTensor a b C D ≫
        AugmentedFlow.shiftMap (HA.tensorMap f g) (a + b) :=
  ImplicitAtlas.Full.FA.AugmentedCoherence.ActProd.shiftTensor_natural f g a b

theorem shiftedProd_natural {C D E C' D' E' : HA.ComplexOf R}
    (a b c : ℤ) (hc : c = a + b + -1)
    (q : HA.tensorCx C D ⟶ AugmentedFlow.shiftCx (-1) E)
    (q' : HA.tensorCx C' D' ⟶ AugmentedFlow.shiftCx (-1) E')
    (f : C ⟶ C') (g : D ⟶ D') (h : E ⟶ E')
    (hq : q ≫ AugmentedFlow.shiftMap h (-1) = HA.tensorMap f g ≫ q') :
    ResolutionPinning.shiftedProd a b c hc q ≫ AugmentedFlow.shiftMap h c =
      HA.tensorMap (AugmentedFlow.shiftMap f a) (AugmentedFlow.shiftMap g b) ≫
        ResolutionPinning.shiftedProd a b c hc q' := by
  unfold ResolutionPinning.shiftedProd
  have h1 : AugmentedFlow.unshiftCast (a + b) (-1) c hc E ≫ AugmentedFlow.shiftMap h c =
      AugmentedFlow.shiftMap (AugmentedFlow.shiftMap h (-1)) (a + b) ≫
        AugmentedFlow.unshiftCast (a + b) (-1) c hc E' :=
    unshiftCast_shiftMap h (a + b) (-1) c hc
  rw [Category.assoc, Category.assoc, h1, ← Category.assoc (AugmentedFlow.shiftMap q (a + b)),
    ← AugmentedFlow.shiftMap_comp, hq, AugmentedFlow.shiftMap_comp, Category.assoc,
    ← Category.assoc (AugmentedFlow.shiftTensor a b C D),
    ← shiftTensor_natural' f g a b]
  simp only [Category.assoc]

theorem shiftedProd_natural_cast {C D E C' D' E' : HA.ComplexOf R}
    (a b c a' b' c' : ℤ) (ha : a' = a) (hb : b' = b) (hcc : c' = c)
    (hc : c = a + b + -1) (hc' : c' = a' + b' + -1)
    (q : HA.tensorCx C D ⟶ AugmentedFlow.shiftCx (-1) E)
    (q' : HA.tensorCx C' D' ⟶ AugmentedFlow.shiftCx (-1) E')
    (f : C ⟶ C') (g : D ⟶ D') (h : E ⟶ E')
    (hq : q ≫ AugmentedFlow.shiftMap h (-1) = HA.tensorMap f g ≫ q')
    (ea : AugmentedFlow.shiftCx a C' = AugmentedFlow.shiftCx a' C')
    (eb : AugmentedFlow.shiftCx b D' = AugmentedFlow.shiftCx b' D')
    (ec : AugmentedFlow.shiftCx c E' = AugmentedFlow.shiftCx c' E') :
    ResolutionPinning.shiftedProd a b c hc q ≫ AugmentedFlow.shiftMap h c ≫ eqToHom ec =
      HA.tensorMap (AugmentedFlow.shiftMap f a ≫ eqToHom ea)
          (AugmentedFlow.shiftMap g b ≫ eqToHom eb) ≫
        ResolutionPinning.shiftedProd a' b' c' hc' q' := by
  subst a'
  subst b'
  subst c'
  have hea : eqToHom ea = 𝟙 _ := eqToHom_self ea
  have heb : eqToHom eb = 𝟙 _ := eqToHom_self eb
  have hec : eqToHom ec = 𝟙 _ := eqToHom_self ec
  have hhc : hc' = hc := Subsingleton.elim _ _
  rw [hhc]
  simp only [hea, heb, hec, Category.comp_id, Category.id_comp]
  exact shiftedProd_natural a b c hc q q' f g h hq

theorem shiftedFace_natural {C E C' E' : HA.ComplexOf R}
    (a c : ℤ) (hc : c = a + -1)
    (q : C ⟶ AugmentedFlow.shiftCx (-1) E)
    (q' : C' ⟶ AugmentedFlow.shiftCx (-1) E')
    (f : C ⟶ C') (h : E ⟶ E')
    (hq : q ≫ AugmentedFlow.shiftMap h (-1) = f ≫ q') :
    ResolutionPinning.shiftedFace a c hc q ≫ AugmentedFlow.shiftMap h c =
      AugmentedFlow.shiftMap f a ≫ ResolutionPinning.shiftedFace a c hc q' := by
  unfold ResolutionPinning.shiftedFace
  have h1 : AugmentedFlow.unshiftCast a (-1) c hc E ≫ AugmentedFlow.shiftMap h c =
      AugmentedFlow.shiftMap (AugmentedFlow.shiftMap h (-1)) a ≫
        AugmentedFlow.unshiftCast a (-1) c hc E' :=
    unshiftCast_shiftMap h a (-1) c hc
  rw [Category.assoc, h1, ← Category.assoc (AugmentedFlow.shiftMap q a),
    ← AugmentedFlow.shiftMap_comp, hq, AugmentedFlow.shiftMap_comp, Category.assoc]

theorem shiftedFace_natural_cast {C E C' E' : HA.ComplexOf R}
    (a c a' c' : ℤ) (ha : a' = a) (hcc : c' = c)
    (hc : c = a + -1) (hc' : c' = a' + -1)
    (q : C ⟶ AugmentedFlow.shiftCx (-1) E)
    (q' : C' ⟶ AugmentedFlow.shiftCx (-1) E')
    (f : C ⟶ C') (h : E ⟶ E')
    (hq : q ≫ AugmentedFlow.shiftMap h (-1) = f ≫ q')
    (ea : AugmentedFlow.shiftCx a C' = AugmentedFlow.shiftCx a' C')
    (ec : AugmentedFlow.shiftCx c E' = AugmentedFlow.shiftCx c' E') :
    ResolutionPinning.shiftedFace a c hc q ≫ AugmentedFlow.shiftMap h c ≫ eqToHom ec =
      (AugmentedFlow.shiftMap f a ≫ eqToHom ea) ≫
        ResolutionPinning.shiftedFace a' c' hc' q' := by
  subst a'
  subst c'
  have hea : eqToHom ea = 𝟙 _ := eqToHom_self ea
  have hec : eqToHom ec = 𝟙 _ := eqToHom_self ec
  have hhc : hc' = hc := Subsingleton.elim _ _
  rw [hhc]
  simp only [hea, hec, Category.comp_id, Category.id_comp]
  exact shiftedFace_natural a c hc q q' f h hq

end Complex

section Pinned

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {R : Type} [CommRing R]

theorem pinned_prod_apply {W : FModule (SuperComplex R) P}
    {K : FlowTriple P → HA.ComplexOf R} {e : ∀ t, W.obj t ≅ K t}
    {T A B : FlowTriple P} {d : ProdDatum T A B}
    {μ : HA.tensorCx (K A) (K B) ⟶ K T}
    (h : ResolutionPinning.IsPinnedProd W e d μ)
    (i j n : ℤ) (hij : i + j = n) (x : (W.obj A).X i) (y : (W.obj B).X j) :
    ((W.toFModuleData.prodMap d).f n).hom (FreeResolution.tensorElem _ _ i j n hij x y) =
      ((e T).inv.f n).hom ((μ.f n).hom (HA.tensorIn (K A) (K B) n i j hij
        (((e A).hom.f i).hom x ⊗ₜ[R] ((e B).hom.f j).hom y))) := by
  have hh := h i j n hij x y
  have hcancel : ∀ w : (W.obj T).X n,
      ((e T).inv.f n).hom (((e T).hom.f n).hom w) = w := by
    intro w
    rw [← ModuleCat.comp_apply, ← HomologicalComplex.comp_f, Iso.hom_inv_id]
    simp
  calc ((W.toFModuleData.prodMap d).f n).hom (FreeResolution.tensorElem _ _ i j n hij x y)
      = ((e T).inv.f n).hom (((e T).hom.f n).hom
          (((W.toFModuleData.prodMap d).f n).hom (FreeResolution.tensorElem _ _ i j n hij x y))) :=
        (hcancel _).symm
    _ = ((e T).inv.f n).hom ((μ.f n).hom (HA.tensorIn (K A) (K B) n i j hij
          (((e A).hom.f i).hom x ⊗ₜ[R] ((e B).hom.f j).hom y))) := by rw [hh]

end Pinned

section Monoidal

variable {R : Type} [CommRing R]

local instance : (curriedTensor (ModuleCat.{0} R)).Additive := ⟨by
  intro X Y f g
  ext Z
  simp [MonoidalPreadditive.add_whiskerRight]⟩

local instance (X : ModuleCat.{0} R) :
    Limits.PreservesColimitsOfSize.{0, 0} ((curriedTensor (ModuleCat.{0} R)).obj X) :=
  have : Limits.PreservesColimitsOfSize.{0, 0} (tensorLeft X) := inferInstance
  ⟨fun {J} _ => Limits.preservesColimitsOfShape_of_natIso (J := J)
    (NatIso.ofComponents (fun Y => Iso.refl _) (by intros; simp [tensorLeft]) :
      tensorLeft X ≅ (curriedTensor (ModuleCat.{0} R)).obj X)⟩

theorem monoidal_tensor_hom_ext {X Y Z : SuperComplex R} (f g : X ⊗ Y ⟶ Z)
    (h : ∀ (n i j : ℤ) (hij : i + j = n) (x : X.X i) (y : Y.X j),
      (f.f n).hom (FreeResolution.tensorElem X Y i j n hij x y) =
        (g.f n).hom (FreeResolution.tensorElem X Y i j n hij x y)) : f = g := by
  refine HomologicalComplex.hom_ext _ _ ?_
  intro n
  refine HomologicalComplex.mapBifunctor.hom_ext (K₁ := SuperComplex.toLift X)
    (K₂ := SuperComplex.toLift Y) (F := curriedTensor (ModuleCat.{0} R))
    (c := ComplexShape.up (ULift.{0} ℤ)) (j := ULift.up n) (f := f.f n) (g := g.f n) ?_
  intro i₁ i₂ hij
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    have hij' : i₁.down + i₂.down = n := by
      have := congrArg ULift.down hij
      simpa using this
    have hval := h n i₁.down i₂.down hij' x y
    simpa [FreeResolution.tensorElem, HomologicalComplex.ιTensorObj] using hval
  | add a b ha hb => rw [map_add, map_add, ha, hb]

theorem tensorMap_apply_tensorIn {A A' B B' : HA.ComplexOf R} (f : A ⟶ A') (g : B ⟶ B')
    (n i j : ℤ) (hij : i + j = n) (x : A.X i) (y : B.X j) :
    ((HA.tensorMap f g).f n).hom (HA.tensorIn A B n i j hij (x ⊗ₜ[R] y)) =
      HA.tensorIn A' B' n i j hij (((f.f i).hom x) ⊗ₜ[R] ((g.f j).hom y)) := by
  simpa [HA.tensorMap] using HA.tensorMapAux_in f g n i j hij x y

end Monoidal

end ImplicitAtlas.Full.FA.AugmentedCoherence.Act
