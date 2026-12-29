import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.FModule.VNorm
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.FModule.ObsLaws

noncomputable section

open CategoryTheory MonoidalCategory
namespace ImplicitAtlas.Full.FA.AugmentedCoherence.FM
open AugmentedFlow ResolutionPinning

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {D : FlowCategoryDiagram Z P}
  {A : CornerAtlas D} [∀ t, Finite (A.index t)] {R : Type} [CommRing R]
  {data : AugmentationData A R}
open ResolutionPullback.Atlas FaceObs ActObs ProdNatural VA
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 500000


open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Associator

variable (coh : ∀ t, Coherent data t) (oc : ∀ t, ObsCoherent data t)
    (pc : ∀ t, PushCoherent data t)
    (faces : ∀ {T X : FlowTriple P} (d : FaceDatum T X), FaceData data coh oc pc d)
    (prods : ∀ {T U V : FlowTriple P} (d : ProdDatum T U V), ProdData data coh oc pc d)



open ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Reindex
  (comapHom reindexTotal_natural)

section
variable {T X Y : FlowTriple P}

def rf (e : FaceDatum T X) :
    HA.DiagramHom (rd coh X)
      (comapDiagram (faceStratum D.X e) (faceStratum_strictMono e) (rd coh T)) :=
  (bf coh oc pc faces e).comp (comapHom _ (faceStratum_strictMono e) (bdApp coh T))

def rp (d : ProdDatum T X Y) :
    HA.DiagramHom ((rd coh X).tensor (rd coh Y))
      (comapDiagram (fun z : D.X.Strata X × D.X.Strata Y => prodStratum D.X d z.1 z.2)
        (prodStratum_strictMono d) (rd coh T)) :=
  (bp coh oc pc prods d).comp (comapHom _ (prodStratum_strictMono d) (bdApp coh T))

theorem postTotal {I J : Type} [PartialOrder I] [PartialOrder J] [Fintype I] [Fintype J]
    {F : HA.Diagram R I} {U V : HA.Diagram R J} (φ : I → J) (hφ : StrictMono φ)
    (a : HA.DiagramHom F (comapDiagram φ hφ U)) (b : HA.DiagramHom U V) :
    (HA.totalMap a ≫ reindexTotal φ hφ U) ≫ HA.totalMap b =
      HA.totalMap (a.comp (comapHom _ hφ b)) ≫ reindexTotal φ hφ V := by
  rw [Category.assoc, ← reindexTotal_natural, ← Category.assoc, ← HA.totalMap_comp]

theorem nf_nu (e : FaceDatum T X) :
    nf coh oc pc faces e ≫ nu coh T =
      HA.totalMap (rf coh oc pc faces e) ≫
        reindexTotal (faceStratum D.X e) (faceStratum_strictMono e) (rd coh T) :=
  postTotal _ (faceStratum_strictMono e) (bf coh oc pc faces e) (bdApp coh T)

def prodTotal (d : ProdDatum T X Y) : HA.tensorCx (rk coh X) (rk coh Y) ⟶ bk coh T :=
  HA.ezArrow (ezR coh X Y) ≫ HA.totalMap (bp coh oc pc prods d) ≫
    reindexTotal (fun z : D.X.Strata X × D.X.Strata Y => prodStratum D.X d z.1 z.2)
      (prodStratum_strictMono d) (bdg coh T)
def prodRel (d : ProdDatum T X Y) : HA.tensorCx (rk coh X) (rk coh Y) ⟶ rk coh T :=
  HA.ezArrow (ezR coh X Y) ≫ HA.totalMap (rp coh oc pc prods d) ≫
    reindexTotal (fun z : D.X.Strata X × D.X.Strata Y => prodStratum D.X d z.1 z.2)
      (prodStratum_strictMono d) (rd coh T)

theorem np_nu (d : ProdDatum T X Y) :
    np coh oc pc prods d ≫ nu coh T =
      compareTensor (rk coh X) (rk coh Y) ≫ prodRel coh oc pc prods d := by
  unfold np nu prodRel
  rw [Category.assoc, Category.assoc]
  exact congrArg (compareTensor (rk coh X) (rk coh Y) ≫ ·)
    (congrArg (HA.ezArrow (ezR coh X Y) ≫ ·)
      (postTotal _ (prodStratum_strictMono d) (bp coh oc pc prods d) (bdApp coh T)))

theorem cancelBd {B : HA.ComplexOf R}
    {x y x' y' : D.X.Strata T} {h : x ≤ y} {h' : x' ≤ y'} (ex : x = x') (ey : y = y')
    (h₀ : ¬ IsTopPair x y) (f : B ⟶ (bdg coh T).obj x y h) (g : B ⟶ (bdg coh T).obj x' y' h')
    (he : HEq (f ≫ (bdApp coh T).app x y h) (g ≫ (bdApp coh T).app x' y' h')) :
    HEq f g := by
  subst x' y'
  have H := eq_of_heq he
  change f ≫ shiftMap (bdArrowApp data T h) (-T.vdim) =
    g ≫ shiftMap (bdArrowApp data T h) (-T.vdim) at H
  rw [bdArrowApp, dif_neg h₀, shiftMap_eqToHom] at H
  exact heq_of_eq ((cancel_mono _).mp H)

abbrev fac (e : FaceDatum T X) {s t : D.X.Strata X} (h : s ≤ t) :=
  shiftedFace (-X.vdim) (-T.vdim) (by rw [vdim_face e]; ring) (faceComp data e h)

abbrev prd (d : ProdDatum T X Y) (pin : ProductInput data d) {s t : D.X.Strata X}
    {x y : D.X.Strata Y} (h : s ≤ t) (k : x ≤ y) :=
  shiftedProd (-X.vdim) (-Y.vdim) (-T.vdim) (by rw [vdim_prod d]; ring) (prodComp pin h k)

theorem postFace (e : FaceDatum T X) {s t : D.X.Strata X} (h : s ≤ t) :
    (bf coh oc pc faces e).app s t h ≫
      (bdApp coh T).app _ _ (faceStratum_mono D.X e h) = fac (data := data) e h := by
  change shiftedFace (-X.vdim) (-T.vdim) (by rw [vdim_face e]; ring)
      (faceComp data e h ≫ eqToHom (congrArg (shiftCx (-1))
        (bdTerm_of_not data T _ (not_isTopPair_face e s t)).symm)) ≫
        shiftMap (bdArrowApp data T (faceStratum_mono D.X e h)) (-T.vdim) = _
  unfold fac shiftedFace
  rw [Category.assoc, unshift_natural, bdArrowApp, dif_neg (not_isTopPair_face e s t),
    shiftMap_eqToHom, ← Category.assoc, ← shiftMap_comp, Category.assoc, eqToHom_trans,
    eqToHom_refl, Category.comp_id]


theorem postShiftProd {C E B B' : HA.ComplexOf R} (a b c : ℤ) (h : c=a+b + -1)
    (p : HA.tensorCx C E ⟶ shiftCx (-1) B) (e : B'=B) (u : B' ⟶ B) (hu : u=eqToHom e) :
    shiftedProd a b c h (p ≫ eqToHom (congrArg (shiftCx (-1)) e.symm)) ≫ shiftMap u c =
      shiftedProd a b c h p := by
  subst B' u
  simp only [eqToHom_refl, shiftMap_id, Category.comp_id]

theorem postProd (d : ProdDatum T X Y) (pin : ProductInput data d)
    {s t : D.X.Strata X} {x y : D.X.Strata Y} (h : s ≤ t) (k : x ≤ y) :
    shiftedProd (-X.vdim) (-Y.vdim) (-T.vdim) (by rw [vdim_prod d]; ring)
      (prodApp pin h k) ≫ shiftMap (bdArrowApp data T (prodStratum_mono D.X d h k))
        (-T.vdim) = prd d pin h k := by
  have hn := not_isTopPair_prod (D:=D) (d:=d) s t x y
  exact postShiftProd (-X.vdim) (-Y.vdim) (-T.vdim) (by rw [vdim_prod d]; ring)
    (prodComp pin h k)
    (bdTerm_of_not data T (prodStratum_mono D.X d h k) hn)
    (bdArrowApp data T (prodStratum_mono D.X d h k)) (dif_neg hn)
end
end ImplicitAtlas.Full.FA.AugmentedCoherence.FM
end
