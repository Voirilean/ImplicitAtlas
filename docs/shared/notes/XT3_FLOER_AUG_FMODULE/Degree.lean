import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.FModule.DegreeTriple
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.FModule.VPost
noncomputable section

open CategoryTheory MonoidalCategory
namespace ImplicitAtlas.Full.FA.AugmentedCoherence.FM
open AugmentedFlow ResolutionPinning

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {D : FlowCategoryDiagram Z P}
  {A : CornerAtlas D} [∀ t, Finite (A.index t)] {R : Type} [CommRing R]
  {data : AugmentationData A R}
open ResolutionPullback.Atlas FaceObs ActObs ProdNatural VA
open scoped Classical
set_option maxHeartbeats 675000
set_option synthInstance.maxHeartbeats 500000


open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Associator

variable (coh : ∀ t, Coherent data t) (oc : ∀ t, ObsCoherent data t)
    (pc : ∀ t, PushCoherent data t)
    (faces : ∀ {T X : FlowTriple P} (d : FaceDatum T X), FaceData data coh oc pc d)
    (prods : ∀ {T U V : FlowTriple P} (d : ProdDatum T U V), ProdData data coh oc pc d)



open Degree

section
variable {T X Y : FlowTriple P}

abbrev layer (data : AugmentationData A R) (T : FlowTriple P) {x y : D.X.Strata T} (h : x ≤ y) :
    Frame R := ⟨relV data T h, -T.vdim, (x.codim : ℤ)⟩

theorem sameLayer {x y x' y' : D.X.Strata T} {h : x ≤ y} {k : x' ≤ y'}
    (ex : x=x') (ey : y=y') : layer data T h = layer data T k := by
  subst x' y'; rfl

def prodCore (d : ProdDatum T X Y) (pin : ProductInput data d)
    {s u : D.X.Strata X} {s' u' : D.X.Strata Y} (h : s ≤ u) (h' : s' ≤ u') :
    HA.tensorCx (relV data X h) (relV data Y h') ⟶ relV data T (prodStratum_mono D.X d h h') :=
  prodComponent (closedA data X h) (closedA data Y h') (pin.atlas h h')
    (data.units X u) (data.units Y u') (pin.units h h') (pin.exterior h h')
    (closedA data T (prodStratum_mono D.X d h h')) (data.units T (prodStratum D.X d u u'))
    (Set.range (prodIdx A.index d u u')) (pin.valid h h')
    (fun a => data.units T (prodStratum D.X d u u') a.val) (pin.ident h h')
    (pin.cycle u u').val (pin.cycle u u').closed

theorem facDegree (e : FaceDatum T X) {x y : D.X.Strata X} (h : x ≤ y) :
    Degree.F (X := layer data X h) (Y := layer data T (faceStratum_mono D.X e h))
      (faceVirtual data e h) (fac (data:=data) e h) := by
  refine ⟨?_, ?_⟩
  · change -X.vdim + (x.codim:ℤ) = -T.vdim + ((faceStratum D.X e x).codim:ℤ)
    rw [vdim_face e,codim_faceStratum]; push_cast; ring
  · exact shiftCore (faceVirtual data e h) (-X.vdim) (x.codim:ℤ) (-T.vdim)
      ((faceStratum D.X e x).codim:ℤ) (by rw [vdim_face e]; ring)
      (by rw [codim_faceStratum]; push_cast; ring)

theorem pairedAt {K L M : HA.ComplexOf R}
    (a b c u v w : ℤ) (ha : c = a + b + -1) (hb : u + v = -1 + w)
    (f g : HA.tensorCx K L ⟶ M) (r : ℤ) (h : g = r • f)
    (hr : r = (((-a)*v).negOnePow : ℤ)) :
    Pairs (X := ⟨K,a,u⟩) (Y := ⟨L,b,v⟩) (Z' := ⟨M,c,w⟩) f
      (shiftedProd a b c ha
        (shiftTensor u v K L ≫ shiftMap g (u+v) ≫ shiftCast (-1) w (u+v) hb M)) := by
  subst g r
  exact paired (X := ⟨K,a,u⟩) (Y := ⟨L,b,v⟩) (Z' := ⟨M,c,w⟩) f ha hb

theorem signCore (d : ProdDatum T X Y) (pin : ProductInput data d)
    {s u : D.X.Strata X} {s' u' : D.X.Strata Y} (h : s ≤ u) (h' : s' ≤ u') :
    prodVirtual pin h h' = (prodSignValue X.vdim s'.codim : ℤ) • prodCore d pin h h' := by
  unfold prodVirtual ProductInput.sign prodCore
  refine congrArg (((prodSignValue X.vdim s'.codim : ℤˣ) : ℤ) • ·) ?_
  convert rfl

theorem prdDegree (d : ProdDatum T X Y) (pin : ProductInput data d)
    {s u : D.X.Strata X} {s' u' : D.X.Strata Y} (h : s ≤ u) (h' : s' ≤ u') :
    Pairs (X:=layer data X h) (Y:=layer data Y h')
      (Z':=layer data T (prodStratum_mono D.X d h h'))
      (prodCore d pin h h') (prd d pin h h') := by
  have H := pairedAt (K:=relV data X h) (L:=relV data Y h')
    (M:=relV data T (prodStratum_mono D.X d h h'))
    (-X.vdim) (-Y.vdim) (-T.vdim) (s.codim:ℤ) (s'.codim:ℤ)
    ((prodStratum D.X d s s').codim:ℤ)
    (by rw [vdim_prod d]; ring) (by rw [codim_prodStratum]; push_cast; ring)
    (prodCore d pin h h') (prodVirtual pin h h') (prodSignValue X.vdim s'.codim : ℤ)
    (signCore d pin h h')
    (by rewrite [neg_neg]; rfl)
  dsimp only [layer,prd,prodComp,relTerm,Frame.p]
  exact H
end

def Raw (data : AugmentationData A R)
    (p : ∀ {T X Y : FlowTriple P} (d : ProdDatum T X Y), ProductInput data d) : Prop :=
  (∀ {T T₁ T₂ A₁ B C : FlowTriple P} (d₁ : ProdDatum T₁ A₁ B)
  (d₂ : ProdDatum T T₁ C) (d₃ : ProdDatum T₂ B C) (d₄ : ProdDatum T A₁ T₂)
    {x x' : D.X.Strata A₁} {y y' : D.X.Strata B} {z z' : D.X.Strata C}
      (u : x ≤ x') (v : y ≤ y') (w : z ≤ z'),
      HEq ((assocIso (relV data A₁ u) (relV data B v) (relV data C w)).inv ≫
        HA.tensorMap (prodCore d₁ (p d₁) u v) (𝟙 _) ≫
          prodCore d₂ (p d₂) (prodStratum_mono D.X d₁ u v) w)
        (HA.tensorMap (𝟙 _) (prodCore d₃ (p d₃) v w) ≫
          prodCore d₄ (p d₄) u (prodStratum_mono D.X d₃ v w))) ∧
  (∀ {T X Y V : FlowTriple P} (a : FaceDatum T X) (b : FaceDatum T Y)
  (c : FaceDatum X V) (d : FaceDatum Y V) (_ : a.k.val < b.k.val)
  (_ : c.k.val = b.k.val - 1) (_ : d.k.val = a.k.val)
    {s t : D.X.Strata V} (h : s ≤ t),
      HEq (faceVirtual data c h ≫ faceVirtual data a (faceStratum_mono D.X c h))
        (faceVirtual data d h ≫ faceVirtual data b (faceStratum_mono D.X d h))) ∧
  (∀ {T X Y X' T' : FlowTriple P}
  (d : ProdDatum T X Y) (e : FaceDatum X X') (d' : ProdDatum T' X' Y) (e' : FaceDatum T T')
  (_ : e'.k.val = e.k.val) (_ : d'.k.val + 1 = d.k.val)
    {x x' : D.X.Strata X'} {y y' : D.X.Strata Y} (h : x ≤ x') (k : y ≤ y'),
      HEq (prodCore d' (p d') h k ≫ faceVirtual data e' (prodStratum_mono D.X d' h k))
        (HA.tensorMap (faceVirtual data e h) (𝟙 _) ≫
          prodCore d (p d) (faceStratum_mono D.X e h) k)) ∧
  (∀ {T X Y Y' T' : FlowTriple P}
  (d : ProdDatum T X Y) (e : FaceDatum Y Y') (d' : ProdDatum T' X Y') (e' : FaceDatum T T')
  (_ : d'.k.val = d.k.val) (_ : e'.k.val = d.k.val + e.k.val)
    {x x' : D.X.Strata X} {y y' : D.X.Strata Y'} (h : x ≤ x') (k : y ≤ y'),
      HEq (prodCore d' (p d') h k ≫ faceVirtual data e' (prodStratum_mono D.X d' h k))
        (HA.tensorMap (𝟙 _) (faceVirtual data e k) ≫
          prodCore d (p d) h (faceStratum_mono D.X e k)))

end ImplicitAtlas.Full.FA.AugmentedCoherence.FM
end
