import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.FModule.DegreeTriple
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.FModule.VApp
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



open Degree

section
variable {T X Y : FlowTriple P}

def layer (data : AugmentationData A R) (T : FlowTriple P) {x y : D.X.Strata T} (h : x ≤ y) :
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

theorem prdDegree (d : ProdDatum T X Y) (pin : ProductInput data d)
    {s u : D.X.Strata X} {s' u' : D.X.Strata Y} (h : s ≤ u) (h' : s' ≤ u') :
    Pairs (X:=layer data X h) (Y:=layer data Y h')
      (Z':=layer data T (prodStratum_mono D.X d h h'))
      (prodCore d pin h h') (prd d pin h h') := by
  have hp := paired (X:=layer data X h) (Y:=layer data Y h')
    (Z':=layer data T (prodStratum_mono D.X d h h')) (prodCore d pin h h')
    (by simp only [layer, vdim_prod d]; ring) (by simp only [layer,codim_prodStratum]; push_cast; ring)
  simp only [layer, neg_neg] at hp
  exact hp
end
end ImplicitAtlas.Full.FA.AugmentedCoherence.FM
end
