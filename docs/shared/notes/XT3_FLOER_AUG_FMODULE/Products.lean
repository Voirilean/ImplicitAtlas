import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.Natural.Degrees
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.FModule.Crossing
noncomputable section

open CategoryTheory MonoidalCategory
namespace ImplicitAtlas.Full.FA.AugmentedCoherence.FM
open AugmentedFlow ResolutionPinning

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {D : FlowCategoryDiagram Z P}
  {A : CornerAtlas D} [∀ t, Finite (A.index t)] {R : Type} [CommRing R]
  {data : AugmentationData A R}
open ResolutionPullback.Atlas FaceObs ActObs ProdNatural VA
open scoped Classical
set_option maxHeartbeats 1550000
set_option maxRecDepth 8000
set_option synthInstance.maxHeartbeats 500000


open scoped TensorProduct DirectSum
open HA VA.ExteriorDual CycleProduct Enlarge
open ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Reindex (comapHom)
variable {T X Y : FlowTriple P}

open Degree
namespace Cell
variable {U V₀ W T' : FlowTriple P}

variable (d : ProdDatum T X Y) (pin : ProductInput data d)
  (x : Cell data X) (y : Cell data Y)

abbrev rawPair := (partial_formula R (pin.exterior x.B.h y.B.h) x.I x.J y.I y.J).choose

def product : Crossing x y (Cell.p d pin x y) where
  i := prodIdx A.index d x.B.t y.B.t
  Q := (pin.atlas x.B.h y.B.h).lab
  space := baseOf (pin.atlas x.B.h y.B.h) (productIndex x.I y.I) (productIndex x.J y.J)
  g := rawPair d pin x y
  a := assembled data d pin x.B.h y.B.h x.le y.le

theorem product_chart (a : x.pair.X) (b : y.pair.X) (e : (product d pin x y).params) :
    HEq ((product d pin x y).apply a b e).val.2.2.val
      (data.ident.prod d x.B.t y.B.t x.J y.J (a.val.2.2.val,b.val.2.2.val)) :=
  assembled_chart data d pin x.B.h y.B.h x.le y.le (rawPair d pin x y)
    (partial_formula R (pin.exterior x.B.h y.B.h) x.I x.J y.I y.J).choose_spec.2.1 a b e

theorem realizes : (product d pin x y).Realizes (Cell.pm d pin x y) := by
  let g := rawPair d pin x y
  have hg := (partial_formula R (pin.exterior x.B.h y.B.h) x.I x.J y.I y.J).choose_spec
  have fg : IsProductDeformMap _ _ _ (pin.exterior x.B.h y.B.h).chart g.obs
      x.I x.J y.I y.J g.f := hg.2.1
  let φ := pin.ident x.B.h y.B.h
  have e := productIndex_mono x.le y.le
  refine ⟨(dim_product d A x.B.h y.B.h).symm, leftSeeds data d x.B.t y.B.t,
    rightSeeds data d x.B.t y.B.t, (data.ident.prod_isRestrictionOfProd d _ _).1,
    hg.1,grow_extends φ (pin.ident_idx _ _) (pin.ident_obs _ _) _ _ e,?_,?_,?_⟩
  · intro a b z
    change enlΦ φ ((g.f (a,b)).val.1,z) = enlΦ φ (g.obs (a.val.1,b.val.1),z)
    rw [(fg (a,b)).1]
  · intro a b z
    have h : (g.f (a,b)).val.2.1 = Sum.elim a.val.2.1 b.val.2.1 := by
      funext i
      rcases i with i|i
      · exact (fg (a,b)).2.1 i
      · exact (fg (a,b)).2.2.1 i
    rw [← h]
    exact ⟨grow_time φ (pin.ident_idx _ _) _ _ e (g.f (a,b)) z,
      grow_zero φ _ _ e (g.f (a,b)) z⟩
  · intro m k n hm p q l hp hq hl ez a b
    unfold Degree.atMul
    rw [Cell.pm_apply]
    have hd : rank x.B.lab + rank y.B.lab = rank (pin.atlas x.B.h y.B.h).lab := g.dim
    have hn : x.B.dim+y.B.dim+(rank (pin.atlas x.B.h y.B.h).lab:ℤ)-(p+q:ℕ)=n := by
      unfold wt at hp hq
      omega
    have qv := grow_signed R (pin.ident x.B.h y.B.h)
      (data.seedAt T (prodStratum D.X d x.B.t y.B.t)) (productIndex x.I y.I) (productIndex x.J y.J)
      (productIndex_mono x.le y.le) n (p+q) l hn hl ez
      (pp R (pin.exterior x.B.h y.B.h) x.I x.J y.I y.J m k n hm a b) _ _
      (hg.2.2 m k n hm p q hp hq hn a b)
    exact qv

end Cell
end ImplicitAtlas.Full.FA.AugmentedCoherence.FM
end
