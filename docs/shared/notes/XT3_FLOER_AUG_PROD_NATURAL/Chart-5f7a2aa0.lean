import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.Natural.Geometry
open CategoryTheory
open scoped TensorProduct DirectSum Classical
noncomputable section
namespace ImplicitAtlas.Full.FA.AugmentedCoherence.ProdNatural
open ImplicitAtlas.Full ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.VA.ExteriorDual ImplicitAtlas.Full.FA.CycleProduct
open ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.FA.AugmentedCoherence Enlarge FaceObs

set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 1000000
variable (R : Type) [CommRing R]
variable {R}
variable {Z : SemiBase.{0}} {P : Generators.{0,0} Z} {D : FlowCategoryDiagram Z P}
  {A : CornerAtlas D} [∀ t, Finite (A.index t)]
  (data : AugmentationData A R) {T X Y : FlowTriple P} (d : ProdDatum T X Y)

section
variable (t : FlowTriple P) {a b c e : D.X.Strata t}
  (i : c ≤ e) (l : a ≤ c) (r : e ≤ b)

theorem step_chart (I J : Finset (cornerIndex D A.index t b)) (h : I ⊆ J)
    (x : (atPair data t ((l.trans i).trans r) I J).X)
    (z : GA.E (A.atlas t e).atlas.lab (extra (restrIdx A.index r)))
    (hx : (A.atlas t b).chartLevel J x.val.2.2.val ≤ ⟨e,r⟩) :
    HEq ((stepPair data t i l r I J h).f (x,z)).val.2.2.val
      (data.ident.restr t e b r J ⟨x.val.2.2.val,hx⟩) :=
  spaceCast_heq' _ _ _
end

variable (pin : ProductInput data d) {a b : D.X.Strata X} {a' b' : D.X.Strata Y}
  (h : a ≤ b) (h' : a' ≤ b')

abbrev assembled {I J : Finset (cornerIndex D A.index X b)}
    {K L : Finset (cornerIndex D A.index Y b')} (e : I ⊆ J) (e' : K ⊆ L) :=
  grow (pin.ident h h') (productIndex I K) (productIndex J L) (productIndex_mono e e')

theorem assembled_chart {I J : Finset (cornerIndex D A.index X b)}
    {K L : Finset (cornerIndex D A.index Y b')} (e : I ⊆ J) (e' : K ⊆ L)
    (g : crossPair (closedA data X h) (closedA data Y h') (pin.atlas h h') I J K L)
    (hg : IsProductDeformMap _ _ _ (pin.exterior h h').chart g.obs I J K L g.f)
    (x : (atPair data X h I J).X) (y : (atPair data Y h' K L).X)
    (z : GA.E (A.atlas T (prodStratum D.X d b b')).atlas.lab (extra (prodIdx A.index d b b'))) :
    HEq ((assembled data d pin h h' e e').f (g.f (x,y),z)).val.2.2.val
      (data.ident.prod d b b' J L (x.val.2.2.val,y.val.2.2.val)) := by
  have k := pin.ident_chart h h' J L _ ((pin.ident h h').mem_intervalEmb (productIndex J L))
    (g.f (x,y)).val.2.2
  rw [(hg (x,y)).2.2.2] at k
  refine (spaceCast_heq' _ _ _).trans ?_
  exact k

theorem prod_congr {I I' : Finset (cornerIndex D A.index X b)}
    {K K' : Finset (cornerIndex D A.index Y b')} (hI : I = I') (hK : K = K')
    {x : (A.atlas X b).atlas.charts.space I} {x' : (A.atlas X b).atlas.charts.space I'}
    {y : (A.atlas Y b').atlas.charts.space K} {y' : (A.atlas Y b').atlas.charts.space K'}
    (hx : HEq x x') (hy : HEq y y') :
    HEq (data.ident.prod d b b' I K (x,y)) (data.ident.prod d b b' I' K' (x',y')) := by
  subst I' K'
  cases eq_of_heq hx
  cases eq_of_heq hy
  rfl
end ImplicitAtlas.Full.FA.AugmentedCoherence.ProdNatural
end
