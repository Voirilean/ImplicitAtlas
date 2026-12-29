import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.Natural.Comm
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
  (I J : Finset (cornerIndex D A.index t b)) (h : I ⊆ J)
  (m m' : ℤ) (em : m'=m+((a.codim:ℤ)-c.codim))

theorem step_zero : step data t i l r I J h m m' em 0 = 0 := by
  unfold step
  rw [enlMap_zero,map_zero]

theorem step_smul (s : R) (x : (partialCx R (closedA data t ((l.trans i).trans r)) I J).X m) :
    step data t i l r I J h m m' em (s • x) = s • step data t i l r I J h m m' em x := by
  unfold step enlMap
  rw [map_smul]
  rw [← TensorProduct.smul_tmul']
  rw [map_smul,map_smul,map_smul]
end

variable (pin : ProductInput data d) {a b : D.X.Strata X} {a' b' : D.X.Strata Y}
  (h : a ≤ b) (h' : a' ≤ b') {I J : Finset (cornerIndex D A.index X b)}
  {K L : Finset (cornerIndex D A.index Y b')} (e₁ : I ⊆ J) (e₂ : K ⊆ L)
  (m k n : ℤ) (hm : m+k=n)

def vertex (x : (partialCx R (closedA data X h) I J).X m)
    (y : (partialCx R (closedA data Y h') K L).X k) :
    (partialCx R (closedA data T (prodStratum_mono D.X d h h'))
      (joint data d pin h h' I K) (joint data d pin h h' J L)).X n :=
  enlMap R (pin.ident h h') (pin.cycle b b').val _ _ (productIndex_mono e₁ e₂) n
    (pp R (pin.exterior h h') I J K L m k n hm x y)

end ImplicitAtlas.Full.FA.AugmentedCoherence.ProdNatural
end
