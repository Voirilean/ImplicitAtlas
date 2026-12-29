import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.Natural.GrowSigned
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.Natural.Vertex
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.Natural.PartialCross
open CategoryTheory
open scoped TensorProduct DirectSum Classical
noncomputable section
namespace ImplicitAtlas.Full.FA.AugmentedCoherence.ProdNatural
open ImplicitAtlas.Full ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.VA.ExteriorDual ImplicitAtlas.Full.FA.CycleProduct
open ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.FA.AugmentedCoherence Enlarge FaceObs

set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 1000000
variable (R : Type) [CommRing R]
variable {R}
variable {Z : SemiBase.{0}} {P : Generators.{0,0} Z} {D : FlowCategoryDiagram Z P}
  {A : CornerAtlas D} [∀ t, Finite (A.index t)]
  (data : AugmentationData A R) {T X Y : FlowTriple P} (d : ProdDatum T X Y)
variable (pin : ProductInput data d) {a b : D.X.Strata X} {a' b' : D.X.Strata Y}
  (h : a ≤ b) (h' : a' ≤ b') {I J : Finset (cornerIndex D A.index X b)}
  {K L : Finset (cornerIndex D A.index Y b')} (e₁ : I ⊆ J) (e₂ : K ⊆ L)
  (m k n : ℤ) (hm : m+k=n)

theorem vertex_formula :
    ∃ g : crossPair (closedA data X h) (closedA data Y h') (pin.atlas h h') I J K L,
    Combines (A.atlas X b).atlas.lab (A.atlas Y b').atlas.lab (pin.atlas h h').lab g.obs ∧
    IsProductDeformMap _ _ _ (pin.exterior h h').chart g.obs I J K L g.f ∧
    ∀ (p q z : ℕ)
      (hp : (A.atlas X b).baseStrata.dim ⟨a,h⟩ + (rank (A.atlas X b).atlas.lab:ℤ)-p=m)
      (hq : (A.atlas Y b').baseStrata.dim ⟨a',h'⟩ + (rank (A.atlas Y b').atlas.lab:ℤ)-q=k)
      (hz : (A.atlas T (prodStratum D.X d b b')).baseStrata.dim
        ⟨prodStratum D.X d a a',prodStratum_mono D.X d h h'⟩ +
        (rank (A.atlas T (prodStratum D.X d b b')).atlas.lab:ℤ)-z=n)
      (ez : p+q+added (A.atlas T (prodStratum D.X d b b')).atlas.lab (prodIdx A.index d b b')=z)
      (x : (partialCx R (closedA data X h) I J).X m)
      (y : (partialCx R (closedA data Y h') K L).X k),
      pcv R (closedA data T (prodStratum_mono D.X d h h')) (joint data d pin h h' I K)
        (joint data d pin h h' J L) n z hz (vertex data d pin h h' e₁ e₂ m k n hm x y) =
        HA.shiftSign R (((A.atlas X b).baseStrata.dim ⟨a,h⟩ +
          (rank (A.atlas X b).atlas.lab:ℤ))*k +
          (rank (A.atlas X b).atlas.lab:ℤ)*(A.atlas Y b').baseStrata.dim ⟨a',h'⟩) •
          (assembled data d pin h h' e₁ e₂).mul R ez
            (g.mul R rfl (pcv R (closedA data X h) I J m p hp x)
              (pcv R (closedA data Y h') K L k q hq y))
            (seedTop R (A.atlas T (prodStratum D.X d b b')).atlas.lab
              (data.seedAt T (prodStratum D.X d b b')) (extra (prodIdx A.index d b b'))) := by
  have W := partial_formula R (A := closedA data X h) (B := closedA data Y h') (P := pin.atlas h h')
    (hA := data.units X b) (hB := data.units Y b') (hP := pin.units h h') (pin.exterior h h') I J K L
  let g := W.choose
  have hg := W.choose_spec
  refine ⟨g,hg.1,hg.2.1,?_⟩
  intro p q z hp hq hz ez x y
  have hd : rank (A.atlas X b).atlas.lab + rank (A.atlas Y b').atlas.lab =
      rank (pin.atlas h h').lab := g.dim
  have hn : (A.atlas X b).baseStrata.dim ⟨a,h⟩ + (A.atlas Y b').baseStrata.dim ⟨a',h'⟩ +
      (rank (pin.atlas h h').lab:ℤ)-(p+q:ℕ)=n := by omega
  exact grow_signed R (pin.ident h h') (data.seedAt T (prodStratum D.X d b b'))
    (productIndex I K) (productIndex J L) (productIndex_mono e₁ e₂) n (p+q) z hn hz ez
    (pp R (pin.exterior h h') I J K L m k n hm x y) _ _ (hg.2.2 m k n hm p q hp hq hn x y)
end ImplicitAtlas.Full.FA.AugmentedCoherence.ProdNatural
end
