import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.Input.Main
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.Natural.Step
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.Natural.Obs
open CategoryTheory
open scoped TensorProduct DirectSum Classical
noncomputable section
namespace ImplicitAtlas.Full.FA.AugmentedCoherence.ProdNatural
open ImplicitAtlas.Full ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.VA.ExteriorDual ImplicitAtlas.Full.FA.CycleProduct
open ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.FA.AugmentedCoherence Enlarge FaceObs

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000
variable (R : Type) [CommRing R]
variable {R}
variable {Z : SemiBase.{0}} {P : Generators.{0,0} Z} {D : FlowCategoryDiagram Z P}
  {A : CornerAtlas D} [∀ t, Finite (A.index t)]
  (data : AugmentationData A R) {T X Y : FlowTriple P} (d : ProdDatum T X Y)

variable (pin : ProductInput data d)
  {a b : D.X.Strata X} {a' b' : D.X.Strata Y} (h : a ≤ b) (h' : a' ≤ b')

abbrev joint (I : Finset (cornerIndex D A.index X b)) (K : Finset (cornerIndex D A.index Y b')) :=
  enlI (pin.ident h h') (productIndex I K)

theorem joint_image (I : Finset (cornerIndex D A.index X b))
    (K : Finset (cornerIndex D A.index Y b')) :
    joint data d pin h h' I K = (I.disjSum K).image (prodIdx A.index d b b') := by
  ext x
  rw [GA.mem_upSet, Finset.mem_image, ProdInput.disjSum_eq_productIndex]
  constructor
  · rintro ⟨hx, hm⟩
    obtain ⟨c, hc1, hc2⟩ := Finset.mem_map.1 hm
    refine ⟨c, hc1, ?_⟩
    rw [← pin.ident_idx h h' c]
    exact congrArg Subtype.val hc2
  · rintro ⟨c, hc1, rfl⟩
    exact ⟨⟨c, rfl⟩, Finset.mem_map.2 ⟨c, hc1, Subtype.ext (pin.ident_idx h h' c)⟩⟩

theorem joint_comm {c e : D.X.Strata X} {c' e' : D.X.Strata Y}
    (i : c ≤ e) (l : a ≤ c) (r : e ≤ b) (i' : c' ≤ e') (l' : a' ≤ c') (r' : e' ≤ b')
    (I : Finset (cornerIndex D A.index X b)) (K : Finset (cornerIndex D A.index Y b')) :
    joint data d pin i i' (down data X (l.trans i) r I) (down data Y (l'.trans i') r' K) =
      down data T (prodStratum_mono D.X d (l.trans i) (l'.trans i'))
        (prodStratum_mono D.X d r r') (joint data d pin h h' I K) := by
  unfold down
  rw [joint_image, joint_image, enlI_restr R data X, enlI_restr R data Y, enlI_restr R data T,
    ProdInput.disjSum_eq_productIndex,ProdInput.disjSum_eq_productIndex]
  exact index_square (idx_square (A := A) d r r') I K
end ImplicitAtlas.Full.FA.AugmentedCoherence.ProdNatural
end
