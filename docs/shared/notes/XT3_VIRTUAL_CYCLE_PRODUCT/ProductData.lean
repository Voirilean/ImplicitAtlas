import ImplicitAtlas.Specs.Full.VA.AtlasProductCore
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Pairing

/-!
# Product data of `productAtlas` (excerpt for reference)

Excerpt of the single-file check (job 6019f5f1, PASSED, only propext / Classical.choice /
Quot.sound).  It needs the strengthened Spec (FIX_VA_EXTERIOR_PRODUCT_PINNING).  Adjust the
module imports to wherever the sibling drafts are copied.
-/

open CategoryTheory
open scoped TensorProduct

noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product

open ImplicitAtlas.Full ImplicitAtlas.Full.GA ImplicitAtlas.Full.VA

set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 1000000

variable {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  {ι κ : Type} [DecidableEq ι] [DecidableEq κ] [Fintype ι] [Fintype κ] {d e : ℤ}
  (A : GA.Atlas X ι d) (B : GA.Atlas Y κ e) (R : Type) [CommRing R]

theorem hP (hA : GA.UnitsAt A.lab R) (hB : GA.UnitsAt B.lab R) :
    GA.UnitsAt (productAtlas A B).lab R :=
  unitsAt_productLabels.2 ⟨hA, hB⟩

theorem prodIsProduct : IsProductCharts A B (productAtlas A B) (prodChart A B) where
  lab := rfl
  base := prodChart_base A B
  reg := prodChart_reg A B
  bd := prodChart_bd A B
  coord_left I J z a ha ha' := heq_of_eq (prodChart_coord_left A B I J z a ha ha')
  coord_right I J z b hb hb' := heq_of_eq (prodChart_coord_right A B I J z b hb hb')
  act I J g g₁ g₂ h₁ h₂ z := prodChart_act A B I J g g₁ g₂ h₁ h₂ z
  foot I J I' J' y x := prodChart_foot A B I J I' J' y x

theorem prodData : ProductAtlasData A B (productAtlas A B) :=
  ⟨rfl, productAtlas_boundary A B, prodChart A B, prodIsProduct A B⟩

theorem prodFormula :
    PartialProductFormula (R := R) A B (productAtlas A B) (prodChart A B)
      (partialProductMap A B R) := by
  intro I₁ J₁ I₂ J₂ K₁ K₂
  refine ⟨obsE A B, prodMapD A B I₁ J₁ I₂ J₂, prodMapD_mapsTo A B I₁ J₁ I₂ J₂ K₁ K₂,
    dimE_product A B, ⟨fun v a => heq_of_eq (obsE_inl A B v a _),
      fun v b => heq_of_eq (obsE_inr A B v b _)⟩, fun z => ⟨rfl, fun _ => rfl, fun _ => rfl,
      (prodChart A B J₁ J₂).apply_symm_apply _⟩, fun p q x y => ?_⟩
  exact partialProductMap_component A B R I₁ J₁ I₂ J₂ K₁ K₂ p q x y

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product
end
