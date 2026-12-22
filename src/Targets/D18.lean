import ImplicitAtlas.Specs.DeformationMaps

open CategoryTheory
noncomputable section
namespace ImplicitAtlas


variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : Atlas X ι d)
  {I J I' J' I'' J'' : Finset ι}

theorem verify_d18_deformationMap_vec (h : I ⊆ I') (g : I' ⊆ J') (k : J' ⊆ J) (p : ↥(deformation A I J)) :
    (deformationMap A h g k p).val.1 = p.val.1 := deformationMap_vec A h g k p

theorem verify_d18_deformationMap_time (h : I ⊆ I') (g : I' ⊆ J') (k : J' ⊆ J) (p : ↥(deformation A I J)) :
    (deformationMap A h g k p).val.2.1 = p.val.2.1 := deformationMap_time A h g k p

theorem verify_d18_deformationMap_foot (h : I ⊆ I') (g : I' ⊆ J') (k : J' ⊆ J) (p : ↥(deformation A I J)) :
    Foot A.charts A.transitions J' J p.val.2.2 (deformationMap A h g k p).val.2.2 := deformationMap_foot A h g k p

theorem verify_d18_deformationMap_support (h : I ⊆ I') (g : I' ⊆ J') (k : J' ⊆ J) (K : KSet X) (p : ↥(deformation A I J)) :
    deformationMap A h g k p ∈ deformationSupport A I' J' K ↔
      p ∈ deformationSupport A I J K := deformationMap_support A h g k K p

theorem verify_d18_deformationMap_id (g : I ⊆ J) :
    deformationMap A (show I ⊆ I from Finset.Subset.refl _) g (show J ⊆ J from Finset.Subset.refl _) =
      ContinuousMap.id _ := deformationMap_id A g

theorem verify_d18_deformationMap_comp (h : I ⊆ I') (g : I' ⊆ J') (k : J' ⊆ J)
    (h' : I' ⊆ I'') (g' : I'' ⊆ J'') (k' : J'' ⊆ J') :
    (deformationMap A h' g' k').comp (deformationMap A h g k) =
      deformationMap A (h.trans h') g' (k'.trans k) := deformationMap_comp A h g k h' g' k'


end ImplicitAtlas
end
