import ImplicitAtlas.Specs.DeformationMaps
import ImplicitAtlas.Specs.HomotopyDiagram
import ImplicitAtlas.Specs.PartialVirtual

/-!
# The homotopy diagram of partial virtual cochains

Pardon, arXiv:1309.2370, Definition 4.2.5, equation (4.2.4) and the compatible maps
(4.2.8) (p. 36), Definition 4.2.6, and Definition A.7.1 (p. 128), for one fixed finite atlas
without boundary and with trivial covering groups.

For `I ⊆ I' ⊆ J' ⊆ J` the structure map `deformationMap` (D18) of the deformation spaces
pulls the support over a compact set `K` back to the support over `K`
(`deformationMap_support`).  It is therefore a map of pairs
`(X_{I,J}, X_{I,J} ∖ supp K) → (X_{I',J'}, X_{I',J'} ∖ supp K)`.  Applying `relativeMap` and
the regrading `chainRegrade` of D12 gives the chain map `partialTransition` between the partial
virtual cochains `(partialVirtual A I J).obj K` of D16.  With trivial covering groups the
normalisation factor of the group coinvariants is `1`, and the orientation coefficients are the
constant rational coefficients, so no scalar appears in the map.

## What is proved

* `partialTransition_res`: the maps commute with the restriction maps of the presheaves
  from `K` to a smaller compact set `L`.  Both composites are induced by the same map
  `deformationMap` of pairs, by `relativeMap_comp`.
* `partialTransition_id`: for `I' = I` and `J' = J` the map is the identity
  (`deformationMap_id`, `relativeMap_id`).
* `partialTransition_comp`: composition of the maps for nested intervals
  (`deformationMap_comp`, `relativeMap_comp`).
* `virtualDiagram A K : HomDiagram (Finset ι)`, the diagram over the finite poset of
  finite subsets of the index set ordered by inclusion, with `obj I J = (partialVirtual A I J).obj K`
  and `map` equal to `partialTransition`.  For `I ⊄ J` the objects are zero; no condition is
  imposed on the maps, since the intervals `I ≤ J` of the poset are the only ones used.

## What is not asserted

No map is claimed to be a quasi-isomorphism, and no descent, purity or comparison statement
is made.  The homotopy colimit over the diagram (Definition 4.2.6, A.7.2) is a later task.
-/

open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace ImplicitAtlas

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : Atlas X ι d)
  {I J I' J' I'' J'' : Finset ι}

/-- The structure map of the partial virtual cochains over `K`, for `I ⊆ I' ⊆ J' ⊆ J`:
the regrading of the map on relative chains induced by the structure map of the deformation
spaces.  The support over `K` is the preimage of the support over `K`, so it is a map of pairs
(Pardon, (4.2.8); trivial covering groups, the normalisation factor is `1`). -/
def partialTransition (h : I ⊆ I') (g : I' ⊆ J') (k : J' ⊆ J) (K : KSet X) :
    (partialVirtual A I J).obj K ⟶ (partialVirtual A I' J').obj K :=
  (chainRegrade (d + ∑ a : ι, (A.charts.dim a : ℤ))).map
    (relativeMap (deformationSupport A I J K)ᶜ (deformationSupport A I' J' K)ᶜ
      (deformationMap A h g k)
      (fun p hp hy => hp ((deformationMap_support A h g k K p).mp hy)))

/-- The structure maps commute with the restriction maps of the presheaves. -/
theorem partialTransition_res (h : I ⊆ I') (g : I' ⊆ J') (k : J' ⊆ J) (K L : KSet X)
    (u : L.1 ⊆ K.1) :
    partialTransition A h g k K ≫ (partialVirtual A I' J').res K L u =
      (partialVirtual A I J).res K L u ≫ partialTransition A h g k L := by
  unfold partialTransition
  dsimp only [partialVirtual]
  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
    relativeMap_comp, relativeMap_comp]
  congr 1

/-- The structure map for `I' = I` and `J' = J` is the identity. -/
theorem partialTransition_id (g : I ⊆ J) (K : KSet X) :
    partialTransition A (Finset.Subset.refl I) g (Finset.Subset.refl J) K =
      𝟙 ((partialVirtual A I J).obj K) := by
  unfold partialTransition
  have e : relativeMap (deformationSupport A I J K)ᶜ (deformationSupport A I J K)ᶜ
      (deformationMap A (Finset.Subset.refl I) g (Finset.Subset.refl J))
      (fun p hp hy => hp ((deformationMap_support A (Finset.Subset.refl I) g
        (Finset.Subset.refl J) K p).mp hy)) =
      𝟙 (relativeChains (deformationSupport A I J K)ᶜ) :=
    (relativeMap_congr _ _ (deformationMap_id A g) _ (fun _ hp => hp)).trans
      (relativeMap_id _ _)
  rw [e]
  exact CategoryTheory.Functor.map_id _ _

/-- The structure maps compose. -/
theorem partialTransition_comp (h : I ⊆ I') (g : I' ⊆ J') (k : J' ⊆ J)
    (h' : I' ⊆ I'') (g' : I'' ⊆ J'') (k' : J'' ⊆ J') (K : KSet X) :
    partialTransition A h g k K ≫ partialTransition A h' g' k' K =
      partialTransition A (h.trans h') g' (k'.trans k) K := by
  unfold partialTransition
  rw [← CategoryTheory.Functor.map_comp, relativeMap_comp]
  congr 1
  exact relativeMap_congr _ _ (deformationMap_comp A h g k h' g' k') _ _

/-- The homotopy diagram of partial virtual cochains over the finite poset of finite subsets
of the index set (Pardon, Def. 4.2.6 and A.7.1): the object at the interval `[I, J]` is the
partial virtual cochains over `K`, and the maps are the structure maps. -/
def virtualDiagram (K : KSet X) : HomDiagram (Finset ι) where
  obj I J _ := (partialVirtual A I J).obj K
  map _ i l r := partialTransition A l i r K
  map_id h := partialTransition_id A h K
  map_comp _ i j l r l' r' := partialTransition_comp A l i r l' j r' K

end ImplicitAtlas
end
