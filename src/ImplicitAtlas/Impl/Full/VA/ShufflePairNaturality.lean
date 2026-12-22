import ImplicitAtlas.Specs.Full.HA.RelativeShuffle

/-! Pardon, Remark 4.2.2 and (4.2.1), (4.2.13).
The subdivision is indexed by the same paths before and after applying
a pair of continuous maps.  This comparison only uses the relative
quotients and is independent of the boundary convention. -/

open CategoryTheory AlgebraicTopology
noncomputable section
namespace ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.HA

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 1000000

variable (R : Type) [CommRing R]
variable {X X' : Type} [TopologicalSpace X] [TopologicalSpace X']

/-- Both constructions descend the same absolute map along the same cokernel. -/
theorem adjoin_pairMap_f (A : Set X) (A' : Set X') (f : C(X, X'))
    (hf : Set.MapsTo f A A') (p : ℕ) :
    ((pairMap R A A' f hf).f p).hom' = relativeChainMap R A A' f hf p := rfl

/-- A single simplex is pushed forward by postcomposition, with coefficient unchanged. -/
theorem adjoin_relativeChainMap_single (A : Set X) (A' : Set X') (f : C(X, X'))
    (hf : Set.MapsTo f A A') (p : ℕ) (σ : C(HA.stdSimplex p, X)) (a : R) :
    relativeChainMap R A A' f hf p
      (((singularPairProj R A).f p).hom' (Finsupp.single σ a)) =
    ((singularPairProj R A').f p).hom' (Finsupp.single (f.comp σ) a) := by
  have push : (((singularFunctor R).map (X := TopCat.of X) (Y := TopCat.of X') f).f p).hom'
      (Finsupp.single σ a) = Finsupp.single (f.comp σ) a := by
    unfold singularFunctor
    change Finsupp.lmapDomain R R _ (Finsupp.single σ a) = _
    rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    rfl
  rw [← adjoin_pairMap_f, ← push]
  exact congrArg (fun t : (singularFunctor R).obj (TopCat.of X) ⟶ singularPair R A' =>
    (t.f p).hom' (Finsupp.single σ a)) (pairMap_proj R A A' f hf)

private theorem onGenerators (A : Set X) (p : ℕ) {P : (singularPair R A).X p → Prop}
    (x : (singularPair R A).X p) (hz : P 0)
    (ha : ∀ u v, P u → P v → P (u + v))
    (hs : ∀ (σ : C(HA.stdSimplex p, X)) (a : R),
      P (((singularPairProj R A).f p).hom' (Finsupp.single σ a))) : P x := by
  obtain ⟨w, rfl⟩ := singularPairProj_surjective R A p x
  refine Finsupp.induction_linear (p := fun c : singularChain R X p =>
    P (((singularPairProj R A).f p).hom' c)) w ?_ ?_ hs
  · dsimp only
    rwa [map_zero]
  · intro u v hu hv
    rw [map_add]
    exact ha _ _ hu hv

/-- Naturality of Pardon’s signed subdivision for arbitrary continuous maps of pairs. -/
theorem adjoin_shuffle_natural (R : Type) [CommRing R] : HA.RelativeShuffleNaturality R := by
  intro X Y X' Y' _ _ _ _ A B A' B' f g hf hg p q a b
  induction a using onGenerators R A p
  · simp
  · rename_i u v hu hv
    simp only [map_add, LinearMap.add_apply, hu, hv]
  · rename_i σ r
    induction b using onGenerators R B q
    · simp
    · rename_i u v hu hv
      simp only [map_add, hu, hv]
    · rename_i τ s
      rw [adjoin_relativeChainMap_single, adjoin_relativeChainMap_single,
        relativeShuffle_apply_single, relativeShuffle_apply_single, map_sum]
      refine Finset.sum_congr rfl fun π _ => ?_
      rw [adjoin_relativeChainMap_single]
      rfl

/-- Chain-complex component form for the maps used in atlas extension. -/
theorem adjoin_pairMap_shuffle {Y Y' : Type} [TopologicalSpace Y] [TopologicalSpace Y']
    (A : Set X) (B : Set Y) (A' : Set X') (B' : Set Y') (f : C(X, X')) (g : C(Y, Y'))
    (hf : Set.MapsTo f A A') (hg : Set.MapsTo g B B') (p q : ℕ)
    (a : (singularPair R A).X p) (b : (singularPair R B).X q) :
    ((pairMap R (relativeShuffleSet A B) (relativeShuffleSet A' B') (f.prodMap g)
      (relativeShuffleSet_mapsTo f g hf hg)).f (p + q)).hom' (relativeShuffle R A B p q a b) =
      relativeShuffle R A' B' p q (((pairMap R A A' f hf).f p).hom' a)
        (((pairMap R B B' g hg).f q).hom' b) := by
  rw [adjoin_pairMap_f, adjoin_pairMap_f, adjoin_pairMap_f]
  exact adjoin_shuffle_natural R A B A' B' f g hf hg p q a b

end ImplicitAtlas.Full.VA
end
