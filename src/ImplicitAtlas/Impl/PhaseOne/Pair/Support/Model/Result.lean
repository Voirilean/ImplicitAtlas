import ImplicitAtlas.Impl.PhaseOne.Pair.Support.Model.Main

/-!
# The compact-support K-presheaf model of the two-chart cone

Pardon, arXiv:1309.2370, §2.3.5 (p. 24), (2.3.12)–(2.3.16).  For every compact `K ⊆ X` the complex
`F•(K)` is the mapping cone of the arrow (2.3.12) cut to the support over `K`
(`PairModel.arrowK A K`: every term is replaced by its quotient away from the additional points
outside the support over `K`; the free obstruction coordinates are forced to vanish by the cut of
the endpoint terms, the central term keeps its full interval).

## Exported

* `pairModel A h : KPresheaf X`: `obj K = mappingCone (arrowReg A K)`; for `L ⊆ K` the restriction
  `res K L` is the cone map induced by the identity maps between the cut pairs, a morphism of cones
  because the identity maps commute with the signed matrix (`PairModel.res_square`);
  functoriality (`res_id`, `res_comp`) is the functoriality of the cone map in commutative squares;
* `pairModelIso A h : atlasTwoCone A ≅ (pairModel A h).obj X`: for `K = X` the cut maps
  `cutSource A X`, `cutTarget A X` are isomorphisms (a point of an endpoint term with vanishing
  obstruction vector lies over a point of `X`); the isomorphism is the cone map of these two;
* `pairModelRestriction_surjective`: the restriction from the global cone to every `K` is surjective
  in every degree, because the cut pairs are quotients (identity maps between relative chain complexes
  are epimorphisms) and a cone map of degreewise epimorphisms is degreewise epi;
* `pairModelIso_hom_res`: the composite `(pairModelIso).hom ≫ res X K` is the cone map induced by the
  quotient maps `cutSource A K`, `cutTarget A K` of the specification, and
  `pairModel_kernel`: its kernel in degree `q` consists of the elements whose `cutSource`
  component in degree `q + 1` and `cutTarget` component in degree `q` vanish.

The hypothesis `h : Proto A` is carried (the signatures are shared with the later cards) but is not
used by this construction.
-/

open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace ImplicitAtlas.PhaseOne

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {d : ℤ} (A : Atlas X Bool d)

/-- The compact-support K-presheaf model of the two-chart cone: `F•(K)` is the mapping cone of
(2.3.12) cut to the support over `K`; the restriction maps are the cone maps of the identity maps
between the cut pairs. -/
def pairModel (_h : Proto A) : KPresheaf X where
  obj K := CochainComplex.mappingCone (PairModel.arrowReg A K)
  res _ _ h := PairModel.resMap A h
  res_id K := PairModel.resMap_refl A K
  res_comp _ _ _ h g := PairModel.resMap_comp A h g

/-- For `K = X` the cut is the identity: the global cone is isomorphic to `F•(X)`. -/
def pairModelIso (h : Proto A) :
    atlasTwoCone A ≅ (pairModel A h).obj ⟨Set.univ, isCompact_univ⟩ :=
  haveI := PairModel.isIso_phiMap_univ A
  asIso (PairModel.phiMap A PairModel.univK)

/-- The restriction from global sections to `K` is surjective in every degree. -/
theorem pairModelRestriction_surjective (h : Proto A) (K : KSet X) (q : ℤ) :
    Function.Surjective
      (((pairModel A h).res ⟨Set.univ, isCompact_univ⟩ K (Set.subset_univ _)).f q) :=
  PairModel.surjective_resMap_f A _ q

/-- The composite of the global identification and the restriction to `K` is the quotient map
induced by `cutSource A K` and `cutTarget A K`. -/
theorem pairModelIso_hom_res (h : Proto A) (K : KSet X) :
    (pairModelIso A h).hom ≫
        (pairModel A h).res ⟨Set.univ, isCompact_univ⟩ K (Set.subset_univ _) =
      PairModel.phiMap A K :=
  PairModel.phiMap_comp_resMap A K

/-- Kernel of the restriction of the global cone to `K`: exactly the elements whose cut components
(`cutSource` in degree `q + 1`, `cutTarget` in degree `q`) vanish. -/
theorem pairModel_kernel (h : Proto A) (K : KSet X) (q : ℤ) (z : (atlasTwoCone A).X q) :
    ((pairModelIso A h).hom ≫
        (pairModel A h).res ⟨Set.univ, isCompact_univ⟩ K (Set.subset_univ _)).f q z = 0 ↔
      (cutSource A K).f (q + 1)
        ((CochainComplex.mappingCone.fst (pairArrow A)).1.v q (q + 1) rfl z) = 0 ∧
      (cutTarget A K).f q
        ((CochainComplex.mappingCone.snd (pairArrow A)).v q q (add_zero q) z) = 0 := by
  rw [pairModelIso_hom_res]
  exact PairModel.phiMap_kernel A K q z

end ImplicitAtlas.PhaseOne
end
