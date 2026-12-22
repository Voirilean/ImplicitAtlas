import ImplicitAtlas.Specs.Full.SA.RigidPullbackData

/-!
# Compact-face restriction maps: identity and composition

Pardon, arXiv:1309.2370v6, Definitions A.9.1–A.9.4 and (A.9.2), pp. 130–131, with the sign
conventions of Remark A.4.1 and footnote 42 (p. 119).

For a continuous map `f : X → Y` between compact spaces (`Y` Hausdorff) and a rigid cover `V` of
`Y`, the coefficient datum `kPullDatum f F V` restricts, over the face of the pulled-back cover
indexed by a finite set `S ⊆ X`, the sections of `F` over `f⁻¹(⋂_{i ∈ f(S)} cl V_i)` to the
sections over `⋂_{i ∈ S} cl V_{f i}`.  It uses only the inclusion
`rigidCompactFace_pull_subset` (the closure of a preimage lies in the preimage of the closure);
no equality between the closure of an inverse image and the inverse image of a closure is used
or needed.

This file proves, for these coefficient maps only (the signs `pullSign` are not involved):

* `kPull_identity`: for `f = id` the datum is the canonical transport along
  `Finset.image id S = S` (`PullDatum.IsIdentity`);
* `kPull_composite`: for `g ∘ f` it is the composite of the datum of `f` over the pulled-back
  cover `g⁻¹ V` and the datum of `g` for the pushed-forward presheaf `f_* F`, up to the transport
  along `(S.image f).image g = S.image (g ∘ f)` (`PullDatum.IsComposite`).

Compactness of `X`, `Y`, `Z` is needed to form the faces; the Hausdorff condition is needed on
`Y` and `Z` only, because `kPush` requires it of the target; for the identity, on `X`.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
noncomputable section
namespace ImplicitAtlas.Full.SA

/-- Restriction between equal compact sets is the canonical transport. -/
theorem kRes_eq_eqToHom {X : Type} [TopologicalSpace X] (F : KPresheaf X) {K L : KSet X}
    (hK : K = L) (h : L.1 ⊆ K.1) : F.res K L h = eqToHom (congrArg F.obj hK) := by
  subst hK
  simp [F.res_id]

/-- A restriction whose source is transported along an equality of compact sets. -/
theorem kRes_cast {X : Type} [TopologicalSpace X] (F : KPresheaf X) {K K' : KSet X}
    (L : KSet X) (hK : K = K') (h : L.1 ⊆ K.1) (h' : L.1 ⊆ K'.1) :
    F.res K L h = eqToHom (congrArg F.obj hK) ≫ F.res K' L h' := by
  subst hK
  simp

section Identity

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]

/-- Over the identity, the coefficient maps of `kPullDatum` are the canonical transports
(`PullDatum.IsIdentity`): only the finite-set equality `Finset.image id S = S` is used. -/
theorem kPull_identity (F : KPresheaf X) (V : RigidCover X) :
    PullDatum.IsIdentity (kPullDatum (ContinuousMap.id X) F V) := by
  intro S
  have himg : imageLabels (ContinuousMap.id X) S = S := Finset.image_id
  have hK : inverseCompact (ContinuousMap.id X)
        (rigidFace V (imageLabels (ContinuousMap.id X) S)) =
      rigidFace (rigidPull (ContinuousMap.id X) V) S := by
    rw [himg]
    rfl
  exact kRes_eq_eqToHom F hK _

end Identity

section Composite

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [CompactSpace X] [CompactSpace Y] [CompactSpace Z] [T2Space Y] [T2Space Z]

/-- The coefficient square of a composite: the datum of `g ∘ f` is the composite of the datum of
`f` over `g⁻¹ V` and the datum of `g` for `f_* F`, up to the transport along
`Finset.image_image` (`PullDatum.IsComposite`). -/
theorem kPull_composite (f : C(X,Y)) (g : C(Y,Z)) (F : KPresheaf X) (V : RigidCover Z) :
    PullDatum.IsComposite (kPullDatum f F (rigidPull g V))
      (kPullDatum g (kPush f F) V) (kPullDatum (g.comp f) F V) := by
  intro S
  have himg : imageLabels g (imageLabels f S) = imageLabels (g.comp f) S :=
    Finset.image_image
  have hK : inverseCompact f (inverseCompact g
        (rigidFace V (imageLabels g (imageLabels f S)))) =
      inverseCompact (g.comp f) (rigidFace V (imageLabels (g.comp f) S)) := by
    rw [himg]
    rfl
  refine Eq.trans (F.res_comp _ _ _ _ _) ?_
  exact kRes_cast F _ hK _ _

end Composite

end ImplicitAtlas.Full.SA
end
