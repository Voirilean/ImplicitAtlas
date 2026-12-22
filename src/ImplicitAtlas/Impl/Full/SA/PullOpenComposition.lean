import ImplicitAtlas.Specs.Full.SA.RigidPullbackData

/-!
# Identity and composition of the open restriction maps over inverse images
(Pardon, Definition A.9.4 (i), pp. 130–131; Remark A.4.1, footnote 42)

For a continuous map `f : X → Y` and a rigid cover `V` of `Y` the coefficient maps of the pullback
datum `sheafPullDatum f F V` are the restrictions
`F(f⁻¹ ⋂_{j ∈ f S} V_j) → F(⋂_{i ∈ S} V_{f i})` along the equality `rigidOpenFace_inverse`.
We prove the two coefficient identities which, together with the signs and the horizontal
differential of the pullback, give functoriality of the pullback of Čech cochains:

* `sheafPull_identity`: over the identity the coefficient map is the canonical transport along
  `S.image id = S`;
* `sheafPull_composite`: over a composite the coefficient square is the one for `g ∘ f`, the
  canonical transport along `(S.image f).image g = S.image (g ∘ f)` being inserted.

No hypothesis is added: both statements are equalities of morphisms of cochain complexes of
`R`-modules, deduced from `openRestrictZero_id`, `openRestrictZero_comp` and the equality of the
faces, which are all propositional equalities of open sets.  Only the proof irrelevance of
`≤` and the cast `eqToHom` of an equality of objects are used.
-/
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
noncomputable section
namespace ImplicitAtlas.Full.SA
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {R : Type} [CommRing R]

section Restriction

variable (F : OpenPresheaf R X)

/-- The restriction along an equality of open sets is the canonical transport. -/
theorem openRestrictZero_eq_eqToHom {U V : Opens X} (e : U = V) (h : V ≤ U)
    (p : (openSectionsZero F).obj (op U) = (openSectionsZero F).obj (op V)) :
    openRestrictZero F h = eqToHom p := by
  subst e
  exact (openRestrictZero_id F _).trans (eqToHom_refl _ _).symm

/-- Two successive restrictions, the first one followed by a transport along an equality of the
target opens, are one restriction preceded by the transport. -/
theorem openRestrictZero_comp_eqToHom {Q₁ Q₂ M P : Opens X} (e : Q₁ = Q₂) (h₂ : M ≤ Q₁)
    (h₁ : P ≤ M) (h₃ : P ≤ Q₂)
    (p : (openSectionsZero F).obj (op Q₁) = (openSectionsZero F).obj (op Q₂)) :
    openRestrictZero F h₂ ≫ openRestrictZero F h₁ = eqToHom p ≫ openRestrictZero F h₃ := by
  subst e
  rw [openRestrictZero_comp, eqToHom_refl, Category.id_comp]

end Restriction

/-- Over the identity the open coefficient map is the canonical transport along
`S.image id = S`. -/
theorem sheafPull_identity (F : OpenPresheaf R X) (V : RigidCover X) :
    PullDatum.IsIdentity (sheafPullDatum (ContinuousMap.id X) F V) := by
  intro S
  exact openRestrictZero_eq_eqToHom F (rigidOpenFace_inverse (ContinuousMap.id X) V S).symm _ _

/-- Over a composite the coefficient square of the open restriction maps commutes up to the
canonical transport along `(S.image f).image g = S.image (g ∘ f)`. -/
theorem sheafPull_composite (f : C(X,Y)) (g : C(Y,Z)) (F : OpenPresheaf R X)
    (V : RigidCover Z) :
    PullDatum.IsComposite (sheafPullDatum f F (rigidPull g V))
      (sheafPullDatum g (pushforward f F) V) (sheafPullDatum (g.comp f) F V) := by
  intro S
  have hT : (S.image (rigidIndexMap f)).image (rigidIndexMap g) =
      S.image (rigidIndexMap g ∘ rigidIndexMap f) := Finset.image_image
  exact openRestrictZero_comp_eqToHom F
    (Q₁ := inverseOpen f (inverseOpen g (rigidOpenFace V (imageLabels g (imageLabels f S)))))
    (Q₂ := inverseOpen f (inverseOpen g (rigidOpenFace V (imageLabels (g.comp f) S))))
    (M := inverseOpen f (rigidOpenFace (rigidPull g V) (imageLabels f S)))
    (P := rigidOpenFace (rigidPull f (rigidPull g V)) S)
    (congrArg (fun T => inverseOpen f (inverseOpen g (rigidOpenFace V T))) hT)
    (fun _ hx => (rigidOpenFace_inverse g V (imageLabels f S)).le hx)
    (rigidOpenFace_inverse f (rigidPull g V) S).le
    (rigidOpenFace_inverse (g.comp f) V S).le _

end ImplicitAtlas.Full.SA
end
