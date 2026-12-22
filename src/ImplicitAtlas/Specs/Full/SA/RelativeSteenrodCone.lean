import ImplicitAtlas.Specs.Full.SA.NerveOperators

/-!
## Relative Steenrod homology

Pardon, Definition A.9.11, p. 133.  Use the actual cochain mapping cone of
the map induced by the inclusion.  No injectivity condition on the chain map
is needed.  We use the distinguished triangle convention of Mathlib:
the arrow to the shift is obtained from the negative first projection.
-/

open CategoryTheory CochainComplex HomologicalComplex
noncomputable section
namespace ImplicitAtlas.Full.SA
variable (R : Type) [CommRing R] {A B C D E F : CochainComplex (ModuleCat.{0} R) ℤ}
  (i : A ⟶ B) (j : C ⟶ D) (k : E ⟶ F)
  (a : A ⟶ C) (b : B ⟶ D) (h : i ≫ b = a ≫ j)

private abbrev H := HomotopyCategory.homologyFunctor (ModuleCat.{0} R) (ComplexShape.up ℤ) (0 : ℤ)
private abbrev Q := HomotopyCategory.quotient (ModuleCat.{0} R) (ComplexShape.up ℤ)
private abbrev cmp (n : ℤ) (K : CochainComplex (ModuleCat.{0} R) ℤ) :
    ((H R).shift n).obj ((Q R).obj K) ≅ K.homology n :=
  (HomotopyCategory.homologyFunctorFactors (ModuleCat.{0} R) (ComplexShape.up ℤ) n).app K

private lemma cmp_hom (n : ℤ) :
    ((H R).shift n).map ((Q R).map i) ≫ (cmp R n B).hom =
      (cmp R n A).hom ≫ homologyMap i n :=
  (HomotopyCategory.homologyFunctorFactors (ModuleCat.{0} R) (ComplexShape.up ℤ) n).hom.naturality i

private lemma cmp_inv (n : ℤ) :
    homologyMap i n ≫ (cmp R n B).inv =
      (cmp R n A).inv ≫ ((H R).shift n).map ((Q R).map i) :=
  (HomotopyCategory.homologyFunctorFactors (ModuleCat.{0} R) (ComplexShape.up ℤ) n).inv.naturality i

/-- Homological degree d is cochain degree −d, including for negative d. -/
def relativeSteenrodH (d : ℤ) : ModuleCat.{0} R := (mappingCone i).homology (-d)

/-- The strict map of cones, acting on the two summands by a and b. -/
def relativeConeMap : mappingCone i ⟶ mappingCone j :=
  mappingCone.map i j a b h

private abbrev delta (d : ℤ) :=
  (H R).homologySequenceδ (mappingCone.triangleh i) (-d) (-(d-1)) (by omega)

/-- The boundary induced by the last arrow of the cone triangle and the shift comparison. -/
def steenrodConnecting (d : ℤ) : relativeSteenrodH R i d ⟶ A.homology (-(d-1)) :=
  (cmp R (-d) (mappingCone i)).inv ≫ delta R i d ≫ (cmp R (-(d-1)) A).hom

private theorem delta_nat (d : ℤ) :
    ((H R).shift (-d)).map ((Q R).map (relativeConeMap R i j a b h)) ≫ delta R j d =
      delta R i d ≫ ((H R).shift (-(d-1))).map ((Q R).map a) :=
  (H R).homologySequenceδ_naturality (mappingCone.triangleh i) (mappingCone.triangleh j)
    ((Q R).mapTriangle.map (mappingCone.triangleMap i j a b h)) (-d) (-(d-1)) (by omega)

theorem steenrodConnecting_naturality (d : ℤ) :
    homologyMap (relativeConeMap R i j a b h) (-d) ≫ steenrodConnecting R j d =
      steenrodConnecting R i d ≫ homologyMap a (-(d-1)) := by
  unfold steenrodConnecting
  rw [← Category.assoc, cmp_inv, Category.assoc, ← Category.assoc _ (delta R j d),
    delta_nat, Category.assoc, cmp_hom, Category.assoc, Category.assoc]
  rfl

@[simp] theorem relativeConeMap_id :
    relativeConeMap R i i (𝟙 A) (𝟙 B) (by simp) = 𝟙 _ :=
  mappingCone.map_id i

theorem relativeConeMap_comp (a' : C ⟶ E) (b' : D ⟶ F) (h' : j ≫ b' = a' ≫ k) :
    relativeConeMap R i k (a ≫ a') (b ≫ b') (by rw [← Category.assoc, h, Category.assoc, h', Category.assoc]) =
      relativeConeMap R i j a b h ≫ relativeConeMap R j k a' b' h' :=
  mappingCone.map_comp i j k a b h a' b' h'

/-- Relative pushforward induced by a commutative square. -/
def relativeSteenrodMap (d : ℤ) : relativeSteenrodH R i d ⟶ relativeSteenrodH R j d :=
  homologyMap (relativeConeMap R i j a b h) (-d)

@[simp] theorem relativeSteenrodMap_id (d : ℤ) :
    relativeSteenrodMap R i i (𝟙 A) (𝟙 B) (by simp) d = 𝟙 _ := by
  unfold relativeSteenrodMap
  rw [relativeConeMap_id, homologyMap_id]
  rfl

theorem relativeSteenrodMap_comp (a' : C ⟶ E) (b' : D ⟶ F) (h' : j ≫ b' = a' ≫ k) (d : ℤ) :
    relativeSteenrodMap R i k (a ≫ a') (b ≫ b') (by rw [← Category.assoc, h, Category.assoc, h', Category.assoc]) d =
      relativeSteenrodMap R i j a b h d ≫ relativeSteenrodMap R j k a' b' h' d := by
  unfold relativeSteenrodMap
  rw [relativeConeMap_comp R i j k a b h a' b' h', homologyMap_comp]

theorem relativeSteenrodMap_connecting (d : ℤ) :
    relativeSteenrodMap R i j a b h d ≫ steenrodConnecting R j d =
      steenrodConnecting R i d ≫ homologyMap a (-(d-1)) :=
  steenrodConnecting_naturality R i j a b h d

/-- The canonical absolute-to-relative morphism. -/
def steenrodToRelative (d : ℤ) : B.homology (-d) ⟶ relativeSteenrodH R i d :=
  homologyMap (mappingCone.inr i) (-d)

theorem steenrodToRelative_naturality (d : ℤ) :
    homologyMap b (-d) ≫ steenrodToRelative R j d =
      steenrodToRelative R i d ≫ relativeSteenrodMap R i j a b h d := by
  unfold steenrodToRelative relativeSteenrodMap
  rw [← homologyMap_comp, ← homologyMap_comp]
  exact congrArg (fun m => homologyMap m (-d)) (mappingCone.triangleMap i j a b h).comm₂.symm

private lemma transportExact {M N P : ModuleCat.{0} R} {S : ShortComplex (ModuleCat.{0} R)}
    (ex : S.Exact) (f : M ⟶ N) (g : N ⟶ P)
    (e₁ : S.X₁ ≅ M) (e₂ : S.X₂ ≅ N) (e₃ : S.X₃ ≅ P)
    (c₁ : S.f ≫ e₂.hom = e₁.hom ≫ f)
    (c₂ : S.g ≫ e₃.hom = e₂.hom ≫ g) :
    ∃ z : f ≫ g = 0, (ShortComplex.mk f g z).Exact := by
  have z : f ≫ g = 0 := by
    apply (cancel_epi e₁.hom).1
    rw [← Category.assoc, ← c₁, Category.assoc, ← c₂, ← Category.assoc, S.zero,
      Limits.zero_comp, Limits.comp_zero]
  exact ⟨z, ShortComplex.exact_of_iso (ShortComplex.isoMk e₁ e₂ e₃ c₁.symm c₂.symm) ex⟩

private lemma delta_cmp (d : ℤ) :
    delta R i d ≫ (cmp R (-(d-1)) A).hom =
      (cmp R (-d) (mappingCone i)).hom ≫ steenrodConnecting R i d := by
  unfold steenrodConnecting
  rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]

/-- Long exact sequence at absolute homology of the ambient space. -/
theorem steenrod_exact_absolute (d : ℤ) :
    ∃ z : homologyMap i (-d) ≫ steenrodToRelative R i d = 0,
      (ShortComplex.mk _ _ z).Exact :=
  transportExact R ((H R).homologySequence_exact₂ _ (HomotopyCategory.mappingCone_triangleh_distinguished i) (-d))
    _ _ (cmp R (-d) A) (cmp R (-d) B) (cmp R (-d) (mappingCone i))
    (cmp_hom R i (-d)) (cmp_hom R (mappingCone.inr i) (-d))

/-- Long exact sequence at relative homology. -/
theorem steenrod_exact_relative (d : ℤ) :
    ∃ z : steenrodToRelative R i d ≫ steenrodConnecting R i d = 0,
      (ShortComplex.mk _ _ z).Exact :=
  transportExact R ((H R).homologySequence_exact₃ _ (HomotopyCategory.mappingCone_triangleh_distinguished i)
    (-d) (-(d-1)) (by omega))
    _ _ (cmp R (-d) B) (cmp R (-d) (mappingCone i)) (cmp R (-(d-1)) A)
    (cmp_hom R (mappingCone.inr i) (-d)) (delta_cmp R i d)

/-- Long exact sequence at homology of the subspace in degree d − 1. -/
theorem steenrod_exact_subspace (d : ℤ) :
    ∃ z : steenrodConnecting R i d ≫ homologyMap i (-(d-1)) = 0,
      (ShortComplex.mk _ _ z).Exact :=
  transportExact R ((H R).homologySequence_exact₁ _ (HomotopyCategory.mappingCone_triangleh_distinguished i)
    (-d) (-(d-1)) (by omega))
    _ _ (cmp R (-d) (mappingCone i)) (cmp R (-(d-1)) A) (cmp R (-(d-1)) B)
    (delta_cmp R i d) (cmp_hom R i (-(d-1)))

end ImplicitAtlas.Full.SA
end
