import ImplicitAtlas.Specs.Full.HA.SheafOperations

/-! Basic compatibilities of the operations in A.3. -/
open CategoryTheory TopologicalSpace Opposite
noncomputable section
namespace ImplicitAtlas.Full.HA
variable {R X Y : Type} [CommRing R] [TopologicalSpace X] [TopologicalSpace Y]
  (f : C(X,Y))

theorem directOpenStatement (F : OpenModule R X) : DirectOpenStatement f F :=
  openSheafCondition_directOpen f

/-- The entire augmented diagram is pulled back from the family of inverse images. -/
theorem directHomOpenStatement (F : OpenComplex R X) : DirectHomOpenStatement f F := by
  intro h A U
  exact h A (fun a => Opens.comap f (U a))

section Proper
variable (hf : ∀ L : KSet Y, IsCompact (f ⁻¹' L.1))

/-- A.3.2. Discard the closed image of the complement of U. -/
theorem properNeighborhoodStatement [T2Space Y] [LocallyCompactSpace Y] :
    ProperNeighborhoodStatement f hf := by
  have hp : IsProperMap f :=
    isProperMap_iff_isCompact_preimage.mpr ⟨f.continuous, fun K hK => hf ⟨K,hK⟩⟩
  intro K U h
  refine ⟨⟨(f '' U.1ᶜ)ᶜ, (hp.isClosedMap _ U.2.isClosed_compl).isOpen_compl⟩, ?_, ?_⟩
  · rintro _ hy ⟨x,hx,rfl⟩
    exact hx (h hy)
  · intro x hx
    by_contra h'
    exact hx ⟨x,h',rfl⟩

theorem directCompactMap_id (G : CompactModule R X) :
    directCompactMap f hf (G := G) (H := G) (𝟙 G.diagram) =
      𝟙 (directCompact f hf G).diagram := rfl

theorem directCompactMap_comp {G H I : CompactModule R X} (u : G.Hom H) (v : H.Hom I) :
    directCompactMap f hf (u ≫ v) = directCompactMap f hf u ≫ directCompactMap f hf v := rfl

/-- Naturality in the coefficient presheaf, in addition to naturality in K. -/
theorem properGermComparison_naturality {F G : OpenModule R X} (u : F.Hom G) :
    alphaToCompactMap (extensionDirectMap f u) ≫ properGermComparison f hf G =
      properGermComparison f hf F ≫ directCompactMap f hf (alphaToCompactMap u) := by
  apply NatTrans.ext
  funext K
  change aroundStalkMap (extensionDirectMap f u) K.unop.1 ≫ properGermAt f hf G K.unop =
    properGermAt f hf F K.unop ≫ aroundStalkMap u (preK f hf K.unop).1
  apply around_ext (K := K.unop) (F := directOpen f F)
  intro U h
  rw [← Category.assoc, aroundι_map, Category.assoc, aroundι_properGermAt,
      ← Category.assoc, aroundι_properGermAt, aroundι_map]
  rfl

theorem shKOne_directCompact {G : CompactModule R X} (h : shKOne G) :
    shKOne (directCompact f hf G) := h

theorem shKTwo_directCompact {G : CompactModule R X} (h : shKTwo G) :
    shKTwo (directCompact f hf G) := by
  intro A B U D hU hD
  have hu : (preK f hf U).1 = (preK f hf A).1 ∪ (preK f hf B).1 := by
    change f ⁻¹' U.1 = f ⁻¹' A.1 ∪ f ⁻¹' B.1
    rw [hU, Set.preimage_union]
  have hd : (preK f hf D).1 = (preK f hf A).1 ∩ (preK f hf B).1 := by
    change f ⁻¹' D.1 = f ⁻¹' A.1 ∩ f ⁻¹' B.1
    rw [hD, Set.preimage_inter]
  intro ha hb da db
  exact h _ _ _ _ hu hd (Set.preimage_mono (show A.1 ⊆ U.1 from ha))
    (Set.preimage_mono (show B.1 ⊆ U.1 from hb)) (Set.preimage_mono (show D.1 ⊆ A.1 from da))
    (Set.preimage_mono (show D.1 ⊆ B.1 from db))

theorem emptyDescent_directK {G : KComplex R X} (h : emptyDescent G) :
    emptyDescent (directK f hf G) := h

theorem mvDescent_directK {G : KComplex R X} (h : mvDescent G) :
    mvDescent (directK f hf G) := by
  intro A B U D hU hD ha hb da db
  exact h (preK f hf A) (preK f hf B) (preK f hf U) (preK f hf D)
    (congrArg (fun S => f ⁻¹' S) hU) (congrArg (fun S => f ⁻¹' S) hD)
    (Set.preimage_mono ha) (Set.preimage_mono hb) (Set.preimage_mono da) (Set.preimage_mono db)

end Proper

section Injective
variable (hi : Function.Injective f)

theorem emptyDescent_inverseK {G : KComplex R Y} (h : emptyDescent G) :
    emptyDescent (inverseK f hi G) := by
  have e : (⟨f '' ∅, isCompact_empty.image f.continuous⟩ : KSet Y) =
      ⟨∅,isCompact_empty⟩ := Subtype.ext (Set.image_empty f)
  change Acyclic (G.obj ⟨_, isCompact_empty.image f.continuous⟩)
  rw [e]
  exact h

theorem mvDescent_inverseK {G : KComplex R Y} (h : mvDescent G) :
    mvDescent (inverseK f hi G) := by
  intro A B U D hU hD ha hb da db
  exact h ⟨_, A.2.image f.continuous⟩ ⟨_, B.2.image f.continuous⟩
    ⟨_, U.2.image f.continuous⟩ ⟨_, D.2.image f.continuous⟩
    ((congrArg (fun S => f '' S) hU).trans (Set.image_union f _ _))
    ((congrArg (fun S => f '' S) hD).trans (Set.image_inter hi))
    (Set.image_mono ha) (Set.image_mono hb) (Set.image_mono da) (Set.image_mono db)

theorem inverseK_subtype (S : Set X) (G : KComplex R X) :
    inverseK (⟨Subtype.val, continuous_subtype_val⟩ : C(S,X)) Subtype.val_injective G =
      restrictK G S := rfl
end Injective
end ImplicitAtlas.Full.HA
end
