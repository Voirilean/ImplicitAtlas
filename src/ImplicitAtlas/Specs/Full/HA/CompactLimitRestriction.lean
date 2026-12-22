import ImplicitAtlas.Specs.Full.HA.ModulePresheaves

/-! Pardon A.1.6 (A.1.3). The rightward passage from compact sets to opens
uses the ordinary limit over all compact subsets, including the empty set. -/
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
noncomputable section
namespace ImplicitAtlas.Full.HA

variable {R X : Type} [CommRing R] [TopologicalSpace X]
  {U V W : Opens X} {F G H : CompactModule R X}

/-- The empty compact set indexes a coordinate even over the empty open. -/
theorem compactInside_nonempty (U : Opens X) : Nonempty (CompactInside U) :=
  ⟨⟨⟨∅, isCompact_empty⟩, Set.empty_subset _⟩⟩

/-- Convention A.0.4: finite union gives an upper bound before passing to opposites. -/
theorem compactInside_directed (U : Opens X) : Directed (· ≤ ·) (id : CompactInside U → CompactInside U) := by
  intro K L
  refine ⟨⟨⟨K.1.1 ∪ L.1.1, K.1.2.union L.1.2⟩, Set.union_subset K.2 L.2⟩, ?_, ?_⟩
  · exact Set.subset_union_left
  · exact Set.subset_union_right

/-- The projection onto a compact subset in the indexing diagram. -/
def insideπ (G : CompactModule R X) (U : Opens X) (K : KSet X) (h : K.1 ⊆ U.1) :
    insideSections G U ⟶ G.obj K :=
  limit.π (compactInsideDiagram G U) (op ⟨K, h⟩)

@[reassoc]
theorem insideπ_res (G : CompactModule R X) (U : Opens X) (K L : KSet X)
    (h : K.1 ⊆ U.1) (i : L ≤ K) :
    insideπ G U K h ≫ G.res K L i = insideπ G U L (Set.Subset.trans i h) :=
  limit.w (compactInsideDiagram G U)
    (homOfLE (show (⟨L, Set.Subset.trans i h⟩ : CompactInside U) ≤ ⟨K, h⟩ from i)).op

theorem inside_ext {A : ModuleCat.{0} R} {f g : A ⟶ insideSections G U}
    (w : ∀ (K : KSet X) (h : K.1 ⊆ U.1), f ≫ insideπ G U K h = g ≫ insideπ G U K h) :
    f = g := by
  apply limit.hom_ext
  intro j
  exact w j.unop.1 j.unop.2

/-- Include the smaller indexing system in the larger one. -/
def compactInsideInclusion (h : V ≤ U) : CompactInside V ⥤ CompactInside U where
  obj K := ⟨K.1, K.2.trans h⟩
  map i := homOfLE (leOfHom i)

/-- Restrict a compatible family by keeping its coordinates inside V. -/
def insideRes (G : CompactModule R X) (h : V ≤ U) :
    insideSections G U ⟶ insideSections G V :=
  limit.pre (compactInsideDiagram G U) (compactInsideInclusion h).op

@[reassoc (attr := simp)]
theorem insideRes_π (G : CompactModule R X) (h : V ≤ U)
    (K : KSet X) (k : K.1 ⊆ V.1) :
    insideRes G h ≫ insideπ G V K k = insideπ G U K (k.trans h) :=
  limit.pre_π (compactInsideDiagram G U) (compactInsideInclusion h).op
    (op ⟨K, k⟩)

@[simp]
theorem insideRes_id (G : CompactModule R X) (U : Opens X) :
    insideRes G (le_refl U) = 𝟙 (insideSections G U) := by
  apply inside_ext
  intro K k
  rw [insideRes_π, Category.id_comp]

@[reassoc]
theorem insideRes_comp (G : CompactModule R X) (h : V ≤ U) (i : W ≤ V) :
    insideRes G h ≫ insideRes G i = insideRes G (i.trans h) := by
  apply inside_ext
  intro K k
  rw [Category.assoc, insideRes_π, insideRes_π, insideRes_π]

/-- Pardon (A.1.3) on objects. -/
def alphaToOpen (G : CompactModule R X) : OpenModule R X where
  obj := insideSections G
  res _ _ h := insideRes G h
  res_id := insideRes_id G
  res_comp _ _ _ := insideRes_comp G

/-- The limit map induced by a morphism of compact presheaves. -/
def insideMap (u : F.Hom G) (U : Opens X) :
    insideSections F U ⟶ insideSections G U :=
  limMap (ModuleDiagram.alongMap (⟨Subtype.val, fun _ _ h => h⟩ : CompactInside U →o KSet X) u)

@[reassoc (attr := simp)]
theorem insideMap_π (u : F.Hom G) (U : Opens X) (K : KSet X) (k : K.1 ⊆ U.1) :
    insideMap u U ≫ insideπ G U K k = insideπ F U K k ≫ u.app (op K) :=
  limMap_π (ModuleDiagram.alongMap (⟨Subtype.val, fun _ _ h => h⟩ : CompactInside U →o KSet X) u)
    (op ⟨K, k⟩)

@[reassoc]
theorem insideMap_naturality (u : F.Hom G) (h : V ≤ U) :
    insideRes F h ≫ insideMap u V = insideMap u U ≫ insideRes G h := by
  apply inside_ext
  intro K k
  rw [Category.assoc, insideMap_π, insideRes_π_assoc, Category.assoc, insideRes_π, insideMap_π]

/-- Pardon (A.1.3) on morphisms. -/
def alphaToOpenMap (u : F.Hom G) : (alphaToOpen F).Hom (alphaToOpen G) where
  app U := insideMap u U.unop
  naturality _ _ i := insideMap_naturality u (leOfHom i.unop)

@[simp]
theorem alphaToOpenMap_id (F : CompactModule R X) :
    alphaToOpenMap (F := F) (G := F) (𝟙 F.diagram) = 𝟙 (alphaToOpen F).diagram := by
  apply NatTrans.ext
  funext U
  change insideMap (F := F) (G := F) (𝟙 F.diagram) U.unop = 𝟙 (insideSections F U.unop)
  apply inside_ext
  intro K k
  rw [insideMap_π, NatTrans.id_app, Category.id_comp]
  exact Category.comp_id (insideπ F U.unop K k)

theorem alphaToOpenMap_comp (u : F.Hom G) (v : G.Hom H) :
    alphaToOpenMap (F := F) (G := H) (u ≫ v) = alphaToOpenMap u ≫ alphaToOpenMap v := by
  apply NatTrans.ext
  funext U
  change insideMap (F := F) (G := H) (u ≫ v) U.unop = insideMap u U.unop ≫ insideMap v U.unop
  apply inside_ext
  intro K k
  rw [insideMap_π, NatTrans.comp_app, Category.assoc, insideMap_π, insideMap_π_assoc]

end ImplicitAtlas.Full.HA
end
