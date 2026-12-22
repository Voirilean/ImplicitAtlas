import ImplicitAtlas.Specs.Full.HA.NeighborhoodRestriction
import ImplicitAtlas.Specs.Full.HA.CompactLimitRestriction

/-! Pardon A.1.4, A.1.6–8. Both comparison maps come from the same incidence
relation on compact and open sets. We construct the presheaf adjunction before
formulating its restriction to sheaves. -/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
noncomputable section
namespace ImplicitAtlas.Full.HA

variable {R X : Type} [CommRing R] [TopologicalSpace X]

/-- The map from sections on U to their germs along K. -/
def aroundι (F : OpenModule R X) (U : Opens X) (K : KSet X) (h : K.1 ⊆ U.1) :
    F.obj U ⟶ aroundSections F K.1 :=
  colimit.ι (openAroundDiagram F K.1) (op ⟨U,h⟩)

theorem around_ext {F : OpenModule R X} {K : KSet X} {A : ModuleCat.{0} R}
    {f g : aroundSections F K.1 ⟶ A}
    (w : ∀ (U : Opens X) (h : K.1 ⊆ U.1), aroundι F U K h ≫ f = aroundι F U K h ≫ g) :
    f = g := by
  apply colimit.hom_ext
  intro j
  exact w j.unop.1 j.unop.2

theorem res_aroundι (F : OpenModule R X) (U V : Opens X) (i : V ≤ U)
    (K : KSet X) (h : K.1 ⊆ V.1) :
    F.res U V i ≫ aroundι F V K h = aroundι F U K (h.trans i) :=
  colimit.w (openAroundDiagram F K.1)
    (homOfLE (show (⟨V,h⟩ : OpenAround K.1) ≤ ⟨U,h.trans i⟩ from i)).op

theorem aroundι_res (F : OpenModule R X) (U : Opens X) (K L : KSet X)
    (h : K.1 ⊆ U.1) (i : L ≤ K) :
    aroundι F U K h ≫ (alphaToCompact F).res K L i =
      aroundι F U L (Set.Subset.trans i h) :=
  aroundRes_ι F (show L.1 ⊆ K.1 from i) (op ⟨U,h⟩)

theorem aroundι_map {F F' : OpenModule R X} (u : F.Hom F') (U : Opens X)
    (K : KSet X) (h : K.1 ⊆ U.1) :
    aroundι F U K h ≫ aroundStalkMap u K.1 = u.app (op U) ≫ aroundι F' U K h :=
  aroundStalkMap_ι u K.1 (op ⟨U,h⟩)

/-- (A.1.6). The cone of germs on all compact subsets of U. -/
def alphaUnitCone (F : OpenModule R X) (U : Opens X) :
    Cone (compactInsideDiagram (alphaToCompact F) U) where
  pt := F.obj U
  π :=
    { app := fun K => aroundι F U K.unop.1 K.unop.2
      naturality := by
        intro K L i
        exact (Category.id_comp _).trans
          (aroundι_res F U K.unop.1 L.unop.1 K.unop.2 (leOfHom i.unop)).symm }

def alphaUnitAt (F : OpenModule R X) (U : Opens X) :
    F.obj U ⟶ insideSections (alphaToCompact F) U :=
  limit.lift _ (alphaUnitCone F U)

@[reassoc]
theorem alphaUnitAt_π (F : OpenModule R X) (U : Opens X) (K : KSet X) (h : K.1 ⊆ U.1) :
    alphaUnitAt F U ≫ insideπ (alphaToCompact F) U K h = aroundι F U K h :=
  limit.lift_π (alphaUnitCone F U) (op ⟨K,h⟩)

def alphaUnit (F : OpenModule R X) : F.Hom (alphaToOpen (alphaToCompact F)) where
  app U := alphaUnitAt F U.unop
  naturality := by
    intro U V i
    change F.res U.unop V.unop (leOfHom i.unop) ≫ alphaUnitAt F V.unop =
      alphaUnitAt F U.unop ≫ insideRes (alphaToCompact F) (leOfHom i.unop)
    apply inside_ext
    intro K h
    rw [Category.assoc, alphaUnitAt_π, res_aroundι, Category.assoc, insideRes_π, alphaUnitAt_π]

theorem alphaUnit_π (F : OpenModule R X) (U : Opens X) (K : KSet X) (h : K.1 ⊆ U.1) :
    (alphaUnit F).app (op U) ≫ insideπ (alphaToCompact F) U K h = aroundι F U K h :=
  alphaUnitAt_π F U K h

/-- (A.1.7). The cocone evaluating each compatible family at K. -/
def alphaCounitCocone (G : CompactModule R X) (K : KSet X) :
    Cocone (openAroundDiagram (alphaToOpen G) K.1) where
  pt := G.obj K
  ι :=
    { app := fun U => insideπ G U.unop.1 K U.unop.2
      naturality := by
        intro U V i
        exact (insideRes_π G (show V.unop.1 ≤ U.unop.1 from leOfHom i.unop)
          K V.unop.2).trans (Category.comp_id _).symm }

def alphaCounitAt (G : CompactModule R X) (K : KSet X) :
    aroundSections (alphaToOpen G) K.1 ⟶ G.obj K :=
  colimit.desc _ (alphaCounitCocone G K)

@[reassoc]
theorem aroundι_alphaCounitAt (G : CompactModule R X) (U : Opens X) (K : KSet X)
    (h : K.1 ⊆ U.1) :
    aroundι (alphaToOpen G) U K h ≫ alphaCounitAt G K = insideπ G U K h :=
  colimit.ι_desc (alphaCounitCocone G K) (op ⟨U,h⟩)

def alphaCounit (G : CompactModule R X) : (alphaToCompact (alphaToOpen G)).Hom G where
  app K := alphaCounitAt G K.unop
  naturality := by
    intro K L i
    change (alphaToCompact (alphaToOpen G)).res K.unop L.unop (leOfHom i.unop) ≫
      alphaCounitAt G L.unop = alphaCounitAt G K.unop ≫ G.res K.unop L.unop (leOfHom i.unop)
    apply around_ext (K := K.unop) (F := alphaToOpen G)
    intro U h
    rw [← Category.assoc, aroundι_res, aroundι_alphaCounitAt, ← Category.assoc,
      aroundι_alphaCounitAt, insideπ_res]

theorem aroundι_alphaCounit (G : CompactModule R X) (U : Opens X) (K : KSet X)
    (h : K.1 ⊆ U.1) :
    aroundι (alphaToOpen G) U K h ≫ (alphaCounit G).app (op K) = insideπ G U K h :=
  aroundι_alphaCounitAt G U K h

theorem alphaUnit_naturality {F F' : OpenModule R X} (u : F.Hom F') :
    u ≫ alphaUnit F' = alphaUnit F ≫ alphaToOpenMap (alphaToCompactMap u) := by
  apply NatTrans.ext
  funext U
  change u.app U ≫ alphaUnitAt F' U.unop =
    alphaUnitAt F U.unop ≫ insideMap (alphaToCompactMap u) U.unop
  apply inside_ext
  intro K h
  rw [Category.assoc, alphaUnitAt_π, Category.assoc, insideMap_π, alphaUnitAt_π_assoc]
  exact (aroundι_map u U.unop K h).symm

theorem alphaCounit_naturality {G G' : CompactModule R X} (v : G.Hom G') :
    alphaToCompactMap (alphaToOpenMap v) ≫ alphaCounit G' = alphaCounit G ≫ v := by
  apply NatTrans.ext
  funext K
  change aroundStalkMap (alphaToOpenMap v) K.unop.1 ≫ alphaCounitAt G' K.unop =
    alphaCounitAt G K.unop ≫ v.app K
  apply around_ext (K := K.unop) (F := alphaToOpen G)
  intro U h
  rw [← Category.assoc, aroundι_map, Category.assoc, aroundι_alphaCounitAt,
    aroundι_alphaCounitAt_assoc]
  exact insideMap_π v U K.unop h

/-- The first triangle, computed on a section represented over U. -/
theorem alpha_left_triangle (F : OpenModule R X) :
    alphaToCompactMap (alphaUnit F) ≫ alphaCounit (alphaToCompact F) =
      𝟙 (alphaToCompact F).diagram := by
  apply NatTrans.ext
  funext K
  change aroundStalkMap (alphaUnit F) K.unop.1 ≫ alphaCounitAt (alphaToCompact F) K.unop =
    𝟙 (aroundSections F K.unop.1)
  apply around_ext (K := K.unop) (F := F)
  intro U h
  rw [← Category.assoc, aroundι_map, Category.assoc, aroundι_alphaCounitAt,
    alphaUnit_π, Category.comp_id]

/-- The second triangle, computed on a compact coordinate. -/
theorem alpha_right_triangle (G : CompactModule R X) :
    alphaUnit (alphaToOpen G) ≫ alphaToOpenMap (alphaCounit G) =
      𝟙 (alphaToOpen G).diagram := by
  apply NatTrans.ext
  funext U
  change alphaUnitAt (alphaToOpen G) U.unop ≫ insideMap (alphaCounit G) U.unop =
    𝟙 (insideSections G U.unop)
  apply inside_ext
  intro K h
  rw [Category.assoc, insideMap_π, alphaUnitAt_π_assoc, aroundι_alphaCounit]
  exact (Category.id_comp (insideπ G U.unop K h)).symm

/-- A.1.6: the two directions act on the same maps for pairs K ⊆ U. -/
def alphaTranspose {F : OpenModule R X} {G : CompactModule R X}
    (f : (alphaToCompact F).Hom G) : F.Hom (alphaToOpen G) :=
  alphaUnit F ≫ alphaToOpenMap f

def alphaUntranspose {F : OpenModule R X} {G : CompactModule R X}
    (g : F.Hom (alphaToOpen G)) : (alphaToCompact F).Hom G :=
  alphaToCompactMap g ≫ alphaCounit G

theorem alphaTranspose_π {F : OpenModule R X} {G : CompactModule R X}
    (f : (alphaToCompact F).Hom G) (U : Opens X) (K : KSet X) (h : K.1 ⊆ U.1) :
    (alphaTranspose f).app (op U) ≫ insideπ G U K h = aroundι F U K h ≫ f.app (op K) := by
  change (alphaUnitAt F U ≫ insideMap f U) ≫ _ = _
  rw [Category.assoc, insideMap_π, alphaUnitAt_π_assoc]

theorem aroundι_alphaUntranspose {F : OpenModule R X} {G : CompactModule R X}
    (g : F.Hom (alphaToOpen G)) (U : Opens X) (K : KSet X) (h : K.1 ⊆ U.1) :
    aroundι F U K h ≫ (alphaUntranspose g).app (op K) =
      g.app (op U) ≫ insideπ G U K h := by
  change _ ≫ (aroundStalkMap g K.1 ≫ alphaCounitAt G K) = _
  rw [← Category.assoc, aroundι_map, Category.assoc, aroundι_alphaCounitAt]

/-- Presheaf adjunction expressed with the specified unit and counit. -/
def PresheafAdjunctionStatement (R X : Type) [CommRing R] [TopologicalSpace X] : Prop :=
  ∀ (F : OpenModule R X) (G : CompactModule R X),
    (∀ f : (alphaToCompact F).Hom G, alphaUntranspose (alphaTranspose f) = f) ∧
    (∀ g : F.Hom (alphaToOpen G), alphaTranspose (alphaUntranspose g) = g)

theorem presheafAdjunction (R X : Type) [CommRing R] [TopologicalSpace X] :
    PresheafAdjunctionStatement R X := by
  intro F G
  constructor
  · intro f
    apply NatTrans.ext
    funext K
    apply around_ext (K := K.unop) (F := F)
    intro U h
    exact (aroundι_alphaUntranspose (alphaTranspose f) U K.unop h).trans
      (alphaTranspose_π f U K.unop h)
  · intro g
    apply NatTrans.ext
    funext U
    apply inside_ext (G := G) (U := U.unop)
    intro K h
    exact (alphaTranspose_π (alphaUntranspose g) U.unop K h).trans
      (aroundι_alphaUntranspose g U.unop K h)

def alphaHomEquiv (F : OpenModule R X) (G : CompactModule R X) :
    (alphaToCompact F).Hom G ≃ F.Hom (alphaToOpen G) where
  toFun := alphaTranspose
  invFun := alphaUntranspose
  left_inv := (presheafAdjunction R X F G).1
  right_inv := (presheafAdjunction R X F G).2

/-- (ShK3), literally the components of (A.1.7), including K = ∅. -/
def shKThree (G : CompactModule R X) : Prop :=
  ∀ K : KSet X, IsIso ((alphaCounit G).app (op K))

def CompactSheafCondition (G : CompactModule R X) : Prop :=
  shKOne G ∧ shKTwo G ∧ shKThree G

/-- Lemma A.1.7. A neighborhood of a finite intersection contains an
intersection of neighborhoods, also for the empty family. -/
def IntersectionNeighborhoodStatement (X : Type) [TopologicalSpace X]
    [T2Space X] [LocallyCompactSpace X] : Prop :=
  ∀ (n : ℕ) (K : Fin n → KSet X) (U : Opens X), (⋂ i, (K i).1) ⊆ U.1 →
    ∃ V : Fin n → Opens X, (∀ i, (K i).1 ⊆ (V i).1) ∧ (⋂ i, (V i).1) ⊆ U.1

/-- A.1.8. The equivalence concerns the full subcategories of sheaves. The
four assertions concern the actual functors and comparisons above. -/
def SheafEquivalenceStatement (R X : Type) [CommRing R] [TopologicalSpace X]
    [T2Space X] [LocallyCompactSpace X] : Prop :=
  (∀ F : OpenModule R X, OpenSheafCondition F → CompactSheafCondition (alphaToCompact F)) ∧
  (∀ G : CompactModule R X, CompactSheafCondition G → OpenSheafCondition (alphaToOpen G)) ∧
  (∀ F : OpenModule R X, OpenSheafCondition F → IsIso (alphaUnit F)) ∧
  (∀ G : CompactModule R X, CompactSheafCondition G → IsIso (alphaCounit G))

end ImplicitAtlas.Full.HA
end
