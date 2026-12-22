import ImplicitAtlas.Specs.Full.HA.ModulePresheaves

/-! Pardon A.1.2 and A.1.6 (A.1.2). Restriction of neighborhood sections from
a set to a subset through the open-neighborhood colimits, the compact-set
diagram `alphaToCompact` associated to a presheaf, and its functorial action on
presheaf maps. No compactness, separation or local compactness of `X` is needed
and the base set may be arbitrary (including `∅` and singletons). -/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

noncomputable section

namespace ImplicitAtlas.Full.HA

variable {R X : Type} [CommRing R] [TopologicalSpace X]

/-- Open neighborhoods of `S` are open neighborhoods of any subset `T ⊆ S`. -/
def openAroundIncl {S T : Set X} (h : T ⊆ S) : OpenAround S →o OpenAround T :=
  ⟨fun U => ⟨U.1, h.trans U.2⟩, fun _ _ hUV => hUV⟩

theorem openAroundIncl_apply {S T : Set X} (h : T ⊆ S) (U : OpenAround S) :
    (openAroundIncl h U).1 = U.1 := rfl

/-- The same inclusion on the opposite index categories of the colimits. -/
def openAroundInclOp {S T : Set X} (h : T ⊆ S) : (OpenAround S)ᵒᵖ → (OpenAround T)ᵒᵖ :=
  fun U => op (openAroundIncl h U.unop)

theorem openAroundInclOp_unop {S T : Set X} (h : T ⊆ S) (U : (OpenAround S)ᵒᵖ) :
    (openAroundInclOp h U).unop = openAroundIncl h U.unop := rfl

theorem openAroundInclOp_trans {S T W : Set X} (h : T ⊆ S) (k : W ⊆ T) (U : (OpenAround S)ᵒᵖ) :
    openAroundInclOp k (openAroundInclOp h U) = openAroundInclOp (k.trans h) U := rfl

/-- A.1.2: restriction from a set `S` to a subset `T`. A neighborhood of `S` is a
neighborhood of `T`, so the colimit cocone of `aroundSections F T` restricts to a
cocone over the neighborhoods of `S`. -/
def aroundRes (F : OpenModule R X) {S T : Set X} (h : T ⊆ S) :
    aroundSections F S ⟶ aroundSections F T :=
  colimit.desc (openAroundDiagram F S)
    { pt := aroundSections F T
      ι :=
        { app := fun U => colimit.ι (openAroundDiagram F T) (openAroundInclOp h U)
          naturality := by
            intro U V i
            have i' : openAroundInclOp h U ⟶ openAroundInclOp h V :=
              (homOfLE ((openAroundIncl h).monotone (leOfHom i.unop))).op
            have n := (colimit.cocone (openAroundDiagram F T)).ι.naturality i'
            exact (n.trans (Category.comp_id _)).trans (Category.comp_id _).symm } }

/-- A.1.2: computation on each structure arrow. A section over a neighborhood `U`
of `S` is sent to the same section, now indexed by `U` as a neighborhood of `T`. -/
theorem aroundRes_ι (F : OpenModule R X) {S T : Set X} (h : T ⊆ S) (U : (OpenAround S)ᵒᵖ) :
    colimit.ι (openAroundDiagram F S) U ≫ aroundRes F h =
      colimit.ι (openAroundDiagram F T) (openAroundInclOp h U) :=
  colimit.ι_desc _ _

/-- A.1.2: restriction along the identity is the identity. -/
theorem aroundRes_id (F : OpenModule R X) (S : Set X) :
    aroundRes F (subset_rfl : S ⊆ S) = 𝟙 (aroundSections F S) := by
  apply colimit.hom_ext
  intro U
  exact (colimit.ι_desc _ _).trans (Category.comp_id _).symm

/-- A.1.2: restriction is compatible with composition of inclusions. -/
theorem aroundRes_comp (F : OpenModule R X) {S T W : Set X} (h : T ⊆ S) (k : W ⊆ T) :
    aroundRes F h ≫ aroundRes F k = aroundRes F (k.trans h) := by
  apply colimit.hom_ext
  intro U
  rw [← Category.assoc, aroundRes_ι, aroundRes_ι, aroundRes_ι]
  exact rfl

/-- A.1.6: a presheaf map acts degreewise on neighborhoods of `S`. -/
def openAroundMap {F G : OpenModule R X} (u : F.Hom G) (S : Set X) :
    openAroundDiagram F S ⟶ openAroundDiagram G S :=
  F.alongMap (⟨Subtype.val, fun _ _ h => h⟩ : OpenAround S →o Opens X) u

theorem openAroundMap_app {F G : OpenModule R X} (u : F.Hom G) (S : Set X) (U : (OpenAround S)ᵒᵖ) :
    (openAroundMap u S).app U = u.app (op U.unop.1) := rfl

/-- A.1.6: induced map on neighborhood sections. -/
def aroundStalkMap {F G : OpenModule R X} (u : F.Hom G) (S : Set X) :
    aroundSections F S ⟶ aroundSections G S :=
  colimit.desc (openAroundDiagram F S)
    { pt := aroundSections G S
      ι :=
        { app := fun U => (openAroundMap u S).app U ≫ colimit.ι (openAroundDiagram G S) U
          naturality := by
            intro U V i
            show (openAroundDiagram F S).map i ≫ ((openAroundMap u S).app V ≫
                colimit.ι (openAroundDiagram G S) V)
              = ((openAroundMap u S).app U ≫ colimit.ι (openAroundDiagram G S) U) ≫
                𝟙 (aroundSections G S)
            have n : (openAroundDiagram G S).map i ≫ colimit.ι (openAroundDiagram G S) V
                = colimit.ι (openAroundDiagram G S) U :=
              ((colimit.cocone (openAroundDiagram G S)).ι.naturality i).trans
                (Category.comp_id _)
            have key : (openAroundDiagram F S).map i ≫ ((openAroundMap u S).app V ≫
                colimit.ι (openAroundDiagram G S) V)
              = (openAroundMap u S).app U ≫ colimit.ι (openAroundDiagram G S) U := by
              rw [← Category.assoc, (openAroundMap u S).naturality i, Category.assoc, n]
            exact key.trans (Category.comp_id _).symm } }

theorem aroundStalkMap_ι {F G : OpenModule R X} (u : F.Hom G) (S : Set X)
    (U : (OpenAround S)ᵒᵖ) :
    colimit.ι (openAroundDiagram F S) U ≫ aroundStalkMap u S =
      u.app (op U.unop.1) ≫ colimit.ι (openAroundDiagram G S) U :=
  colimit.ι_desc _ _

theorem aroundStalkMap_ι_incl {F G : OpenModule R X} (u : F.Hom G) {S T : Set X} (h : T ⊆ S)
    (U : (OpenAround S)ᵒᵖ) :
    colimit.ι (openAroundDiagram F T) (openAroundInclOp h U) ≫ aroundStalkMap u T =
      u.app (op U.unop.1) ≫ colimit.ι (openAroundDiagram G T) (openAroundInclOp h U) :=
  colimit.ι_desc _ _

theorem aroundStalkMap_id (F : OpenModule R X) (S : Set X) :
    aroundStalkMap (𝟙 F.diagram) S = 𝟙 (aroundSections F S) := by
  apply colimit.hom_ext
  intro U
  rw [aroundStalkMap_ι, NatTrans.id_app]
  exact (Category.id_comp _).trans (Category.comp_id _).symm

theorem aroundStalkMap_comp {F G H : OpenModule R X} (u : F.Hom G) (v : G.Hom H) (S : Set X) :
    aroundStalkMap (u ≫ v) S = aroundStalkMap u S ≫ aroundStalkMap v S := by
  apply colimit.hom_ext
  intro U
  have e1 : colimit.ι (openAroundDiagram F S) U ≫ aroundStalkMap (u ≫ v) S
      = u.app (op U.unop.1) ≫ (v.app (op U.unop.1) ≫
          colimit.ι (openAroundDiagram H S) U) := by
    rw [aroundStalkMap_ι, NatTrans.comp_app, Category.assoc]
  have e2 : colimit.ι (openAroundDiagram F S) U ≫ (aroundStalkMap u S ≫ aroundStalkMap v S)
      = u.app (op U.unop.1) ≫ (v.app (op U.unop.1) ≫
          colimit.ι (openAroundDiagram H S) U) := by
    rw [← Category.assoc, aroundStalkMap_ι, Category.assoc, aroundStalkMap_ι]
  exact e1.trans e2.symm

/-- A.1.6: the induced maps commute with restriction. -/
theorem aroundRes_stalkMap {F G : OpenModule R X} (u : F.Hom G) {S T : Set X} (h : T ⊆ S) :
    aroundRes F h ≫ aroundStalkMap u T = aroundStalkMap u S ≫ aroundRes G h := by
  apply colimit.hom_ext
  intro U
  have hL : colimit.ι (openAroundDiagram F S) U ≫ (aroundRes F h ≫ aroundStalkMap u T)
      = u.app (op U.unop.1) ≫ colimit.ι (openAroundDiagram G T) (openAroundInclOp h U) := by
    rw [← Category.assoc, aroundRes_ι, aroundStalkMap_ι_incl]
  have hR : colimit.ι (openAroundDiagram F S) U ≫ (aroundStalkMap u S ≫ aroundRes G h)
      = u.app (op U.unop.1) ≫ colimit.ι (openAroundDiagram G T) (openAroundInclOp h U) := by
    rw [← Category.assoc, aroundStalkMap_ι, Category.assoc, aroundRes_ι]
  exact hL.trans hR.symm

/-- A.1.6: the compact-set diagram associated to a presheaf `F`. By definition
`(alphaToCompact F).obj K = aroundSections F K.1` and its restriction maps are
the `aroundRes` maps. -/
def alphaToCompact (F : OpenModule R X) : CompactModule R X where
  obj K := aroundSections F K.1
  res K L h := aroundRes F (show L.1 ⊆ K.1 from h)
  res_id K := aroundRes_id F K.1
  res_comp K L M h k := aroundRes_comp F (show L.1 ⊆ K.1 from h) (show M.1 ⊆ L.1 from k)

/-- A.1.6: functorial action on presheaf maps. -/
def alphaToCompactMap {F G : OpenModule R X} (u : F.Hom G) :
    (alphaToCompact F).Hom (alphaToCompact G) where
  app K := aroundStalkMap u K.unop.1
  naturality := by
    intro K L i
    exact aroundRes_stalkMap u (show L.unop.1 ⊆ K.unop.1 from leOfHom i.unop)

theorem alphaToCompactMap_id (F : OpenModule R X) :
    alphaToCompactMap (𝟙 F.diagram) = 𝟙 (alphaToCompact F).diagram := by
  apply NatTrans.ext
  funext K
  exact aroundStalkMap_id F K.unop.1

theorem alphaToCompactMap_comp {F G H : OpenModule R X} (u : F.Hom G) (v : G.Hom H) :
    alphaToCompactMap (u ≫ v) = alphaToCompactMap u ≫ alphaToCompactMap v := by
  apply NatTrans.ext
  funext K
  exact aroundStalkMap_comp u v K.unop.1

/-- Singleton case (A.1.2): at a singleton compact set the compact-set diagram of
`F` is the open stalk `openStalk F x`. -/
theorem alphaToCompact_singleton (F : OpenModule R X) (x : X) :
    compactStalk (alphaToCompact F) x = openStalk F x := rfl

theorem alphaToCompactMap_singleton {F G : OpenModule R X} (u : F.Hom G) (x : X) :
    (alphaToCompactMap u).app (op ⟨{x}, isCompact_singleton⟩) = aroundStalkMap u {x} := rfl

/-- Empty case (A.1.2): the construction applies verbatim to the empty compact
set, no nonemptiness assumption enters. -/
theorem alphaToCompact_empty (F : OpenModule R X) :
    (alphaToCompact F).obj ⟨∅, isCompact_empty⟩ = aroundSections F (∅ : Set X) := rfl

end ImplicitAtlas.Full.HA

end
