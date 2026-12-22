import ImplicitAtlas.Specs.Full.HA.NeighborhoodRestriction

/-! Pardon, Definition A.3.5(i), p. 119. The presheaf used before sheafification
is indexed by all open neighborhoods of the image of each open set. -/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

noncomputable section
namespace ImplicitAtlas.Full.HA

variable {R X Y : Type} [CommRing R] [TopologicalSpace X] [TopologicalSpace Y]

/-- Presheaf inverse image. Every neighborhood of the larger image is also
a neighborhood of the smaller one, giving the contravariant restriction. -/
def rawInverseOpen (f : C(X,Y)) (F : OpenModule R Y) : OpenModule R X where
  obj U := aroundSections F (f '' U.1)
  res U V h := aroundRes F (Set.image_mono (show V.1 ⊆ U.1 from h))
  res_id U := aroundRes_id F (f '' U.1)
  res_comp U V W h k := aroundRes_comp F
    (Set.image_mono (show V.1 ⊆ U.1 from h)) (Set.image_mono (show W.1 ⊆ V.1 from k))

theorem rawInverseOpen_obj (f : C(X,Y)) (F : OpenModule R Y) (U : Opens X) :
    (rawInverseOpen f F).obj U = aroundSections F (f '' U.1) := rfl

theorem rawInverseOpen_res (f : C(X,Y)) (F : OpenModule R Y) {U V : Opens X} (h : V ≤ U) :
    (rawInverseOpen f F).res U V h =
      aroundRes F (Set.image_mono (show V.1 ⊆ U.1 from h)) := rfl

/-- Apply a presheaf morphism to sections on each open neighborhood. -/
def rawInverseOpenMap (f : C(X,Y)) {F G : OpenModule R Y} (u : F.Hom G) :
    (rawInverseOpen f F).Hom (rawInverseOpen f G) where
  app U := aroundStalkMap u (f '' U.unop.1)
  naturality := by
    intro U V i
    exact aroundRes_stalkMap u
      (Set.image_mono (show V.unop.1 ⊆ U.unop.1 from leOfHom i.unop))

theorem rawInverseOpenMap_app (f : C(X,Y)) {F G : OpenModule R Y} (u : F.Hom G)
    (U : Opens X) :
    (rawInverseOpenMap f u).app (op U) = aroundStalkMap u (f '' U.1) := rfl

theorem rawInverseOpenMap_id (f : C(X,Y)) (F : OpenModule R Y) :
    rawInverseOpenMap f (𝟙 F.diagram) = 𝟙 (rawInverseOpen f F).diagram := by
  apply NatTrans.ext
  funext U
  exact aroundStalkMap_id F (f '' U.unop.1)

theorem rawInverseOpenMap_comp (f : C(X,Y)) {F G H : OpenModule R Y}
    (u : F.Hom G) (v : G.Hom H) :
    rawInverseOpenMap f (u ≫ v) = rawInverseOpenMap f u ≫ rawInverseOpenMap f v := by
  apply NatTrans.ext
  funext U
  exact aroundStalkMap_comp u v (f '' U.unop.1)

end ImplicitAtlas.Full.HA
end
