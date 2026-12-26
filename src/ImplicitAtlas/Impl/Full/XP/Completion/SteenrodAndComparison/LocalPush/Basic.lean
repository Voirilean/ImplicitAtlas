import ImplicitAtlas.Specs.Full.SA.SteenrodAndComparisonStatement

/-!
# Pardon Def. A.9.11 · pushforward of local systems

Pardon, arXiv:1309.2370v6, Def. A.9.11, pp. 132–133: the coordinate criterion for a commuting
square of transport chain maps, existence of a lift from fibre data, independence of the choices
on empty pieces and compatibility with composition.

Everything reduces to the composition and agreement laws of `transportChainMap`.
-/

open CategoryTheory

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.LocalPush

open ImplicitAtlas ImplicitAtlas.Full.SA

variable (R : Type) [CommRing R]

/-- A nerve arrow sends the vertices of an edge to vertices of an edge. -/
theorem edge_image {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {P : Pieces X}
    {Q : Pieces Y} (a : NerveArrow P Q) (v w : ↥P.parts)
    (h : (closure v.val ∩ closure w.val).Nonempty) :
    (closure (a.vertex v).val ∩ closure (a.vertex w).val).Nonempty := by
  classical
  obtain ⟨x, hv, hw⟩ := h
  have hn : 0 < ({v, w} : Finset ↥P.parts).card :=
    Finset.card_pos.mpr ⟨v, Finset.mem_insert_self _ _⟩
  let S : nerveFaces P (({v, w} : Finset ↥P.parts).card - 1) :=
    ⟨{v, w}, by omega, x, fun c hc => by
      rcases Finset.mem_insert.mp hc with rfl | hc
      · exact hv
      · rw [Finset.mem_singleton.mp hc]
        exact hw⟩
  obtain ⟨y, hy⟩ := a.face S
  exact ⟨y, hy v (Finset.mem_insert_self _ _),
    hy w (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩

/-- Composition of coefficient changes. -/
def compMap {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {P : Pieces X} {Q : Pieces Y} {U : Pieces Z} {a : NerveArrow P Q} {b : NerveArrow Q U}
    {F : NerveTransport R P} {G : NerveTransport R Q} {H : NerveTransport R U}
    (u : TransportMap a F G) (v : TransportMap b G H) : TransportMap (a.comp b) F H where
  app x := u.app x ≫ v.app (a.vertex x)
  naturality x y h k := by
    have k' := edge_image a x y h
    show (F.edge x y h).hom ≫ u.app y ≫ v.app (a.vertex y) =
      (u.app x ≫ v.app (a.vertex x)) ≫
        (H.edge (b.vertex (a.vertex x)) (b.vertex (a.vertex y)) k).hom
    rw [← Category.assoc, u.naturality x y h k', Category.assoc,
      v.naturality (a.vertex x) (a.vertex y) k' k, ← Category.assoc]

theorem transportSquare : TransportSquareStatement R := by
  intro X Y _ _ P' P Q' Q a b α β F' F G' G u v p q h hyp
  have e1 : transportChainMap R (compMap R u q) =
      transportChainMap R u ≫ transportChainMap R q :=
    transportChainMap_comp_comp R u q (compMap R u q) (fun _ => rfl)
  have e2 : transportChainMap R (compMap R p v) =
      transportChainMap R p ≫ transportChainMap R v :=
    transportChainMap_comp_comp R p v (compMap R p v) (fun _ => rfl)
  rw [← e1, ← e2]
  refine transportChainMap_agree R (compMap R u q) (compMap R p v) (fun x hx => h x hx) ?_
  intro x hx
  show u.app x ≫ q.app (a.vertex x) = (p.app x ≫ v.app (α.vertex x)) ≫ eqToHom _
  rw [← hyp x hx]
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

theorem liftExistence : LocalLiftExistenceStatement R := by
  intro X Y _ _ A B src arrow g hedge href
  refine ⟨fun Q => ⟨g Q, hedge Q⟩, ?_, fun _ _ => rfl⟩
  intro Q Q' h
  refine transportSquare R (A.step (src.mono h)) (B.step h) ⟨g Q', hedge Q'⟩ ⟨g Q, hedge Q⟩
    (fun x hx => (href h x hx).choose) ?_
  intro x hx
  exact (href h x hx).choose_spec

theorem pushIndependent : LocalPushIndependentStatement R := by
  intro X Y _ _ A B f src a b hyp
  have hc : a.comparison R = b.comparison R := by
    apply InverseComplex.Hom.ext
    funext Q
    exact transportChainMap_agree R (a.push Q) (b.push Q) (fun x hx => (hyp Q x hx).choose)
      (fun x hx => (hyp Q x hx).choose_spec)
  show (localNerveSystem R A).alongMap src (a.comparison R) =
    (localNerveSystem R A).alongMap src (b.comparison R)
  rw [hc]

theorem pushComp : LocalPushCompStatement R := by
  intro X Y Z _ _ _ A B C f g u v a b c hyp
  have hc : c.comparison R = ((a.comparison R).reindex v).comp (b.comparison R) := by
    apply InverseComplex.Hom.ext
    funext W
    exact hyp W
  show (localNerveSystem R A).alongMap (u.comp v) (c.comparison R) =
    (localNerveSystem R A).alongMap u (a.comparison R) ≫
      (localNerveSystem R B).alongMap v (b.comparison R)
  rw [hc]
  exact InverseComplex.alongMap_comp R _ u _ v _

theorem proved :
    TransportSquareStatement ℚ ∧ LocalLiftExistenceStatement ℚ ∧
      LocalPushIndependentStatement ℚ ∧ LocalPushCompStatement ℚ :=
  ⟨transportSquare ℚ, liftExistence ℚ, pushIndependent ℚ, pushComp ℚ⟩

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.LocalPush
end
