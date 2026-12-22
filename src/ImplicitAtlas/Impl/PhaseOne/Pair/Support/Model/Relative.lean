import ImplicitAtlas.Specs.PhaseOne

/-!
# Identity maps between relative chain complexes

Relative chains `relativeChains A` of a pair `(X, A)` and the maps induced by the identity of `X`
(`A ⊆ B`) used to cut supports: they are epimorphisms, compatible with maps of pairs, and
the cut `cut B S` is an isomorphism when `Sᶜ ⊆ B`.
-/

open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace ImplicitAtlas.PhaseOne.PairModel

section Relative
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem relativeπ_relativeMap_id (A B : Set X) (h : Set.MapsTo (ContinuousMap.id X) A B) :
    relativeπ A ≫ relativeMap A B (ContinuousMap.id X) h = relativeπ B := by
  rw [relativeMap_comm]
  change VFC.chainsQ.map (𝟙 (TopCat.of X)) ≫ relativeπ B = relativeπ B
  rw [CategoryTheory.Functor.map_id, Category.id_comp]

theorem relativeMap_id (A : Set X) (h : Set.MapsTo (ContinuousMap.id X) A A) :
    relativeMap A A (ContinuousMap.id X) h = 𝟙 _ := by
  apply (cancel_epi (relativeπ A)).mp
  rw [relativeπ_relativeMap_id, Category.comp_id]

instance epi_relativeMap_id (A B : Set X) (h : Set.MapsTo (ContinuousMap.id X) A B) :
    Epi (relativeMap A B (ContinuousMap.id X) h) :=
  epi_of_epi_fac (relativeπ_relativeMap_id A B h)

/-- A map of pairs commutes with the identity maps shrinking the supports. -/
theorem relativeMap_id_comm (A A' : Set X) (B B' : Set Y) (j : C(X, Y))
    (h1 : Set.MapsTo j A B) (h2 : Set.MapsTo (ContinuousMap.id Y) B B')
    (h3 : Set.MapsTo (ContinuousMap.id X) A A') (h4 : Set.MapsTo j A' B') :
    relativeMap A B j h1 ≫ relativeMap B B' (ContinuousMap.id Y) h2 =
      relativeMap A A' (ContinuousMap.id X) h3 ≫ relativeMap A' B' j h4 := by
  rw [relativeMap_comp, relativeMap_comp]
  exact relativeMap_congr _ _ rfl _ _

/-- The cut `cut B S` commutes with maps of pairs compatible with the supports. -/
theorem relativeMap_cut_comm (B S : Set X) (B' S' : Set Y) (j : C(X, Y))
    (h1 : Set.MapsTo j B B') (h2 : Set.MapsTo j (B ∪ Sᶜ) (B' ∪ S'ᶜ)) :
    relativeMap B B' j h1 ≫ cut B' S' = cut B S ≫ relativeMap (B ∪ Sᶜ) (B' ∪ S'ᶜ) j h2 :=
  relativeMap_id_comm B (B ∪ Sᶜ) B' (B' ∪ S'ᶜ) j h1 _ _ h2

/-- Cutting twice: the cut to a larger support followed by the identity to a smaller one. -/
theorem cut_comp_id (B S S' : Set X) (h : Set.MapsTo (ContinuousMap.id X) (B ∪ Sᶜ) (B ∪ S'ᶜ)) :
    cut B S ≫ relativeMap (B ∪ Sᶜ) (B ∪ S'ᶜ) (ContinuousMap.id X) h = cut B S' := by
  unfold cut
  rw [relativeMap_comp]
  exact relativeMap_congr _ _ rfl _ _

/-- The cut is an isomorphism when the removed set is already inside the support set. -/
theorem isIso_cut (B S : Set X) (h : Sᶜ ⊆ B) : IsIso (cut B S) := by
  have h1 : Set.MapsTo (ContinuousMap.id X) (B ∪ Sᶜ) B := fun x hx => by
    rcases hx with hx | hx
    · exact hx
    · exact h hx
  refine ⟨⟨relativeMap (B ∪ Sᶜ) B (ContinuousMap.id X) h1, ?_, ?_⟩⟩
  · unfold cut
    rw [relativeMap_comp, ← relativeMap_id B (fun _ hx => hx)]
    exact relativeMap_congr _ _ rfl _ _
  · unfold cut
    rw [relativeMap_comp, ← relativeMap_id (B ∪ Sᶜ) (fun _ hx => hx)]
    exact relativeMap_congr _ _ rfl _ _

end Relative

end ImplicitAtlas.PhaseOne.PairModel
end
