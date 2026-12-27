import ImplicitAtlas.Specs.Full.SA.SteenrodAndComparisonStatement
import ImplicitAtlas.Impl.Full.SA.NeighborhoodShadow.Assembly

/-! (5.0.1)–(5.0.2): the window shadow, assembled from the polyhedral comparison and the
cofinality of polyhedral neighborhoods. -/

noncomputable section
open CategoryTheory
open scoped Manifold ContDiff

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Windows

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

theorem steenrod_comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (f : C(X,Y)) (g : C(Y,Z)) (d : ℤ) (z : SteenrodH ℚ X d) :
    steenrodPushH ℚ g d (steenrodPushH ℚ f d z) = steenrodPushH ℚ (g.comp f) d z := by
  rw [steenrodPushH_comp]
  rfl

/-- Pushing a polyhedral route along a map of polyhedra. -/
theorem route_push (hc : PolyhedralComparisonStatement) {X Y K L U W : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace K] [TopologicalSpace L]
    [TopologicalSpace U] [TopologicalSpace W] (h : FinitePolyhedron K) (k : FinitePolyhedron L)
    (d : ℕ) (i : C(X,K)) (j : C(K,U)) (a : C(Y,L)) (b : C(L,W)) (f : C(X,Y)) (φ : C(K,L))
    (g : C(U,W)) (hi : φ.comp i = a.comp f) (hj : g.comp j = b.comp φ)
    (z : SteenrodH ℚ X d) :
    VFC.push d g (VFC.push d j (polyhedralImage K h d (steenrodPushH ℚ i d z))) =
      VFC.push d b (polyhedralImage L k d (steenrodPushH ℚ a d (steenrodPushH ℚ f d z))) := by
  rw [← VFC.push_comp, hj, VFC.push_comp]
  refine congrArg (VFC.push d b) ?_
  rw [← hc.2.1 K L h k d φ, steenrod_comp, steenrod_comp, hi]

theorem independence (hc : PolyhedralComparisonStatement) {B : Type} [TopologicalSpace B]
    (cof : PolyhedraCofinal B) (d : ℕ) (S : Set B) (z : SteenrodH ℚ ↥S d) :
    WindowIndependence d S z := by
  intro W K L h k i j a b
  haveI : CompactSpace ↥K := (hc.1 ↥K h).1
  haveI : CompactSpace ↥L := (hc.1 ↥L k).1
  have hKL : IsCompact (K ∪ L) :=
    (isCompact_iff_compactSpace.2 inferInstance).union (isCompact_iff_compactSpace.2 inferInstance)
  obtain ⟨M, hM, -, hint, hMW⟩ := cof (K ∪ L) hKL ⟨W.val, W.property.1, Set.union_subset j b⟩
  have hKM : K ⊆ M := Set.subset_union_left.trans (hint.trans interior_subset)
  have hLM : L ⊆ M := Set.subset_union_right.trans (hint.trans interior_subset)
  have key : ∀ (N : Set B) (n : FinitePolyhedron ↥N) (p : S ⊆ N) (q : N ⊆ W.val) (r : N ⊆ M),
      throughPolyhedron d S z W N n p q =
        throughPolyhedron d S z W M hM (p.trans r) hMW := by
    intro N n p q r
    have h1 := route_push hc n hM d (VFC.incl p) (VFC.incl q) (VFC.incl (p.trans r))
      (VFC.incl hMW) (ContinuousMap.id ↥S) (VFC.incl r) (ContinuousMap.id ↥W.val) rfl rfl z
    rw [VFC.push_id, steenrodPushH_id] at h1
    exact h1
  rw [key K h i j hKM, key L k a b hLM]

theorem naturality (hc : PolyhedralComparisonStatement) {B : Type} [TopologicalSpace B]
    (cofB : PolyhedraCofinal B) {D : Type} [TopologicalSpace D] (cofD : PolyhedraCofinal D)
    (d : ℕ) (S : Set B) (hS : IsCompact S) (T : Set D) (hT : IsCompact T) :
    WindowNaturality d S T := by
  intro f U W g hg z v w hv hw
  obtain ⟨K, hK, hKc, hint, hKU⟩ := cofB S hS U
  have hSK : S ⊆ K := hint.trans interior_subset
  let gK : C(↥K, D) := ⟨fun x => (g (VFC.incl hKU x)).val,
    continuous_subtype_val.comp (g.continuous.comp (VFC.incl hKU).continuous)⟩
  haveI : CompactSpace ↥K := isCompact_iff_compactSpace.1 hKc
  have hgK : IsCompact (T ∪ Set.range gK) := hT.union (isCompact_range gK.continuous)
  have hsub : T ∪ Set.range gK ⊆ W.val := by
    refine Set.union_subset W.property.2 ?_
    rintro _ ⟨x, rfl⟩
    exact (g (VFC.incl hKU x)).property
  obtain ⟨L, hL, -, hintL, hLW⟩ := cofD _ hgK ⟨W.val, W.property.1, hsub⟩
  have hTL : T ⊆ L := Set.subset_union_left.trans (hintL.trans interior_subset)
  have hgL : ∀ x, gK x ∈ L := fun x =>
    interior_subset (hintL (Or.inr ⟨x, rfl⟩))
  let φ : C(↥K, ↥L) := ⟨fun x => ⟨gK x, hgL x⟩, gK.continuous.subtype_mk _⟩
  have hi : φ.comp (VFC.incl hSK) = (VFC.incl hTL).comp f := by
    ext x
    have h := congrArg Subtype.val (ContinuousMap.congr_fun hg x)
    exact h
  have hj : g.comp (VFC.incl hKU) = (VFC.incl hLW).comp φ := by
    ext x
    rfl
  rw [hv U K hK hSK hKU, hw W L hL hTL hLW]
  exact route_push hc hK hL d _ _ _ _ f φ g hi hj z

theorem proved :
    PolyhedralComparisonStatement →
    (∀ (B : Type) [TopologicalSpace B] [T2Space B] [SecondCountableTopology B] [CompactSpace B]
      (n : ℕ) [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B], PolyhedraCofinal B) →
    ∀ (B : Type) [TopologicalSpace B] [T2Space B] [SecondCountableTopology B] [CompactSpace B]
      (n : ℕ) [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B],
      ∀ S : Set B, IsCompact S → ∀ d : ℕ,
        (∀ z : SteenrodH ℚ ↥S d, WindowIndependence d S z ∧ WindowCompatibility d S z ∧
          ∃! v : VFC.LocalClass d S, IsWindowShadow d S z v) ∧
        ∀ (D : Type) [TopologicalSpace D] [T2Space D] [SecondCountableTopology D] [CompactSpace D]
          (m : ℕ) [ChartedSpace (VFC.Rn m) D] [IsManifold 𝓘(ℝ, VFC.Rn m) ∞ D],
          ∀ T : Set D, IsCompact T → WindowNaturality d S T := by
  intro hc cof B _ _ _ _ n _ _ S hS d
  refine ⟨fun z => ?_, fun D _ _ _ _ m _ _ T hT => ?_⟩
  · have hi := independence hc (cof B n) d S z
    exact ⟨hi, windowCompatibility_of_independence hi,
      windowShadow_of_cofinal_independent (cof B n) hS hi⟩
  · exact naturality hc (cof B n) (cof D m) d S hS T hT

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Windows
end
