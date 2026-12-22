import ImplicitAtlas.Specs.Full.SA.NeighborhoodShadow

/-! The window assembly step of roadmap §7, separated from the geometric
cofinality and finite-polyhedron comparison theorems. -/
noncomputable section
namespace ImplicitAtlas.Full.SA

variable {B : Type} [TopologicalSpace B] {S : Set B} {d : ℕ} {z : SteenrodH ℚ ↥S d}

/-- Once the image is independent of the intermediate polyhedron, arbitrary
windowwise choices are compatible by ordinary singular functoriality. -/
theorem windowCompatibility_of_independence (hi : WindowIndependence d S z) :
    WindowCompatibility d S z := by
  intro a ha U W h
  obtain ⟨K,hK,i,j,hU⟩ := ha U
  obtain ⟨L,hL,k,l,hW⟩ := ha W
  rw [hU, hW, ← hi W K L hK hL i (j.trans h) k l]
  exact (VFC.push_comp d (VFC.incl j) (VFC.incl h)
    (polyhedralImage ↥K hK d (steenrodPushH ℚ (VFC.incl i) d z))).symm

/-- Assembly into the inverse limit uses no finite-type assumption on open sets. -/
theorem windowShadow_of_cofinal_independent (hc : PolyhedraCofinal B)
    (hS : IsCompact S) (hi : WindowIndependence d S z) :
    ∃! v : VFC.LocalClass d S, IsWindowShadow d S z v := by
  have choices : ∀ W : VFC.Windows S,
      ∃ K : Set B, FinitePolyhedron ↥K ∧ S ⊆ K ∧ K ⊆ W.val := by
    intro W
    obtain ⟨K,hK,_,i,j⟩ := hc S hS W
    exact ⟨K,hK,i.trans interior_subset,j⟩
  choose K hK i j using choices
  let a := fun W => throughPolyhedron d S z W (K W) (hK W) (i W) (j W)
  have ha : VFC.Compatible d S a :=
    windowCompatibility_of_independence hi a fun W => ⟨K W,hK W,i W,j W,rfl⟩
  refine ⟨⟨a,ha⟩, ?_, ?_⟩
  · intro W L hL k l
    exact hi W (K W) L (hK W) hL (i W) (j W) k l
  · intro w hw
    apply Subtype.ext
    funext W
    exact hw W (K W) (hK W) (i W) (j W)

end ImplicitAtlas.Full.SA
end
