import ImplicitAtlas.Specs.Full.GW.MarkedNodes

/-!
# `C` is compact Hausdorff (GW02)

Proof of `ImplicitAtlas.Full.GW.CurveTopologyStatement`: for a compact nodal Riemann surface
presented by its normalization `ν : C̃ → C`, the curve `C` is compact and Hausdorff.

* compactness: `C` is a continuous image of the compact space `C̃`;
* `ν` is a closed map: for closed `F ⊆ C̃` the saturation `ν⁻¹(ν F)` is `F` together with finitely
  many branch points, hence closed, and `ν` is a quotient map;
* Hausdorff: the fibres of two distinct points of `C` are disjoint finite sets of the compact
  Hausdorff space `C̃`; separate them by open sets `U₁, U₂` and use the open sets
  `C \ ν(C̃ \ Uᵢ)` of `C`.
-/

noncomputable section

namespace ImplicitAtlas.Full.GW

namespace NodalCurve

variable (Γ : NodalCurve)

/-- Every fibre of the normalization map is finite. -/
theorem fibre_finite (c : Γ.C) : (Γ.ν ⁻¹' {c}).Finite := by
  by_cases hc : c ∈ Γ.nodes
  · exact Set.finite_of_ncard_ne_zero (by rw [Γ.fibre_ncard_of_mem_nodes hc]; norm_num)
  · exact Set.finite_of_ncard_ne_zero (by rw [Γ.fibre_ncard_of_not_mem_nodes hc]; norm_num)

/-- Only finitely many points of the normalization lie over nodes. -/
theorem branchPoints_finite : Γ.branchPoints.Finite := by
  have hsub : Γ.branchPoints ⊆ Γ.ν ⁻¹' Γ.nodes := fun a ⟨b, hne, hab⟩ =>
    ⟨a, b, hne, rfl, hab.symm⟩
  exact (Set.Finite.preimage' Γ.nodes_finite fun c _ => Γ.fibre_finite c).subset hsub

/-- The normalization map is a closed map. -/
theorem isClosedMap_ν : IsClosedMap Γ.ν := by
  intro F hF
  refine Γ.isQuotientMap.isClosed_preimage.1 ?_
  have h : Γ.ν ⁻¹' (Γ.ν '' F) = F ∪ (Γ.ν ⁻¹' (Γ.ν '' F) ∩ Γ.branchPoints) := by
    ext x
    constructor
    · intro hx
      by_cases hxF : x ∈ F
      · exact Or.inl hxF
      · obtain ⟨a, haF, hax⟩ := hx
        refine Or.inr ⟨⟨a, haF, hax⟩, a, ?_, hax.symm⟩
        intro hxa
        exact hxF (by rw [hxa]; exact haF)
    · rintro (hx | ⟨hx, -⟩)
      · exact ⟨x, hx, rfl⟩
      · exact hx
  rw [h]
  exact hF.union ((Γ.branchPoints_finite.subset Set.inter_subset_right).isClosed)

/-- `C` is compact. -/
theorem compactSpace_C : CompactSpace Γ.C :=
  ⟨by
    have h := isCompact_range Γ.isQuotientMap.continuous
    rwa [Set.range_eq_univ.2 Γ.ν_surjective] at h⟩

/-- `C` is Hausdorff. -/
theorem t2Space_C : T2Space Γ.C := by
  refine ⟨fun c₁ c₂ hne => ?_⟩
  have hdisj : Disjoint (Γ.ν ⁻¹' {c₁}) (Γ.ν ⁻¹' {c₂}) := by
    rw [Set.disjoint_left]
    intro x h1 h2
    have h1' : Γ.ν x = c₁ := h1
    have h2' : Γ.ν x = c₂ := h2
    exact hne (h1'.symm.trans h2')
  obtain ⟨U₁, U₂, hU₁, hU₂, hs₁, hs₂, hU⟩ :=
    SeparatedNhds.of_isCompact_isCompact (Γ.fibre_finite c₁).isCompact
      (Γ.fibre_finite c₂).isCompact hdisj
  have hopen : ∀ U : Set Γ.N, IsOpen U → IsOpen (Γ.ν '' Uᶜ)ᶜ := fun U hU =>
    (Γ.isClosedMap_ν _ hU.isClosed_compl).isOpen_compl
  have hmem : ∀ (c : Γ.C) (U : Set Γ.N), Γ.ν ⁻¹' {c} ⊆ U → c ∈ (Γ.ν '' Uᶜ)ᶜ := by
    rintro c U hsub ⟨x, hxU, hxc⟩
    exact hxU (hsub hxc)
  refine ⟨(Γ.ν '' U₁ᶜ)ᶜ, (Γ.ν '' U₂ᶜ)ᶜ, hopen U₁ hU₁, hopen U₂ hU₂, hmem c₁ U₁ hs₁,
    hmem c₂ U₂ hs₂, ?_⟩
  rw [Set.disjoint_left]
  intro c h1 h2
  obtain ⟨x, rfl⟩ := Γ.ν_surjective c
  have hx1 : x ∈ U₁ := by
    by_contra hx
    exact h1 ⟨x, hx, rfl⟩
  have hx2 : x ∈ U₂ := by
    by_contra hx
    exact h2 ⟨x, hx, rfl⟩
  exact Set.disjoint_left.1 hU hx1 hx2

end NodalCurve

/-- **`C` is a compact Hausdorff space.**  This proves `CurveTopologyStatement`. -/
theorem curveTopologyStatement : CurveTopologyStatement :=
  fun Γ => ⟨Γ.compactSpace_C, Γ.t2Space_C⟩

end ImplicitAtlas.Full.GW

end
