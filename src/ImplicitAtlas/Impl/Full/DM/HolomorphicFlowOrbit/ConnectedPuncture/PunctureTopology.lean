import Mathlib

/-! A connected open set stays connected after removing a point which has an open neighbourhood
whose punctured version is a connected part of the set. -/

namespace ImplicitAtlas.Full.DM.Impl.HolomorphicFlowOrbit.ConnectedPuncture.PunctureTopology

theorem isConnected_diff_singleton {X : Type} [TopologicalSpace X] [T1Space X] {Y D : Set X} {p : X}
    (hY : IsConnected Y) (hYopen : IsOpen Y) (hp : p ∈ Y) (hD : IsOpen D) (hpD : p ∈ D)
    (hsub : D \ {p} ⊆ Y) (hDp : IsConnected (D \ {p})) : IsConnected (Y \ {p}) := by
  have hsubA : D \ {p} ⊆ Y \ {p} := fun x hx => ⟨hsub hx, hx.2⟩
  refine ⟨hDp.nonempty.mono hsubA, ?_⟩
  have key : ∀ U V : Set X, IsOpen U → IsOpen V → Y \ {p} ⊆ U ∪ V →
      (Y \ {p}) ∩ (U ∩ V) = ∅ → (D \ {p}) ∩ U = ∅ → (Y \ {p}) ∩ U = ∅ := by
    intro U V hU hV hcov hdisj hDU
    rw [← Set.not_nonempty_iff_eq_empty]
    rintro ⟨a, haY, haU⟩
    have hWo : IsOpen ((Y ∩ U) \ {p}) := (hYopen.inter hU).sdiff isClosed_singleton
    have hto : IsOpen ((Y ∩ V) \ {p} ∪ D ∩ Y) :=
      ((hYopen.inter hV).sdiff isClosed_singleton).union (hD.inter hYopen)
    have hcover : Y ⊆ ((Y ∩ V) \ {p} ∪ D ∩ Y) ∪ (Y ∩ U) \ {p} := by
      intro y hy
      by_cases h : y = p
      · exact Or.inl (Or.inr ⟨h ▸ hpD, hy⟩)
      · rcases hcov ⟨hy, h⟩ with hu | hv
        · exact Or.inr ⟨⟨hy, hu⟩, h⟩
        · exact Or.inl (Or.inl ⟨⟨hy, hv⟩, h⟩)
    obtain ⟨z, -, hzt, ⟨-, hzU⟩, hzp⟩ :=
      hY.isPreconnected _ _ hto hWo hcover ⟨p, hp, Or.inr ⟨hpD, hp⟩⟩
        ⟨a, haY.1, ⟨haY.1, haU⟩, haY.2⟩
    rcases hzt with ⟨⟨hzY, hzV⟩, -⟩ | ⟨hzD, -⟩
    · exact Set.eq_empty_iff_forall_not_mem.1 hdisj z ⟨⟨hzY, hzp⟩, hzU, hzV⟩
    · exact Set.eq_empty_iff_forall_not_mem.1 hDU z ⟨⟨hzD, hzp⟩, hzU⟩
  intro U V hU hV hcov hA hB
  by_contra hne
  have hdisj : (Y \ {p}) ∩ (U ∩ V) = ∅ := Set.not_nonempty_iff_eq_empty.1 hne
  have side : (D \ {p}) ∩ U = ∅ ∨ (D \ {p}) ∩ V = ∅ := by
    by_contra h
    rw [not_or] at h
    obtain ⟨x, hx, hxUV⟩ := hDp.isPreconnected U V hU hV (hsubA.trans hcov)
      (Set.nonempty_iff_ne_empty.2 h.1) (Set.nonempty_iff_ne_empty.2 h.2)
    exact hne ⟨x, hsubA hx, hxUV⟩
  rcases side with h | h
  · exact (Set.nonempty_iff_ne_empty.1 hA) (key U V hU hV hcov hdisj h)
  · exact (Set.nonempty_iff_ne_empty.1 hB)
      (key V U hV hU (Set.union_comm U V ▸ hcov) (Set.inter_comm U V ▸ hdisj) h)

end ImplicitAtlas.Full.DM.Impl.HolomorphicFlowOrbit.ConnectedPuncture.PunctureTopology
