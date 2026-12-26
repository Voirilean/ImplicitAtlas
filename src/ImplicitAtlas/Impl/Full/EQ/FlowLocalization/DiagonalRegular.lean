import ImplicitAtlas.Specs.Full.FA.DegenerateDescent

/-!
# The premise `DegenerateDiagonalRegular` of the Section 8 localization and MF descent statements

It excludes a coherent orientation vanishing on a diagonal space over a degenerate edge (with
`ω = 0` the degenerate edges cannot act by the identity), and it supplies the regularity and
orientation data asked for by `DegenerateSystemConditions`, so the two premises are compatible.
-/

noncomputable section
namespace ImplicitAtlas.Full.EQ
namespace FlowLocalization

variable {X : FA.SimpBase.{0}} {P : FA.Generators.{0, 0} X.toSemiBase} {H : Type} [Group H]
  {E : FA.EquivariantFlowCategoryDiagram X.toSemiBase P H}
  {A : FA.EquivariantCornerAtlas E} {ω : FA.CornerAtlas.EquivariantCoherentOrientation E A}

/-- Under diagonal regularity `ω` does not vanish at any point of a diagonal space over a
degenerate edge. -/
theorem omega_ne_zero_of_diagonalRegular (h : FA.DegenerateDiagonalRegular E A ω)
    (v : X.cell 0) (p : P.gen v) (hs : E.X.Supp (FA.diagTriple v p))
    (x : FA.CornerSpace E.toFlowCategoryDiagram (FA.diagTriple v p)
      (FA.FModule.Strata.top E.X (FA.diagTriple v p) hs)) :
    ω.ω (FA.diagTriple v p) hs x ≠ 0 := by
  intro h0
  obtain ⟨φ, hφ⟩ := (h.2 v p).2.2.2 hs x
  rw [h0, map_zero] at hφ
  exact zero_ne_one hφ

/-- Diagonal regularity yields the data of `DegenerateSystemConditions` on every completely
degenerate system. -/
theorem degenerateSystemConditions_of_diagonalRegular (h : FA.DegenerateDiagonalRegular E A ω)
    (R : Type) [One R] (v : X.cell 0) :
    ∃ (reg : ∀ p : P.gen v, Set (FA.degenerateFlowSpace E (FA.degenerateSimplex X v)
          (FA.degenerateSimplex_vertex X v) (FA.degenerateSimplex_lastVertex X v) 1 p p))
      (orient : ∀ p : P.gen v, FA.degenerateFlowSpace E (FA.degenerateSimplex X v)
          (FA.degenerateSimplex_vertex X v) (FA.degenerateSimplex_lastVertex X v) 1 p p → R),
      FA.DegenerateSystemConditions E (FA.degenerateSimplex X v)
        (FA.degenerateSimplex_vertex X v) (FA.degenerateSimplex_lastVertex X v) R reg orient := by
  refine ⟨fun _ => Set.univ, fun _ _ => 1, fun p => ?_, h.1 v⟩
  have e : FA.degenerateFlowSpace E (FA.degenerateSimplex X v)
      (FA.degenerateSimplex_vertex X v) (FA.degenerateSimplex_lastVertex X v) 1 p p =
      ↥(E.X.obj (FA.diagTriple v p)) := by
    unfold FA.degenerateFlowSpace FA.FModule.space
    rw [dif_pos (Or.inl Nat.one_pos)]
    rfl
  have hp := h.2 v p
  refine ⟨?_, ?_, rfl, fun _ => rfl⟩
  · rw [e]; exact hp.1
  · rw [e]; exact hp.2.1

end FlowLocalization
end ImplicitAtlas.Full.EQ
end
