import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.TwoChartCone

/-!
# Pardon §2.3.4, (2.3.13)–(2.3.16): the pushforward on the two-chart cone

The mapping cone of (2.3.12) carries an evident map to the relative chains of
`E_α ⊕ E_β` (Pardon, p.23): pushforward on the three factors on the right-hand
side (the components (2.3.13)–(2.3.16) of the arrow (2.3.12)) and zero on the
left-hand side. In this project the arrow (2.3.12) is `pairArrow` and the
global push is `atlasTwoPush`. By card D38 (`rfl`), `atlasTwoPush` is
definitionally the abstract two-chart push `twoConePush`, so the formula is
exactly the pair of lemmas `twoConePush_right` / `twoConePush_left` from
`Specs/TwoChartCone.lean`.
-/

open CategoryTheory CategoryTheory.Limits

noncomputable section

namespace ImplicitAtlas.PhaseOne

/-- Pardon §2.3.4, (2.3.13)–(2.3.16) and p.23: the global push `atlasTwoPush`
is the triple obstruction projection `twoProjection` on the shifted summand of
the mapping cone of (2.3.12) and vanishes on the unshifted summand.
The hypothesis `Proto A` is not needed, since the formula is definitional. -/
theorem pairPushFormula {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {d : ℤ} (A : Atlas X Bool d) (_h : Proto A) : PairPushFormula A := by
  refine ⟨?_, ?_⟩
  · exact twoConePush_right (pairCoord A false) (pairCoord A true) (pairP A) (pairQ A)
      (pairU A) (pairV A) (pairHU A) (pairHV A) (pairShift A)
  · exact twoConePush_left (pairCoord A false) (pairCoord A true) (pairP A) (pairQ A)
      (pairU A) (pairV A) (pairHU A) (pairHV A) (pairShift A)

end ImplicitAtlas.PhaseOne
