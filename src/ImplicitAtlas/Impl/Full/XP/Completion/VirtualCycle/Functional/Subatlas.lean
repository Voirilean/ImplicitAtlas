import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional.Subatlas.Restrict
/-!
Pardon, arXiv:1309.2370v6, Definition 5.1.1, Lemmas 5.2.1 and 5.2.6 and (5.1.2): existence and
uniqueness of `[X]^vir`, invariance under passage to a covering subatlas, computation by the
empty subatlas when `X` is regular, and compatibility with enlargement.

Invariance under a subatlas `S` uses the enlargement comparison with `S` itself: a valid
restriction to `S` forces `S` to cover, so the finite formula for `S` reindexes to the finite
formula of `A|_S` for all of `S`, and finite formulas for a fixed subatlas are unique.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA
open ImplicitAtlas.Impl.Full.XP.Completion

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 1000000

/-- The four statements of the card. -/
theorem subatlasStatements :
    ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (ι : Type) [DecidableEq ι]
      [Fintype ι] (d : ℤ) (A : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R)
      (O : GA.OrientationSystem X R),
      functionalExistence (A := A) (R := R) (h := h) (O := O) ∧
      SubatlasInvarianceStatement (A := A) (R := R) (h := h) (O := O) ∧
      RegularFundamentalStatement (A := A) (R := R) (h := h) (O := O) ∧
      EnlargementComparisonStatement (A := A) (R := R) (h := h) (O := O) := by
  intro X _ _ _ ι _ _ d A R _ h O
  refine ⟨?_, ?_, ?_,
    UniversalFunctional.enlargementComparison X ι d A R h O⟩
  · intro hlo e he
    exact UniversalFunctional.proved X ι d A R h O hlo e he
  · intro hlo e he S hv v
    obtain ⟨T, rfl⟩ : ∃ T : Finset ι, (↑T : Set ι) = S :=
      ⟨S.toFinite.toFinset, S.toFinite.coe_toFinset⟩
    refine ⟨isVFC_restrict A R h O hlo e he T hv v, fun hvT => ?_⟩
    obtain ⟨v₀, hv₀, -⟩ := UniversalFunctional.proved X ι d A R h O hlo e he
    have h₁ := isVFC_restrict A R h O hlo e he T hv v₀ hv₀
    obtain ⟨w, -, hu⟩ := UniversalFunctional.proved X (↥(↑T : Set ι)) d
      (A.restrict (↑T : Set ι) hv) R (unitsAt_restrict A (↑T : Set ι) hv R h) O
      (GA.UniversalIdent.locallyOrientable_restrict hv hlo) _
      (GA.UniversalIdent.compatible_restrict hv O e he)
    have hvv : v = v₀ := (hu v hvT).trans (hu v₀ h₁).symm
    rw [hvv]
    exact hv₀
  · intro hreg hlo e he
    have hcov : GA.CoversBy A (↑(∅ : Finset ι) : Set ι) := by
      intro x
      refine ⟨∅, by simp, A.base x, ?_, (A.compatible.1 ∅ (A.base x) (A.base x)).2 rfl⟩
      rw [hreg]
      trivial
    refine ⟨hcov, fun hS v => ⟨fun hf => ?_, fun hvfc => hvfc.2.2 ∅ hS⟩⟩
    obtain ⟨w, hw, -⟩ := UniversalFunctional.proved X ι d A R h O hlo e he
    have hvw : v = w :=
      formula_unique A R h O hlo e he ∅ hS v w hf (hw.2.2 ∅ hS)
    rw [hvw]
    exact hw

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional

end
