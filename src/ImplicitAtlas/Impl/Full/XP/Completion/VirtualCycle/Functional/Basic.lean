import ImplicitAtlas.Specs.Full.VA.VirtualCycleStatement
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional.Subatlas
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional.ShrinkFrames
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional.ShrinkFormula
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional.IdentificationChange

/-!
Pardon, arXiv:1309.2370v6, Definition 5.1.1, Lemmas 5.2.1, 5.2.2 and 5.2.6, and (5.1.2): the
virtual fundamental class functional, its independence of the choices made, and its behaviour
under shrinking and enlargement.

Shrinking invariance: the formula on the subatlas of all indices is preserved by shrinking, a
fixed subatlas has only one formula, and the functional of the shrunken atlas exists.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA
open ImplicitAtlas.Impl.Full.XP.Completion

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 1000000

/-- Lemma 5.2.2. -/
theorem shrinkInvariance {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d) (R : Type) [CommRing R]
    (h : GA.UnitsAt A.lab R) (O : GA.OrientationSystem X R) :
    ShrinkInvarianceStatement (A := A) (R := R) (h := h) (O := O) := by
  intro hlo e he Sh hv
  obtain ⟨hlo', e', he', hfr⟩ := shrinkFrames X ι d A R O hlo e he Sh hv
  refine ⟨⟨e', he', hfr⟩, fun e'' he'' hfr'' v hvfc => ?_⟩
  have hS : GA.CoversBy A (↑(Finset.univ : Finset ι) : Set ι) := by
    rw [Finset.coe_univ]
    exact GA.isSubatlas_univ A
  have hS' : GA.CoversBy (A.shrink Sh hv) (↑(Finset.univ : Finset ι) : Set ι) := by
    rw [Finset.coe_univ]
    exact GA.isSubatlas_univ _
  have hfin := shrinkFormula X ι d A R h O hlo e he Sh hv e'' he'' hfr'' hS hS' v
    (hvfc.2.2 _ hS)
  obtain ⟨w, hw, -⟩ := UniversalFunctional.proved X ι d (A.shrink Sh hv) R h O hlo' e'' he''
  have hvw : v = w :=
    formula_unique (A.shrink Sh hv) R h O hlo' e'' he'' _ hS' v w hfin (hw.2.2 _ hS')
  rw [hvw]
  exact hw

/-- Conjunct 7 of the virtual cycle statement. -/
theorem proved :
    ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {ι : Type} [DecidableEq ι]
      [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R)
      (O : GA.OrientationSystem X R),
      functionalExistence (A := A) (R := R) (h := h) (O := O) ∧
      SubatlasInvarianceStatement (A := A) (R := R) (h := h) (O := O) ∧
      ShrinkInvarianceStatement (A := A) (R := R) (h := h) (O := O) ∧
      IdentificationChangeStatement (A := A) (R := R) (h := h) (O := O) ∧
      RegularFundamentalStatement (A := A) (R := R) (h := h) (O := O) ∧
      EnlargementComparisonStatement (A := A) (R := R) (h := h) (O := O) := by
  intro X _ _ _ ι _ _ d A R _ h O
  obtain ⟨h1, h2, h5, h6⟩ := subatlasStatements X ι d A R h O
  exact ⟨h1, h2, shrinkInvariance A R h O, identificationChange X ι d A R h O, h5, h6⟩

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional

end
