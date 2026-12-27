import Mathlib
import ImplicitAtlas.Specs.Full.XP.GeneralComparison
import ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement
import ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Identification
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.VirtualInput.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Lines
import ImplicitAtlas.Impl.Full.GA.Restriction.Subatlas
import ImplicitAtlas.Impl.Full.GA.Restriction.Subset

/-!
Pardon, arXiv:1309.2370v6, Definition 5.1.1 (5.1.1)–(5.1.4): once a compatible orientation
identification is fixed, the virtual fundamental class functional exists and is unique, and
every finite covering subatlas computes it.
-/

open CategoryTheory
noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

/-- The finite formula (5.1.1) has a value for every finite covering subatlas. -/
theorem exists_formula {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {ι : Type} [DecidableEq ι] {d : ℤ} (A : GA.Atlas X ι d) (R : Type) [CommRing R]
    (h : GA.UnitsAt A.lab R) (O : GA.OrientationSystem X R) (hlo : GA.LocallyOrientable A)
    (e : GA.ChartIdentification A R O) (he : GA.CompatibleIdentification A R O e)
    (S : Finset ι) (hS : GA.CoversBy A (↑S : Set ι)) :
    ∃ v, finiteFormula A R h O e S hS v := by
  have hv : GA.RestrictionValid A (↑S : Set ι) := GA.restrictionValid_of_isSubatlas A hS
  have u : GA.NormalProductLaws (A.restrict (↑S : Set ι) hv) R :=
    ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.normalProductLaws _ X d _ R
  obtain ⟨⟨j, hj, _⟩, hc⟩ := identification X ι d A R h O hlo e he S hv u
  obtain ⟨c, hc', _⟩ := hc j hj
  obtain ⟨τ, hτ⟩ :=
    ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.VirtualInput.exists_trace R
      (A.restrict (↑S : Set ι) hv).lab (unitsAt_restrict A (↑S : Set ι) hv R h)
  exact ⟨_, hv, u, j, c, τ, hj, hc', hτ, rfl⟩

theorem proved : ImplicitAtlas.Full.XP.universalFunctional := by
  intro X _ _ _ ι _ d A R _ h O hlo e he
  obtain ⟨S0, hS0⟩ := GA.finiteSubatlasExists A
  obtain ⟨v, hv⟩ := exists_formula A R h O hlo e he S0 hS0
  have agree : ∀ (S : Finset ι) (hS : GA.CoversBy A (↑S : Set ι))
      (w : HA.compactCechH (orientationComplex O A.boundary) d →ₗ[R] R),
      finiteFormula A R h O e S hS w → w = v := by
    intro S hS w hw
    have hT : GA.CoversBy A (↑(S ∪ S0) : Set ι) := GA.finiteSubatlasUnion A S S0 hS hS0
    obtain ⟨t, ht⟩ := exists_formula A R h O hlo e he (S ∪ S0) hT
    have h1 := enlargement X ι d A R h O hlo e he S (S ∪ S0) hS hT
      Finset.subset_union_left w t hw ht
    have h2 := enlargement X ι d A R h O hlo e he S0 (S ∪ S0) hS0 hT
      Finset.subset_union_right v t hv ht
    rw [h1, h2]
  refine ⟨v, ⟨he, GA.finiteSubatlasExists A, fun S hS => ?_⟩,
    fun w hw => agree S0 hS0 w (hw.2.2 S0 hS0)⟩
  obtain ⟨w, hw⟩ := exists_formula A R h O hlo e he S hS
  rwa [agree S hS w hw] at hw

end ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional

end
