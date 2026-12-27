import Mathlib
import ImplicitAtlas.Specs.Full.VA.VirtualFunctional
import ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Comparison
import ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Reindex

/-!
Uniqueness of the finite formula of a fixed covering subatlas, and invariance of `[X]^vir`
under passage to a finite covering subatlas (Pardon, Lemma 5.2.1).
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA
open ImplicitAtlas.Impl.Full.XP.Completion

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 1000000

section Assembly

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] {d : ℤ} (A : GA.Atlas X ι d)
  (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R) (O : GA.OrientationSystem X R)
  (hlo : GA.LocallyOrientable A) (e : GA.ChartIdentification A R O)
  (he : GA.CompatibleIdentification A R O e)

include hlo he

/-- A fixed finite covering subatlas has only one finite formula. -/
theorem formula_unique (S : Finset ι) (hS : GA.CoversBy A (↑S : Set ι))
    (v w : HA.compactCechH (orientationComplex O A.boundary) d →ₗ[R] R)
    (hv : finiteFormula A R h O e S hS v) (hw : finiteFormula A R h O e S hS w) : v = w :=
  UniversalFunctional.enlargement X ι d A R h O hlo e he S S hS hS
    (Finset.Subset.refl S) v w hv hw

/-- Passing to a finite covering subatlas preserves `[X]^vir`. -/
theorem isVFC_restrict (T : Finset ι) (hv : GA.RestrictionValid A (↑T : Set ι))
    (v : HA.compactCechH (orientationComplex O A.boundary) d →ₗ[R] R)
    (hvfc : IsVFCWith A R h O e v) :
    IsVFCWith (A.restrict (↑T : Set ι) hv) R (unitsAt_restrict A (↑T : Set ι) hv R h) O
      (restrictFrames A (↑T : Set ι) hv R O e) v := by
  have hlo' : GA.LocallyOrientable (A.restrict (↑T : Set ι) hv) :=
    GA.UniversalIdent.locallyOrientable_restrict hv hlo
  have he' := GA.UniversalIdent.compatible_restrict hv O e he
  have hT : GA.CoversBy A (↑T : Set ι) := GA.isSubatlas_of_restrictionValid A hv
  obtain ⟨w, hw, -⟩ := UniversalFunctional.proved X (↥(↑T : Set ι)) d
    (A.restrict (↑T : Set ι) hv) R (unitsAt_restrict A (↑T : Set ι) hv R h) O hlo' _ he'
  obtain ⟨hS', hre⟩ := UniversalFunctional.enlargementReindex X ι d A R h O hlo e he T T hT
    (Finset.Subset.refl T) hv v (hvfc.2.2 T hT)
  have hvw : v = w :=
    formula_unique (A.restrict (↑T : Set ι) hv) R (unitsAt_restrict A (↑T : Set ι) hv R h) O
      hlo' _ he' _ hS' v w hre (hw.2.2 _ hS')
  rw [hvw]
  exact hw

end Assembly

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional

end
