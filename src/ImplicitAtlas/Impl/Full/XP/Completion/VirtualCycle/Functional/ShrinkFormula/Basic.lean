import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional.ShrinkCore
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional.ShrinkAssembly

/-!
# Pardon, Lemma 5.2.2: shrinking the atlas preserves the finite formula (5.1.1)

The core comparison (`shrinkCore`) supplies the orientation identification, the comparison
isomorphism and the equality of pushed classes for the shrunken atlas; `shrinkAssembly` turns
these into the finite formula on the full index set.
-/

open ImplicitAtlas.Full ImplicitAtlas.Full.VA

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 1000000

namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional

/-- The finite formula on the full index set passes to every valid shrinking of the atlas. -/
theorem shrinkFormula :
    ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (ι : Type) [DecidableEq ι]
      [Fintype ι] (d : ℤ) (A : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R)
      (O : GA.OrientationSystem X R), GA.LocallyOrientable A →
      ∀ e : GA.ChartIdentification A R O, GA.CompatibleIdentification A R O e →
      ∀ (Sh : GA.Shrinking A) (hv : GA.ShrinkValid Sh)
        (e' : GA.ChartIdentification (A.shrink Sh hv) R O),
        GA.CompatibleIdentification (A.shrink Sh hv) R O e' → FramesShrink A R O Sh hv e e' →
        ∀ (hS : GA.CoversBy A (↑(Finset.univ : Finset ι) : Set ι))
          (hS' : GA.CoversBy (A.shrink Sh hv) (↑(Finset.univ : Finset ι) : Set ι))
          (v : HA.compactCechH (orientationComplex O A.boundary) d →ₗ[R] R),
          finiteFormula A R h O e Finset.univ hS v →
            finiteFormula (A.shrink Sh hv) R h O e' Finset.univ hS' v :=
  shrinkAssembly shrinkCore

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional
