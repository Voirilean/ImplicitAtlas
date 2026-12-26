import ImplicitAtlas.Specs.Full.VA.VirtualFunctional
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional.ShrinkCore

open CategoryTheory TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.VA

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 1000000

theorem verify_XT3_VIRTUAL_CYCLE_FUNCTIONAL_SHRINK_FORMULA_CORE :
    ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (κ : Type) [DecidableEq κ]
      [Fintype κ] (d : ℤ) (B : GA.Atlas X κ d) (R : Type) [CommRing R] (h : GA.UnitsAt B.lab R)
      (O : GA.OrientationSystem X R), GA.LocallyOrientable B →
      ∀ e : GA.ChartIdentification B R O, GA.CompatibleIdentification B R O e →
      ∀ (Sh : GA.Shrinking B) (hv : GA.ShrinkValid Sh)
        (e' : GA.ChartIdentification (B.shrink Sh hv) R O),
        GA.CompatibleIdentification (B.shrink Sh hv) R O e' → FramesShrink B R O Sh hv e e' →
      ∀ (u : GA.NormalProductLaws B R)
        (j : HA.KArrow (HA.degreeZero (virtualRel B R h)) (orientationComplex O B.boundary))
        (c : ((virtualRel B R h).obj (fullSupport X)).homology d ≃ₗ[R]
          HA.compactCechH (orientationComplex O B.boundary) d),
        IsRelativeOrientationIdentification B R h O u e j →
        comparisonSquare (virtualRel B R h) (orientationComplex O B.boundary) j d c →
        ∃ (u' : GA.NormalProductLaws (B.shrink Sh hv) R)
          (j' : HA.KArrow (HA.degreeZero (virtualRel (B.shrink Sh hv) R h))
            (orientationComplex O B.boundary))
          (c' : ((virtualRel (B.shrink Sh hv) R h).obj (fullSupport X)).homology d ≃ₗ[R]
            HA.compactCechH (orientationComplex O B.boundary) d),
          IsRelativeOrientationIdentification (B.shrink Sh hv) R h O u' e' j' ∧
          comparisonSquare (virtualRel (B.shrink Sh hv) R h) (orientationComplex O B.boundary)
            j' d c' ∧
          ∀ v : HA.compactCechH (orientationComplex O B.boundary) d,
            virtualPushClass (B.shrink Sh hv) R h (c'.symm v) =
              virtualPushClass B R h (c.symm v) :=
  ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional.shrinkCore
