import ImplicitAtlas.Specs.Full.VA.VirtualFunctional
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional.ShrinkAssembly

open CategoryTheory TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.VA

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 1000000

theorem verify_XT3_VIRTUAL_CYCLE_FUNCTIONAL_SHRINK_FORMULA_ASSEMBLY :
    (∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (κ : Type) [DecidableEq κ]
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
              virtualPushClass B R h (c.symm v)) →
    (∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (ι : Type) [DecidableEq ι]
      [Fintype ι] (d : ℤ) (A : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R)
      (O : GA.OrientationSystem X R), GA.LocallyOrientable A →
      ∀ e : GA.ChartIdentification A R O, GA.CompatibleIdentification A R O e →
      ∀ (Sh : GA.Shrinking A) (hv : GA.ShrinkValid Sh)
        (e' : GA.ChartIdentification (A.shrink Sh hv) R O),
        GA.CompatibleIdentification (A.shrink Sh hv) R O e' → FramesShrink A R O Sh hv e e' →
      ∀ (hS : GA.CoversBy A ↑(Finset.univ : Finset ι))
        (hS' : GA.CoversBy (A.shrink Sh hv) ↑(Finset.univ : Finset ι))
        (v : HA.compactCechH (orientationComplex O A.boundary) d →ₗ[R] R),
        finiteFormula A R h O e Finset.univ hS v →
          finiteFormula (A.shrink Sh hv) R h O e' Finset.univ hS' v) :=
  ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional.shrinkAssembly
