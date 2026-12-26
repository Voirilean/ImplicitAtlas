import ImplicitAtlas.Specs.Full.VA.VirtualFunctional
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional.ShrinkFrames

open ImplicitAtlas.Full ImplicitAtlas.Full.VA

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 1000000

theorem verify_XT3_VIRTUAL_CYCLE_FUNCTIONAL_SHRINK_FRAMES :
    ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (ι : Type) [DecidableEq ι]
      [Fintype ι] (d : ℤ) (A : GA.Atlas X ι d) (R : Type) [CommRing R]
      (O : GA.OrientationSystem X R), GA.LocallyOrientable A →
      ∀ e : GA.ChartIdentification A R O, GA.CompatibleIdentification A R O e →
      ∀ (Sh : GA.Shrinking A) (hv : GA.ShrinkValid Sh),
        GA.LocallyOrientable (A.shrink Sh hv) ∧
        ∃ e' : GA.ChartIdentification (A.shrink Sh hv) R O,
          GA.CompatibleIdentification (A.shrink Sh hv) R O e' ∧ FramesShrink A R O Sh hv e e' :=
  ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional.shrinkFrames
