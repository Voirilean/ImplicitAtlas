import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional.ShrinkFrames.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional.ShrinkFrames.Sheaf
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional.ShrinkFrames.Normal

/-!
# Compatible frames descend to a shrunken atlas

The frames of a shrunken atlas are obtained from compatible frames of the original atlas by
composing with the point-excision isomorphisms of the open inclusions of the regular loci.
-/

open ImplicitAtlas.Full ImplicitAtlas.Full.GA ImplicitAtlas.Full.VA

namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 1000000

/-- **Lemma 5.2.2**, existence of the frames: shrinking preserves local orientability, and
compatible frames of the atlas restrict to compatible frames of the shrunken atlas. -/
theorem shrinkFrames :
    ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (ι : Type) [DecidableEq ι]
      [Fintype ι] (d : ℤ) (A : GA.Atlas X ι d) (R : Type) [CommRing R]
      (O : GA.OrientationSystem X R), GA.LocallyOrientable A →
      ∀ e : GA.ChartIdentification A R O, GA.CompatibleIdentification A R O e →
      ∀ (Sh : GA.Shrinking A) (hv : GA.ShrinkValid Sh),
        GA.LocallyOrientable (A.shrink Sh hv) ∧
        ∃ e' : GA.ChartIdentification (A.shrink Sh hv) R O,
          GA.CompatibleIdentification (A.shrink Sh hv) R O e' ∧ FramesShrink A R O Sh hv e e' := by
  intro X _ _ _ ι _ _ d A R _ O hlo e he Sh hv
  refine ⟨Shr.locallyOrientable_shrink hlo, Shr.frames hv e,
    ⟨Shr.sheaf_shrink e he.1, Shr.equivariant_shrink e he.2.1,
      Shr.normalCompatible_shrink e he.2.2⟩, ?_⟩
  intro I g inj hbd hn hg x y p p' s w
  obtain rfl : g = Shr.g I := ContinuousMap.ext fun y => Subtype.ext (hg y)
  exact Shr.frames_apply e I x y p s w

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional
