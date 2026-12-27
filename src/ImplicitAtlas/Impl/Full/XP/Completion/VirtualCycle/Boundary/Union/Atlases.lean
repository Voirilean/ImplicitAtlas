import Mathlib
import ImplicitAtlas.Specs.Full.VA.VirtualFunctional
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Boundary.Union.Orientation

/-!
# The two atlases and their disjoint union (Pardon, arXiv:1309.2370v6, Lemma 5.2.3)
-/

open ImplicitAtlas.Full

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Boundary.Union

variable {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] {ι : Type} [DecidableEq ι] {d : ℤ}
  {lab : GA.Labels.{0,0} ι}

/-- The atlas of one part. -/
abbrev SA {P : GA.PreAtlas X lab} (hP : P.Valid d) : GA.Atlas X ι d := GA.Atlas.ofPre P hP

/-- The atlas of the disjoint union. -/
abbrev CU {P : GA.PreAtlas X lab} {Q : GA.PreAtlas Y lab} (hU : (P.union Q).Valid d) :
    GA.Atlas (X ⊕ Y) ι d := GA.Atlas.ofPre (P.union Q) hU

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Boundary.Union

end
