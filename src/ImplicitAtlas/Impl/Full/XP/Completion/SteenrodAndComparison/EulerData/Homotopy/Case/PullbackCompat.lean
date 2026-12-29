import Mathlib
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case.PullbackOrient
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case.PullbackNormal
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case.PullbackSheaf

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.GA
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Boundary

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case

section PullbackFrames

variable {R : Type} [CommRing R] {ι : Type} [DecidableEq ι] {lab : GA.Labels.{0,0} ι}
  {X Z : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
  {P : GA.PreAtlas X lab} {S : GA.PreAtlas Z lab} (A : Union.Piece P S) {d : ℤ}
  (hP : P.Valid d) (hS : S.Valid d)

/-- Complete `GA.CompatibleIdentification` for the pulled-back orientation system and frames. -/
theorem pullback_compatible (hΓ : ∀ a : ι, Subsingleton (lab.Γ a))
    (hbdP : ∀ I, P.charts.bd I = ∅) (hbdS : ∀ I, S.charts.bd I = ∅)
    (OC : GA.OrientationSystem Z R)
    (eC : GA.OrientationIdentification (GA.Atlas.ofPre S hS) R OC)
    (heC : GA.CompatibleIdentification (GA.Atlas.ofPre S hS) R OC eC) :
    GA.CompatibleIdentification (GA.Atlas.ofPre P hP) R
      (pullbackOrientationSystem A.j A.hj OC) (pullbackFrames A hP hS hbdP OC eC) :=
  ⟨pullback_sheafIdentification A hP hS hbdP hbdS OC eC heC.1,
    pullback_equivariant A hP hS hΓ hbdP OC eC,
    pullback_normalCompatible A hP hS hbdP OC eC heC.2.2⟩

end PullbackFrames

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case

end
