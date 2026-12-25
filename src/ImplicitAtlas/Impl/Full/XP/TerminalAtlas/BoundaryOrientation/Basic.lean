import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.BoundaryOrientation.Descent
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Lines
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Comparison

/-!
# Boundary atlas virtual orientation sheaf (`PRATLAS-BDO`)

Pardon, *Implicit atlases and intrinsic virtual fundamental classes*
(arXiv:1309.2370v6, `docs/shared/papers/pardon-1309.2370v6-implicit-atlases-and-vfc.txt`),
Definitions 3.2.1, 3.2.3 (p. 33), Convention 4.0.1 (p. 34), and Definitions 4.1.2–4.1.3 (pp. 34–35).

Because `LocallyOrientable` in `Specs/Full/GA/StabilizerOrientation.lean` is formulated over `ℤ`
and `GA.Impl.ScalarOrient.compare` extends it to any commutative ring `R` without requiring
`UnitsAt A.lab R`, the full existence construction (normal models, local orientation line facts,
normal comparison laws, equivariant algebraic fibre descent, and sheaf gluing via relief cycles)
applies unconditionally to any locally orientable implicit atlas `B` over any commutative ring `R`.
Applying this to `B := boundaryAtlas A h` yields `BoundaryOrientationExists A R h` directly.
-/

open ImplicitAtlas.Full.GA
open ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence

noncomputable section

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1600000

namespace ImplicitAtlas.Impl.Full.XP.TerminalAtlas.BoundaryOrientation

/-- Unconditional existence of the virtual orientation sheaf `o_{Y,B}` (Pardon Def. 4.1.3) for any
integrally locally orientable implicit atlas `B` and any commutative ring `R`. -/
theorem existsOrientation_of_locallyOrientable
    (ι : Type) [DecidableEq ι] (Y : Type) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    (d' : ℤ) (B : ImplicitAtlas.Full.GA.Atlas Y ι d') (R : Type) [CommRing R]
    (hloc : ImplicitAtlas.Full.GA.LocallyOrientable B) :
    ∃ O : ImplicitAtlas.Full.GA.OrientationSystem Y R,
      ImplicitAtlas.Full.GA.IsOrientation B R O := by
  have hm : NormalModelExistence B :=
    ImplicitAtlas.Full.GA.Impl.OrientationExistence.normalModelExistence B
  have hlocR : LocallyOrientableOver B R := fun I x hx g h f =>
    ImplicitAtlas.Full.GA.Impl.ScalarOrient.compare ℤ R B I x g h (hloc I x hx g h) f
  have hlines : LocalOrientationLineFacts B R :=
    ⟨(ImplicitAtlas.Full.GA.Impl.LineRank.lineRanks ι Y d' B R).1,
     (ImplicitAtlas.Full.GA.Impl.LineRank.lineRanks ι Y d' B R).2.1,
     hlocR,
     normalProductLaws ι Y d' B R,
     ImplicitAtlas.Full.GA.Impl.ReliefStalk.stalkByRelief ι Y d' B R⟩
  let u : NormalComparisonLaws B R :=
    ⟨hlines.2.2.2.1,
     ImplicitAtlas.Full.GA.Impl.Comparison.extension_bijective_of_rankOne B R hlines.2.2.2.1 hlines.1⟩
  have hM := comparisonModelFacts ι Y d' B R
  have hF : OrientationNormalFacts B R :=
    ⟨hM.1, hM.2.1, comparisonComp ι Y d' B R, hM.2.2⟩
  let F : OrientationFibreData B R u := fibreData B R u hF hm hlines.2.2.1
  let O : OrientationSystem Y R := descentSystem B R hm hlines u hF F
  let e : OrientationIdentification B R O := descentE B R hm hlines u hF F
  refine ⟨O, e, descent_sheafIdentification B R hm hlines u hF F, ?_, ?_⟩
  · constructor
    · intro I x y p g p' v w
      exact F.transport I x y p g p' (descentStalk B R hm hlines u hF F x v) w
    · intro I x y p g h v w
      exact F.stabilizer I x y p g h (descentStalk B R hm hlines u hF F x v) w
  · refine ⟨u, hm, hF.1, hF.2.1, hF.2.2.1, hF.2.2.2, ?_⟩
    intro I J hIJ y z x pI pJI c v
    exact F.square I J hIJ y z x pI pJI c (descentStalk B R hm hlines u hF F x v)

/-- Locked target of `PRATLAS-BDO`: Pardon Def. 4.1.3 applied to the boundary restriction atlas
`boundaryAtlas A h` (Def. 3.2.3). -/
theorem boundaryOrientationExists :
    ∀ (ι : Type) [DecidableEq ι] (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
      (d : ℤ) (A : ImplicitAtlas.Full.GA.Atlas X ι d) (R : Type) [CommRing R]
      (h : ImplicitAtlas.Full.GA.BoundaryRestrictionValid A),
      ImplicitAtlas.Full.GA.OrientationExists A R →
        ImplicitAtlas.Full.GA.BoundaryOrientationExists A R h :=
  fun ι _ _ _ _ _ d A R _ h _ _ hloc =>
    existsOrientation_of_locallyOrientable ι ↥A.boundary (d - 1) (boundaryAtlas A h) R hloc

end ImplicitAtlas.Impl.Full.XP.TerminalAtlas.BoundaryOrientation

end
