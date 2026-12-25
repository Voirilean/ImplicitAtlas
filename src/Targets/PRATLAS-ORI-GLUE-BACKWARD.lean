import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.Backward.Basic
open ImplicitAtlas.Full.GA
open CategoryTheory TopologicalSpace
open ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.Frame ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.Stalk ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.Sheaf ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.Backward

/-- Locked target of PRATLAS-ORI-GLUE-BACKWARD. -/
theorem verify_pratlas_ori_glue_backward : ∀ (ι : Type) [DecidableEq ι] (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (d : ℤ) (A : ImplicitAtlas.Full.GA.Atlas X ι d) (R : Type) [CommRing R] (hU : UnitsAt A.lab R) (hO : LocallyOrientable A) (hm : NormalModelExistence A) (hlines : LocalOrientationLineFacts A R) (u : NormalComparisonLaws A R) (hF : OrientationNormalFacts A R) (F : OrientationFibreData A R u),
    ∀ (I : Finset ι) (S : Set (RegularZero A I)) (hS : IsOpen S)
    (t : ∀ z : S, ObsLine A.lab I R →ₗ[R] chartLine A I z.1.chart R) (ht : IsRegularSection A I R S t),
    IsPulledBackSection (gluedSystem A R hU hO hm hlines u hF F) (fun z : S => z.1.base)
      (fun z => (gluedE A R hU hO hm hlines u hF F I z.1.base z.1.chart z.1.foot).symm (t z)) :=
  fun ι _ X _ _ _ d A R _ hU hO hm hlines u hF F I S hS t ht =>
    gluedBackward A R hU hO hm hlines u hF F I S hS t ht