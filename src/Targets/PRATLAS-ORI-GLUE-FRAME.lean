import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.Frame.Basic
open ImplicitAtlas.Full.GA
open CategoryTheory TopologicalSpace
open ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.Frame

/-- Locked target of PRATLAS-ORI-GLUE-FRAME. -/
theorem verify_pratlas_ori_glue_frame : ∀ (ι : Type) [DecidableEq ι] (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (d : ℤ) (A : ImplicitAtlas.Full.GA.Atlas X ι d) (R : Type) [CommRing R] (hU : UnitsAt A.lab R) (hO : LocallyOrientable A) (hm : NormalModelExistence A) (hlines : LocalOrientationLineFacts A R) (u : NormalComparisonLaws A R) (hF : OrientationNormalFacts A R) (F : OrientationFibreData A R u),
    ∃ G : ImplicitAtlas.Full.HA.OpenModule R X, True :=
  fun ι _ X _ _ _ d A R _ hU hO hm hlines u hF F => ⟨gluedOpen A R hU hO hm hlines u hF F, trivial⟩