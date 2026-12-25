import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.Sheaf.Basic
open ImplicitAtlas.Full.GA
open CategoryTheory TopologicalSpace
open ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.Frame ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.Sheaf

/-- Locked target of PRATLAS-ORI-GLUE-SHEAF. -/
theorem verify_pratlas_ori_glue_sheaf : ∀ (ι : Type) [DecidableEq ι] (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (d : ℤ) (A : ImplicitAtlas.Full.GA.Atlas X ι d) (R : Type) [CommRing R] (hU : UnitsAt A.lab R) (hO : LocallyOrientable A) (hm : NormalModelExistence A) (hlines : LocalOrientationLineFacts A R) (u : NormalComparisonLaws A R) (hF : OrientationNormalFacts A R) (F : OrientationFibreData A R u),
    ImplicitAtlas.Full.HA.OpenSheafCondition (gluedOpen A R hU hO hm hlines u hF F) ∧
      ∀ x : X, ∃ (U : Opens X) (_ : x ∈ U),
    Nonempty ((ImplicitAtlas.Full.HA.restrictOpen (gluedOpen A R hU hO hm hlines u hF F) U).diagram ≅ (ImplicitAtlas.Full.HA.constantOpen (X := U) (ModuleCat.of R R)).diagram) :=
  fun ι _ X _ _ _ d A R _ hU hO hm hlines u hF F => ⟨gluedSheafCondition A R hU hO hm hlines u hF F, gluedRankOne A R hU hO hm hlines u hF F⟩