import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.SheafSection.Basic
open ImplicitAtlas.Full.GA
open CategoryTheory TopologicalSpace
open scoped TensorProduct
open ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.Frame
open ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.SheafSection

/-- Locked target of PRATLAS-ORI-GLUE-SHEAF-SECTION. -/
theorem verify_pratlas_ori_glue_sheaf_section : ∀ (ι : Type) [DecidableEq ι] (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (d : ℤ) (A : ImplicitAtlas.Full.GA.Atlas X ι d) (R : Type) [CommRing R] (hU : UnitsAt A.lab R) (hO : LocallyOrientable A) (hm : NormalModelExistence A) (hlines : LocalOrientationLineFacts A R) (u : NormalComparisonLaws A R) (hF : OrientationNormalFacts A R) (F : OrientationFibreData A R u) (x : X),
    ∃ (U : Opens X) (_ : x ∈ U) (σ0 : (gluedOpen A R hU hO hm hlines u hF F).obj U),
      (∀ (y : X) (hy : y ∈ U),
        Function.Bijective (fun r : R => r • gluedValue A R hU hO hm hlines u hF F U y hy σ0)) ∧
      ∀ (V : Opens X) (hV : V ≤ U) (f : V → R) (σ : ∀ y : V, F.fibre y.1),
        (∀ y : V, σ y = f y • gluedValue A R hU hO hm hlines u hF F U y.1 (hV y.2) σ0) →
          (σ ∈ compatibleFamilies A R F V ↔ IsLocallyConstant f) :=
  fun ι _ X _ _ _ d A R _ hU hO hm hlines u hF F x => exists_glued_frame A R hU hO hm hlines u hF F x
