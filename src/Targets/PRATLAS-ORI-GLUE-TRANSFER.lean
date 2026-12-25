import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.Transfer.Basic

open ImplicitAtlas.Full.GA
open ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.Transfer

/-- Locked target of PRATLAS-ORI-GLUE-TRANSFER. -/
theorem verify_pratlas_ori_glue_transfer : ∀ (ι : Type) [DecidableEq ι] (X : Type)
    [TopologicalSpace X] [CompactSpace X] [T2Space X] (d : ℤ)
    (A : ImplicitAtlas.Full.GA.Atlas X ι d) (R : Type) [CommRing R]
    (_ : NormalModelExistence A) (_ : LocalOrientationLineFacts A R)
    (u : NormalComparisonLaws A R) (_ : OrientationNormalFacts A R)
    (I J : Finset ι) (h : I ⊆ J) (V : Set X)
    (t : ∀ z : {z : RegularZero A I | z.base ∈ V},
      ObsLine A.lab I R →ₗ[R] chartLine A I z.1.chart R)
    (s : ∀ w : {w : RegularZero A J | w.base ∈ V},
      ObsLine A.lab J R →ₗ[R] chartLine A J w.1.chart R),
    Comparable A R u I J h V t s →
    (V ⊆ A.regularImage I →
      IsRegularSection A I R {z : RegularZero A I | z.base ∈ V} t →
      IsRegularSection A J R {w : RegularZero A J | w.base ∈ V} s) ∧
    ((∀ z : {z : RegularZero A I | z.base ∈ V}, z.1.base ∈ A.regularImage J) →
      IsRegularSection A J R {w : RegularZero A J | w.base ∈ V} s →
      IsRegularSection A I R {z : RegularZero A I | z.base ∈ V} t) :=
  fun ι _ X _ _ _ d A R _ hm hlines u hF I J h V t s hc =>
    ⟨ascent A R hm hlines u hF I J h V t s hc, descent A R hm hlines u hF I J h V t s hc⟩
