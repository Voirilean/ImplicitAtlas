import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.SheafCross.Basic
open ImplicitAtlas.Full.GA
open CategoryTheory TopologicalSpace
open scoped TensorProduct
open ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.SheafCross

/-- Locked target of PRATLAS-ORI-GLUE-SHEAF-CROSS. -/
theorem verify_pratlas_ori_glue_sheaf_cross : ∀ (ι : Type) [DecidableEq ι] (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (d : ℤ) (A : ImplicitAtlas.Full.GA.Atlas X ι d) (R : Type) [CommRing R] (u : NormalProductLaws A R) (I J : Finset ι) (h : I ⊆ J) (y0 : A.Regular I) (z0 : A.Regular J)
    (c : NormalModel A I J y0 z0) (K : ImplicitAtlas.KSet (A.Regular I)) (hK : y0 ∈ interior K.1),
    ∃ K' : ImplicitAtlas.KSet (A.Regular J), z0 ∈ interior K'.1 ∧
      (∀ w ∈ K'.1, w ∈ c.chart.source ∧ (c.chart w).1 ∈ K.1) ∧
      ∀ (ω : ObsLine A.lab (J \ I) R) (cyc : ReliefCycle A I R K), ∃ cyc' : ReliefCycle A J R K',
        ∀ (y : A.Regular I) (w : A.Regular J)
          (p : ImplicitAtlas.Full.GA.Foot A.transitions I J w.val y.val) (c' : NormalModel A I J y w),
          c'.chart = c.chart → ∀ (hw : w ∈ K'.1) (hy : y ∈ K.1) (a : chartLine A I y R),
            cyc.Represents y hy a →
              cyc'.Represents w hw ((chartDecomposition A R u I J h y w p c').symm (a ⊗ₜ[R] ω)) :=
  fun ι _ X _ _ _ d A R _ u I J h y0 z0 c K hK => exists_cross_cycle A R u I J h y0 z0 c K hK
