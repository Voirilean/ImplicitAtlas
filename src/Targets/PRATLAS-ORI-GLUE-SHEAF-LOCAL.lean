import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.SheafLocal.Basic
open ImplicitAtlas.Full.GA
open CategoryTheory TopologicalSpace
open scoped TensorProduct
open ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.SheafLocal

/-- Locked target of PRATLAS-ORI-GLUE-SHEAF-LOCAL. -/
theorem verify_pratlas_ori_glue_sheaf_local : ∀ (ι : Type) [DecidableEq ι] (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (d : ℤ) (A : ImplicitAtlas.Full.GA.Atlas X ι d) (R : Type) [CommRing R] (hlines : LocalOrientationLineFacts A R) (I : Finset ι) (y0 : A.Regular I),
    ∃ W : Set (A.Regular I), IsOpen W ∧ y0 ∈ W ∧
      ∃ τ : ∀ y : A.Regular I, y ∈ W → (ObsLine A.lab I R →ₗ[R] chartLine A I y R),
        (∀ y (hy : y ∈ W), Function.Bijective (fun r : R => r • τ y hy)) ∧
        IsRegularSection A I R {z : RegularZero A I | z.chart ∈ W} (fun z => τ z.1.chart z.2) ∧
        ∀ (S : Set (RegularZero A I)) (t : ∀ z : S, ObsLine A.lab I R →ₗ[R] chartLine A I z.1.chart R),
          IsRegularSection A I R S t → ∀ z0 : S, z0.1.chart ∈ W →
            ∃ N : Set (A.Regular I), IsOpen N ∧ z0.1.chart ∈ N ∧
              ∃ r : R, ∀ z : S, z.1.chart ∈ N → ∀ hz : z.1.chart ∈ W, t z = r • τ z.1.chart hz :=
  fun ι _ X _ _ _ d A R _ hlines I y0 => exists_local_frame A R hlines I y0
