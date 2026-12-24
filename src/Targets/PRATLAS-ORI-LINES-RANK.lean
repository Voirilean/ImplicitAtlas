import ImplicitAtlas.Impl.Full.GA.LineRank.Basic

noncomputable section
open CategoryTheory
open ImplicitAtlas.Full ImplicitAtlas.Full.GA
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1600000

theorem verify_PRATLAS_ORI_LINES_RANK (ι : Type) [DecidableEq ι] (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (d : ℤ) (A : Atlas X ι d) (R : Type) [CommRing R] :
    (∀ I : Finset ι, Nonempty (R ≃ₗ[R] ObsLine A.lab I R)) ∧
    (∀ (I : Finset ι) (y : A.Regular I), Nonempty (R ≃ₗ[R] chartLine A I y R)) ∧
    (∀ (I : Finset ι) (y : A.Regular I), y.val ∉ A.charts.bd I →
      ∃ e : PartialHomeomorph (A.Regular I) (EuclideanSpace ℝ (Fin (regDim A I))), y ∈ e.source) ∧
    (∀ (I : Finset ι) (y : A.Regular I) (hy : y.val ∈ A.charts.bd I),
      ∃ e : PartialHomeomorph (BoundaryRegular A I) (EuclideanSpace ℝ (Fin (regDim A I - 1))),
        (⟨y, hy⟩ : BoundaryRegular A I) ∈ e.source) :=
  ImplicitAtlas.Full.GA.Impl.LineRank.lineRanks ι X d A R

end
