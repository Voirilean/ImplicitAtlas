import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugQiso.LeftGrow
import ImplicitAtlas.Specs.Full.VA.RelativePartial
import ImplicitAtlas.Specs.Full.VA.OrientedComparison

noncomputable section

open CategoryTheory
open ImplicitAtlas.Full

theorem verify_XT3_FLOER_AUGQ_LEFTGROW :
  ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {ι : Type} [DecidableEq ι]
    [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d) (R : Type) [CommRing R], GA.UnitsAt A.lab R →
    ∀ (I J : Finset ι) (hIJ : I ⊆ J) (x : X), x ∈ A.regularImage I → x ∈ A.regularImage J →
      HA.isQuasiIso ((VA.relTransfer A R I J hIJ (Finset.Subset.refl J)
        (Finset.Subset.refl J)).app ⟨{x}, isCompact_singleton⟩) :=
  @ImplicitAtlas.Full.FA.AugmentedCoherence.AugQiso.leftGrow_quasiIso

end
