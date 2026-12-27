import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugQiso.Adjoin
import ImplicitAtlas.Specs.Full.VA.OrientedComparison
import ImplicitAtlas.Specs.Full.VA.ExteriorDeformationProduct
import ImplicitAtlas.Impl.Full.FA.AugmentedFlow.Flow
import ImplicitAtlas.Impl.Full.FA.AugmentedFlow.Shift

noncomputable section

open CategoryTheory
open ImplicitAtlas.Full ImplicitAtlas.Full.FA.AugmentedFlow

theorem verify_XT3_FLOER_AUGQ_ADJOIN :
  ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {ι : Type} [DecidableEq ι]
    [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d) (R : Type) [CommRing R], GA.UnitsAt A.lab R →
    ∀ (S : Set ι) [Fintype ↥S] (g : GA.RestrictionValid A S) (I : Finset ↥S) (x : X),
      x ∈ (A.restrict S g).regularImage I →
      ∀ z : VectorCycle R A.lab (Finset.univ \ GA.upSet S Finset.univ),
        HA.isQuasiIso (tensorCycle _ _ z.val z.closed ≫
          VA.adjoinRel A R S g I I (Finset.Subset.refl I) ⟨{x}, isCompact_singleton⟩) :=
  @ImplicitAtlas.Full.FA.AugmentedCoherence.AugQiso.adjoin_quasiIso

end
