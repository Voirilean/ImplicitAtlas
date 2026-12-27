import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugQiso.AugEnlarge.GoodMax

noncomputable section

open CategoryTheory
open ImplicitAtlas.Full

theorem verify_XT3_FLOER_AUGQ_GOOD_MAX :
  (∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
      {R : Type} [CommRing R] {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}
      (A : ImplicitAtlas.Full.GA.Atlas X ι d) (hU : ImplicitAtlas.Full.GA.UnitsAt A.lab R) (x : X),
      ∃ M : Finset ι,
        ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Good A x M ∧
        (∀ I : Finset ι, ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Good A x I → I ⊆ M) ∧
        ImplicitAtlas.Full.HA.isQuasiIso
          (ImplicitAtlas.Full.HA.vertexIncl
            (ImplicitAtlas.Full.VA.relDiagram A R hU ⟨{x}, isCompact_singleton⟩) M)) :=
  @ImplicitAtlas.Full.FA.AugmentedCoherence.AugQiso.GoodMax.good_max

end
