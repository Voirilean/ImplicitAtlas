import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugQiso.AugEnlarge.GoodTwoOfThree

noncomputable section

open CategoryTheory
open ImplicitAtlas.Full

theorem verify_XT3_FLOER_AUGQ_GOOD_2OF3 :
  (∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
      {R : Type} [CommRing R] {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}
      (A : ImplicitAtlas.Full.GA.Atlas X ι d) (hU : ImplicitAtlas.Full.GA.UnitsAt A.lab R) (x : X)
      {a b : Finset ι},
      a ⊆ b →
      ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Good A x a →
      ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Good A x b →
      ImplicitAtlas.Full.HA.isQuasiIso
        (ImplicitAtlas.Full.HA.vertexIncl
          (ImplicitAtlas.Full.VA.relDiagram A R hU ⟨{x}, isCompact_singleton⟩) b) →
      ImplicitAtlas.Full.HA.isQuasiIso
        (ImplicitAtlas.Full.HA.vertexIncl
          (ImplicitAtlas.Full.VA.relDiagram A R hU ⟨{x}, isCompact_singleton⟩) a)) :=
  @ImplicitAtlas.Full.FA.AugmentedCoherence.AugQiso.GoodTwoOfThree.good_two_of_three

end
