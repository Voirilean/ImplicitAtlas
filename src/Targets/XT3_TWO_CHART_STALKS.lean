import ImplicitAtlas.Specs.Full.HA.RelativeDuality
import ImplicitAtlas.Impl.PhaseOne.Pair.Support.Result
import ImplicitAtlas.Impl.Full.XP.Completion.PairStalks.Basic

open CategoryTheory CategoryTheory.Limits
open ImplicitAtlas ImplicitAtlas.PhaseOne ImplicitAtlas.Full.HA

theorem verify_XT3_TWO_CHART_STALKS :
  ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {d : ℤ}
    (A : Atlas X Bool d) (h : Proto A) (x : X),
    (∀ i : ℤ, i ≠ 0 → (pairModel A h).vanishes ⟨{x}, isCompact_singleton⟩ i) ∧
    (A.base x ∈ A.charts.footprint ∅ {false} →
      Function.Bijective (HomologicalComplex.homologyMap
        ((chainRegrade (pairShift A)).map
            (biprod.inl : relativeChains (PairModel.setLeft A ⟨{x}, isCompact_singleton⟩) ⟶
              PairModel.tgtK A ⟨{x}, isCompact_singleton⟩) ≫
          CochainComplex.mappingCone.inr
            (PairModel.arrowReg A ⟨{x}, isCompact_singleton⟩)) 0)) ∧
    (A.base x ∈ A.charts.footprint ∅ {true} →
      Function.Bijective (HomologicalComplex.homologyMap
        ((chainRegrade (pairShift A)).map
            ((biprod.inr : relativeChains (PairModel.setRight A ⟨{x}, isCompact_singleton⟩) ⟶
                biprod (relativeChains (PairModel.setMid A ⟨{x}, isCompact_singleton⟩))
                  (relativeChains (PairModel.setRight A ⟨{x}, isCompact_singleton⟩))) ≫
              (biprod.inr : biprod (relativeChains (PairModel.setMid A ⟨{x}, isCompact_singleton⟩))
                  (relativeChains (PairModel.setRight A ⟨{x}, isCompact_singleton⟩)) ⟶
                PairModel.tgtK A ⟨{x}, isCompact_singleton⟩)) ≫
          CochainComplex.mappingCone.inr
            (PairModel.arrowReg A ⟨{x}, isCompact_singleton⟩)) 0)) :=
  ImplicitAtlas.Impl.Full.XP.Completion.PairStalks.proved
