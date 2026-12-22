import ImplicitAtlas.Specs.Full.SA.SteenrodAndComparisonStatement

noncomputable section
namespace ImplicitAtlas.Full.SA

example : SteenrodAndComparison →
    SteenrodModelStatement ∧ DerivedDualityStatement ∧ VirtualClassLiftStatement ∧
      LiftedInvarianceStatement ∧ SectionEulerSummary ∧ NeighborhoodShadowSummary :=
  fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

end ImplicitAtlas.Full.SA
end
