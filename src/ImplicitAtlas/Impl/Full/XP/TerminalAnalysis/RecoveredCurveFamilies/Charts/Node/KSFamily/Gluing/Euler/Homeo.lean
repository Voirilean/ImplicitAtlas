import VirtualFundamentalClass.Specs.SingularHomology

/-!
Rational singular homology is invariant under homeomorphisms, in every degree.
-/

open CategoryTheory

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Gluing.Euler.Homeo

/-- The pushforward along a homeomorphism as a linear equivalence on rational homology. -/
def homeoHQ {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (h : A ≃ₜ B) (n : ℕ) :
    VFC.HQ n A ≃ₗ[ℚ] VFC.HQ n B :=
  ((VFC.rationalH n).mapIso
    (TopCat.isoOfHomeo (X := TopCat.of A) (Y := TopCat.of B) h)).toLinearEquiv

/-- Homeomorphic spaces have isomorphic rational homology of the same rank. -/
theorem homeo_HQ :
    ∀ (A B : Type) [TopologicalSpace A] [TopologicalSpace B] (h : Homeomorph A B) (n : ℕ),
      Nonempty (VFC.HQ n A ≃ₗ[ℚ] VFC.HQ n B) ∧
        Module.finrank ℚ (VFC.HQ n A) = Module.finrank ℚ (VFC.HQ n B) := by
  intro A B _ _ h n
  exact ⟨⟨homeoHQ h n⟩, (homeoHQ h n).finrank_eq⟩

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Gluing.Euler.Homeo

end
