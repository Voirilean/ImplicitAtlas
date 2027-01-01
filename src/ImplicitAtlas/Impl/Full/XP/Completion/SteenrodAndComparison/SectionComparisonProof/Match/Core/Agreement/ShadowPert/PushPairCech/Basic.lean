import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowPert.PushPairCech.Main

/-!
# The Čech comparison on nerve cocycles

The sign obtained is `ε d = 1` for every `d`.
-/

open CategoryTheory

noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowPert.PushPairCech

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.NervePairingParts

/-- The Čech comparison holds with the sign `1` in every degree. -/
theorem cechComparisonAt_one : CechComparisonAt (fun _ => 1) := by
  intro X _ _ _
  refine ⟨fun F q => kappa F q, fun F G u q z => kappa_natural F G u q z,
    fun F q z => kappa_aug F q z, ?_⟩
  intro F hF S lam hlam g d P c hc P' hP hsec x hx zb hz
  rw [Units.val_one, one_smul]
  exact kappa_bChain F hF S lam hlam g d P c hc P' hP hsec x hx zb hz

theorem proved : CechComparisonStatement := ⟨fun _ => 1, cechComparisonAt_one⟩

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowPert.PushPairCech
end
