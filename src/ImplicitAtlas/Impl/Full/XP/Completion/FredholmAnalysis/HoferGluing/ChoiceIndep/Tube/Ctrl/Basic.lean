import ImplicitAtlas.Specs.Full.EL.FloerGluingTubeIndepCtrlSplit
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.L3.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Neumann.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal.Basic

/-!
# Reduction for `XT3_FA2_HOFER_GLUE_INDEP_TUBE_CTRL`

Combines the three independent flat sub-goals:
1. `L3.proved : FloerTubeStabMatch`
2. `Neumann.proved : FloerTubeContractiveAssembly`
3. `Anal.proved : FloerTubeAnalyticControl`
to prove `FloerTubeContractiveExist`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl

open ImplicitAtlas.Full.EL

theorem proved : FloerTubeContractiveExist := by
  intro T p q r k δ m₁ m₂ hm A₁ A₂ C₁ C₂ I
  obtain ⟨L₁, hL₁⟩ := L3.proved m₁ m₂ hm A₁ A₂ C₁ C₂ I
  obtain ⟨L₂, hL₂⟩ := Anal.proved m₁ m₂ hm A₁ A₂ C₁ C₂ I
  refine ⟨max L₁ L₂, fun L hL => ?_⟩
  obtain ⟨F, hAnal⟩ := hL₂ L ((le_max_right L₁ L₂).trans hL)
  refine ⟨F, fun S₁ S₂ κ₁ κ₂ hM₁ hG₁ hM₂ hG₂ => ?_⟩
  have hL3 := hL₁ L ((le_max_left L₁ L₂).trans hL) F S₁ S₂ hM₁ hM₂
  obtain ⟨B⟩ := hAnal S₁ S₂ κ₁ κ₂ hM₁ hG₁ hM₂ hG₂
  exact Neumann.proved F C₁ C₂ I S₁ S₂ κ₁ κ₂ hM₁ hM₂ hL3 B

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl

end
