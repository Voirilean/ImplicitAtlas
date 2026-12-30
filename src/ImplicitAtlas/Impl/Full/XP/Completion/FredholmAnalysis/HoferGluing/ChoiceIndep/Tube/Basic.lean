import ImplicitAtlas.Specs.Full.EL.FloerGluingTubeIndepV2Split
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Kers.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Det.Basic

set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 2000000

open scoped TensorProduct
open ImplicitAtlas.Full.EL

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube

theorem proved : FloerGluingTubeIndep := by
  intro huniq _hpreglue hlinear h T p q r k δ m₁ m₂ hm A₁ A₂ C₁ C₂ I M
  obtain ⟨L_ctrl, hctrl⟩ := Ctrl.proved m₁ m₂ hm A₁ A₂ C₁ C₂ I
  obtain ⟨L_lin1, hlin1⟩ := hlinear m₁ m₂ hm A₁ C₁ C₂ I
  obtain ⟨L_lin2, hlin2⟩ := hlinear m₁ m₂ hm A₂ C₁ C₂ I
  let L : ℝ := max (max M L_ctrl) (max L_lin1 L_lin2)
  have hM : M ≤ L := (le_max_left M L_ctrl).trans (le_max_left _ _)
  have hL_ctrl : L_ctrl ≤ L := (le_max_right M L_ctrl).trans (le_max_left _ _)
  have hL_lin1 : L_lin1 ≤ L := (le_max_left L_lin1 L_lin2).trans (le_max_right _ _)
  have hL_lin2 : L_lin2 ≤ L := (le_max_right L_lin1 L_lin2).trans (le_max_right _ _)
  obtain ⟨F, hF⟩ := hctrl L hL_ctrl
  obtain ⟨S₁, κ₁, hS₁, hκ₁⟩ := hlin1 L F.d₁ F.preglue₁ F.l2Full₁ hL_lin1
  obtain ⟨S₂, κ₂, hS₂, hκ₂⟩ := hlin2 L F.d₂ F.preglue₂ F.l2Full₂ hL_lin2
  obtain ⟨Φ₁, hΦ₁, _⟩ := huniq F.d₁ S₁ κ₁
  obtain ⟨Φ₂, hΦ₂, _⟩ := huniq F.d₂ S₂ κ₂
  obtain ⟨D⟩ := hF S₁ S₂ κ₁ κ₂ hS₁ hκ₁ hS₂ hκ₂
  obtain ⟨K⟩ := Kers.proved F S₁ S₂ κ₁ κ₂ D
  have hcompat : FloerGluingCompat h F.d₁ F.d₂ Φ₁ Φ₂ :=
    Det.proved h F C₁ C₂ I S₁ S₂ κ₁ κ₂ Φ₁ Φ₂ hS₁ hΦ₁ hS₂ hΦ₂ K
  exact ⟨L, F.d₁, F.d₂, S₁, S₂, κ₁, κ₂, Φ₁, Φ₂,
    hM, F.preglue₁, F.l2Full₁, hS₁, hκ₁, hΦ₁,
    F.preglue₂, F.l2Full₂, hS₂, hκ₂, hΦ₂, hcompat⟩

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube
