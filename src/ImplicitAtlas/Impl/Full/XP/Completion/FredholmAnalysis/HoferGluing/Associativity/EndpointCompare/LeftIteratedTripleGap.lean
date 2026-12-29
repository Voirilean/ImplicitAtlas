import ImplicitAtlas.Specs.Full.EL.FloerGluingAssocEndpointLeftSplit
import ImplicitAtlas.Specs.Full.EL.FloerGluingAssocEndpointLeftIterSplit
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.EndpointCompare.LeftIterated.Base
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.EndpointCompare.LeftIterated.TubeProj
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.EndpointCompare.LeftIterated.ShiftOps
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.EndpointCompare.LeftIterated.Stage1
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.EndpointCompare.LeftIterated.Stage2

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.EndpointCompare.LeftIteratedTripleGap

open ImplicitAtlas.Full.EL.FloerGluingAssoc

theorem proved : EndpointLeftIteratedTripleGapStep := by
  have hBase : EndpointLeftIterBaseBundle := LeftIterated.Base.proved
  have hTube : EndpointLeftIterTubeProjBundle := LeftIterated.TubeProj.proved
  have hOps : EndpointLeftIterShiftOpsBundle := LeftIterated.ShiftOps.proved hTube
  intro T p q r s k δ D
  obtain ⟨M_cut, hM_cut_ge, hM_cut⟩ :=
    hBase.cutoff_tail_bound D (1 / 20 : ℝ) (by norm_num)
  obtain ⟨M_s1, hM_s1_ge, hM_s1⟩ :=
    LeftIterated.Stage1.proved hBase hTube hOps D (1 / 20 : ℝ) (by norm_num)
  obtain ⟨M_s2, hM_s2_ge, hM_s2⟩ :=
    LeftIterated.Stage2.proved hBase hTube hOps D (1 / 20 : ℝ) (by norm_num)
  refine ⟨max M_cut (max M_s1 M_s2), le_trans hM_cut_ge (le_max_left _ _), ?_⟩
  intro L₁ L₂ L'₂ L'₁ gL gR F hL₁ hL₂ _ _ x
  have hL₁_cut : M_cut ≤ L₁ := le_trans (le_max_left _ _) hL₁
  have hL₂_cut : M_cut + L₁ ≤ L₂ := le_trans (add_le_add_right (le_max_left _ _) L₁) hL₂
  have hL₁_s1 : M_s1 ≤ L₁ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL₁
  have hL₁_s2 : M_s2 ≤ L₁ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL₁
  have hL₂_s2 : M_s2 + L₁ ≤ L₂ :=
    le_trans (add_le_add_right (le_trans (le_max_right _ _) (le_max_right _ _)) L₁) hL₂
  have hcut := hM_cut L₁ L₂ L'₂ L'₁ gL gR F hL₁_cut hL₂_cut x
  have hs1 := hM_s1 L₁ L₂ gL hL₁_s1 x
  obtain ⟨z, hz⟩ := hM_s2 L₁ L₂ L'₂ L'₁ gL gR F hL₁_s2 hL₂_s2 x
  have htri := hBase.iterated_two_residuals_le gL gR F x z
  dsimp only at htri hs1
  linarith

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.EndpointCompare.LeftIteratedTripleGap

end
