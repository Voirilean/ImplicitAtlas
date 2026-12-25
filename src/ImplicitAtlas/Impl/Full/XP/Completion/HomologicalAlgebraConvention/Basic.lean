import ImplicitAtlas.Specs.Full.HA.HomologicalAlgebraConvention
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SignsAndCones.Proof
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.Proof
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.Descent.Proof
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SheafImages.Proof
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.RelativeDuality.ReliefStalks.Proof
import ImplicitAtlas.Impl.Full.HA.ReliefConvention.Global
import ImplicitAtlas.Impl.Full.HA.ReliefConvention.KSheaf
import ImplicitAtlas.Impl.Full.HA.ReliefConvention.NoBoundary
import ImplicitAtlas.Impl.Full.HA.ReliefConvention.OrientationBoundary
import ImplicitAtlas.Impl.Full.HA.ReliefConvention.OrientationInterior
import ImplicitAtlas.Impl.Full.HA.ReliefConvention.SheafComparison
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.DiagramGluing.Filtration.Proof
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.DiagramGluing.EZChain.Proof
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.DiagramGluing.EZQuasiIso.Proof
import ImplicitAtlas.Impl.Full.HA.HocolimSupport.Shift
import ImplicitAtlas.Impl.Full.HA.HocolimSupport.FlagFiltration
import ImplicitAtlas.Impl.Full.XP.Completion.HomologicalAlgebraConvention.Gluing

/-!
# Pardon, Appendix A under Convention A.0.1

The blocks A.0–A.7 are the accepted proofs of the individual statements.  Lemma A.8.1 is
obtained from the column filtration of the total complex and the closure of homotopy
`K`-sheaves under finite filtrations and shifts.  Lemma A.8.2 is proved in
`HomologicalAlgebraConvention.Gluing`.
-/

noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.HomologicalAlgebraConvention

open ImplicitAtlas.Full.HA ImplicitAtlas.Impl.Full.HA.ReliefConvention

theorem proved : ImplicitAtlas.Full.HA.HomologicalAlgebraConvention := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ImplicitAtlas.Full.XP.signs_cones_proved
  · intro R _ X _ _ _
    exact ImplicitAtlas.Full.XP.cech_purity_proved.2.1 R X
  · intro R X _ _ _ _
    exact ImplicitAtlas.Full.XP.descent_proved
  · intro R X Y _ _ _ _ _ _ _
    exact ImplicitAtlas.Full.XP.images_proved
  · intro R X Y _ _ _ _ _
    exact ImplicitAtlas.Full.XP.cech_purity_proved.1
  · intro R _ n _ M _ _ _ _
    have ob := ImplicitAtlas.Impl.Full.HA.ReliefConvention.orientationBoundary R n M
    refine ⟨ob.1, ob.2.1, ob.2.2,
      ImplicitAtlas.Impl.Full.HA.ReliefConvention.orientationInteriorLocallyFree R n M,
      fun X N hX hN => ?_,
      ImplicitAtlas.Impl.Full.HA.ReliefConvention.noBoundaryRelief R n M⟩
    have hk := ImplicitAtlas.Impl.Full.HA.ReliefConvention.reliefKSheaf R n M X N hX hN
    exact ⟨hk.1, hk.2, ImplicitAtlas.Full.XP.relief_stalks_proved R n M X N hX hN,
      ImplicitAtlas.Impl.Full.HA.ReliefConvention.reliefSheafComparison R n M X N hX hN⟩
  · intro R _ n _ M _ _ _ _ X N _ _ hX hN
    exact ImplicitAtlas.Impl.Full.HA.ReliefConvention.reliefGlobalComparison R n M X N hX hN
  · exact ImplicitAtlas.Full.XP.diagram_filtration_proved
  · intro R _ S T _ _ _ _
    exact ⟨ImplicitAtlas.Full.XP.diagram_ez_commutes_proved R S T,
      ImplicitAtlas.Full.XP.diagram_ez_quasiiso_proved R S T⟩
  · intro R _ X S _ _ _ _ _ F hF
    obtain ⟨n, P, hP⟩ := ImplicitAtlas.Impl.Full.HA.HocolimSupport.bar_flag_filtration R X S F
    obtain ⟨_, _, hExt⟩ := ImplicitAtlas.Full.XP.mv_proved (R := R) (X := X)
    refine hExt P fun j => ?_
    obtain ⟨p, σ, hg⟩ := hP j
    rw [hg]
    exact ImplicitAtlas.Impl.Full.HA.HocolimSupport.homK_shift_general R X
      (F.obj (σ 0) (σ (Fin.last p)) (σ.monotone (Fin.zero_le _))) (p : ℤ)
      (hF (σ 0) (σ (Fin.last p)) (σ.monotone (Fin.zero_le _)))
  · intro R _ X ι _ _ _ _
    exact ImplicitAtlas.Full.HA.PureGluingProof.pureGluing R X ι

end ImplicitAtlas.Impl.Full.XP.Completion.HomologicalAlgebraConvention
end
