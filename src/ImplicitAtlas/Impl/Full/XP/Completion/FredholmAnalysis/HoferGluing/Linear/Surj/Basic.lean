import ImplicitAtlas.Specs.Full.EL.FloerGluingSurjRegSplit
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.SurjDefectReg.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.SurjRightInvReg.Basic

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.Surj

open ImplicitAtlas.Full.EL
open FamilyDet

/-- Flat reduction of `FloerGluingLinearSurj` from `FloerGluingPreglueDefectReg` and
`FloerGluingRightInvReg`. -/
theorem proved : FloerGluingLinearSurj := by
  intro T p q r k δ m₁ m₂ hmatch A C₁ C₂ I ε hε
  obtain ⟨C, hC, L₁, hRinv⟩ :=
    ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.SurjRightInvReg.proved
      m₁ m₂ hmatch A C₁ C₂ I
  set δ_err : ℝ := Real.sqrt (ε / C)
  have hδ : 0 < δ_err := Real.sqrt_pos.mpr (div_pos hε hC)
  obtain ⟨L₂, hDef⟩ :=
    ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.SurjDefectReg.proved
      m₁ m₂ hmatch A C₁ C₂ δ_err hδ
  refine ⟨max L₁ L₂, fun L d hpreg hL2 hL L₃ e hStab => ?_⟩
  have hL₁ : L₁ ≤ L := le_trans (le_max_left _ _) hL
  have hL₂ : L₂ ≤ L := le_trans (le_max_right _ _) hL
  obtain ⟨hSurj, hRinv'⟩ := hRinv L d hpreg hL2 hL₁ L₃ e hStab
  refine ⟨hSurj, fun x => ?_⟩
  obtain ⟨η, hrel, hsupp, hreg, hnorm⟩ := hDef L d hpreg hL₂ L₃ e hStab x
  obtain ⟨w, hw_val, hw_norm⟩ :=
    hRinv' (stabilizedValue d.glued.op L₃ (d.preglueKernel e C₁.L C₂.L x)) η hrel hsupp hreg
  let z : stabilizedKernel d.glued.op L₃ :=
    ⟨d.preglueKernel e C₁.L C₂.L x - w,
      LinearMap.mem_ker.mpr (by rw [map_sub, hw_val, sub_self])⟩
  refine ⟨z, ?_⟩
  have hz_sub : d.preglueKernel e C₁.L C₂.L x - z.val = w :=
    sub_sub_cancel (d.preglueKernel e C₁.L C₂.L x) w
  have hnn : 0 ≤ gluingNeckFormNorm d A η := by
    unfold gluingNeckFormNorm chartSobolevNormVec chartSobolevNorm
    exact Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hδx : 0 ≤ δ_err * ‖x‖ := mul_nonneg hδ.le (norm_nonneg x)
  have hsq : (gluingNeckFormNorm d A η) ^ 2 ≤ (δ_err * ‖x‖) ^ 2 := by
    rw [sq, sq]
    exact mul_le_mul hnorm hnorm hnn hδx
  have hCsq : C * (δ_err * ‖x‖) ^ 2 = ε * ‖x‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg hε.le hC.le)]
    field_simp [hC.ne']
  calc
    gluedL2NormSq d hL2 I (d.preglueKernel e C₁.L C₂.L x - z.val)
        = gluedL2NormSq d hL2 I w := by rw [hz_sub]
    _ ≤ C * (gluingNeckFormNorm d A η) ^ 2 := hw_norm
    _ ≤ C * (δ_err * ‖x‖) ^ 2 := mul_le_mul_of_nonneg_left hsq hC.le
    _ = ε * ‖x‖ ^ 2 := hCsq

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.Surj

end
