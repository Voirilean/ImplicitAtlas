import ImplicitAtlas.Impl.Full.AN.TerminalAnalysis.SimplexOrientationLines

noncomputable section
open scoped TensorProduct

namespace ImplicitAtlas.Full.AN.Impl.TerminalAnalysis

open MC.MorseOrientation (tensorCoord tensorCoord_tmul)

/-- Pardon (C.13.2) in the standard coordinates of Remark C.13.1. -/
theorem simplexConcatenationLaw (n : ℕ) (k : Fin (n + 1)) :
    ∃ β, ConcatenationLaw n k β := by
  let targetCoord := tensorCoord (simplexCoord k.val) (simplexCoord (n - k.val))
  refine ⟨((simplexCoord n).trans (LinearEquiv.smulOfUnit ((-1 : ℤˣ) ^ (k.val + 1)))).trans
    targetCoord.symm, ?_⟩
  unfold ConcatenationLaw
  apply targetCoord.injective
  simp [targetCoord, tensorCoord_tmul, simplexCoord_generator, concatSign,
    LinearEquiv.smulOfUnit, Units.smul_def]

/-- Pardon (C.13.3) in the standard coordinates of Remark C.13.1. -/
theorem simplexDeletionLaw (n : ℕ) (k : {j : Fin (n + 1) // 0 < j.val ∧ j.val < n}) :
    ∃ δ, DeletionLaw n k δ := by
  refine ⟨((simplexCoord n).trans (LinearEquiv.smulOfUnit ((-1 : ℤˣ) ^ k.val.val))).trans
    (simplexCoord (n - 1)).symm, ?_⟩
  unfold DeletionLaw
  apply (simplexCoord (n - 1)).injective
  simp [simplexCoord_generator, deletionSign, LinearEquiv.smulOfUnit, Units.smul_def]

theorem simplexBoundaryLaws :
    (∀ (n : ℕ) (k : Fin (n + 1)), ∃ β, ConcatenationLaw n k β) ∧
    (∀ (n : ℕ) (k : {j : Fin (n + 1) // 0 < j.val ∧ j.val < n}), ∃ δ, DeletionLaw n k δ) :=
  ⟨simplexConcatenationLaw, simplexDeletionLaw⟩

end ImplicitAtlas.Full.AN.Impl.TerminalAnalysis
end
