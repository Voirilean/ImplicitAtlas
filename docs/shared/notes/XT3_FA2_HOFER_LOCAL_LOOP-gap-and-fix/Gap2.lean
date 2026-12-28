import ImplicitAtlas.Specs.Full.EL.FloerHoferOrientation

/-!
Feasibility evidence for the repaired `XT3_FA2_HOFER_LOCAL_LOOP` (checked only, not submitted):
the identity conjugation carries the identity isomorphism of orientation lines, so the constant
self-transport (constant family of Floer data) has `orientation h = LinearEquiv.refl ℤ _`.
Combined with the proposed third hypothesis (path independence) this gives the card's
conclusion; `δ ≤ 0` is vacuous by `transport_weight_pos` (see `Gap.lean`).
-/

noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.LoopTriviality

open ImplicitAtlas.Full.EL

/-- `DetFrame.transport` along identity isomorphisms is the identity. -/
theorem detframe_transport_refl {A C : Type} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup C] [Module ℝ C] (a : DetFrame.Frame A) (c : DetFrame.Frame C) :
    DetFrame.transport a c (LinearEquiv.refl ℝ A) (LinearEquiv.refl ℝ C) =
      LinearEquiv.refl ℝ (topRealForms A →ₗ[ℝ] topRealForms C) := by
  have key : ∀ {V : Type} [AddCommGroup V] [Module ℝ V] (b : DetFrame.Frame V),
      Basis.map b (LinearEquiv.refl ℝ V) = b := by
    intro V _ _ b
    ext i
    simp
  have h1 : DetFrame.push a (LinearEquiv.refl ℝ A) = a := by
    simp [DetFrame.push, key]
  have h2 : DetFrame.push c (LinearEquiv.refl ℝ C) = c := by
    simp [DetFrame.push, key]
  simp [DetFrame.transport, h1, h2]

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.LoopTriviality
end
