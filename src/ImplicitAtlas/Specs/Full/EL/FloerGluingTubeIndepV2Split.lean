import ImplicitAtlas.Specs.Full.EL.FloerGluingTubeIndepSplit

/-!
# Flat split specification (v2) for `XT3_FA2_HOFER_GLUE_INDEP_TUBE` ([FH93, Prop. 9 & Thm. 10]; Pardon §C.13.5)

Replaces the invalidated unconstrained `FloerTubeLinearGluing` sub-goal with two independent
flat sub-goals reusing the already-completed `Tube.Geom` and `Tube.Det`.
-/

open scoped TensorProduct

noncomputable section

namespace ImplicitAtlas.Full.EL

open FamilyDet

/-- Scale-invariant contractive right-inverse and positive-determinant endpoint comparison data
along a geometric tube deformation family `F`. -/
structure FloerTubeContractiveData
    {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    {A₁ A₂ : FloerTube q} {L : ℝ}
    (F : FloerTubeDeformFamily m₁ m₂ A₁ A₂ L)
    (S₁ : FloerStabilization F.d₁) (S₂ : FloerStabilization F.d₂)
    (κ₁ : (stabilizedKernel m₁.op S₁.L₁ × stabilizedKernel m₂.op S₁.L₂) ≃ₗ[ℝ]
      stabilizedKernel F.d₁.glued.op S₁.L₃)
    (κ₂ : (stabilizedKernel m₁.op S₂.L₁ × stabilizedKernel m₂.op S₂.L₂) ≃ₗ[ℝ]
      stabilizedKernel F.d₂.glued.op S₂.L₃) where
  L3_match : HEq (F.transport.exit.toLinearMap.comp S₁.L₃)
    (F.transport.exit'.toLinearMap.comp S₂.L₃)
  R₀ : F.transport.Y →L[ℝ] Aux (S₁.n₁ + S₁.n₂) × F.transport.W
  R₀_right_inv : ∀ y : F.transport.Y,
    stabilizedValue (F.transport.path 0).1 (F.transport.exit.toLinearMap.comp S₁.L₃) (R₀ y) = y
  pert_small : ∀ t : unitInterval,
    ‖((F.transport.path t).1 - (F.transport.path 0).1).comp
      ((ContinuousLinearMap.snd ℝ (Aux (S₁.n₁ + S₁.n₂)) F.transport.W).comp R₀)‖ ≤ (1 / 4 : ℝ)
  R₁ : F.transport.Y →L[ℝ] Aux (S₁.n₁ + S₁.n₂) × F.transport.W
  R₁_compat : ∀ y : F.transport.Y,
    R₁ (stabilizedValue (F.transport.path 1).1
      (F.transport.exit.toLinearMap.comp S₁.L₃) (R₀ y)) = R₀ y
  transition :
    (stabilizedKernel m₁.op S₁.L₁ × stabilizedKernel m₂.op S₁.L₂) ≃ₗ[ℝ]
      (stabilizedKernel m₁.op S₁.L₁ × stabilizedKernel m₂.op S₁.L₂)
  transition_spec : ∀
    (x₁ : stabilizedKernel m₁.op S₁.L₁ × stabilizedKernel m₂.op S₁.L₂)
    (x₂ : stabilizedKernel m₁.op S₂.L₁ × stabilizedKernel m₂.op S₂.L₂),
    HEq (transition x₁) x₂ →
    let v₁ : Aux (S₁.n₁ + S₁.n₂) × F.transport.W :=
      ((κ₁ x₁ : Aux (S₁.n₁ + S₁.n₂) × F.d₁.glued.W).1,
        F.transport.entry (κ₁ x₁ : Aux (S₁.n₁ + S₁.n₂) × F.d₁.glued.W).2)
    let v₂ : Aux (S₂.n₁ + S₂.n₂) × F.transport.W :=
      ((κ₂ x₂ : Aux (S₂.n₁ + S₂.n₂) × F.d₂.glued.W).1,
        F.transport.entry' (κ₂ x₂ : Aux (S₂.n₁ + S₂.n₂) × F.d₂.glued.W).2)
    HEq (v₁ - R₁ (stabilizedValue (F.transport.path 1).1
      (F.transport.exit.toLinearMap.comp S₁.L₃) v₁)) v₂
  transition_det_pos : 0 < LinearMap.det transition.toLinearMap

/-- Sub-goal 1: existence of a tube deformation family with scale-invariant contractive right
inverse and positive-determinant endpoint kernel transition for all sufficiently large `L`. -/
noncomputable def FloerTubeContractiveExist : Prop :=
  ∀ {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m₁ : FloerModelledDatum T p q k δ) (m₂ : FloerModelledDatum T q r k δ),
    m₁.stage.path.matches m₂.stage.path →
    ∀ (A₁ A₂ : FloerTube q)
      (C₁ : FloerCompactStabilization m₁) (C₂ : FloerCompactStabilization m₂)
      (I : AuxInnerProduct (C₁.n + C₂.n)),
      ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L →
        ∃ F : FloerTubeDeformFamily m₁ m₂ A₁ A₂ L,
          ∀ (S₁ : FloerStabilization F.d₁) (S₂ : FloerStabilization F.d₂)
            (κ₁ : (stabilizedKernel m₁.op S₁.L₁ × stabilizedKernel m₂.op S₁.L₂) ≃ₗ[ℝ]
              stabilizedKernel F.d₁.glued.op S₁.L₃)
            (κ₂ : (stabilizedKernel m₁.op S₂.L₁ × stabilizedKernel m₂.op S₂.L₂) ≃ₗ[ℝ]
              stabilizedKernel F.d₂.glued.op S₂.L₃),
            S₁.Matches C₁ C₂ I → S₁.Glued κ₁ →
            S₂.Matches C₁ C₂ I → S₂.Glued κ₂ →
            Nonempty (FloerTubeContractiveData F S₁ S₂ κ₁ κ₂)

/-- Sub-goal 2: construction of a continuous `FloerTubeKernelFamily` from any contractive
right-inverse and positive-determinant endpoint transition datum. -/
noncomputable def FloerTubeKernelFromContractive : Prop :=
  ∀ {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    {A₁ A₂ : FloerTube q} {L : ℝ}
    (F : FloerTubeDeformFamily m₁ m₂ A₁ A₂ L)
    (S₁ : FloerStabilization F.d₁) (S₂ : FloerStabilization F.d₂)
    (κ₁ : (stabilizedKernel m₁.op S₁.L₁ × stabilizedKernel m₂.op S₁.L₂) ≃ₗ[ℝ]
      stabilizedKernel F.d₁.glued.op S₁.L₃)
    (κ₂ : (stabilizedKernel m₁.op S₂.L₁ × stabilizedKernel m₂.op S₂.L₂) ≃ₗ[ℝ]
      stabilizedKernel F.d₂.glued.op S₂.L₃),
    FloerTubeContractiveData F S₁ S₂ κ₁ κ₂ →
    Nonempty (FloerTubeKernelFamily F S₁ S₂ κ₁ κ₂)

end ImplicitAtlas.Full.EL

end
