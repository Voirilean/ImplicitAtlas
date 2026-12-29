import ImplicitAtlas.Specs.Full.EL.FloerGluingTubeIndepV2Split

/-!
# Flat split specification for `XT3_FA2_HOFER_GLUE_INDEP_TUBE_CTRL` ([FH93, Prop. 9 & Thm. 10]; Pardon §C.13.5)

Decomposes `FloerTubeContractiveExist` into three independent flat sub-goals:
1. `FloerTubeStabMatch` (`XT3_FA2_HOFER_GLUE_INDEP_TUBE_CTRL_L3`):
   Exterior support match of glued stabilizations `S₁.L₃` and `S₂.L₃` along any
   `FloerTubeDeformFamily` at sufficiently large neck length `L`.
2. `FloerTubeContractiveAssembly` (`XT3_FA2_HOFER_GLUE_INDEP_TUBE_CTRL_NEUMANN`):
   Pure functional-analytic Neumann-series construction of `R₁` and finite-dimensional
   positive-determinant kernel transition `transition` from `L3_match` and
   `FloerTubeAnalyticBound`.
3. `FloerTubeAnalyticControl` (`XT3_FA2_HOFER_GLUE_INDEP_TUBE_CTRL_ANAL`):
   Existence of a `FloerTubeDeformFamily` equipped with `FloerTubeAnalyticBound`
   (contractive right inverse `R₀` and endpoint `L²` closeness) for all sufficiently large `L`.
-/

open scoped TensorProduct

noncomputable section

namespace ImplicitAtlas.Full.EL

open FamilyDet

/-- Analytic right-inverse contraction and endpoint `L²` kernel closeness data along a tube
deformation family `F`. -/
structure FloerTubeAnalyticBound
    {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    {A₁ A₂ : FloerTube q} {L : ℝ}
    (F : FloerTubeDeformFamily m₁ m₂ A₁ A₂ L)
    (S₁ : FloerStabilization F.d₁) (S₂ : FloerStabilization F.d₂)
    (κ₁ : (stabilizedKernel m₁.op S₁.L₁ × stabilizedKernel m₂.op S₁.L₂) ≃ₗ[ℝ]
      stabilizedKernel F.d₁.glued.op S₁.L₃)
    (κ₂ : (stabilizedKernel m₁.op S₂.L₁ × stabilizedKernel m₂.op S₂.L₂) ≃ₗ[ℝ]
      stabilizedKernel F.d₂.glued.op S₂.L₃) where
  R₀ : F.transport.Y →L[ℝ] Aux (S₁.n₁ + S₁.n₂) × F.transport.W
  R₀_right_inv : ∀ y : F.transport.Y,
    stabilizedValue (F.transport.path 0).1 (F.transport.exit.toLinearMap.comp S₁.L₃) (R₀ y) = y
  pert_small : ∀ t : unitInterval,
    ‖((F.transport.path t).1 - (F.transport.path 0).1).comp
      ((ContinuousLinearMap.snd ℝ (Aux (S₁.n₁ + S₁.n₂)) F.transport.W).comp R₀)‖ ≤ (1 / 4 : ℝ)
  endpoint_l2_close : ∀
    (x₁ : stabilizedKernel m₁.op S₁.L₁ × stabilizedKernel m₂.op S₁.L₂)
    (x₂ : stabilizedKernel m₁.op S₂.L₁ × stabilizedKernel m₂.op S₂.L₂),
    HEq x₁ x₂ → x₁ ≠ 0 →
    ∀ (y : F.transport.Y) (a₂ : Aux (S₂.n₁ + S₂.n₂)),
      let v₁ : Aux (S₁.n₁ + S₁.n₂) × F.transport.W :=
        ((κ₁ x₁ : Aux (S₁.n₁ + S₁.n₂) × F.d₁.glued.W).1,
          F.transport.entry (κ₁ x₁ : Aux (S₁.n₁ + S₁.n₂) × F.d₁.glued.W).2)
      stabilizedValue (F.transport.path 1).1
        (F.transport.exit.toLinearMap.comp S₁.L₃) (v₁ - R₀ y) = 0 →
      HEq (v₁ - R₀ y).1 a₂ →
      let w₂ : F.d₂.glued.W := F.transport.entry'.symm (v₁ - R₀ y).2
      let u₂ : Aux (S₂.n₁ + S₂.n₂) × F.d₂.glued.W := κ₂ x₂
      S₂.innerF (a₂ - u₂.1) (a₂ - u₂.1) +
        F.d₂.inner ⟨w₂ - u₂.2, F.l2Full₂.symm ▸ Submodule.mem_top⟩
          ⟨w₂ - u₂.2, F.l2Full₂.symm ▸ Submodule.mem_top⟩ <
      S₂.innerF u₂.1 u₂.1 +
        F.d₂.inner ⟨u₂.2, F.l2Full₂.symm ▸ Submodule.mem_top⟩
          ⟨u₂.2, F.l2Full₂.symm ▸ Submodule.mem_top⟩

/-- Sub-goal 1: glued stabilizations `S₁.L₃` and `S₂.L₃` match under `F.transport.exit` and
`F.transport.exit'` for all sufficiently large `L`. -/
noncomputable def FloerTubeStabMatch : Prop :=
  ∀ {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m₁ : FloerModelledDatum T p q k δ) (m₂ : FloerModelledDatum T q r k δ),
    m₁.stage.path.matches m₂.stage.path →
    ∀ (A₁ A₂ : FloerTube q)
      (C₁ : FloerCompactStabilization m₁) (C₂ : FloerCompactStabilization m₂)
      (I : AuxInnerProduct (C₁.n + C₂.n)),
      ∃ L₀ : ℝ, ∀ (L : ℝ), L₀ ≤ L →
        ∀ (F : FloerTubeDeformFamily m₁ m₂ A₁ A₂ L)
          (S₁ : FloerStabilization F.d₁) (S₂ : FloerStabilization F.d₂),
          S₁.Matches C₁ C₂ I → S₂.Matches C₁ C₂ I →
          HEq (F.transport.exit.toLinearMap.comp S₁.L₃)
            (F.transport.exit'.toLinearMap.comp S₂.L₃)

/-- Sub-goal 2: pure Neumann-series and finite-dimensional inner-product assembly of
`FloerTubeContractiveData` from `L3_match` and `FloerTubeAnalyticBound`. -/
noncomputable def FloerTubeContractiveAssembly : Prop :=
  ∀ {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    {A₁ A₂ : FloerTube q} {L : ℝ}
    (F : FloerTubeDeformFamily m₁ m₂ A₁ A₂ L)
    (C₁ : FloerCompactStabilization m₁) (C₂ : FloerCompactStabilization m₂)
    (I : AuxInnerProduct (C₁.n + C₂.n))
    (S₁ : FloerStabilization F.d₁) (S₂ : FloerStabilization F.d₂)
    (κ₁ : (stabilizedKernel m₁.op S₁.L₁ × stabilizedKernel m₂.op S₁.L₂) ≃ₗ[ℝ]
      stabilizedKernel F.d₁.glued.op S₁.L₃)
    (κ₂ : (stabilizedKernel m₁.op S₂.L₁ × stabilizedKernel m₂.op S₂.L₂) ≃ₗ[ℝ]
      stabilizedKernel F.d₂.glued.op S₂.L₃),
    S₁.Matches C₁ C₂ I → S₂.Matches C₁ C₂ I →
    HEq (F.transport.exit.toLinearMap.comp S₁.L₃)
      (F.transport.exit'.toLinearMap.comp S₂.L₃) →
    FloerTubeAnalyticBound F S₁ S₂ κ₁ κ₂ →
    Nonempty (FloerTubeContractiveData F S₁ S₂ κ₁ κ₂)

/-- Sub-goal 3: existence of a geometric tube deformation family equipped with
`FloerTubeAnalyticBound` for all sufficiently large `L`. -/
noncomputable def FloerTubeAnalyticControl : Prop :=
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
            Nonempty (FloerTubeAnalyticBound F S₁ S₂ κ₁ κ₂)

end ImplicitAtlas.Full.EL

end
