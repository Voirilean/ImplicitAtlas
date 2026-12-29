import ImplicitAtlas.Specs.Full.EL.FloerGluingNaturalitySplit

/-!
# Split specification for `XT3_FA2_HOFER_GLUE_NAT_MAP`
-/

open scoped TensorProduct

noncomputable section

namespace ImplicitAtlas.Full.EL

open FamilyDet
open ImplicitAtlas.Full.AN (FloerTime)

/-- Pointwise stabilizability of a continuous operator path at auxiliary dimension `n`. -/
def FloerPathPointwiseStabilizable {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m m' : FloerModelledDatum T p q k δ} (t : FloerTransport m m') (n : ℕ) : Prop :=
  ∀ τ : unitInterval, ∃ ℓ : Aux n →ₗ[ℝ] t.Y,
    Function.Surjective (stabilizedValue (t.path τ).1 ℓ)

/-- Long-neck gluing data with pointwise stabilizable operator paths. -/
noncomputable def FloerGluingPairStabilizable {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m₁ m₁' : FloerModelledDatum T p q k δ)
    (m₂ m₂' : FloerModelledDatum T q r k δ) : Prop :=
  ∃ (A : FloerTube q)
    (C₁₀ : FloerCompactStabilization m₁) (C₂₀ : FloerCompactStabilization m₂)
    (C₁₁ : FloerCompactStabilization m₁') (C₂₁ : FloerCompactStabilization m₂')
    (I₀ : AuxInnerProduct (C₁₀.n + C₂₀.n)) (I₁ : AuxInnerProduct (C₁₁.n + C₂₁.n))
    (L₀ : ℝ),
    C₁₀.n = C₁₁.n ∧ C₂₀.n = C₂₁.n ∧
    ∀ L : ℝ, L₀ ≤ L →
      ∃ (d₀ : FloerGluingDiagram m₁ m₂) (S₀ : FloerStabilization d₀)
        (κ₀ : (stabilizedKernel m₁.op S₀.L₁ × stabilizedKernel m₂.op S₀.L₂) ≃ₗ[ℝ]
          stabilizedKernel d₀.glued.op S₀.L₃)
        (d₁ : FloerGluingDiagram m₁' m₂') (S₁ : FloerStabilization d₁)
        (κ₁ : (stabilizedKernel m₁'.op S₁.L₁ × stabilizedKernel m₂'.op S₁.L₂) ≃ₗ[ℝ]
          stabilizedKernel d₁.glued.op S₁.L₃)
        (t₁ : FloerTransport m₁ m₁') (t₂ : FloerTransport m₂ m₂')
        (t₃ : FloerTransport d₀.glued d₁.glued),
        d₀.IsPregluing A L ∧ S₀.Matches C₁₀ C₂₀ I₀ ∧ S₀.Glued κ₀ ∧
        d₁.IsPregluing A L ∧ S₁.Matches C₁₁ C₂₁ I₁ ∧ S₁.Glued κ₁ ∧
        FloerPathPointwiseStabilizable t₁ S₀.n₁ ∧
        FloerPathPointwiseStabilizable t₂ S₀.n₂ ∧
        FloerPathPointwiseStabilizable t₃ (S₀.n₁ + S₀.n₂)

/-- Child 1: selection of continuous kernel-gluing families along transports from
pointwise stabilizability. -/
noncomputable def FloerGluingKernelFamilySelection : Prop :=
  ∀ {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m₁ m₁' : FloerModelledDatum T p q k δ}
    {m₂ m₂' : FloerModelledDatum T q r k δ}
    (d₀ : FloerGluingDiagram m₁ m₂) (S₀ : FloerStabilization d₀)
    (κ₀ : (stabilizedKernel m₁.op S₀.L₁ × stabilizedKernel m₂.op S₀.L₂) ≃ₗ[ℝ]
      stabilizedKernel d₀.glued.op S₀.L₃)
    (d₁ : FloerGluingDiagram m₁' m₂') (S₁ : FloerStabilization d₁)
    (κ₁ : (stabilizedKernel m₁'.op S₁.L₁ × stabilizedKernel m₂'.op S₁.L₂) ≃ₗ[ℝ]
      stabilizedKernel d₁.glued.op S₁.L₃)
    (t₁ : FloerTransport m₁ m₁') (t₂ : FloerTransport m₂ m₂')
    (t₃ : FloerTransport d₀.glued d₁.glued),
    S₀.n₁ = S₁.n₁ →
    S₀.n₂ = S₁.n₂ →
    FloerPathPointwiseStabilizable t₁ S₀.n₁ →
    FloerPathPointwiseStabilizable t₂ S₀.n₂ →
    FloerPathPointwiseStabilizable t₃ (S₀.n₁ + S₀.n₂) →
    Nonempty (FloerGluingKernelFamily d₀ S₀ κ₀ d₁ S₁ κ₁ t₁ t₂ t₃)

/-- Child 2: local uniform gluing data with pointwise stabilizable transports for
fixed-path continuous stage curves. -/
noncomputable def FloerMapDeformLocalPairStabilizable : Prop :=
  FloerGluingPreglue →
  FloerGluingLinear →
  ∀ {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ} {R₁ R₂ : ℕ}
    (γ₁ : unitInterval → FloerStage T p q k δ R₁)
    (γ₂ : unitInterval → FloerStage T q r k δ R₂),
    @Continuous unitInterval (FloerStage T p q k δ R₁) inferInstance
      (FloerStage.standard T p q k δ R₁) γ₁ →
    @Continuous unitInterval (FloerStage T q r k δ R₂) inferInstance
      (FloerStage.standard T q r k δ R₂) γ₂ →
    (∀ t, (γ₁ t).path = (γ₁ 0).path) →
    (∀ t, (γ₂ t).path = (γ₂ 0).path) →
    (γ₁ 0).path.matches (γ₂ 0).path →
    ∀ t₀ : unitInterval, ∃ U : Set unitInterval, IsOpen U ∧ t₀ ∈ U ∧
      ∀ s ∈ U, ∀ t ∈ U,
        ∃ (m₁s m₁t : FloerModelledDatum T p q k δ)
          (m₂s m₂t : FloerModelledDatum T q r k δ),
          m₁s.stage.path = (γ₁ s).path ∧ m₁s.stage.map = (γ₁ s).map ∧
          m₁t.stage.path = (γ₁ t).path ∧ m₁t.stage.map = (γ₁ t).map ∧
          m₂s.stage.path = (γ₂ s).path ∧ m₂s.stage.map = (γ₂ s).map ∧
          m₂t.stage.path = (γ₂ t).path ∧ m₂t.stage.map = (γ₂ t).map ∧
          FloerGluingPairStabilizable m₁s m₁t m₂s m₂t

end ImplicitAtlas.Full.EL
