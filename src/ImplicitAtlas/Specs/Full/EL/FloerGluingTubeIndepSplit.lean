import ImplicitAtlas.Specs.Full.EL.FloerGluingChoiceIndepSplit

/-!
# Split specification for `XT3_FA2_HOFER_GLUE_INDEP_TUBE` ([FH93, Prop. 9 & Thm. 10]; Pardon §C.13.5)

Decomposes `FloerGluingTubeIndep` into three independent flat sub-goals:
1. `FloerTubeGeomDeform` (`XT3_FA2_HOFER_GLUE_INDEP_TUBE_GEOM`):
   Continuous 1-parameter geometric deformation `FloerTubeDeformFamily m₁ m₂ A₁ A₂ L`
   interpolating between pregluing diagrams in tubes `A₁` and `A₂` at sufficiently large
   neck length `L`, keeping `H`, `J`, maps, and bundle transports fixed outside `|s| ≤ 1`.
2. `FloerTubeLinearGluing` (`XT3_FA2_HOFER_GLUE_INDEP_TUBE_LIN`):
   Continuous family of surjective glued stabilizations `L3Fam` and kernel isomorphisms `κFam`
   along `F.transport.path` (`FloerTubeKernelFamily`) at sufficiently large neck length `L`.
3. `FloerTubeDetCompat` (`XT3_FA2_HOFER_GLUE_INDEP_TUBE_DET`):
   Determinant-line compatibility `FloerGluingCompat h F.d₁ F.d₂ Φ₁ Φ₂` deduced from
   `FloerTubeDeformFamily` and `FloerTubeKernelFamily`.
-/

open scoped TensorProduct

noncomputable section

namespace ImplicitAtlas.Full.EL

open FamilyDet
open ImplicitAtlas.Full.AN (FloerTime)

/-- Continuous 1-parameter geometric deformation between pregluing diagrams in tubes `A₁` and `A₂`
at a common neck length `L`, supported in the neck region `|s| ≤ 1`. -/
structure FloerTubeDeformFamily
    {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m₁ : FloerModelledDatum T p q k δ) (m₂ : FloerModelledDatum T q r k δ)
    (A₁ A₂ : FloerTube q) (L : ℝ) where
  d₁ : FloerGluingDiagram m₁ m₂
  d₂ : FloerGluingDiagram m₁ m₂
  preglue₁ : d₁.IsPregluing A₁ L
  l2Full₁ : d₁.L2Sub = ⊤
  preglue₂ : d₂.IsPregluing A₂ L
  l2Full₂ : d₂.L2Sub = ⊤
  transport : FloerTransport d₁.glued d₂.glued
  dataFam : FloerDataFamily d₁.glued d₂.glued
    transport.W transport.Y transport.entry transport.exit transport.entry' transport.exit'
    (fun t => (transport.path t).1)
  weight_const : ∀ t : unitInterval, dataFam.weight t = δ
  path_const : ∀ t : unitInterval, (dataFam.stage t).path = d₁.glued.stage.path
  map_agree_outside : ∀ (t : unitInterval) (τ : FloerTime) (s : ℝ), 1 ≤ |s| →
    (dataFam.stage t).map.u (τ, s) = d₁.glued.stage.map.u (τ, s)
  srcTransport_outside : ∀ (t : unitInterval) (y : PlaneCoord), 1 ≤ |y 1| →
    dataFam.srcTransport t y = ContinuousLinearEquiv.refl ℝ T.E
  tgtTransport_outside : ∀ (t : unitInterval) (y : PlaneCoord), 1 ≤ |y 1| →
    dataFam.tgtTransport t y = ContinuousLinearEquiv.refl ℝ T.E

/-- Continuous family of surjective glued stabilizations and kernel isomorphisms along
`F.transport.path` connecting endpoint glued data `(S₁, κ₁)` and `(S₂, κ₂)`. -/
structure FloerTubeKernelFamily
    {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    {A₁ A₂ : FloerTube q} {L : ℝ}
    (F : FloerTubeDeformFamily m₁ m₂ A₁ A₂ L)
    (S₁ : FloerStabilization F.d₁) (S₂ : FloerStabilization F.d₂)
    (κ₁ : (stabilizedKernel m₁.op S₁.L₁ × stabilizedKernel m₂.op S₁.L₂) ≃ₗ[ℝ]
      stabilizedKernel F.d₁.glued.op S₁.L₃)
    (κ₂ : (stabilizedKernel m₁.op S₂.L₁ × stabilizedKernel m₂.op S₂.L₂) ≃ₗ[ℝ]
      stabilizedKernel F.d₂.glued.op S₂.L₃) where
  L3Fam : unitInterval → Aux (S₁.n₁ + S₁.n₂) →ₗ[ℝ] F.transport.Y
  continuous_L3 : ∀ a : Aux (S₁.n₁ + S₁.n₂), Continuous (fun t => L3Fam t a)
  surj : ∀ t : unitInterval, Function.Surjective (stabilizedValue (F.transport.path t).1 (L3Fam t))
  L3_zero : L3Fam 0 = F.transport.exit.toLinearMap.comp S₁.L₃
  L3_one : HEq (L3Fam 1) (F.transport.exit'.toLinearMap.comp S₂.L₃)
  κFam : ∀ t : unitInterval,
    (stabilizedKernel m₁.op S₁.L₁ × stabilizedKernel m₂.op S₁.L₂) ≃ₗ[ℝ]
      stabilizedKernel (F.transport.path t).1 (L3Fam t)
  continuous_κ : ∀ x,
    Continuous (fun t => (κFam t x : Aux (S₁.n₁ + S₁.n₂) × F.transport.W))
  κ_zero : ∀ x,
    (κFam 0 x : Aux (S₁.n₁ + S₁.n₂) × F.transport.W) =
      ((κ₁ x : Aux (S₁.n₁ + S₁.n₂) × F.d₁.glued.W).1,
        F.transport.entry (κ₁ x : Aux (S₁.n₁ + S₁.n₂) × F.d₁.glued.W).2)
  κ_one : ∀ x₁ x₂, HEq x₁ x₂ →
    HEq (κFam 1 x₁ : Aux (S₁.n₁ + S₁.n₂) × F.transport.W)
      ((κ₂ x₂ : Aux (S₂.n₁ + S₂.n₂) × F.d₂.glued.W).1,
        F.transport.entry' (κ₂ x₂ : Aux (S₂.n₁ + S₂.n₂) × F.d₂.glued.W).2)

/-- Sub-goal 1: existence of a geometric tube deformation family for all sufficiently large `L`. -/
noncomputable def FloerTubeGeomDeform : Prop :=
  ∀ {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m₁ : FloerModelledDatum T p q k δ) (m₂ : FloerModelledDatum T q r k δ),
    m₁.stage.path.matches m₂.stage.path →
    ∀ (A₁ A₂ : FloerTube q),
      ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L →
        Nonempty (FloerTubeDeformFamily m₁ m₂ A₁ A₂ L)

/-- Sub-goal 2: existence of a continuous kernel-gluing family along a tube deformation for all
sufficiently large `L`. -/
noncomputable def FloerTubeLinearGluing : Prop :=
  ∀ {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m₁ : FloerModelledDatum T p q k δ) (m₂ : FloerModelledDatum T q r k δ),
    m₁.stage.path.matches m₂.stage.path →
    ∀ (A₁ A₂ : FloerTube q)
      (C₁ : FloerCompactStabilization m₁) (C₂ : FloerCompactStabilization m₂)
      (I : AuxInnerProduct (C₁.n + C₂.n)),
      ∃ L₀ : ℝ, ∀ (L : ℝ), L₀ ≤ L →
        ∀ (F : FloerTubeDeformFamily m₁ m₂ A₁ A₂ L)
          (S₁ : FloerStabilization F.d₁) (S₂ : FloerStabilization F.d₂)
          (κ₁ : (stabilizedKernel m₁.op S₁.L₁ × stabilizedKernel m₂.op S₁.L₂) ≃ₗ[ℝ]
            stabilizedKernel F.d₁.glued.op S₁.L₃)
          (κ₂ : (stabilizedKernel m₁.op S₂.L₁ × stabilizedKernel m₂.op S₂.L₂) ≃ₗ[ℝ]
            stabilizedKernel F.d₂.glued.op S₂.L₃),
          S₁.Matches C₁ C₂ I → S₁.Glued κ₁ →
          S₂.Matches C₁ C₂ I → S₂.Glued κ₂ →
          Nonempty (FloerTubeKernelFamily F S₁ S₂ κ₁ κ₂)

/-- Sub-goal 3: determinant-line compatibility along a tube deformation family equipped with a
continuous kernel-gluing family. -/
noncomputable def FloerTubeDetCompat : Prop :=
  ∀ (h : PathLifting) {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    {A₁ A₂ : FloerTube q} {L : ℝ}
    (F : FloerTubeDeformFamily m₁ m₂ A₁ A₂ L)
    (C₁ : FloerCompactStabilization m₁) (C₂ : FloerCompactStabilization m₂)
    (I : AuxInnerProduct (C₁.n + C₂.n))
    (S₁ : FloerStabilization F.d₁) (S₂ : FloerStabilization F.d₂)
    (κ₁ : (stabilizedKernel m₁.op S₁.L₁ × stabilizedKernel m₂.op S₁.L₂) ≃ₗ[ℝ]
      stabilizedKernel F.d₁.glued.op S₁.L₃)
    (κ₂ : (stabilizedKernel m₁.op S₂.L₁ × stabilizedKernel m₂.op S₂.L₂) ≃ₗ[ℝ]
      stabilizedKernel F.d₂.glued.op S₂.L₃)
    (Φ₁ : (m₁.orientation ⊗[ℤ] m₂.orientation) ≃ₗ[ℤ] F.d₁.glued.orientation)
    (Φ₂ : (m₁.orientation ⊗[ℤ] m₂.orientation) ≃ₗ[ℤ] F.d₂.glued.orientation),
    S₁.Matches C₁ C₂ I → FloerGluingFormula F.d₁ S₁ κ₁ Φ₁ →
    S₂.Matches C₁ C₂ I → FloerGluingFormula F.d₂ S₂ κ₂ Φ₂ →
    FloerTubeKernelFamily F S₁ S₂ κ₁ κ₂ →
    FloerGluingCompat h F.d₁ F.d₂ Φ₁ Φ₂

end ImplicitAtlas.Full.EL

end
