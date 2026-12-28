import ImplicitAtlas.Specs.Full.EL.FloerGluingLinearSplit

/-!
# Flat split specification for `XT3_FA2_HOFER_GLUE_LINEAR_SURJ` ([FH93, Prop. 9]; Pardon §C.7)

Decomposes `FloerGluingLinearSurj` into two independent flat sub-goals:

1. `FloerGluingPreglueDefect` (`XT3_FA2_HOFER_GLUE_LINEAR_SURJ_DEFECT`):
   The defect `stabilizedValue d.glued.op L₃ (d.preglueKernel e C₁.L C₂.L x)` is supported in the
   gluing neck `|s| ≤ 2` and has arbitrarily small neck `W^{k,2}` norm relative to `‖x‖` at long
   necks.
2. `FloerGluingRightInv` (`XT3_FA2_HOFER_GLUE_LINEAR_SURJ_RINV`):
   At long necks, `stabilizedValue d.glued.op L₃` is surjective and admits an `L²`-bounded right
   inverse on neck-supported `(0, 1)`-forms with uniform constant `C > 0` independent of `L` and
   `d`.
-/

open scoped Manifold

noncomputable section

namespace ImplicitAtlas.Full.EL

open FamilyDet
open ImplicitAtlas.Full.AN (FloerTime)

/-- The neck box `[0, 1] × [-2, 2]` in `PlaneCoord = Fin 2 → ℝ`. -/
def gluingNeckBox : Set PlaneCoord :=
  {y : PlaneCoord | 0 ≤ y 0 ∧ y 0 ≤ 1 ∧ |y 1| ≤ 2}

/-- Tube coordinates of a `(0, 1)`-form `η : PlaneCoord → (PlaneCoord →L[ℝ] T.E)` evaluated along
the `∂_s`-direction (`planeDir 1`) on the glued map `d.glued.stage.map`, expressed in the tube `A`
around the intermediate orbit `q`. -/
def gluingNeckTubeExpr {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    (d : FloerGluingDiagram m₁ m₂) (A : FloerTube q)
    (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E)) (y : PlaneCoord) : Fin A.n → ℝ :=
  mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (y 0 : FloerTime)) (floerPoint d.glued.stage.map y)
    (η y (planeDir 1))

/-- `W^{k, 2}` norm of a `(0, 1)`-form representative `η` over the gluing neck `gluingNeckBox`
in the tube `A`. -/
def gluingNeckFormNorm {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    (d : FloerGluingDiagram m₁ m₂) (A : FloerTube q)
    (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E)) : ℝ :=
  chartSobolevNormVec gluingNeckBox k 2 (gluingNeckTubeExpr d A η)

/-- Subgoal 1: Preglued kernel elements have arbitrarily small neck-supported defect under
`stabilizedValue d.glued.op L₃` at sufficiently long necks. -/
def FloerGluingPreglueDefect : Prop :=
  ∀ {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m₁ : FloerModelledDatum T p q k δ) (m₂ : FloerModelledDatum T q r k δ),
    m₁.stage.path.matches m₂.stage.path →
    ∀ (A : FloerTube q)
      (C₁ : FloerCompactStabilization m₁) (C₂ : FloerCompactStabilization m₂)
      (δ_err : ℝ), 0 < δ_err →
      ∃ L₀ : ℝ, ∀ (L : ℝ) (d : FloerGluingDiagram m₁ m₂),
        d.IsPregluing A L → L₀ ≤ L →
        ∀ (L₃ : Aux (C₁.n + C₂.n) →ₗ[ℝ] d.glued.Y)
          (e : (Aux C₁.n × Aux C₂.n) ≃ₗ[ℝ] Aux (C₁.n + C₂.n)),
          IsGluedStab d C₁ C₂ L₃ e →
          ∀ x : stabilizedKernel m₁.op C₁.L × stabilizedKernel m₂.op C₂.L,
            ∃ η : PlaneCoord → (PlaneCoord →L[ℝ] T.E),
              d.glued.tgt.rel (stabilizedValue d.glued.op L₃ (d.preglueKernel e C₁.L C₂.L x)) η ∧
              (∀ y : PlaneCoord, 2 < |y 1| → η y = 0) ∧
              gluingNeckFormNorm d A η ≤ δ_err * ‖x‖

/-- Subgoal 2: At sufficiently long necks, `stabilizedValue d.glued.op L₃` is surjective and admits
a uniformly `L²`-bounded right inverse on neck-supported `(0, 1)`-forms. -/
def FloerGluingRightInv : Prop :=
  ∀ {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m₁ : FloerModelledDatum T p q k δ) (m₂ : FloerModelledDatum T q r k δ),
    m₁.stage.path.matches m₂.stage.path →
    ∀ (A : FloerTube q)
      (C₁ : FloerCompactStabilization m₁) (C₂ : FloerCompactStabilization m₂)
      (I : AuxInnerProduct (C₁.n + C₂.n)),
      ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℝ, ∀ (L : ℝ) (d : FloerGluingDiagram m₁ m₂),
        d.IsPregluing A L → (hL2 : d.L2Sub = ⊤) → L₀ ≤ L →
        ∀ (L₃ : Aux (C₁.n + C₂.n) →ₗ[ℝ] d.glued.Y)
          (e : (Aux C₁.n × Aux C₂.n) ≃ₗ[ℝ] Aux (C₁.n + C₂.n)),
          IsGluedStab d C₁ C₂ L₃ e →
          Function.Surjective (stabilizedValue d.glued.op L₃) ∧
          ∀ (y : d.glued.Y) (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E)),
            d.glued.tgt.rel y η →
            (∀ z : PlaneCoord, 2 < |z 1| → η z = 0) →
            ∃ w : Aux (C₁.n + C₂.n) × d.glued.W,
              stabilizedValue d.glued.op L₃ w = y ∧
              gluedL2NormSq d hL2 I w ≤ C * (gluingNeckFormNorm d A η) ^ 2

end ImplicitAtlas.Full.EL
