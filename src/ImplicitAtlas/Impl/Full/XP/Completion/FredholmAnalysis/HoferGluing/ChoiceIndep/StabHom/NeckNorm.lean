import ImplicitAtlas.Specs.Full.EL.FloerGluingLinearSplit
import ImplicitAtlas.Specs.Full.EL.SobolevLegality

/-!
# Open Neck Box and `W^{k - 1, 2}` Neck Form Norm (`StabHom.NeckNorm`)

Lightweight shared definitions of `neckOpenBox`, `neckTubeExpr`, and `neckFormNorm` used by both
`StabHom.Defect` and `StabHom.RightInvTargetBound` without creating a heavy import dependency.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.NeckNorm

open MeasureTheory Filter Topology Set Metric
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open scoped Manifold ENNReal

/-- Open neighborhood of `[0, 1] × [-2, 2]` in `PlaneCoord`. -/
def neckOpenBox : Set PlaneCoord :=
  {y : PlaneCoord | -(1 / 2 : ℝ) < y 0 ∧ y 0 < 3 / 2 ∧ |y 1| < 3}

theorem isOpen_neckOpenBox : IsOpen neckOpenBox := by
  have h0 : Continuous (fun y : PlaneCoord => y 0) := (EuclideanSpace.proj (0 : Fin 2)).continuous
  have h1 : Continuous (fun y : PlaneCoord => |y 1|) :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous.abs
  have hA : IsOpen {y : PlaneCoord | -(1 / 2 : ℝ) < y 0} := isOpen_lt continuous_const h0
  have hB : IsOpen {y : PlaneCoord | y 0 < 3 / 2} := isOpen_lt h0 continuous_const
  have hC : IsOpen {y : PlaneCoord | |y 1| < 3} := isOpen_lt h1 continuous_const
  exact hA.inter (hB.inter hC)

theorem isCompact_closure_neckOpenBox : IsCompact (closure neckOpenBox) := by
  let e : PlaneCoord ≃L[ℝ] (ℝ × ℝ) :=
    { toFun := fun y => (y 0, y 1)
      invFun := fun z => z.1 • planeDir 0 + z.2 • planeDir 1
      left_inv := fun y => by ext i; fin_cases i <;> simp [planeDir]
      right_inv := fun z => by ext <;> simp [planeDir]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      continuous_toFun := (EuclideanSpace.proj (0 : Fin 2)).continuous.prod_mk
        (EuclideanSpace.proj (1 : Fin 2)).continuous
      continuous_invFun := (continuous_fst.smul continuous_const).add
        (continuous_snd.smul continuous_const) }
  let K : Set PlaneCoord := e.symm '' (Set.Icc (-(1 / 2 : ℝ)) (3 / 2) ×ˢ Set.Icc (-3 : ℝ) 3)
  have hKc : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image e.symm.continuous
  have hsub : neckOpenBox ⊆ K := by
    intro y hy
    refine ⟨(y 0, y 1), ⟨⟨hy.1.le, hy.2.1.le⟩, abs_le.mp hy.2.2.le⟩, e.left_inv y⟩
  exact hKc.of_isClosed_subset isClosed_closure (closure_minimal hsub hKc.isClosed)

/-- Tube coordinates of a `(0, 1)`-form `η` evaluated along `∂_s = planeDir 1` on `d.glued`. -/
def neckTubeExpr {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    (d : FloerGluingDiagram m₁ m₂) (A : FloerTube q)
    (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E)) (y : PlaneCoord) : Fin A.n → ℝ :=
  mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (y 0 : FloerTime)) (floerPoint d.glued.stage.map y)
    (η y (planeDir 1))

/-- Order-`(k - 1)` `W^{k - 1, 2}` norm of `neckTubeExpr d A η` on `neckOpenBox`. -/
def neckFormNorm {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    (d : FloerGluingDiagram m₁ m₂) (A : FloerTube q)
    (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E)) : ℝ :=
  chartSobolevNormVec neckOpenBox (k - 1) 2 (neckTubeExpr d A η)

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.NeckNorm

end
