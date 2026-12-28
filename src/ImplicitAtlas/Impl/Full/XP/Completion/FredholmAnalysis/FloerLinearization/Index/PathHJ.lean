import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Index.LocalConst
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Index.Weight
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Index.InterpHJ

/-! # Fredholm index invariance along smooth `(H, J)` path homotopies -/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Index

open Set Filter Topology
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open scoped Manifold ContDiff

/-- Changing the admissible `(H, J)` cylinder path while keeping the cylinder map `U` fixed
does not change `fiberIndex`. -/
theorem fiberIndex_eq_of_same_map
    (hCont : FloerLinearizationContinuity)
    {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ} {R₀ R₁ : ℕ}
    (P₀ P₁ : FloerCylinderPath T p q)
    (hsmall₀ : P₀.admissible k δ) (hsmall₁ : P₁.admissible k δ)
    (hleft₀ : ∀ s : ℝ, s ≤ -(R₀ : ℝ) → P₀.H s = q.H ∧ P₀.J s = P₀.minus)
    (hright₀ : ∀ s : ℝ, (R₀ : ℝ) ≤ s → P₀.H s = p.H ∧ P₀.J s = P₀.plus)
    (hleft₁ : ∀ s : ℝ, s ≤ -(R₁ : ℝ) → P₁.H s = q.H ∧ P₁.J s = P₁.minus)
    (hright₁ : ∀ s : ℝ, (R₁ : ℝ) ≤ s → P₁.H s = p.H ∧ P₁.J s = P₁.plus)
    (U : FloerCylinderMap T p q) (hUw : U.weighted k δ) :
    fiberIndex (FloerStage.mk P₀ hsmall₀ U hUw hleft₀ hright₀).includeData =
      fiberIndex (FloerStage.mk P₁ hsmall₁ U hUw hleft₁ hright₁).includeData := by
  obtain ⟨δ', hδ'_pos, hδ'_le, hsmall'⟩ := exists_uniform_admissible_weight P₀ P₁ hsmall₀
  let R : ℕ := max R₀ R₁
  have hleft₀' : ∀ s : ℝ, s ≤ -(R : ℝ) → P₀.H s = q.H ∧ P₀.J s = P₀.minus := fun s hs =>
    hleft₀ s (le_trans hs (neg_le_neg (Nat.cast_le.2 (le_max_left R₀ R₁))))
  have hright₀' : ∀ s : ℝ, (R : ℝ) ≤ s → P₀.H s = p.H ∧ P₀.J s = P₀.plus := fun s hs =>
    hright₀ s (le_trans (Nat.cast_le.2 (le_max_left R₀ R₁)) hs)
  have hleft₁' : ∀ s : ℝ, s ≤ -(R : ℝ) → P₁.H s = q.H ∧ P₁.J s = P₁.minus := fun s hs =>
    hleft₁ s (le_trans hs (neg_le_neg (Nat.cast_le.2 (le_max_right R₀ R₁))))
  have hright₁' : ∀ s : ℝ, (R : ℝ) ≤ s → P₁.H s = p.H ∧ P₁.J s = P₁.plus := fun s hs =>
    hright₁ s (le_trans (Nat.cast_le.2 (le_max_right R₀ R₁)) hs)
  have hUw' : U.weighted k δ' := weighted_shrink hUw hδ'_le
  have hcont_stage :=
    continuous_stage_of_interpPath P₀ P₁ hleft₀' hright₀' hleft₁' hright₁' hsmall' U hUw'
  let γ : Set.Icc (0 : ℝ) 1 → FloerParameterFiber T p q k δ' := fun t =>
    (FloerStage.mk (interpPath P₀ P₁ t.1) (hsmall' t.1 t.2) U hUw'
      (interpPath_left P₀ P₁ hleft₀' hleft₁' t.1)
      (interpPath_right P₀ P₁ hright₀' hright₁' t.1)).includeData
  letI : TopologicalSpace (FloerStage T p q k δ' R) := FloerStage.standard T p q k δ' R
  letI : TopologicalSpace (FloerParameterFiber T p q k δ') := FloerOperatorTopology T p q k δ'
  have hγ : @Continuous _ _ inferInstance (FloerOperatorTopology T p q k δ') γ :=
    (FloerStage.continuous_includeData).comp hcont_stage
  have hidx := fiberIndex_eq_of_path hCont hγ
  let x₀ := (FloerStage.mk P₀ hsmall₀ U hUw hleft₀ hright₀).includeData
  let x₁ := (FloerStage.mk P₁ hsmall₁ U hUw hleft₁ hright₁).includeData
  have h0_eq : (γ ⟨0, left_mem_Icc.mpr zero_le_one⟩).1 = withWeightDatum x₀.1 hδ'_pos hδ'_le := by
    dsimp only [γ, x₀, FloerStage.includeData, withWeightDatum, withWeightInput]
    congr 1; congr 1
    exact interpPath_zero P₀ P₁
  have h1_eq : (γ ⟨1, right_mem_Icc.mpr zero_le_one⟩).1 = withWeightDatum x₁.1 hδ'_pos hδ'_le := by
    dsimp only [γ, x₁, FloerStage.includeData, withWeightDatum, withWeightInput]
    congr 1; congr 1
    exact interpPath_one P₀ P₁
  obtain ⟨W₀, Y₀, _, _, _, _, D₀, hD₀⟩ := FloerDerivative.existence x₀.1
  obtain ⟨W₀', Y₀', _, _, _, _, D₀', hD₀'⟩ :=
    FloerDerivative.existence (withWeightDatum x₀.1 hδ'_pos hδ'_le)
  obtain ⟨W₁, Y₁, _, _, _, _, D₁, hD₁⟩ := FloerDerivative.existence x₁.1
  obtain ⟨W₁', Y₁', _, _, _, _, D₁', hD₁'⟩ :=
    FloerDerivative.existence (withWeightDatum x₁.1 hδ'_pos hδ'_le)
  have hstep0 : fiberIndex x₀ = fiberIndex (γ ⟨0, left_mem_Icc.mpr zero_le_one⟩) := by
    rw [← fiberIndex_eq x₀ hD₀, ← operatorIndex_eq_of_le_weight x₀.1 hδ'_pos hδ'_le hD₀' hD₀]
    rw [← h0_eq] at hD₀'
    exact fiberIndex_eq (γ ⟨0, left_mem_Icc.mpr zero_le_one⟩) hD₀'
  have hstep1 : fiberIndex (γ ⟨1, right_mem_Icc.mpr zero_le_one⟩) = fiberIndex x₁ := by
    rw [← fiberIndex_eq x₁ hD₁, ← operatorIndex_eq_of_le_weight x₁.1 hδ'_pos hδ'_le hD₁' hD₁]
    rw [← h1_eq] at hD₁'
    exact (fiberIndex_eq (γ ⟨1, right_mem_Icc.mpr zero_le_one⟩) hD₁').symm
  exact hstep0.trans (hidx.trans hstep1)

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Index
