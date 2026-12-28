import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Index.LocalConst
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Index.SmoothHomotopy

/-! # Fredholm index invariance along smooth map homotopies in a fixed relative class -/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Index

open Set Filter Topology
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open scoped Manifold ContDiff

/-- Two smooth cylinder maps (constant outside a compact interval) in the same relative class
have the same `fiberIndex` along a fixed admissible path `P`. -/
theorem fiberIndex_eq_of_smooth_maps
    (hCont : FloerLinearizationContinuity)
    {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ} {R : ℕ}
    (P : FloerCylinderPath T p q) (hsmall : P.admissible k δ)
    (hleft : ∀ s : ℝ, s ≤ -(R : ℝ) → P.H s = q.H ∧ P.J s = P.minus)
    (hright : ∀ s : ℝ, (R : ℝ) ≤ s → P.H s = p.H ∧ P.J s = P.plus)
    (U V : FloerCylinderMap T p q)
    (hUw : U.weighted k δ) (hVw : V.weighted k δ)
    (hUsm : ContMDiff 𝓘(ℝ, PlaneCoord) T.I ∞ (U.outward true))
    (hVsm : ContMDiff 𝓘(ℝ, PlaneCoord) T.I ∞ (V.outward true))
    (hUconst : ∃ S : ℝ, ∀ y : PlaneCoord, S ≤ |y 1| →
      U.outward true y = if 0 ≤ y 1 then p.loop (y 0 : FloerTime) else q.loop (y 0 : FloerTime))
    (hVconst : ∃ S : ℝ, ∀ y : PlaneCoord, S ≤ |y 1| →
      V.outward true y = if 0 ≤ y 1 then p.loop (y 0 : FloerTime) else q.loop (y 0 : FloerTime))
    (hclass : floerRelativeClass U = floerRelativeClass V) :
    fiberIndex (FloerStage.mk P hsmall U hUw hleft hright).includeData =
      fiberIndex (FloerStage.mk P hsmall V hVw hleft hright).includeData := by
  obtain ⟨W, S₀, hS₀, hW0, hW1, hWw, hWsm, hWconst⟩ :=
    smooth_homotopy_of_class U V hUw hUsm hVsm hUconst hVconst hclass
  have hcont_stage :=
    continuous_stage_of_smooth_maps P hsmall hleft hright W hWw S₀ hS₀ hWsm hWconst
  let γ : Set.Icc (0 : ℝ) 1 → FloerParameterFiber T p q k δ :=
    fun t => (FloerStage.mk P hsmall (W t.1) (hWw t.1) hleft hright).includeData
  letI : TopologicalSpace (FloerStage T p q k δ R) := FloerStage.standard T p q k δ R
  letI : TopologicalSpace (FloerParameterFiber T p q k δ) := FloerOperatorTopology T p q k δ
  have hγ : @Continuous _ _ inferInstance (FloerOperatorTopology T p q k δ) γ :=
    (FloerStage.continuous_includeData).comp (hcont_stage.comp continuous_subtype_val)
  have hidx := fiberIndex_eq_of_path hCont hγ
  have h0 : γ ⟨0, left_mem_Icc.mpr zero_le_one⟩ =
      (FloerStage.mk P hsmall U hUw hleft hright).includeData := by
    dsimp only [γ, FloerStage.includeData]
    congr 1; congr 1; congr 1
  have h1 : γ ⟨1, right_mem_Icc.mpr zero_le_one⟩ =
      (FloerStage.mk P hsmall V hVw hleft hright).includeData := by
    dsimp only [γ, FloerStage.includeData]
    congr 1; congr 1; congr 1
  rw [h0, h1] at hidx
  exact hidx

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Index
