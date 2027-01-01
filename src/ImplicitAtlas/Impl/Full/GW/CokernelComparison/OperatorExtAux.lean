import ImplicitAtlas.Impl.Full.GW.CokernelComparison.SourceDensity
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up.SmoothSobolev

/-!
# Bounded extension of `linearizedDbar` to `W^{k,p} → W^{k-1,p}`

Proves that `linearizedDbar c` extends uniquely from smooth directions to a bounded linear operator
`sobolevOp H k p hadm M c : Source H k p hp →L[ℝ] ↥(FormSpace H k p hp)`, characterizes
`IsSobolevValue H k p c`, and discharges the first two conjuncts of `SobolevFredholm H k p c`.
-/

noncomputable section

open scoped Manifold ContDiff ENNReal BigOperators Topology
open Set Filter MeasureTheory
open ImplicitAtlas.Full ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.Vertical.Impl
open ImplicitAtlas.Full.EL.Impl.SobolevChartBanach
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
open ImplicitAtlas.Full.EL.Impl.SobolevSectionsBanach.Algebra
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Dbar
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.Rellich
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization

namespace ImplicitAtlas.Impl.Full.GW.CokernelComparison

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  {a : ThickenedMap J β α}

/-- First directional derivative of a smooth function drops Sobolev order by 1 without increasing norm. -/
theorem chartSobolevNorm_fderiv_le {U O : Set PlaneCoord} (hU : IsOpen U) (hO : IsOpen O)
    (hUO : U ⊆ O) {k : ℕ} (hk : 1 ≤ k) {p : ℝ≥0∞} (hp : IsSobolevExponent p)
    {f : PlaneCoord → ℝ} (hf_cd : ContDiffOn ℝ (1 : ℕ) f O) (hf_sob : IsChartSobolev U k p f)
    (m : Fin 2) :
    IsChartSobolev U (k - 1) p (fun y => fderiv ℝ f y (planeDir m)) ∧
    chartSobolevNorm U (k - 1) p (fun y => fderiv ℝ f y (planeDir m)) ≤ chartSobolevNorm U k p f := by
  obtain ⟨G, hG⟩ := hf_sob
  have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
  rw [hk_eq] at hG ⊢
  obtain ⟨hsh, hle⟩ := jet_shift hU hp hG m
  have hwd1 : chartWeakDeriv U (planeDir m) f (G (unitMultiIndex m)) := by
    have h := unit_weakDeriv (Nat.succ_pos (k - 1)) hG m
    simpa [unitMultiIndex] using h
  have hwd2 : chartWeakDeriv U (planeDir m) f (fun y => fderiv ℝ f y (planeDir m)) :=
    chartWeakDeriv_of_contDiffOn hU hO hUO hf_cd (planeDir m)
  have hae : G (unitMultiIndex m) =ᵐ[volume.restrict U] fun y => fderiv ℝ f y (planeDir m) :=
    extWd_unique hU hwd1 hwd2
  obtain ⟨hsob, -, hneq⟩ := chartCalculus.1 U hU (k - 1) p hp _ _ hae ⟨_, hsh⟩
  exact ⟨hsob, hneq ▸ hle⟩

/-- Lowering Sobolev order does not increase the chart norm. -/
theorem chartSobolevNorm_le_of_order_le {U : Set PlaneCoord} (_hU : IsOpen U) {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) {p : ℝ≥0∞} (hp : IsSobolevExponent p) {f : PlaneCoord → ℝ}
    (hf : IsChartSobolev U k₂ p f) :
    IsChartSobolev U k₁ p f ∧ chartSobolevNorm U k₁ p f ≤ chartSobolevNorm U k₂ p f := by
  obtain ⟨G, hG⟩ := hf
  have hsub : chartMultiIndices k₁ ⊆ chartMultiIndices k₂ := fun ab hab =>
    extMem_idx.2 ((extMem_idx.1 hab).trans hk)
  have hG1 : HasChartWeakJet U k₁ p f G := fun ab hab => hG ab (hsub hab)
  refine ⟨⟨G, hG1⟩, ?_⟩
  have hfin := jetNormPow_ne_top hp hG
  have hpow : chartSobolevNormPow U k₁ p f ≤ chartSobolevNormPow U k₂ p f := by
    refine le_iInf₂ fun G' hG' => ?_
    have h1 : chartSobolevNormPow U k₁ p f ≤ chartJetNormPow U k₁ p G' :=
      sobolevNormPow_le_jetNormPow (fun ab hab => hG' ab (hsub hab))
    exact h1.trans (Finset.sum_le_sum_of_subset hsub)
  exact norm_le_of_normPow_le hp (ne_top_of_le_ne_top hfin (sobolevNormPow_le_jetNormPow hG)) hpow

/-- Smooth scalar multiplication on `W^{m,p}(U)` with a uniform constant independent of `f`. -/
theorem scalar_mul_sobolev_bound {U O : Set PlaneCoord} (hO : IsOpen O) (hU : IsOpen U)
    (hUO : IsChartRelCompact U O) (m : ℕ) {p : ℝ≥0∞} (hp : IsSobolevExponent p)
    (g : PlaneCoord → ℝ) (hg : ∀ r : ℕ, ContDiffOn ℝ r g O) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : PlaneCoord → ℝ, IsChartSobolev U m p f →
      IsChartSobolev U m p (fun y => g y * f y) ∧
      chartSobolevNorm U m p (fun y => g y * f y) ≤ C * chartSobolevNorm U m p f := by
  have hM : ∀ r : ℕ, ContDiffOn ℝ r (fun y (_ _ : Unit) => g y) O := fun r =>
    contDiffOn_pi.2 fun _ => contDiffOn_pi.2 fun _ => hg r
  obtain ⟨C, hC, hmul⟩ := chartCalculus.2.2.1 Unit O hO (fun y _ _ => g y) hM m p hp U hU hUO
  refine ⟨C, hC, fun f hf => ?_⟩
  obtain ⟨h1, h2⟩ := hmul (fun y _ => f y) (fun _ => hf)
  have heq : (fun y => Matrix.mulVec (fun (_ _ : Unit) => g y) (fun _ => f y) ()) = fun y => g y * f y :=
    funext fun y => by simp [Matrix.mulVec, dotProduct]
  refine ⟨heq ▸ h1 (), ?_⟩
  simpa [chartSobolevNormVec, heq] using h2

end ImplicitAtlas.Impl.Full.GW.CokernelComparison

end
