import Mathlib
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral.CompactGraph.Modulus

/-! Pardon C.11.1: Rellich compactness on the periodic one-dimensional Sobolev domain.
Use the actual common continuous representative from the preceding estimate, compactness in
uniform norm on the closed interval, and the actual L² norm of the represented classes. -/
noncomputable section
open MeasureTheory Filter ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic
open scoped RealInnerProductSpace Topology
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral

private abbrev Period := Set.Icc (0 : ℝ) 1

private def clampPeriod (t : ℝ) : Period :=
  ⟨max 0 (min 1 t), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private theorem continuous_clampPeriod : Continuous clampPeriod := by
  apply Continuous.subtype_mk
  exact continuous_const.max (continuous_const.min continuous_id)

private theorem clampPeriod_fix (t : ℝ) (ht : t ∈ Period) : clampPeriod t = ⟨t,ht⟩ := by
  apply Subtype.ext
  change max 0 (min 1 t) = t
  rw [min_eq_right ht.2, max_eq_right ht.1]

/-- Rellich compactness of a sequence bounded in the actual weak periodic H¹ graph. -/
theorem periodicRellich {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (u w : ℕ → OrbitL2 V) (hw : ∀ n, IsOrbitDerivative (u n) (w n))
    (huBound : ∃ B : ℝ, ∀ n, ‖u n‖ ≤ B) (hwBound : ∃ B : ℝ, ∀ n, ‖w n‖ ≤ B) :
    ∃ (y : OrbitL2 V) (φ : ℕ → ℕ), StrictMono φ ∧
      Filter.Tendsto (fun n => u (φ n)) Filter.atTop (𝓝 y) := by
  haveI : CompleteSpace V := FiniteDimensional.complete ℝ V
  haveI : ProperSpace V := FiniteDimensional.proper ℝ V
  haveI : CompactSpace Period := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨U,hU⟩ := huBound
  obtain ⟨W,hW⟩ := hwBound
  have hW0 : 0 ≤ W := (norm_nonneg (w 0)).trans (hW 0)
  choose f hf hae hper hsup hholder using fun n => orbitRepresentativeEstimates (u n) (w n) (hw n)
  let g : ℕ → BoundedContinuousFunction Period V := fun n =>
    ContinuousMap.equivBoundedOfCompact Period V ⟨fun t : Period => f n t.val, (hf n).comp continuous_subtype_val⟩
  have hg : ∀ n (t : Period), g n t = f n t.val := by
    intro n t
    rfl
  let A : Set (BoundedContinuousFunction Period V) := Set.range g
  let R := U + 2*W
  have hIn : ∀ (F : BoundedContinuousFunction Period V) (t : Period), F ∈ A → F t ∈ Metric.closedBall (0 : V) R := by
    intro F t hF
    obtain ⟨n,rfl⟩ := hF
    rw [Metric.mem_closedBall, dist_zero_right, hg]
    exact (hsup n t.val t.property).trans (by
      change ‖u n‖ + 2 * ‖w n‖ ≤ U+2*W
      linarith [hU n,hW n])
  have hE : UniformEquicontinuous (fun (F : A) t => F.val t) := by
    rw [Metric.uniformEquicontinuous_iff]
    intro ε hε
    have hD : 0 < W+1 := by linarith
    let q := ε / (W+1)
    have hq : 0 < q := div_pos hε hD
    refine ⟨q^2, sq_pos_of_pos hq, ?_⟩
    intro x y hxy F
    have hxy' : |x.val-y.val| < q^2 := by
      change dist x.val y.val < q^2 at hxy
      simpa only [Real.dist_eq] using hxy
    have hsqrt : Real.sqrt |x.val-y.val| < q := by
      have h := Real.sqrt_lt_sqrt (abs_nonneg _) hxy'
      rwa [Real.sqrt_sq_eq_abs, abs_of_pos hq] at h
    obtain ⟨n,hn⟩ := F.property
    change dist (F.val x) (F.val y) < ε
    rw [← hn, hg, hg, dist_eq_norm]
    calc
      ‖f n x.val - f n y.val‖ ≤ Real.sqrt |x.val-y.val| * ‖w n‖ := hholder n x.val x.property y.val y.property
      _ ≤ Real.sqrt |x.val-y.val| * W := mul_le_mul_of_nonneg_left (hW n) (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt |x.val-y.val| * (W+1) := mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
      _ < q * (W+1) := mul_lt_mul_of_pos_right hsqrt hD
      _ = ε := div_mul_cancel₀ _ (ne_of_gt hD)
  have hAc : IsCompact (closure A) :=
    BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0 : V) R) (isCompact_closedBall _ _) A hIn hE.equicontinuous
  obtain ⟨G, hG, φ, hφ, hlim⟩ := hAc.tendsto_subseq (fun n => subset_closure (show g n ∈ A from ⟨n,rfl⟩))
  let hCont : Continuous (fun t => G (clampPeriod t)) := G.continuous.comp continuous_clampPeriod
  let y := Angular.toL hCont
  have hLp : ∀ n, ‖u (φ n) - y‖ ≤ dist (g (φ n)) G := by
    intro n
    have h := Lp.norm_le_of_ae_bound (f := u (φ n) - y) (C := dist (g (φ n)) G) dist_nonneg (by
      filter_upwards [Lp.coeFn_sub (u (φ n)) y, hae (φ n), Angular.coe_toL hCont,
        ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := 1))] with t a b c d
      rw [a, Pi.sub_apply, b, c]
      have ht : t ∈ Period := Set.Ioc_subset_Icc_self d
      rw [clampPeriod_fix t ht, ← hg (φ n) ⟨t,ht⟩, ← dist_eq_norm]
      exact BoundedContinuousFunction.dist_coe_le_dist (f := g (φ n)) (g := G) (⟨t,ht⟩ : Period))
    simpa [measureUnivNNReal] using h
  refine ⟨y, φ, hφ, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  refine squeeze_zero (fun n => norm_nonneg _) hLp ?_
  have hd := hlim.dist (tendsto_const_nhds (x := G) (f := atTop))
  simpa only [Function.comp_apply, dist_self] using hd

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral
