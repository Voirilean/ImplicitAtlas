import ImplicitAtlas.Impl.Full.GW.CokernelComparison.WeakEquation

/-!
# Interior elliptic regularity for Sobolev solutions with smooth right-hand side

Proves that if `SobolevDirection H k p v`, `SmoothForm a η`, and `IsSobolevValue H k p c v η`,
then `SmoothDirection a v` and `linearizedDbar c v = η`.
-/

noncomputable section

open scoped Manifold ContDiff ENNReal BigOperators Topology
open Set Filter MeasureTheory
open ImplicitAtlas.Full ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.Vertical.Impl
open ImplicitAtlas.Full.EL.Impl.SobolevChartBanach
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion

namespace ImplicitAtlas.Impl.Full.GW.CokernelComparison

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  {a : ThickenedMap J β α}

/-- Elliptic regularity: Sobolev solutions of `D∂̄ v = η` with smooth `η` are smooth classical solutions. -/
theorem smooth_regularity {k₀ : ℕ} {p₀ : ℝ} (M : Model a k₀ p₀) (c : Coordinates M)
    (H : Cover a) (k : ℕ) (p : ℝ) (hadm : AdmissibleExponents k p)
    {v : Directions a} (hv : SobolevDirection H k p v)
    {η : NormalizedSections J a.domain a.u} (hη : SmoothForm a η)
    (hval : IsSobolevValue H k p c v η) :
    SmoothDirection a v ∧ linearizedDbar c v = η := by
  have hvM : SobolevDirection M.H k p v :=
    ((cover_source_bound H M.H k hadm.2.1).choose_spec.2 v hv).1
  have hvalM : IsSobolevValue M.H k p c v η :=
    isSobolevValue_cover_imp c H M.H k hadm.2.1 hv (smoothForm_sobolev hη H k hadm.2.1) hval
  have hv_sm : SmoothDirection a v := by
    refine ⟨M.H, fun i j => ?_⟩
    have hU : IsOpen (M.H.core i) := M.H.isOpen i
    have hsub : M.H.core i ⊆ chartDomain M.H i := subset_closure.trans (core_relCompact_chartDomain M.H i).2
    have hEll : (linOp M c i).SmoothEllipticOn (M.H.core i) :=
      let h := linOp_smoothEllipticOn M c i
      ⟨fun d j₁ j₂ r => (h.1 d j₁ j₂ r).mono hsub, fun j₁ j₂ r => (h.2.1 j₁ j₂ r).mono hsub,
       fun x hx ξ hξ => h.2.2 x (hsub hx) ξ hξ⟩
    have hWeak := weakEquation_of_isSobolevValue M c k p hadm hvM hη hvalM i
    have hp2 : IsSobolevExponent (2 : ℝ≥0∞) := ⟨by norm_num, by simp⟩
    have hloc : ∀ m : ℕ, 1 ≤ m → IsChartSobolevLocVec (M.H.core i) m 2 (fun y j' => M.H.source v i j' y) := by
      intro m hm
      refine chartInteriorRegularity (linOp M c i) (M.H.core i) hU hEll m hm _ _ hWeak
        (Or.inr (continuousOn_pi.2 fun j' => (hvM i j').2)) fun j' V' hV'o hV'rc => ?_
      exact (ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion.isChartSobolev_of_contDiffOn
        (isOpen_chartDomain M.H i) hV'o ⟨hV'rc.1, hV'rc.2.trans hsub⟩ hp2
        ((smoothForm_contDiffOn hη M.H 0 i j').of_le (WithTop.coe_le_coe.mpr le_top))).1
    rw [contDiffOn_infty]
    intro r y hy
    obtain ⟨ρ, hρ, hBsub⟩ := Metric.isOpen_iff.1 hU y hy
    have hrc : IsChartRelCompact (Metric.ball y (ρ / 2)) (M.H.core i) :=
      ⟨(isCompact_closedBall y (ρ / 2)).of_isClosed_subset isClosed_closure Metric.closure_ball_subset_closedBall,
       Metric.closure_ball_subset_closedBall.trans ((Metric.closedBall_subset_ball (half_lt_self hρ)).trans hBsub)⟩
    have hsob : IsChartSobolev (Metric.ball y (ρ / 2)) (r + 2) 2 (M.H.source v i j) :=
      hloc (r + 2) (by omega) j (Metric.ball y (ρ / 2)) Metric.isOpen_ball hrc
    have hcd := contDiffOn_of_isChartSobolev_two Metric.isOpen_ball le_rfl hsob
      ((hvM i j).2.mono (subset_closure.trans hrc.2))
    exact (hcd.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (half_pos hρ)))).contDiffWithinAt
  refine ⟨hv_sm, ?_⟩
  set hp := admissible_isSobolevExponent hadm
  have h1 := sobolevOp_smooth M c M.H k p hadm hv_sm
  have h2 := (isSobolevValue_iff M c M.H k p hadm (sourceBanachMk M.H k p hadm v hvM)
    (smoothForm_sobolev hη M.H k hadm.2.1)).1 hvalM
  have h3 : toFormBanach M.H k hp (linearizedDbar c v)
      (smoothForm_sobolev (linearizedDbar_smoothForm M c hv_sm) M.H k hadm.2.1) =
      toFormBanach M.H k hp η (smoothForm_sobolev hη M.H k hadm.2.1) := by
    have hmk : sourceBanachMk M.H k p hadm v (smoothDirection_sobolev hv_sm M.H k hadm.2.1) =
        sourceBanachMk M.H k p hadm v hvM := rfl
    rw [hmk] at h1
    exact h1.symm.trans h2
  have hsub_sob := sobolevForm_sub M.H k hadm.2.1
    (smoothForm_sobolev (linearizedDbar_smoothForm M c hv_sm) M.H k hadm.2.1)
    (smoothForm_sobolev hη M.H k hadm.2.1)
  have hsub_zero : toFormBanach M.H k hp (linearizedDbar c v - η) hsub_sob = 0 := by
    rw [toFormBanach_sub M.H k hp _ _ hsub_sob, h3, sub_self]
  have hfn0 : formNorm M.H k p (linearizedDbar c v - η) = 0 := by
    have hle := formNorm_le_norm_toFormBanach M.H k hp _ hsub_sob
    rw [hsub_zero, norm_zero, mul_zero] at hle
    exact le_antisymm hle (by unfold formNorm Cover.norm; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
  exact sub_eq_zero.mp (eq_zero_of_formNorm_eq_zero_smooth M.H k hadm.2.1
    (smoothForm_sub M.H (linearizedDbar_smoothForm M c hv_sm) hη) hfn0)

end ImplicitAtlas.Impl.Full.GW.CokernelComparison

end
