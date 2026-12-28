import Mathlib
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Tail.NearTube
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Tail.Dom

/-! Near every time of the orbit there is one chart of the target containing all the values of a
tube with small argument, and the reference data there lie in the domain of the coefficient. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Tail

open MeasureTheory Set Filter Metric ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtTail
  (Ex eS isOpen_eS)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Trivialization.Open
  (isUnit_diag)
open scoped Manifold ContDiff Topology ENNReal

theorem far_chart {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ} {R R₀ : ℕ}
    (x0 : FloerStage T p q k δ R₀) {U : Set (FloerParameterFiber T p q k δ)}
    (g : FloerGeometricTrivialization x0.includeData U) (a : FloerStage T p q k δ R)
    (A : ∀ b, FloerTube (floerOrbitAt p q b)) (b : Bool) (σ0 τ : ℝ) :
    ∃ r ρ : ℝ, 0 < r ∧ r ≤ 1/4 ∧ 0 < ρ ∧ ∃ bx aa : T.M,
      ∃ e : T.E ≃L[ℝ] (Fin (A b).n → ℝ),
      (∀ t ∈ Icc (τ-r) (τ+r), ∀ v : Fin (A b).n → ℝ, ‖v‖ ≤ ρ →
        v ∈ (A b).dom (t : FloerTime) ∧ Ex (A b) t v ∈ (extChartAt T.I bx).source ∧
        Ex (A b) t v ∈ (extChartAt T.I aa).source ∧
        Ex (A b) t v ∈ (g.toTrivialization.srcRef.choice.tube b).image (t : FloerTime)) ∧
      (∀ t ∈ Icc (τ-r) (τ+r), ∀ v w : Fin (A b).n → ℝ, ‖v‖ ≤ ρ → ‖w‖ ≤ ρ →
        packB ![t, σ0] ![v, w, w, 0, 0, 0, 0, 0, 0] ∈
          WT g.transport x0.path a.path a.map a.small aa bx e (A b)
            {z : ℝ × (Fin (A b).n → ℝ) | z.2 ∈ (A b).dom (z.1 : FloerTime) ∧
              Ex (A b) z.1 z.2 ∈ (extChartAt T.I bx).source ∧
              Ex (A b) z.1 z.2 ∈ (g.toTrivialization.srcRef.choice.tube b).image
                (z.1 : FloerTime)}) := by
  haveI : FiniteDimensional ℝ T.E := T.σ.finite
  obtain ⟨B, hB⟩ : ∃ B : FloerTube (floerOrbitAt p q b),
      B = g.toTrivialization.srcRef.choice.tube b := ⟨_, rfl⟩
  rw [← hB]
  obtain ⟨γ, hγ⟩ : ∃ γ : T.M, γ = (floerOrbitAt p q b).loop (τ : FloerTime) := ⟨_, rfl⟩
  obtain ⟨e, -⟩ : ∃ e : T.E ≃L[ℝ] (Fin (A b).n → ℝ), True :=
    ⟨(show (Fin (A b).n → ℝ) ≃L[ℝ] T.E from (A b).frame 0).symm, trivial⟩
  have hEx0 : Ex (A b) τ 0 = γ := by
    rw [hγ]
    exact (A b).center _
  have hBγ : γ ∈ B.image (τ : FloerTime) := by
    have h := (B.log_exp (τ : FloerTime) 0 (B.zero _)).1
    rw [B.center] at h
    rw [hγ]
    exact h
  have hAγ : γ ∈ (A b).image (τ : FloerTime) := by
    have h := ((A b).log_exp (τ : FloerTime) 0 ((A b).zero _)).1
    rw [(A b).center] at h
    rw [hγ]
    exact h
  have hAl : (A b).log (τ : FloerTime) γ = 0 := by
    rw [hγ]
    exact (A b).log_center _
  obtain ⟨Ω, hΩdef⟩ : ∃ Ω : Set (ℝ × (Fin (A b).n → ℝ)),
      Ω = {z | z.2 ∈ (A b).dom (z.1 : FloerTime) ∧
        Ex (A b) z.1 z.2 ∈ (extChartAt T.I γ).source ∧
        Ex (A b) z.1 z.2 ∈ B.image (z.1 : FloerTime)} := ⟨_, rfl⟩
  have hΩ : IsOpen Ω := by
    rw [hΩdef]
    exact (tube_change (A b) B γ).1
  have hmem : (τ, (0 : Fin (A b).n → ℝ)) ∈ Ω := by
    rw [hΩdef]
    refine ⟨(A b).zero _, ?_, ?_⟩
    · show Ex (A b) τ 0 ∈ _
      rw [hEx0]
      exact mem_extChartAt_source (I := T.I) γ
    · show Ex (A b) τ 0 ∈ _
      rw [hEx0]
      exact hBγ
  have hW : IsOpen (WT g.transport x0.path a.path a.map a.small γ γ e (A b) Ω) :=
    isOpen_WT g.transport x0.path a.path a.map a.small γ γ e (A b) Ω hΩ
  obtain ⟨F, hF⟩ : ∃ F : ℝ × (Fin (A b).n → ℝ) × (Fin (A b).n → ℝ) → Fin (bDim (A b).n) → ℝ,
      F = fun z => packB ![z.1, σ0] ![z.2.1, z.2.2, z.2.2, 0, 0, 0, 0, 0, 0] := ⟨_, rfl⟩
  have hFc : Continuous F := by
    have e1 : F = fun z => (fun y : (ℝ × ℝ × (Fin (A b).n → ℝ) × (Fin (A b).n → ℝ)) ×
        (Fin 4 → Fin (A b).n → ℝ) => refB y.1 y.2) ((z.1, σ0, z.2.1, z.2.2), 0) := by
      rw [hF]
      rfl
    rw [e1]
    refine continuous_refB.comp ?_
    exact (continuous_fst.prod_mk (continuous_const.prod_mk continuous_snd)).prod_mk
      continuous_const
  have hF0 : F (τ, 0, 0) ∈ WT g.transport x0.path a.path a.map a.small γ γ e (A b) Ω := by
    have t0 : bT 0 (F (τ, 0, 0)) = τ := by
      rw [hF]
      exact bT_packB _ _ 0
    have t1 : bT 1 (F (τ, 0, 0)) = σ0 := by
      rw [hF]
      exact bT_packB _ _ 1
    have v0 : bV 0 (F (τ, 0, 0)) = 0 := by
      rw [hF]
      exact (bV_packB _ _ 0).trans (by simp only [Matrix.cons_val_zero])
    have v1 : bV 1 (F (τ, 0, 0)) = 0 := by
      rw [hF]
      exact (bV_packB _ _ 1).trans (by simp only [Matrix.cons_val_one, Matrix.head_cons])
    have v2 : bV 2 (F (τ, 0, 0)) = 0 := by
      rw [hF]
      exact (bV_packB _ _ 2).trans
        (by simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons])
    have hat : AtPoint γ γ (A b) (F (τ, 0, 0)) γ γ γ := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, mem_extChartAt_source (I := T.I) γ,
        mem_extChartAt_source (I := T.I) γ, mem_extChartAt_source (I := T.I) γ⟩
      · rw [t0]; exact hAγ
      · rw [t0]; exact hAγ
      · rw [t0]; exact hAγ
      · rw [v0, t0, hAl]
      · rw [v1, t0, hAl]
      · rw [v2, t0, hAl]
    refine WT_mem g.transport x0.path a.path a.map a.small γ γ e (A b) Ω _ γ γ hat ?_
      (g.transport.diag_mem _) ?_
    · rw [t0, v0]
      exact hmem
    · rw [t1]
      exact isUnit_diag g.transport (x0.path.compatible σ0) (a.path.compatible σ0) _
  obtain ⟨O, hO⟩ : ∃ O : Set (ℝ × (Fin (A b).n → ℝ) × (Fin (A b).n → ℝ)),
      O = {z | (z.1, z.2.1) ∈ Ω} ∩ F ⁻¹' WT g.transport x0.path a.path a.map a.small γ γ e
        (A b) Ω := ⟨_, rfl⟩
  have hOo : IsOpen O := by
    rw [hO]
    exact (hΩ.preimage (continuous_fst.prod_mk (continuous_fst.comp continuous_snd))).inter
      (hW.preimage hFc)
  have hOm : (τ, (0 : Fin (A b).n → ℝ), (0 : Fin (A b).n → ℝ)) ∈ O := by
    rw [hO]
    exact ⟨hmem, hF0⟩
  obtain ⟨ρ0, hρ0, hball⟩ := Metric.isOpen_iff.1 hOo _ hOm
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = min (ρ0/2) (1/4) := ⟨_, rfl⟩
  have hρ : 0 < ρ := hρdef ▸ lt_min (half_pos hρ0) (by norm_num)
  have hρlt : ρ < ρ0 := hρdef ▸ (min_le_left _ _).trans_lt (half_lt_self hρ0)
  have hin : ∀ t ∈ Icc (τ-ρ) (τ+ρ), ∀ v w : Fin (A b).n → ℝ, ‖v‖ ≤ ρ → ‖w‖ ≤ ρ →
      (t, v, w) ∈ O := by
    intro t ht v w hv hw
    refine hball ?_
    rw [mem_ball, Prod.dist_eq, Prod.dist_eq]
    refine max_lt ?_ (max_lt ?_ ?_)
    · refine lt_of_le_of_lt ?_ hρlt
      rw [Real.dist_eq, abs_le]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · rw [dist_zero_right]
      exact hv.trans_lt hρlt
    · rw [dist_zero_right]
      exact hw.trans_lt hρlt
  refine ⟨ρ, ρ, hρ, hρdef ▸ min_le_right _ _, hρ, γ, γ, e, fun t ht v hv => ?_,
    fun t ht v w hv hw => ?_⟩
  · have h := (hin t ht v 0 hv (by rw [norm_zero]; exact hρ.le))
    rw [hO] at h
    have h1 := h.1
    rw [mem_setOf_eq, hΩdef] at h1
    exact ⟨h1.1, h1.2.1, h1.2.1, h1.2.2⟩
  · have h := hin t ht v w hv hw
    rw [hO] at h
    have h2 := h.2
    rw [mem_preimage, hF] at h2
    rw [← hΩdef]
    exact h2

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Tail
end
