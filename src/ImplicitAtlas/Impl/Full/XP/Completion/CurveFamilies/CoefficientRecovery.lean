import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.PolynomialEstimate
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Oscillation

/-! Subtracting one linear polynomial from the last residual
recovers the data of every previous stage as well as the next one. -/
noncomputable section
open Set Metric Filter
open scoped Topology
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality.Cousin
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Majorant
open Principal
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem coefficients (u : ℕ → E) (n k : ℕ) :
    cf (k+1) (poly n u) = if k < n then u k else 0 := by
  have hh : ∀ j ∈ Finset.range n, AnalyticAt ℂ (fun t : ℂ => t^(j+1) • u j) 0 :=
    fun j _ => (analyticAt_id.pow _).smul analyticAt_const
  unfold poly
  rw [(cf_sum (Finset.range n) (fn := fun j (t : ℂ) => t^(j+1) • u j) hh (k+1)).2]
  simp only [cf_pow_smul,Nat.add_right_cancel_iff,Finset.sum_ite_eq,Finset.mem_range]

theorem poly_analytic (u : ℕ → E) (n : ℕ) :
    AnalyticAt ℂ (poly n u) 0 := by
  exact (cf_sum (Finset.range n) (fn := fun j (t : ℂ) => t^(j+1) • u j)
    (fun _ _ => (analyticAt_id.pow _).smul analyticAt_const) 0).1

variable {n : ℕ}
theorem recover {R : ℂ × ℂ → ℂ} {w : ℂ → ℂ} {z : ℂ}
    (hr : AnalyticAt ℂ R (z,0)) (hz : ∀ᶠ y in 𝓝 z, flat (n+1) (fun t => R (y,t)))
    (hw : AnalyticAt ℂ w 0) (hw0 : w 0 = z)
    (c : ℕ → ℂ) (he : cf (n+1) (fun t => R (z,t)) = -c n) :
    ∀ k ≤ n, cf (k+1) (fun t => R (w t,t) - poly n c t) = -c k := by
  have h : AnalyticAt ℂ (fun t => R (w t,t)) 0 :=
    (show AnalyticAt ℂ R (w 0,0) by rwa [hw0]).comp (f := fun t => (w t,t)) (hw.prod analyticAt_id)
  intro k hk
  rw [cf_sub h (poly_analytic c n),motion hr hz hw hw0 (k+1) (Nat.succ_le_succ hk),coefficients]
  rcases hk.eq_or_lt with rfl|hl
  · rw [if_neg (lt_irrefl _),sub_zero,he]
  rw [if_pos hl,hz.self_of_nhds (k+1) (Nat.succ_lt_succ hl),zero_sub]

theorem recover_fixed {R : ℂ → ℂ} (hr : AnalyticAt ℂ R 0) (hz : flat (n+1) R)
    (c : ℕ → ℂ) (he : cf (n+1) R = -c n) :
    ∀ k ≤ n, cf (k+1) (fun t => R t - poly n c t) = -c k := by
  intro k hk
  rw [cf_sub hr (poly_analytic c n),coefficients]
  rcases hk.eq_or_lt with rfl|hl
  · rw [if_neg (lt_irrefl _),sub_zero,he]
  rw [if_pos hl,hz (k+1) (Nat.succ_lt_succ hl),zero_sub]

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Majorant
