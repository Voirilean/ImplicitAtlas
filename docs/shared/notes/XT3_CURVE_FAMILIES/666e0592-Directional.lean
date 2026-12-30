import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Sampling
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Collect

/-! Recovering the homogeneous forms from analytic functions
restricted to lines through the central parameter. -/
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality.Cousin
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Interpolation
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {d : ℕ} {f : V → ℂ}

def coefficient (d : ℕ) (f : V → ℂ) : Form V d :=
  ((d.factorial : ℂ)⁻¹) • iteratedFDeriv ℂ d f 0

theorem line_cf (hf : AnalyticAt ℂ f 0) (v : V) :
    cf d (fun t : ℂ => f (t • v)) = coefficient d f (fun _ => v) := by
  obtain ⟨U,hU,ho,h0⟩ := _root_.mem_nhds_iff.mp hf.eventually_analyticAt
  have hC : ∀ n : ℕ, ContDiffOn ℂ n f U := fun n =>
    (show AnalyticOnNhd ℂ f U from fun _ h => hU h).contDiffOn ho.uniqueDiffOn
  have hc : Continuous (fun t : ℂ => t • v) := by fun_prop
  have h : ∀ n, ∀ t : ℂ, t • v ∈ U → iteratedDeriv n (fun t : ℂ => f (t • v)) t =
      iteratedFDeriv ℂ n f (t • v) (fun _ => v) := by
    intro n
    induction n with
    | zero => intro t _; simp
    | succ n ih =>
      intro t ht
      have hev : iteratedDeriv n (fun t : ℂ => f (t • v)) =ᶠ[𝓝 t]
          fun t => iteratedFDeriv ℂ n f (t • v) (fun _ => v) := by
        filter_upwards [hc.continuousAt (ho.mem_nhds ht)] with w hw using ih w hw
      rw [iteratedDeriv_succ,hev.deriv_eq,iteratedFDeriv_succ_apply_left]
      have hd : DifferentiableAt ℂ (iteratedFDeriv ℂ n f) (t • v) := by
        have h1 := (hC (n+1)).differentiableOn_iteratedFDerivWithin (m := n)
          (by exact_mod_cast Nat.lt_succ_self n) ho.uniqueDiffOn
        refine (h1.differentiableAt (ho.mem_nhds ht)).congr_of_eventuallyEq ?_
        filter_upwards [ho.mem_nhds ht] with z hz
        exact (iteratedFDerivWithin_of_isOpen n ho hz).symm
      have hl : HasDerivAt (fun t : ℂ => t • v) v t := by simpa using (hasDerivAt_id t).smul_const v
      exact ((ContinuousMultilinearMap.apply ℂ (fun _ : Fin n => V) ℂ (fun _ => v)).hasFDerivAt.comp_hasDerivAt
        t (hd.hasFDerivAt.comp_hasDerivAt t hl)).deriv
  rw [cf,h d 0 (by simpa using h0),zero_smul]
  rfl

theorem recover_line {R : V → ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hr : ∀ v, ∀ᶠ t in 𝓝 (0 : ℂ), R v t = f (t • v)) :
    ∃ A : Form V d, ∀ v, cf d (R v) = A (fun _ => v) :=
  ⟨coefficient d f,fun v => (cf_congr (hr v) d).trans (line_cf hf v)⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Interpolation
