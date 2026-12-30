import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.SeriesConvergence
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Principal

/-! Geometric tails at a moving input and transfer of the jets of
analytic errors to the limit. -/
noncomputable section
open Set Metric Filter
open scoped Topology
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality.Cousin
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Interpolation
open Majorant Principal
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {m : ℕ}

theorem tail [CompleteSpace E] {u : ℕ → E} {C : ℝ} (hu : ∀ k, ‖u k‖ ≤ C)
    {t : ℂ} (ht : t ∈ ball (0 : ℂ) (1/2)) (m : ℕ) :
    ‖sumSeries u t - poly m u t‖ ≤ 2*C*‖t‖^(m+1) := by
  have hs := (convergence hu (ball_subset_ball (by norm_num : (1/2 : ℝ) ≤ 1) ht)).1.of_norm
  have he : HasSum (fun k => t^(k+m+1) • u (k+m)) (sumSeries u t - poly m u t) :=
    (hasSum_nat_add_iff' (f := fun k => t^(k+1) • u k) m).2 hs.hasSum
  have hg : HasSum (fun k : ℕ => C * ‖t‖^(m+1) * (1/2 : ℝ)^k) (C * ‖t‖^(m+1) * 2) :=
    hasSum_geometric_two.mul_left _
  rw [← he.tsum_eq]
  refine (tsum_of_norm_bounded hg ?_).trans_eq (by ring)
  intro k
  rw [norm_smul,norm_pow,Nat.add_assoc,pow_add]
  calc
    _ ≤ (1/2 : ℝ)^k * ‖t‖^(m+1) * C :=
      mul_le_mul (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (mem_ball_zero_iff.mp ht).le _) (by positivity))
        (hu _) (norm_nonneg _) (by positivity)
    _ = _ := by ring

def jet (m : ℕ) (u v : ℂ → E) (x : E) :=
  AnalyticAt ℂ u 0 ∧ AnalyticAt ℂ v 0 ∧ u 0 = x ∧ v 0 = x ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝 (0 : ℂ), ‖u t - v t‖ ≤ C * ‖t‖^(m+1)

namespace jet
variable {u v : ℂ → E} {x : E}

theorem refl (m : ℕ) (ha : AnalyticAt ℂ u 0) : jet m u u (u 0) :=
  ⟨ha,ha,rfl,rfl,0,le_rfl,Eventually.of_forall fun _ => by simp⟩

theorem pair {u' v' : ℂ → F} {y : F} (h : jet m u v x) (h' : jet m u' v' y) :
    jet m (fun t => (u t,u' t)) (fun t => (v t,v' t)) (x,y) := by
  obtain ⟨ha,hb,h0,h1,C,hC,h⟩ := h
  obtain ⟨ha',hb',h0',h1',D,hD,h'⟩ := h'
  refine ⟨ha.prod ha',hb.prod hb',Prod.ext h0 h0',Prod.ext h1 h1',
    C+D,add_nonneg hC hD,?_⟩
  filter_upwards [h,h'] with t ht ht'
  rw [Prod.norm_def,add_mul]
  exact max_le (ht.trans (le_add_of_nonneg_right (by positivity)))
    (ht'.trans (le_add_of_nonneg_left (by positivity)))

theorem comp [CompleteSpace F] {f : E → F} (h : jet m u v x) (hf : AnalyticAt ℂ f x) :
    jet m (fun t => f (u t)) (fun t => f (v t)) (f x) := by
  obtain ⟨ha,hb,h0,h1,C,hC,h⟩ := h
  obtain ⟨L,S,hS,hL⟩ := hf.hasStrictFDerivAt.exists_lipschitzOnWith
  refine ⟨(show AnalyticAt ℂ f (u 0) by rwa [h0]).comp (f := u) ha,
    (show AnalyticAt ℂ f (v 0) by rwa [h1]).comp (f := v) hb,
    congrArg f h0,congrArg f h1,L*C,mul_nonneg L.coe_nonneg hC,?_⟩
  filter_upwards [h,ha.continuousAt (show S ∈ 𝓝 (u 0) by rwa [h0]),
    hb.continuousAt (show S ∈ 𝓝 (v 0) by rwa [h1])] with t ht hu hv
  rw [mul_assoc]
  exact (hL.norm_sub_le hu hv).trans (mul_le_mul_of_nonneg_left ht L.coe_nonneg)

theorem sub [CompleteSpace E] {u' v' : ℂ → E} {y : E} (h : jet m u v x) (h' : jet m u' v' y) :
    jet m (fun t => u t - u' t) (fun t => v t - v' t) (x-y) :=
  (h.pair h').comp (f := fun p => p.1 - p.2) (analyticAt_fst.sub analyticAt_snd)

theorem flat_left [CompleteSpace E] (h : jet m u v x) (hv : flat (m+1) v) : flat (m+1) u := by
  obtain ⟨ha,hb,_,_,_,_,h⟩ := h
  intro k hk
  have he := cf_eq_zero_of_bound (ha.sub hb) h hk
  change cf k (fun t => u t - v t) = 0 at he
  rwa [cf_sub ha hb,hv k hk,sub_zero] at he

end jet

theorem vanish [CompleteSpace E] {u : ℂ → E} (hu : AnalyticAt ℂ u 0)
    (h : ∀ m, flat (m+1) u) : ∀ᶠ t in 𝓝 (0 : ℂ), u t = 0 := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (ev_of_analyticAt hu)
  have hd : DifferentiableOn ℂ u (ball 0 r) := fun _ ht => (hs ht).differentiableWithinAt
  filter_upwards [ball_mem_nhds (0 : ℂ) hr] with t ht
  rw [← (hasSum_cf hd ht).tsum_eq]
  simp [fun k => h k k (Nat.lt_succ_self k)]

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Interpolation
