import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Majorant

/-! Analytic evaluation in a moving inner disc has a uniformly small
error, even when the fields are bounded only on the open outer disc. -/
noncomputable section
open Set Metric Filter
open scoped Topology
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality.Cousin
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Majorant
variable {P : Type*} {S : Set P} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem cauchy {f : P → ℂ → E} {M : ℝ} (hM : 0 ≤ M)
    (hd : ∀ p ∈ S, DifferentiableOn ℂ (f p) (ball 0 4))
    (hb : ∀ p ∈ S, ∀ t ∈ ball (0 : ℂ) 4, ‖f p t‖ ≤ M) : absBound S f (2*M) := by
  have hsub : closedBall (0 : ℂ) 2 ⊆ ball 0 4 := closedBall_subset_ball (by norm_num)
  refine ⟨fun p hp => (hd p hp).mono (ball_subset_ball (by norm_num)),
    fun n => M * (1/2 : ℝ)^n,fun n => by positivity,?_,?_⟩
  · intro N
    have h : Summable (fun n : ℕ => M * (1/2 : ℝ)^n) := summable_geometric_two.mul_left _
    refine (sum_le_tsum (Finset.range N) (fun _ _ => by positivity) h).trans_eq ?_
    rw [tsum_mul_left,tsum_geometric_two,mul_comm]
  intro p hp
  refine ⟨(hd p hp).analyticAt (ball_mem_nhds _ (by norm_num)),fun n => ?_⟩
  have h : DiffContOnCl ℂ (f p) (ball 0 2) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball (0 : ℂ) (by norm_num : (2 : ℝ) ≠ 0)]
    exact (hd p hp).mono hsub
  refine (norm_cf_le (by norm_num : (0 : ℝ) < 2) h
    (fun t ht => hb p hp t (hsub (sphere_subset_closedBall ht))) n).trans_eq ?_
  dsimp only
  rw [div_pow,one_pow,mul_one_div]

theorem sum {ι : Type*} (s : Finset ι) {f : ι → P → ℂ → E} {b : ι → ℝ}
    (h : ∀ i ∈ s, absBound S (f i) (b i)) :
    absBound S (fun p t => ∑ i ∈ s, f i p t) (∑ i ∈ s, b i) := by
  choose! β hn hb hm using fun i hi => (h i hi).2
  refine ⟨fun p hp => DifferentiableOn.sum (fun i hi => (h i hi).1 p hp),
    fun n => ∑ i ∈ s, β i n,fun n => Finset.sum_nonneg (fun i hi => hn i hi n),
    fun N => ?_,Maj.sum s hm⟩
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun i hi => hb i hi N

theorem shift {f : P → ℂ → E} {B : ℝ} (h : absBound S f B) (k : ℕ) :
    absBound S (fun p t => t^k • f p t) B := by
  obtain ⟨hd,β,hn,hb,hm⟩ := h
  refine ⟨fun p hp => (differentiableOn_id.pow k).smul (hd p hp),
    fun n => if k ≤ n then β (n-k) else 0,fun n => ?_,
    fun N => (sum_shift_le hn k N).trans (hb N),maj_shift hm k⟩
  dsimp only
  split_ifs
  · exact hn _
  exact le_rfl

theorem moving {x : P → ℂ} {y : P → ℂ → ℂ} {u : P → ℂ → ℂ} {ε δ M : ℝ}
    (he : 0 < ε) (hδ : 0 ≤ δ) (hs : δ < ε/4) (hM : 0 ≤ M)
    (hy : ∀ p ∈ S, DifferentiableOn ℂ (y p) (ball 0 4))
    (hxy : ∀ p ∈ S, ∀ t ∈ ball (0 : ℂ) 4, ‖y p t - x p‖ ≤ δ)
    (hu : ∀ p ∈ S, DifferentiableOn ℂ (u p) (ball (x p) ε))
    (hb : ∀ p ∈ S, ∀ z ∈ ball (x p) ε, ‖u p z‖ ≤ M) :
    absBound S (fun p t => u p (y p t) - u p (x p)) (2 * (M / (ε/4) * δ)) := by
  refine cauchy (by positivity) ?_ ?_
  · intro p hp
    refine ((hu p hp).comp (hy p hp) ?_).sub (differentiableOn_const _)
    intro t ht
    exact mem_ball_iff_norm.mpr ((hxy p hp t ht).trans_lt (by linarith))
  intro p hp t ht
  exact (lip_of_bounded he (hu p hp) (hb p hp) ((hxy p hp t ht).trans_lt hs)).trans
    (mul_le_mul_of_nonneg_left (hxy p hp t ht) (by positivity))

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Majorant
