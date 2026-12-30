import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Majorant

/-! Quadratic estimates for analytic functions on compact sets. The
same scalar majorant works at every evaluation point of any family. -/
noncomputable section
open Set Metric Filter
open scoped Topology NNReal ENNReal
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality.Cousin
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Majorant
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  {f : E → F} {K : Set E}

def expansion (f : E → F) (K : Set E) (C r : ℝ) : Prop :=
  ∀ x ∈ K, ∃ (z : E) (p : FormalMultilinearSeries ℂ E F) (R : ℝ),
    r ≤ R ∧ HasFPowerSeriesOnBall f p z (ENNReal.ofReal R) ∧
      (∀ k, ‖p k‖ ≤ C / R ^ k) ∧ ‖x-z‖ ≤ R / 4

omit [CompleteSpace E] [CompleteSpace F] in
theorem compact_expansion (hk : IsCompact K) (hf : AnalyticOnNhd ℂ f K) :
    ∃ C r, 0 ≤ C ∧ 0 < r ∧ expansion f K C r := by
  refine hk.induction_on (p := fun s => ∃ C r, 0 ≤ C ∧ 0 < r ∧ expansion f s C r)
    ⟨0,1,le_rfl,one_pos,fun _ h => h.elim⟩ ?_ ?_ ?_
  · rintro s t hst ⟨C,r,hC,hr,h⟩
    exact ⟨C,r,hC,hr,fun x hx => h x (hst hx)⟩
  · rintro s t ⟨C,r,hC,hr,h⟩ ⟨B,u,hB,hu,h'⟩
    refine ⟨max C B,min r u,hC.trans (le_max_left _ _),lt_min hr hu,?_⟩
    rintro x (hx|hx)
    · obtain ⟨z,p,R,hR,hp,hb,he⟩ := h x hx
      exact ⟨z,p,R,(min_le_left _ _).trans hR,hp,fun k => (hb k).trans
        (div_le_div_of_nonneg_right (le_max_left _ _) (pow_nonneg (hr.le.trans hR) _)),he⟩
    obtain ⟨z,p,R,hR,hp,hb,he⟩ := h' x hx
    exact ⟨z,p,R,(min_le_right _ _).trans hR,hp,fun k => (hb k).trans
      (div_le_div_of_nonneg_right (le_max_right _ _) (pow_nonneg (hu.le.trans hR) _)),he⟩
  intro x hx
  obtain ⟨p,ρ,hp⟩ := hf x hx
  obtain ⟨R,hR,hR'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  have h : 0 < (R : ℝ) := by exact_mod_cast hR
  obtain ⟨C,hC,hb⟩ := p.norm_mul_pow_le_of_lt_radius (r := R) (hR'.trans_le hp.r_le)
  refine ⟨ball x ((R : ℝ)/4),mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (by positivity)),
    C,R,hC.le,h,fun y hy => ⟨x,p,R,le_rfl,?_,fun k => ?_,(mem_ball_iff_norm.mp hy).le⟩⟩
  · rw [ENNReal.ofReal_coe_nnreal];exact hp.mono hR hR'.le
  rw [le_div_iff₀ (pow_pos h _)]
  exact hb k

theorem quadratic (hk : IsCompact K) (hf : AnalyticOnNhd ℂ f K) :
    ∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧
    ∀ {P : Type} {S : Set P} {x : P → E} {y : P → ℂ → E} {B : ℝ}, MapsTo x S K →
      absBound S y B → B ≤ r →
      absBound S (fun q t => f (x q + y q t) - f (x q) - fderiv ℂ f (x q) (y q t)) (C * B^2) := by
  obtain ⟨C,r,hC,hr,h⟩ := compact_expansion hk hf
  refine ⟨2*C*(4/r)^2,r/4,by positivity,by positivity,?_⟩
  intro P S x y B hx hy hb
  choose! z p R hR hp hk' hz using fun q (hq : q ∈ S) => h _ (hx hq)
  have hsmall : ∀ q ∈ S, ∀ t ∈ ball (0 : ℂ) 1, ‖y q t‖ ≤ r/4 :=
    fun q hq t ht => (hy.norm hq ht).trans hb
  obtain ⟨hd,β,hβ,hb',hm⟩ := hy
  obtain ⟨b,hn,hs,ha⟩ := maj_series 2 hr hC p R (fun q => x q - z q) y β
    hR hk' hz hm hd hsmall hb' hβ hb
  refine ⟨?_,b,hn,fun N => (hs N).trans_eq (by ring),ha.congr ?_⟩
  · intro q hq t ht
    have ht' := (hd q hq).differentiableAt (isOpen_ball.mem_nhds ht)
    have hr' := hr.trans_le (hR q hq)
    have han : AnalyticAt ℂ f (x q + y q t) := by
      apply (hp q hq).analyticAt_of_mem
      rw [EMetric.mem_ball,edist_eq_enorm_sub,← ofReal_norm_eq_enorm,
        ENNReal.ofReal_lt_ofReal_iff hr']
      rw [add_sub_right_comm]
      exact (norm_add_le _ _).trans_lt (by linarith [hz q hq,hsmall q hq t ht,hR q hq])
    have h₁ := han.differentiableAt.comp (f := fun l => x q + y q l) t
      ((differentiableAt_const _).add ht')
    have h₂ := (fderiv ℂ f (x q)).differentiableAt.comp (f := y q) t ht'
    exact ((h₁.sub (differentiableAt_const _)).sub h₂).differentiableWithinAt
  intro q hq
  filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with t ht
  have e := part_two (hr.trans_le (hR q hq)) (hp q hq) (hk' q hq) hC (hz q hq)
    ((hsmall q hq t ht).trans (div_le_div_of_nonneg_right (hR q hq) (by norm_num)))
  have he : z q + (x q - z q) = x q := by abel
  rwa [he] at e

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Majorant
