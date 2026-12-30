import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.BufferedMotion

/-! Uniformly controlled holomorphic motions above a compact set.
The selected local solutions may use distinct inverse charts. -/
noncomputable section
open Set Metric Filter
open scoped Topology
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Majorant
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {K : Set ℂ} {I P : Type} {S : Set P} {l : Filter I} {δ : I → ℝ}
    {x : P → ℂ} {v : P → E}

/-- No compatibility between distinct germs in this selection is needed. -/
theorem pick {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] (hk : IsCompact K) (T : ℂ → (E → F) → Prop)
    (h : ∀ z ∈ K, ∃ f : ℂ × E → F, AnalyticAt ℂ f (z,0) ∧
      ∀ᶠ w in 𝓝 z, T w (fun u => f (w,u))) :
    ∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧ ∀ z ∈ K, ∃ u : E → F, T z u ∧
      ∀ v ∈ ball (0 : E) r, AnalyticAt ℂ u v ∧ ‖u v - u 0‖ ≤ C * ‖v‖ := by
  let H := fun (z : ℂ) (C r : ℝ) => ∃ u : E → F, T z u ∧
    ∀ v ∈ ball (0 : E) r, AnalyticAt ℂ u v ∧ ‖u v - u 0‖ ≤ C * ‖v‖
  have mono : ∀ {z C r L s}, H z C r → C ≤ L → s ≤ r → H z L s := by
    rintro z C r L s ⟨u,ht,hu⟩ hc hr
    refine ⟨u,ht,fun v hv => ?_⟩
    obtain ⟨ha,hb⟩ := hu v (ball_subset_ball hr hv)
    exact ⟨ha,hb.trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _))⟩
  refine hk.induction_on (p := fun s => ∃ C r, 0 ≤ C ∧ 0 < r ∧ ∀ z ∈ s, H z C r)
    ⟨0,1,le_rfl,one_pos,fun _ h => h.elim⟩ ?_ ?_ ?_
  · rintro s t hst ⟨C,r,hC,hr,h⟩
    exact ⟨C,r,hC,hr,fun x hx => h x (hst hx)⟩
  · rintro s t ⟨C,r,hC,hr,h⟩ ⟨B,u,hB,hu,h'⟩
    refine ⟨max C B,min r u,hC.trans (le_max_left _ _),lt_min hr hu,?_⟩
    rintro z (hz|hz)
    · exact mono (h z hz) (le_max_left _ _) (min_le_left _ _)
    exact mono (h' z hz) (le_max_right _ _) (min_le_right _ _)
  intro z hz
  obtain ⟨f,hf,ht⟩ := h z hz
  obtain ⟨L,s,hs,hL⟩ := hf.hasStrictFDerivAt.exists_lipschitzOnWith
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hs hf.eventually_analyticAt)
  refine ⟨ball z r ∩ {w | T w (fun v => f (w,v))},
    mem_nhdsWithin_of_mem_nhds (inter_mem (ball_mem_nhds z hr) ht),
    L,r,L.coe_nonneg,hr,?_⟩
  rintro w ⟨hw,ht'⟩
  refine ⟨fun v => f (w,v),ht',?_⟩
  intro v hv
  have hv' := hsub (show (w,v) ∈ ball (z,(0 : E)) r by
    rw [mem_ball,Prod.dist_eq];exact max_lt (mem_ball.mp hw) (mem_ball.mp hv))
  have hw' := hsub (show (w,(0 : E)) ∈ ball (z,(0 : E)) r by
    rw [mem_ball,Prod.dist_eq,dist_self];exact max_lt (mem_ball.mp hw) hr)
  refine ⟨hv'.2.comp (f := fun v => (w,v)) (analyticAt_const.prod analyticAt_id),?_⟩
  simpa [Prod.norm_def] using hL.norm_sub_le hv'.1 hw'.1

def line (r : ℝ) (v : E) (t : ℂ) : E := ((r : ℂ)^2 * t) • v

theorem line_an (r : ℝ) (v : E) (t : ℂ) : AnalyticAt ℂ (line r v) t :=
  (analyticAt_const.mul analyticAt_id).smul analyticAt_const

theorem line_bound {v : E} (hv : ‖v‖ ≤ 1) {t : ℂ} (ht : t ∈ ball (0 : ℂ) 4) (r : ℝ) :
    ‖line r v t‖ ≤ 4 * r^2 := by
  rw [line,norm_smul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  exact (mul_le_of_le_one_right (by positivity) hv).trans
    ((mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp ht).le (sq_nonneg r)).trans_eq (mul_comm _ _))

theorem drift_apply {C r : ℝ} {u : P → E → ℂ}
    (hδ : Tendsto δ l (𝓝 0)) (hv : ∀ p ∈ S, ‖v p‖ ≤ 1)
    (hC : 0 ≤ C) (hr : 0 < r)
    (h : ∀ p ∈ S, ∀ w ∈ ball (0 : E) r, AnalyticAt ℂ (u p) w ∧ ‖u p w - u p 0‖ ≤ C * ‖w‖)
    (he : ∀ p ∈ S, u p 0 = x p) :
    drift l δ S x (fun i p t => u p (line (δ i) (v p) t)) := by
  have ht : Tendsto (fun i => 4 * δ i ^ 2) l (𝓝 0) := by simpa using (hδ.pow 2).const_mul 4
  refine ⟨C*4,by positivity,?_⟩
  filter_upwards [ht.eventually (gt_mem_nhds hr)] with i hi
  intro p hp
  have hh := fun t ht => h p hp (line (δ i) (v p) t)
    (mem_ball_zero_iff.mpr ((line_bound (hv p hp) ht _).trans_lt hi))
  refine ⟨fun t ht => ((hh t ht).1.comp (f := line (δ i) (v p))
    (line_an _ _ _)).differentiableAt.differentiableWithinAt,?_⟩
  intro t ht'
  rw [← he p hp,mul_assoc]
  exact (hh t ht').2.trans (mul_le_mul_of_nonneg_left (line_bound (hv p hp) ht' _) hC)

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Majorant
