import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.BranchChart

/-! Realizing a pair of vertical fields by an honest deformation of the
node chart. The smoothing parameter changes by a holomorphic unit. -/
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.BranchUnit
local notation "Z" => (ℂ × ℂ) × ℂ

def field (u : ℂ → ℂ) (p : ℂ × ℂ) : ℂ := p.2 * dslope u 0 p.1

theorem field_an {r : ℝ} (hr : 0 < r) {u : ℂ → ℂ}
    (hd : DifferentiableOn ℂ u (ball 0 r)) : AnalyticAt ℂ (field u) 0 :=
  analyticAt_snd.mul ((slope_analytic hr hd 0 (mem_ball_self hr)).comp (f := fun p : ℂ × ℂ => p.1) analyticAt_fst)

theorem field_ne {r M : ℝ} {u : ℂ → ℂ} (hu : u 0 = 0)
    (hd : DifferentiableOn ℂ u (ball 0 r)) (hb : ∀ x ∈ ball (0 : ℂ) r, ‖u x‖ ≤ M)
    {t z : ℂ} (hz : z ∈ ball (0 : ℂ) r) (ht : ‖t‖ * M < r) :
    field u (z,t) ≠ 1 := by
  have hr := dist_nonneg.trans_lt (mem_ball.mp hz)
  have h : ‖field u (z,t)‖ < 1 := by
    change ‖t * dslope u 0 z‖ < 1
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_left (slope_bound hu hd hb hz) (norm_nonneg _)).trans_lt ?_
    rw [← mul_div_assoc,div_lt_one hr]
    exact ht
  exact fun e => by rw [e,norm_one] at h; exact (lt_irrefl _ h)

def scale (u v : ℂ → ℂ) (t : ℂ) := (1 - t * deriv u 0) * (1 - t * deriv v 0)

theorem scale_hol (u v : ℂ → ℂ) : AnalyticOnNhd ℂ (scale u v) univ := by
  intro x _
  exact (analyticAt_const.sub (analyticAt_id.mul analyticAt_const)).mul
    (analyticAt_const.sub (analyticAt_id.mul analyticAt_const))

theorem scale_deriv (u v s : ℂ → ℂ) {w : ℂ} (h : HasDerivAt s w 0) (h0 : s 0 = 0) :
    HasDerivAt (fun t => s t * scale u v t) w 0 := by
  have ha := (scale_hol u v 0 (mem_univ _)).differentiableAt.hasDerivAt
  simpa [h0,scale] using h.mul ha

theorem realize {u v : ℂ → ℂ} {r M : ℝ} (hr : 0 < r)
    (hu : u 0 = 0) (hv : v 0 = 0)
    (hU : DifferentiableOn ℂ u (ball 0 r)) (hV : DifferentiableOn ℂ v (ball 0 r))
    (hM : ∀ x ∈ ball (0 : ℂ) r, ‖u x‖ ≤ M ∧ ‖v x‖ ≤ M) :
    ∃ H : PartialHomeomorph Z Z, 0 ∈ H.source ∧ 0 ∈ H.target ∧
      ContDiffAt ℂ ω H 0 ∧ ContDiffAt ℂ ω H.symm 0 ∧
      (∀ p, H p = ch (field u) (field v) p) ∧
      (∀ x y, H ((x,y),0) = ((x,y),0)) ∧
      ∀ t, ‖t‖ * M < r → scale u v t ≠ 0 ∧
        (∀ x, H ((x,0),t) = ((x - t * u x,0),t)) ∧
        (∀ y, H ((0,y),t) = ((0,y - t * v y),t)) ∧
        ∀ x ∈ ball (0 : ℂ) r, ∀ y ∈ ball (0 : ℂ) r, ∀ s : ℂ,
          (H ((x,y),t)).1.1 * (H ((x,y),t)).1.2 = s * scale u v t ↔ x*y = s := by
  obtain ⟨H,hs,ht,he,hf,hi⟩ := inv _ _ (field_an hr hU) (field_an hr hV)
    (by simp [field]) (by simp [field])
  refine ⟨H,hs,ht,hf,hi,he,fun x y => by simp [he,ch,field,X],?_⟩
  intro t ht
  let A := fun z => field u (z,t)
  let B := fun z => field v (z,t)
  have ha : ∀ x ∈ ball (0 : ℂ) r, A x ≠ 1 :=
    fun _ h => field_ne hu hU (fun z hz => (hM z hz).1) h ht
  have hb : ∀ x ∈ ball (0 : ℂ) r, B x ≠ 1 :=
    fun _ h => field_ne hv hV (fun z hz => (hM z hz).2) h ht
  have h0 := ha 0 (mem_ball_self hr)
  have k0 := hb 0 (mem_ball_self hr)
  have hc : c A B = scale u v t := by simp [A,B,c,field,scale]
  have hn : scale u v t ≠ 0 := hc ▸
    mul_ne_zero (sub_ne_zero.mpr h0.symm) (sub_ne_zero.mpr k0.symm)
  refine ⟨hn,?_,?_,?_⟩
  · intro x
    rw [he]
    change ((X A B x 0, X B A 0 x), t) = _
    rw [show X A B x 0 = _ from axis_field u hu B x t k0]
    simp [X]
  · intro y
    rw [he]
    change ((X A B 0 y, X B A y 0), t) = _
    rw [show X B A y 0 = _ from axis_field v hv A y t h0]
    simp [X]
  intro x hx y hy s
  rw [he]
  change X A B x y * X B A y x = _ ↔ _
  rw [prod A B x y (ha x hx) (hb y hy),hc, mul_left_inj' hn]

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.BranchUnit
