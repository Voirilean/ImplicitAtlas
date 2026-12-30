import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Inner

/-! Uniform control of analytic transition maps on compact sets. -/
noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence
open BufferedCousin CousinLinear.SolveAux
open Set Filter Metric
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Buffer
variable {g n : ℕ} {F : CurveFamilyData g n} {b : F.B} (D : WorkingCover F b)

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

def control (f : ℂ → ℂ) (K : E → ℂ → ℂ) (p : ℂ) (A : ℝ) : Prop :=
  ‖deriv f p‖ ≤ A ∧ ‖(deriv f p)⁻¹‖ ≤ A ∧ ∀ v, ‖K v p‖ ≤ A * ‖v‖

omit [NormedSpace ℂ E] in
theorem control.mono {f : ℂ → ℂ} {K : E → ℂ → ℂ} {p : ℂ} {A B : ℝ}
    (h : control f K p A) (he : A ≤ B) : control f K p B :=
  ⟨h.1.trans he,h.2.1.trans he,fun v =>
    (h.2.2 v).trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))⟩

theorem compact_control (F : ℂ × E → ℂ) (b : E) (f : ℂ → ℂ) (K : E → ℂ → ℂ)
    {s : Set ℂ} (hs : IsCompact s)
    (h : ∀ p ∈ s, AnalyticAt ℂ F (p,b) ∧ AnalyticAt ℂ f p ∧ deriv f p ≠ 0 ∧
      ∀ v, K v p = fderiv ℂ F (p,b) (0,v) / deriv f p) :
    ∃ A, ∀ p ∈ s, control f K p A := by
  let c := fun p => ‖deriv f p‖ + ‖(deriv f p)⁻¹‖ + ‖fderiv ℂ F (p,b)‖ / ‖deriv f p‖
  have hc : ContinuousOn c s := by
    intro p hp
    obtain ⟨hF,hf,hd,-⟩ := h p hp
    have ha : ContinuousAt (deriv f) p := by
      obtain ⟨s',hs',ho,hp'⟩ := _root_.mem_nhds_iff.mp hf.eventually_analyticAt
      exact (AnalyticOnNhd.deriv (s := s') (fun y hy => hs' hy) p hp').continuousAt
    have hb : ContinuousAt (fun y => fderiv ℂ F (y,b)) p :=
      hF.fderiv.continuousAt.comp (f := fun y => (y,b)) (continuousAt_id.prod continuousAt_const)
    exact ((ha.norm.add (ha.inv₀ hd).norm).add
      (hb.norm.div ha.norm (norm_ne_zero_iff.mpr hd))).continuousWithinAt
  obtain ⟨A,hA⟩ := hs.exists_bound_of_continuousOn hc
  refine ⟨A,?_⟩
  intro p hp
  have hi : c p ≤ A := (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hA p hp)
  unfold c at hi
  have hn : 0 ≤ ‖fderiv ℂ F (p,b)‖ / ‖deriv f p‖ := by positivity
  refine ⟨by linarith [norm_nonneg ((deriv f p)⁻¹)],by linarith [norm_nonneg (deriv f p)],?_⟩
  intro v
  rw [(h p hp).2.2.2 v,norm_div]
  have hv := (fderiv ℂ F (p,b)).le_opNorm ((0 : ℂ),v)
  rw [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)] at hv
  refine (div_le_div_of_nonneg_right hv (norm_nonneg _)).trans ?_
  rw [mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right
    (by linarith [norm_nonneg (deriv f p),norm_nonneg ((deriv f p)⁻¹)]) (norm_nonneg _)

theorem uniform {α : Type} [Fintype α] (P : α → ℝ → Prop)
    (hm : ∀ i, Monotone (P i)) (h : ∀ i, ∃ A, P i A) : ∃ A : ℝ, 0 < A ∧ ∀ i, P i A := by
  choose C hC using h
  refine ⟨(∑ i, |C i|) + 1, by positivity,fun i => hm i ?_ (hC i)⟩
  exact (le_abs_self _).trans ((Finset.single_le_sum (f := fun j => |C j|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans (by linarith))

end
end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Buffer
