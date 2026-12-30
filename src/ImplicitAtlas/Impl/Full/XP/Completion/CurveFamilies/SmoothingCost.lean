import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Truncation
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Collect

/-! A single absolute bound for all the smoothing coefficients
including the contribution from both vertical fields at the node. -/
noncomputable section
open Set Metric Filter
open scoped Topology
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality.Cousin
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Majorant
open Principal
variable {I P : Type} {l : Filter I} {δ : I → ℝ} {S : Set P}
    {N : I → ℕ} {β : I → ℕ → ℝ} {r : ℝ}

def cross (z : ℂ × ℂ × ℂ) := z.1 * ((1 - z.2.1) * (1 - z.2.2))

theorem cross_an : AnalyticAt ℂ cross 0 :=
  analyticAt_fst.mul ((analyticAt_const.sub (analyticAt_fst.comp analyticAt_snd)).mul
    (analyticAt_const.sub (analyticAt_snd.comp analyticAt_snd)))

theorem cross_slope (p q : ℂ) : fderiv ℂ cross 0 (0,p,q) = 0 := by
  let u : ℂ → ℂ × ℂ × ℂ := fun s => (0,s*p,s*q)
  have h : HasDerivAt u (0,p,q) 0 := by
    have hp : HasDerivAt (fun s : ℂ => s*p) p 0 := by simpa using (hasDerivAt_id' (𝕜 := ℂ) (0 : ℂ)).mul_const p
    have hq : HasDerivAt (fun s : ℂ => s*q) q 0 := by simpa using (hasDerivAt_id' (𝕜 := ℂ) (0 : ℂ)).mul_const q
    exact (hasDerivAt_const _ _).prod (hp.prod hq)
  have he : u 0 = 0 := by ext <;> simp [u]
  have hf : AnalyticAt ℂ cross (u 0) := by rw [he]; exact cross_an
  have ha : HasDerivAt (cross ∘ u) 0 0 := by simpa [Function.comp_def,cross,u] using
    (hasDerivAt_const (0 : ℂ) (0 : ℂ))
  have h' := (hf.differentiableAt.hasFDerivAt.comp_hasDerivAt _ h).unique ha
  rwa [he] at h'

theorem cross_estimate {σ : I → P → ℂ → ℂ} {u v : I → P → ℕ → ℂ → ℂ}
    (hσ : drift l δ S 0 σ) (hb : budget l δ N β)
    (hδ : Tendsto δ l (𝓝 0)) (hn : ∀ᶠ i in l, 0 ≤ δ i)
    (hr : 0 < r) (hu : branchField l S r N β u) (hv : branchField l S r N β v) :
    small l δ 2 S (fun i p t => σ i p t * ((1 - slopeSum (N i) (u i p) 0 t) *
      (1 - slopeSum (N i) (v i p) 0 t))) := by
  have h0 := buffered.fixed l δ (S := S) (x := 0) (fun _ _ => mem_ball_self (x := (0 : ℂ)) hr)
  have h₁ := slope_estimate h0 hb hδ hn hr hu
  have h₂ := slope_estimate h0 hb hδ hn hr hv
  have hc : AnalyticOnNhd ℂ cross {0} := by rintro _ rfl;exact cross_an
  have hh := (hσ.approx.pair (h₁.pair h₂)).comp hδ hn isCompact_singleton (fun _ _ => rfl) hc
  apply hh.2.congr
  refine Eventually.of_forall fun i p _ t => ?_
  dsimp only
  rw [show ((0 : P → ℂ) p,(0 : P → ℂ) p,(0 : P → ℂ) p) = 0 from rfl]
  simp only [Pi.zero_apply,cross_slope,sub_zero]
  simp [cross]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem smoothing_cost {f : E → ℂ} (hf : AnalyticAt ℂ f 0) (hf0 : f 0 = 0)
    {a : I → P → ℕ → E} {z : I → P → ℂ → ℂ} {c : I → ℕ → P → ℂ}
    (hb : budget l δ N β) (hδ : Tendsto δ l (𝓝 0))
    (ha : ∀ᶠ i in l, ∀ p ∈ S, ∀ k < N i, ‖a i p k‖ ≤ β i k)
    (hz : small l δ 2 S z)
    (hr : ∀ᶠ i in l, ∀ p ∈ S, let R := fun t => f (poly (N i) (a i p) t) - z i p t
      AnalyticAt ℂ R 0 ∧ flat (N i + 1) R ∧ cf (N i+1) R = -c i (N i) p ∧
      ∀ k < N i, fderiv ℂ f 0 (a i p k) = c i k p) :
    cost l δ N (fun i k b => ∀ p ∈ S, ‖c i k p‖ ≤ b) := by
  have h₁ := polynomial (u := a) hb zero_le_one (by simpa only [one_mul] using ha)
  have hh : AnalyticOnNhd ℂ f {0} := by rintro _ rfl;exact hf
  have h₂ := h₁.second (x := 0) hδ isCompact_singleton (fun _ _ => rfl) hh
  apply cost.of_error (h₂.sub hz) zero_le_one
  filter_upwards [hr] with i hi
  intro p hp k hk
  obtain ⟨hr',hf',hc,hl⟩ := hi p hp
  have e := recover_fixed hr' hf' (fun j => c i j p) hc k hk
  have he (t : ℂ) : fderiv ℂ f 0 (poly (N i) (a i p) t) = poly (N i) (fun j => c i j p) t := by
    unfold poly
    rw [map_sum]
    exact Finset.sum_congr rfl fun j hj => by rw [map_smul,hl j (Finset.mem_range.mp hj)]
  simp only [Pi.zero_apply,hf0,zero_add,sub_zero,he,one_mul]
  simp only [sub_right_comm _ (z i p _) (poly (N i) _ _)] at e
  rw [e,norm_neg]

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Majorant
