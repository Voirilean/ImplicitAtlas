import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.TransitionEstimate
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Collect

/-! The linear data of all truncations on a single overlap admit a
common absolute majorant. One can hold the source coordinate fixed or
move it, for example by inverting a source branch coordinate. -/
noncomputable section
open Set Metric Filter
open scoped Topology
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality.Cousin
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Majorant
open Principal
variable {I P : Type} {l : Filter I} {δ : I → ℝ} {S : Set P}
    {N : I → ℕ} {β : I → ℕ → ℝ} {x : P → ℂ} {y : I → P → ℂ → ℂ} {r : ℝ}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem poly_linear (n : ℕ) (L : ℂ × E →L[ℂ] ℂ) (w v : ℕ → ℂ) (a : ℕ → E)
    (c : ℕ → ℂ) (h : ∀ k < n, L (-w k,a k) + v k = c k) (t : ℂ) :
    L (-poly n w t,poly n a t) + poly n v t = poly n c t := by
  have he : (-poly n w t,poly n a t) = poly n (fun k => (-w k,a k)) t := by
    ext <;> simp [poly,Prod.fst_sum,Prod.snd_sum]
  rw [he]
  unfold poly
  rw [map_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [map_smul,← smul_add,h k (Finset.mem_range.mp hk)]

theorem transition_cost {f : ℂ × E → ℂ} {K : Set (ℂ × E)}
    (hk : IsCompact K) (hx : MapsTo (fun p => (x p,(0 : E))) S K) (hf : AnalyticOnNhd ℂ f K)
    {u : I → P → ℕ → ℂ → ℂ} {a : I → P → ℕ → E} {v : I → P → ℕ → ℂ}
    {z : I → P → ℂ → ℂ} {D : P → ℂ} {B : ℝ} {c : I → ℕ → P → ℂ}
    {R : I → P → ℂ × ℂ → ℂ}
    (h : buffered l δ S r x y) (hb : budget l δ N β)
    (hδ : Tendsto δ l (𝓝 0)) (hn : ∀ᶠ i in l, 0 ≤ δ i)
    (hu : boundedField l S r N β u) (ha : ∀ᶠ i in l, ∀ p ∈ S, ∀ k < N i, ‖a i p k‖ ≤ β i k)
    (hz : small l δ 2 S (fun i p t => z i p t - f (x p,0) + poly (N i) (v i p) t))
    (hB : 0 ≤ B) (hD : ∀ p ∈ S, D p ≠ 0 ∧ ‖(D p)⁻¹‖ ≤ B)
    (hr : ∀ᶠ i in l, ∀ p ∈ S, AnalyticAt ℂ (R i p) (x p,0) ∧
      (∀ᶠ w in 𝓝 (x p), flat (N i + 1) (fun t => R i p (w,t))) ∧
      y i p 0 = x p ∧ (∀ᶠ t in 𝓝 0, R i p (y i p t,t) =
        f (displaced (N i) (u i p) (y i p t) t,poly (N i) (a i p) t) - z i p t) ∧
      cf (N i+1) (fun t => R i p (x p,t)) = -(D p * c i (N i) p) ∧
      ∀ k < N i, fderiv ℂ f (x p,0) (-u i p k (x p),a i p k) + v i p k = D p * c i k p) :
    cost l δ N (fun i k b => ∀ p ∈ S, ‖c i k p‖ ≤ b) := by
  have h₁ := polynomial (u := a) hb zero_le_one (by simpa only [one_mul] using ha)
  have h₂ := error_estimate hk hx hf (v := fun i p => poly (N i) (v i p))
    (z := z) h hb hδ hn hu h₁ hz
  apply cost.of_error h₂ hB
  obtain ⟨_,_,hy⟩ := h.1
  filter_upwards [hy,hr] with i hi he
  intro p hp k hk'
  obtain ⟨hr',hf',hy0,he',hc,hl⟩ := he p hp
  have hya := (hi p hp).1.analyticAt (ball_mem_nhds _ (show (0 : ℝ) < 4 by norm_num))
  have e := recover hr' hf' hya hy0 (fun j => D p * c i j p) hc k hk'
  have hl' := poly_linear (N i) (fderiv ℂ f (x p,0)) (fun j => u i p j (x p))
    (v i p) (a i p) (fun j => D p * c i j p) hl
  have heq : (fun t => R i p (y i p t,t) - poly (N i) (fun j => D p * c i j p) t) =ᶠ[𝓝 0]
      (fun t => f (displaced (N i) (u i p) (y i p t) t,poly (N i) (a i p) t) - z i p t -
        (fderiv ℂ f (x p,0) (-poly (N i) (fun k => u i p k (x p)) t,poly (N i) (a i p) t) +
          poly (N i) (v i p) t)) := by
    filter_upwards [he'] with t ht
    simp only [ht,hl']
  rw [cf_congr heq] at e
  rw [e,norm_neg]
  calc
    ‖c i k p‖ = ‖(D p)⁻¹ * (D p * c i k p)‖ := by rw [inv_mul_cancel_left₀ (hD p hp).1]
    _ ≤ _ := by rw [norm_mul];exact mul_le_mul_of_nonneg_right (hD p hp).2 (norm_nonneg _)

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Majorant
