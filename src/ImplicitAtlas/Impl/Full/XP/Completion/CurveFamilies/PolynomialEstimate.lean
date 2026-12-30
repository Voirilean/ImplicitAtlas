import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Perturbation
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.MovingEstimate

/-! Evaluation of the vertical polynomials at fixed and moving points. -/
noncomputable section
open Set Metric Filter
open scoped Topology
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Majorant
variable {I P : Type} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
variable {l : Filter I} {δ : I → ℝ} {S : Set P}
    {N : I → ℕ} {β : I → ℕ → ℝ} {x : P → ℂ} {y : I → P → ℂ → ℂ}

def budget (l : Filter I) (δ : I → ℝ) (N : I → ℕ) (β : I → ℕ → ℝ) :=
  (∀ᶠ i in l, ∀ k < N i, 0 ≤ β i k) ∧ ∀ᶠ i in l, ∑ k ∈ Finset.range (N i), β i k ≤ δ i

def poly (n : ℕ) (u : ℕ → E) (t : ℂ) := ∑ k ∈ Finset.range n, t^(k+1) • u k

theorem constant {u : P → E} {b : ℝ} (hb : 0 ≤ b) (hu : ∀ p ∈ S, ‖u p‖ ≤ b) :
    absBound S (fun p (_ : ℂ) => u p) (2*b) :=
  cauchy hb (fun _ _ => differentiableOn_const _) (fun p hp _ _ => hu p hp)

theorem polynomial {u : I → P → ℕ → E} {C : ℝ} (hb : budget l δ N β) (hC : 0 ≤ C)
    (hu : ∀ᶠ i in l, ∀ p ∈ S, ∀ k < N i, ‖u i p k‖ ≤ C * β i k) :
    small l δ 1 S (fun i p => poly (N i) (u i p)) := by
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [hb.1,hb.2,hu] with i hn hs h
  have hh : ∀ k ∈ Finset.range (N i),
      absBound S (fun p (t : ℂ) => t^(k+1) • u i p k) (2*(C * β i k)) := by
    intro k hk
    have hk' := Finset.mem_range.mp hk
    exact shift (constant (mul_nonneg hC (hn k hk')) (fun p hp => h p hp k hk')) (k+1)
  refine (sum _ hh).mono ?_
  rw [← Finset.mul_sum,← Finset.mul_sum,pow_one,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs hC) (by norm_num)

def drift (l : Filter I) (δ : I → ℝ) (S : Set P) (x : P → ℂ) (y : I → P → ℂ → ℂ) :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ i in l, ∀ p ∈ S, DifferentiableOn ℂ (y i p) (ball 0 4) ∧
    ∀ t ∈ ball (0 : ℂ) 4, ‖y i p t - x p‖ ≤ M * δ i ^ 2

theorem drift.error (h : drift l δ S x y) :
    small l δ 2 S (fun i p t => y i p t - x p) := by
  obtain ⟨M,hM,he⟩ := h
  refine ⟨2*M,by positivity,?_⟩
  filter_upwards [he] with i hi
  rw [mul_assoc]
  exact cauchy (by positivity) (fun p hp => (hi p hp).1.sub (differentiableOn_const _))
    (fun p hp => (hi p hp).2)

theorem move_poly {u : I → P → ℕ → ℂ → ℂ} {C ε : ℝ} (hb : budget l δ N β)
    (hδ : Tendsto δ l (𝓝 0)) (hn : ∀ᶠ i in l, 0 ≤ δ i)
    (hC : 0 ≤ C) (he : 0 < ε) (hxy : drift l δ S x y)
    (hu : ∀ᶠ i in l, ∀ p ∈ S, ∀ k < N i, DifferentiableOn ℂ (u i p k) (ball (x p) ε) ∧
      ∀ z ∈ ball (x p) ε, ‖u i p k z‖ ≤ C * β i k) :
    small l δ 2 S (fun i p t => poly (N i) (fun k => u i p k (y i p t)) t -
      poly (N i) (fun k => u i p k (x p)) t) := by
  obtain ⟨M,hM,h⟩ := hxy
  have ht : Tendsto (fun i => M * δ i ^ 2) l (𝓝 0) := by
    simpa using (hδ.pow 2).const_mul M
  refine ⟨2 * (C / (ε/4) * M),by positivity,?_⟩
  filter_upwards [h,hb.1,hb.2,hu,ht.eventually (gt_mem_nhds (show 0 < ε/4 by positivity)),
    hδ.eventually (gt_mem_nhds zero_lt_one),hn] with i hi h0 hs hU hsmall hlt hpos
  let a := fun k p t => t^(k+1) • (u i p k (y i p t) - u i p k (x p))
  have h1 : ∀ k ∈ Finset.range (N i),
      absBound S (a k) (2 * ((C * β i k) / (ε/4) * (M * δ i ^ 2))) := by
    intro k hk
    have hk' := Finset.mem_range.mp hk
    exact shift (moving (x := x) (u := fun p => u i p k) he (by positivity) hsmall
      (mul_nonneg hC (h0 k hk')) (fun p hp => (hi p hp).1) (fun p hp => (hi p hp).2)
      (fun p hp => (hU p hp k hk').1) (fun p hp => (hU p hp k hk').2)) (k+1)
  have h2 := sum _ h1
  have h3 : ∑ k ∈ Finset.range (N i), 2 * (C * β i k / (ε / 4) * (M * δ i ^ 2)) ≤
      2 * (C / (ε / 4) * M) * δ i ^ 2 := by
    calc
      _ = (2 * (C / (ε/4) * M) * δ i ^ 2) * ∑ k ∈ Finset.range (N i), β i k := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) (hs.trans (le_of_lt hlt))
  simpa only [a,poly,smul_sub,Finset.sum_sub_distrib] using h2.mono h3

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Majorant
