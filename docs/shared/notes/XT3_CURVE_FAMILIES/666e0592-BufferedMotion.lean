import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.PolynomialEstimate

/-! A coordinate is evaluated either at a fixed point of the outer
disc or at a moving point of a strictly smaller disc. -/
noncomputable section
open Set Metric Filter
open scoped Topology
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Majorant
variable {I P E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {l : Filter I} {δ : I → ℝ} {S : Set P}
    {N : I → ℕ} {β : I → ℕ → ℝ} {x : P → ℂ} {y : I → P → ℂ → ℂ} {r : ℝ}

theorem small.zero (l : Filter I) (δ : I → ℝ) (S : Set P) (d : ℕ) :
    small l δ d S (0 : I → P → ℂ → E) := by
  refine ⟨0,le_rfl,Eventually.of_forall fun i => ?_⟩
  rw [zero_mul]
  exact (constant (S := S) (u := (0 : P → E)) (le_rfl : (0 : ℝ) ≤ 0)
    (fun _ _ => by simp)).mono (by norm_num)

theorem approx.fixed {u : I → P → ℂ → E} (hu : small l δ 1 S u) :
    approx l δ S 0 u u := by
  refine ⟨hu,(small.zero l δ S 2 (E := E)).congr ?_⟩
  exact Eventually.of_forall fun i p hp t => by simp

theorem drift.approx (h : drift l δ S x y) : Majorant.approx l δ S x 0 y := by
  refine ⟨small.zero _ _ _ _,h.error.congr ?_⟩
  exact Eventually.of_forall fun i p hp t => by simp

def buffered (l : Filter I) (δ : I → ℝ) (S : Set P) (r : ℝ) (x : P → ℂ) (y : I → P → ℂ → ℂ) :=
  drift l δ S x y ∧ (∀ p ∈ S, x p ∈ ball (0 : ℂ) r) ∧
    ((∃ R, R < r ∧ ∀ p ∈ S, ‖x p‖ ≤ R) ∨ ∀ i p t, y i p t = x p)

theorem buffered.fixed (l : Filter I) (δ : I → ℝ) (h : ∀ p ∈ S, x p ∈ ball (0 : ℂ) r) :
    buffered l δ S r x (fun _ p _ => x p) :=
  ⟨⟨0,le_rfl,Eventually.of_forall fun _ _ _ =>
    ⟨differentiableOn_const _,fun _ _ => by simp⟩⟩,h,Or.inr fun _ _ _ => rfl⟩

theorem buffered.poly {u : I → P → ℕ → ℂ → ℂ} {C : ℝ} (h : buffered l δ S r x y)
    (hb : budget l δ N β) (hδ : Tendsto δ l (𝓝 0)) (hn : ∀ᶠ i in l, 0 ≤ δ i) (hC : 0 ≤ C)
    (hu : ∀ᶠ i in l, ∀ p ∈ S, ∀ k < N i, DifferentiableOn ℂ (u i p k) (ball 0 r) ∧
      ∀ z ∈ ball (0 : ℂ) r, ‖u i p k z‖ ≤ C * β i k) :
    approx l δ S 0 (fun i p => Majorant.poly (N i) (fun k => u i p k (x p)))
      (fun i p t => Majorant.poly (N i) (fun k => u i p k (y i p t)) t) := by
  refine ⟨polynomial hb hC ?_,?_⟩
  · filter_upwards [hu] with i hi
    exact fun p hp k hk => (hi p hp k hk).2 _ (h.2.1 p hp)
  simp only [Pi.zero_apply,sub_zero]
  rcases h.2.2 with ⟨R,hR,hx⟩|he
  · have hs : ∀ p ∈ S, ball (x p) (r-R) ⊆ ball 0 r := by
      intro p hp z hz
      have hh := dist_triangle z (x p) 0
      rw [dist_zero_right,dist_zero_right] at hh
      exact mem_ball_zero_iff.mpr (by linarith [mem_ball.mp hz,hx p hp])
    apply move_poly hb hδ hn hC (sub_pos.mpr hR) h.1 (u := u)
    filter_upwards [hu] with i hi
    exact fun p hp k hk => ⟨(hi p hp k hk).1.mono (hs p hp),
      fun z hz => (hi p hp k hk).2 _ (hs p hp hz)⟩
  apply (small.zero l δ S 2 (E := ℂ)).congr
  exact Eventually.of_forall fun i p hp t => by simp [he]

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Majorant
