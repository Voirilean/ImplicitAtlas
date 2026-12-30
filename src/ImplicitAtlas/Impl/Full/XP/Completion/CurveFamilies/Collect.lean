import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoefficientRecovery

/-! Combining finitely many absolute majorants before applying the
linear solver. The budget is for the sum of all the orders at once. -/
noncomputable section
open Set Metric Filter
open scoped Topology
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality.Cousin
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Majorant
variable {I P : Type} {l : Filter I} {δ : I → ℝ} {N : I → ℕ}

def cost (l : Filter I) (δ : I → ℝ) (N : I → ℕ) (H : I → ℕ → ℝ → Prop) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in l, ∃ b : ℕ → ℝ,
    (∀ k, 0 ≤ b k) ∧ (∑ k ∈ Finset.range (N i + 1), b k ≤ C * δ i ^ 2) ∧
    ∀ k ≤ N i, ∀ B, b k ≤ B → H i k B

namespace cost
variable {H G : I → ℕ → ℝ → Prop}

theorem imp (h : cost l δ N H)
    (he : ∀ᶠ i in l, ∀ k ≤ N i, ∀ B, 0 ≤ B → H i k B → G i k B) : cost l δ N G := by
  obtain ⟨C,hC,hb⟩ := h
  refine ⟨C,hC,?_⟩
  filter_upwards [hb,he] with i hi h
  obtain ⟨b,hn,hs,hb'⟩ := hi
  exact ⟨b,hn,hs,fun k hk B hB => h k hk B ((hn k).trans hB) (hb' k hk B hB)⟩

theorem both (h : cost l δ N H) (h' : cost l δ N G) :
    cost l δ N (fun i k B => H i k B ∧ G i k B) := by
  obtain ⟨C,hC,hb⟩ := h
  obtain ⟨D,hD,hb'⟩ := h'
  refine ⟨C+D,add_nonneg hC hD,?_⟩
  filter_upwards [hb,hb'] with i hi hi'
  obtain ⟨b,hn,hs,hg⟩ := hi
  obtain ⟨c,hn',hs',hg'⟩ := hi'
  refine ⟨fun k => b k + c k,fun k => add_nonneg (hn k) (hn' k),?_,?_⟩
  · rw [Finset.sum_add_distrib,add_mul]
    exact add_le_add hs hs'
  intro k hk B hB
  exact ⟨hg k hk B ((le_add_of_nonneg_right (hn' k)).trans hB),
    hg' k hk B ((le_add_of_nonneg_left (hn k)).trans hB)⟩

theorem all {J : Type} [Fintype J] {K : J → I → ℕ → ℝ → Prop}
    (h : ∀ j, cost l δ N (K j)) :
    cost l δ N (fun i k B => ∀ j, K j i k B) := by
  classical
  have ht : ∀ s : Finset J, cost l δ N (fun i k B => ∀ j ∈ s, K j i k B) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨0,le_rfl,Eventually.of_forall fun _ =>
        ⟨0,fun _ => le_rfl,by simp,fun _ _ _ _ j hj => absurd hj (Finset.not_mem_empty _)⟩⟩
    | @insert j s _ ih =>
      apply ((h j).both ih).imp
      refine Eventually.of_forall fun i k _ B _ h a ha => ?_
      rcases Finset.mem_insert.mp ha with rfl|h'
      · exact h.1
      exact h.2 a h'
  simpa using ht Finset.univ

theorem of_error {S : Set P} {f : I → P → ℂ → ℂ} {g : I → ℕ → P → ℂ} {L : ℝ}
    (h : small l δ 2 S f) (hL : 0 ≤ L)
    (he : ∀ᶠ i in l, ∀ p ∈ S, ∀ k ≤ N i, ‖g i k p‖ ≤ L * ‖cf (k+1) (f i p)‖) :
    cost l δ N (fun i k B => ∀ p ∈ S, ‖g i k p‖ ≤ B) := by
  obtain ⟨C,hC,hb⟩ := h
  refine ⟨L*C,mul_nonneg hL hC,?_⟩
  filter_upwards [hb,he] with i hi he'
  obtain ⟨_,β,hβ,hs,hm⟩ := hi
  refine ⟨fun k => L * β (k+1),fun k => mul_nonneg hL (hβ _),?_,?_⟩
  · rw [← Finset.mul_sum,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hL
    have h' := hs (N i + 1 + 1)
    rw [Finset.sum_range_succ'] at h'
    exact (le_add_of_nonneg_right (hβ 0)).trans h'
  intro k hk B hB p hp
  exact (he' p hp k hk).trans ((mul_le_mul_of_nonneg_left ((hm p hp).2 (k+1)) hL).trans hB)

end cost
end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Majorant
