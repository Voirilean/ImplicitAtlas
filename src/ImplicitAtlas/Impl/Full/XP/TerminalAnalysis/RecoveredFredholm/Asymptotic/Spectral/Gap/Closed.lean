import ImplicitAtlas.Specs.Full.EL.EndSpectrum

/-!
# Closed graph and coercivity of a self-adjoint orbit operator

Pardon, arXiv:1309.2370v6, Lemma C.1.6 and Proposition C.11.1 (p.188): the graph of a
self-adjoint orbit operator is closed, and injectivity together with compactness of bounded graph
sequences gives a positive lower bound.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral

open MeasureTheory ImplicitAtlas.Full.EL
open scoped RealInnerProductSpace Topology

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The graph of a self-adjoint orbit operator is closed in `L² × L²`. -/
theorem graph_closed (A : OrbitOperator V) (hs : OrbitSelfAdjoint A)
    (u : ℕ → ↥(orbitH1 V)) (y z : OrbitL2 V)
    (hy : Filter.Tendsto (fun n => (u n).val) Filter.atTop (𝓝 y))
    (hz : Filter.Tendsto (fun n => A (u n)) Filter.atTop (𝓝 z)) :
    ∃ v : ↥(orbitH1 V), v.val = y ∧ A v = z := by
  have key : ∀ v : ↥(orbitH1 V), orbitInner (A v) y = orbitInner v.val z := by
    intro v
    have h1 : Filter.Tendsto (fun n => orbitInner (A v) (u n).val) Filter.atTop
        (𝓝 (orbitInner (A v) y)) :=
      Filter.Tendsto.inner (𝕜 := ℝ) tendsto_const_nhds hy
    have h2 : Filter.Tendsto (fun n => orbitInner v.val (A (u n))) Filter.atTop
        (𝓝 (orbitInner v.val z)) :=
      Filter.Tendsto.inner (𝕜 := ℝ) tendsto_const_nhds hz
    have h3 : ∀ n, orbitInner (A v) (u n).val = orbitInner v.val (A (u n)) := fun n =>
      (hs.2 (u n).val (A (u n))).mpr ⟨(u n).2, rfl⟩ v
    simp only [h3] at h1
    exact tendsto_nhds_unique h1 h2
  obtain ⟨h, e⟩ := (hs.2 y z).mp key
  exact ⟨⟨y, h⟩, rfl, e⟩

theorem closedAndCoercive (A : OrbitOperator V) (hs : OrbitSelfAdjoint A)
    (hi : Function.Injective A)
    (hcompact : ∀ (u : ℕ → ↥(orbitH1 V)),
      (∃ B : ℝ, ∀ n, ‖(u n).val‖ + ‖A (u n)‖ ≤ B) →
      ∃ (y : OrbitL2 V) (φ : ℕ → ℕ), StrictMono φ ∧
        Filter.Tendsto (fun n => (u (φ n)).val) Filter.atTop (𝓝 y)) :
    (∀ (u : ℕ → ↥(orbitH1 V)) (y z : OrbitL2 V),
      Filter.Tendsto (fun n => (u n).val) Filter.atTop (𝓝 y) →
      Filter.Tendsto (fun n => A (u n)) Filter.atTop (𝓝 z) →
      ∃ v : ↥(orbitH1 V), v.val = y ∧ A v = z) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ u : ↥(orbitH1 V), c * ‖u.val‖ ≤ ‖A u‖ := by
  refine ⟨graph_closed A hs, ?_⟩
  by_contra h
  push_neg at h
  have hw : ∀ n : ℕ, ∃ w : ↥(orbitH1 V), ‖w.val‖ = 1 ∧ ‖A w‖ ≤ 1 / ((n : ℝ) + 1) := by
    intro n
    obtain ⟨u, hu⟩ := h (1 / ((n : ℝ) + 1)) (by positivity)
    have hu0 : 0 < ‖u.val‖ := by
      rcases (norm_nonneg u.val).lt_or_eq with h0 | h0
      · exact h0
      · rw [← h0, mul_zero] at hu
        exact absurd hu (not_lt.mpr (norm_nonneg _))
    refine ⟨‖u.val‖⁻¹ • u, ?_, ?_⟩
    · rw [Submodule.coe_smul, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hu0.ne']
    · rw [_root_.map_smul, norm_smul, norm_inv, norm_norm, inv_mul_eq_div, div_le_iff₀ hu0]
      exact hu.le
  choose w hw1 hw2 using hw
  obtain ⟨y, φ, hφ, hy⟩ := hcompact w ⟨2, fun n => by
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact le_add_of_nonneg_left (Nat.cast_nonneg n)
    rw [hw1 n]
    linarith [hw2 n]⟩
  have hz : Filter.Tendsto (fun n => A (w (φ n))) Filter.atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => hw2 (φ n))
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
  obtain ⟨v, hv, hAv⟩ := graph_closed A hs (fun n => w (φ n)) y 0 hy hz
  have hv0 : v = 0 := hi (by rw [hAv, map_zero])
  have hy1 : ‖y‖ = 1 := tendsto_nhds_unique hy.norm (by simp only [hw1]; exact tendsto_const_nhds)
  rw [← hv, hv0] at hy1
  simp at hy1

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral
