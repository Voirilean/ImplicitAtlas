import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Analysis.NormedSpace.HahnBanach.Extension

/-!
# Helper lemmas for Banach submersion embeddings

Provides:
1. `exists_linearIndependent_of_not_finiteDimensional`: extracts `d` linearly independent vectors
   from any infinite-dimensional real submodule.
2. `exists_preimage_norm_le_of_surjective`: Banach open-mapping preimage bound for a surjective
   continuous linear map between Banach spaces.
3. `exists_continuousOn_approx_lift`: finite-partition-of-unity continuous approximate right
   inverse on a compact subset of `ℝ^d`.
-/

noncomputable section

open scoped Topology
open Set Filter

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Fred

lemma exists_linearIndependent_of_not_finiteDimensional
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    {K : Submodule ℝ E} (hinf : ¬ FiniteDimensional ℝ K) :
    ∀ d : ℕ, ∃ v : Fin d → K, LinearIndependent ℝ v
  | 0 => ⟨Fin.elim0, linearIndependent_empty_type⟩
  | d + 1 => by
    obtain ⟨v, hv⟩ := exists_linearIndependent_of_not_finiteDimensional hinf d
    let S : Submodule ℝ K := Submodule.span ℝ (Set.range v)
    have hS_fin : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (Set.finite_range v)
    have hS_ne_top : S ≠ ⊤ := by
      intro htop
      apply hinf
      have e : K ≃ₗ[ℝ] S := (Submodule.topEquiv.symm).trans (LinearEquiv.ofEq ⊤ S htop.symm)
      exact Module.Finite.equiv e.symm
    have hne : ∃ w : K, w ∉ S := by
      by_contra hall
      push_neg at hall
      exact hS_ne_top (Submodule.eq_top_iff'.mpr hall)
    obtain ⟨w, hw⟩ := hne
    exact ⟨Fin.cons w v, linearIndependent_fin_cons.mpr ⟨hv, hw⟩⟩

lemma exists_preimage_norm_le_of_surjective
    {E' H : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (L' : E' →L[ℝ] H) (hsurj : Function.Surjective L') :
    ∃ C : ℝ, 0 < C ∧ ∀ y : H, ∃ x : E', L' x = y ∧ ‖x‖ ≤ C * ‖y‖ := by
  have hopen : IsOpen (L' '' Metric.ball (0 : E') 1) :=
    L'.isOpenMap hsurj _ Metric.isOpen_ball
  have h0mem : (0 : H) ∈ L' '' Metric.ball (0 : E') 1 :=
    ⟨0, Metric.mem_ball_self zero_lt_one, map_zero L'⟩
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.mp hopen 0 h0mem
  refine ⟨2 / r₀, by positivity, fun y => ?_⟩
  by_cases hy : y = 0
  · subst hy
    exact ⟨0, map_zero L', by simp⟩
  · have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    let t : ℝ := (r₀ / 2) / ‖y‖
    have htpos : 0 < t := by positivity
    have hty : t • y ∈ Metric.ball (0 : H) r₀ := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg htpos.le]
      have : t * ‖y‖ = r₀ / 2 := by
        dsimp [t]
        field_simp [hypos.ne']
        ring
      rw [this]
      exact half_lt_self hr₀
    obtain ⟨x₀, hx₀_ball, hx₀_eq⟩ := hball hty
    refine ⟨t⁻¹ • x₀, ?_, ?_⟩
    · rw [map_smul, hx₀_eq, inv_smul_smul₀ htpos.ne']
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr htpos.le)]
      have hx₀_lt : ‖x₀‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx₀_ball
      have htinv : t⁻¹ = (2 / r₀) * ‖y‖ := by
        dsimp [t]
        field_simp [hr₀.ne', hypos.ne']
      rw [htinv]
      nlinarith [norm_nonneg y, mul_nonneg (by positivity : (0 : ℝ) ≤ 2 / r₀) (norm_nonneg y)]

lemma exists_continuousOn_approx_lift
    {d : ℕ} {E' H : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (L' : E' →L[ℝ] H) {C : ℝ} (hC : 0 < C)
    (hopen : ∀ y : H, ∃ x : E', L' x = y ∧ ‖x‖ ≤ C * ‖y‖)
    {X : Set (Fin d → ℝ)} (hX : IsCompact X)
    {g : (Fin d → ℝ) → H} (hg : ContinuousOn g X)
    {ρ : ℝ} (hρ : 0 < ρ) (hg_bound : ∀ v ∈ X, ‖g v‖ ≤ ρ) :
    ∃ h : (Fin d → ℝ) → E',
      ContinuousOn h X ∧
      (∀ v ∈ X, ‖h v‖ ≤ C * ρ) ∧
      (∀ v ∈ X, ‖L' (h v) - g v‖ ≤ ρ / 8) := by
  classical
  have hloc : ∀ a ∈ X, ∃ (ε : ℝ) (x : E'),
      0 < ε ∧ L' x = g a ∧ ‖x‖ ≤ C * ρ ∧
      ∀ v ∈ X, dist v a < ε → ‖g v - g a‖ < ρ / 8 := by
    intro a ha
    obtain ⟨x, hxL, hxnorm⟩ := hopen (g a)
    have hcont : ContinuousWithinAt g X a := hg a ha
    rw [Metric.continuousWithinAt_iff] at hcont
    obtain ⟨ε, hε, hdist⟩ := hcont (ρ / 8) (by positivity)
    refine ⟨ε, x, hε, hxL, ?_, fun v hv hlt => by simpa [dist_eq_norm] using hdist hv hlt⟩
    exact hxnorm.trans (mul_le_mul_of_nonneg_left (hg_bound a ha) hC.le)
  let ε : (Fin d → ℝ) → ℝ := fun a =>
    if ha : a ∈ X then (hloc a ha).choose else 1
  let x : (Fin d → ℝ) → E' := fun a =>
    if ha : a ∈ X then (hloc a ha).choose_spec.choose else 0
  have hε_pos : ∀ a ∈ X, 0 < ε a := fun a ha => by
    simp only [ε, dif_pos ha]
    exact (hloc a ha).choose_spec.choose_spec.1
  have hxL : ∀ a ∈ X, L' (x a) = g a := fun a ha => by
    simp only [x, dif_pos ha]
    exact (hloc a ha).choose_spec.choose_spec.2.1
  have hx_norm : ∀ a ∈ X, ‖x a‖ ≤ C * ρ := fun a ha => by
    simp only [x, dif_pos ha]
    exact (hloc a ha).choose_spec.choose_spec.2.2.1
  have hball_close : ∀ a ∈ X, ∀ v ∈ X, dist v a < ε a → ‖g v - g a‖ < ρ / 8 := fun a ha => by
    simp only [ε, dif_pos ha]
    exact (hloc a ha).choose_spec.choose_spec.2.2.2
  obtain ⟨s, hsX, hcover⟩ := hX.elim_nhds_subcover (fun a => Metric.ball a (ε a)) (fun a ha =>
    Metric.ball_mem_nhds a (hε_pos a ha))
  let φ : (Fin d → ℝ) → (Fin d → ℝ) → ℝ := fun a v => max 0 (ε a - dist v a)
  let Φ : (Fin d → ℝ) → ℝ := fun v => ∑ a ∈ s, φ a v
  have hφ_cont : ∀ a, Continuous (φ a) := fun a =>
    continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))
  have hφ_nonneg : ∀ a v, 0 ≤ φ a v := fun a v => le_max_left 0 _
  have hΦ_cont : Continuous Φ := continuous_finset_sum s (fun a _ => hφ_cont a)
  have hΦ_pos : ∀ v ∈ X, 0 < Φ v := by
    intro v hv
    have hmem : v ∈ ⋃ a ∈ s, Metric.ball a (ε a) := hcover hv
    simp only [Set.mem_iUnion, Metric.mem_ball] at hmem
    obtain ⟨a₀, ha₀s, hlt⟩ := hmem
    have hpos : 0 < φ a₀ v := lt_max_of_lt_right (sub_pos.mpr hlt)
    exact Finset.sum_pos' (fun a _ => hφ_nonneg a v) ⟨a₀, ha₀s, hpos⟩
  let w : (Fin d → ℝ) → (Fin d → ℝ) → ℝ := fun a v => φ a v / Φ v
  have hw_nonneg : ∀ a, ∀ v ∈ X, 0 ≤ w a v := fun a v hv =>
    div_nonneg (hφ_nonneg a v) (hΦ_pos v hv).le
  have hw_sum : ∀ v ∈ X, ∑ a ∈ s, w a v = 1 := by
    intro v hv
    dsimp [w]
    rw [← Finset.sum_div]
    exact div_self (hΦ_pos v hv).ne'
  let h : (Fin d → ℝ) → E' := fun v => ∑ a ∈ s, w a v • x a
  refine ⟨h, ?_, ?_, ?_⟩
  · refine continuousOn_finset_sum s fun a _ => ?_
    exact ((hφ_cont a).continuousOn.div hΦ_cont.continuousOn (fun v hv => (hΦ_pos v hv).ne')).smul
      continuousOn_const
  · intro v hv
    calc ‖h v‖ ≤ ∑ a ∈ s, ‖w a v • x a‖ := norm_sum_le s _
      _ = ∑ a ∈ s, w a v * ‖x a‖ := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [norm_smul, Real.norm_of_nonneg (hw_nonneg a v hv)]
      _ ≤ ∑ a ∈ s, w a v * (C * ρ) :=
        Finset.sum_le_sum fun a ha =>
          mul_le_mul_of_nonneg_left (hx_norm a (hsX a ha)) (hw_nonneg a v hv)
      _ = (∑ a ∈ s, w a v) * (C * ρ) := (Finset.sum_mul _ _ _).symm
      _ = C * ρ := by rw [hw_sum v hv, one_mul]
  · intro v hv
    have hdiff : L' (h v) - g v = ∑ a ∈ s, w a v • (g a - g v) := by
      have h1 : L' (h v) = ∑ a ∈ s, w a v • g a := by
        dsimp [h]
        rw [map_sum]
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [map_smul, hxL a (hsX a ha)]
      have h2 : ∑ a ∈ s, w a v • g v = g v := by
        rw [← Finset.sum_smul, hw_sum v hv, one_smul]
      calc L' (h v) - g v
          = (∑ a ∈ s, w a v • g a) - (∑ a ∈ s, w a v • g v) := by rw [h1, h2]
        _ = ∑ a ∈ s, (w a v • g a - w a v • g v) := Finset.sum_sub_distrib.symm
        _ = ∑ a ∈ s, w a v • (g a - g v) :=
            Finset.sum_congr rfl fun a _ => (smul_sub (w a v) (g a) (g v)).symm
    rw [hdiff]
    calc ‖∑ a ∈ s, w a v • (g a - g v)‖
        ≤ ∑ a ∈ s, ‖w a v • (g a - g v)‖ := norm_sum_le s _
      _ ≤ ∑ a ∈ s, w a v * (ρ / 8) := by
        refine Finset.sum_le_sum fun a ha => ?_
        rw [norm_smul, Real.norm_of_nonneg (hw_nonneg a v hv)]
        by_cases hφ0 : φ a v = 0
        · simp [w, hφ0]
        · have hφpos : 0 < φ a v := lt_of_le_of_ne (hφ_nonneg a v) (Ne.symm hφ0)
          have hlt : dist v a < ε a := by
            have : 0 < ε a - dist v a := by
              by_contra hle
              push_neg at hle
              have : φ a v = 0 := max_eq_left hle
              exact hφ0 this
            linarith
          have hga : ‖g a - g v‖ ≤ ρ / 8 := by
            rw [norm_sub_rev]
            exact (hball_close a (hsX a ha) v hv hlt).le
          exact mul_le_mul_of_nonneg_left hga (hw_nonneg a v hv)
      _ = (∑ a ∈ s, w a v) * (ρ / 8) := (Finset.sum_mul _ _ _).symm
      _ = ρ / 8 := by rw [hw_sum v hv, one_mul]

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Fred
end
