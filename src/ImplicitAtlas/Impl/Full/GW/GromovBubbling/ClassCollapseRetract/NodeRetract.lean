import ImplicitAtlas.Specs.Full.DM.GromovBasis
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.Neck.Coordinates

/-! Explicit neighborhood retraction onto the central fibre near a nodal point in a `CurvePatch`. -/
noncomputable section
open scoped Manifold ContDiff Topology

namespace ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassCollapseRetract

open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.Neck

/-- One coordinate of the model node retraction: `((max 0 (‖x‖ - ‖y‖)) / ‖x‖) • x`. -/
def nodeCoord (x y : ℂ) : ℂ :=
  (max 0 (‖x‖ - ‖y‖) / ‖x‖ : ℝ) • x

lemma norm_nodeCoord (x y : ℂ) : ‖nodeCoord x y‖ = max 0 (‖x‖ - ‖y‖) := by
  unfold nodeCoord
  rw [norm_smul, Real.norm_of_nonneg (div_nonneg (le_max_left _ _) (norm_nonneg _))]
  by_cases hx : x = 0
  · subst hx; simp
  · exact div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hx)

lemma norm_nodeCoord_le (x y : ℂ) : ‖nodeCoord x y‖ ≤ ‖x‖ := by
  rw [norm_nodeCoord]
  exact max_le (norm_nonneg x) (sub_le_self _ (norm_nonneg y))

lemma nodeCoord_mul_swap (x y : ℂ) : nodeCoord x y * nodeCoord y x = 0 := by
  by_cases h : ‖x‖ ≤ ‖y‖
  · have h0 : max 0 (‖x‖ - ‖y‖) = 0 := max_eq_left (sub_nonpos.mpr h)
    simp only [nodeCoord, h0, zero_div, zero_smul, zero_mul]
  · have h0 : max 0 (‖y‖ - ‖x‖) = 0 := max_eq_left (sub_nonpos.mpr (le_of_not_ge h))
    simp only [nodeCoord, h0, zero_div, zero_smul, mul_zero]

lemma nodeCoord_zero_right (x : ℂ) : nodeCoord x 0 = x := by
  by_cases hx : x = 0
  · subst hx; simp [nodeCoord]
  · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    simp only [nodeCoord, norm_zero, sub_zero, max_eq_right hpos.le, div_self hpos.ne', one_smul]

lemma nodeCoord_zero_left (y : ℂ) : nodeCoord 0 y = 0 := by
  simp [nodeCoord]

lemma continuous_nodeCoord_comp {X : Type*} [TopologicalSpace X] {f g : X → ℂ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => nodeCoord (f x) (g x)) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  by_cases hfx : f x₀ = 0
  · rw [ContinuousAt, hfx, nodeCoord_zero_left, Metric.tendsto_nhds]
    intro ε hε
    have hf_ev : ∀ᶠ x in 𝓝 x₀, dist (f x) 0 < ε := by
      have := (Metric.tendsto_nhds.mp (hf.continuousAt (x := x₀))) ε hε
      simpa [hfx] using this
    refine hf_ev.mono fun x hx => ?_
    rw [dist_zero_right] at hx ⊢
    exact (norm_nodeCoord_le (f x) (g x)).trans_lt hx
  · have hcont : ContinuousAt
        (fun x => (max (0 : ℝ) (‖f x‖ - ‖g x‖) / ‖f x‖) • f x) x₀ := by
      refine ContinuousAt.smul ?_ hf.continuousAt
      refine ContinuousAt.div ?_ (continuous_norm.continuousAt.comp hf.continuousAt)
        (norm_ne_zero_iff.mpr hfx)
      exact continuousAt_const.max
        ((continuous_norm.continuousAt.comp hf.continuousAt).sub
          (continuous_norm.continuousAt.comp hg.continuousAt))
    exact hcont

/-- Model retraction on `ℂ × ℂ × (Fin n → ℂ)` onto `{ (x, y, 0) | x * y = 0 }`. -/
def nodeModelRetract {n : ℕ} (v : ℂ × ℂ × (Fin n → ℂ)) : ℂ × ℂ × (Fin n → ℂ) :=
  (nodeCoord v.1 v.2.1, nodeCoord v.2.1 v.1, 0)

lemma continuous_nodeModelRetract {n : ℕ} : Continuous (@nodeModelRetract n) := by
  have hf1 : Continuous (fun v : ℂ × ℂ × (Fin n → ℂ) => v.1) := continuous_fst
  have hf2 : Continuous (fun v : ℂ × ℂ × (Fin n → ℂ) => v.2.1) :=
    continuous_fst.comp continuous_snd
  exact (continuous_nodeCoord_comp hf1 hf2).prod_mk
    ((continuous_nodeCoord_comp hf2 hf1).prod_mk continuous_const)

/-- Near any nodal point `c ∈ F_{b₀} \ NodalSmooth P` and any open neighborhood `G` of `c`,
there exists an open neighborhood `D ⊆ G` of `c` and a continuous retraction `r : D → F_{b₀}`
mapping `D` into `D ∩ F_{b₀}` and fixing `D ∩ F_{b₀}` pointwise. -/
theorem exists_node_retract {g m : ℕ} (P : DM.CurvePatch g m) (b₀ : P.B) (c : P.T)
    (hcF : P.F.proj c = b₀) (hc_ns : c ∉ NodalSmooth P) (G : Set P.T) (hG : IsOpen G) (hcG : c ∈ G) :
    ∃ (D : Set P.T) (r : P.T → P.T),
      IsOpen D ∧ c ∈ D ∧ D ⊆ G ∧
      ContinuousOn r D ∧
      (∀ y ∈ D, r y ∈ D ∧ P.F.proj (r y) = b₀) ∧
      (∀ y ∈ D, P.F.proj y = b₀ → r y = y) := by
  obtain ⟨n, a, b, hca, hac, hab, -, -, -, -, hid⟩ := P.geom.nodes c hc_ns
  have hb0_src : b₀ ∈ b.source := hcF ▸ hab hca
  have hb0_eq : b b₀ = (0, 0) := by
    rw [← hcF, hid c hca, hac]
    simp
  set U0 : Set (ℂ × ℂ × (Fin n → ℂ)) := a.target ∩ a.symm ⁻¹' G
  have hU0_open : IsOpen U0 := a.continuousOn_symm.isOpen_inter_preimage a.open_target hG
  have h0_mem : (0 : ℂ × ℂ × (Fin n → ℂ)) ∈ U0 := by
    refine ⟨hac ▸ a.map_source hca, ?_⟩
    show a.symm 0 ∈ G
    rw [← hac, a.left_inv hca]
    exact hcG
  obtain ⟨r0, hr0, hball⟩ := Metric.isOpen_iff.1 hU0_open 0 h0_mem
  set B_pol : Set (ℂ × ℂ × (Fin n → ℂ)) :=
    Metric.ball (0 : ℂ) r0 ×ˢ (Metric.ball (0 : ℂ) r0 ×ˢ Metric.ball (0 : Fin n → ℂ) r0)
  have hB_pol_open : IsOpen B_pol :=
    Metric.isOpen_ball.prod (Metric.isOpen_ball.prod Metric.isOpen_ball)
  have hB_pol_sub : B_pol ⊆ U0 := by
    intro v hv
    apply hball
    rw [Metric.mem_ball, dist_zero_right]
    rcases hv with ⟨h1, h2, h3⟩
    rw [Metric.mem_ball, dist_zero_right] at h1 h2 h3
    rw [Prod.norm_def, Prod.norm_def]
    exact max_lt h1 (max_lt h2 h3)
  have h0_pol : (0 : ℂ × ℂ × (Fin n → ℂ)) ∈ B_pol :=
    ⟨Metric.mem_ball_self hr0, Metric.mem_ball_self hr0, Metric.mem_ball_self hr0⟩
  have hret_pol : ∀ v ∈ B_pol, nodeModelRetract v ∈ B_pol := by
    intro v ⟨h1, h2, _⟩
    rw [Metric.mem_ball, dist_zero_right] at h1 h2
    refine ⟨?_, ?_, Metric.mem_ball_self hr0⟩
    · rw [Metric.mem_ball, dist_zero_right]
      exact (norm_nodeCoord_le v.1 v.2.1).trans_lt h1
    · rw [Metric.mem_ball, dist_zero_right]
      exact (norm_nodeCoord_le v.2.1 v.1).trans_lt h2
  set D : Set P.T := a.source ∩ a ⁻¹' B_pol
  have hD_open : IsOpen D := a.continuousOn.isOpen_inter_preimage a.open_source hB_pol_open
  have hcD : c ∈ D := ⟨hca, by show a c ∈ B_pol; rw [hac]; exact h0_pol⟩
  have hDG : D ⊆ G := by
    intro y hy
    have hmem : a y ∈ U0 := hB_pol_sub hy.2
    have := hmem.2
    rwa [Set.mem_preimage, a.left_inv hy.1] at this
  set r : P.T → P.T := fun y => a.symm (nodeModelRetract (a y))
  have hr_cont : ContinuousOn r D := by
    have h1 : ContinuousOn (nodeModelRetract ∘ a) D :=
      continuous_nodeModelRetract.comp_continuousOn (a.continuousOn.mono (fun _ h => h.1))
    have h2 : Set.MapsTo (nodeModelRetract ∘ a) D a.target := fun y hy =>
      (hB_pol_sub (hret_pol (a y) hy.2)).1
    exact a.continuousOn_symm.comp h1 h2
  refine ⟨D, r, hD_open, hcD, hDG, hr_cont, ?_, ?_⟩
  · intro y hy
    have hv : nodeModelRetract (a y) ∈ B_pol := hret_pol (a y) hy.2
    have hvt : nodeModelRetract (a y) ∈ a.target := (hB_pol_sub hv).1
    have hry_src : r y ∈ a.source := a.map_target hvt
    have hry_a : a (r y) = nodeModelRetract (a y) := a.right_inv hvt
    refine ⟨⟨hry_src, by show a (r y) ∈ B_pol; rw [hry_a]; exact hv⟩, ?_⟩
    have hb_eq : b (P.F.proj (r y)) = b b₀ := by
      rw [hid (r y) hry_src, hry_a, hb0_eq]
      exact Prod.ext (nodeCoord_mul_swap _ _) rfl
    exact b.injOn (hab hry_src) hb0_src hb_eq
  · intro y hy hyb
    have hprod : (a y).1 * (a y).2.1 = 0 ∧ (a y).2.2 = 0 := by
      have h1 := hid y hy.1
      rw [hyb, hb0_eq] at h1
      exact ⟨(congrArg Prod.fst h1).symm, (congrArg Prod.snd h1).symm⟩
    have hfix : nodeModelRetract (a y) = a y := by
      rcases mul_eq_zero.mp hprod.1 with h1 | h2
      · ext
        · simp [nodeModelRetract, h1, nodeCoord_zero_left]
        · simp [nodeModelRetract, h1, nodeCoord_zero_right]
        · simp [nodeModelRetract, hprod.2]
      · ext
        · simp [nodeModelRetract, h2, nodeCoord_zero_right]
        · simp [nodeModelRetract, h2, nodeCoord_zero_left]
        · simp [nodeModelRetract, hprod.2]
    simp only [r, hfix, a.left_inv hy.1]

end ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassCollapseRetract
end
