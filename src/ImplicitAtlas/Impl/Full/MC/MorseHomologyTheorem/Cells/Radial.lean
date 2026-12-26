import ImplicitAtlas.Impl.Full.MC.MorseHomologyTheorem.Cells.Split

/-!
# Star shaped superlevel sets

A function with a nondegenerate maximum is strictly decreasing along short rays, and a
superlevel set close to the maximum is the radial image of a simplex.
-/

open Filter Topology Set Metric
open ImplicitAtlas.Full.GA.Impl.ReliefStalk

noncomputable section

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1600000

namespace ImplicitAtlas.Impl.Full.MC.MorseHomologyTheorem.Cells

theorem ray_anti {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (g : E → ℝ) (U : Set E) (hU : IsOpen U) (h0U : (0:E) ∈ U) (hg : ContDiffOn ℝ 2 g U)
    (h1 : fderiv ℝ g 0 = 0) (h2 : ∀ θ : E, θ ≠ 0 → fderiv ℝ (fderiv ℝ g) 0 θ θ < 0) :
    ∃ ρ > 0, closedBall (0:E) ρ ⊆ U ∧
      ∀ θ : E, ‖θ‖ = 1 → StrictAntiOn (fun t : ℝ => g (t • θ)) (Icc 0 ρ) := by
  have hd1 : ContDiffOn ℝ 1 (fderiv ℝ g) U := hg.fderiv_of_isOpen hU (by norm_num)
  have hd2 : ContinuousOn (fderiv ℝ (fderiv ℝ g)) U :=
    hd1.continuousOn_fderiv_of_isOpen hU le_rfl
  have hneg : ∀ᶠ a in 𝓝 (0:E), ∀ θ ∈ sphere (0:E) 1, fderiv ℝ (fderiv ℝ g) a θ θ < 0 := by
    refine (isCompact_sphere (0:E) 1).eventually_forall_of_forall_eventually fun θ hθ => ?_
    have hc : ContinuousAt (fun z : E × E => fderiv ℝ (fderiv ℝ g) z.1 z.2 z.2) (0, θ) := by
      have ha : ContinuousAt (fun z : E × E => fderiv ℝ (fderiv ℝ g) z.1) (0, θ) :=
        ContinuousAt.comp (g := fderiv ℝ (fderiv ℝ g))
          (hd2.continuousAt (hU.mem_nhds h0U)) continuousAt_fst
      have hap : Continuous fun q : (E →L[ℝ] E →L[ℝ] ℝ) × E => q.1 q.2 q.2 :=
        (continuous_fst.clm_apply continuous_snd).clm_apply continuous_snd
      exact hap.continuousAt.comp (ha.prod continuousAt_snd)
    have h0 : θ ≠ 0 := by
      rintro rfl
      rw [mem_sphere_zero_iff_norm, norm_zero] at hθ
      exact zero_ne_one hθ
    have := hc.eventually (eventually_lt_nhds (h2 θ h0))
    exact this
  obtain ⟨ρ, hρ, hball⟩ := nhds_basis_closedBall.mem_iff.mp
    (Filter.inter_mem (hU.mem_nhds h0U) hneg)
  refine ⟨ρ, hρ, fun a ha => (hball ha).1, fun θ hθ => ?_⟩
  have hmem : ∀ s ∈ Icc (0:ℝ) ρ, s • θ ∈ closedBall (0:E) ρ := by
    intro s hs
    rw [mem_closedBall_zero_iff, norm_smul, hθ, mul_one, Real.norm_eq_abs, abs_of_nonneg hs.1]
    exact hs.2
  have hsm : ∀ s : ℝ, HasDerivAt (fun t : ℝ => t • θ) θ s := fun s => by
    simpa using (hasDerivAt_id s).smul_const θ
  have hφ : ∀ s ∈ Icc (0:ℝ) ρ, HasDerivAt (fun t : ℝ => fderiv ℝ g (t • θ) θ)
      (fderiv ℝ (fderiv ℝ g) (s • θ) θ θ) s := by
    intro s hs
    have hsU := (hball (hmem s hs)).1
    have hD : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) (s • θ)) (s • θ) :=
      ((hd1.differentiableOn le_rfl).differentiableAt (hU.mem_nhds hsU)).hasFDerivAt
    have h3 := (hD.comp_hasDerivAt s (hsm s)).clm_apply (hasDerivAt_const s θ)
    simpa using h3
  have hgd : ∀ s ∈ Icc (0:ℝ) ρ, HasDerivAt (fun t : ℝ => g (t • θ))
      (fderiv ℝ g (s • θ) θ) s := by
    intro s hs
    have hsU := (hball (hmem s hs)).1
    have hD : HasFDerivAt g (fderiv ℝ g (s • θ)) (s • θ) :=
      ((hg.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hsU)).hasFDerivAt
    exact hD.comp_hasDerivAt s (hsm s)
  have hanti : StrictAntiOn (fun t : ℝ => fderiv ℝ g (t • θ) θ) (Icc 0 ρ) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 ρ)
      (fun s hs => (hφ s hs).continuousAt.continuousWithinAt) fun s hs => ?_
    have hs' : s ∈ Icc (0:ℝ) ρ := interior_subset hs
    rw [(hφ s hs').deriv]
    exact (hball (hmem s hs')).2 θ (mem_sphere_zero_iff_norm.mpr hθ)
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 ρ)
    (fun s hs => (hgd s hs).continuousAt.continuousWithinAt) fun s hs => ?_
  have hs' : s ∈ Icc (0:ℝ) ρ := interior_subset hs
  rw [interior_Icc] at hs
  rw [(hgd s hs').deriv]
  have := hanti (left_mem_Icc.mpr hρ.le) hs' hs.1
  simpa only [zero_smul, h1, ContinuousLinearMap.zero_apply] using this

section Radius

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The data of a superlevel set which is met exactly once by every ray. -/
structure Star (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  g : E → ℝ
  ρ : ℝ
  c : ℝ
  ρ_pos : 0 < ρ
  cont : ContinuousOn g (closedBall 0 ρ)
  anti : ∀ θ : E, ‖θ‖ = 1 → StrictAntiOn (fun t : ℝ => g (t • θ)) (Icc 0 ρ)
  lt_sphere : ∀ a : E, ‖a‖ = ρ → g a < c
  lt_zero : c < g 0

variable (S : Star E)

/-- The radius at which the ray through `x` leaves the superlevel set. -/
def Star.radius (x : E) : ℝ := sSup {t | t ∈ Icc (0:ℝ) S.ρ ∧ S.c ≤ S.g (t • (‖x‖⁻¹ • x))}

omit [FiniteDimensional ℝ E] in
theorem norm_unit {x : E} (hx : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

omit [FiniteDimensional ℝ E] in
theorem Star.radius_set (x : E) :
    (0:ℝ) ∈ {t | t ∈ Icc (0:ℝ) S.ρ ∧ S.c ≤ S.g (t • (‖x‖⁻¹ • x))} := by
  refine ⟨left_mem_Icc.mpr S.ρ_pos.le, ?_⟩
  rw [zero_smul]
  exact S.lt_zero.le

omit [FiniteDimensional ℝ E] in
theorem Star.radius_nonneg (x : E) : 0 ≤ S.radius x :=
  le_csSup ⟨S.ρ, fun _ ht => ht.1.2⟩ (S.radius_set x)

omit [FiniteDimensional ℝ E] in
theorem Star.radius_le (x : E) : S.radius x ≤ S.ρ :=
  csSup_le ⟨0, S.radius_set x⟩ fun _ ht => ht.1.2

omit [FiniteDimensional ℝ E] in
theorem Star.ray_cont {u : E} (hu : ‖u‖ = 1) :
    ContinuousOn (fun t : ℝ => S.g (t • u)) (Icc 0 S.ρ) := by
  refine S.cont.comp (continuous_id.smul continuous_const).continuousOn fun t ht => ?_
  rw [mem_closedBall_zero_iff, norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_nonneg ht.1]
  exact ht.2

omit [FiniteDimensional ℝ E] in
theorem Star.radius_spec {x : E} (hx : x ≠ 0) :
    0 < S.radius x ∧ S.radius x < S.ρ ∧ S.g (S.radius x • (‖x‖⁻¹ • x)) = S.c := by
  have hu := norm_unit hx
  set u := ‖x‖⁻¹ • x with hudef
  set T := {t | t ∈ Icc (0:ℝ) S.ρ ∧ S.c ≤ S.g (t • u)} with hT
  have hcl : IsClosed T :=
    (S.ray_cont hu).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hbd : BddAbove T := ⟨S.ρ, fun _ ht => ht.1.2⟩
  have hR : S.radius x = sSup T := rfl
  have hmem : sSup T ∈ T := hcl.csSup_mem ⟨0, S.radius_set x⟩ hbd
  rw [← hR] at hmem
  have hend : S.g (S.ρ • u) < S.c := S.lt_sphere _ (by
    rw [norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_pos S.ρ_pos])
  have hlt : S.radius x < S.ρ := by
    refine lt_of_le_of_ne hmem.1.2 fun h => ?_
    rw [h] at hmem
    exact absurd hmem.2 (not_le.mpr hend)
  have heq : S.g (S.radius x • u) = S.c := by
    refine le_antisymm ?_ hmem.2
    have hsub : Icc (S.radius x) S.ρ ⊆ Icc 0 S.ρ := Icc_subset_Icc hmem.1.1 le_rfl
    obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc' hlt.le ((S.ray_cont hu).mono hsub)
      (show S.c ∈ Icc (S.g (S.ρ • u)) (S.g (S.radius x • u)) from ⟨hend.le, hmem.2⟩)
    have htT : t ∈ T := ⟨hsub ht, le_of_eq hgt.symm⟩
    have h1 : t = S.radius x := le_antisymm (hR ▸ le_csSup hbd htT) ht.1
    rw [← h1]
    exact le_of_eq hgt
  refine ⟨lt_of_le_of_ne hmem.1.1 fun h => ?_, hlt, heq⟩
  rw [← h, zero_smul] at heq
  exact absurd S.lt_zero (by rw [heq]; exact lt_irrefl _)

omit [FiniteDimensional ℝ E] in
theorem Star.le_radius_iff {x : E} (hx : x ≠ 0) {t : ℝ} (ht : t ∈ Icc (0:ℝ) S.ρ) :
    S.c ≤ S.g (t • (‖x‖⁻¹ • x)) ↔ t ≤ S.radius x := by
  obtain ⟨h0, h1, h2⟩ := S.radius_spec hx
  have hr : S.radius x ∈ Icc (0:ℝ) S.ρ := ⟨h0.le, h1.le⟩
  have := (S.anti _ (norm_unit hx)).le_iff_le hr ht
  simp only [h2] at this
  exact this

omit [FiniteDimensional ℝ E] in
theorem Star.radius_contAt {x : E} (hx : x ≠ 0) : ContinuousAt S.radius x := by
  obtain ⟨h0, h1, h2⟩ := S.radius_spec hx
  have hu := norm_unit hx
  have hcu : ContinuousAt (fun y : E => ‖y‖⁻¹ • y) x :=
    (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hx)).smul continuousAt_id
  have htend : ∀ t ∈ Icc (0:ℝ) S.ρ, Tendsto (fun y : E => S.g (t • (‖y‖⁻¹ • y))) (𝓝 x)
      (𝓝 (S.g (t • (‖x‖⁻¹ • x)))) := by
    intro t ht
    have hin : ∀ y : E, y ≠ 0 → t • (‖y‖⁻¹ • y) ∈ closedBall (0:E) S.ρ := by
      intro y hy
      rw [mem_closedBall_zero_iff, norm_smul, norm_unit hy, mul_one, Real.norm_eq_abs,
        abs_of_nonneg ht.1]
      exact ht.2
    refine (S.cont _ (hin x hx)).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hcu.const_smul t, ?_⟩)
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact hin y hy
  rw [ContinuousAt, tendsto_order]
  constructor
  · intro a ha
    set t := (max a 0 + S.radius x) / 2 with htdef
    have hmax : max a 0 < S.radius x := max_lt ha h0
    have ht1 : t < S.radius x := by rw [htdef]; linarith
    have ht2 : max a 0 < t := by rw [htdef]; linarith
    have ht : t ∈ Icc (0:ℝ) S.ρ :=
      ⟨(le_max_right a 0).trans ht2.le, (ht1.trans h1).le⟩
    have hg : S.c < S.g (t • (‖x‖⁻¹ • x)) := by
      have := S.anti _ hu ht ⟨h0.le, h1.le⟩ ht1
      simpa only [h2] using this
    filter_upwards [(htend t ht).eventually (eventually_gt_nhds hg),
      isOpen_ne.mem_nhds hx] with y hy hy0
    exact lt_of_lt_of_le ((le_max_left a 0).trans_lt ht2)
      ((S.le_radius_iff hy0 ht).mp hy.le)
  · intro b hb
    set t := (S.radius x + min b S.ρ) / 2 with htdef
    have hmin : S.radius x < min b S.ρ := lt_min hb h1
    have ht1 : S.radius x < t := by rw [htdef]; linarith
    have ht2 : t < min b S.ρ := by rw [htdef]; linarith
    have ht : t ∈ Icc (0:ℝ) S.ρ :=
      ⟨h0.le.trans ht1.le, ht2.le.trans (min_le_right _ _)⟩
    have hg : S.g (t • (‖x‖⁻¹ • x)) < S.c := by
      have := S.anti _ hu ⟨h0.le, h1.le⟩ ht ht1
      simpa only [h2] using this
    filter_upwards [(htend t ht).eventually (eventually_lt_nhds hg),
      isOpen_ne.mem_nhds hx] with y hy hy0
    refine lt_of_lt_of_le ?_ (ht2.le.trans (min_le_left _ _))
    by_contra h
    push_neg at h
    exact absurd ((S.le_radius_iff hy0 ht).mpr h) (not_le.mpr hy)

omit [FiniteDimensional ℝ E] in
theorem Star.radius_smul {x : E} {s : ℝ} (hs : 0 < s) : S.radius (s • x) = S.radius x := by
  have : ‖s • x‖⁻¹ • (s • x) = ‖x‖⁻¹ • x := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs, smul_smul, mul_inv, mul_comm s⁻¹,
      mul_assoc, inv_mul_cancel₀ hs.ne', mul_one]
  unfold Star.radius
  rw [this]

omit [FiniteDimensional ℝ E] in
/-- Radii are bounded away from zero. -/
theorem Star.radius_lower : ∃ r > 0, ∀ x : E, x ≠ 0 → r ≤ S.radius x := by
  have h0 : ContinuousWithinAt S.g (closedBall 0 S.ρ) 0 :=
    S.cont 0 (mem_closedBall_self S.ρ_pos.le)
  have := h0.tendsto.eventually (eventually_gt_nhds S.lt_zero)
  obtain ⟨δ, hδ, h⟩ := Metric.mem_nhdsWithin_iff.mp this
  refine ⟨min (δ/2) S.ρ, lt_min (half_pos hδ) S.ρ_pos, fun x hx => ?_⟩
  have ht : min (δ/2) S.ρ ∈ Icc (0:ℝ) S.ρ :=
    ⟨le_min (half_pos hδ).le S.ρ_pos.le, min_le_right _ _⟩
  refine (S.le_radius_iff hx ht).mp (le_of_lt ?_)
  have hn : ‖min (δ/2) S.ρ • (‖x‖⁻¹ • x)‖ = min (δ/2) S.ρ := by
    rw [norm_smul, norm_unit hx, mul_one, Real.norm_eq_abs, abs_of_nonneg ht.1]
  refine h ⟨?_, ?_⟩
  · rw [mem_ball_zero_iff, hn]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  · rw [mem_closedBall_zero_iff, hn]
    exact ht.2

variable {m : ℕ} (p : AffineBasis (Fin (m+1)) ℝ E) (h0 : ∀ i, 0 < p.coord i 0)
include h0

theorem gauge_lower : ∃ C > 0, ∀ x : E, ‖x‖ ≤ C * gauge p x := by
  obtain ⟨C, hC⟩ := (nonneg_compact p).isBounded.exists_norm_le
  refine ⟨max C 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun x => ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · rw [norm_zero, gauge_zero p h0, mul_zero]
  have hg := gauge_pos p h0 hx
  have h1 : gauge p ((gauge p x)⁻¹ • x) ≤ 1 := by
    rw [gauge_smul p h0 (inv_nonneg.mpr hg.le), inv_mul_cancel₀ hg.ne']
  have h2 := hC _ ((gauge_le_one_iff p h0).mp h1)
  rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hg, inv_mul_le_iff₀ hg] at h2
  rw [mul_comm]
  exact h2.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hg.le)

/-- The radial map from the simplex to the superlevel set. -/
def Star.fwd (x : E) : E := (gauge p x * S.radius x / ‖x‖) • x

def Star.bwd (y : E) : E := (‖y‖ / (S.radius y * gauge p y)) • y

theorem Star.norm_fwd (x : E) : ‖S.fwd p x‖ = gauge p x * S.radius x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [Star.fwd, smul_zero, norm_zero, gauge_zero p h0, zero_mul]
  rw [Star.fwd, norm_smul, Real.norm_eq_abs, abs_of_nonneg
    (div_nonneg (mul_nonneg (gauge_nonneg p h0 x) (S.radius_nonneg x)) (norm_nonneg x)),
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hx)]

theorem Star.fwd_eq {x : E} (hx : x ≠ 0) :
    S.fwd p x = (gauge p x * S.radius x) • (‖x‖⁻¹ • x) := by
  rw [Star.fwd, smul_smul, div_eq_mul_inv]

theorem Star.fwd_scale {x : E} (hx : x ≠ 0) :
    0 < gauge p x * S.radius x / ‖x‖ :=
  div_pos (mul_pos (gauge_pos p h0 hx) (S.radius_spec hx).1) (norm_pos_iff.mpr hx)

theorem Star.bwd_fwd (x : E) : S.bwd p (S.fwd p x) = x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp only [Star.fwd, Star.bwd, smul_zero]
  have hl := S.fwd_scale p h0 hx
  have hR : S.radius (S.fwd p x) = S.radius x := S.radius_smul hl
  have hg : gauge p (S.fwd p x) = (gauge p x * S.radius x / ‖x‖) * gauge p x :=
    gauge_smul p h0 hl.le x
  have hn := S.norm_fwd p h0 x
  unfold Star.bwd
  rw [hR, hg, hn]
  conv_lhs => arg 2; rw [Star.fwd]
  rw [smul_smul]
  have h1 := (gauge_pos p h0 hx).ne'
  have h2 := (S.radius_spec hx).1.ne'
  have h3 := norm_ne_zero_iff.mpr hx
  have : gauge p x * S.radius x / (S.radius x * (gauge p x * S.radius x / ‖x‖ * gauge p x)) *
      (gauge p x * S.radius x / ‖x‖) = 1 := by
    field_simp
    ring
  rw [this, one_smul]

theorem Star.bwd_scale {y : E} (hy : y ≠ 0) : 0 < ‖y‖ / (S.radius y * gauge p y) :=
  div_pos (norm_pos_iff.mpr hy) (mul_pos (S.radius_spec hy).1 (gauge_pos p h0 hy))

theorem Star.gauge_bwd {y : E} (hy : y ≠ 0) : gauge p (S.bwd p y) = ‖y‖ / S.radius y := by
  rw [Star.bwd, gauge_smul p h0 (S.bwd_scale p h0 hy).le]
  have h1 := (gauge_pos p h0 hy).ne'
  have h2 := (S.radius_spec hy).1.ne'
  field_simp
  ring

theorem Star.fwd_bwd (y : E) : S.fwd p (S.bwd p y) = y := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp only [Star.fwd, Star.bwd, smul_zero]
  have hl := S.bwd_scale p h0 hy
  have hR : S.radius (S.bwd p y) = S.radius y := S.radius_smul hl
  have hn : ‖S.bwd p y‖ = (‖y‖ / (S.radius y * gauge p y)) * ‖y‖ := by
    rw [Star.bwd, norm_smul, Real.norm_eq_abs, abs_of_pos hl]
  unfold Star.fwd
  rw [S.gauge_bwd p h0 hy, hR, hn]
  conv_lhs => arg 2; rw [Star.bwd]
  rw [smul_smul]
  have h1 := (gauge_pos p h0 hy).ne'
  have h2 := (S.radius_spec hy).1.ne'
  have h3 := norm_ne_zero_iff.mpr hy
  have : ‖y‖ / S.radius y * S.radius y / (‖y‖ / (S.radius y * gauge p y) * ‖y‖) *
      (‖y‖ / (S.radius y * gauge p y)) = 1 := by
    field_simp
    ring
  rw [this, one_smul]

theorem Star.fwd_cont : Continuous (S.fwd p) := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · have h1 : S.fwd p 0 = 0 := by rw [Star.fwd, smul_zero]
    rw [ContinuousAt, h1]
    refine squeeze_zero_norm (a := fun x => gauge p x * S.ρ) (fun x => ?_) ?_
    · rw [S.norm_fwd p h0]
      exact mul_le_mul_of_nonneg_left (S.radius_le x) (gauge_nonneg p h0 x)
    · have := ((gauge_cont p).mul (continuous_const (y := S.ρ))).tendsto (0:E)
      rwa [gauge_zero p h0, zero_mul] at this
  · exact (((gauge_cont p).continuousAt.mul (S.radius_contAt hx)).div
      continuous_norm.continuousAt (norm_ne_zero_iff.mpr hx)).smul continuousAt_id

theorem Star.bwd_cont : Continuous (S.bwd p) := by
  rw [continuous_iff_continuousAt]
  intro y
  rcases eq_or_ne y 0 with rfl | hy
  · have h1 : S.bwd p 0 = 0 := by rw [Star.bwd, smul_zero]
    rw [ContinuousAt, h1]
    obtain ⟨r, hr, hrad⟩ := S.radius_lower
    obtain ⟨C, hC, hg⟩ := gauge_lower p h0
    refine squeeze_zero_norm (a := fun y : E => ‖y‖ * (C / r)) (fun y => ?_) ?_
    · rcases eq_or_ne y 0 with rfl | hy
      · simp [Star.bwd]
      have hR := (S.radius_spec hy).1
      have hG := gauge_pos p h0 hy
      rw [Star.bwd, norm_smul, Real.norm_eq_abs, abs_of_pos (S.bwd_scale p h0 hy),
        div_mul_eq_mul_div, mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg y)
      rw [div_le_div_iff₀ (mul_pos hR hG) hr]
      calc ‖y‖ * r ≤ (C * gauge p y) * S.radius y :=
            mul_le_mul (hg y) (hrad y hy) hr.le (mul_nonneg hC.le hG.le)
        _ = C * (S.radius y * gauge p y) := by ring
    · have := ((continuous_norm (E := E)).mul (continuous_const (y := C / r))).tendsto (0:E)
      rwa [norm_zero, zero_mul] at this
  · refine (continuous_norm.continuousAt.div
      ((S.radius_contAt hy).mul (gauge_cont p).continuousAt) ?_).smul continuousAt_id
    exact mul_ne_zero (S.radius_spec hy).1.ne' (gauge_pos p h0 hy).ne'

/-- The radial homeomorphism. -/
def Star.homeo : E ≃ₜ E where
  toFun := S.fwd p
  invFun := S.bwd p
  left_inv := S.bwd_fwd p h0
  right_inv := S.fwd_bwd p h0
  continuous_toFun := S.fwd_cont p h0
  continuous_invFun := S.bwd_cont p h0

theorem Star.fwd_zero : S.fwd p 0 = 0 := by rw [Star.fwd, smul_zero]

theorem Star.norm_fwd_lt {x : E} (hx : gauge p x ≤ 1) : ‖S.fwd p x‖ < S.ρ := by
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [S.fwd_zero p h0, norm_zero]; exact S.ρ_pos
  rw [S.norm_fwd p h0]
  have hR := S.radius_spec hx0
  calc gauge p x * S.radius x ≤ 1 * S.radius x :=
        mul_le_mul_of_nonneg_right hx hR.1.le
    _ < S.ρ := by rw [one_mul]; exact hR.2.1

theorem Star.le_g_fwd {x : E} (hx : gauge p x ≤ 1) : S.c ≤ S.g (S.fwd p x) := by
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [S.fwd_zero p h0]; exact S.lt_zero.le
  have hR := S.radius_spec hx0
  have ht : gauge p x * S.radius x ∈ Icc (0:ℝ) S.ρ := by
    refine ⟨mul_nonneg (gauge_nonneg p h0 x) hR.1.le, ?_⟩
    calc gauge p x * S.radius x ≤ 1 * S.radius x :=
          mul_le_mul_of_nonneg_right hx hR.1.le
      _ ≤ S.ρ := by rw [one_mul]; exact hR.2.1.le
  rw [S.fwd_eq p h0 hx0, S.le_radius_iff hx0 ht]
  calc gauge p x * S.radius x ≤ 1 * S.radius x := mul_le_mul_of_nonneg_right hx hR.1.le
    _ = S.radius x := one_mul _

theorem Star.g_fwd_of_gauge {x : E} (hx : gauge p x = 1) : S.g (S.fwd p x) = S.c := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [gauge_zero p h0] at hx
    exact zero_ne_one hx
  rw [S.fwd_eq p h0 hx0, hx, one_mul]
  exact (S.radius_spec hx0).2.2

theorem Star.gauge_bwd_le {a : E} (ha : ‖a‖ ≤ S.ρ) (hg : S.c ≤ S.g a) :
    gauge p (S.bwd p a) ≤ 1 := by
  rcases eq_or_ne a 0 with rfl | ha0
  · rw [Star.bwd, smul_zero, gauge_zero p h0]; exact zero_le_one
  rw [S.gauge_bwd p h0 ha0, div_le_one (S.radius_spec ha0).1]
  refine (S.le_radius_iff ha0 ⟨norm_nonneg a, ha⟩).mp ?_
  rwa [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr ha0), one_smul]

theorem Star.gauge_bwd_eq {a : E} (ha : ‖a‖ ≤ S.ρ) (hg : S.g a = S.c) :
    gauge p (S.bwd p a) = 1 := by
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact absurd S.lt_zero (by rw [hg]; exact lt_irrefl _)
  have hR := S.radius_spec ha0
  rw [S.gauge_bwd p h0 ha0, div_eq_one_iff_eq hR.1.ne']
  have ha' : a = ‖a‖ • (‖a‖⁻¹ • a) := by
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr ha0), one_smul]
  refine (S.anti _ (norm_unit ha0)).injOn ⟨norm_nonneg a, ha⟩ ⟨hR.1.le, hR.2.1.le⟩ ?_
  show S.g (‖a‖ • (‖a‖⁻¹ • a)) = S.g (S.radius a • (‖a‖⁻¹ • a))
  rw [← ha', hg, hR.2.2]

end Radius

end ImplicitAtlas.Impl.Full.MC.MorseHomologyTheorem.Cells
end
