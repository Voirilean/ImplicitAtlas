import ImplicitAtlas.Impl.Full.GW.GromovLocal.Interior.Estimate
import ImplicitAtlas.Impl.Full.GW.GromovLocal.Interior.Smooth
import ImplicitAtlas.Specs.Full.AN.TargetGeometry

/-!
# Persistence of transverse intersections

If `J`-holomorphic discs `u k` converge uniformly to `v` and `v` meets a
codimension two submanifold transversely at the origin, then each `u k` near the
limit meets it exactly once near the origin, and the intersection point tends to
the origin.
-/

noncomputable section
open scoped Manifold ContDiff ENNReal NNReal Topology
open Filter Metric Set MeasureTheory

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceTrivialAut.Analytic

open ImplicitAtlas.Full ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.EL (BallModel PlaneCoord localSquare localCentre)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Estimate
  (isCompact_localSquare)
open ImplicitAtlas.Impl.Full.GW.GromovLocal.Interior

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
  [ChartedSpace E X] {M : ClosedSymplectic E X} {J : TameJ M} {n : ℕ}

/-- Uniform second derivative bound for holomorphic maps with small image in a chart. -/
theorem second_bound (A : ImplicitAtlas.Impl.Full.GW.GromovLocal.Interior.Atlas J n) : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 8 ∧ ∀ R : ℝ, 0 < R →
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i (f : ℂ → BallModel n) (y0 : BallModel n), ‖y0‖ ≤ 1 / 4 →
      ContDiffOn ℝ ∞ f (ball 0 R) →
      (∀ w ∈ ball (0 : ℂ) R, fderiv ℝ f w Complex.I = (A.chart i).j (f w) (fderiv ℝ f w 1)) →
      (∀ w ∈ ball (0 : ℂ) R, ‖f w - y0‖ < ε) →
      ∀ w ∈ ball (0 : ℂ) (R / 2), ‖iteratedFDeriv ℝ 2 f w‖ ≤ B := by
  obtain ⟨ε, hε, hest⟩ := A.square_estimate
  set ε' : ℝ := min (1 / 8) (ε / 2) with hε'
  have hε'0 : 0 < ε' := lt_min (by norm_num) (by positivity)
  have hε'1 : ε' ≤ 1 / 8 := min_le_left _ _
  have hε'2 : ε' < ε := (min_le_right _ _).trans_lt (by linarith)
  refine ⟨ε', hε'0, hε'1, fun R hR => ?_⟩
  obtain ⟨C, hC, hC'⟩ := hest 1
  have hs0 : 0 < R / 2 := by positivity
  refine ⟨(R / 2)⁻¹ ^ 2 * (C * ε'), by positivity, ?_⟩
  intro i f y0 hy0 hf heq hclose w hw
  have hsw : ball w (R / 2) ⊆ ball (0 : ℂ) R := by
    intro y hy
    rw [mem_ball] at hw hy ⊢
    have h := dist_triangle y w 0
    linarith
  have hf1 : ∀ y ∈ ball (0 : ℂ) R, ‖f y‖ < 1 := fun y hy => by
    have h1 := hclose y hy
    have h2 := norm_le_norm_add_norm_sub' (f y) y0
    linarith
  have h := hC' i f w (R / 2) hs0
    (fun y hy => hf.contDiffAt (isOpen_ball.mem_nhds (hsw hy)))
    (fun y hy => hf1 y (hsw hy)) (fun y hy => heq y (hsw hy)) y0 (by linarith : ‖y0‖ < 1)
    (fun y hy => (hclose y (hsw hy)).trans hε'2)
  have hint : Real.sqrt (∫ p in localSquare, ‖f (squareMap w (R / 2) p) - y0‖ ^ 2) ≤ ε' := by
    rw [Real.sqrt_le_left hε'0.le]
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := ε' ^ 2) ?_).trans_eq ?_
    · exact (ae_restrict_mem isCompact_localSquare.measurableSet).mono fun p hp => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _)
          (hclose _ (hsw (squareMap_mem w hs0 hp))).le 2
    · rw [measure_univ, ENNReal.one_toReal, mul_one]
  refine (norm_iteratedFDeriv_le_square f w hs0 2).trans ?_
  exact mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left hint hC.le))
    (by positivity)

/-- Uniform convergence with bounded second derivatives gives uniform convergence
of the first derivatives on a smaller disc. -/
theorem fderiv_close {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {K : Type}
    (l : Filter K) (G : K → ℂ → V) (G0 : ℂ → V) {R B : ℝ} (hR : 0 < R) (hB : 0 ≤ B)
    (hG : ∀ᶠ k in l, ContDiffOn ℝ ∞ (G k) (ball 0 R)) (hG0 : ContDiffOn ℝ ∞ G0 (ball 0 R))
    (hGB : ∀ᶠ k in l, ∀ w ∈ ball (0 : ℂ) (R / 2), ‖iteratedFDeriv ℝ 2 (G k) w‖ ≤ B)
    (hG0B : ∀ w ∈ ball (0 : ℂ) (R / 2), ‖iteratedFDeriv ℝ 2 G0 w‖ ≤ B)
    (h0 : ∀ a : ℝ, 0 < a → ∀ᶠ k in l, ∀ w ∈ ball (0 : ℂ) (R / 2), ‖G k w - G0 w‖ ≤ a)
    {c : ℝ} (hc : 0 < c) :
    ∀ᶠ k in l, ∀ w ∈ closedBall (0 : ℂ) (R / 4), ‖fderiv ℝ (G k) w - fderiv ℝ G0 w‖ ≤ c := by
  set δ := min (R / 8) (c / (4 * B + 1)) with hδ
  have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
  have hδR : δ ≤ R / 8 := min_le_left _ _
  have hδc : δ * (4 * B + 1) ≤ c := by
    have h := min_le_right (R / 8) (c / (4 * B + 1))
    rwa [← hδ, le_div_iff₀ (by positivity)] at h
  have hsubR : ball (0 : ℂ) (R / 2) ⊆ ball 0 R := ball_subset_ball (by linarith)
  have hd : ∀ H : ℂ → V, ContDiffOn ℝ ∞ H (ball 0 R) → ∀ y ∈ ball (0 : ℂ) (R / 2),
      DifferentiableAt ℝ H y := fun H hH y hy =>
    (hH.contDiffAt (isOpen_ball.mem_nhds (hsubR hy))).differentiableAt (by norm_num)
  have hlip : ∀ H : ℂ → V, ContDiffOn ℝ ∞ H (ball 0 R) →
      (∀ w ∈ ball (0 : ℂ) (R / 2), ‖iteratedFDeriv ℝ 2 H w‖ ≤ B) →
      ∀ y ∈ ball (0 : ℂ) (R / 2), ∀ z ∈ ball (0 : ℂ) (R / 2),
        ‖fderiv ℝ H z - fderiv ℝ H y‖ ≤ B * ‖z - y‖ := by
    intro H hH hHB y hy z hz
    refine Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := fderiv ℝ H) (fun x hx => ?_)
      (fun x hx => ?_) (convex_ball _ _) hy hz
    · exact ((hH.contDiffAt (isOpen_ball.mem_nhds (hsubR hx))).fderiv_right
        (m := 1) (by norm_cast)).differentiableAt le_rfl
    · have h := hHB x hx
      rw [← norm_iteratedFDeriv_fderiv, ← norm_iteratedFDeriv_fderiv,
        norm_iteratedFDeriv_zero] at h
      exact h
  filter_upwards [hG, hGB, h0 (c * δ / 4) (by positivity)] with k hk hkB hk0 w hw
  have hw' : ‖w‖ ≤ R / 4 := mem_closedBall_zero_iff.mp hw
  have hsub : closedBall w δ ⊆ ball (0 : ℂ) (R / 2) := by
    intro y hy
    rw [mem_closedBall] at hy
    rw [mem_ball]
    have h := dist_triangle y w 0
    rw [dist_zero_right w] at h
    linarith
  have hfd : ∀ y ∈ closedBall w δ, fderiv ℝ (fun z => G k z - G0 z) y =
      fderiv ℝ (G k) y - fderiv ℝ G0 y := fun y hy =>
    fderiv_sub (hd _ hk y (hsub hy)) (hd _ hG0 y (hsub hy))
  have hw0 : w ∈ closedBall w δ := mem_closedBall_self hδ0.le
  have h := norm_fderiv_le_interpolation (G := fun z => G k z - G0 z) (w := w) (δ := δ)
    (a := c * δ / 4) (L := 2 * B) hδ0 (by positivity)
    (fun y hy => (hd _ hk y (hsub hy)).sub (hd _ hG0 y (hsub hy)))
    (fun y hy => hk0 y (hsub hy))
    (fun y hy => by
      rw [hfd y hy, hfd w hw0]
      have h1 := hlip _ hk hkB w (hsub hw0) y (hsub hy)
      have h2 := hlip _ hG0 hG0B w (hsub hw0) y (hsub hy)
      have h3 : fderiv ℝ (G k) y - fderiv ℝ G0 y - (fderiv ℝ (G k) w - fderiv ℝ G0 w) =
          (fderiv ℝ (G k) y - fderiv ℝ (G k) w) - (fderiv ℝ G0 y - fderiv ℝ G0 w) := by abel
      rw [h3]
      refine (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring)))
  rw [hfd w hw0] at h
  refine h.trans ?_
  have h4 : 2 * (c * δ / 4) / δ = c / 2 := by
    field_simp
    ring
  rw [h4]
  nlinarith

/-- A `C¹`-small perturbation of a map with invertible derivative at a zero has
exactly one zero near it. -/
theorem unique_zero_of_C1 {K : Type} (l : Filter K) (F : K → ℂ → ℝ × ℝ) (F0 : ℂ → ℝ × ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) (hF0 : ∀ w ∈ closedBall (0 : ℂ) ρ, DifferentiableAt ℝ F0 w)
    (hF0c : ContinuousAt (fderiv ℝ F0) 0) (hsur : Function.Surjective (fderiv ℝ F0 0))
    (hF : ∀ᶠ k in l, ∀ w ∈ closedBall (0 : ℂ) ρ, DifferentiableAt ℝ (F k) w)
    (hc0 : ∀ a : ℝ, 0 < a → ∀ᶠ k in l, ‖F k 0‖ ≤ a)
    (hc1 : ∀ c : ℝ, 0 < c → ∀ᶠ k in l, ∀ w ∈ closedBall (0 : ℂ) ρ,
      ‖fderiv ℝ (F k) w - fderiv ℝ F0 w‖ ≤ c) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ ρ ∧ (∀ᶠ k in l, ∃! w, w ∈ closedBall (0 : ℂ) δ ∧ F k w = 0) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ k in l, ∀ w ∈ closedBall (0 : ℂ) δ, F k w = 0 → ‖w‖ ≤ ε := by
  set L := fderiv ℝ F0 0 with hL
  have hfin : Module.finrank ℝ ℂ = Module.finrank ℝ (ℝ × ℝ) := by
    rw [Complex.finrank_real_complex, Module.finrank_prod, Module.finrank_self]
  have hinj : Function.Injective (L : ℂ →ₗ[ℝ] ℝ × ℝ) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).2 hsur
  let e : ℂ ≃L[ℝ] ℝ × ℝ :=
    (LinearEquiv.ofBijective (L : ℂ →ₗ[ℝ] ℝ × ℝ) ⟨hinj, hsur⟩).toContinuousLinearEquiv
  have heL : (e : ℂ →L[ℝ] ℝ × ℝ) = L := ContinuousLinearMap.ext fun _ => rfl
  set N : ℝ≥0 := ‖(e.symm : ℝ × ℝ →L[ℝ] ℂ)‖₊ with hN
  have hN0 : 0 < N := e.nnnorm_symm_pos
  have hN0' : (0 : ℝ) < N := by exact_mod_cast hN0
  set c : ℝ≥0 := N⁻¹ / 2 with hcdef
  have hc0' : (0 : ℝ) < c := by
    have : 0 < c := div_pos (inv_pos.mpr hN0) two_pos
    exact_mod_cast this
  have hcr : (c : ℝ) = (N : ℝ)⁻¹ / 2 := by simp [hcdef]
  have hNc : (N : ℝ) * c = 1 / 2 := by
    rw [hcr]
    field_simp
  have hinv : ∀ w : ℂ, ‖w‖ ≤ N * ‖e w‖ := fun w => by
    have h := (e.symm : ℝ × ℝ →L[ℝ] ℂ).le_opNorm (e w)
    simpa [hN] using h
  obtain ⟨δ0, hδ0, hclose⟩ := Metric.continuousAt_iff.mp hF0c ((c : ℝ) / 2) (by positivity)
  set δ := min ρ (δ0 / 2) with hδ
  have hδpos : 0 < δ := lt_min hρ (by positivity)
  have hδρ : closedBall (0 : ℂ) δ ⊆ closedBall 0 ρ := closedBall_subset_closedBall (min_le_left _ _)
  have happ : ∀ᶠ k in l, ApproximatesLinearOn (F k) (e : ℂ →L[ℝ] ℝ × ℝ) (closedBall 0 δ) c := by
    filter_upwards [hF, hc1 ((c : ℝ) / 2) (by positivity)] with k hk hk1
    intro x hx y hy
    rw [heL]
    have h := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := fun w => F k w - L w)
      (s := closedBall (0 : ℂ) δ) (C := (c : ℝ))
      (fun w hw => (hk w (hδρ hw)).sub L.differentiableAt)
      (fun w hw => by
        rw [fderiv_sub (hk w (hδρ hw)) L.differentiableAt, L.fderiv]
        have h1 := hk1 w (hδρ hw)
        have h2 : ‖fderiv ℝ F0 w - L‖ ≤ (c : ℝ) / 2 := by
          rw [← dist_eq_norm]
          refine (hclose ?_).le
          have h3 := mem_closedBall.mp hw
          have h4 : δ ≤ δ0 / 2 := min_le_right _ _
          linarith
        have h5 := norm_sub_le_norm_sub_add_norm_sub (fderiv ℝ (F k) w) (fderiv ℝ F0 w) L
        linarith)
      (convex_closedBall _ _) hy hx
    have h6 : F k x - F k y - L (x - y) = F k x - L x - (F k y - L y) := by
      rw [map_sub]
      abel
    rw [h6]
    exact h
  have hbound : ∀ᶠ k in l, ∀ w ∈ closedBall (0 : ℂ) δ, F k w = 0 → ‖w‖ ≤ 2 * N * ‖F k 0‖ := by
    filter_upwards [happ] with k hk w hw hwz
    have h := hk w hw 0 (mem_closedBall_self hδpos.le)
    rw [sub_zero, hwz, zero_sub] at h
    have h1 : ‖(e : ℂ →L[ℝ] ℝ × ℝ) w‖ ≤ ‖F k 0‖ + c * ‖w‖ := by
      have h2 := norm_le_norm_add_norm_sub' ((e : ℂ →L[ℝ] ℝ × ℝ) w) (-F k 0)
      rw [norm_neg, norm_sub_rev] at h2
      linarith
    have h3 : ‖w‖ ≤ N * (‖F k 0‖ + c * ‖w‖) :=
      (hinv w).trans (mul_le_mul_of_nonneg_left h1 hN0'.le)
    rw [mul_add, ← mul_assoc, hNc] at h3
    linarith
  refine ⟨δ, hδpos, min_le_left _ _, ?_, ?_⟩
  · filter_upwards [happ, hbound, hc0 ((c : ℝ) * δ) (by positivity)] with k hk hkb hk0
    have hsurj := hk.surjOn_closedBall_of_nonlinearRightInverse e.toNonlinearRightInverse
      (b := 0) hδpos.le subset_rfl
    have hmem : (0 : ℝ × ℝ) ∈ closedBall (F k 0)
        (((e.toNonlinearRightInverse.nnnorm : ℝ)⁻¹ - c) * δ) := by
      have h1 : (e.toNonlinearRightInverse.nnnorm : ℝ) = N := rfl
      rw [mem_closedBall, dist_zero_left, h1]
      refine hk0.trans_eq ?_
      rw [hcr]
      ring
    obtain ⟨w, hw, hwz⟩ := hsurj hmem
    refine ⟨w, ⟨hw, hwz⟩, fun w' hw' => ?_⟩
    have h := hk w' hw'.1 w hw
    rw [hw'.2, hwz, sub_zero, zero_sub, norm_neg] at h
    have h2 : ‖w' - w‖ ≤ N * (c * ‖w' - w‖) :=
      (hinv _).trans (mul_le_mul_of_nonneg_left h hN0'.le)
    rw [← mul_assoc, hNc] at h2
    have h3 : ‖w' - w‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp h3)
  · intro ε hε
    filter_upwards [hbound, hc0 (ε / (2 * N)) (by positivity)] with k hk hk0 w hw hwz
    refine (hk w hw hwz).trans ?_
    rw [le_div_iff₀ (by positivity)] at hk0
    linarith

set_option maxHeartbeats 2000000 in
/-- Transverse intersections of `J`-holomorphic discs with a codimension two
submanifold persist, uniquely, under uniform convergence. -/
theorem exists_unique_crossing (A : ImplicitAtlas.Impl.Full.GW.GromovLocal.Interior.Atlas J n) (D : AN.CodimTwoSubmanifold 𝓘(ℝ, E) X)
    {K : Type} (l : Filter K) (u : K → ℂ → X) (v : ℂ → X) {r : ℝ} (hr : 0 < r)
    (hv : HolomorphicOn J v (ball 0 r)) (hu : ∀ᶠ k in l, HolomorphicOn J (u k) (ball 0 r))
    (hconv : ∀ s : ℝ, s < r → ∀ a : ℝ, 0 < a →
      ∀ᶠ k in l, ∀ w ∈ closedBall (0 : ℂ) s, ‖A.e (u k w) - A.e (v w)‖ < a)
    (hD : v 0 ∈ D.interior)
    (htr : LinearMap.range (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) v 0).toLinearMap ⊔ D.tangent (v 0) = ⊤) :
    ∃ δ : ℝ, 0 < δ ∧ δ < r ∧
      (∀ᶠ k in l, ∃! w, w ∈ closedBall (0 : ℂ) δ ∧ u k w ∈ D.carrier) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ k in l, ∀ w ∈ closedBall (0 : ℂ) δ, u k w ∈ D.carrier → ‖w‖ ≤ ε := by
  haveI := M.compact
  haveI := M.hausdorff
  haveI := J.ac.manifold
  obtain ⟨i, y0, hy0, hψ⟩ := A.cover (v 0)
  set c := A.chart i with hc
  have h0r : (0 : ℂ) ∈ ball (0 : ℂ) r := mem_ball_self hr
  obtain ⟨cd, hcd, hxsrc, p, -, hrest⟩ := D.localModel (v 0) hD.1
  obtain ⟨hnsurj, htan, hcase⟩ := hrest
  rcases hcase with ⟨-, hmem⟩ | ⟨hb, -⟩
  swap
  · exact absurd hb hD.2
  have hcds : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ cd cd.source := contMDiffOn_of_mem_maximalAtlas hcd
  set H : BallModel n → ℝ × ℝ := fun y => p (cd (c.ψ y)) with hHdef
  set O : Set (BallModel n) := ball 0 2 ∩ c.ψ ⁻¹' cd.source with hOdef
  have hO : IsOpen O :=
    c.ψ_smooth.continuousOn.isOpen_inter_preimage isOpen_ball cd.open_source
  have hH : ContDiffOn ℝ ∞ H O :=
    p.contDiff.comp_contDiffOn
      (hcds.comp (c.ψ_smooth.mono inter_subset_left) fun y hy => hy.2).contDiffOn
  have hy02 : y0 ∈ ball (0 : BallModel n) 2 :=
    mem_ball_zero_iff.mpr (hy0.trans_lt (by norm_num))
  have hy0O : y0 ∈ O := ⟨hy02, by
    show c.ψ y0 ∈ cd.source
    rw [hψ]
    exact hxsrc⟩
  obtain ⟨ρ1, hρ1, hρ1O⟩ := Metric.isOpen_iff.mp hO y0 hy0O
  set ρ0 := ρ1 / 2 with hρ0def
  have hρ0 : 0 < ρ0 := by positivity
  have hρ0O : closedBall y0 ρ0 ⊆ O := (closedBall_subset_ball (by linarith)).trans hρ1O
  obtain ⟨ε, hε, hε8, hBex⟩ := second_bound A
  set ε1 := min ε ρ0 with hε1def
  have hε1 : 0 < ε1 := lt_min hε hρ0
  have hy0h : y0 ∈ closedBall (0 : BallModel n) (1 / 2) :=
    mem_closedBall_zero_iff.mpr (hy0.trans (by norm_num))
  obtain ⟨α, hα, hst⟩ := A.stable (half_pos hε1)
  have hvcont : ContinuousAt (fun w => A.e (v w)) 0 :=
    A.e_cont.continuousAt.comp (hv.1.continuousOn.continuousAt (isOpen_ball.mem_nhds h0r))
  obtain ⟨R0, hR0, hR0v⟩ := Metric.continuousAt_iff.mp hvcont (α / 2) (half_pos hα)
  set R := min R0 (r / 2) with hRdef
  have hR : 0 < R := lt_min hR0 (half_pos hr)
  have hRr : R < r := (min_le_right _ _).trans_lt (by linarith)
  have hsubr : ball (0 : ℂ) R ⊆ ball 0 r := ball_subset_ball hRr.le
  have hvα : ∀ w ∈ ball (0 : ℂ) R, ‖A.e (v w) - A.e (v 0)‖ < α / 2 := by
    intro w hw
    rw [← dist_eq_norm]
    exact hR0v ((mem_ball.mp hw).trans_le (min_le_left _ _))
  have hvW : ∀ w ∈ ball (0 : ℂ) R, v w ∈ c.W ∧ ‖c.χ (v w) - y0‖ < ε1 / 2 := by
    intro w hw
    refine hst i y0 hy0h (v w) ?_
    show ‖A.e (v w) - A.e (c.ψ y0)‖ < α
    rw [hψ]
    exact (hvα w hw).trans (by linarith)
  have huW : ∀ᶠ k in l, ∀ w ∈ ball (0 : ℂ) R, u k w ∈ c.W ∧ ‖c.χ (u k w) - y0‖ < ε1 / 2 := by
    filter_upwards [hconv R hRr (α / 2) (half_pos hα)] with k hk w hw
    refine hst i y0 hy0h (u k w) ?_
    show ‖A.e (u k w) - A.e (c.ψ y0)‖ < α
    rw [hψ]
    have h1 := hk w (ball_subset_closedBall hw)
    have h2 := hvα w hw
    have h3 := norm_sub_le_norm_sub_add_norm_sub (A.e (u k w)) (A.e (v w)) (A.e (v 0))
    linarith
  set G : K → ℂ → BallModel n := fun k => c.χ ∘ u k with hGdef
  set G0 : ℂ → BallModel n := c.χ ∘ v with hG0def
  have hG0 := chart_map c isOpen_ball (holomorphicOn_mono hv hsubr) fun w hw => (hvW w hw).1
  have hG : ∀ᶠ k in l, ContDiffOn ℝ ∞ (G k) (ball 0 R) ∧
      (∀ w ∈ ball (0 : ℂ) R, fderiv ℝ (G k) w Complex.I = c.j (G k w) (fderiv ℝ (G k) w 1)) := by
    filter_upwards [hu, huW] with k hk hkW
    have h := chart_map c isOpen_ball (holomorphicOn_mono hk hsubr) fun w hw => (hkW w hw).1
    exact ⟨h.1, h.2.1⟩
  have hε1ε : ε1 ≤ ε := min_le_left _ _
  have hε1ρ : ε1 ≤ ρ0 := min_le_right _ _
  obtain ⟨B, hB0, hB⟩ := hBex R hR
  have hG0B : ∀ w ∈ ball (0 : ℂ) (R / 2), ‖iteratedFDeriv ℝ 2 G0 w‖ ≤ B :=
    hB i G0 y0 hy0 hG0.1 hG0.2.1 fun w hw => by
      have h : ‖G0 w - y0‖ < ε1 / 2 := (hvW w hw).2
      linarith
  have hGB : ∀ᶠ k in l, ∀ w ∈ ball (0 : ℂ) (R / 2), ‖iteratedFDeriv ℝ 2 (G k) w‖ ≤ B := by
    filter_upwards [hG, huW] with k hk hkW
    refine hB i (G k) y0 hy0 hk.1 hk.2 fun w hw => ?_
    have h : ‖G k w - y0‖ < ε1 / 2 := (hkW w hw).2
    linarith
  have hsubR2 : ball (0 : ℂ) (R / 2) ⊆ ball 0 R := ball_subset_ball (by linarith)
  have hG0n : ∀ w ∈ ball (0 : ℂ) R, ‖G0 w‖ ≤ 1 / 2 := by
    intro w hw
    have h1 : ‖G0 w - y0‖ < ε1 / 2 := (hvW w hw).2
    have h2 := norm_le_norm_add_norm_sub' (G0 w) y0
    linarith
  have h0 : ∀ a : ℝ, 0 < a → ∀ᶠ k in l, ∀ w ∈ ball (0 : ℂ) (R / 2), ‖G k w - G0 w‖ ≤ a := by
    intro a ha
    obtain ⟨β, hβ, hstβ⟩ := A.stable ha
    filter_upwards [hconv R hRr β hβ] with k hk w hw
    have hw' := hsubR2 hw
    have hgw : G0 w ∈ closedBall (0 : BallModel n) (1 / 2) :=
      mem_closedBall_zero_iff.mpr (hG0n w hw')
    refine (hstβ i (G0 w) hgw (u k w) ?_).2.le
    have e1 : c.ψ (G0 w) = v w := c.ψχ _ (hvW w hw').1
    show ‖A.e (u k w) - A.e (c.ψ (G0 w))‖ < β
    rw [e1]
    exact hk w (ball_subset_closedBall hw')
  have hC1 : ∀ d : ℝ, 0 < d → ∀ᶠ k in l, ∀ w ∈ closedBall (0 : ℂ) (R / 4),
      ‖fderiv ℝ (G k) w - fderiv ℝ G0 w‖ ≤ d := fun d hd =>
    fderiv_close l G G0 hR hB0 (hG.mono fun k hk => hk.1) hG0.1 hGB hG0B h0 hd
  -- the maps composed with the local equation of `D`
  set F : K → ℂ → ℝ × ℝ := fun k => H ∘ G k with hFdef
  set F0 : ℂ → ℝ × ℝ := H ∘ G0 with hF0def
  have hR4 : closedBall (0 : ℂ) (R / 4) ⊆ ball 0 R := closedBall_subset_ball (by linarith)
  have hG0O : ∀ w ∈ ball (0 : ℂ) R, G0 w ∈ closedBall y0 ρ0 := by
    intro w hw
    have h : ‖G0 w - y0‖ < ε1 / 2 := (hvW w hw).2
    rw [mem_closedBall, dist_eq_norm]
    linarith
  have hGO : ∀ᶠ k in l, ∀ w ∈ ball (0 : ℂ) R, G k w ∈ closedBall y0 ρ0 := by
    filter_upwards [huW] with k hk w hw
    have h : ‖G k w - y0‖ < ε1 / 2 := (hk w hw).2
    rw [mem_closedBall, dist_eq_norm]
    linarith
  have hHd : ∀ y ∈ closedBall y0 ρ0, DifferentiableAt ℝ H y := fun y hy =>
    (hH.contDiffAt (hO.mem_nhds (hρ0O hy))).differentiableAt (by norm_num)
  have hGd : ∀ f : ℂ → BallModel n, ContDiffOn ℝ ∞ f (ball 0 R) → ∀ w ∈ ball (0 : ℂ) R,
      DifferentiableAt ℝ f w := fun f hf w hw =>
    (hf.contDiffAt (isOpen_ball.mem_nhds hw)).differentiableAt (by norm_num)
  have hF0s : ContDiffOn ℝ ∞ F0 (ball 0 R) :=
    hH.comp hG0.1 fun w hw => hρ0O (hG0O w hw)
  have hF0d : ∀ w ∈ closedBall (0 : ℂ) (R / 4), DifferentiableAt ℝ F0 w := fun w hw =>
    (hF0s.contDiffAt (isOpen_ball.mem_nhds (hR4 hw))).differentiableAt (by norm_num)
  have h0R : (0 : ℂ) ∈ ball (0 : ℂ) R := mem_ball_self hR
  have hF0c : ContinuousAt (fderiv ℝ F0) 0 :=
    (hF0s.continuousOn_fderiv_of_isOpen isOpen_ball (by norm_cast)).continuousAt
      (isOpen_ball.mem_nhds h0R)
  have hFd : ∀ᶠ k in l, ∀ w ∈ closedBall (0 : ℂ) (R / 4), DifferentiableAt ℝ (F k) w := by
    filter_upwards [hG, hGO] with k hk hkO w hw
    exact (hHd _ (hkO w (hR4 hw))).comp w (hGd _ hk.1 w (hR4 hw))
  have hF00 : F0 0 = 0 := by
    have h1 : c.ψ (c.χ (v 0)) = v 0 := c.ψχ _ (hvW 0 h0R).1
    show p (cd (c.ψ (c.χ (v 0)))) = 0
    rw [h1]
    exact (((hmem (v 0) hxsrc).1).mp hD.1)
  have hsur : Function.Surjective (fderiv ℝ F0 0) := by
    have heq : F0 =ᶠ[𝓝 0] fun w => p (cd (v w)) := by
      filter_upwards [isOpen_ball.mem_nhds h0R] with w hw
      have h1 : c.ψ (c.χ (v w)) = v w := c.ψχ _ (hvW w hw).1
      show p (cd (c.ψ (c.χ (v w)))) = p (cd (v w))
      rw [h1]
    have hvd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) v 0 :=
      (hv.1.contMDiffAt (isOpen_ball.mem_nhds h0r)).mdifferentiableAt (by norm_num)
    have hcdd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) cd (v 0) :=
      (hcds.contMDiffAt (cd.open_source.mem_nhds hxsrc)).mdifferentiableAt (by norm_num)
    have hcomp : DifferentiableAt ℝ (cd ∘ v) 0 :=
      mdifferentiableAt_iff_differentiableAt.mp (hcdd.comp 0 hvd)
    have hder : ∀ w : ℂ, fderiv ℝ F0 0 w =
        p (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) cd (v 0) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) v 0 w)) := by
      intro w
      have h1 : fderiv ℝ F0 0 = p.comp (fderiv ℝ (cd ∘ v) 0) := by
        rw [heq.fderiv_eq]
        exact (p.hasFDerivAt.comp 0 hcomp.hasFDerivAt).fderiv
      have h2 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (cd ∘ v) 0 w =
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) cd (v 0) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) v 0 w) := by
        rw [mfderiv_comp 0 hcdd hvd]
        rfl
      rw [mfderiv_eq_fderiv] at h2
      rw [h1]
      exact congrArg p h2
    intro t
    obtain ⟨a, ha⟩ := hnsurj t
    have htop : ∀ a' : TangentSpace 𝓘(ℝ, E) (v 0), a' ∈
        LinearMap.range (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) v 0).toLinearMap ⊔ D.tangent (v 0) := by
      intro a'
      rw [htr]
      trivial
    obtain ⟨b, hb, τ, hτ, hbτ⟩ := Submodule.mem_sup.mp (htop a)
    obtain ⟨w, hw⟩ := hb
    refine ⟨w, ?_⟩
    rw [hder]
    rw [htan] at hτ
    have hτ0 := LinearMap.mem_ker.mp hτ
    have hb' : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) v 0 w = b := hw
    rw [hb']
    rw [← ha, ← hbτ]
    refine Eq.trans ?_ (map_add _ b τ).symm
    refine Eq.trans ?_ (congrArg _ hτ0).symm
    rw [add_zero]
    rfl
  have hc0F : ∀ a : ℝ, 0 < a → ∀ᶠ k in l, ‖F k 0‖ ≤ a := by
    intro a ha
    have hHc : ContinuousAt H (G0 0) :=
      (hHd _ (hG0O 0 h0R)).continuousAt
    obtain ⟨d, hd, hdH⟩ := Metric.continuousAt_iff.mp hHc a ha
    filter_upwards [h0 (d / 2) (half_pos hd)] with k hk
    have h1 := hk 0 (mem_ball_self (half_pos hR))
    have h2 : dist (G k 0) (G0 0) < d := by
      rw [dist_eq_norm]
      linarith
    have h3 := hdH h2
    have h4 : H (G0 0) = 0 := hF00
    rw [h4, dist_zero_right] at h3
    exact h3.le
  have hc1F : ∀ d : ℝ, 0 < d → ∀ᶠ k in l, ∀ w ∈ closedBall (0 : ℂ) (R / 4),
      ‖fderiv ℝ (F k) w - fderiv ℝ F0 w‖ ≤ d := by
    intro d hd
    have hDH : ContinuousOn (fderiv ℝ H) (closedBall y0 ρ0) :=
      (hH.continuousOn_fderiv_of_isOpen hO (by norm_cast)).mono hρ0O
    obtain ⟨M1, hM1⟩ := (isCompact_closedBall y0 ρ0).exists_bound_of_continuousOn hDH
    have hDG0 : ContinuousOn (fderiv ℝ G0) (closedBall (0 : ℂ) (R / 4)) :=
      (hG0.1.continuousOn_fderiv_of_isOpen isOpen_ball (by norm_cast)).mono hR4
    obtain ⟨M2, hM2⟩ := (isCompact_closedBall (0 : ℂ) (R / 4)).exists_bound_of_continuousOn hDG0
    have hM10 : 0 ≤ M1 :=
      (norm_nonneg _).trans (hM1 y0 (mem_closedBall_self hρ0.le))
    have hM20 : 0 ≤ M2 :=
      (norm_nonneg _).trans (hM2 0 (mem_closedBall_self (by positivity)))
    have hUC := (isCompact_closedBall y0 ρ0).uniformContinuousOn_of_continuous hDH
    obtain ⟨θ, hθ, hθH⟩ := Metric.uniformContinuousOn_iff.mp hUC (d / (2 * (M2 + 1)))
      (by positivity)
    filter_upwards [hG, hGO, h0 (θ / 2) (half_pos hθ),
      hC1 (min 1 (d / (2 * (M1 + 1)))) (lt_min one_pos (by positivity))]
      with k hk hkO hk0 hk1 w hw
    have hwR := hR4 hw
    have hwR2 : w ∈ ball (0 : ℂ) (R / 2) :=
      closedBall_subset_ball (by linarith) hw
    have hdF : fderiv ℝ (F k) w = (fderiv ℝ H (G k w)).comp (fderiv ℝ (G k) w) :=
      fderiv_comp w (hHd _ (hkO w hwR)) (hGd _ hk.1 w hwR)
    have hdF0 : fderiv ℝ F0 w = (fderiv ℝ H (G0 w)).comp (fderiv ℝ G0 w) :=
      fderiv_comp w (hHd _ (hG0O w hwR)) (hGd _ hG0.1 w hwR)
    have hsplit : fderiv ℝ (F k) w - fderiv ℝ F0 w =
        (fderiv ℝ H (G k w) - fderiv ℝ H (G0 w)).comp (fderiv ℝ (G k) w) +
          (fderiv ℝ H (G0 w)).comp (fderiv ℝ (G k) w - fderiv ℝ G0 w) := by
      rw [hdF, hdF0, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
      abel
    have h1 : ‖fderiv ℝ H (G k w) - fderiv ℝ H (G0 w)‖ ≤ d / (2 * (M2 + 1)) := by
      rw [← dist_eq_norm]
      refine (hθH _ (hkO w hwR) _ (hG0O w hwR) ?_).le
      rw [dist_eq_norm]
      have := hk0 w hwR2
      linarith
    have h2 : ‖fderiv ℝ (G k) w - fderiv ℝ G0 w‖ ≤ 1 := (hk1 w hw).trans (min_le_left _ _)
    have h3 : ‖fderiv ℝ (G k) w - fderiv ℝ G0 w‖ ≤ d / (2 * (M1 + 1)) :=
      (hk1 w hw).trans (min_le_right _ _)
    have h4 : ‖fderiv ℝ (G k) w‖ ≤ M2 + 1 := by
      have := norm_le_norm_add_norm_sub' (fderiv ℝ (G k) w) (fderiv ℝ G0 w)
      have := hM2 w hw
      linarith
    have h5 : ‖fderiv ℝ H (G0 w)‖ ≤ M1 := hM1 _ (hG0O w hwR)
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    have h6 : ‖(fderiv ℝ H (G k w) - fderiv ℝ H (G0 w)).comp (fderiv ℝ (G k) w)‖ ≤ d / 2 := by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_mul h1 h4 (norm_nonneg _) (by positivity)).trans_eq ?_)
      field_simp
      ring
    have h7 : ‖(fderiv ℝ H (G0 w)).comp (fderiv ℝ (G k) w - fderiv ℝ G0 w)‖ ≤ d / 2 := by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_mul h5 h3 (norm_nonneg _) hM10).trans ?_)
      have h8 : M1 * (d / (2 * (M1 + 1))) = d / 2 * (M1 / (M1 + 1)) := by
        field_simp
        ring
      rw [h8]
      exact mul_le_of_le_one_right (by positivity)
        ((div_le_one (by positivity)).2 (by linarith))
    linarith
  obtain ⟨δ, hδ, hδR, huniq, hsmall⟩ :=
    unique_zero_of_C1 l F F0 (by positivity : (0 : ℝ) < R / 4) hF0d hF0c hsur hFd hc0F hc1F
  have hiff : ∀ᶠ k in l, ∀ w ∈ closedBall (0 : ℂ) δ, (u k w ∈ D.carrier ↔ F k w = 0) := by
    filter_upwards [huW, hGO] with k hk hkO w hw
    have hwR : w ∈ ball (0 : ℂ) R := hR4 (closedBall_subset_closedBall hδR hw)
    have h1 : c.ψ (c.χ (u k w)) = u k w := c.ψχ _ (hk w hwR).1
    have h2 : u k w ∈ cd.source := by
      have h3 : c.ψ (G k w) ∈ cd.source := (hρ0O (hkO w hwR)).2
      have h4 : c.ψ (G k w) = u k w := h1
      rwa [h4] at h3
    have h5 : F k w = p (cd (u k w)) := by
      show p (cd (c.ψ (c.χ (u k w)))) = p (cd (u k w))
      rw [h1]
    rw [h5]
    exact (hmem (u k w) h2).1
  refine ⟨δ, hδ, hδR.trans_lt (by linarith), ?_, ?_⟩
  · filter_upwards [huniq, hiff] with k hk hki
    obtain ⟨w, ⟨hw, hwz⟩, hun⟩ := hk
    exact ⟨w, ⟨hw, (hki w hw).2 hwz⟩, fun w' hw' => hun w' ⟨hw'.1, (hki w' hw'.1).1 hw'.2⟩⟩
  · intro d hd
    filter_upwards [hsmall d hd, hiff] with k hk hki w hw hwD
    exact hk w hw ((hki w hw).1 hwD)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceTrivialAut.Analytic
