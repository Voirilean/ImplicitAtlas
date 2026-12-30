import Mathlib

/-!
# 1D Second-Order Convexity Comparison Principle

Proves the elementary maximum/comparison principle for `C²` functions `f : ℝ → ℝ`
satisfying `f''(s) ≥ λ² f(s)` (`λ > 0`) on `[0, N]`, `[0, ∞)`, and `(-∞, 0]`,
matching Pardon Prop. C.11.1 (pp. 189–190).
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckCylL2

open Filter Topology Set

/-- Second derivative test at a local maximum: if `h` has a local maximum at `s₀`,
has derivative `h' s` for all `s`, and `h'` has derivative `h''` at `s₀`, then `h'' ≤ 0`. -/
lemma localMax_second_deriv_nonpos {h h' : ℝ → ℝ} {s₀ h'' : ℝ}
    (hmax : IsLocalMax h s₀)
    (hh : ∀ s, HasDerivAt h (h' s) s)
    (hh' : HasDerivAt h' h'' s₀) :
    h'' ≤ 0 := by
  by_contra hpos
  push_neg at hpos
  have hzero : h' s₀ = 0 := hmax.hasDerivAt_eq_zero (hh s₀)
  have hslope' : Tendsto (fun s => (s - s₀)⁻¹ * (h' s - h' s₀)) (𝓝[≠] s₀) (𝓝 h'') := by
    simpa [slope_def_field, div_eq_inv_mul] using hasDerivAt_iff_tendsto_slope.mp hh'
  have hpos_ev : ∀ᶠ s in 𝓝[≠] s₀, 0 < (s - s₀)⁻¹ * (h' s - h' s₀) :=
    hslope'.eventually (Ioi_mem_nhds hpos)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hpos_ev
  obtain ⟨δ₁, hδ₁, h1⟩ := hpos_ev
  rw [IsLocalMax, IsMaxFilter, Metric.eventually_nhds_iff] at hmax
  obtain ⟨δ₂, hδ₂, h2⟩ := hmax
  let δ : ℝ := min δ₁ δ₂ / 2
  have hδ : 0 < δ := by positivity
  have hδ_lt₁ : δ < δ₁ := by
    have : min δ₁ δ₂ ≤ δ₁ := min_le_left _ _
    dsimp only [δ]
    linarith only [this, hδ₁, hδ₂]
  have hδ_lt₂ : δ < δ₂ := by
    have : min δ₁ δ₂ ≤ δ₂ := min_le_right _ _
    dsimp only [δ]
    linarith only [this, hδ₁, hδ₂]
  have hpos_deriv : ∀ x ∈ Ioo s₀ (s₀ + δ), 0 < h' x := by
    intro x hx
    have hdist : dist x s₀ < δ₁ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hx.1)]
      linarith only [hx.2, hδ_lt₁]
    have hne : x ≠ s₀ := hx.1.ne'
    have hmul : 0 < (x - s₀)⁻¹ * (h' x - h' s₀) := h1 hdist hne
    rw [hzero, sub_zero] at hmul
    have hinv_pos : 0 < (x - s₀)⁻¹ := inv_pos.mpr (sub_pos.mpr hx.1)
    exact pos_of_mul_pos_right hmul hinv_pos.le
  obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope h h' (a := s₀) (b := s₀ + δ)
    (by linarith only [hδ])
    (fun x _ => (hh x).continuousAt.continuousWithinAt)
    (fun x _ => hh x)
  have hhc_pos : 0 < h' c := hpos_deriv c hc
  have hlt : h s₀ < h (s₀ + δ) := by
    have hdiv : 0 < (h (s₀ + δ) - h s₀) / (s₀ + δ - s₀) := by rwa [← hmv]
    have hden : 0 < s₀ + δ - s₀ := by linarith only [hδ]
    have hsub : 0 < h (s₀ + δ) - h s₀ := (div_pos_iff_of_pos_right hden).mp hdiv
    linarith only [hsub]
  have hle : h (s₀ + δ) ≤ h s₀ := by
    apply h2
    rw [Real.dist_eq]
    have : s₀ + δ - s₀ = δ := by ring
    rw [this, abs_of_pos hδ]
    exact hδ_lt₂
  linarith only [hlt, hle]

/-- Comparison principle on a finite interval `[0, N]` (`0 ≤ N`):
if `f ≥ 0` on `[0, N]` and `f''(s) ≥ λ² f(s)` (`λ > 0`) on `[0, N]`, then
`f(s) ≤ e^{-λ s} f(0) + e^{-λ (N - s)} f(N)` for all `s ∈ [0, N]`. -/
theorem comparison_interval {f f' f'' : ℝ → ℝ} {lam N : ℝ}
    (hlam : 0 < lam) (hN : 0 ≤ N)
    (hf0 : 0 ≤ f 0) (hfN : 0 ≤ f N)
    (hd1 : ∀ s, HasDerivAt f (f' s) s)
    (hd2 : ∀ s, HasDerivAt f' (f'' s) s)
    (hineq : ∀ s, 0 ≤ s → s ≤ N → lam ^ 2 * f s ≤ f'' s) :
    ∀ s, 0 ≤ s → s ≤ N →
      f s ≤ Real.exp (-(lam * s)) * f 0 + Real.exp (-(lam * (N - s))) * f N := by
  let G : ℝ → ℝ := fun s => Real.exp (-(lam * s)) * f 0 + Real.exp (-(lam * (N - s))) * f N
  let G' : ℝ → ℝ := fun s =>
    -lam * Real.exp (-(lam * s)) * f 0 + lam * Real.exp (-(lam * (N - s))) * f N
  let G'' : ℝ → ℝ := fun s => lam ^ 2 * G s
  have hG1 : ∀ s, HasDerivAt G (G' s) s := by
    intro s
    have h1 : HasDerivAt (fun u => -(lam * u)) (-lam) s := by
      have := ((hasDerivAt_id s).const_mul lam).neg
      simpa using this
    have h2 : HasDerivAt (fun u => -(lam * (N - u))) lam s := by
      have : HasDerivAt (fun u => -(lam * (N - u))) (-(lam * (0 - 1))) s :=
        (((hasDerivAt_const s N).sub (hasDerivAt_id s)).const_mul lam).neg
      simpa using this
    have he1 : HasDerivAt (fun u => Real.exp (-(lam * u)) * f 0)
        (Real.exp (-(lam * s)) * (-lam) * f 0) s :=
      (h1.exp).mul_const (f 0)
    have he2 : HasDerivAt (fun u => Real.exp (-(lam * (N - u))) * f N)
        (Real.exp (-(lam * (N - s))) * lam * f N) s :=
      (h2.exp).mul_const (f N)
    convert he1.add he2 using 1
    dsimp only [G']
    ring
  have hG2 : ∀ s, HasDerivAt G' (G'' s) s := by
    intro s
    have h1 : HasDerivAt (fun u => -(lam * u)) (-lam) s := by
      have := ((hasDerivAt_id s).const_mul lam).neg
      simpa using this
    have h2 : HasDerivAt (fun u => -(lam * (N - u))) lam s := by
      have : HasDerivAt (fun u => -(lam * (N - u))) (-(lam * (0 - 1))) s :=
        (((hasDerivAt_const s N).sub (hasDerivAt_id s)).const_mul lam).neg
      simpa using this
    have he1 : HasDerivAt (fun u => -lam * Real.exp (-(lam * u)) * f 0)
        (-lam * (Real.exp (-(lam * s)) * (-lam)) * f 0) s :=
      ((h1.exp).const_mul (-lam)).mul_const (f 0)
    have he2 : HasDerivAt (fun u => lam * Real.exp (-(lam * (N - u))) * f N)
        (lam * (Real.exp (-(lam * (N - s))) * lam) * f N) s :=
      ((h2.exp).const_mul lam).mul_const (f N)
    convert he1.add he2 using 1
    dsimp only [G'', G]
    ring
  let h : ℝ → ℝ := fun s => f s - G s
  let h' : ℝ → ℝ := fun s => f' s - G' s
  let h'' : ℝ → ℝ := fun s => f'' s - G'' s
  have hh1 : ∀ s, HasDerivAt h (h' s) s := fun s => (hd1 s).sub (hG1 s)
  have hh2 : ∀ s, HasDerivAt h' (h'' s) s := fun s => (hd2 s).sub (hG2 s)
  have hh_cont : Continuous h := continuous_iff_continuousAt.mpr fun s => (hh1 s).continuousAt
  have h0 : h 0 ≤ 0 := by
    dsimp only [h, G]
    have h1 : Real.exp (-(lam * 0)) = 1 := by simp
    have h2 : 0 ≤ Real.exp (-(lam * (N - 0))) * f N := mul_nonneg (Real.exp_pos _).le hfN
    rw [h1, one_mul]
    linarith only [h2]
  have hN_le : h N ≤ 0 := by
    dsimp only [h, G]
    have h1 : Real.exp (-(lam * (N - N))) = 1 := by simp
    have h2 : 0 ≤ Real.exp (-(lam * N)) * f 0 := mul_nonneg (Real.exp_pos _).le hf0
    rw [h1, one_mul]
    linarith only [h2]
  obtain ⟨s₀, hs₀_mem, hs₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hN) hh_cont.continuousOn
  have hs₀_nonpos : h s₀ ≤ 0 := by
    by_contra hpos
    push_neg at hpos
    have hs₀_gt0 : 0 < s₀ := by
      rcases eq_or_lt_of_le hs₀_mem.1 with rfl | hlt
      · linarith only [h0, hpos]
      · exact hlt
    have hs₀_ltN : s₀ < N := by
      rcases eq_or_lt_of_le hs₀_mem.2 with rfl | hlt
      · linarith only [hN_le, hpos]
      · exact hlt
    have hloc : IsLocalMax h s₀ := by
      rw [IsLocalMax, IsMaxFilter]
      filter_upwards [Ioo_mem_nhds hs₀_gt0 hs₀_ltN] with x hx
      exact hs₀_max ⟨hx.1.le, hx.2.le⟩
    have hsec_le : h'' s₀ ≤ 0 := localMax_second_deriv_nonpos hloc hh1 (hh2 s₀)
    have hsec_ge : lam ^ 2 * h s₀ ≤ h'' s₀ := by
      have hf_ineq := hineq s₀ hs₀_mem.1 hs₀_mem.2
      dsimp only [h'', h, G'']
      linarith only [hf_ineq]
    have hlam2_pos : 0 < lam ^ 2 * h s₀ := mul_pos (sq_pos_of_pos hlam) hpos
    linarith only [hsec_le, hsec_ge, hlam2_pos]
  intro s hs0 hsN
  have hle : h s ≤ h s₀ := hs₀_max ⟨hs0, hsN⟩
  dsimp only [h, G] at hle hs₀_nonpos
  linarith only [hle, hs₀_nonpos]

/-- Comparison principle on `[0, ∞)`: if `f` is nonnegative, bounded above on `[0, ∞)`,
and satisfies `f''(s) ≥ λ² f(s)` (`λ > 0`) for all `s ≥ 0`, then `f(s) ≤ e^{-λ s} f(0)`. -/
theorem comparison_halfLine_pos {f f' f'' : ℝ → ℝ} {lam B : ℝ}
    (hlam : 0 < lam)
    (hf_nonneg : ∀ s, 0 ≤ s → 0 ≤ f s)
    (hf_bdd : ∀ s, 0 ≤ s → f s ≤ B)
    (hd1 : ∀ s, HasDerivAt f (f' s) s)
    (hd2 : ∀ s, HasDerivAt f' (f'' s) s)
    (hineq : ∀ s, 0 ≤ s → lam ^ 2 * f s ≤ f'' s) :
    ∀ s, 0 ≤ s → f s ≤ Real.exp (-(lam * s)) * f 0 := by
  intro s hs
  have hB0 : 0 ≤ B := le_trans (hf_nonneg 0 le_rfl) (hf_bdd 0 le_rfl)
  have hbound : ∀ N : ℝ, s ≤ N →
      f s ≤ Real.exp (-(lam * s)) * f 0 + Real.exp (-(lam * (N - s))) * B := by
    intro N hN
    have hN0 : 0 ≤ N := le_trans hs hN
    have hcmp := comparison_interval hlam hN0 (hf_nonneg 0 le_rfl) (hf_nonneg N hN0)
      hd1 hd2 (fun u hu0 _ => hineq u hu0) s hs hN
    have hmul : Real.exp (-(lam * (N - s))) * f N ≤ Real.exp (-(lam * (N - s))) * B :=
      mul_le_mul_of_nonneg_left (hf_bdd N hN0) (Real.exp_pos _).le
    linarith only [hcmp, hmul]
  have htend : Tendsto (fun N : ℝ => Real.exp (-(lam * s)) * f 0 + Real.exp (-(lam * (N - s))) * B)
      atTop (𝓝 (Real.exp (-(lam * s)) * f 0 + 0 * B)) := by
    have h1 : Tendsto (fun N : ℝ => N - s) atTop atTop :=
      tendsto_atTop_add_const_right atTop (-s) tendsto_id
    have h2 : Tendsto (fun N : ℝ => lam * (N - s)) atTop atTop :=
      Tendsto.const_mul_atTop hlam h1
    have h3 : Tendsto (fun N : ℝ => -(lam * (N - s))) atTop atBot :=
      tendsto_neg_atTop_atBot.comp h2
    have h4 : Tendsto (fun N : ℝ => Real.exp (-(lam * (N - s)))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp h3
    exact tendsto_const_nhds.add (h4.mul_const B)
  rw [zero_mul, add_zero] at htend
  exact ge_of_tendsto htend (eventually_atTop.mpr ⟨s, fun N hN => hbound N hN⟩)

/-- Comparison principle on `(-∞, 0]`: obtained by reflecting `u ↦ f (-u)`. -/
theorem comparison_halfLine_neg {f f' f'' : ℝ → ℝ} {lam B : ℝ}
    (hlam : 0 < lam)
    (hf_nonneg : ∀ s, s ≤ 0 → 0 ≤ f s)
    (hf_bdd : ∀ s, s ≤ 0 → f s ≤ B)
    (hd1 : ∀ s, HasDerivAt f (f' s) s)
    (hd2 : ∀ s, HasDerivAt f' (f'' s) s)
    (hineq : ∀ s, s ≤ 0 → lam ^ 2 * f s ≤ f'' s) :
    ∀ s, s ≤ 0 → f s ≤ Real.exp (-(lam * |s|)) * f 0 := by
  let g : ℝ → ℝ := fun u => f (-u)
  let g' : ℝ → ℝ := fun u => -(f' (-u))
  let g'' : ℝ → ℝ := fun u => f'' (-u)
  have hg1 : ∀ u, HasDerivAt g (g' u) u := by
    intro u
    have h1 := (hd1 (-u)).comp u (hasDerivAt_neg u)
    simpa [g, g'] using h1
  have hg2 : ∀ u, HasDerivAt g' (g'' u) u := by
    intro u
    have h1 := ((hd2 (-u)).comp u (hasDerivAt_neg u)).neg
    simpa [g', g''] using h1
  have hpos := comparison_halfLine_pos (f := g) (f' := g') (f'' := g'') (lam := lam) (B := B)
    hlam
    (fun u hu => hf_nonneg (-u) (neg_nonpos.mpr hu))
    (fun u hu => hf_bdd (-u) (neg_nonpos.mpr hu))
    hg1 hg2
    (fun u hu => hineq (-u) (neg_nonpos.mpr hu))
  intro s hs
  have hres := hpos (-s) (neg_nonneg.mpr hs)
  simp only [g, neg_neg, neg_zero] at hres
  rwa [abs_of_nonpos hs]

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckCylL2
