import ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Step.CourantLebesgue
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Quantum.Basic

/-!
# Minimal-Radius Energy-Capturing Discs and Courant–Lebesgue Concentration Bound

Pure complex-analysis and measure-theoretic lemmas on `ℂ`:
1. `chordal_diam_annulus_le_general`: uniform chordal-diameter bound on `annulus c δ` for ALL
   `c ≥ 0` (including the punctured disc `c = 0`, and vacuously when `c ≥ δ^2`).
2. `exists_delta_of_r_pos`: explicit `δ ∈ (0, r')` making the Courant–Lebesgue constant
   `4 * √(π^3 / log(r' / δ)) < 1 / 4000`.
3. `exists_min_radius_disc`: for any atomless finite Borel measure `μ` on `ℂ` with
   `μ(ball 0 (R₀ / 4)) ≥ M > 0`, finds `c_ctr ∈ closedBall 0 (R₀ / 4)` and minimal-scale radius
   `r ∈ (0, R₀ / 2)` capturing `≥ M` while every `(7/8) * r`-ball captures `< M`.
4. `mu_image_le_of_min_radius`: any injective holomorphic map `f` on `annulus c' r'` omitting
   the 3 well-separated marks `c_ctr + r_k * α i` maps `annulus c' δ` to a set of `μ`-measure
   at most `max M (E_tot - M)`.
5. `toReal_le_sub_half_of_le_half_add_eighth`: quantization arithmetic showing that
   `x ≤ m₀ / 2 + h / 8` implies `x.toReal ≤ m₀ - h / 2`.
-/

noncomputable section
open scoped ENNReal NNReal Topology
open Set Filter Metric MeasureTheory

namespace ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Step.MinRadius

open ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Quantum.Basic
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Step.CourantLebesgue

/-- Uniform chordal-diameter bound on `annulus c δ` for any `c ≥ 0` (covering both the punctured
disc `c = 0` and non-degenerate annuli `0 < c < δ^2`, and vacuously true when `c ≥ δ^2`). -/
theorem chordal_diam_annulus_le_general {c δ ε : ℝ} (hc : 0 ≤ c) (hδ : 0 < δ) (hδε : δ < ε)
    {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (annulus c ε))
    (hinj : Set.InjOn h (annulus c ε))
    {α : Fin 3 → ℂ}
    (homit : ∀ i : Fin 3, α i ∉ h '' annulus c ε)
    (hsep : ∀ i j : Fin 3, i ≠ j → (1 / 2 : ℝ) < ‖st (α i) - st (α j)‖)
    (hη : 4 * Real.sqrt (Real.pi ^ 3 / Real.log (ε / δ)) < 1 / 4000) :
    ∀ w₁ ∈ annulus c δ, ∀ w₂ ∈ annulus c δ, ‖st (h w₁) - st (h w₂)‖ < 1 / 1000 := by
  have hη_small : 4 * Real.sqrt (Real.pi ^ 3 / Real.log (ε / δ)) < 1 / 4 := by linarith
  have hsep_pair : ∀ i j : Fin 3, i ≠ j →
      2 * (4 * Real.sqrt (Real.pi ^ 3 / Real.log (ε / δ))) < ‖st (α i) - st (α j)‖ := by
    intro i j hij
    linarith [hsep i j hij]
  rcases hc.eq_or_lt with rfl | hc_pos
  · intro w₁ hw₁ w₂ hw₂
    have hw₁_pos : 0 < ‖w₁‖ := by simpa [annulus, zero_div] using hw₁.1
    have hw₂_pos : 0 < ‖w₂‖ := by simpa [annulus, zero_div] using hw₂.1
    set m : ℝ := min ‖w₁‖ ‖w₂‖ with hm_def
    have hm_pos : 0 < m := lt_min hw₁_pos hw₂_pos
    set c₀ : ℝ := min (m * δ / 2) (δ ^ 2 / 2) with hc₀_def
    have hc₀_pos : 0 < c₀ := lt_min (by positivity) (by positivity)
    have hc₀_lt : c₀ < δ ^ 2 := by
      calc c₀ ≤ δ ^ 2 / 2 := min_le_right _ _
        _ < δ ^ 2 := by nlinarith
    have hsub : {w : ℂ | c₀ / ε < ‖w‖ ∧ ‖w‖ < ε} ⊆ annulus 0 ε := by
      intro w hw
      refine ⟨?_, hw.2⟩
      rw [zero_div]
      exact lt_trans (div_pos hc₀_pos (hδ.trans hδε)) hw.1
    have hw₁' : w₁ ∈ {w : ℂ | c₀ / δ < ‖w‖ ∧ ‖w‖ < δ} := by
      refine ⟨?_, hw₁.2⟩
      rw [div_lt_iff₀ hδ]
      have h1 : c₀ ≤ m * δ / 2 := min_le_left _ _
      have h2 : m ≤ ‖w₁‖ := min_le_left _ _
      nlinarith
    have hw₂' : w₂ ∈ {w : ℂ | c₀ / δ < ‖w‖ ∧ ‖w‖ < δ} := by
      refine ⟨?_, hw₂.2⟩
      rw [div_lt_iff₀ hδ]
      have h1 : c₀ ≤ m * δ / 2 := min_le_left _ _
      have h2 : m ≤ ‖w₂‖ := min_le_right _ _
      nlinarith
    have hle := chordal_diam_annulus_le hc₀_pos hδ hδε hc₀_lt
      (hh.mono hsub) (hinj.mono hsub)
      (fun hmem => homit 0 (Set.image_mono hsub hmem))
      (fun hmem => homit 1 (Set.image_mono hsub hmem))
      (fun hmem => homit 2 (Set.image_mono hsub hmem))
      hη_small
      (hsep_pair 0 1 (by decide))
      (hsep_pair 0 2 (by decide))
      (hsep_pair 1 2 (by decide))
      w₁ hw₁' w₂ hw₂'
    linarith
  · intro w₁ hw₁ w₂ hw₂
    have hcδ : c < δ ^ 2 := by
      have h1 : c / δ < δ := hw₁.1.trans hw₁.2
      have h2 := (div_lt_iff₀ hδ).mp h1
      simpa [sq] using h2
    have hle := chordal_diam_annulus_le hc_pos hδ hδε hcδ hh hinj
      (homit 0) (homit 1) (homit 2)
      hη_small
      (hsep_pair 0 1 (by decide))
      (hsep_pair 0 2 (by decide))
      (hsep_pair 1 2 (by decide))
      w₁ hw₁ w₂ hw₂
    linarith

/-- For any `r' > 0`, there exists `δ ∈ (0, r')` with `4 * √(π^3 / log(r' / δ)) < 1 / 4000`. -/
lemma exists_delta_of_r_pos {r' : ℝ} (hr' : 0 < r') :
    ∃ δ : ℝ, 0 < δ ∧ δ < r' ∧ 4 * Real.sqrt (Real.pi ^ 3 / Real.log (r' / δ)) < 1 / 4000 := by
  set L : ℝ := (16000 : ℝ) ^ 2 * Real.pi ^ 3 + 1 with hL_def
  have hL_pos : 0 < L := by positivity
  set δ : ℝ := r' * Real.exp (-L) with hδ_def
  have hδ_pos : 0 < δ := mul_pos hr' (Real.exp_pos _)
  have hδ_lt : δ < r' := by
    have hexp : Real.exp (-L) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    nlinarith
  refine ⟨δ, hδ_pos, hδ_lt, ?_⟩
  have hdiv : r' / δ = Real.exp L := by
    rw [hδ_def, Real.exp_neg, div_eq_mul_inv, mul_inv, inv_inv]
    field_simp [hr'.ne']
  rw [hdiv, Real.log_exp]
  have hpi : 0 < Real.pi ^ 3 := pow_pos Real.pi_pos 3
  have hlt : Real.pi ^ 3 / L < (1 / 16000 : ℝ) ^ 2 := by
    rw [div_lt_iff₀ hL_pos]
    nlinarith [hL_def]
  have hsqrt : Real.sqrt (Real.pi ^ 3 / L) < 1 / 16000 := by
    rw [Real.sqrt_lt' (by norm_num)]
    exact hlt
  linarith

/-- For any atomless finite measure `μ` on `ℂ` and compact set `K`, `μ(ball c ρ)` tends to `0`
uniformly on `K` as `ρ → 0`: in particular, for any `M > 0` there is `ρ_min > 0` such that
`μ(ball c ρ_min) < ENNReal.ofReal M` for all `c ∈ K`. -/
lemma exists_uniform_small_ball {μ : Measure ℂ} (hfin : μ Set.univ ≠ ⊤)
    (hno_atom : ∀ x : ℂ, μ {x} = 0) {K : Set ℂ} (hK : IsCompact K)
    {M : ℝ} (hM : 0 < M) :
    ∃ ρ_min : ℝ, 0 < ρ_min ∧ ∀ c ∈ K, μ (Metric.ball c ρ_min) < ENNReal.ofReal M := by
  have hM_pos : (0 : ℝ≥0∞) < ENNReal.ofReal M := ENNReal.ofReal_pos.mpr hM
  have hex_c : ∀ c : ℂ, ∃ r : ℝ, 0 < r ∧ μ (Metric.ball c (2 * r)) < ENNReal.ofReal M := by
    intro c
    have hanti : Antitone (fun n : ℕ => Metric.ball c (1 / ((n : ℝ) + 1))) := by
      intro m n hmn
      refine Metric.ball_subset_ball ?_
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
    have hinter : (⋂ n : ℕ, Metric.ball c (1 / ((n : ℝ) + 1))) = {c} := by
      ext z
      simp only [Set.mem_iInter, Metric.mem_ball, Set.mem_singleton_iff]
      constructor
      · intro h
        by_contra hne
        have hd : 0 < dist z c := dist_pos.mpr hne
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hd
        exact absurd (h n) (not_lt.mpr hn.le)
      · rintro rfl n
        rw [dist_self]
        positivity
    have htend : Tendsto (fun n : ℕ => μ (Metric.ball c (1 / ((n : ℝ) + 1)))) atTop (𝓝 (μ {c})) := by
      rw [← hinter]
      exact MeasureTheory.tendsto_measure_iInter_atTop
        (fun n => Metric.isOpen_ball.nullMeasurableSet) hanti
        ⟨0, (lt_of_le_of_lt (measure_mono (Set.subset_univ _)) (lt_top_iff_ne_top.mpr hfin)).ne⟩
    rw [hno_atom c] at htend
    obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds hM_pos)).exists
    refine ⟨1 / (2 * ((n : ℝ) + 1)), by positivity, ?_⟩
    have heq : 2 * (1 / (2 * ((n : ℝ) + 1))) = 1 / ((n : ℝ) + 1) := by field_simp
    rwa [heq]
  choose r hr_pos hr_lt using hex_c
  obtain ⟨t, ht_cov⟩ := hK.elim_finite_subcover (fun c : ℂ => Metric.ball c (r c))
    (fun c => Metric.isOpen_ball)
    (fun c _ => Set.mem_iUnion.mpr ⟨c, Metric.mem_ball_self (hr_pos c)⟩)
  by_cases hte : t.Nonempty
  · set ρ_min : ℝ := t.inf' hte r with hρ_def
    have hρ_pos : 0 < ρ_min := (Finset.lt_inf'_iff hte).mpr fun c _ => hr_pos c
    refine ⟨ρ_min, hρ_pos, fun c hc => ?_⟩
    have hmem := ht_cov hc
    simp only [Set.mem_iUnion] at hmem
    obtain ⟨c₀, hc₀t, hc_ball⟩ := hmem
    have hρ_le : ρ_min ≤ r c₀ := Finset.inf'_le r hc₀t
    have hsub : Metric.ball c ρ_min ⊆ Metric.ball c₀ (2 * r c₀) := by
      intro z hz
      rw [Metric.mem_ball] at hz hc_ball ⊢
      have htri := dist_triangle z c c₀
      linarith
    exact lt_of_le_of_lt (measure_mono hsub) (hr_lt c₀)
  · rw [Finset.not_nonempty_iff_eq_empty] at hte
    refine ⟨1, zero_lt_one, fun c hc => ?_⟩
    have hmem := ht_cov hc
    simp [hte] at hmem

/-- **Minimal-radius energy-capturing disc**: for any atomless finite measure `μ` on `ℂ` with
`μ(ball 0 (R₀ / 4)) ≥ M > 0`, there exist `c_ctr ∈ closedBall 0 (R₀ / 4)` and `r ∈ (0, R₀ / 2)`
such that:
- `μ(ball c_ctr r) ≥ M`,
- `∀ c' ∈ closedBall 0 (R₀ / 4), μ(ball c' ((7 / 8) * r)) < M`,
- `∀ ρ > 0, μ(ball 0 ρ) ≥ M → r < (9 / 8) * ρ`. -/
theorem exists_min_radius_disc {μ : Measure ℂ} (hfin : μ Set.univ ≠ ⊤)
    (hno_atom : ∀ x : ℂ, μ {x} = 0) {R₀ M : ℝ} (hR₀ : 0 < R₀) (hM : 0 < M)
    (hcap : ENNReal.ofReal M ≤ μ (Metric.ball 0 (R₀ / 4))) :
    ∃ (c_ctr : ℂ) (r : ℝ),
      c_ctr ∈ Metric.closedBall (0 : ℂ) (R₀ / 4) ∧
      0 < r ∧ r < R₀ / 2 ∧
      ENNReal.ofReal M ≤ μ (Metric.ball c_ctr r) ∧
      (∀ c' ∈ Metric.closedBall (0 : ℂ) (R₀ / 4),
        μ (Metric.ball c' ((7 / 8 : ℝ) * r)) < ENNReal.ofReal M) ∧
      (∀ ρ : ℝ, 0 < ρ → ENNReal.ofReal M ≤ μ (Metric.ball 0 ρ) → r < (9 / 8 : ℝ) * ρ) := by
  obtain ⟨ρ_min, hρ_min_pos, hρ_min⟩ :=
    exists_uniform_small_ball hfin hno_atom (isCompact_closedBall (0 : ℂ) (R₀ / 4)) hM
  let S : Set ℝ := {ρ : ℝ | 0 < ρ ∧ ∃ c ∈ Metric.closedBall (0 : ℂ) (R₀ / 4),
    ENNReal.ofReal M ≤ μ (Metric.ball c ρ)}
  have hS_ne : S.Nonempty := ⟨R₀ / 4, by positivity, 0, Metric.mem_closedBall_self (by positivity), hcap⟩
  have hS_lb : ∀ ρ ∈ S, ρ_min ≤ ρ := by
    rintro ρ ⟨_, c, hc, hμ⟩
    by_contra hlt
    push_neg at hlt
    have hsub : Metric.ball c ρ ⊆ Metric.ball c ρ_min := Metric.ball_subset_ball hlt.le
    exact not_lt.mpr (hμ.trans (measure_mono hsub)) (hρ_min c hc)
  have hS_bdd : BddBelow S := ⟨ρ_min, hS_lb⟩
  set ρ₀ : ℝ := sInf S with hρ₀_def
  have hρ₀_ge : ρ_min ≤ ρ₀ := le_csInf hS_ne hS_lb
  have hρ₀_pos : 0 < ρ₀ := lt_of_lt_of_le hρ_min_pos hρ₀_ge
  have hρ₀_le : ρ₀ ≤ R₀ / 4 := csInf_le hS_bdd ⟨by positivity, 0, Metric.mem_closedBall_self (by positivity), hcap⟩
  have hlt_inf : ρ₀ < (9 / 8 : ℝ) * ρ₀ := by linarith
  obtain ⟨r, hrS, hr_lt⟩ := exists_lt_of_csInf_lt hS_ne hlt_inf
  obtain ⟨hr_pos, c_ctr, hc_ctr, hcap_r⟩ := hrS
  refine ⟨c_ctr, r, hc_ctr, hr_pos, by linarith, hcap_r, ?_, ?_⟩
  · intro c' hc'
    by_contra hge
    push_neg at hge
    have hmem : (7 / 8 : ℝ) * r ∈ S := ⟨by positivity, c', hc', hge⟩
    have hle : ρ₀ ≤ (7 / 8 : ℝ) * r := csInf_le hS_bdd hmem
    linarith
  · intro ρ hρ hμρ
    have hmem : ρ ∈ S := ⟨hρ, 0, Metric.mem_closedBall_self (by positivity), hμρ⟩
    have hle : ρ₀ ≤ ρ := csInf_le hS_bdd hmem
    linarith

/-- **Courant–Lebesgue energy bound**: if `μ` has total mass `≤ E_tot`, captures `≥ M` in
`ball c_ctr r_k` (with `‖c_ctr‖ ≤ R₀ / 8`, `r_k ≤ R₀ / 40`), and captures `< M` in every
`(7/8) * r_k`-ball centered in `closedBall 0 (R₀ / 4)`, then for any injective holomorphic map
`f : ℂ → ℂ` on `annulus c' r'` omitting the 3 well-separated marks `c_ctr + r_k * α i`,
`μ(f '' annulus c' δ) ≤ max M (E_tot - M)`. -/
theorem mu_image_le_of_min_radius {μ : Measure ℂ} {R₀ M E_tot : ℝ}
    (hR₀ : 0 < R₀) (hM : 0 < M) (hME : M ≤ E_tot)
    (hμ_tot : μ Set.univ ≤ ENNReal.ofReal E_tot)
    {c_ctr : ℂ} (hc_ctr : ‖c_ctr‖ ≤ R₀ / 8)
    {r_k : ℝ} (hr_k : 0 < r_k) (hr_small : r_k ≤ R₀ / 40)
    (hcap : ENNReal.ofReal M ≤ μ (Metric.ball c_ctr r_k))
    (hmin : ∀ c' ∈ Metric.closedBall (0 : ℂ) (R₀ / 4),
      μ (Metric.ball c' ((7 / 8 : ℝ) * r_k)) < ENNReal.ofReal M)
    {α : Fin 3 → ℂ}
    (hsep : ∀ i j : Fin 3, i ≠ j → (1 / 2 : ℝ) < ‖st (α i) - st (α j)‖)
    {c' r' δ : ℝ} (hc' : 0 ≤ c') (hδ : 0 < δ) (hδr : δ < r')
    (hη : 4 * Real.sqrt (Real.pi ^ 3 / Real.log (r' / δ)) < 1 / 4000)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (annulus c' r'))
    (hinj : Set.InjOn f (annulus c' r'))
    (homit : ∀ i : Fin 3, c_ctr + (r_k : ℂ) * α i ∉ f '' annulus c' r') :
    μ (f '' annulus c' δ) ≤ max (ENNReal.ofReal M) (ENNReal.ofReal (E_tot - M)) := by
  let h : ℂ → ℂ := fun w => (f w - c_ctr) / (r_k : ℂ)
  have hr_ne : (r_k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_k.ne'
  have hh_diff : DifferentiableOn ℂ h (annulus c' r') :=
    (hf.sub (differentiableOn_const c_ctr)).div_const (r_k : ℂ)
  have hh_inj : Set.InjOn h (annulus c' r') := by
    intro w₁ hw₁ w₂ hw₂ heq
    have h1 : f w₁ - c_ctr = f w₂ - c_ctr := by
      have := congrArg (· * (r_k : ℂ)) heq
      simpa [h, div_mul_cancel₀ _ hr_ne] using this
    exact hinj hw₁ hw₂ (sub_left_inj.mp h1)
  have hh_omit : ∀ i : Fin 3, α i ∉ h '' annulus c' r' := by
    rintro i ⟨w, hw, heq⟩
    apply homit i
    refine ⟨w, hw, ?_⟩
    have h1 : f w - c_ctr = (r_k : ℂ) * α i := by
      have := congrArg (· * (r_k : ℂ)) heq
      simp only [h] at this
      rw [div_mul_cancel₀ _ hr_ne] at this
      rw [this, mul_comm]
    linear_combination h1
  have hdiam := chordal_diam_annulus_le_general hc' hδ hδr hh_diff hh_inj hh_omit hsep hη
  by_cases hnear : ∃ w₀ ∈ annulus c' δ, ‖h w₀‖ < 4
  · obtain ⟨w₀, hw₀, hw₀_lt⟩ := hnear
    have hf₀_norm : ‖f w₀‖ ≤ R₀ / 4 := by
      have hfw : f w₀ = c_ctr + (r_k : ℂ) * h w₀ := by
        simp only [h]
        field_simp [hr_ne]
      have htri : ‖f w₀‖ ≤ ‖c_ctr‖ + ‖(r_k : ℂ) * h w₀‖ := by
        rw [hfw]; exact norm_add_le _ _
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_k.le] at htri
      nlinarith
    have hf₀_mem : f w₀ ∈ Metric.closedBall (0 : ℂ) (R₀ / 4) := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hf₀_norm
    have hsub : f '' annulus c' δ ⊆ Metric.ball (f w₀) ((7 / 8 : ℝ) * r_k) := by
      rintro _ ⟨w, hw, rfl⟩
      have hch : ‖st (h w₀) - st (h w)‖ < 1 / 1000 := hdiam w₀ hw₀ w hw
      have hdiff_h : ‖h w₀ - h w‖ < 1 / 2 := norm_sub_lt_half_of_st_dist hw₀_lt hch
      rw [Metric.mem_ball, dist_eq_norm]
      have hfeq : f w - f w₀ = -(r_k : ℂ) * (h w₀ - h w) := by
        simp only [h]
        field_simp [hr_ne]
        ring
      rw [hfeq, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hr_k.le]
      nlinarith
    exact ((measure_mono hsub).trans (hmin (f w₀) hf₀_mem).le).trans (le_max_left _ _)
  · push_neg at hnear
    have hdisj : Disjoint (f '' annulus c' δ) (Metric.ball c_ctr r_k) := by
      rw [Set.disjoint_left]
      rintro _ ⟨w, hw, rfl⟩ hmem
      rw [Metric.mem_ball, dist_eq_norm] at hmem
      have hge := hnear w hw
      have hnorm : ‖h w‖ = ‖f w - c_ctr‖ / r_k := by
        simp only [h, norm_div, Complex.norm_real, Real.norm_of_nonneg hr_k.le]
      rw [hnorm, le_div_iff₀ hr_k] at hge
      linarith
    have hopen_img : IsOpen (f '' annulus c' δ) :=
      isOpen_image_of_differentiableOn_injOn (isOpen_annulus c' δ)
        (hf.mono (annulus_mono hc' hδ hδr.le)) (hinj.mono (annulus_mono hc' hδ hδr.le))
    have hsum : μ (f '' annulus c' δ) + μ (Metric.ball c_ctr r_k) ≤ ENNReal.ofReal E_tot := by
      rw [← measure_union hdisj Metric.isOpen_ball.measurableSet]
      exact (measure_mono (Set.subset_univ _)).trans hμ_tot
    have hsum' : μ (f '' annulus c' δ) + ENNReal.ofReal M ≤ ENNReal.ofReal E_tot :=
      (add_le_add_left hcap _).trans hsum
    have hle_sub : μ (f '' annulus c' δ) ≤ ENNReal.ofReal (E_tot - M) := by
      have heq : ENNReal.ofReal E_tot = ENNReal.ofReal (E_tot - M) + ENNReal.ofReal M := by
        rw [← ENNReal.ofReal_add (sub_nonneg.mpr hME) hM.le, sub_add_cancel]
      rw [heq] at hsum'
      exact WithTop.le_of_add_le_add_right ENNReal.ofReal_ne_top hsum'
    exact hle_sub.trans (le_max_right _ _)

/-- Quantization arithmetic: if `x` is either `0` or `≥ h`, and `x ≤ m₀ / 2 + h / 8` with
`0 < h ≤ m₀`, then `x.toReal ≤ m₀ - h / 2`. -/
lemma toReal_le_sub_half_of_le_half_add_eighth {h m₀ : ℝ} (hh : 0 < h) (hm₀ : h ≤ m₀)
    {x : ℝ≥0∞} (hx_q : x = 0 ∨ ENNReal.ofReal h ≤ x)
    (hx_le : x ≤ ENNReal.ofReal (m₀ / 2 + h / 8)) :
    x.toReal ≤ m₀ - h / 2 := by
  have hx_lt_top : x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hx_le
  have hreal : x.toReal ≤ m₀ / 2 + h / 8 :=
    ENNReal.toReal_le_of_le_ofReal (by linarith) hx_le
  rcases hx_q with rfl | hge
  · simp; linarith
  · have hge_real : h ≤ x.toReal := by
      have h1 := ENNReal.toReal_mono hx_lt_top hge
      rwa [ENNReal.toReal_ofReal hh.le] at h1
    linarith

end ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Step.MinRadius
end
