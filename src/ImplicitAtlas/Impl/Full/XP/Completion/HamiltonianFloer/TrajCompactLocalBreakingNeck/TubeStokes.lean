import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLocalBreakingNeck.GreenRect
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLocalBreakingNeck.SliceClose
import ImplicitAtlas.Impl.Full.GW.GromovEnergyBound.Target
import ImplicitAtlas.Impl.Full.GW.GromovLocal.Decay.Chart

/-!
# Stokes / Green energy cancellation in a small tubular neighborhood of an uncapped orbit

Proves the key rigidity theorem `wholeLine_in_tube_eq_orbit`:
any whole-line `2π`-periodic autonomous Floer solution `v : ℂ → X` at vertex `v_idx` with finite
energy that stays inside a small metric tube (`r_tube`) around an uncapped orbit `γ` and converges
uniformly to `γ.angleLoop` as `s → ±∞` has zero energy, hence equals `γ.angleLoop` everywhere.

## Proof structure
1. `green_rect`: Green's formula on `[s₁, s₂] × [t₁, t₂]` for a `C¹` 1-form `a` and `C²` map `F`,
   via symmetry of mixed partials, Fubini, and FTC.
2. `vertexComplex_smooth`: extracts `ContMDiff` of `(σ.almostComplex (vertex v_idx)).endo` on the
   tangent bundle from `σ.complex_smooth`, enabling `GromovLocal.Decay.chart_bounds`.
3. `wholeLine_deriv_bound`: on a compact chart ball, uniform density bound (from `MeanValueProp`)
   + `chart_bounds` + smoothness of `H_v` yields a uniform bound on `‖∂_t (c ∘ v)‖`.
4. `horiz_pathInt_tendsto`: straight-line homotopy + `green_rect` + uniform `∂_t` bound shows
   `pathInt (one_j) (c_j ∘ v(±S, ·)) → pathInt (one_j) (c_j ∘ γ_j)` as `S → ∞`.
5. `vert_transfer_tendsto`: applying `Target.transfer` to both the vertical edge and the
   straight-line chord between its endpoints cancels the transfer potential `H_j` identically,
   showing the vertical seam jump tends to `0` as `S → ∞`.
6. `wholeLine_in_tube_eq_orbit`: summing `green_rect` over `K` angular strips `[t_j, t_{j+1}]`
   plus the Hamiltonian FTC term gives `∫_{[-S, S] × [0, 2π]} density → 0`, hence energy `0`,
   hence `v = γ.angleLoop` by `Orbits.zero_energy_eq_orbit`.
-/

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 4000000

noncomputable section

open scoped Classical Manifold Topology ContDiff ENNReal NNReal
open Set Filter MeasureTheory intervalIntegral

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLocalBreakingNeck.TubeStokes

open ImplicitAtlas.Full ImplicitAtlas.Full.HF ImplicitAtlas.Full.HF.TrajCompactSplit
open ImplicitAtlas.Full.HF.TrajCompactLocalSplit
open ImplicitAtlas.Impl.Full.GW.GromovEnergyBound
open ImplicitAtlas.Impl.Full.GW.GromovEnergyBound.Forms
open ImplicitAtlas.Impl.Full.GW.GromovEnergyBound.Target
open ImplicitAtlas.Impl.Full.GW.GromovLocal.Decay
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLocalBreakingNeck.GreenRect
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLocalBreakingNeck.Orbits
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLocalBreakingNeck.SliceClose

/-! ### Rectangle Green's formula -/

/-- Green's formula on a rectangle `[s₁, s₂] × [t₁, t₂]` for a `C¹` 1-form `a` and `C²` map `F`. -/
theorem green_rect {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : Set E} (hW : IsOpen W)
    {a : E → E →L[ℝ] ℝ} (ha : ∀ x ∈ W, ContDiffAt ℝ 1 a x)
    {s₁ s₂ t₁ t₂ : ℝ} (hs : s₁ ≤ s₂) (ht : t₁ ≤ t₂)
    {F : ℝ × ℝ → E}
    (hF_mem : ∀ s ∈ Icc s₁ s₂, ∀ t ∈ Icc t₁ t₂, F (s, t) ∈ W)
    (hF_sm : ∀ s ∈ Icc s₁ s₂, ∀ t ∈ Icc t₁ t₂, ContDiffAt ℝ 2 F (s, t)) :
    (∫ s in s₁..s₂, ∫ t in t₁..t₂,
      (fderiv ℝ a (F (s, t)) (deriv (fun s' => F (s', t)) s) (deriv (fun t' => F (s, t')) t) -
       fderiv ℝ a (F (s, t)) (deriv (fun t' => F (s, t')) t) (deriv (fun s' => F (s', t)) s))) =
    ((∫ t in t₁..t₂, a (F (s₂, t)) (deriv (fun t' => F (s₂, t')) t)) -
     (∫ t in t₁..t₂, a (F (s₁, t)) (deriv (fun t' => F (s₁, t')) t))) -
    ((∫ s in s₁..s₂, a (F (s, t₂)) (deriv (fun s' => F (s', t₂)) s)) -
     (∫ s in s₁..s₂, a (F (s, t₁)) (deriv (fun s' => F (s', t₁)) s))) := by
  let R : Set (ℝ × ℝ) := Icc s₁ s₂ ×ˢ Icc t₁ t₂
  let Ds : ℝ × ℝ → E := fun p => fderiv ℝ F p (1, 0)
  let Dt : ℝ × ℝ → E := fun p => fderiv ℝ F p (0, 1)
  have hDs_eq : ∀ p ∈ R, deriv (fun s' => F (s', p.2)) p.1 = Ds p := by
    intro ⟨s, t⟩ ⟨hs', ht'⟩
    have hF_d : DifferentiableAt ℝ F (s, t) := (hF_sm s hs' t ht').differentiableAt (by norm_num)
    have hι : HasDerivAt (fun s' : ℝ => (s', t)) (1, 0) s :=
      (hasDerivAt_id s).prod (hasDerivAt_const s t)
    exact (hF_d.hasFDerivAt.comp_hasDerivAt s hι).deriv
  have hDt_eq : ∀ p ∈ R, deriv (fun t' => F (p.1, t')) p.2 = Dt p := by
    intro ⟨s, t⟩ ⟨hs', ht'⟩
    have hF_d : DifferentiableAt ℝ F (s, t) := (hF_sm s hs' t ht').differentiableAt (by norm_num)
    have hι : HasDerivAt (fun t' : ℝ => (s, t')) (0, 1) t :=
      (hasDerivAt_const t s).prod (hasDerivAt_id t)
    exact (hF_d.hasFDerivAt.comp_hasDerivAt t hι).deriv
  let D2 : ℝ × ℝ → E := fun p => fderiv ℝ (fderiv ℝ F) p (1, 0) (0, 1)
  have hsymm : ∀ p ∈ R, fderiv ℝ (fderiv ℝ F) p (0, 1) (1, 0) = D2 p := by
    intro ⟨s, t⟩ ⟨hs', ht'⟩
    exact ((hF_sm s hs' t ht').isSymmSndFDerivAt (by norm_num) (0, 1) (1, 0))
  let P : ℝ × ℝ → ℝ := fun p =>
    fderiv ℝ a (F p) (Ds p) (Dt p) + a (F p) (D2 p)
  let Q : ℝ × ℝ → ℝ := fun p =>
    fderiv ℝ a (F p) (Dt p) (Ds p) + a (F p) (D2 p)
  -- `HasDerivAt` for `s ↦ a (F (s, t)) (Dt (s, t))` with derivative `P (s, t)`.
  have hP_deriv : ∀ t ∈ Icc t₁ t₂, ∀ s ∈ Icc s₁ s₂,
      HasDerivAt (fun s' => a (F (s', t)) (Dt (s', t))) (P (s, t)) s := by
    intro t ht' s hs'
    have hF2 : ContDiffAt ℝ 2 F (s, t) := hF_sm s hs' t ht'
    have hF_d : DifferentiableAt ℝ F (s, t) := hF2.differentiableAt (by norm_num)
    have ha_d : DifferentiableAt ℝ a (F (s, t)) := (ha _ (hF_mem s hs' t ht')).differentiableAt le_rfl
    have hι : HasDerivAt (fun s' : ℝ => (s', t)) (1, 0) s :=
      (hasDerivAt_id s).prod (hasDerivAt_const s t)
    have h1 : HasDerivAt (fun s' => F (s', t)) (Ds (s, t)) s :=
      hF_d.hasFDerivAt.comp_hasDerivAt s hι
    have h2 : HasDerivAt (fun s' => a (F (s', t))) (fderiv ℝ a (F (s, t)) (Ds (s, t))) s :=
      ha_d.hasFDerivAt.comp_hasDerivAt s h1
    have hdf_d : DifferentiableAt ℝ (fderiv ℝ F) (s, t) :=
      (hF2.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
    have h3 : HasDerivAt (fun s' => fderiv ℝ F (s', t)) (fderiv ℝ (fderiv ℝ F) (s, t) (1, 0)) s :=
      hdf_d.hasFDerivAt.comp_hasDerivAt s hι
    have h4 : HasDerivAt (fun s' => Dt (s', t)) (D2 (s, t)) s :=
      h3.clm_apply (hasDerivAt_const s ((0, 1) : ℝ × ℝ)) |>.congr_deriv (by simp [D2])
    exact (h2.clm_apply h4)
  -- `HasDerivAt` for `t ↦ a (F (s, t)) (Ds (s, t))` with derivative `Q (s, t)`.
  have hQ_deriv : ∀ s ∈ Icc s₁ s₂, ∀ t ∈ Icc t₁ t₂,
      HasDerivAt (fun t' => a (F (s, t')) (Ds (s, t'))) (Q (s, t)) t := by
    intro s hs' t ht'
    have hF2 : ContDiffAt ℝ 2 F (s, t) := hF_sm s hs' t ht'
    have hF_d : DifferentiableAt ℝ F (s, t) := hF2.differentiableAt (by norm_num)
    have ha_d : DifferentiableAt ℝ a (F (s, t)) := (ha _ (hF_mem s hs' t ht')).differentiableAt le_rfl
    have hι : HasDerivAt (fun t' : ℝ => (s, t')) (0, 1) t :=
      (hasDerivAt_const t s).prod (hasDerivAt_id t)
    have h1 : HasDerivAt (fun t' => F (s, t')) (Dt (s, t)) t :=
      hF_d.hasFDerivAt.comp_hasDerivAt t hι
    have h2 : HasDerivAt (fun t' => a (F (s, t'))) (fderiv ℝ a (F (s, t)) (Dt (s, t))) t :=
      ha_d.hasFDerivAt.comp_hasDerivAt t h1
    have hdf_d : DifferentiableAt ℝ (fderiv ℝ F) (s, t) :=
      (hF2.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
    have h3 : HasDerivAt (fun t' => fderiv ℝ F (s, t')) (fderiv ℝ (fderiv ℝ F) (s, t) (0, 1)) t :=
      hdf_d.hasFDerivAt.comp_hasDerivAt t hι
    have h4 : HasDerivAt (fun t' => Ds (s, t')) (D2 (s, t)) t := by
      have h := h3.clm_apply (hasDerivAt_const t ((1, 0) : ℝ × ℝ))
      refine h.congr_deriv ?_
      simp [hsymm (s, t) ⟨hs', ht'⟩]
    exact (h2.clm_apply h4)
  -- Continuity of `P` and `Q` on `R` for Fubini and interval integrability.
  have hF_cont : ContinuousOn F R :=
    fun p hp => (hF_sm p.1 hp.1 p.2 hp.2).continuousAt.continuousWithinAt
  have hfF_cont : ContinuousOn (fderiv ℝ F) R := fun p hp =>
    ((hF_sm p.1 hp.1 p.2 hp.2).fderiv_right (m := 1) (by norm_num)).continuousAt.continuousWithinAt
  have hDs_cont : ContinuousOn Ds R := hfF_cont.clm_apply continuousOn_const
  have hDt_cont : ContinuousOn Dt R := hfF_cont.clm_apply continuousOn_const
  have hf2F_cont : ContinuousOn (fderiv ℝ (fderiv ℝ F)) R := fun p hp =>
    (((hF_sm p.1 hp.1 p.2 hp.2).fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0)
      (by norm_num)).continuousAt.continuousWithinAt
  have hD2_cont : ContinuousOn D2 R :=
    (hf2F_cont.clm_apply continuousOn_const).clm_apply continuousOn_const
  have ha_cont : ContinuousOn (fun p => a (F p)) R := fun p hp =>
    ((ha _ (hF_mem p.1 hp.1 p.2 hp.2)).continuousAt.comp
      (hF_sm p.1 hp.1 p.2 hp.2).continuousAt).continuousWithinAt
  have hda_cont : ContinuousOn (fun p => fderiv ℝ a (F p)) R := fun p hp =>
    ((((ha _ (hF_mem p.1 hp.1 p.2 hp.2)).fderiv_right (m := 0) (by norm_num)).continuousAt).comp
      (hF_sm p.1 hp.1 p.2 hp.2).continuousAt).continuousWithinAt
  have hP_cont : ContinuousOn P R :=
    ((hda_cont.clm_apply hDs_cont).clm_apply hDt_cont).add (ha_cont.clm_apply hD2_cont)
  have hQ_cont : ContinuousOn Q R :=
    ((hda_cont.clm_apply hDt_cont).clm_apply hDs_cont).add (ha_cont.clm_apply hD2_cont)
  have hP_int_t : ∀ s ∈ Icc s₁ s₂, IntervalIntegrable (fun t => P (s, t)) volume t₁ t₂ := by
    intro s hs'
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le ht]
    exact hP_cont.comp (continuousOn_const.prod continuousOn_id) (fun t ht' => ⟨hs', ht'⟩)
  have hQ_int_t : ∀ s ∈ Icc s₁ s₂, IntervalIntegrable (fun t => Q (s, t)) volume t₁ t₂ := by
    intro s hs'
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le ht]
    exact hQ_cont.comp (continuousOn_const.prod continuousOn_id) (fun t ht' => ⟨hs', ht'⟩)
  have hP_int_s : ∀ t ∈ Icc t₁ t₂, IntervalIntegrable (fun s => P (s, t)) volume s₁ s₂ := by
    intro t ht'
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hs]
    exact hP_cont.comp (continuousOn_id.prod continuousOn_const) (fun s hs' => ⟨hs', ht'⟩)
  -- Rewrite LHS as `∫ s, ∫ t, (P (s, t) - Q (s, t))`.
  have hlhs :
      (∫ s in s₁..s₂, ∫ t in t₁..t₂,
        (fderiv ℝ a (F (s, t)) (deriv (fun s' => F (s', t)) s) (deriv (fun t' => F (s, t')) t) -
         fderiv ℝ a (F (s, t)) (deriv (fun t' => F (s, t')) t) (deriv (fun s' => F (s', t)) s))) =
      (∫ s in s₁..s₂, ∫ t in t₁..t₂, P (s, t)) -
      (∫ s in s₁..s₂, ∫ t in t₁..t₂, Q (s, t)) := by
    have hinner : ∀ s ∈ uIcc s₁ s₂,
        (∫ t in t₁..t₂,
          (fderiv ℝ a (F (s, t)) (deriv (fun s' => F (s', t)) s) (deriv (fun t' => F (s, t')) t) -
           fderiv ℝ a (F (s, t)) (deriv (fun t' => F (s, t')) t) (deriv (fun s' => F (s', t)) s))) =
        (∫ t in t₁..t₂, P (s, t)) - (∫ t in t₁..t₂, Q (s, t)) := by
      intro s hs'
      rw [uIcc_of_le hs] at hs'
      rw [← intervalIntegral.integral_sub (hP_int_t s hs') (hQ_int_t s hs')]
      refine intervalIntegral.integral_congr fun t ht' => ?_
      rw [uIcc_of_le ht] at ht'
      rw [hDs_eq (s, t) ⟨hs', ht'⟩, hDt_eq (s, t) ⟨hs', ht'⟩]
      dsimp only [P, Q]
      ring
    rw [intervalIntegral.integral_congr hinner]
    have h1 : IntervalIntegrable (fun s => ∫ t in t₁..t₂, P (s, t)) volume s₁ s₂ := by
      have hcont : ContinuousOn (fun s => ∫ t in t₁..t₂, P (s, t)) (Icc s₁ s₂) := by
        -- Continuity of parameter integral on compact `Icc t₁ t₂`.
        have hP_unif : UniformContinuousOn P R :=
          (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hP_cont
        rw [Metric.continuousOn_iff]
        intro s hs' ε hε
        have hlen : 0 < (t₂ - t₁) + 1 := by linarith
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hP_unif (ε / ((t₂ - t₁) + 1)) (div_pos hε hlen)
        refine ⟨δ, hδ_pos, fun s' hs'' hdist => ?_⟩
        rw [Real.dist_eq, ← intervalIntegral.integral_sub (hP_int_t s' hs'') (hP_int_t s hs')]
        have hbd : ‖∫ t in t₁..t₂, (P (s', t) - P (s, t))‖ ≤
            (ε / ((t₂ - t₁) + 1)) * |t₂ - t₁| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht' => ?_
          rw [uIoc_of_le ht] at ht'
          have ht_icc : t ∈ Icc t₁ t₂ := Ioc_subset_Icc_self ht'
          have hpd : dist (s', t) (s, t) < δ := by
            rw [Prod.dist_eq]; simp [hdist, hδ_pos]
          exact (hδ (s', t) ⟨hs'', ht_icc⟩ (s, t) ⟨hs', ht_icc⟩ hpd).le
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht)] at hbd
        have hlt : (ε / ((t₂ - t₁) + 1)) * (t₂ - t₁) < ε := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ hlen]
          nlinarith
        exact lt_of_le_of_lt hbd hlt
      exact hcont.intervalIntegrable_of_Icc hs
    have h2 : IntervalIntegrable (fun s => ∫ t in t₁..t₂, Q (s, t)) volume s₁ s₂ := by
      have hQ_unif : UniformContinuousOn Q R :=
        (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hQ_cont
      have hcont : ContinuousOn (fun s => ∫ t in t₁..t₂, Q (s, t)) (Icc s₁ s₂) := by
        rw [Metric.continuousOn_iff]
        intro s hs' ε hε
        have hlen : 0 < (t₂ - t₁) + 1 := by linarith
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hQ_unif (ε / ((t₂ - t₁) + 1)) (div_pos hε hlen)
        refine ⟨δ, hδ_pos, fun s' hs'' hdist => ?_⟩
        rw [Real.dist_eq, ← intervalIntegral.integral_sub (hQ_int_t s' hs'') (hQ_int_t s hs')]
        have hbd : ‖∫ t in t₁..t₂, (Q (s', t) - Q (s, t))‖ ≤
            (ε / ((t₂ - t₁) + 1)) * |t₂ - t₁| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht' => ?_
          rw [uIoc_of_le ht] at ht'
          have ht_icc : t ∈ Icc t₁ t₂ := Ioc_subset_Icc_self ht'
          have hpd : dist (s', t) (s, t) < δ := by
            rw [Prod.dist_eq]; simp [hdist, hδ_pos]
          exact (hδ (s', t) ⟨hs'', ht_icc⟩ (s, t) ⟨hs', ht_icc⟩ hpd).le
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht)] at hbd
        have hlt : (ε / ((t₂ - t₁) + 1)) * (t₂ - t₁) < ε := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ hlen]
          nlinarith
        exact lt_of_le_of_lt hbd hlt
      exact hcont.intervalIntegrable_of_Icc hs
    exact intervalIntegral.integral_sub h1 h2
  -- Evaluate `∫ s, ∫ t, P` by Fubini + FTC.
  have hP_eval :
      (∫ s in s₁..s₂, ∫ t in t₁..t₂, P (s, t)) =
      (∫ t in t₁..t₂, a (F (s₂, t)) (deriv (fun t' => F (s₂, t')) t)) -
      (∫ t in t₁..t₂, a (F (s₁, t)) (deriv (fun t' => F (s₁, t')) t)) := by
    rw [GreenRect.intervalIntegral_swap_of_continuousOn hs ht hP_cont]
    have hftc : ∀ t ∈ uIcc t₁ t₂,
        (∫ s in s₁..s₂, P (s, t)) =
        a (F (s₂, t)) (Dt (s₂, t)) - a (F (s₁, t)) (Dt (s₁, t)) := by
      intro t ht'
      rw [uIcc_of_le ht] at ht'
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs' => hP_deriv t ht' s (by rwa [uIcc_of_le hs] at hs')) (hP_int_s t ht')
    rw [intervalIntegral.integral_congr hftc]
    have ha2 : IntervalIntegrable (fun t => a (F (s₂, t)) (Dt (s₂, t))) volume t₁ t₂ := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le ht]
      exact (ha_cont.clm_apply hDt_cont).comp (continuousOn_const.prod continuousOn_id)
        (fun t ht' => ⟨⟨hs, le_rfl⟩, ht'⟩)
    have ha1 : IntervalIntegrable (fun t => a (F (s₁, t)) (Dt (s₁, t))) volume t₁ t₂ := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le ht]
      exact (ha_cont.clm_apply hDt_cont).comp (continuousOn_const.prod continuousOn_id)
        (fun t ht' => ⟨⟨le_rfl, hs⟩, ht'⟩)
    rw [intervalIntegral.integral_sub ha2 ha1]
    congr 1
    · refine intervalIntegral.integral_congr fun t ht' => ?_
      rw [uIcc_of_le ht] at ht'
      rw [hDt_eq (s₂, t) ⟨⟨hs, le_rfl⟩, ht'⟩]
    · refine intervalIntegral.integral_congr fun t ht' => ?_
      rw [uIcc_of_le ht] at ht'
      rw [hDt_eq (s₁, t) ⟨⟨le_rfl, hs⟩, ht'⟩]
  -- Evaluate `∫ s, ∫ t, Q` by FTC.
  have hQ_eval :
      (∫ s in s₁..s₂, ∫ t in t₁..t₂, Q (s, t)) =
      (∫ s in s₁..s₂, a (F (s, t₂)) (deriv (fun s' => F (s', t₂)) s)) -
      (∫ s in s₁..s₂, a (F (s, t₁)) (deriv (fun s' => F (s', t₁)) s)) := by
    have hftc : ∀ s ∈ uIcc s₁ s₂,
        (∫ t in t₁..t₂, Q (s, t)) =
        a (F (s, t₂)) (Ds (s, t₂)) - a (F (s, t₁)) (Ds (s, t₁)) := by
      intro s hs'
      rw [uIcc_of_le hs] at hs'
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht' => hQ_deriv s hs' t (by rwa [uIcc_of_le ht] at ht')) (hQ_int_t s hs')
    rw [intervalIntegral.integral_congr hftc]
    have ha2 : IntervalIntegrable (fun s => a (F (s, t₂)) (Ds (s, t₂))) volume s₁ s₂ := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hs]
      exact (ha_cont.clm_apply hDs_cont).comp (continuousOn_id.prod continuousOn_const)
        (fun s hs' => ⟨hs', ⟨ht, le_rfl⟩⟩)
    have ha1 : IntervalIntegrable (fun s => a (F (s, t₁)) (Ds (s, t₁))) volume s₁ s₂ := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hs]
      exact (ha_cont.clm_apply hDs_cont).comp (continuousOn_id.prod continuousOn_const)
        (fun s hs' => ⟨hs', ⟨le_rfl, ht⟩⟩)
    rw [intervalIntegral.integral_sub ha2 ha1]
    congr 1
    · refine intervalIntegral.integral_congr fun s hs' => ?_
      rw [uIcc_of_le hs] at hs'
      rw [hDs_eq (s, t₂) ⟨hs', ⟨ht, le_rfl⟩⟩]
    · refine intervalIntegral.integral_congr fun s hs' => ?_
      rw [uIcc_of_le hs] at hs'
      rw [hDs_eq (s, t₁) ⟨hs', ⟨le_rfl, ht⟩⟩]
  rw [hlhs, hP_eval, hQ_eval]

/-! ### Smoothness of vertex almost complex structure and chart derivative bound -/

section TargetStokes

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {n : ℕ}

/-- The vertex almost complex structure `σ.almostComplex (vertex v_idx)` is smooth on `TX`. -/
theorem vertexComplex_smooth (σ : AN.FloerHamiltonianSimplex M.symp n) (v_idx : Fin (n + 1)) :
    letI := M.symp.manifold
    ContMDiff 𝓘(ℝ, E).tangent 𝓘(ℝ, E).tangent ∞
      (fun p : TangentBundle 𝓘(ℝ, E) X =>
        (⟨p.1, (σ.almostComplex (AN.FloerSimplex.vertex v_idx)).endo p.1 p.2⟩ :
          TangentBundle 𝓘(ℝ, E) X)) := by
  letI := M.symp.manifold
  obtain ⟨F, hF_sm, hF_eq⟩ := σ.complex_smooth
  have hcomp : ContMDiff 𝓘(ℝ, E).tangent 𝓘(ℝ, E).tangent ∞
      (fun p : TangentBundle 𝓘(ℝ, E) X => F ((AN.FloerSimplex.vertex v_idx).val, p)) :=
    hF_sm.comp_contMDiff (contMDiff_const.prod_mk contMDiff_id)
      (fun p => ⟨(AN.FloerSimplex.vertex v_idx).property, Set.mem_univ p⟩)
  have hfun : (fun p : TangentBundle 𝓘(ℝ, E) X =>
      (⟨p.1, (σ.almostComplex (AN.FloerSimplex.vertex v_idx)).endo p.1 p.2⟩ :
        TangentBundle 𝓘(ℝ, E) X)) =
      fun p => F ((AN.FloerSimplex.vertex v_idx).val, p) :=
    funext fun ⟨x, w⟩ => (hF_eq (AN.FloerSimplex.vertex v_idx) x w).symm
  rw [hfun]
  exact hcomp

/-- Uniform bound on `‖deriv (t ↦ chartAt E p (u (s + t * I))) t‖` when `u (s + t * I)` lies in a
compact chart ball `N ⊆ (chartAt E p).target` and `rescaledFloerDensity u (s + t * I) ≤ B`. -/
theorem chart_dt_bound
    (σ : AN.FloerHamiltonianSimplex M.symp n) (v_idx : Fin (n + 1))
    (p : X) {N : Set E} (hN : IsCompact N) (hNt : N ⊆ (chartAt E p).target)
    (B : ℝ) (hB : 0 ≤ B) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (uC : ℂ → X) (s t : ℝ),
      IsRescaledFloerOn σ (vertexPath v_idx) 0 1 uC Set.univ →
      uC ((s : ℂ) + (t : ℂ) * Complex.I) ∈ (chartAt E p).source →
      chartAt E p (uC ((s : ℂ) + (t : ℂ) * Complex.I)) ∈ N →
      rescaledFloerDensity σ (vertexPath v_idx) 0 1 uC ((s : ℂ) + (t : ℂ) * Complex.I) ≤ B →
      ‖deriv (fun t' : ℝ => chartAt E p (uC ((s : ℂ) + (t' : ℂ) * Complex.I))) t‖ ≤ D := by
  letI := M.symp.manifold
  have hA := vertexComplex_smooth σ v_idx
  obtain ⟨Bf, cf, Lf, _, hcf, _, hcb⟩ :=
    chart_bounds (σ := M.symp) (A := σ.almostComplex (AN.FloerSimplex.vertex v_idx))
      (σ.tame (AN.FloerSimplex.vertex v_idx)) hA p hN hNt
  -- Bound the Hamiltonian vector field in chart `chartAt E p` on compact `N × [0, 1]`.
  let c := chartAt E p
  let XH_chart : E × ℝ → E := fun q =>
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (c.symm q.1)
      (AN.hamiltonianField M.symp
        (fun y => σ.hamiltonian (AN.FloerSimplex.vertex v_idx) y (q.2 : AN.FloerTime))
        (c.symm q.1))
  -- Show `XH_chart` is continuous on `N × [0, 1]` using `formCLM` nondegeneracy and `vertexHamiltonian.smooth`.
  have hXH_bd : ∃ M_H : ℝ, 0 ≤ M_H ∧ ∀ q ∈ N ×ˢ Icc (0 : ℝ) 1, ‖XH_chart q‖ ≤ M_H := by
    -- At every `q = (y, τ) ∈ N × [0, 1]`, `formCLM y (XH_chart q) w = d(H ∘ c.symm)(y, τ)(w, 0)`.
    -- In particular, taking `w = jCoord A p y (XH_chart q)`:
    -- `cf * ‖XH_chart q‖^2 ≤ formCLM y (XH_chart q) (jCoord A p y (XH_chart q)) = dH_chart(q)(jCoord ...)`
    -- `≤ ‖dH_chart(q)‖ * Lf * ‖XH_chart q‖`, so `‖XH_chart q‖ ≤ (Lf / cf) * ‖dH_chart(q)‖`!
    let Hchart : E × ℝ → ℝ := fun q =>
      σ.hamiltonian (AN.FloerSimplex.vertex v_idx) (c.symm q.1) (q.2 : AN.FloerTime)
    have hH_sm : ∀ q ∈ N ×ˢ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ Hchart q := by
      intro q hq
      have h1 : ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) ∞
          (fun r : E × ℝ => (c.symm r.1, r.2)) q := by
        have hcs : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (extChartAt 𝓘(ℝ, E) p).symm q.1 :=
          (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) p).contMDiffAt
            ((isOpen_extChartAt_target p).mem_nhds (by simpa [extChartAt_target] using hNt hq.1))
        exact (hcs.comp q contMDiffAt_fst).prod_mk contMDiffAt_snd
      have hcm := ((vertexHamiltonian σ v_idx).smooth.contMDiffAt).comp q h1
      simpa [extChartAt, Hchart, vertexHamiltonian] using (contMDiffAt_iff.mp hcm).2
    have hdH_cont : ContinuousOn (fun q => fderiv ℝ Hchart q) (N ×ˢ Icc (0 : ℝ) 1) :=
      fun q hq => ((hH_sm q hq).fderiv_right (m := 0) (by simp)).continuousAt.continuousWithinAt
    obtain ⟨MH0, hMH0⟩ := (hN.prod isCompact_Icc).exists_bound_of_continuousOn hdH_cont
    refine ⟨max (Lf * max MH0 0 / cf) 0, le_max_right _ _, fun q hq => ?_⟩
    set y := q.1
    set τ := q.2
    have hy : y ∈ c.target := hNt hq.1
    set v := XH_chart q
    have hcoerc := (hcb y hq.1).2 v
    set w := jCoord (σ.almostComplex (AN.FloerSimplex.vertex v_idx)) p y v
    have hfw : formCLM M.symp p y v w = fderiv ℝ Hchart q (w, (0 : ℝ)) := by
      rw [formCLM_eq M.symp p hy]
      have hds_v : dsymm p y v =
          AN.hamiltonianField M.symp
            (fun z => σ.hamiltonian (AN.FloerSimplex.vertex v_idx) z (τ : AN.FloerTime))
            (c.symm y) := by
        have h := dsymm_dchart (E := E) (c.map_target hy)
          (AN.hamiltonianField M.symp
            (fun z => σ.hamiltonian (AN.FloerSimplex.vertex v_idx) z (τ : AN.FloerTime))
            (c.symm y))
        rwa [c.right_inv hy] at h
      rw [hds_v, AN.hamiltonianField_spec]
      -- Identify `mfderiv H(·, τ) (c.symm y) (dsymm p y w)` with `fderiv ℝ Hchart (y, τ) (w, 0)`.
      let ι : E → E × ℝ := fun z => (z, τ)
      have hι_d : HasFDerivAt ι ((ContinuousLinearMap.id ℝ E).prod 0) y :=
        (hasFDerivAt_id y).prod (hasFDerivAt_const τ y)
      have hH_d : DifferentiableAt ℝ Hchart (y, τ) := (hH_sm q hq).differentiableAt (by simp)
      have hcomp1 : fderiv ℝ (Hchart ∘ ι) y =
          (fderiv ℝ Hchart (y, τ)).comp ((ContinuousLinearMap.id ℝ E).prod 0) :=
        (hH_d.hasFDerivAt.comp y hι_d).fderiv
      have hHy_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ)
          (fun z => σ.hamiltonian (AN.FloerSimplex.vertex v_idx) z (τ : AN.FloerTime)) (c.symm y) :=
        ((vertexHamiltonian σ v_idx).smooth.contMDiffAt.comp (c.symm y)
          (contMDiffAt_id.prod_mk contMDiffAt_const)).mdifferentiableAt (by simp)
      have hcs_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm y :=
        mdifferentiableAt_atlas_symm (chart_mem_atlas E p) hy
      have hcomp2 := mfderiv_comp y
        (g := fun z => σ.hamiltonian (AN.FloerSimplex.vertex v_idx) z (τ : AN.FloerTime))
        (f := c.symm) hHy_md hcs_md
      have hstep : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ)
          ((fun z => σ.hamiltonian (AN.FloerSimplex.vertex v_idx) z (τ : AN.FloerTime)) ∘ c.symm) y w =
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ)
            (fun z => σ.hamiltonian (AN.FloerSimplex.vertex v_idx) z (τ : AN.FloerTime))
            (c.symm y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm y w) :=
        DFunLike.congr_fun hcomp2 w
      change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ)
          (fun z => σ.hamiltonian (AN.FloerSimplex.vertex v_idx) z (τ : AN.FloerTime))
          (c.symm y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm y w) = _
      rw [← hstep]
      change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (Hchart ∘ ι) y w = _
      rw [mfderiv_eq_fderiv, hcomp1]
      rfl
    have hnorm_w : ‖w‖ ≤ Lf * ‖v‖ := hcoerc.2
    have hbd1 : cf * ‖v‖ ^ 2 ≤ ‖fderiv ℝ Hchart q‖ * (Lf * ‖v‖) := by
      calc cf * ‖v‖ ^ 2 ≤ formCLM M.symp p y v w := hcoerc.1
        _ = fderiv ℝ Hchart q (w, (0 : ℝ)) := hfw
        _ ≤ ‖fderiv ℝ Hchart q (w, (0 : ℝ))‖ := le_abs_self _
        _ ≤ ‖fderiv ℝ Hchart q‖ * ‖(w, (0 : ℝ))‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖fderiv ℝ Hchart q‖ * ‖w‖ := by simp [Prod.norm_def]
        _ ≤ ‖fderiv ℝ Hchart q‖ * (Lf * ‖v‖) :=
            mul_le_mul_of_nonneg_left hnorm_w (norm_nonneg _)
    have hbd2 : cf * ‖v‖ ^ 2 ≤ max MH0 0 * (Lf * ‖v‖) :=
      hbd1.trans (mul_le_mul_of_nonneg_right ((hMH0 q hq).trans (le_max_left _ _)) (by positivity))
    by_cases hv0 : ‖v‖ = 0
    · rw [hv0]; exact le_max_right _ _
    · have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv0)
      have hbd3 : cf * ‖v‖ ≤ Lf * max MH0 0 := by nlinarith
      exact ((le_div_iff₀' hcf).mpr hbd3).trans (le_max_left _ _)
  obtain ⟨M_H, hMH_nn, hMH⟩ := hXH_bd
  refine ⟨Real.sqrt (2 * B / cf) + (1 / (2 * Real.pi)) * M_H, by positivity,
    fun uC s t hFl hu_src hu_N hdens => ?_⟩
  set w₀ : ℂ := (s : ℂ) + (t : ℂ) * Complex.I
  set y : E := c (uC w₀)
  have hy : y ∈ c.target := hNt hu_N
  -- Express `deriv (t' ↦ c (uC (s + t' * I))) t` as `dchart p (uC w₀) (∂_t uC w₀)`.
  have hdt_eq : deriv (fun t' : ℝ => c (uC ((s : ℂ) + (t' : ℂ) * Complex.I))) t =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (uC w₀) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC w₀ Complex.I) := by
    let ι : ℝ → ℂ := fun t' => (s : ℂ) + (t' : ℂ) * Complex.I
    have hι_d : HasDerivAt ι Complex.I t := by
      have h1 : HasDerivAt (fun t' : ℝ => (t' : ℂ) * Complex.I) Complex.I t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I
      exact h1.const_add (s : ℂ)
    have hι_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ι t := hι_d.differentiableAt.mdifferentiableAt
    have hu_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC w₀ :=
      (hFl.1.contMDiffAt (isOpen_univ.mem_nhds (Set.mem_univ _))).mdifferentiableAt (by simp)
    have hc_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) c (uC w₀) :=
      mdifferentiableAt_atlas (chart_mem_atlas E p) hu_src
    have h1 := mfderiv_comp t (g := c) (f := uC ∘ ι) hc_md (hu_md.comp t hι_md)
    have h2 := mfderiv_comp t (g := uC) (f := ι) hu_md hι_md
    have hι1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ι t (1 : ℝ) = Complex.I := by
      rw [mfderiv_eq_fderiv]
      change fderiv ℝ ι t (1 : ℝ) = Complex.I
      rw [fderiv_deriv]; exact hι_d.deriv
    have h3 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (c ∘ (uC ∘ ι)) t (1 : ℝ) =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (uC w₀) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (uC ∘ ι) t (1 : ℝ)) :=
      DFunLike.congr_fun h1 (1 : ℝ)
    have h4 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (uC ∘ ι) t (1 : ℝ) =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC w₀ Complex.I := by
      have h4' : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (uC ∘ ι) t (1 : ℝ) =
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC w₀ (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ι t (1 : ℝ)) :=
        DFunLike.congr_fun h2 (1 : ℝ)
      rwa [hι1] at h4'
    have h5 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (c ∘ (uC ∘ ι)) t (1 : ℝ) =
        deriv (fun t' : ℝ => c (uC ((s : ℂ) + (t' : ℂ) * Complex.I))) t := by
      rw [mfderiv_eq_fderiv]
      change fderiv ℝ (c ∘ (uC ∘ ι)) t (1 : ℝ) =
        deriv (fun t' : ℝ => c (uC ((s : ℂ) + (t' : ℂ) * Complex.I))) t
      rw [fderiv_deriv]; rfl
    rw [← h5, h3, h4]
  -- Decompose `dchart (∂_t uC) = dchart (∂_t uC - (1/2π) X_H) + (1/2π) dchart X_H`.
  set τ₀ := (AddCircle.equivIco (1 : ℝ) 0 ((t / (2 * Real.pi) : ℝ) : AN.FloerTime)).val
  have hτ₀_ico : τ₀ ∈ Ico (0 : ℝ) (0 + 1) :=
    (AddCircle.equivIco (1 : ℝ) 0 ((t / (2 * Real.pi) : ℝ) : AN.FloerTime)).property
  have hτ₀_icc : τ₀ ∈ Icc (0 : ℝ) 1 := ⟨hτ₀_ico.1, by linarith [hτ₀_ico.2]⟩
  have hτ₀_coe : (τ₀ : AN.FloerTime) = ((t / (2 * Real.pi) : ℝ) : AN.FloerTime) :=
    (AddCircle.equivIco (1 : ℝ) 0).symm_apply_apply _
  set XH := AN.hamiltonianField M.symp
    (fun z => σ.hamiltonian (AN.FloerSimplex.vertex v_idx) z ((t / (2 * Real.pi) : ℝ) : AN.FloerTime))
    (uC w₀)
  set vt := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC w₀ Complex.I - (1 / (2 * Real.pi)) • XH
  set vt_c : E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (uC w₀) vt
  set XH_c : E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (uC w₀) XH
  have hsplit : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (uC w₀) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC w₀ Complex.I) =
      vt_c + (1 / (2 * Real.pi)) • XH_c := by
    simp only [vt_c, XH_c, vt, map_sub, _root_.map_smul, sub_add_cancel]
  have hXH_c_eq : XH_c = XH_chart (y, τ₀) := by
    dsimp only [XH_c, XH_chart, XH]
    rw [c.left_inv hu_src, hτ₀_coe]
  have hXH_c_bd : ‖XH_c‖ ≤ M_H := by
    rw [hXH_c_eq]; exact hMH (y, τ₀) ⟨hu_N, hτ₀_icc⟩
  -- Bound `‖vt_c‖ ≤ √(2 B / cf)` from `cf * ‖vt_c‖^2 ≤ ω(vt, J vt) ≤ 2 * density ≤ 2 B`.
  have hvt_ω : formCLM M.symp p y vt_c
      (jCoord (σ.almostComplex (AN.FloerSimplex.vertex v_idx)) p y vt_c) =
      M.symp.omega (uC w₀) vt
        ((σ.almostComplex (AN.FloerSimplex.vertex v_idx)).endo (uC w₀) vt) := by
    rw [formCLM_eq M.symp p hy]
    have hds_vt : dsymm p y vt_c = vt := by
      have h := dsymm_dchart (E := E) hu_src vt
      exact h
    have hds_J : dsymm p y (jCoord (σ.almostComplex (AN.FloerSimplex.vertex v_idx)) p y vt_c) =
        (σ.almostComplex (AN.FloerSimplex.vertex v_idx)).endo (uC w₀) vt := by
      have h := dsymm_dchart (E := E) (c.map_target hy)
        (show E from (σ.almostComplex (AN.FloerSimplex.vertex v_idx)).endo (c.symm y) (dsymm p y vt_c))
      rw [c.right_inv hy] at h
      change dsymm p y (dchart p (c.symm y)
        ((σ.almostComplex (AN.FloerSimplex.vertex v_idx)).endo (c.symm y) (dsymm p y vt_c))) = _
      rw [h, c.left_inv hu_src, hds_vt]
    rw [hds_vt, hds_J, c.left_inv hu_src]
  have hvt_le_2B : M.symp.omega (uC w₀) vt
      ((σ.almostComplex (AN.FloerSimplex.vertex v_idx)).endo (uC w₀) vt) ≤ 2 * B := by
    have hvs_nn : 0 ≤ M.symp.omega (uC w₀) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC w₀ (1 : ℂ))
        ((σ.almostComplex (AN.FloerSimplex.vertex v_idx)).endo (uC w₀)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC w₀ (1 : ℂ))) := by
      set ξ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC w₀ (1 : ℂ)
      by_cases hξ : ξ = 0
      · simp [hξ]
      · exact (σ.tame (AN.FloerSimplex.vertex v_idx) (uC w₀) ξ hξ).le
    unfold rescaledFloerDensity at hdens
    dsimp only [vertexPath] at hdens
    have hw_im : (0 + 1 * w₀.im) / (2 * Real.pi) = t / (2 * Real.pi) := by simp [w₀]
    simp only [hw_im] at hdens
    change (M.symp.omega (uC w₀) _ _ + M.symp.omega (uC w₀) vt _) / 2 ≤ B at hdens
    linarith
  have hvt_norm : ‖vt_c‖ ≤ Real.sqrt (2 * B / cf) := by
    have h1 : cf * ‖vt_c‖ ^ 2 ≤ 2 * B := by
      calc cf * ‖vt_c‖ ^ 2
          ≤ formCLM M.symp p y vt_c
              (jCoord (σ.almostComplex (AN.FloerSimplex.vertex v_idx)) p y vt_c) :=
            ((hcb y hu_N).2 vt_c).1
        _ = M.symp.omega (uC w₀) vt
              ((σ.almostComplex (AN.FloerSimplex.vertex v_idx)).endo (uC w₀) vt) := hvt_ω
        _ ≤ 2 * B := hvt_le_2B
    have h2 : ‖vt_c‖ ^ 2 ≤ 2 * B / cf := (le_div_iff₀' hcf).mpr h1
    exact Real.le_sqrt_of_sq_le h2
  rw [hdt_eq, hsplit]
  calc ‖vt_c + (1 / (2 * Real.pi)) • XH_c‖
      ≤ ‖vt_c‖ + ‖(1 / (2 * Real.pi)) • XH_c‖ := norm_add_le _ _
    _ = ‖vt_c‖ + (1 / (2 * Real.pi)) * ‖XH_c‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    _ ≤ Real.sqrt (2 * B / cf) + (1 / (2 * Real.pi)) * M_H :=
        add_le_add hvt_norm (mul_le_mul_of_nonneg_left hXH_c_bd (by positivity))

/-! ### Main tubular rigidity theorem -/

/-- A whole-line `2π`-periodic autonomous Floer solution with finite energy that remains in a
small metric tube around `γ.angleLoop` and converges uniformly to `γ.angleLoop` at `±∞` must
have zero energy and equal `γ.angleLoop` everywhere. -/
theorem wholeLine_in_tube_eq_orbit
    {σ : AN.FloerHamiltonianSimplex M.symp n} {v_idx : Fin (n + 1)}
    (hMV : MeanValueProp σ)
    (d : MetricSpace X) (hd : d.toUniformSpace.toTopologicalSpace = ‹TopologicalSpace X›) :
    ∃ r_tube : ℝ, 0 < r_tube ∧ ∀ (γ : UncappedOrbit σ v_idx) (v : AN.Cylinder → X),
      IsRescaledFloerOn σ (vertexPath v_idx) 0 1
        (fun w => v ((w.im : AN.AngleCircle), w.re)) Set.univ →
      rescaledFloerEnergy σ (vertexPath v_idx) 0 1
        (fun w => v ((w.im : AN.AngleCircle), w.re)) (fundStrip Set.univ) < ⊤ →
      (∀ (s : ℝ) (t : AN.AngleCircle), @dist X d.toDist (v (t, s)) (γ.angleLoop t) < r_tube) →
      (∀ ε : ℝ, 0 < ε → ∀ᶠ s in atTop, ∀ t : AN.AngleCircle,
        @dist X d.toDist (v (t, s)) (γ.angleLoop t) < ε) →
      (∀ ε : ℝ, 0 < ε → ∀ᶠ s in atBot, ∀ t : AN.AngleCircle,
        @dist X d.toDist (v (t, s)) (γ.angleLoop t) < ε) →
      ∀ (s : ℝ) (t : AN.AngleCircle), v (t, s) = γ.angleLoop t := by
  cases hd
  have hd : d.toUniformSpace.toTopologicalSpace = d.toUniformSpace.toTopologicalSpace := rfl
  letI := M.compact
  letI := M.hausdorff
  letI := M.symp.manifold
  letI : MetricSpace X := d
  have hcomp_d : @CompactSpace X d.toUniformSpace.toTopologicalSpace := M.compact
  obtain ⟨g, _⟩ := Mesh.exists_good E X 1 zero_lt_one
  set r_tube : ℝ := min (g.δ₁ / 3) (min (g.δ / 3) (g.ℓ / 3))
  have hr_tube_pos : 0 < r_tube :=
    lt_min (by linarith [g.δ₁pos]) (lt_min (by linarith [g.δpos]) (by linarith [g.ℓpos]))
  refine ⟨r_tube, hr_tube_pos, fun γ v hFl hEfin htube hlim_pos hlim_neg => ?_⟩
  let vC : ℂ → X := fun w => v ((w.im : AN.AngleCircle), w.re)
  have hvC_per : ∀ w : ℂ, vC (w + (2 * Real.pi : ℝ) * Complex.I) = vC w := by
    intro w
    simp only [vC, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
      Complex.mul_im, zero_add]
    congr 2
    exact AddCircle.coe_add_period (2 * Real.pi) w.im
  -- Step 1: Uniform bound on `rescaledFloerDensity` for `|s| ≥ S_mv` using `MeanValueProp`.
  obtain ⟨δ_mv, C_mv, hδ_mv, hC_mv, hmv⟩ := hMV
  -- Tail energy of `vC` on `Ioi R` and `Iio (-R)` tends to `0`.
  have htail_pos : ∃ S_p : ℝ, ∀ s ≥ S_p, ∀ t : ℝ,
      rescaledFloerDensity σ (vertexPath v_idx) 0 1 vC ((s : ℂ) + (t : ℂ) * Complex.I) ≤
        C_mv * (δ_mv / (1 / 2 : ℝ) ^ 2 + 1 ^ 2) := by
    have hcont : ContinuousOn (rescaledFloerDensity σ (vertexPath v_idx) 0 1 vC) Set.univ :=
      rescaledFloerDensity_continuousOn isOpen_univ hFl
    -- Use dominated convergence on `fundStrip (Ioi R)`.
    let f : ℝ × ℝ → ℝ≥0∞ := fun q => ENNReal.ofReal
      (rescaledFloerDensity σ (vertexPath v_idx) 0 1 vC ((q.2 : ℂ) + (q.1 : ℂ) * Complex.I))
    have hf_meas : AEMeasurable f (volume.restrict (Ico (0 : ℝ) (2 * Real.pi) ×ˢ Ioi 0)) := by
      have hmap : Continuous (fun q : ℝ × ℝ => (q.2 : ℂ) + (q.1 : ℂ) * Complex.I) :=
        (Complex.continuous_ofReal.comp continuous_snd).add
          ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const)
      exact (ENNReal.continuous_ofReal.comp ((continuous_iff_continuousOn_univ.mpr hcont).comp hmap)).aemeasurable
    have hE_eq : ∀ S : Set ℝ, MeasurableSet S →
        ∫⁻ q in Ico (0 : ℝ) (2 * Real.pi) ×ˢ S, f q =
        rescaledFloerEnergy σ (vertexPath v_idx) 0 1 vC (fundStrip S) := by
      intro S hS
      let e : ℝ × ℝ ≃ᵐ ℂ := (MeasurableEquiv.prodComm).trans Complex.equivRealProdCLM.toHomeomorph.toMeasurableEquiv.symm
      have he_apply : ∀ q : ℝ × ℝ, e q = (q.2 : ℂ) + (q.1 : ℂ) * Complex.I := by
        rintro ⟨t, s⟩; apply Complex.ext <;> (simp [e]; rfl)
      have he_mp : MeasurePreserving e volume volume := by
        convert measurePreserving_tsToComplex using 1; funext q; exact he_apply q
      have hpre : e ⁻¹' fundStrip S = Ico (0 : ℝ) (2 * Real.pi) ×ˢ S := by
        ext ⟨t, s⟩; simp [fundStrip, he_apply, and_comm]
      unfold rescaledFloerEnergy
      rw [← he_mp.setLIntegral_comp_preimage_emb e.measurableEmbedding _ (fundStrip S), hpre]
      refine setLIntegral_congr_fun (measurableSet_Ico.prod hS) (ae_of_all _ fun q _ => ?_)
      simp [f, he_apply]
    have hfin0 : ∫⁻ q in Ico (0 : ℝ) (2 * Real.pi) ×ˢ Ioi 0, f q < ⊤ := by
      rw [hE_eq _ measurableSet_Ioi]
      unfold rescaledFloerEnergy at hEfin ⊢
      exact (lintegral_mono_set (t := fundStrip Set.univ) (fun w hw => ⟨Set.mem_univ _, hw.2⟩)).trans_lt hEfin
    have htend := tendsto_tail_lintegral_atTop hf_meas hfin0
    rw [ENNReal.tendsto_nhds_zero] at htend
    obtain ⟨R₁, hR₁⟩ := Filter.eventually_atTop.mp (htend (ENNReal.ofReal (δ_mv / 2))
      (ENNReal.ofReal_pos.mpr (half_pos hδ_mv)))
    refine ⟨R₁ + 1, fun s hs t => ?_⟩
    set z : ℂ := (s : ℂ) + (t : ℂ) * Complex.I
    have hfl_b : IsRescaledFloerOn σ (vertexPath v_idx) 0 1 vC (Metric.ball z (1 / 2)) :=
      ⟨hFl.1.mono (Set.subset_univ _), fun w _ => hFl.2 w (Set.mem_univ _)⟩
    have hen_b : rescaledFloerEnergy σ (vertexPath v_idx) 0 1 vC (Metric.ball z (1 / 2)) ≤
        ENNReal.ofReal δ_mv := by
      have h1 := rescaledFloerEnergy_ball_le_two_fundStrip (M := M) (σ := σ) (v := v_idx)
        hvC_per (hFl.1.mono (Set.subset_univ _))
        (a := R₁) (b := s + 1) (z := z) (ρ := 1 / 2) (by norm_num) (by norm_num)
        (by simp [z]; linarith) (by simp [z]; linarith)
      have h2 : rescaledFloerEnergy σ (vertexPath v_idx) 0 1 vC (fundStrip (Ioo R₁ (s + 1))) ≤
          ENNReal.ofReal (δ_mv / 2) := by
        rw [← hE_eq _ measurableSet_Ioo]
        exact (lintegral_mono_set (Set.prod_mono_right (fun x hx => hx.1))).trans (hR₁ R₁ le_rfl)
      calc rescaledFloerEnergy σ (vertexPath v_idx) 0 1 vC (Metric.ball z (1 / 2))
          ≤ 2 * ENNReal.ofReal (δ_mv / 2) := h1.trans (mul_le_mul_left' h2 2)
        _ = ENNReal.ofReal δ_mv := by
            rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
            congr 1; ring
    have hbd := hmv (vertexPath v_idx) 0 1 (isRescaledMorsePath_vertexPath v_idx) vC z (1 / 2)
      (by norm_num) (by norm_num) hfl_b hen_b
    have htr : (rescaledFloerEnergy σ (vertexPath v_idx) 0 1 vC (Metric.ball z (1 / 2))).toReal ≤ δ_mv :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hen_b).trans (le_of_eq (ENNReal.toReal_ofReal hδ_mv.le))
    calc rescaledFloerDensity σ (vertexPath v_idx) 0 1 vC z
        ≤ C_mv * ((rescaledFloerEnergy σ (vertexPath v_idx) 0 1 vC (Metric.ball z (1 / 2))).toReal /
            (1 / 2 : ℝ) ^ 2 + 1 ^ 2) := hbd
      _ ≤ C_mv * (δ_mv / (1 / 2 : ℝ) ^ 2 + 1 ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ hC_mv.le
          have := div_le_div_of_nonneg_right htr (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ 2)
          linarith
  have htail_neg : ∃ S_n : ℝ, ∀ s ≤ S_n, ∀ t : ℝ,
      rescaledFloerDensity σ (vertexPath v_idx) 0 1 vC ((s : ℂ) + (t : ℂ) * Complex.I) ≤
        C_mv * (δ_mv / (1 / 2 : ℝ) ^ 2 + 1 ^ 2) := by
    have hcont : ContinuousOn (rescaledFloerDensity σ (vertexPath v_idx) 0 1 vC) Set.univ :=
      rescaledFloerDensity_continuousOn isOpen_univ hFl
    let f : ℝ × ℝ → ℝ≥0∞ := fun q => ENNReal.ofReal
      (rescaledFloerDensity σ (vertexPath v_idx) 0 1 vC ((q.2 : ℂ) + (q.1 : ℂ) * Complex.I))
    have hf_meas : AEMeasurable f (volume.restrict (Ico (0 : ℝ) (2 * Real.pi) ×ˢ Iio 0)) := by
      have hmap : Continuous (fun q : ℝ × ℝ => (q.2 : ℂ) + (q.1 : ℂ) * Complex.I) :=
        (Complex.continuous_ofReal.comp continuous_snd).add
          ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const)
      exact (ENNReal.continuous_ofReal.comp ((continuous_iff_continuousOn_univ.mpr hcont).comp hmap)).aemeasurable
    have hE_eq : ∀ S : Set ℝ, MeasurableSet S →
        ∫⁻ q in Ico (0 : ℝ) (2 * Real.pi) ×ˢ S, f q =
        rescaledFloerEnergy σ (vertexPath v_idx) 0 1 vC (fundStrip S) := by
      intro S hS
      let e : ℝ × ℝ ≃ᵐ ℂ := (MeasurableEquiv.prodComm).trans Complex.equivRealProdCLM.toHomeomorph.toMeasurableEquiv.symm
      have he_apply : ∀ q : ℝ × ℝ, e q = (q.2 : ℂ) + (q.1 : ℂ) * Complex.I := by
        rintro ⟨t, s⟩; apply Complex.ext <;> (simp [e]; rfl)
      have he_mp : MeasurePreserving e volume volume := by
        convert measurePreserving_tsToComplex using 1; funext q; exact he_apply q
      have hpre : e ⁻¹' fundStrip S = Ico (0 : ℝ) (2 * Real.pi) ×ˢ S := by
        ext ⟨t, s⟩; simp [fundStrip, he_apply, and_comm]
      unfold rescaledFloerEnergy
      rw [← he_mp.setLIntegral_comp_preimage_emb e.measurableEmbedding _ (fundStrip S), hpre]
      refine setLIntegral_congr_fun (measurableSet_Ico.prod hS) (ae_of_all _ fun q _ => ?_)
      simp [f, he_apply]
    have hfin0 : ∫⁻ q in Ico (0 : ℝ) (2 * Real.pi) ×ˢ Iio 0, f q < ⊤ := by
      rw [hE_eq _ measurableSet_Iio]
      unfold rescaledFloerEnergy at hEfin ⊢
      exact (lintegral_mono_set (t := fundStrip Set.univ) (fun w hw => ⟨Set.mem_univ _, hw.2⟩)).trans_lt hEfin
    have htend := tendsto_tail_lintegral_atBot hf_meas hfin0
    rw [ENNReal.tendsto_nhds_zero] at htend
    obtain ⟨R₁, hR₁⟩ := Filter.eventually_atBot.mp (htend (ENNReal.ofReal (δ_mv / 2))
      (ENNReal.ofReal_pos.mpr (half_pos hδ_mv)))
    refine ⟨R₁ - 1, fun s hs t => ?_⟩
    set z : ℂ := (s : ℂ) + (t : ℂ) * Complex.I
    have hfl_b : IsRescaledFloerOn σ (vertexPath v_idx) 0 1 vC (Metric.ball z (1 / 2)) :=
      ⟨hFl.1.mono (Set.subset_univ _), fun w _ => hFl.2 w (Set.mem_univ _)⟩
    have hen_b : rescaledFloerEnergy σ (vertexPath v_idx) 0 1 vC (Metric.ball z (1 / 2)) ≤
        ENNReal.ofReal δ_mv := by
      have h1 := rescaledFloerEnergy_ball_le_two_fundStrip (M := M) (σ := σ) (v := v_idx) hvC_per (hFl.1.mono (Set.subset_univ _))
        (a := s - 1) (b := R₁) (z := z) (ρ := 1 / 2) (by norm_num) (by norm_num)
        (by simp [z]; linarith) (by simp [z]; linarith)
      have h2 : rescaledFloerEnergy σ (vertexPath v_idx) 0 1 vC (fundStrip (Ioo (s - 1) R₁)) ≤
          ENNReal.ofReal (δ_mv / 2) := by
        rw [← hE_eq _ measurableSet_Ioo]
        exact (lintegral_mono_set (Set.prod_mono_right (fun x hx => hx.2))).trans (hR₁ R₁ le_rfl)
      calc rescaledFloerEnergy σ (vertexPath v_idx) 0 1 vC (Metric.ball z (1 / 2))
          ≤ 2 * ENNReal.ofReal (δ_mv / 2) := h1.trans (mul_le_mul_left' h2 2)
        _ = ENNReal.ofReal δ_mv := by
            rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
            congr 1; ring
    have hbd := hmv (vertexPath v_idx) 0 1 (isRescaledMorsePath_vertexPath v_idx) vC z (1 / 2)
      (by norm_num) (by norm_num) hfl_b hen_b
    have htr : (rescaledFloerEnergy σ (vertexPath v_idx) 0 1 vC (Metric.ball z (1 / 2))).toReal ≤ δ_mv :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hen_b).trans (le_of_eq (ENNReal.toReal_ofReal hδ_mv.le))
    calc rescaledFloerDensity σ (vertexPath v_idx) 0 1 vC z
        ≤ C_mv * ((rescaledFloerEnergy σ (vertexPath v_idx) 0 1 vC (Metric.ball z (1 / 2))).toReal /
            (1 / 2 : ℝ) ^ 2 + 1 ^ 2) := hbd
      _ ≤ C_mv * (δ_mv / (1 / 2 : ℝ) ^ 2 + 1 ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ hC_mv.le
          have := div_le_div_of_nonneg_right htr (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ 2)
          linarith
  obtain ⟨S_p, hS_p⟩ := htail_pos
  obtain ⟨S_n, hS_n⟩ := htail_neg
  set B_dens : ℝ := C_mv * (δ_mv / (1 / 2 : ℝ) ^ 2 + 1 ^ 2)
  have hB_nn : 0 ≤ B_dens := by positivity
  -- Step 2: Partition `[0, 2π]` into `K` equal steps so `γ` moves `< r_tube` per step.
  have hγ_cont : Continuous (fun t : ℝ => γ.angleLoop (t : AN.AngleCircle)) := by
    have h1 : Continuous (fun t : ℝ => γ.loop (t : AN.FloerTime)) := γ.smooth.continuous
    have h2 : (fun t : ℝ => γ.angleLoop (t : AN.AngleCircle)) =
        fun t : ℝ => γ.loop ((t / (2 * Real.pi) : ℝ) : AN.FloerTime) := by
      funext t; dsimp only [UncappedOrbit.angleLoop]; congr 1
      apply AN.unitCircleToAngle.injective; rw [AddEquiv.apply_symm_apply, AN.unitCircleToAngle_mk]
      rw [mul_div_cancel₀ _ (by positivity : (2 * Real.pi : ℝ) ≠ 0)]
    rw [h2]
    exact h1.comp (continuous_id.div_const _)
  have hγ_unif : UniformContinuousOn (fun t : ℝ => γ.angleLoop (t : AN.AngleCircle))
      (Icc 0 (2 * Real.pi)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hγ_cont.continuousOn
  obtain ⟨δ_t, hδ_t_pos, hδ_t⟩ := Metric.uniformContinuousOn_iff.mp hγ_unif r_tube hr_tube_pos
  obtain ⟨K, hK_gt⟩ := exists_nat_gt (2 * Real.pi / δ_t)
  have hK_pos : 0 < K := by
    by_contra h; push_neg at h
    have hK0 : K = 0 := Nat.le_zero.mp h
    rw [hK0] at hK_gt; simp at hK_gt
    have : 0 < 2 * Real.pi / δ_t := by positivity
    linarith
  let tPt : ℕ → ℝ := fun j => (j : ℝ) * (2 * Real.pi / K)
  let yPt : ℕ → X := fun j => γ.angleLoop ((tPt j : ℝ) : AN.AngleCircle)
  have ht_step : 2 * Real.pi / K < δ_t := by
    have hKr : (0 : ℝ) < K := Nat.cast_pos.mpr hK_pos
    have h1 := (div_lt_iff₀ hδ_t_pos).mp hK_gt
    exact (div_lt_iff₀ hKr).mpr (by linarith)
  have ht_mono : ∀ j : ℕ, tPt j ≤ tPt (j + 1) := by
    intro j
    dsimp only [tPt]
    push_cast
    nlinarith [div_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi) (Nat.cast_nonneg (α := ℝ) K)]
  have ht_le : ∀ j ≤ K, tPt j ∈ Icc (0 : ℝ) (2 * Real.pi) := by
    intro j hj
    have hKr : (0 : ℝ) < K := Nat.cast_pos.mpr hK_pos
    refine ⟨by positivity, ?_⟩
    dsimp only [tPt]
    rw [mul_div_assoc', div_le_iff₀ hKr]
    have : (j : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hj
    nlinarith [Real.pi_pos]
  have hy_step : ∀ j < K, ∀ t ∈ Icc (tPt j) (tPt (j + 1)),
      dist (γ.angleLoop (t : AN.AngleCircle)) (yPt j) < r_tube := by
    intro j hj t ht
    have ht_icc : t ∈ Icc (0 : ℝ) (2 * Real.pi) :=
      ⟨le_trans (ht_le j hj.le).1 ht.1, le_trans ht.2 (ht_le (j + 1) hj).2⟩
    have hdist_t : dist t (tPt j) < δ_t := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
      have hsub : tPt (j + 1) - tPt j = 2 * Real.pi / K := by
        dsimp only [tPt]; push_cast; ring
      linarith [ht.2]
    exact hδ_t t ht_icc (tPt j) (ht_le j hj.le) hdist_t
  have hv_near : ∀ j < K, ∀ s : ℝ, ∀ t ∈ Icc (tPt j) (tPt (j + 1)),
      dist (vC ((s : ℂ) + (t : ℂ) * Complex.I)) (yPt j) < 2 * r_tube := by
    intro j hj s t ht
    calc dist (vC ((s : ℂ) + (t : ℂ) * Complex.I)) (yPt j)
        ≤ dist (vC ((s : ℂ) + (t : ℂ) * Complex.I)) (γ.angleLoop (t : AN.AngleCircle)) +
          dist (γ.angleLoop (t : AN.AngleCircle)) (yPt j) := dist_triangle _ _ _
      _ < r_tube + r_tube := add_lt_add (by simpa [vC] using htube s (t : AN.AngleCircle)) (hy_step j hj t ht)
      _ = 2 * r_tube := by ring
  have h2r_lt_δ₁ : 2 * r_tube < g.δ₁ := by linarith [min_le_left (g.δ₁ / 3) (min (g.δ / 3) (g.ℓ / 3)), g.δ₁pos]
  have h2r_lt_ℓ : 2 * r_tube < g.ℓ := by
    have := (min_le_right (g.δ₁ / 3) _).trans (min_le_right (g.δ / 3) (g.ℓ / 3))
    linarith [g.ℓpos]
  have hr_lt_δ : r_tube < g.δ := by
    have := (min_le_right (g.δ₁ / 3) _).trans (min_le_left (g.δ / 3) (g.ℓ / 3))
    linarith [g.δpos]
  -- Step 3: For each `j < K`, show the horizontal edge integral at `s = ±S` converges to the orbit integral.
  have hhoriz : ∀ j < K,
      Tendsto (fun S : ℝ =>
        (∫ t in tPt j..tPt (j + 1),
          one M (g.idx (yPt j)) (chartAt E (g.idx (yPt j)) (vC ((S : ℂ) + (t : ℂ) * Complex.I)))
            (deriv (fun t' : ℝ => chartAt E (g.idx (yPt j)) (vC ((S : ℂ) + (t' : ℂ) * Complex.I))) t)) -
        (∫ t in tPt j..tPt (j + 1),
          one M (g.idx (yPt j)) (chartAt E (g.idx (yPt j)) (vC (((-S : ℝ) : ℂ) + (t : ℂ) * Complex.I)))
            (deriv (fun t' : ℝ => chartAt E (g.idx (yPt j)) (vC (((-S : ℝ) : ℂ) + (t' : ℂ) * Complex.I))) t)))
        atTop (𝓝 0) := by
    intro j hj
    set y := yPt j
    set p := g.idx y
    set c := chartAt E p
    set N : Set E := Metric.closedBall (c p) (g.r p / 2)
    have hN_comp : IsCompact N := by
      haveI : ProperSpace E := properSpace_of_fd E
      exact isCompact_closedBall _ _
    have hN_sub : N ⊆ Bx g y :=
      Metric.closedBall_subset_ball (half_lt_self (g.rpos p))
    have hN_tgt : N ⊆ c.target := hN_sub.trans (Bx_target g y)
    -- Uniform bounds on `one M p`, `form M p`, and `∂_t (c ∘ vC)` on `N`.
    have hone_cont : ContinuousOn (one M p) N :=
      fun x hx => (one_smooth M g y (hN_sub hx)).continuousAt.continuousWithinAt
    obtain ⟨B1, hB1⟩ := hN_comp.exists_bound_of_continuousOn hone_cont
    obtain ⟨B2, hB2⟩ : ∃ B2 : ℝ, ∀ x ∈ N, ‖form M p x‖ ≤ B2 :=
      hN_comp.exists_bound_of_continuousOn (by convert (form_smooth M p).continuousOn.mono hN_tgt)
    obtain ⟨Dv, hDv_nn, hDv⟩ := chart_dt_bound σ v_idx p hN_comp hN_tgt B_dens hB_nn
    -- Orbit segment derivative bound on `[tPt j, tPt (j + 1)]`.
    let γc : ℝ → E := fun t => c (γ.angleLoop (t : AN.AngleCircle))
    have hγc_sm : ∀ t ∈ Icc (tPt j) (tPt (j + 1)), ContDiffAt ℝ ∞ γc t := by
      intro t ht
      have hdist : dist (γ.angleLoop (t : AN.AngleCircle)) y < g.ℓ :=
        lt_trans (hy_step j hj t ht) (by linarith [h2r_lt_ℓ, hr_tube_pos])
      have hsrc : γ.angleLoop (t : AN.AngleCircle) ∈ c.source := (g.near y _ hdist).1
      have h1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun t' : ℝ => γ.angleLoop (t' : AN.AngleCircle)) := by
        have heq : (fun t' : ℝ => γ.angleLoop (t' : AN.AngleCircle)) =
            fun t' => γ.loop ((t' / (2 * Real.pi) : ℝ) : AN.FloerTime) := by
          funext t'; dsimp only [UncappedOrbit.angleLoop]; congr 1
          apply AN.unitCircleToAngle.injective; rw [AddEquiv.apply_symm_apply, AN.unitCircleToAngle_mk]
          rw [mul_div_cancel₀ _ (by positivity : (2 * Real.pi : ℝ) ≠ 0)]
        rw [heq]
        exact γ.smooth.comp (contDiff_id.div_const _).contMDiff
      have h2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c (γ.angleLoop (t : AN.AngleCircle)) :=
        contMDiffAt_extChartAt' hsrc
      exact contMDiffAt_iff_contDiffAt.mp (h2.comp t h1.contMDiffAt)
    have hγc_dcont : ContinuousOn (deriv γc) (Icc (tPt j) (tPt (j + 1))) := by
      intro t ht
      have h1 : ContinuousAt (fun s => fderiv ℝ γc s (1 : ℝ)) t :=
        ca_apply ((hγc_sm t ht).fderiv_right (m := 0) (by simp)).continuousAt continuousAt_const
      have heq : (fun s => fderiv ℝ γc s (1 : ℝ)) = deriv γc := by
        funext s; exact fderiv_deriv
      rw [← heq]
      exact h1.continuousWithinAt
    obtain ⟨Dγ, hDγ⟩ := isCompact_Icc.exists_bound_of_continuousOn hγc_dcont
    -- Show `∫_{t_j}^{t_{j+1}} one(c(v(s, t)))(∂_t(c(v(s, t)))) → ∫_{t_j}^{t_{j+1}} one(γc t)(deriv γc t)`
    -- along ANY filter `l` (either `atTop` or `atBot`) where `v(s, t) → γ(t)` uniformly and density `≤ B_dens`.
    have hside : ∀ (l : Filter ℝ),
        (∀ ε > 0, ∀ᶠ (s : ℝ) in l, ∀ t : AN.AngleCircle, dist (v (t, s)) (γ.angleLoop t) < ε) →
        (∀ᶠ (s : ℝ) in l, ∀ t : ℝ, rescaledFloerDensity σ (vertexPath v_idx) 0 1 vC
          ((s : ℂ) + (t : ℂ) * Complex.I) ≤ B_dens) →
        Tendsto (fun s : ℝ => ∫ t in tPt j..tPt (j + 1),
          one M p (c (vC ((s : ℂ) + (t : ℂ) * Complex.I)))
            (deriv (fun t' : ℝ => c (vC ((s : ℂ) + (t' : ℂ) * Complex.I))) t))
          l (𝓝 (∫ t in tPt j..tPt (j + 1), one M p (γc t) (deriv γc t))) := by
      intro l hl_lim hl_dens
      -- Continuity of `c` on the compact ball `closedBall y (2 * r_tube)` gives uniform convergence of `c ∘ v` to `γc`.
      have hc_unif : ∀ η > 0, ∀ᶠ (s : ℝ) in l, ∀ t ∈ Icc (tPt j) (tPt (j + 1)),
          ‖c (vC ((s : ℂ) + (t : ℂ) * Complex.I)) - γc t‖ < η := by
        intro η hη
        let K_y : Set X := Metric.closedBall y (2 * r_tube)
        have hKy_comp : IsCompact K_y :=
          (isClosed_le (continuous_id.dist continuous_const) continuous_const).isCompact
        have hKy_sub : K_y ⊆ c.source := fun z hz =>
          (g.near y z (lt_of_le_of_lt hz h2r_lt_ℓ)).1
        have hc_u : UniformContinuousOn c K_y :=
          hKy_comp.uniformContinuousOn_of_continuous (c.continuousOn.mono hKy_sub)
        obtain ⟨δc, hδc_pos, hδc⟩ := Metric.uniformContinuousOn_iff.mp hc_u η hη
        filter_upwards [hl_lim δc hδc_pos] with s hs t ht
        have hv_mem : vC ((s : ℂ) + (t : ℂ) * Complex.I) ∈ K_y := (hv_near j hj s t ht).le
        have hγ_mem : γ.angleLoop (t : AN.AngleCircle) ∈ K_y :=
          le_trans (hy_step j hj t ht).le (by linarith [hr_tube_pos])
        have hd_lt : dist (vC ((s : ℂ) + (t : ℂ) * Complex.I)) (γ.angleLoop (t : AN.AngleCircle)) < δc :=
          by simpa [vC] using hs (t : AN.AngleCircle)
        simpa [dist_eq_norm, γc] using hδc _ hv_mem _ hγ_mem hd_lt
      rw [Metric.tendsto_nhds]
      intro ε hε
      set M_const : ℝ := (max B2 0) * (max Dv 0 + max Dγ 0) * (tPt (j + 1) - tPt j) + 2 * max B1 0 + 1
      have hM_pos : 0 < M_const := by
        have ht_nn : 0 ≤ tPt (j + 1) - tPt j := sub_nonneg.mpr (ht_mono j)
        have : 0 ≤ (max B2 0) * (max Dv 0 + max Dγ 0) * (tPt (j + 1) - tPt j) := by positivity
        dsimp only [M_const]
        linarith [le_max_right B1 0]
      filter_upwards [hc_unif (ε / M_const) (div_pos hε hM_pos), hl_dens] with s hs_close hs_dens
      -- Apply `green_rect` to the homotopy `F(r, t) = (1 - r) • γc t + r • c (vC (s + t * I))`
      -- on `[0, 1] × [tPt j, tPt (j + 1)]`.
      let vc : ℝ → E := fun t => c (vC ((s : ℂ) + (t : ℂ) * Complex.I))
      let F : ℝ × ℝ → E := fun q => (1 - q.1) • γc q.2 + q.1 • vc q.2
      have hvc_sm : ∀ t ∈ Icc (tPt j) (tPt (j + 1)), ContDiffAt ℝ ∞ vc t := by
        intro t ht
        have hsrc : vC ((s : ℂ) + (t : ℂ) * Complex.I) ∈ c.source :=
          (g.near y _ (lt_trans (hv_near j hj s t ht) h2r_lt_ℓ)).1
        have h1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun t' : ℝ => vC ((s : ℂ) + (t' : ℂ) * Complex.I)) :=
          hFl.1.comp_contMDiff ((contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const)).contMDiff)
            (fun _ => Set.mem_univ _)
        have h2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c (vC ((s : ℂ) + (t : ℂ) * Complex.I)) :=
          contMDiffAt_extChartAt' hsrc
        exact contMDiffAt_iff_contDiffAt.mp (h2.comp t h1.contMDiffAt)
      have hF_memN : ∀ r ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (tPt j) (tPt (j + 1)), F (r, t) ∈ N := by
        intro r hr t ht
        have hγ_N : γc t ∈ N := Metric.ball_subset_closedBall
          (g.near y _ (lt_trans (hy_step j hj t ht) (by linarith [h2r_lt_ℓ, hr_tube_pos]))).2
        have hv_N : vc t ∈ N := Metric.ball_subset_closedBall
          (g.near y _ (lt_trans (hv_near j hj s t ht) h2r_lt_ℓ)).2
        exact (convex_closedBall (c p) (g.r p / 2)) hγ_N hv_N (sub_nonneg.mpr hr.2) hr.1 (by ring)
      have hF_sm : ∀ r ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (tPt j) (tPt (j + 1)), ContDiffAt ℝ 2 F (r, t) := by
        intro r _ t ht
        have h1 : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => (1 - q.1) • γc q.2) (r, t) :=
          (contDiffAt_const.sub contDiffAt_fst).smul
            (ContDiffAt.comp (g := γc) (f := Prod.snd) (r, t)
              ((hγc_sm t ht).of_le (WithTop.coe_le_coe.mpr le_top)) contDiffAt_snd)
        have h2 : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => q.1 • vc q.2) (r, t) :=
          contDiffAt_fst.smul
            (ContDiffAt.comp (g := vc) (f := Prod.snd) (r, t)
              ((hvc_sm t ht).of_le (WithTop.coe_le_coe.mpr le_top)) contDiffAt_snd)
        exact h1.add h2
      have ht_le' : tPt j ≤ tPt (j + 1) := ht_mono j
      have hgr := green_rect (W := Bx g y) (a := one M p) Metric.isOpen_ball (fun x hx => one_smooth M g y hx)
        zero_le_one ht_le' (fun r hr t ht => hN_sub (hF_memN r hr t ht)) hF_sm
      -- Identify boundary terms at `r = 1` and `r = 0`.
      have hF1 : ∀ t, F (1, t) = vc t := fun t => by simp [F]
      have hF0 : ∀ t, F (0, t) = γc t := fun t => by simp [F]
      have hFr_deriv : ∀ r t, deriv (fun r' => F (r', t)) r = vc t - γc t := by
        intro r t
        have h :=
          (((hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id r)).smul_const (γc t)).add
            ((hasDerivAt_id r).smul_const (vc t))
        simpa [F, sub_eq_add_neg, add_comm] using h.deriv
      have hFt_deriv : ∀ r ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (tPt j) (tPt (j + 1)),
          deriv (fun t' => F (r, t')) t = (1 - r) • deriv γc t + r • deriv vc t := by
        intro r _ t ht
        have h1 : HasDerivAt γc (deriv γc t) t := ((hγc_sm t ht).differentiableAt (by simp)).hasDerivAt
        have h2 : HasDerivAt vc (deriv vc t) t := ((hvc_sm t ht).differentiableAt (by simp)).hasDerivAt
        exact ((h1.const_smul (1 - r)).add (h2.const_smul r)).deriv
      -- Bound the double integral and the two `τ = t_j, t_{j+1}` side integrals.
      have hdiff_eq :
          (∫ t in tPt j..tPt (j + 1), one M p (vc t) (deriv vc t)) -
          (∫ t in tPt j..tPt (j + 1), one M p (γc t) (deriv γc t)) =
          (∫ r in (0 : ℝ)..1, ∫ t in tPt j..tPt (j + 1),
            form M p (F (r, t)) (vc t - γc t) ((1 - r) • deriv γc t + r • deriv vc t)) +
          ((∫ r in (0 : ℝ)..1, one M p (F (r, tPt (j + 1))) (vc (tPt (j + 1)) - γc (tPt (j + 1)))) -
           (∫ r in (0 : ℝ)..1, one M p (F (r, tPt j)) (vc (tPt j) - γc (tPt j)))) := by
        have hgr1 :
            (∫ t in tPt j..tPt (j + 1), one M p (F (1, t)) (deriv (fun t' => F (1, t')) t)) =
            ∫ t in tPt j..tPt (j + 1), one M p (vc t) (deriv vc t) := by
          simp_rw [hF1]
        have hgr0 :
            (∫ t in tPt j..tPt (j + 1), one M p (F (0, t)) (deriv (fun t' => F (0, t')) t)) =
            ∫ t in tPt j..tPt (j + 1), one M p (γc t) (deriv γc t) := by
          simp_rw [hF0]
        simp_rw [hgr1, hgr0, hFr_deriv] at hgr
        have hlhs_eq :
            (∫ r in (0 : ℝ)..1, ∫ t in tPt j..tPt (j + 1),
              (fderiv ℝ (one M p) (F (r, t)) (vc t - γc t) (deriv (fun t' => F (r, t')) t) -
               fderiv ℝ (one M p) (F (r, t)) (deriv (fun t' => F (r, t')) t) (vc t - γc t))) =
            ∫ r in (0 : ℝ)..1, ∫ t in tPt j..tPt (j + 1),
              form M p (F (r, t)) (vc t - γc t) ((1 - r) • deriv γc t + r • deriv vc t) := by
          refine intervalIntegral.integral_congr fun r hr => ?_
          rw [uIcc_of_le zero_le_one] at hr
          refine intervalIntegral.integral_congr fun t ht => ?_
          rw [uIcc_of_le ht_le'] at ht
          rw [one_d M g y (hN_sub (hF_memN r hr t ht)), hFt_deriv r hr t ht]
        linarith
      -- Bound each term by `(ε / M_const) * (...)`.
      have hbd_dbl :
          ‖∫ r in (0 : ℝ)..1, ∫ t in tPt j..tPt (j + 1),
            form M p (F (r, t)) (vc t - γc t) ((1 - r) • deriv γc t + r • deriv vc t)‖ ≤
          (max B2 0) * (ε / M_const) * (max Dv 0 + max Dγ 0) * (tPt (j + 1) - tPt j) := by
        have h1 : ∀ r ∈ uIoc (0 : ℝ) 1,
            ‖∫ t in tPt j..tPt (j + 1),
              form M p (F (r, t)) (vc t - γc t) ((1 - r) • deriv γc t + r • deriv vc t)‖ ≤
            (max B2 0) * (ε / M_const) * (max Dv 0 + max Dγ 0) * (tPt (j + 1) - tPt j) := by
          intro r hr
          rw [uIoc_of_le zero_le_one] at hr
          have hr_icc : r ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hr
          have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := tPt j) (b := tPt (j + 1))
            (C := (max B2 0) * (ε / M_const) * (max Dv 0 + max Dγ 0)) fun t ht => by
            rw [uIoc_of_le ht_le'] at ht
            have ht_icc : t ∈ Icc (tPt j) (tPt (j + 1)) := Ioc_subset_Icc_self ht
            have hF_N := hF_memN r hr_icc t ht_icc
            have hf_bd : ‖form M p (F (r, t))‖ ≤ max B2 0 := (hB2 _ hF_N).trans (le_max_left _ _)
            have hvc_bd : ‖deriv vc t‖ ≤ max Dv 0 := by
              have hsrc : vC ((s : ℂ) + (t : ℂ) * Complex.I) ∈ c.source :=
                (g.near y _ (lt_trans (hv_near j hj s t ht_icc) h2r_lt_ℓ)).1
              have hvN : vc t ∈ N := Metric.ball_subset_closedBall
                (g.near y _ (lt_trans (hv_near j hj s t ht_icc) h2r_lt_ℓ)).2
              exact (hDv vC s t hFl hsrc hvN (hs_dens t)).trans (le_max_left _ _)
            have hγc_bd : ‖deriv γc t‖ ≤ max Dγ 0 := (hDγ t ht_icc).trans (le_max_left _ _)
            have hdt_bd : ‖(1 - r) • deriv γc t + r • deriv vc t‖ ≤ max Dv 0 + max Dγ 0 := by
              calc ‖(1 - r) • deriv γc t + r • deriv vc t‖
                  ≤ ‖(1 - r) • deriv γc t‖ + ‖r • deriv vc t‖ := norm_add_le _ _
                _ = (1 - r) * ‖deriv γc t‖ + r * ‖deriv vc t‖ := by
                    rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hr_icc.2),
                      Real.norm_of_nonneg hr_icc.1]
                _ ≤ 1 * max Dγ 0 + 1 * max Dv 0 := by
                    have h1' : (1 - r) * ‖deriv γc t‖ ≤ 1 * max Dγ 0 :=
                      mul_le_mul (by linarith [hr_icc.1]) hγc_bd (norm_nonneg _) zero_le_one
                    have h2' : r * ‖deriv vc t‖ ≤ 1 * max Dv 0 :=
                      mul_le_mul hr_icc.2 hvc_bd (norm_nonneg _) zero_le_one
                    linarith
                _ = max Dv 0 + max Dγ 0 := by ring
            have hclose_t : ‖vc t - γc t‖ ≤ ε / M_const := (hs_close t ht_icc).le
            calc ‖form M p (F (r, t)) (vc t - γc t) ((1 - r) • deriv γc t + r • deriv vc t)‖
                ≤ ‖form M p (F (r, t)) (vc t - γc t)‖ * ‖(1 - r) • deriv γc t + r • deriv vc t‖ :=
                  ContinuousLinearMap.le_opNorm _ _
              _ ≤ (‖form M p (F (r, t))‖ * ‖vc t - γc t‖) * ‖(1 - r) • deriv γc t + r • deriv vc t‖ :=
                  mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
              _ ≤ (max B2 0 * (ε / M_const)) * (max Dv 0 + max Dγ 0) :=
                  mul_le_mul (mul_le_mul hf_bd hclose_t (norm_nonneg _) (le_max_right _ _))
                    hdt_bd (norm_nonneg _) (by positivity)
          simpa [abs_of_nonneg (sub_nonneg.mpr ht_le')] using h
        have h2 := intervalIntegral.norm_integral_le_of_norm_le_const h1
        simpa using h2
      have hbd_side : ∀ t ∈ Icc (tPt j) (tPt (j + 1)),
          ‖∫ r in (0 : ℝ)..1, one M p (F (r, t)) (vc t - γc t)‖ ≤ max B1 0 * (ε / M_const) := by
        intro t ht
        have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
          (C := max B1 0 * (ε / M_const)) fun r hr => by
          rw [uIoc_of_le zero_le_one] at hr
          have hr_icc : r ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hr
          calc ‖one M p (F (r, t)) (vc t - γc t)‖
              ≤ ‖one M p (F (r, t))‖ * ‖vc t - γc t‖ := ContinuousLinearMap.le_opNorm _ _
            _ ≤ max B1 0 * (ε / M_const) :=
                mul_le_mul ((hB1 _ (hF_memN r hr_icc t ht)).trans (le_max_left _ _))
                  (hs_close t ht).le (norm_nonneg _) (le_max_right _ _)
        simpa using h
      rw [Real.dist_eq, hdiff_eq]
      have htri : ‖(∫ r in (0 : ℝ)..1, ∫ t in tPt j..tPt (j + 1),
            form M p (F (r, t)) (vc t - γc t) ((1 - r) • deriv γc t + r • deriv vc t)) +
          ((∫ r in (0 : ℝ)..1, one M p (F (r, tPt (j + 1))) (vc (tPt (j + 1)) - γc (tPt (j + 1)))) -
           (∫ r in (0 : ℝ)..1, one M p (F (r, tPt j)) (vc (tPt j) - γc (tPt j))))‖ ≤
          (ε / M_const) * ((max B2 0) * (max Dv 0 + max Dγ 0) * (tPt (j + 1) - tPt j) + 2 * max B1 0) := by
        have h1 := norm_add_le
          (∫ r in (0 : ℝ)..1, ∫ t in tPt j..tPt (j + 1),
            form M p (F (r, t)) (vc t - γc t) ((1 - r) • deriv γc t + r • deriv vc t))
          ((∫ r in (0 : ℝ)..1, one M p (F (r, tPt (j + 1))) (vc (tPt (j + 1)) - γc (tPt (j + 1)))) -
           (∫ r in (0 : ℝ)..1, one M p (F (r, tPt j)) (vc (tPt j) - γc (tPt j))))
        have h2 := norm_sub_le
          (∫ r in (0 : ℝ)..1, one M p (F (r, tPt (j + 1))) (vc (tPt (j + 1)) - γc (tPt (j + 1))))
          (∫ r in (0 : ℝ)..1, one M p (F (r, tPt j)) (vc (tPt j) - γc (tPt j)))
        have h3 := hbd_side (tPt (j + 1)) ⟨ht_le', le_rfl⟩
        have h4 := hbd_side (tPt j) ⟨le_rfl, ht_le'⟩
        linarith
      rw [Real.norm_eq_abs] at htri
      have hlt : (ε / M_const) * ((max B2 0) * (max Dv 0 + max Dγ 0) * (tPt (j + 1) - tPt j) +
          2 * max B1 0) < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hM_pos]
        dsimp only [M_const]
        nlinarith
      exact lt_of_le_of_lt htri hlt
    have hp := hside atTop hlim_pos (Filter.eventually_ge_atTop S_p |>.mono fun s hs => hS_p s hs)
    have hn_base := hside atBot hlim_neg (Filter.eventually_le_atBot S_n |>.mono fun s hs => hS_n s hs)
    have hn : Tendsto (fun S : ℝ => ∫ t in tPt j..tPt (j + 1),
        one M p (c (vC (((-S : ℝ) : ℂ) + (t : ℂ) * Complex.I)))
          (deriv (fun t' : ℝ => c (vC (((-S : ℝ) : ℂ) + (t' : ℂ) * Complex.I))) t))
        atTop (𝓝 (∫ t in tPt j..tPt (j + 1), one M p (γc t) (deriv γc t))) :=
      hn_base.comp tendsto_neg_atTop_atBot
    simpa only [sub_self] using hp.sub hn
  -- Step 4: Vertical seam jump at `tPt (j + 1)` between chart `yPt j` and chart `yPt ((j + 1) % K)` tends to `0`.
  have hvert : ∀ j < K,
      Tendsto (fun S : ℝ =>
        (∫ s in (-S)..S,
          one M (g.idx (yPt ((j + 1) % K)))
            (chartAt E (g.idx (yPt ((j + 1) % K))) (vC ((s : ℂ) + (tPt (j + 1) : ℂ) * Complex.I)))
            (deriv (fun s' : ℝ => chartAt E (g.idx (yPt ((j + 1) % K)))
              (vC ((s' : ℂ) + (tPt (j + 1) : ℂ) * Complex.I))) s)) -
        (∫ s in (-S)..S,
          one M (g.idx (yPt j))
            (chartAt E (g.idx (yPt j)) (vC ((s : ℂ) + (tPt (j + 1) : ℂ) * Complex.I)))
            (deriv (fun s' : ℝ => chartAt E (g.idx (yPt j))
              (vC ((s' : ℂ) + (tPt (j + 1) : ℂ) * Complex.I))) s)))
        atTop (𝓝 0) := by
    intro j hj
    set y := yPt j
    set y' := yPt ((j + 1) % K)
    have hy'_eq : y' = yPt (j + 1) := by
      dsimp only [y', yPt]
      by_cases hlt : j + 1 < K
      · rw [Nat.mod_eq_of_lt hlt]
      · have heq : j + 1 = K := le_antisymm hj (not_lt.mp hlt)
        have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK_pos.ne'
        have hmul : (K : ℝ) * (2 * Real.pi / (K : ℝ)) = 2 * Real.pi := mul_div_cancel₀ _ hK_ne
        rw [heq, Nat.mod_self]
        dsimp only [tPt]
        rw [Nat.cast_zero, zero_mul, hmul]
        congr 1
        simpa using (AddCircle.coe_period (2 * Real.pi)).symm
    have hyy : dist y y' < g.δ := by
      rw [hy'_eq, dist_comm]
      exact lt_trans (hy_step j hj (tPt (j + 1)) ⟨ht_mono j, le_rfl⟩) hr_lt_δ
    obtain ⟨H, hH⟩ := Target.transfer M g y y' hyy
    -- For any `S > 0`, reparameterize `[-S, S]` to `[0, 1]` and apply `hH` to BOTH
    -- the vertical path and the straight-line chord in `chartAt E (g.idx y)` between endpoints!
    set p := g.idx y
    set p' := g.idx y'
    set c := chartAt E p
    set c' := chartAt E p'
    -- Uniform bounds on `one M p`, `one M p'`, and `d(c' ∘ c.symm)` near `y'`.
    set N : Set E := Metric.closedBall (c p) (g.r p / 2)
    set N' : Set E := Metric.closedBall (c' p') (g.r p' / 2)
    haveI : ProperSpace E := properSpace_of_fd E
    obtain ⟨B1, hB1⟩ := (isCompact_closedBall (c p) (g.r p / 2)).exists_bound_of_continuousOn
      (fun x hx => (one_smooth M g y (Metric.closedBall_subset_ball (half_lt_self (g.rpos p)) hx)).continuousAt.continuousWithinAt)
    obtain ⟨B1', hB1'⟩ := (isCompact_closedBall (c' p') (g.r p' / 2)).exists_bound_of_continuousOn
      (fun x hx => (one_smooth M g y' (Metric.closedBall_subset_ball (half_lt_self (g.rpos p')) hx)).continuousAt.continuousWithinAt)
    -- `c' ∘ c.symm` is `C^∞` at `c y'`, so its derivative is bounded on a small ball `closedBall (c y') ρ₀`.
    have hy'_dist_y : dist y' y < g.δ₁ := by
      rw [hy'_eq]
      exact lt_trans (hy_step j hj (tPt (j + 1)) ⟨ht_mono j, le_rfl⟩)
        (by linarith [h2r_lt_δ₁, hr_tube_pos])
    have hy'_src : y' ∈ c.source := (g.near y y' (lt_of_lt_of_le hy'_dist_y g.δ₁le)).1
    have hy'_tgt : c y' ∈ c.target := c.map_source hy'_src
    have hy'_src' : y' ∈ c'.source := (g.near y' y' (by simp [g.ℓpos])).1
    have hT_sm : ContDiffAt ℝ ∞ (fun a => c' (c.symm a)) (c y') :=
      trans_smooth p p' hy'_tgt (by rwa [c.left_inv hy'_src])
    -- Pick `ρ₀ > 0` such that `closedBall (c y') ρ₀ ⊆ Bx g y`, `c.symm '' closedBall (c y') ρ₀ ⊆ ball y g.δ₁ ∩ ball y' g.ℓ`,
    -- and `‖fderiv (c' ∘ c.symm)‖` is bounded on `closedBall (c y') ρ₀`.
    have hnb : ∀ᶠ a in 𝓝 (c y'),
        a ∈ Metric.ball (c p) (g.r p / 2) ∧
        dist (c.symm a) y < g.δ₁ ∧
        dist (c.symm a) y' < g.ℓ ∧
        ContDiffAt ℝ 2 (fun b => c' (c.symm b)) a := by
      have h1 : ∀ᶠ a in 𝓝 (c y'), a ∈ Metric.ball (c p) (g.r p / 2) :=
        Metric.isOpen_ball.mem_nhds (g.near y y' (lt_of_lt_of_le hy'_dist_y g.δ₁le)).2
      have hcs_ca : ContinuousAt c.symm (c y') := c.continuousAt_symm hy'_tgt
      have h2 : ∀ᶠ a in 𝓝 (c y'), dist (c.symm a) y < g.δ₁ :=
        hcs_ca.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (by rwa [c.left_inv hy'_src]))
      have h3 : ∀ᶠ a in 𝓝 (c y'), dist (c.symm a) y' < g.ℓ :=
        hcs_ca.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (by rw [c.left_inv hy'_src]; simp [g.ℓpos]))
      have h4 : ∀ᶠ a in 𝓝 (c y'), ContDiffAt ℝ 2 (fun b => c' (c.symm b)) a :=
        (hT_sm.of_le (WithTop.coe_le_coe.mpr le_top)).eventually (by norm_num)
      exact h1.and (h2.and (h3.and h4))
    obtain ⟨ρ₀, hρ₀_pos, hρ₀⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hnb
    have hdT_cont : ContinuousOn (fderiv ℝ (fun b => c' (c.symm b))) (Metric.closedBall (c y') ρ₀) :=
      fun a ha => (((hρ₀ ha).2.2.2).fderiv_right (m := 1) (by norm_num)).continuousAt.continuousWithinAt
    obtain ⟨BT, hBT⟩ := (isCompact_closedBall (c y') ρ₀).exists_bound_of_continuousOn hdT_cont
    -- Endpoint `c (vC (±S + t_{j+1} i))` converges to `c y'` as `S → +∞`.
    have hc_lim_p : Tendsto (fun S : ℝ => c (vC ((S : ℂ) + (tPt (j + 1) : ℂ) * Complex.I)))
        atTop (𝓝 (c y')) := by
      have h1 : Tendsto (fun S : ℝ => vC ((S : ℂ) + (tPt (j + 1) : ℂ) * Complex.I)) atTop (𝓝 y') := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        filter_upwards [hlim_pos ε hε] with S hS
        rw [hy'_eq]
        simpa [vC, yPt] using hS (tPt (j + 1) : AN.AngleCircle)
      exact (c.continuousAt hy'_src).tendsto.comp h1
    have hc_lim_n : Tendsto (fun S : ℝ => c (vC (((-S : ℝ) : ℂ) + (tPt (j + 1) : ℂ) * Complex.I)))
        atTop (𝓝 (c y')) := by
      have h1 : Tendsto (fun S : ℝ => vC (((-S : ℝ) : ℂ) + (tPt (j + 1) : ℂ) * Complex.I)) atTop (𝓝 y') := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        filter_upwards [tendsto_neg_atTop_atBot.eventually (hlim_neg ε hε)] with S hS
        rw [hy'_eq]
        simpa [vC, yPt] using hS (tPt (j + 1) : AN.AngleCircle)
      exact (c.continuousAt hy'_src).tendsto.comp h1
    rw [Metric.tendsto_nhds]
    intro ε hε
    set M_v : ℝ := max B1 0 + max B1' 0 * max BT 0 + 1
    have hMv_pos : 0 < M_v := by positivity
    set η : ℝ := min ρ₀ (ε / (2 * M_v))
    have hη_pos : 0 < η := lt_min hρ₀_pos (div_pos hε (by positivity))
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ),
      Metric.tendsto_nhds.mp hc_lim_p η hη_pos,
      Metric.tendsto_nhds.mp hc_lim_n η hη_pos] with S hS_pos hp_cl hn_cl
    -- Reparameterize vertical path `[-S, S]` to `[0, 1]`.
    let γv : ℝ → X := fun τ => vC (((-S + 2 * S * τ : ℝ) : ℂ) + (tPt (j + 1) : ℂ) * Complex.I)
    let a₀ : E := c (vC (((-S : ℝ) : ℂ) + (tPt (j + 1) : ℂ) * Complex.I))
    let a₁ : E := c (vC ((S : ℂ) + (tPt (j + 1) : ℂ) * Complex.I))
    let β : ℝ → X := fun τ => c.symm ((1 - τ) • a₀ + τ • a₁)
    have hγv_eq : ∀ q : X,
        (∫ s in (-S)..S,
          one M (g.idx q) (chartAt E (g.idx q) (vC ((s : ℂ) + (tPt (j + 1) : ℂ) * Complex.I)))
            (deriv (fun s' : ℝ => chartAt E (g.idx q)
              (vC ((s' : ℂ) + (tPt (j + 1) : ℂ) * Complex.I))) s)) =
        pathInt (one M (g.idx q)) (fun τ => chartAt E (g.idx q) (γv τ)) := by
      intro q
      unfold pathInt
      let φ : ℝ → E := fun s => chartAt E (g.idx q) (vC ((s : ℂ) + (tPt (j + 1) : ℂ) * Complex.I))
      have hsub := intervalIntegral.integral_comp_mul_add (a := (0 : ℝ)) (b := 1)
        (f := fun s => one M (g.idx q) (φ s) (deriv φ s)) (c := 2 * S) (d := -S)
      have h2S_ne : (2 * S : ℝ) ≠ 0 := by positivity
      have h0 : 2 * S * 0 + -S = -S := by ring
      have h1 : 2 * S * 1 + -S = S := by ring
      rw [h0, h1] at hsub
      have hsub' : ∫ s in (-S)..S, one M (g.idx q) (φ s) (deriv φ s) =
          (2 * S) * ∫ τ in (0 : ℝ)..1, one M (g.idx q) (φ (2 * S * τ + -S)) (deriv φ (2 * S * τ + -S)) := by
        have := congrArg ((2 * S) * ·) (hsub h2S_ne)
        rw [smul_eq_mul] at this
        field_simp [h2S_ne] at this ⊢
        linarith
      rw [hsub', ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun τ _ => ?_
      have harg : 2 * S * τ + -S = -S + 2 * S * τ := by ring
      rw [harg]
      -- `deriv (τ' ↦ φ (-S + 2 * S * τ')) τ = (2 * S) • deriv φ (-S + 2 * S * τ)`.
      have hlin : HasDerivAt (fun τ' : ℝ => -S + 2 * S * τ') (2 * S) τ := by
        have := ((hasDerivAt_id τ).const_mul (2 * S)).const_add (-S)
        simpa using this
      -- Wait: if `φ` is differentiable at `-S + 2 * S * τ`, chain rule gives `deriv (φ ∘ lin) = (2 * S) • deriv φ`.
      -- Even better: only call `hγv_eq` for `q = y` and `q = y'` where `φ` IS smooth everywhere!
      have hderiv_chain : deriv (fun τ' => φ (-S + 2 * S * τ')) τ = (2 * S) • deriv φ (-S + 2 * S * τ) := by
        by_cases hd_φ : DifferentiableAt ℝ φ (-S + 2 * S * τ)
        · exact (hd_φ.hasDerivAt.scomp τ hlin).deriv
        · -- Not needed for `q = y, y'`, but we can prove `hγv_eq` only for `y` and `y'` below!
          have h1 : ¬ DifferentiableAt ℝ (fun τ' => φ (-S + 2 * S * τ')) τ := by
            intro hdiff
            apply hd_φ
            have hinv : HasDerivAt (fun s : ℝ => (s + S) / (2 * S)) (1 / (2 * S)) (-S + 2 * S * τ) := by
              have := ((hasDerivAt_id (-S + 2 * S * τ)).add_const S).div_const (2 * S)
              simpa using this
            have hpt : ((-S + 2 * S * τ) + S) / (2 * S) = τ := by field_simp [h2S_ne]
            have hcomp := (hpt ▸ hdiff).comp (-S + 2 * S * τ) hinv.differentiableAt
            have heq : (fun τ' => φ (-S + 2 * S * τ')) ∘ (fun s => (s + S) / (2 * S)) = φ := by
              funext s; simp only [Function.comp_apply]
              congr 1; field_simp [h2S_ne]
            rwa [heq] at hcomp
          rw [deriv_zero_of_not_differentiableAt hd_φ, deriv_zero_of_not_differentiableAt h1, smul_zero]
      change (2 * S) * one M (g.idx q) (φ (-S + 2 * S * τ)) (deriv φ (-S + 2 * S * τ)) =
        one M (g.idx q) (φ (-S + 2 * S * τ)) (deriv (fun τ' => φ (-S + 2 * S * τ')) τ)
      rw [hderiv_chain, _root_.map_smul, smul_eq_mul]
    -- Apply `hH` to `γv` and `β`.
    have hγv_tr : pathInt (one M p) (fun τ => c (γv τ)) =
        H (c (γv 1)) - H (c (γv 0)) + pathInt (one M p') (fun τ => c' (γv τ)) := by
      refine hH γv ?_ ?_ ?_
      · intro τ _
        have h1 : Continuous (fun τ' : ℝ => vC (((-S + 2 * S * τ' : ℝ) : ℂ) + (tPt (j + 1) : ℂ) * Complex.I)) :=
          (continuous_iff_continuousOn_univ.mpr hFl.1.continuousOn).comp
            ((Complex.continuous_ofReal.comp (continuous_const.add (continuous_const.mul continuous_id))).add
              continuous_const)
        exact h1.continuousAt
      · intro τ _
        exact lt_trans (hv_near j hj (-S + 2 * S * τ) (tPt (j + 1)) ⟨ht_mono j, le_rfl⟩) h2r_lt_δ₁
      · intro τ _
        have hsrc : γv τ ∈ c.source := (g.near y _ (lt_trans (hv_near j hj (-S + 2 * S * τ) (tPt (j + 1))
          ⟨ht_mono j, le_rfl⟩) h2r_lt_ℓ)).1
        have h1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ γv :=
          hFl.1.comp_contMDiff
            (((Complex.ofRealCLM.contDiff.comp (contDiff_const.add (contDiff_const.mul contDiff_id))).add
              contDiff_const).contMDiff) (fun _ => Set.mem_univ _)
        exact (contMDiffAt_iff_contDiffAt.mp ((contMDiffAt_extChartAt' hsrc).comp τ h1.contMDiffAt)).of_le (by simp)
    have hβ_mem : ∀ τ ∈ Icc (0 : ℝ) 1, (1 - τ) • a₀ + τ • a₁ ∈ Metric.closedBall (c y') ρ₀ := by
      intro τ hτ
      have h0 : a₀ ∈ Metric.closedBall (c y') ρ₀ :=
        le_trans hn_cl.le (min_le_left _ _)
      have h1 : a₁ ∈ Metric.closedBall (c y') ρ₀ :=
        le_trans hp_cl.le (min_le_left _ _)
      exact (convex_closedBall (c y') ρ₀) h0 h1 (sub_nonneg.mpr hτ.2) hτ.1 (by ring)
    have hβ_tr : pathInt (one M p) (fun τ => c (β τ)) =
        H (c (β 1)) - H (c (β 0)) + pathInt (one M p') (fun τ => c' (β τ)) := by
      refine hH β ?_ ?_ ?_
      · intro τ hτ
        have htgt : (1 - τ) • a₀ + τ • a₁ ∈ c.target :=
          (Bx_target g y) (Metric.ball_subset_ball (half_le_self (g.rpos p).le) (hρ₀ (hβ_mem τ hτ)).1)
        have hlin : ContinuousAt (fun τ' : ℝ => (1 - τ') • a₀ + τ' • a₁) τ := by fun_prop
        exact ContinuousAt.comp (f := fun τ' : ℝ => (1 - τ') • a₀ + τ' • a₁) (g := c.symm)
          (c.continuousAt_symm htgt) hlin
      · intro τ hτ
        exact (hρ₀ (hβ_mem τ hτ)).2.1
      · intro τ hτ
        have htgt : (1 - τ) • a₀ + τ • a₁ ∈ c.target :=
          (Bx_target g y) (Metric.ball_subset_ball (half_le_self (g.rpos p).le) (hρ₀ (hβ_mem τ hτ)).1)
        have hev : (fun τ' => c (β τ')) =ᶠ[𝓝 τ] (fun τ' => (1 - τ') • a₀ + τ' • a₁) := by
          have hcont : ContinuousAt (fun τ' : ℝ => (1 - τ') • a₀ + τ' • a₁) τ := by fun_prop
          filter_upwards [hcont.preimage_mem_nhds (c.open_target.mem_nhds htgt)] with τ' hτ'
          exact c.right_inv hτ'
        exact ((contDiffAt_const.sub contDiffAt_id).smul contDiffAt_const |>.add
          (contDiffAt_id.smul contDiffAt_const)).congr_of_eventuallyEq hev
    have hβ0 : c (β 0) = c (γv 0) := by
      have htgt : a₀ ∈ c.target := c.map_source (g.near y _ (lt_trans (hv_near j hj (-S) (tPt (j + 1))
        ⟨ht_mono j, le_rfl⟩) h2r_lt_ℓ)).1
      dsimp only [β, γv]
      have harg : -S + 2 * S * 0 = -S := by ring
      rw [sub_zero, one_smul, zero_smul, add_zero, harg]
      exact c.right_inv htgt
    have hβ1 : c (β 1) = c (γv 1) := by
      have htgt : a₁ ∈ c.target := c.map_source (g.near y _ (lt_trans (hv_near j hj S (tPt (j + 1))
        ⟨ht_mono j, le_rfl⟩) h2r_lt_ℓ)).1
      dsimp only [β, γv]
      have harg : -S + 2 * S * 1 = S := by ring
      rw [sub_self, zero_smul, zero_add, one_smul, harg]
      exact c.right_inv htgt
    -- Subtracting cancels `H` identically!
    have hcancel :
        pathInt (one M p') (fun τ => c' (γv τ)) - pathInt (one M p) (fun τ => c (γv τ)) =
        pathInt (one M p') (fun τ => c' (β τ)) - pathInt (one M p) (fun τ => c (β τ)) := by
      rw [hβ0, hβ1] at hβ_tr
      linarith
    rw [hγv_eq y', hγv_eq y, Real.dist_eq, sub_zero, hcancel]
    have hnorm_a : ‖a₁ - a₀‖ < 2 * η := by
      calc ‖a₁ - a₀‖ = dist a₁ a₀ := (dist_eq_norm a₁ a₀).symm
        _ ≤ dist a₁ (c y') + dist (c y') a₀ := dist_triangle _ _ _
        _ = dist a₁ (c y') + dist a₀ (c y') := by rw [dist_comm (c y') a₀]
        _ < η + η := add_lt_add hp_cl hn_cl
        _ = 2 * η := by ring
    -- Bound `|pathInt (one M p) (c ∘ β)| ≤ max B1 0 * ‖a₁ - a₀‖`.
    have hbd_β : ‖pathInt (one M p) (fun τ => c (β τ))‖ ≤ max B1 0 * ‖a₁ - a₀‖ := by
      unfold pathInt
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        (f := fun τ => one M p (c (β τ)) (deriv (fun τ' => c (β τ')) τ))
        (C := max B1 0 * ‖a₁ - a₀‖) fun τ hτ => by
        rw [uIoc_of_le zero_le_one] at hτ
        have hτ_icc : τ ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hτ
        have hmem := hβ_mem τ hτ_icc
        have htgt : (1 - τ) • a₀ + τ • a₁ ∈ c.target :=
          (Bx_target g y) (Metric.ball_subset_ball (half_le_self (g.rpos p).le) (hρ₀ hmem).1)
        have hev : (fun τ' => c (β τ')) =ᶠ[𝓝 τ] (fun τ' => (1 - τ') • a₀ + τ' • a₁) := by
          have hcont : ContinuousAt (fun τ' : ℝ => (1 - τ') • a₀ + τ' • a₁) τ := by fun_prop
          filter_upwards [hcont.preimage_mem_nhds (c.open_target.mem_nhds htgt)] with τ' hτ'
          exact c.right_inv hτ'
        have hd_eq : deriv (fun τ' => c (β τ')) τ = a₁ - a₀ := by
          rw [hev.deriv_eq]
          have hd :=
            (((hasDerivAt_const τ (1 : ℝ)).sub (hasDerivAt_id τ)).smul_const a₀).add
              ((hasDerivAt_id τ).smul_const a₁)
          simpa [sub_eq_add_neg, add_comm] using hd.deriv
        dsimp only [β]
        rw [c.right_inv htgt, hd_eq]
        calc ‖one M p ((1 - τ) • a₀ + τ • a₁) (a₁ - a₀)‖
            ≤ ‖one M p ((1 - τ) • a₀ + τ • a₁)‖ * ‖a₁ - a₀‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ max B1 0 * ‖a₁ - a₀‖ :=
              mul_le_mul_of_nonneg_right
                ((hB1 _ (Metric.ball_subset_closedBall (hρ₀ hmem).1)).trans (le_max_left _ _))
                (norm_nonneg _)
      simpa using h
    -- Bound `|pathInt (one M p') (c' ∘ β)| ≤ max B1' 0 * max BT 0 * ‖a₁ - a₀‖`.
    have hbd_β' : ‖pathInt (one M p') (fun τ => c' (β τ))‖ ≤ max B1' 0 * max BT 0 * ‖a₁ - a₀‖ := by
      unfold pathInt
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        (f := fun τ => one M p' (c' (β τ)) (deriv (fun τ' => c' (β τ')) τ))
        (C := max B1' 0 * max BT 0 * ‖a₁ - a₀‖) fun τ hτ => by
        rw [uIoc_of_le zero_le_one] at hτ
        have hτ_icc : τ ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hτ
        have hmem := hβ_mem τ hτ_icc
        have hT_d : DifferentiableAt ℝ (fun b => c' (c.symm b)) ((1 - τ) • a₀ + τ • a₁) :=
          (hρ₀ hmem).2.2.2.differentiableAt (by norm_num)
        have hlin_d : HasDerivAt (fun τ' : ℝ => (1 - τ') • a₀ + τ' • a₁) (a₁ - a₀) τ := by
          have hd :=
            (((hasDerivAt_const τ (1 : ℝ)).sub (hasDerivAt_id τ)).smul_const a₀).add
              ((hasDerivAt_id τ).smul_const a₁)
          simpa [sub_eq_add_neg, add_comm] using hd
        have hd_eq : deriv (fun τ' => c' (β τ')) τ =
            fderiv ℝ (fun b => c' (c.symm b)) ((1 - τ) • a₀ + τ • a₁) (a₁ - a₀) := by
          simpa [Function.comp_def, β] using (hT_d.hasFDerivAt.comp_hasDerivAt τ hlin_d).deriv
        have hβ_N' : c' (β τ) ∈ Metric.closedBall (c' p') (g.r p' / 2) :=
          Metric.ball_subset_closedBall (g.near y' (β τ) (hρ₀ hmem).2.2.1).2
        dsimp only
        rw [hd_eq]
        calc ‖one M p' (c' (β τ)) (fderiv ℝ (fun b => c' (c.symm b)) ((1 - τ) • a₀ + τ • a₁) (a₁ - a₀))‖
            ≤ ‖one M p' (c' (β τ))‖ *
              ‖fderiv ℝ (fun b => c' (c.symm b)) ((1 - τ) • a₀ + τ • a₁) (a₁ - a₀)‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ max B1' 0 * (max BT 0 * ‖a₁ - a₀‖) := by
              refine mul_le_mul ((hB1' _ hβ_N').trans (le_max_left _ _)) ?_ (norm_nonneg _) (le_max_right _ _)
              calc ‖fderiv ℝ (fun b => c' (c.symm b)) ((1 - τ) • a₀ + τ • a₁) (a₁ - a₀)‖
                  ≤ ‖fderiv ℝ (fun b => c' (c.symm b)) ((1 - τ) • a₀ + τ • a₁)‖ * ‖a₁ - a₀‖ :=
                    ContinuousLinearMap.le_opNorm _ _
                _ ≤ max BT 0 * ‖a₁ - a₀‖ :=
                    mul_le_mul_of_nonneg_right ((hBT _ hmem).trans (le_max_left _ _)) (norm_nonneg _)
          _ = max B1' 0 * max BT 0 * ‖a₁ - a₀‖ := by ring
      simpa using h
    have htri := norm_sub_le (pathInt (one M p') (fun τ => c' (β τ)))
      (pathInt (one M p) (fun τ => c (β τ)))
    simp only [Real.norm_eq_abs] at htri hbd_β hbd_β'
    have hη_le : η ≤ ε / (2 * M_v) := min_le_right _ _
    have hlt : (max B1 0 + max B1' 0 * max BT 0) * (2 * η) < ε := by
      have h1 : 2 * η ≤ ε / M_v := by
        have := mul_le_mul_of_nonneg_left hη_le (by norm_num : (0 : ℝ) ≤ 2)
        have h2 : 2 * (ε / (2 * M_v)) = ε / M_v := by field_simp [hMv_pos.ne']; ring
        linarith
      have h2 : (max B1 0 + max B1' 0 * max BT 0) * (2 * η) ≤
          (max B1 0 + max B1' 0 * max BT 0) * (ε / M_v) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have h3 : (max B1 0 + max B1' 0 * max BT 0) * (ε / M_v) < ε := by
        rw [mul_div_assoc', div_lt_iff₀ hMv_pos]
        dsimp only [M_v]
        nlinarith
      exact lt_of_le_of_lt h2 h3
    have hprod : (max B1 0 + max B1' 0 * max BT 0) * ‖a₁ - a₀‖ ≤
        (max B1 0 + max B1' 0 * max BT 0) * (2 * η) :=
      mul_le_mul_of_nonneg_left hnorm_a.le (by positivity)
    linarith
  -- Step 5: Assemble the total energy integral on `[-S, S] × [0, 2π]` and show it tends to `0`.
  have hE_to_zero : Tendsto (fun S : ℝ =>
      ∫ s in (-S)..S, ∫ t in (0 : ℝ)..(2 * Real.pi),
        rescaledFloerDensity σ (vertexPath v_idx) 0 1 vC ((s : ℂ) + (t : ℂ) * Complex.I))
      atTop (𝓝 0) := by
    -- Hamiltonian boundary term tends to `0` as `S → +∞`.
    have hH_tendsto : Tendsto (fun S : ℝ =>
        (1 / (2 * Real.pi)) * ∫ t in (0 : ℝ)..(2 * Real.pi),
          (σ.hamiltonian (AN.FloerSimplex.vertex v_idx) (vC ((S : ℂ) + (t : ℂ) * Complex.I))
            ((t / (2 * Real.pi) : ℝ) : AN.FloerTime) -
           σ.hamiltonian (AN.FloerSimplex.vertex v_idx) (vC (((-S : ℝ) : ℂ) + (t : ℂ) * Complex.I))
            ((t / (2 * Real.pi) : ℝ) : AN.FloerTime)))
        atTop (𝓝 0) := by
      have hH_unif : UniformContinuousOn
          (fun p : X × ℝ => σ.hamiltonian (AN.FloerSimplex.vertex v_idx) p.1 ((p.2 / (2 * Real.pi) : ℝ) : AN.FloerTime))
          (Set.univ ×ˢ Icc (0 : ℝ) (2 * Real.pi)) := by
        have hcont : Continuous (fun p : X × ℝ =>
            σ.hamiltonian (AN.FloerSimplex.vertex v_idx) p.1 ((p.2 / (2 * Real.pi) : ℝ) : AN.FloerTime)) :=
          (vertexHamiltonian σ v_idx).smooth.continuous.comp
            (continuous_fst.prod_mk (continuous_snd.div_const _))
        exact (isCompact_univ.prod isCompact_Icc).uniformContinuousOn_of_continuous hcont.continuousOn
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨δH, hδH_pos, hδH⟩ := Metric.uniformContinuousOn_iff.mp hH_unif (ε / 4) (by positivity)
      filter_upwards [hlim_pos δH hδH_pos, tendsto_neg_atTop_atBot.eventually (hlim_neg δH hδH_pos)] with S hp hn
      rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.pi))]
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 2 * Real.pi)
        (f := fun t =>
          σ.hamiltonian (AN.FloerSimplex.vertex v_idx) (vC ((S : ℂ) + (t : ℂ) * Complex.I))
            ((t / (2 * Real.pi) : ℝ) : AN.FloerTime) -
          σ.hamiltonian (AN.FloerSimplex.vertex v_idx) (vC (((-S : ℝ) : ℂ) + (t : ℂ) * Complex.I))
            ((t / (2 * Real.pi) : ℝ) : AN.FloerTime))
        (C := ε / 4 + ε / 4) fun t ht => by
        rw [uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at ht
        have ht_icc : t ∈ Icc (0 : ℝ) (2 * Real.pi) := Ioc_subset_Icc_self ht
        have h1 : dist (vC ((S : ℂ) + (t : ℂ) * Complex.I), t) (γ.angleLoop (t : AN.AngleCircle), t) < δH := by
          rw [Prod.dist_eq]; simp [hδH_pos, vC, hp (t : AN.AngleCircle)]
        have h2 : dist (vC (((-S : ℝ) : ℂ) + (t : ℂ) * Complex.I), t) (γ.angleLoop (t : AN.AngleCircle), t) < δH := by
          rw [Prod.dist_eq]; simp [hδH_pos, vC, hn (t : AN.AngleCircle)]
        have hd1 := hδH _ ⟨Set.mem_univ _, ht_icc⟩ _ ⟨Set.mem_univ _, ht_icc⟩ h1
        have hd2 := hδH _ ⟨Set.mem_univ _, ht_icc⟩ _ ⟨Set.mem_univ _, ht_icc⟩ h2
        rw [Real.norm_eq_abs]
        have := dist_triangle
          (σ.hamiltonian (AN.FloerSimplex.vertex v_idx) (vC ((S : ℂ) + (t : ℂ) * Complex.I)) ((t / (2 * Real.pi) : ℝ) : AN.FloerTime))
          (σ.hamiltonian (AN.FloerSimplex.vertex v_idx) (γ.angleLoop (t : AN.AngleCircle)) ((t / (2 * Real.pi) : ℝ) : AN.FloerTime))
          (σ.hamiltonian (AN.FloerSimplex.vertex v_idx) (vC (((-S : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ((t / (2 * Real.pi) : ℝ) : AN.FloerTime))
        simp only [Real.dist_eq] at this hd1 hd2
        rw [abs_sub_comm] at hd2
        linarith
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [Real.pi_pos] : (0 : ℝ) ≤ 2 * Real.pi - 0)] at hbd
      have hbd' : (1 / (2 * Real.pi)) * |∫ t in (0 : ℝ)..(2 * Real.pi),
          (σ.hamiltonian (AN.FloerSimplex.vertex v_idx) (vC ((S : ℂ) + (t : ℂ) * Complex.I))
            ((t / (2 * Real.pi) : ℝ) : AN.FloerTime) -
           σ.hamiltonian (AN.FloerSimplex.vertex v_idx) (vC (((-S : ℝ) : ℂ) + (t : ℂ) * Complex.I))
            ((t / (2 * Real.pi) : ℝ) : AN.FloerTime))| ≤ ε / 2 := by
        calc (1 / (2 * Real.pi)) * |∫ t in (0 : ℝ)..(2 * Real.pi), _|
            ≤ (1 / (2 * Real.pi)) * ((ε / 4 + ε / 4) * (2 * Real.pi - 0)) :=
              mul_le_mul_of_nonneg_left hbd (by positivity)
          _ = ε / 2 := by field_simp [Real.pi_ne_zero]; ring
      linarith
    -- Define the `ω` and `dH` integrands on `ℝ × ℝ`.
    let ωTerm : ℝ → ℝ → ℝ := fun s t =>
      M.symp.omega (vC ((s : ℂ) + (t : ℂ) * Complex.I))
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) vC ((s : ℂ) + (t : ℂ) * Complex.I) (1 : ℂ))
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) vC ((s : ℂ) + (t : ℂ) * Complex.I) Complex.I)
    let dHTerm : ℝ → ℝ → ℝ := fun s t =>
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ)
        (fun y => σ.hamiltonian (AN.FloerSimplex.vertex v_idx) y ((t / (2 * Real.pi) : ℝ) : AN.FloerTime))
        (vC ((s : ℂ) + (t : ℂ) * Complex.I))
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) vC ((s : ℂ) + (t : ℂ) * Complex.I) (1 : ℂ)) : ℝ)
    -- Pointwise density decomposition: `density = ωTerm + (1 / 2π) * dHTerm`.
    have hdens_eq : ∀ s t : ℝ,
        rescaledFloerDensity σ (vertexPath v_idx) 0 1 vC ((s : ℂ) + (t : ℂ) * Complex.I) =
        ωTerm s t + (1 / (2 * Real.pi)) * dHTerm s t := by
      intro s t
      have him : ((s : ℂ) + (t : ℂ) * Complex.I).im = t := by simp
      have h := rescaledFloerDensity_eq_omega_add_dH hFl (Set.mem_univ ((s : ℂ) + (t : ℂ) * Complex.I))
      refine h.trans ?_
      dsimp only [ωTerm, dHTerm]
      congr 1
      congr 1
      dsimp only
      rw [show (fun y => σ.hamiltonian (AN.FloerSimplex.vertex v_idx) y
            ((((s : ℂ) + (t : ℂ) * Complex.I).im / (2 * Real.pi) : ℝ) : AN.FloerTime)) =
          (fun y => σ.hamiltonian (AN.FloerSimplex.vertex v_idx) y
            ((t / (2 * Real.pi) : ℝ) : AN.FloerTime)) from by ext y; rw [him]]
      rfl
    -- Smoothness of `(s, t) ↦ H_v(vC(s + i t), t / 2π)` and its `s`-derivative `dHTerm`.
    let Hst : ℝ × ℝ → ℝ := fun q =>
      σ.hamiltonian (AN.FloerSimplex.vertex v_idx) (vC ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I))
        ((q.2 / (2 * Real.pi) : ℝ) : AN.FloerTime)
    have hHst_sm : ContDiff ℝ ∞ Hst := by
      have hvC_sm : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ (fun q : ℝ × ℝ => vC ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I)) := by
        have hlin : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ (fun q : ℝ × ℝ => (q.1 : ℂ) + (q.2 : ℂ) * Complex.I) :=
          ((Complex.ofRealCLM.contDiff.comp contDiff_fst).add
            ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)).contMDiff
        exact (contMDiffOn_univ.mp hFl.1).comp hlin
      have hpair : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) ∞
          (fun q : ℝ × ℝ => (vC ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I), q.2 / (2 * Real.pi))) :=
        hvC_sm.prod_mk ((contDiff_snd.div_const (2 * Real.pi)).contMDiff)
      exact contMDiff_iff_contDiff.mp ((vertexHamiltonian σ v_idx).smooth.comp hpair)
    have hdH_eq_deriv : ∀ s t : ℝ, HasDerivAt (fun s' => Hst (s', t)) (dHTerm s t) s := by
      intro s t
      let ιs : ℝ → ℂ := fun s' => (s' : ℂ) + (t : ℂ) * Complex.I
      have hιs_d : HasDerivAt ιs (1 : ℂ) s := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).add_const ((t : ℂ) * Complex.I)
      have hιs_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ιs s := hιs_d.differentiableAt.mdifferentiableAt
      have hvC_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) vC (ιs s) :=
        (contMDiffOn_univ.mp hFl.1).mdifferentiableAt (by simp)
      let Ht : X → ℝ := fun y =>
        σ.hamiltonian (AN.FloerSimplex.vertex v_idx) y ((t / (2 * Real.pi) : ℝ) : AN.FloerTime)
      have hHt_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) Ht (vC (ιs s)) :=
        ((vertexHamiltonian σ v_idx).smooth.comp (contMDiff_id.prod_mk contMDiff_const)).mdifferentiableAt (by simp)
      have hcomp_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Ht ∘ vC ∘ ιs) s :=
        hHt_md.comp s (hvC_md.comp s hιs_md)
      have hcomp_d : DifferentiableAt ℝ (fun s' => Hst (s', t)) s :=
        mdifferentiableAt_iff_differentiableAt.mp hcomp_md
      have hderiv_val : deriv (fun s' => Hst (s', t)) s = dHTerm s t := by
        have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Ht ∘ (vC ∘ ιs)) s (1 : ℝ) =
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) Ht (vC (ιs s)))
              ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) vC (ιs s)) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ιs s (1 : ℝ))) := by
          have ha := mfderiv_comp s (g := Ht) (f := vC ∘ ιs) hHt_md (hvC_md.comp s hιs_md)
          have hb := mfderiv_comp s (g := vC) (f := ιs) hvC_md hιs_md
          rw [ha, hb]; rfl
        have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ιs s (1 : ℝ) = (1 : ℂ) := by
          rw [mfderiv_eq_fderiv]
          change fderiv ℝ ιs s (1 : ℝ) = (1 : ℂ)
          rw [fderiv_deriv]; exact hιs_d.deriv
        have h3 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Ht ∘ (vC ∘ ιs)) s (1 : ℝ) = deriv (fun s' => Hst (s', t)) s := by
          rw [mfderiv_eq_fderiv]
          change fderiv ℝ (fun s' => Hst (s', t)) s (1 : ℝ) = deriv (fun s' => Hst (s', t)) s
          exact hcomp_d.hasFDerivAt.hasDerivAt.deriv.symm
        rw [← h3, h1, h2]
      rw [← hderiv_val]
      exact hcomp_d.hasDerivAt
    have hdH_cont : Continuous (fun q : ℝ × ℝ => dHTerm q.1 q.2) := by
      have heq : (fun q : ℝ × ℝ => dHTerm q.1 q.2) = fun q => fderiv ℝ Hst q (1, 0) := by
        funext ⟨s, t⟩
        have h1 := (hHst_sm.differentiable (by simp) (s, t)).hasFDerivAt.comp_hasDerivAt s
          ((hasDerivAt_id s).prod (hasDerivAt_const s t))
        exact (hdH_eq_deriv s t).unique (by simpa using h1)
      rw [heq]
      exact ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous).comp
        (hHst_sm.continuous_fderiv (by simp))
    have hdens_cont : Continuous (fun q : ℝ × ℝ =>
        rescaledFloerDensity σ (vertexPath v_idx) 0 1 vC ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I)) :=
      (continuous_iff_continuousOn_univ.mpr (rescaledFloerDensity_continuousOn isOpen_univ hFl)).comp
        ((Complex.continuous_ofReal.comp continuous_fst).add
          ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))
    have hω_cont : Continuous (fun q : ℝ × ℝ => ωTerm q.1 q.2) := by
      have heq : (fun q : ℝ × ℝ => ωTerm q.1 q.2) = fun q =>
          rescaledFloerDensity σ (vertexPath v_idx) 0 1 vC ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I) -
          (1 / (2 * Real.pi)) * dHTerm q.1 q.2 := by
        funext ⟨s, t⟩; linarith [hdens_eq s t]
      rw [heq]
      exact hdens_cont.sub (continuous_const.mul hdH_cont)
    -- Define the horizontal and vertical boundary terms for each `j < K`.
    let horiz : ℕ → ℝ → ℝ := fun j S =>
      (∫ t in tPt j..tPt (j + 1),
        one M (g.idx (yPt j)) (chartAt E (g.idx (yPt j)) (vC ((S : ℂ) + (t : ℂ) * Complex.I)))
          (deriv (fun t' : ℝ => chartAt E (g.idx (yPt j)) (vC ((S : ℂ) + (t' : ℂ) * Complex.I))) t)) -
      (∫ t in tPt j..tPt (j + 1),
        one M (g.idx (yPt j)) (chartAt E (g.idx (yPt j)) (vC (((-S : ℝ) : ℂ) + (t : ℂ) * Complex.I)))
          (deriv (fun t' : ℝ => chartAt E (g.idx (yPt j)) (vC (((-S : ℝ) : ℂ) + (t' : ℂ) * Complex.I))) t))
    let vertAt : ℕ → ℝ → ℝ → ℝ := fun j t₀ S =>
      ∫ s in (-S)..S,
        one M (g.idx (yPt j)) (chartAt E (g.idx (yPt j)) (vC ((s : ℂ) + (t₀ : ℂ) * Complex.I)))
          (deriv (fun s' : ℝ => chartAt E (g.idx (yPt j)) (vC ((s' : ℂ) + (t₀ : ℂ) * Complex.I))) s)
    let vertJump : ℕ → ℝ → ℝ := fun j S =>
      vertAt ((j + 1) % K) (tPt (j + 1)) S - vertAt j (tPt (j + 1)) S
    -- On each rectangle `[-S, S] × [tPt j, tPt (j + 1)]`, `green_rect` evaluates `∬ ωTerm`.
    have hrect : ∀ j < K, ∀ S : ℝ, 0 ≤ S →
        (∫ s in (-S)..S, ∫ t in tPt j..tPt (j + 1), ωTerm s t) =
        horiz j S - (vertAt j (tPt (j + 1)) S - vertAt j (tPt j) S) := by
      intro j hj S hS
      set y := yPt j
      set p := g.idx y
      set c := chartAt E p
      let F : ℝ × ℝ → E := fun q => c (vC ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I))
      have ht_le' : tPt j ≤ tPt (j + 1) := ht_mono j
      have hF_mem : ∀ s ∈ Icc (-S) S, ∀ t ∈ Icc (tPt j) (tPt (j + 1)), F (s, t) ∈ Bx g y := by
        intro s _ t ht
        exact Metric.ball_subset_ball (half_lt_self (g.rpos p)).le
          (g.near y _ (lt_trans (hv_near j hj s t ht) h2r_lt_ℓ)).2
      have hF_sm : ∀ s ∈ Icc (-S) S, ∀ t ∈ Icc (tPt j) (tPt (j + 1)), ContDiffAt ℝ 2 F (s, t) := by
        intro s _ t ht
        have hsrc : vC ((s : ℂ) + (t : ℂ) * Complex.I) ∈ c.source :=
          (g.near y _ (lt_trans (hv_near j hj s t ht) h2r_lt_ℓ)).1
        have hlin : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ (fun q : ℝ × ℝ => (q.1 : ℂ) + (q.2 : ℂ) * Complex.I) (s, t) :=
          ((Complex.ofRealCLM.contDiff.comp contDiff_fst).add
            ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)).contMDiff.contMDiffAt
        have hv_md : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ vC ((s : ℂ) + (t : ℂ) * Complex.I) :=
          (contMDiffOn_univ.mp hFl.1).contMDiffAt
        have hc_md : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c (vC ((s : ℂ) + (t : ℂ) * Complex.I)) :=
          contMDiffAt_extChartAt' hsrc
        exact (contMDiffAt_iff_contDiffAt.mp (hc_md.comp (s, t) (hv_md.comp (s, t) hlin))).of_le
          (WithTop.coe_le_coe.mpr le_top)
      have hgr := green_rect (W := Bx g y) Metric.isOpen_ball (fun x hx => one_smooth M g y hx)
        (by linarith : -S ≤ S) ht_le' hF_mem hF_sm
      rw [← hgr]
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le (by linarith : -S ≤ S)] at hs
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le ht_le'] at ht
      rw [one_d M g y (hF_mem s hs t ht)]
      have hsrc : vC ((s : ℂ) + (t : ℂ) * Complex.I) ∈ c.source :=
        (g.near y _ (lt_trans (hv_near j hj s t ht) h2r_lt_ℓ)).1
      -- Identify `deriv (s' ↦ F (s', t)) s` with `mfderiv c (mfderiv vC 1)` and similarly for `t`.
      have hvC_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) vC ((s : ℂ) + (t : ℂ) * Complex.I) :=
        (contMDiffOn_univ.mp hFl.1).mdifferentiableAt (by simp)
      have hc_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) c (vC ((s : ℂ) + (t : ℂ) * Complex.I)) :=
        (contMDiffAt_extChartAt' (n := ∞) hsrc).mdifferentiableAt (by simp)
      have hds_eq : deriv (fun s' => F (s', t)) s =
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (vC ((s : ℂ) + (t : ℂ) * Complex.I))
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) vC ((s : ℂ) + (t : ℂ) * Complex.I) (1 : ℂ)) := by
        let ιs : ℝ → ℂ := fun s' => (s' : ℂ) + (t : ℂ) * Complex.I
        have hιs_d : HasDerivAt ιs (1 : ℂ) s := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).add_const ((t : ℂ) * Complex.I)
        have hιs_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ιs s := hιs_d.differentiableAt.mdifferentiableAt
        have hcomp_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (c ∘ (vC ∘ ιs)) s :=
          hc_md.comp s (hvC_md.comp s hιs_md)
        have hcomp_d : DifferentiableAt ℝ (fun s' => F (s', t)) s :=
          mdifferentiableAt_iff_differentiableAt.mp hcomp_md
        have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (c ∘ (vC ∘ ιs)) s (1 : ℝ) =
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (vC (ιs s)))
              ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) vC (ιs s)) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ιs s (1 : ℝ))) := by
          rw [mfderiv_comp s (g := c) (f := vC ∘ ιs) hc_md (hvC_md.comp s hιs_md),
            mfderiv_comp s (g := vC) (f := ιs) hvC_md hιs_md]; rfl
        have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ιs s (1 : ℝ) = (1 : ℂ) := by
          rw [mfderiv_eq_fderiv]
          change fderiv ℝ ιs s (1 : ℝ) = (1 : ℂ)
          rw [fderiv_deriv]; exact hιs_d.deriv
        have h3 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (c ∘ (vC ∘ ιs)) s (1 : ℝ) = deriv (fun s' => F (s', t)) s := by
          rw [mfderiv_eq_fderiv]
          exact hcomp_d.hasFDerivAt.hasDerivAt.deriv.symm
        rw [← h3, h1, h2]
      have hdt_eq : deriv (fun t' => F (s, t')) t =
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (vC ((s : ℂ) + (t : ℂ) * Complex.I))
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) vC ((s : ℂ) + (t : ℂ) * Complex.I) Complex.I) := by
        let ιt : ℝ → ℂ := fun t' => (s : ℂ) + (t' : ℂ) * Complex.I
        have hιt_d : HasDerivAt ιt Complex.I t := by
          simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I).const_add (s : ℂ)
        have hιt_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ιt t := hιt_d.differentiableAt.mdifferentiableAt
        have hcomp_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (c ∘ (vC ∘ ιt)) t :=
          hc_md.comp t (hvC_md.comp t hιt_md)
        have hcomp_d : DifferentiableAt ℝ (fun t' => F (s, t')) t :=
          mdifferentiableAt_iff_differentiableAt.mp hcomp_md
        have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (c ∘ (vC ∘ ιt)) t (1 : ℝ) =
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (vC (ιt t)))
              ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) vC (ιt t)) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ιt t (1 : ℝ))) := by
          rw [mfderiv_comp t (g := c) (f := vC ∘ ιt) hc_md (hvC_md.comp t hιt_md),
            mfderiv_comp t (g := vC) (f := ιt) hvC_md hιt_md]; rfl
        have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ιt t (1 : ℝ) = Complex.I := by
          rw [mfderiv_eq_fderiv]
          change fderiv ℝ ιt t (1 : ℝ) = Complex.I
          rw [fderiv_deriv]; exact hιt_d.deriv
        have h3 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (c ∘ (vC ∘ ιt)) t (1 : ℝ) = deriv (fun t' => F (s, t')) t := by
          rw [mfderiv_eq_fderiv]
          exact hcomp_d.hasFDerivAt.hasDerivAt.deriv.symm
        rw [← h3, h1, h2]
      rw [hds_eq, hdt_eq, Target.form_apply]
      unfold AN.chartTwoForm
      dsimp only [F, ωTerm]
      have hds1 : dsymm p (c (vC ((s : ℂ) + (t : ℂ) * Complex.I)))
          (dchart p (vC ((s : ℂ) + (t : ℂ) * Complex.I))
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) vC ((s : ℂ) + (t : ℂ) * Complex.I) (1 : ℂ))) =
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) vC ((s : ℂ) + (t : ℂ) * Complex.I) (1 : ℂ) :=
        dsymm_dchart (E := E) hsrc
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) vC ((s : ℂ) + (t : ℂ) * Complex.I) (1 : ℂ))
      have hds2 : dsymm p (c (vC ((s : ℂ) + (t : ℂ) * Complex.I)))
          (dchart p (vC ((s : ℂ) + (t : ℂ) * Complex.I))
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) vC ((s : ℂ) + (t : ℂ) * Complex.I) Complex.I)) =
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) vC ((s : ℂ) + (t : ℂ) * Complex.I) Complex.I :=
        dsymm_dchart (E := E) hsrc
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) vC ((s : ℂ) + (t : ℂ) * Complex.I) Complex.I)
      have hm : mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm
          (extChartAt 𝓘(ℝ, E) p).target (c (vC ((s : ℂ) + (t : ℂ) * Complex.I))) =
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm (c (vC ((s : ℂ) + (t : ℂ) * Complex.I))) :=
        mfderivWithin_of_isOpen (isOpen_extChartAt_target p) (by rw [ext_target]; exact c.map_source hsrc)
      change _ = M.symp.omega (c.symm (c (vC ((s : ℂ) + (t : ℂ) * Complex.I))))
        (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm (extChartAt 𝓘(ℝ, E) p).target
          (c (vC ((s : ℂ) + (t : ℂ) * Complex.I))) _)
        (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm (extChartAt 𝓘(ℝ, E) p).target
          (c (vC ((s : ℂ) + (t : ℂ) * Complex.I))) _)
      rw [hm]
      change _ = M.symp.omega (c.symm (c (vC ((s : ℂ) + (t : ℂ) * Complex.I))))
        (dsymm p (c (vC ((s : ℂ) + (t : ℂ) * Complex.I)))
          (dchart p (vC ((s : ℂ) + (t : ℂ) * Complex.I))
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) vC ((s : ℂ) + (t : ℂ) * Complex.I) (1 : ℂ))))
        (dsymm p (c (vC ((s : ℂ) + (t : ℂ) * Complex.I)))
          (dchart p (vC ((s : ℂ) + (t : ℂ) * Complex.I))
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) vC ((s : ℂ) + (t : ℂ) * Complex.I) Complex.I)))
      rw [hds1, hds2, c.left_inv hsrc]
    -- For all `S ≥ 0`, assemble the total energy integral on `[-S, S] × [0, 2π]`.
    have hE_decomp : ∀ S : ℝ, 0 ≤ S →
        (∫ s in (-S)..S, ∫ t in (0 : ℝ)..(2 * Real.pi),
          rescaledFloerDensity σ (vertexPath v_idx) 0 1 vC ((s : ℂ) + (t : ℂ) * Complex.I)) =
        (∑ j ∈ Finset.range K, horiz j S) +
        (∑ j ∈ Finset.range K, vertJump j S) +
        (1 / (2 * Real.pi)) * ∫ t in (0 : ℝ)..(2 * Real.pi),
          (σ.hamiltonian (AN.FloerSimplex.vertex v_idx) (vC ((S : ℂ) + (t : ℂ) * Complex.I))
            ((t / (2 * Real.pi) : ℝ) : AN.FloerTime) -
           σ.hamiltonian (AN.FloerSimplex.vertex v_idx) (vC (((-S : ℝ) : ℂ) + (t : ℂ) * Complex.I))
            ((t / (2 * Real.pi) : ℝ) : AN.FloerTime)) := by
      intro S hS
      -- Split `density = ωTerm + (1 / 2π) * dHTerm`.
      have hsplit1 :
          (∫ s in (-S)..S, ∫ t in (0 : ℝ)..(2 * Real.pi),
            rescaledFloerDensity σ (vertexPath v_idx) 0 1 vC ((s : ℂ) + (t : ℂ) * Complex.I)) =
          (∫ s in (-S)..S, ∫ t in (0 : ℝ)..(2 * Real.pi), ωTerm s t) +
          (1 / (2 * Real.pi)) * (∫ s in (-S)..S, ∫ t in (0 : ℝ)..(2 * Real.pi), dHTerm s t) := by
        have hinner : ∀ s : ℝ,
            (∫ t in (0 : ℝ)..(2 * Real.pi),
              rescaledFloerDensity σ (vertexPath v_idx) 0 1 vC ((s : ℂ) + (t : ℂ) * Complex.I)) =
            (∫ t in (0 : ℝ)..(2 * Real.pi), ωTerm s t) +
            (1 / (2 * Real.pi)) * (∫ t in (0 : ℝ)..(2 * Real.pi), dHTerm s t) := by
          intro s
          simp_rw [hdens_eq s]
          have h1 : IntervalIntegrable (fun t : ℝ => ωTerm s t) volume 0 (2 * Real.pi) :=
            (hω_cont.comp (continuous_const.prod_mk continuous_id)).intervalIntegrable _ _
          have h2 : IntervalIntegrable (fun t : ℝ => (1 / (2 * Real.pi)) * dHTerm s t) volume 0 (2 * Real.pi) :=
            (continuous_const.mul (hdH_cont.comp (continuous_const.prod_mk continuous_id))).intervalIntegrable _ _
          rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul]
        simp_rw [hinner]
        have hcω : Continuous (fun s : ℝ => ∫ t in (0 : ℝ)..(2 * Real.pi), ωTerm s t) :=
          intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hω_cont _ _
        have hcdH : Continuous (fun s : ℝ => ∫ t in (0 : ℝ)..(2 * Real.pi), dHTerm s t) :=
          intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hdH_cont _ _
        rw [intervalIntegral.integral_add (hcω.intervalIntegrable _ _)
          ((continuous_const.mul hcdH).intervalIntegrable _ _), intervalIntegral.integral_const_mul]
      -- Evaluate `∬ ωTerm` by splitting `[0, 2π]` into `K` intervals and applying `hrect`.
      have hω_eval :
          (∫ s in (-S)..S, ∫ t in (0 : ℝ)..(2 * Real.pi), ωTerm s t) =
          (∑ j ∈ Finset.range K, horiz j S) + (∑ j ∈ Finset.range K, vertJump j S) := by
        have hpart : ∀ s : ℝ,
            (∫ t in (0 : ℝ)..(2 * Real.pi), ωTerm s t) =
            ∑ j ∈ Finset.range K, ∫ t in tPt j..tPt (j + 1), ωTerm s t := by
          intro s
          have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (a := tPt) (n := K)
            (f := fun t => ωTerm s t) fun j _ =>
              (hω_cont.comp (continuous_const.prod_mk continuous_id)).intervalIntegrable _ _
          have ht0 : tPt 0 = 0 := by simp [tPt]
          have htK : tPt K = 2 * Real.pi := by
            dsimp only [tPt]
            exact mul_div_cancel₀ (2 * Real.pi) (Nat.cast_ne_zero.mpr hK_pos.ne')
          rw [ht0, htK] at hsum
          exact hsum.symm
        simp_rw [hpart]
        rw [intervalIntegral.integral_finset_sum fun j _ =>
          (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hω_cont _ _).intervalIntegrable _ _]
        have hsub :
            (∑ j ∈ Finset.range K, ∫ s in (-S)..S, ∫ t in tPt j..tPt (j + 1), ωTerm s t) =
            ∑ j ∈ Finset.range K, (horiz j S - (vertAt j (tPt (j + 1)) S - vertAt j (tPt j) S)) :=
          Finset.sum_congr rfl fun j hj => hrect j (Finset.mem_range.mp hj) S hS
        rw [hsub]
        -- Reindex `∑ j ∈ range K, vertAt j (tPt j) S = ∑ j ∈ range K, vertAt ((j + 1) % K) (tPt (j + 1)) S`.
        have hcyc :
            (∑ j ∈ Finset.range K, vertAt j (tPt j) S) =
            ∑ j ∈ Finset.range K, vertAt ((j + 1) % K) (tPt (j + 1)) S := by
          obtain ⟨m, rfl⟩ : ∃ m, K = m + 1 := Nat.exists_eq_succ_of_ne_zero hK_pos.ne'
          rw [Finset.sum_range_succ', Finset.sum_range_succ]
          have hlast : vertAt ((m + 1) % (m + 1)) (tPt (m + 1)) S = vertAt 0 (tPt 0) S := by
            rw [Nat.mod_self]
            have ht0 : tPt 0 = 0 := by simp [tPt]
            have htK : tPt (m + 1) = 2 * Real.pi := by
              dsimp only [tPt]
              exact mul_div_cancel₀ (2 * Real.pi) (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))
            dsimp only [vertAt]
            rw [ht0, htK]
            have hper_s : ∀ s' : ℝ,
                vC ((s' : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * Complex.I) = vC ((s' : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) := by
              intro s'
              simpa using hvC_per (s' : ℂ)
            simp_rw [hper_s]
          rw [hlast]
          congr 1
          refine Finset.sum_congr rfl fun j hj => ?_
          have hlt : j + 1 < m + 1 := Nat.succ_lt_succ (Finset.mem_range.mp hj)
          rw [Nat.mod_eq_of_lt hlt]
        simp_rw [sub_sub_eq_add_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        dsimp only [vertJump]
        rw [hcyc]
        simp_rw [Finset.sum_sub_distrib]
        ring
      -- Evaluate `∬ dHTerm` by Fubini + FTC.
      have hdH_eval :
          (∫ s in (-S)..S, ∫ t in (0 : ℝ)..(2 * Real.pi), dHTerm s t) =
          ∫ t in (0 : ℝ)..(2 * Real.pi),
            (σ.hamiltonian (AN.FloerSimplex.vertex v_idx) (vC ((S : ℂ) + (t : ℂ) * Complex.I))
              ((t / (2 * Real.pi) : ℝ) : AN.FloerTime) -
             σ.hamiltonian (AN.FloerSimplex.vertex v_idx) (vC (((-S : ℝ) : ℂ) + (t : ℂ) * Complex.I))
              ((t / (2 * Real.pi) : ℝ) : AN.FloerTime)) := by
        rw [GreenRect.intervalIntegral_swap_of_continuousOn (by linarith : -S ≤ S)
          (by positivity : (0 : ℝ) ≤ 2 * Real.pi) hdH_cont.continuousOn]
        refine intervalIntegral.integral_congr fun t _ => ?_
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s _ => hdH_eq_deriv s t)
          ((hdH_cont.comp (continuous_id.prod_mk continuous_const)).intervalIntegrable _ _)
      rw [hsplit1, hω_eval, hdH_eval]
    -- Conclude `hE_to_zero` from `hhoriz`, `hvert`, and `hH_tendsto`.
    have hsum_h : Tendsto (fun S : ℝ => ∑ j ∈ Finset.range K, horiz j S) atTop (𝓝 0) := by
      have h := tendsto_finset_sum (Finset.range K) fun j hj => hhoriz j (Finset.mem_range.mp hj)
      rwa [Finset.sum_const_zero] at h
    have hsum_v : Tendsto (fun S : ℝ => ∑ j ∈ Finset.range K, vertJump j S) atTop (𝓝 0) := by
      have h := tendsto_finset_sum (Finset.range K) fun j hj => hvert j (Finset.mem_range.mp hj)
      rwa [Finset.sum_const_zero] at h
    have htot : Tendsto (fun S : ℝ =>
        (∑ j ∈ Finset.range K, horiz j S) +
        (∑ j ∈ Finset.range K, vertJump j S) +
        (1 / (2 * Real.pi)) * ∫ t in (0 : ℝ)..(2 * Real.pi),
          (σ.hamiltonian (AN.FloerSimplex.vertex v_idx) (vC ((S : ℂ) + (t : ℂ) * Complex.I))
            ((t / (2 * Real.pi) : ℝ) : AN.FloerTime) -
           σ.hamiltonian (AN.FloerSimplex.vertex v_idx) (vC (((-S : ℝ) : ℂ) + (t : ℂ) * Complex.I))
            ((t / (2 * Real.pi) : ℝ) : AN.FloerTime))) atTop (𝓝 0) := by
      have h := (hsum_h.add hsum_v).add hH_tendsto
      rwa [add_zero, add_zero] at h
    exact htot.congr' (Filter.eventually_ge_atTop (0 : ℝ) |>.mono fun S hS => (hE_decomp S hS).symm)
  -- Step 6: Deduce zero energy on every strip `(-R, R)` and apply `zero_energy_eq_orbit`.
  have hzero : ∀ R : ℝ, 0 < R →
      rescaledFloerEnergy σ (vertexPath v_idx) 0 1 vC {w : ℂ | -R < w.re ∧ w.re < R} = 0 := by
    intro R hR
    have hdens_cont : Continuous (fun q : ℝ × ℝ =>
        rescaledFloerDensity σ (vertexPath v_idx) 0 1 vC ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I)) :=
      (continuous_iff_continuousOn_univ.mpr (rescaledFloerDensity_continuousOn isOpen_univ hFl)).comp
        ((Complex.continuous_ofReal.comp continuous_fst).add
          ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))
    let gS : ℝ → ℝ := fun s =>
      ∫ t in (0 : ℝ)..(2 * Real.pi),
        rescaledFloerDensity σ (vertexPath v_idx) 0 1 vC ((s : ℂ) + (t : ℂ) * Complex.I)
    have hgS_cont : Continuous gS :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hdens_cont _ _
    have hgS_nn : ∀ s : ℝ, 0 ≤ gS s := fun s =>
      intervalIntegral.integral_nonneg (by positivity) fun t _ =>
        rescaledFloerDensity_nonneg _ _ _ _ _ _
    have hIR_nn : 0 ≤ ∫ s in (-R)..R, gS s :=
      intervalIntegral.integral_nonneg (by linarith) fun s _ => hgS_nn s
    have hIR_le : ∀ S : ℝ, R ≤ S → (∫ s in (-R)..R, gS s) ≤ ∫ s in (-S)..S, gS s := by
      intro S hRS
      have h1 : (∫ s in (-S)..(-R), gS s) + (∫ s in (-R)..R, gS s) = ∫ s in (-S)..R, gS s :=
        intervalIntegral.integral_add_adjacent_intervals
          (hgS_cont.intervalIntegrable _ _) (hgS_cont.intervalIntegrable _ _)
      have h2 : (∫ s in (-S)..R, gS s) + (∫ s in R..S, gS s) = ∫ s in (-S)..S, gS s :=
        intervalIntegral.integral_add_adjacent_intervals
          (hgS_cont.intervalIntegrable _ _) (hgS_cont.intervalIntegrable _ _)
      have ha : 0 ≤ ∫ s in (-S)..(-R), gS s :=
        intervalIntegral.integral_nonneg (by linarith) fun s _ => hgS_nn s
      have hb : 0 ≤ ∫ s in R..S, gS s :=
        intervalIntegral.integral_nonneg hRS fun s _ => hgS_nn s
      linarith
    have hIR_le0 : (∫ s in (-R)..R, gS s) ≤ 0 :=
      ge_of_tendsto hE_to_zero (Filter.eventually_ge_atTop R |>.mono hIR_le)
    have hIR_zero : (∫ s in (-R)..R, gS s) = 0 := le_antisymm hIR_le0 hIR_nn
    have hgS_zero : ∀ s ∈ Icc (-R) R, gS s = 0 := by
      have hae : ∀ᵐ (s' : ℝ) ∂(volume.restrict (Ioc (-R) R)), gS s' = 0 := by
        have h := (intervalIntegral.integral_eq_zero_iff_of_nonneg_ae
          (ae_of_all _ fun s => hgS_nn s) (hgS_cont.intervalIntegrable _ _)).mp hIR_zero
        exact ae_restrict_of_ae_restrict_of_subset Set.subset_union_left h
      intro s hs
      by_contra hne
      have hpos : 0 < gS s := lt_of_le_of_ne (hgS_nn s) (Ne.symm hne)
      obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.mp hgS_cont s (gS s / 2) (half_pos hpos)
      have hopen : IsOpen (Ioo (-R) R ∩ Metric.ball s δ) := isOpen_Ioo.inter Metric.isOpen_ball
      have hmeas_pos : 0 < volume (Ioo (-R) R ∩ Metric.ball s δ) := by
        refine hopen.measure_pos volume ?_
        by_cases hlt : s < R
        · refine ⟨min (s + δ / 2) ((s + R) / 2), ⟨lt_min (by linarith [hs.1, hδ]) (by linarith [hs.1, hR]), ?_⟩, ?_⟩
          · exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
          · have hmin_ge : s ≤ min (s + δ / 2) ((s + R) / 2) :=
              le_min (by linarith) (by linarith)
            rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [hmin_ge])]
            linarith [min_le_left (s + δ / 2) ((s + R) / 2)]
        · have hsR : s = R := le_antisymm hs.2 (not_lt.mp hlt)
          have hmax_lt : max (R - δ / 2) 0 < R := max_lt (by linarith) hR
          refine ⟨max (R - δ / 2) 0, ⟨by linarith [le_max_right (R - δ / 2) 0], hmax_lt⟩, ?_⟩
          rw [hsR, Metric.mem_ball, Real.dist_eq, abs_of_nonpos (by linarith [hmax_lt])]
          linarith [le_max_left (R - δ / 2) 0]
      have hsub : Ioo (-R) R ∩ Metric.ball s δ ⊆ {s' ∈ Ioc (-R) R | gS s' ≠ 0} := by
        intro s' ⟨hs'I, hs'B⟩
        refine ⟨⟨hs'I.1, hs'I.2.le⟩, ?_⟩
        have h1 := hball s' hs'B
        rw [Real.dist_eq] at h1
        linarith [(abs_lt.mp h1).1]
      have hzero_set : volume {s' ∈ Ioc (-R) R | gS s' ≠ 0} = 0 := by
        rw [ae_restrict_iff' measurableSet_Ioc] at hae
        exact measure_mono_null (fun x hx => fun h => hx.2 (h hx.1)) hae
      exact (ne_of_gt hmeas_pos) (measure_mono_null hsub hzero_set)
    -- Similarly, for every `s ∈ Icc (-R) R` and `t ∈ Icc 0 (2π)`, `rescaledFloerDensity (s + i t) = 0`.
    have hdens_zero_strip : ∀ s ∈ Icc (-R) R, ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi),
        rescaledFloerDensity σ (vertexPath v_idx) 0 1 vC ((s : ℂ) + (t : ℂ) * Complex.I) = 0 := by
      intro s hs t ht
      have h0 : gS s = 0 := hgS_zero s hs
      have hft_cont : Continuous (fun t' : ℝ =>
          rescaledFloerDensity σ (vertexPath v_idx) 0 1 vC ((s : ℂ) + (t' : ℂ) * Complex.I)) :=
        hdens_cont.comp (continuous_const.prod_mk continuous_id)
      have hae : ∀ᵐ (t' : ℝ) ∂(volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))),
          rescaledFloerDensity σ (vertexPath v_idx) 0 1 vC ((s : ℂ) + (t' : ℂ) * Complex.I) = 0 := by
        have h := (intervalIntegral.integral_eq_zero_iff_of_nonneg_ae
          (ae_of_all _ fun t' => rescaledFloerDensity_nonneg _ _ _ _ _ _)
          (hft_cont.intervalIntegrable _ _)).mp h0
        exact ae_restrict_of_ae_restrict_of_subset Set.subset_union_left h
      by_contra hne
      have hpos : 0 < rescaledFloerDensity σ (vertexPath v_idx) 0 1 vC ((s : ℂ) + (t : ℂ) * Complex.I) :=
        lt_of_le_of_ne (rescaledFloerDensity_nonneg _ _ _ _ _ _) (Ne.symm hne)
      obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.mp hft_cont t _ (half_pos hpos)
      have hopen : IsOpen (Ioo (0 : ℝ) (2 * Real.pi) ∩ Metric.ball t δ) := isOpen_Ioo.inter Metric.isOpen_ball
      have hmeas_pos : 0 < volume (Ioo (0 : ℝ) (2 * Real.pi) ∩ Metric.ball t δ) := by
        refine hopen.measure_pos volume ?_
        by_cases hlt : t < 2 * Real.pi
        · refine ⟨min (t + δ / 2) ((t + 2 * Real.pi) / 2), ⟨lt_min (by linarith [ht.1, hδ]) (by linarith [ht.1, Real.pi_pos]), ?_⟩, ?_⟩
          · exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
          · have hmin_ge : t ≤ min (t + δ / 2) ((t + 2 * Real.pi) / 2) :=
              le_min (by linarith) (by linarith)
            rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [hmin_ge])]
            linarith [min_le_left (t + δ / 2) ((t + 2 * Real.pi) / 2)]
        · have ht2 : t = 2 * Real.pi := le_antisymm ht.2 (not_lt.mp hlt)
          have hmax_lt : max (2 * Real.pi - δ / 2) Real.pi < 2 * Real.pi :=
            max_lt (by linarith) (by linarith [Real.pi_pos])
          refine ⟨max (2 * Real.pi - δ / 2) Real.pi, ⟨by linarith [Real.pi_pos, le_max_right (2 * Real.pi - δ / 2) Real.pi], hmax_lt⟩, ?_⟩
          rw [ht2, Metric.mem_ball, Real.dist_eq, abs_of_nonpos (by linarith [hmax_lt])]
          linarith [le_max_left (2 * Real.pi - δ / 2) Real.pi]
      have hsub : Ioo (0 : ℝ) (2 * Real.pi) ∩ Metric.ball t δ ⊆
          {t' ∈ Ioc (0 : ℝ) (2 * Real.pi) | rescaledFloerDensity σ (vertexPath v_idx) 0 1 vC ((s : ℂ) + (t' : ℂ) * Complex.I) ≠ 0} := by
        intro t' ⟨ht'I, ht'B⟩
        refine ⟨⟨ht'I.1, ht'I.2.le⟩, ?_⟩
        have h1 := hball t' ht'B
        rw [Real.dist_eq] at h1
        linarith [(abs_lt.mp h1).1]
      have hzero_set : volume {t' ∈ Ioc (0 : ℝ) (2 * Real.pi) |
          rescaledFloerDensity σ (vertexPath v_idx) 0 1 vC ((s : ℂ) + (t' : ℂ) * Complex.I) ≠ 0} = 0 := by
        rw [ae_restrict_iff' measurableSet_Ioc] at hae
        exact measure_mono_null (fun x hx => fun h => hx.2 (h hx.1)) hae
      exact (ne_of_gt hmeas_pos) (measure_mono_null hsub hzero_set)
    -- By `2π`-periodicity in `im`, `rescaledFloerDensity` vanishes on the entire strip `{-R < w.re < R}`.
    have hdens_zero_all : ∀ w : ℂ, -R < w.re → w.re < R →
        rescaledFloerDensity σ (vertexPath v_idx) 0 1 vC w = 0 := by
      intro w h1 h2
      set k : ℤ := ⌊w.im / (2 * Real.pi)⌋
      set t₀ : ℝ := w.im - (k : ℝ) * (2 * Real.pi)
      have ht₀_mem : t₀ ∈ Icc (0 : ℝ) (2 * Real.pi) := by
        have hfl := Int.floor_le (w.im / (2 * Real.pi))
        have hlt := Int.lt_floor_add_one (w.im / (2 * Real.pi))
        have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
        constructor
        · have := (le_div_iff₀ h2pi).mp hfl; dsimp only [t₀]; linarith
        · have := (div_lt_iff₀ h2pi).mp hlt; dsimp only [t₀]; linarith
      have hw_eq : w = ((w.re : ℂ) + (t₀ : ℂ) * Complex.I) + (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [t₀]
      rw [hw_eq, rescaledFloerDensity_add_im_period isOpen_univ (fun _ => Iff.rfl) hvC_per hFl.1 k (Set.mem_univ _)]
      exact hdens_zero_strip w.re ⟨h1.le, h2.le⟩ t₀ ht₀_mem
    unfold rescaledFloerEnergy
    have hmeas : MeasurableSet {w : ℂ | -R < w.re ∧ w.re < R} :=
      ((isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)).measurableSet
    rw [setLIntegral_congr_fun (g := fun _ => 0) hmeas (ae_of_all _ fun w hw => by simp [hdens_zero_all w hw.1 hw.2])]
    exact lintegral_zero
  intro s t
  set R : ℝ := |s| + 1
  have hR : 0 < R := by positivity
  obtain ⟨γ₀, hγ₀⟩ := zero_energy_eq_orbit (a := -R) (b := R) (by linarith) hvC_per
    ⟨hFl.1.mono (Set.subset_univ _), fun w _ => hFl.2 w (Set.mem_univ _)⟩ (hzero R hR)
  -- Wait: `γ₀` agrees with `v` on `(-R, R)` for ALL `R`, so `v (t, s)` is independent of `s`!
  -- By `hlim_pos`, `v (t, s) → γ.angleLoop t`, so `v (t, s) = γ.angleLoop t`!
  have hconst : ∀ s' : ℝ, v (t, s') = v (t, s) := by
    intro s'
    set R' : ℝ := max |s| |s'| + 1
    have hR' : 0 < R' := by positivity
    obtain ⟨γ₁, hγ₁⟩ := zero_energy_eq_orbit (a := -R') (b := R') (by linarith) hvC_per
      ⟨hFl.1.mono (Set.subset_univ _), fun w _ => hFl.2 w (Set.mem_univ _)⟩ (hzero R' hR')
    obtain ⟨r, hr_t⟩ := Quotient.exists_rep t
    have hr_t' : (r : AN.AngleCircle) = t := hr_t
    have h1 := hγ₁ ((s' : ℂ) + (r : ℂ) * Complex.I)
      (by simp [R']; linarith [neg_abs_le s', le_max_right |s| |s'|])
      (by simp [R']; linarith [le_abs_self s', le_max_right |s| |s'|])
    have h2 := hγ₁ ((s : ℂ) + (r : ℂ) * Complex.I)
      (by simp [R']; linarith [neg_abs_le s, le_max_left |s| |s'|])
      (by simp [R']; linarith [le_abs_self s, le_max_left |s| |s'|])
    simp only [vC, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
      Complex.mul_im, zero_add, hr_t'] at h1 h2
    rw [h1, h2]
  have ht1 : Tendsto (fun s' : ℝ => v (t, s')) atTop (𝓝 (γ.angleLoop t)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hlim_pos ε hε] with s' hs'
    exact hs' t
  have ht2 : Tendsto (fun s' : ℝ => v (t, s')) atTop (𝓝 (v (t, s))) := by
    simp_rw [hconst]; exact tendsto_const_nhds
  exact tendsto_nhds_unique ht2 ht1

end TargetStokes

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLocalBreakingNeck.TubeStokes
end
