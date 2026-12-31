import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.NormedSpace.HahnBanach.Extension
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.UniformSpace.UniformConvergence
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Fred.ApproxLift

/-!
# Finite-dimensional continuous injection into the zero locus of a `C¹` Banach submersion

If `F : E → H` is `C¹` near `0` between Banach spaces with `F 0 = 0`, `fderiv ℝ F 0` surjective,
and `LinearMap.ker (fderiv ℝ F 0)` infinite-dimensional, then for every `d : ℕ` and every `δ₁ > 0`
there is a continuous injection `γ : closedBall (0 : Fin d → ℝ) r → closedBall 0 δ₁ ∩ {w ∈ B | F w = 0}`.
-/

noncomputable section

open scoped ContDiff Topology
open Set Filter

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Fred

private lemma newton_zero_section
    {d : ℕ} {E E' H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (j : E' →L[ℝ] E) (hj_norm : ∀ x : E', ‖j x‖ = ‖x‖)
    {B : Set E} (hB_open : IsOpen B) {F : E → H} (hF_cd : ContDiffOn ℝ 1 F B)
    (L : E →L[ℝ] H) {C : ℝ} (hC : 0 < C)
    (hopen : ∀ y : H, ∃ x : E', L (j x) = y ∧ ‖x‖ ≤ C * ‖y‖)
    {δ₀ ρ₀ : ℝ} (hρ₀_pos : 0 < ρ₀)
    (hδ₀_B : Metric.closedBall (0 : E) δ₀ ⊆ B)
    (h3Cρ₀ : 3 * C * ρ₀ ≤ δ₀ / 2)
    (hmvt : ∀ a ∈ Metric.closedBall (0 : E) δ₀, ∀ b ∈ Metric.closedBall (0 : E) δ₀,
      ‖(F b - F a) - L (b - a)‖ ≤ (1 / (8 * C)) * ‖b - a‖)
    (ι : (Fin d → ℝ) →L[ℝ] E)
    {X : Set (Fin d → ℝ)} (hX_compact : IsCompact X)
    (hX_ι : ∀ v ∈ X, ‖ι v‖ ≤ δ₀ / 2)
    (hX_F : ∀ v ∈ X, ‖F (ι v)‖ ≤ ρ₀) :
    ∃ z_lim : (Fin d → ℝ) → E',
      ContinuousOn z_lim X ∧
      (∀ v ∈ X, ι v + j (z_lim v) ∈ Metric.closedBall (0 : E) δ₀) ∧
      (∀ v ∈ X, F (ι v + j (z_lim v)) = 0) := by
  classical
  let L' : E' →L[ℝ] H := L.comp j
  let State (n : ℕ) :=
    { z : (Fin d → ℝ) → E' //
      ContinuousOn z X ∧
      (∀ v ∈ X, ‖z v‖ ≤ 2 * C * ρ₀ * (1 - (1 / 2 : ℝ) ^ n)) ∧
      (∀ v ∈ X, ‖F (ι v + j (z v))‖ ≤ ρ₀ * (1 / 2 : ℝ) ^ n) }
  have h2Cρ : 0 ≤ 2 * C * ρ₀ := mul_nonneg (mul_nonneg (by norm_num) hC.le) hρ₀_pos.le
  have hstep : ∀ (n : ℕ) (s : State n),
      ∃ s' : State (n + 1), ∀ v ∈ X, ‖s'.1 v - s.1 v‖ ≤ C * (ρ₀ * (1 / 2 : ℝ) ^ n) := by
    intro n ⟨z, hz_cont, hz_norm, hz_F⟩
    have hρn_pos : 0 < ρ₀ * (1 / 2 : ℝ) ^ n := mul_pos hρ₀_pos (pow_pos (by norm_num) n)
    have hιz_in : ∀ v ∈ X, ι v + j (z v) ∈ Metric.closedBall (0 : E) δ₀ := by
      intro v hv
      rw [Metric.mem_closedBall, dist_zero_right]
      have hpow : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := pow_nonneg (by norm_num) n
      have hzn : ‖j (z v)‖ ≤ 2 * C * ρ₀ := by
        rw [hj_norm]
        calc ‖z v‖ ≤ 2 * C * ρ₀ * (1 - (1 / 2 : ℝ) ^ n) := hz_norm v hv
          _ ≤ 2 * C * ρ₀ * 1 := mul_le_mul_of_nonneg_left (sub_le_self 1 hpow) h2Cρ
          _ = 2 * C * ρ₀ := mul_one _
      calc ‖ι v + j (z v)‖ ≤ ‖ι v‖ + ‖j (z v)‖ := norm_add_le _ _
        _ ≤ δ₀ / 2 + 2 * C * ρ₀ := add_le_add (hX_ι v hv) hzn
        _ ≤ δ₀ := by linarith [h3Cρ₀, mul_nonneg hC.le hρ₀_pos.le]
    have hg_cont : ContinuousOn (fun v => F (ι v + j (z v))) X :=
      hF_cd.continuousOn.comp
        (ι.continuous.continuousOn.add (j.continuous.comp_continuousOn hz_cont))
        (fun v hv => hδ₀_B (hιz_in v hv))
    obtain ⟨h, hh_cont, hh_norm, hh_res⟩ :=
      exists_continuousOn_approx_lift L' hC hopen hX_compact hg_cont hρn_pos hz_F
    refine ⟨⟨fun v => z v - h v, hz_cont.sub hh_cont, ?_, ?_⟩, fun v hv => ?_⟩
    · intro v hv
      have h1 : ‖z v - h v‖ ≤ ‖z v‖ + ‖h v‖ := norm_sub_le _ _
      have h2 := hz_norm v hv
      have h3 := hh_norm v hv
      have h4 : 2 * C * ρ₀ * (1 - (1 / 2 : ℝ) ^ n) + C * (ρ₀ * (1 / 2 : ℝ) ^ n) =
          2 * C * ρ₀ * (1 - (1 / 2 : ℝ) ^ (n + 1)) := by ring
      linarith
    · intro v hv
      have ha : ι v + j (z v) ∈ Metric.closedBall (0 : E) δ₀ := hιz_in v hv
      have hb : ι v + j (z v - h v) ∈ Metric.closedBall (0 : E) δ₀ := by
        rw [Metric.mem_closedBall, dist_zero_right]
        have hpow0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := pow_nonneg (by norm_num) n
        have hzn : ‖z v‖ ≤ 2 * C * ρ₀ :=
          (hz_norm v hv).trans ((mul_le_mul_of_nonneg_left (sub_le_self 1 hpow0) h2Cρ).trans (mul_one _).le)
        have hhn : ‖h v‖ ≤ C * ρ₀ := by
          have hpow1 : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          exact (hh_norm v hv).trans (by nlinarith [mul_nonneg hC.le hρ₀_pos.le])
        have hzh : ‖j (z v - h v)‖ ≤ ‖z v‖ + ‖h v‖ := by
          rw [hj_norm]
          exact norm_sub_le (z v) (h v)
        calc ‖ι v + j (z v - h v)‖ ≤ ‖ι v‖ + ‖j (z v - h v)‖ := norm_add_le _ _
          _ ≤ δ₀ / 2 + 3 * C * ρ₀ := by linarith [hX_ι v hv]
          _ ≤ δ₀ := by linarith [h3Cρ₀]
      have hba : (ι v + j (z v - h v)) - (ι v + j (z v)) = -j (h v) := by
        rw [map_sub]
        abel
      have hm := hmvt _ ha _ hb
      rw [hba, norm_neg, map_neg, sub_neg_eq_add] at hm
      have hsplit : F (ι v + j (z v - h v)) =
          ((F (ι v + j (z v - h v)) - F (ι v + j (z v))) + L (j (h v))) -
          (L' (h v) - F (ι v + j (z v))) := by
        change F (ι v + j (z v - h v)) =
          ((F (ι v + j (z v - h v)) - F (ι v + j (z v))) + L (j (h v))) -
          (L (j (h v)) - F (ι v + j (z v)))
        abel
      have hnorm : ‖F (ι v + j (z v - h v))‖ ≤
          (1 / (8 * C)) * ‖j (h v)‖ + ‖L' (h v) - F (ι v + j (z v))‖ := by
        rw [hsplit]
        exact (norm_sub_le _ _).trans (add_le_add hm le_rfl)
      have h1 : (1 / (8 * C)) * ‖j (h v)‖ ≤ (ρ₀ * (1 / 2 : ℝ) ^ n) / 8 := by
        have hhh : ‖j (h v)‖ ≤ C * (ρ₀ * (1 / 2 : ℝ) ^ n) := by rw [hj_norm]; exact hh_norm v hv
        have := mul_le_mul_of_nonneg_left hhh (by positivity : (0 : ℝ) ≤ 1 / (8 * C))
        have hEq : (1 / (8 * C)) * (C * (ρ₀ * (1 / 2 : ℝ) ^ n)) = (ρ₀ * (1 / 2 : ℝ) ^ n) / 8 := by
          field_simp [hC.ne']
          ring
        linarith
      have h2 := hh_res v hv
      have h3 : (ρ₀ * (1 / 2 : ℝ) ^ n) / 8 + (ρ₀ * (1 / 2 : ℝ) ^ n) / 8 ≤
          ρ₀ * (1 / 2 : ℝ) ^ (n + 1) := by
        have : ρ₀ * (1 / 2 : ℝ) ^ (n + 1) = (ρ₀ * (1 / 2 : ℝ) ^ n) / 2 := by ring
        linarith
      linarith
    · show ‖(z v - h v) - z v‖ ≤ C * (ρ₀ * (1 / 2 : ℝ) ^ n)
      have : (z v - h v) - z v = -h v := by abel
      rw [this, norm_neg]
      exact hh_norm v hv
  let z0 : State 0 := ⟨fun _ => 0, continuousOn_const,
    fun _ _ => by simp, fun v hv => by simpa [map_zero] using hX_F v hv⟩
  let seq : ∀ n, State n := Nat.rec z0 (fun n s => (hstep n s).choose)
  have hseq_diff : ∀ n, ∀ v ∈ X, ‖(seq (n + 1)).1 v - (seq n).1 v‖ ≤ C * ρ₀ * (1 / 2 : ℝ) ^ n :=
    fun n v hv => by
      have := (hstep n (seq n)).choose_spec v hv
      simpa [seq, mul_assoc] using this
  have hcauchy : ∀ v ∈ X, CauchySeq (fun n => (seq n).1 v) := fun v hv =>
    cauchySeq_of_le_geometric (1 / 2) (C * ρ₀) (by norm_num) fun n => by
      rw [dist_eq_norm, norm_sub_rev]
      exact hseq_diff n v hv
  let z_lim : (Fin d → ℝ) → E' := fun v =>
    if hv : v ∈ X then (cauchySeq_tendsto_of_complete (hcauchy v hv)).choose else 0
  have hz_tendsto : ∀ v ∈ X, Tendsto (fun n => (seq n).1 v) atTop (𝓝 (z_lim v)) := fun v hv => by
    simp only [z_lim, dif_pos hv]
    exact (cauchySeq_tendsto_of_complete (hcauchy v hv)).choose_spec
  have hdist_tail : ∀ n, ∀ v ∈ X, dist ((seq n).1 v) (z_lim v) ≤ 2 * (C * ρ₀) * (1 / 2 : ℝ) ^ n := by
    intro n v hv
    have hle := dist_le_of_le_geometric_of_tendsto (1 / 2) (C * ρ₀) (by norm_num)
      (fun k => by rw [dist_eq_norm, norm_sub_rev]; exact hseq_diff k v hv) (hz_tendsto v hv) n
    have hEq : C * ρ₀ * (1 / 2 : ℝ) ^ n / (1 - 1 / 2) = 2 * (C * ρ₀) * (1 / 2 : ℝ) ^ n := by ring
    linarith
  have hpow0 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hunif : TendstoUniformlyOn (fun n v => (seq n).1 v) z_lim atTop X := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hlim : Tendsto (fun n : ℕ => 2 * (C * ρ₀) * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
      have := hpow0.const_mul (2 * (C * ρ₀))
      rwa [mul_zero] at this
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) ε hε
    filter_upwards [Filter.eventually_ge_atTop N] with n hn v hv
    rw [dist_comm]
    have hnonneg : 0 ≤ 2 * (C * ρ₀) * (1 / 2 : ℝ) ^ n :=
      mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg hC.le hρ₀_pos.le))
        (pow_nonneg (by norm_num) n)
    have h2 : 2 * (C * ρ₀) * (1 / 2 : ℝ) ^ n < ε := by
      have := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] at this
      exact this
    exact lt_of_le_of_lt (hdist_tail n v hv) h2
  have hzlim_cont : ContinuousOn z_lim X :=
    hunif.continuousOn (Filter.Eventually.of_forall fun n => (seq n).2.1)
  have hγ_in_δ₀ : ∀ v ∈ X, ι v + j (z_lim v) ∈ Metric.closedBall (0 : E) δ₀ := by
    intro v hv
    rw [Metric.mem_closedBall, dist_zero_right]
    have hzn : ‖z_lim v‖ ≤ 2 * C * ρ₀ := by
      refine le_of_tendsto (hz_tendsto v hv).norm (Filter.Eventually.of_forall fun n => ?_)
      have hpow : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := pow_nonneg (by norm_num) n
      exact ((seq n).2.2.1 v hv).trans
        ((mul_le_mul_of_nonneg_left (sub_le_self 1 hpow) h2Cρ).trans (mul_one _).le)
    have hjzn : ‖j (z_lim v)‖ ≤ 2 * C * ρ₀ := by rw [hj_norm]; exact hzn
    calc ‖ι v + j (z_lim v)‖ ≤ ‖ι v‖ + ‖j (z_lim v)‖ := norm_add_le _ _
      _ ≤ δ₀ / 2 + 2 * C * ρ₀ := add_le_add (hX_ι v hv) hjzn
      _ ≤ δ₀ := by linarith [h3Cρ₀, mul_nonneg hC.le hρ₀_pos.le]
  have hγ_F : ∀ v ∈ X, F (ι v + j (z_lim v)) = 0 := by
    intro v hv
    have htF : Tendsto (fun n => F (ι v + j ((seq n).1 v))) atTop (𝓝 (F (ι v + j (z_lim v)))) :=
      (hF_cd.continuousOn.continuousAt (hB_open.mem_nhds (hδ₀_B (hγ_in_δ₀ v hv)))).tendsto.comp
        (tendsto_const_nhds.add (j.continuous.continuousAt.tendsto.comp (hz_tendsto v hv)))
    have hρ0lim : Tendsto (fun n : ℕ => ρ₀ * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
      have := hpow0.const_mul ρ₀
      rwa [mul_zero] at this
    have hnorm0 : Tendsto (fun n => ‖F (ι v + j ((seq n).1 v))‖) atTop (𝓝 0) :=
      squeeze_zero (fun _ => norm_nonneg _) (fun n => (seq n).2.2.2 v hv) hρ0lim
    exact norm_eq_zero.mp (tendsto_nhds_unique htF.norm hnorm0)
  exact ⟨z_lim, hzlim_cont, hγ_in_δ₀, hγ_F⟩

/-- If `F : E → H` is a `C¹` submersion at `0` between Banach spaces with `F 0 = 0` and
infinite-dimensional kernel `ker (fderiv ℝ F 0)`, then for every `d : ℕ` and `δ₁ > 0` there is a
continuous injection from a compact ball in `ℝ^d` into `closedBall 0 δ₁ ∩ {w ∈ B | F w = 0}`. -/
theorem exists_continuousOn_injOn_zero_locus
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {B : Set E} (hB_open : IsOpen B) (h0B : (0 : E) ∈ B)
    {F : E → H} (hF0 : F 0 = 0) (hF_cd : ContDiffOn ℝ 1 F B)
    (hsurj : Function.Surjective (fderiv ℝ F 0))
    (hinf : ¬ FiniteDimensional ℝ (LinearMap.ker (fderiv ℝ F 0)))
    (d : ℕ) (δ₁ : ℝ) (hδ₁ : 0 < δ₁) :
    ∃ (r : ℝ) (γ : (Fin d → ℝ) → E),
      0 < r ∧
      (∀ v ∈ Metric.closedBall (0 : Fin d → ℝ) r,
        γ v ∈ Metric.closedBall (0 : E) δ₁ ∧ γ v ∈ B ∧ F (γ v) = 0) ∧
      ContinuousOn γ (Metric.closedBall (0 : Fin d → ℝ) r) ∧
      Set.InjOn γ (Metric.closedBall (0 : Fin d → ℝ) r) := by
  classical
  let L : E →L[ℝ] H := fderiv ℝ F 0
  let K : Submodule ℝ E := LinearMap.ker L
  obtain ⟨vK, hvK⟩ := exists_linearIndependent_of_not_finiteDimensional hinf d
  let vE : Fin d → E := fun i => (vK i).val
  have hvE : LinearIndependent ℝ vE :=
    hvK.map' K.subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  let W : Submodule ℝ E := Submodule.span ℝ (Set.range vE)
  haveI : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (Set.finite_range vE)
  have hWK : W ≤ K := Submodule.span_le.mpr (by
    rintro _ ⟨i, rfl⟩
    exact (vK i).property)
  let b : Basis (Fin d) ℝ W := Basis.span hvE
  have hext : ∀ j : Fin d, ∃ g : E →L[ℝ] ℝ, ∀ x : W, g x = b.coord j x := fun j => by
    obtain ⟨g, hg, _⟩ := exists_extension_norm_eq W (b.coord j).toContinuousLinearMap
    exact ⟨g, hg⟩
  choose lam hlam using hext
  let P : E →L[ℝ] (Fin d → ℝ) := ContinuousLinearMap.pi lam
  let ι : (Fin d → ℝ) →L[ℝ] E :=
    W.subtypeL.comp b.equivFun.symm.toLinearMap.toContinuousLinearMap
  have hι_mem_W : ∀ u, ι u ∈ W := fun u => (b.equivFun.symm u).property
  have hι_mem_K : ∀ u, ι u ∈ K := fun u => hWK (hι_mem_W u)
  have hPι : ∀ u, P (ι u) = u := by
    intro u
    ext j
    change lam j (b.equivFun.symm u : W) = u j
    rw [hlam j (b.equivFun.symm u)]
    change b.equivFun (b.equivFun.symm u) j = u j
    rw [LinearEquiv.apply_symm_apply]
  let E' : Submodule ℝ E := LinearMap.ker P
  have hE'_closed : IsClosed (E' : Set E) := isClosed_singleton.preimage P.continuous
  haveI : CompleteSpace E' := hE'_closed.completeSpace_coe
  let L' : E' →L[ℝ] H := L.comp E'.subtypeL
  have hL'_surj : Function.Surjective L' := by
    intro y
    obtain ⟨w, hw⟩ := hsurj y
    have hmem : w - ι (P w) ∈ E' := by
      change P (w - ι (P w)) = 0
      rw [map_sub, hPι, sub_self]
    refine ⟨⟨w - ι (P w), hmem⟩, ?_⟩
    change L (w - ι (P w)) = y
    rw [map_sub, hw, hι_mem_K (P w), sub_zero]
  obtain ⟨C, hC, hopen⟩ := exists_preimage_norm_le_of_surjective L' hL'_surj
  have hF_deriv_cont : ContinuousOn (fderiv ℝ F) B :=
    hF_cd.continuousOn_fderiv_of_isOpen hB_open le_rfl
  have hF_deriv_at : ContinuousAt (fderiv ℝ F) 0 :=
    hF_deriv_cont.continuousAt (hB_open.mem_nhds h0B)
  have hε_pos : (0 : ℝ) < 1 / (8 * C) := by positivity
  obtain ⟨δ_B, hδB_pos, hδB_sub⟩ := Metric.isOpen_iff.mp hB_open 0 h0B
  obtain ⟨δ_d, hδd_pos, hδd_close⟩ := Metric.continuousAt_iff.mp hF_deriv_at (1 / (8 * C)) hε_pos
  let δ₀ : ℝ := min (min (δ_B / 2) (δ_d / 2)) δ₁
  have hδ₀_pos : 0 < δ₀ := lt_min (lt_min (half_pos hδB_pos) (half_pos hδd_pos)) hδ₁
  have hδ₀_B : Metric.closedBall (0 : E) δ₀ ⊆ B := fun w hw => by
    apply hδB_sub
    rw [Metric.mem_ball, dist_zero_right]
    have h1 : ‖w‖ ≤ δ₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
    have h2 : δ₀ ≤ δ_B / 2 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hδ₀_deriv : ∀ w ∈ Metric.closedBall (0 : E) δ₀,
      ‖fderiv ℝ F w - L‖ ≤ 1 / (8 * C) := fun w hw => by
    have h1 : ‖w‖ ≤ δ₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
    have h2 : δ₀ ≤ δ_d / 2 := (min_le_left _ _).trans (min_le_right _ _)
    have hlt : dist w 0 < δ_d := by rw [dist_zero_right]; linarith
    have hd := hδd_close hlt
    rw [dist_eq_norm] at hd
    exact hd.le
  have hδ₀_diff : ∀ w ∈ Metric.closedBall (0 : E) δ₀, DifferentiableAt ℝ F w := fun w hw =>
    (hF_cd.differentiableOn le_rfl).differentiableAt (hB_open.mem_nhds (hδ₀_B hw))
  have hmvt : ∀ a ∈ Metric.closedBall (0 : E) δ₀, ∀ b ∈ Metric.closedBall (0 : E) δ₀,
      ‖(F b - F a) - L (b - a)‖ ≤ (1 / (8 * C)) * ‖b - a‖ := by
    intro a ha b hb
    let G : E → H := fun w => F w - L w
    have hG_diff : ∀ w ∈ Metric.closedBall (0 : E) δ₀,
        HasFDerivWithinAt G (fderiv ℝ F w - L) (Metric.closedBall (0 : E) δ₀) w := fun w hw =>
      ((hδ₀_diff w hw).hasFDerivAt.sub L.hasFDerivAt).hasFDerivWithinAt
    have h := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hG_diff hδ₀_deriv
      (convex_closedBall (0 : E) δ₀) ha hb
    have hEq : G b - G a = (F b - F a) - L (b - a) := by
      dsimp [G]
      rw [map_sub]
      abel
    rwa [hEq] at h
  let ρ₀ : ℝ := δ₀ / (6 * C)
  have hρ₀_pos : 0 < ρ₀ := by positivity
  have h3Cρ₀ : 3 * C * ρ₀ ≤ δ₀ / 2 := by
    dsimp [ρ₀]
    have : 3 * C * (δ₀ / (6 * C)) = δ₀ / 2 := by field_simp [hC.ne']; ring
    exact this.le
  have hF_at0 : ContinuousAt F (ι 0) := by
    rw [map_zero]
    exact hF_cd.continuousOn.continuousAt (hB_open.mem_nhds h0B)
  have hFι_cont : ContinuousAt (fun v => F (ι v)) 0 :=
    hF_at0.comp ι.continuous.continuousAt
  obtain ⟨r₁, hr₁_pos, hr₁_F⟩ := Metric.continuousAt_iff.mp hFι_cont ρ₀ hρ₀_pos
  obtain ⟨r₂, hr₂_pos, hr₂_ι⟩ := Metric.continuousAt_iff.mp ι.continuous.continuousAt (δ₀ / 2)
    (half_pos hδ₀_pos)
  let r : ℝ := min (r₁ / 2) (r₂ / 2)
  have hr_pos : 0 < r := lt_min (half_pos hr₁_pos) (half_pos hr₂_pos)
  let X : Set (Fin d → ℝ) := Metric.closedBall 0 r
  have hX_ι : ∀ v ∈ X, ‖ι v‖ ≤ δ₀ / 2 := fun v hv => by
    have h1 : dist v 0 < r₂ := by
      have : dist v 0 ≤ r := Metric.mem_closedBall.mp hv
      have : r ≤ r₂ / 2 := min_le_right _ _
      linarith
    simpa [dist_zero_right] using (hr₂_ι h1).le
  have hX_F : ∀ v ∈ X, ‖F (ι v)‖ ≤ ρ₀ := fun v hv => by
    have h1 : dist v 0 < r₁ := by
      have : dist v 0 ≤ r := Metric.mem_closedBall.mp hv
      have : r ≤ r₁ / 2 := min_le_left _ _
      linarith
    simpa [dist_zero_right, hF0] using (hr₁_F h1).le
  obtain ⟨z_lim, hzlim_cont, hγ_in_δ₀, hγ_F⟩ :=
    newton_zero_section E'.subtypeL (fun _ => rfl) hB_open hF_cd L hC hopen hρ₀_pos
      hδ₀_B h3Cρ₀ hmvt ι (isCompact_closedBall 0 r) hX_ι hX_F
  let γ : (Fin d → ℝ) → E := fun v => ι v + (z_lim v).val
  have hγ_cont : ContinuousOn γ X :=
    ι.continuous.continuousOn.add (continuous_subtype_val.comp_continuousOn hzlim_cont)
  have hγ_inj : Set.InjOn γ X := by
    intro v₁ _ v₂ _ hEq
    have hP := congrArg P hEq
    change P (ι v₁ + (z_lim v₁).val) = P (ι v₂ + (z_lim v₂).val) at hP
    rw [map_add, map_add, hPι, hPι, (z_lim v₁).property, (z_lim v₂).property,
      add_zero, add_zero] at hP
    exact hP
  refine ⟨r, γ, hr_pos, fun v hv => ⟨?_, hδ₀_B (hγ_in_δ₀ v hv), hγ_F v hv⟩, hγ_cont, hγ_inj⟩
  exact Metric.closedBall_subset_closedBall (min_le_right _ _) (hγ_in_δ₀ v hv)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Fred
end
