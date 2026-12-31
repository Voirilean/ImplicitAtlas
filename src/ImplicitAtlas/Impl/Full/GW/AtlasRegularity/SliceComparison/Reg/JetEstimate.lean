import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization.Extension.Basic
import ImplicitAtlas.Impl.Full.GW.VerticalModel.Analysis

/-!
# Classical-to-Sobolev Jet Estimates (`JetEstimate`)

Helper lemmas relating classical `ContDiffOn` functions on open neighborhoods of `closure K` to
`HasChartWeakJet` and `chartSobolevNorm`, plus Schwarz symmetry for time-differentiation and a
uniform Taylor remainder bound via the Mean Value Theorem and the tube lemma.
-/

noncomputable section

open scoped ContDiff Topology ENNReal
open Filter Set Topology MeasureTheory
open ImplicitAtlas.Full

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Reg

/-- Iterated classical directional derivative along a word of directions in `EL.PlaneCoord`. -/
def iterDirDeriv : List EL.PlaneCoord → (EL.PlaneCoord → ℝ) → (EL.PlaneCoord → ℝ)
  | [], f => f
  | u :: w, f => fun y => fderiv ℝ (iterDirDeriv w f) y u

lemma contDiffOn_iterDirDeriv (w : List EL.PlaneCoord) {m : ℕ} {U : Set EL.PlaneCoord}
    (hU : IsOpen U) {f : EL.PlaneCoord → ℝ} (hf : ContDiffOn ℝ (m + w.length) f U) :
    ContDiffOn ℝ m (iterDirDeriv w f) U := by
  induction w generalizing m with
  | nil => simpa [iterDirDeriv] using hf
  | cons u w ih =>
    have hf' : ContDiffOn ℝ ((m + 1) + w.length) f U := by
      simpa [List.length_cons, add_assoc, add_comm, add_left_comm] using hf
    exact (ContinuousLinearMap.apply ℝ ℝ u).contDiff.comp_contDiffOn
      ((ih hf').fderiv_of_isOpen hU (by norm_cast))

lemma iterDirDeriv_sub (w : List EL.PlaneCoord) {U : Set EL.PlaneCoord} (hU : IsOpen U)
    {f₁ f₂ : EL.PlaneCoord → ℝ}
    (hf₁ : ContDiffOn ℝ w.length f₁ U) (hf₂ : ContDiffOn ℝ w.length f₂ U) :
    ∀ y ∈ U, iterDirDeriv w (fun x => f₁ x - f₂ x) y =
      iterDirDeriv w f₁ y - iterDirDeriv w f₂ y := by
  induction w with
  | nil => intro y _; rfl
  | cons u w ih =>
    intro y hy
    have hd1 : DifferentiableAt ℝ (iterDirDeriv w f₁) y :=
      ((contDiffOn_iterDirDeriv w (m := 1) hU (by simpa [add_comm] using hf₁) y hy).contDiffAt
        (hU.mem_nhds hy)).differentiableAt le_rfl
    have hd2 : DifferentiableAt ℝ (iterDirDeriv w f₂) y :=
      ((contDiffOn_iterDirDeriv w (m := 1) hU (by simpa [add_comm] using hf₂) y hy).contDiffAt
        (hU.mem_nhds hy)).differentiableAt le_rfl
    have hev : iterDirDeriv w (fun x => f₁ x - f₂ x) =ᶠ[𝓝 y]
        fun x => iterDirDeriv w f₁ x - iterDirDeriv w f₂ x := by
      filter_upwards [hU.mem_nhds hy] with x hx
      exact ih (hf₁.of_le (by exact_mod_cast Nat.le_succ _))
        (hf₂.of_le (by exact_mod_cast Nat.le_succ _)) x hx
    change fderiv ℝ (iterDirDeriv w (fun x => f₁ x - f₂ x)) y u = _
    rw [hev.fderiv_eq, (hd1.hasFDerivAt.sub hd2.hasFDerivAt).fderiv]; rfl

lemma iterDirDeriv_smul (w : List EL.PlaneCoord) {U : Set EL.PlaneCoord} (hU : IsOpen U)
    (c : ℝ) {f : EL.PlaneCoord → ℝ} (hf : ContDiffOn ℝ w.length f U) :
    ∀ y ∈ U, iterDirDeriv w (fun x => c * f x) y = c * iterDirDeriv w f y := by
  induction w with
  | nil => intro y _; rfl
  | cons u w ih =>
    intro y hy
    have hd : DifferentiableAt ℝ (iterDirDeriv w f) y :=
      ((contDiffOn_iterDirDeriv w (m := 1) hU (by simpa [add_comm] using hf) y hy).contDiffAt
        (hU.mem_nhds hy)).differentiableAt le_rfl
    have hev : iterDirDeriv w (fun x => c * f x) =ᶠ[𝓝 y] fun x => c * iterDirDeriv w f x := by
      filter_upwards [hU.mem_nhds hy] with x hx
      exact ih (hf.of_le (by exact_mod_cast Nat.le_succ _)) x hx
    change fderiv ℝ (iterDirDeriv w (fun x => c * f x)) y u = _
    rw [hev.fderiv_eq, (hd.hasFDerivAt.const_mul c).fderiv]; rfl

lemma chartWeakDerivWord_iterDirDeriv (w : List EL.PlaneCoord)
    {K U : Set EL.PlaneCoord} (hK : IsOpen K) (hKU : K ⊆ U) {f : EL.PlaneCoord → ℝ}
    (hf : ContDiffOn ℝ w.length f U) :
    EL.chartWeakDerivWord K w f (iterDirDeriv w f) := by
  induction w with
  | nil => exact Filter.EventuallyEq.rfl
  | cons u w ih =>
    have hw := contDiffOn_iterDirDeriv w hK ((by simpa [add_comm] using hf : ContDiffOn ℝ (1 + w.length) f U).mono hKU)
    exact ⟨iterDirDeriv w f, ih (hf.of_le (by exact_mod_cast Nat.le_succ _)),
      ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization.extClassical_weak
        hK hw⟩

lemma hasChartWeakJet_of_contDiffOn {K U : Set EL.PlaneCoord} {k : ℕ} {p : ℝ}
    (hK : IsOpen K) (hU : IsOpen U) (hK_comp : IsCompact (closure K)) (hKU : closure K ⊆ U)
    {f : EL.PlaneCoord → ℝ} (hf : ContDiffOn ℝ k f U) :
    EL.HasChartWeakJet K k (ENNReal.ofReal p) f
      (fun ab => iterDirDeriv (EL.chartDirectionWord ab) f) := by
  haveI : IsFiniteMeasure (volume.restrict K) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono subset_closure) hK_comp.measure_lt_top
  intro ab hab
  have hlen : (EL.chartDirectionWord ab).length ≤ k := by
    simp only [EL.chartDirectionWord, List.length_append, List.length_replicate]
    exact (Finset.mem_filter.mp hab).2
  have hfm : ContDiffOn ℝ (EL.chartDirectionWord ab).length f U :=
    hf.of_le (by exact_mod_cast hlen)
  refine ⟨chartWeakDerivWord_iterDirDeriv _ hK (subset_closure.trans hKU) hfm, ?_⟩
  have hcont : ContinuousOn (iterDirDeriv (EL.chartDirectionWord ab) f) (closure K) :=
    (contDiffOn_iterDirDeriv _ (m := 0) hU (by simpa using hfm)).continuousOn.mono hKU
  obtain ⟨C, hC⟩ := hK_comp.exists_bound_of_continuousOn hcont
  exact Memℒp.of_bound ((hcont.mono subset_closure).aestronglyMeasurable hK.measurableSet) C
    (ae_restrict_of_forall_mem hK.measurableSet fun y hy => hC y (subset_closure hy))

lemma iterDirDeriv_joint_contDiffOn (w : List EL.PlaneCoord) {m : ℕ}
    {I : Set ℝ} {U : Set EL.PlaneCoord} (hI : IsOpen I) (hU : IsOpen U)
    {f : ℝ × EL.PlaneCoord → ℝ} (hf : ContDiffOn ℝ (m + w.length) f (I ×ˢ U)) :
    ContDiffOn ℝ m (fun q : ℝ × EL.PlaneCoord => iterDirDeriv w (fun y => f (q.1, y)) q.2) (I ×ˢ U) := by
  induction w generalizing m with
  | nil => simpa [iterDirDeriv] using hf
  | cons u w ih =>
    have hf' : ContDiffOn ℝ ((m + 1) + w.length) f (I ×ˢ U) := by
      simpa [List.length_cons, add_assoc, add_comm, add_left_comm] using hf
    have hH := ih hf'
    have hfd : ContDiffOn ℝ m (fun q : ℝ × EL.PlaneCoord =>
        fderiv ℝ (fun r : ℝ × EL.PlaneCoord => iterDirDeriv w (fun y => f (r.1, y)) r.2) q (0, u))
        (I ×ˢ U) :=
      (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), u)).contDiff.comp_contDiffOn
        (hH.fderiv_of_isOpen (hI.prod hU) (by norm_cast))
    refine hfd.congr (fun q hq => ?_)
    have hH_at : DifferentiableAt ℝ (fun r : ℝ × EL.PlaneCoord => iterDirDeriv w (fun y => f (r.1, y)) r.2) q :=
      ((hH q hq).contDiffAt ((hI.prod hU).mem_nhds hq)).differentiableAt (by exact_mod_cast (show 1 ≤ m + 1 by omega))
    have hcomp := hH_at.hasFDerivAt.comp q.2 ((hasFDerivAt_const (𝕜 := ℝ) q.1 q.2).prod (hasFDerivAt_id q.2))
    simpa [iterDirDeriv] using DFunLike.congr_fun hcomp.fderiv u

lemma iterDirDeriv_deriv_comm (w : List EL.PlaneCoord)
    {I : Set ℝ} {U : Set EL.PlaneCoord} (hI : IsOpen I) (h0I : (0 : ℝ) ∈ I) (hU : IsOpen U)
    {f : ℝ × EL.PlaneCoord → ℝ} (hf : ContDiffOn ℝ (w.length + 2) f (I ×ˢ U)) :
    ∀ y ∈ U, iterDirDeriv w (fun y' => deriv (fun t => f (t, y')) 0) y =
      deriv (fun t => iterDirDeriv w (fun y' => f (t, y')) y) 0 := by
  induction w with
  | nil => intro y _; rfl
  | cons u w ih =>
    intro y hy
    let H : ℝ × EL.PlaneCoord → ℝ := fun q => iterDirDeriv w (fun y' => f (q.1, y')) q.2
    have hH_cd : ContDiffOn ℝ 2 H (I ×ˢ U) :=
      iterDirDeriv_joint_contDiffOn w hI hU (hf.of_le (by exact_mod_cast (by simp [List.length_cons]; omega : 2 + w.length ≤ (u :: w).length + 2)))
    have hH_at : ContDiffAt ℝ 2 H (0, y) := (hH_cd (0, y) ⟨h0I, hy⟩).contDiffAt ((hI.prod hU).mem_nhds ⟨h0I, hy⟩)
    have hsymm := hH_at.isSymmSndFDerivAt (by simp)
    have hev_lhs : iterDirDeriv w (fun y' => deriv (fun t => f (t, y')) 0) =ᶠ[𝓝 y]
        fun y' => fderiv ℝ H (0, y') (1, 0) := by
      filter_upwards [hU.mem_nhds hy] with y' hy'
      rw [ih (hf.of_le (by exact_mod_cast Nat.le_succ _)) y' hy']
      have hdH : DifferentiableAt ℝ H (0, y') :=
        ((hH_cd (0, y') ⟨h0I, hy'⟩).contDiffAt ((hI.prod hU).mem_nhds ⟨h0I, hy'⟩)).differentiableAt (by simp)
      have hc := hdH.hasFDerivAt.comp (0 : ℝ) ((hasFDerivAt_id (0 : ℝ)).prod (hasFDerivAt_const (𝕜 := ℝ) y' 0))
      exact (hc.hasDerivAt.deriv).trans (by simp)
    have hev_rhs : (fun t => fderiv ℝ (fun y' => H (t, y')) y u) =ᶠ[𝓝 (0 : ℝ)]
        fun t => fderiv ℝ H (t, y) (0, u) := by
      filter_upwards [hI.mem_nhds h0I] with t ht
      have hdH : DifferentiableAt ℝ H (t, y) :=
        ((hH_cd (t, y) ⟨ht, hy⟩).contDiffAt ((hI.prod hU).mem_nhds ⟨ht, hy⟩)).differentiableAt (by simp)
      have hc := hdH.hasFDerivAt.comp y ((hasFDerivAt_const (𝕜 := ℝ) t y).prod (hasFDerivAt_id y))
      exact DFunLike.congr_fun hc.fderiv u
    have hfd_H : DifferentiableAt ℝ (fderiv ℝ H) (0, y) :=
      ((hH_cd.fderiv_of_isOpen (m := 1) (hI.prod hU) (by norm_cast)) (0, y) ⟨h0I, hy⟩).contDiffAt
        ((hI.prod hU).mem_nhds ⟨h0I, hy⟩) |>.differentiableAt le_rfl
    have hL : fderiv ℝ (fun y' => fderiv ℝ H (0, y') (1, 0)) y u =
        fderiv ℝ (fderiv ℝ H) (0, y) (0, u) (1, 0) := by
      have hc := ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : EL.PlaneCoord))).hasFDerivAt.comp (0, y)
        hfd_H.hasFDerivAt).comp y ((hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) y).prod (hasFDerivAt_id y))
      simpa using DFunLike.congr_fun hc.fderiv u
    have hR : deriv (fun t => fderiv ℝ H (t, y) (0, u)) 0 =
        fderiv ℝ (fderiv ℝ H) (0, y) (1, 0) (0, u) := by
      have hc := ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), u)).hasFDerivAt.comp (0, y)
        hfd_H.hasFDerivAt).comp (0 : ℝ) ((hasFDerivAt_id (0 : ℝ)).prod (hasFDerivAt_const (𝕜 := ℝ) y 0))
      simpa using hc.hasDerivAt.deriv
    change fderiv ℝ (iterDirDeriv w (fun y' => deriv (fun t => f (t, y')) 0)) y u =
      deriv (fun t => fderiv ℝ (fun y' => H (t, y')) y u) 0
    rw [hev_lhs.fderiv_eq, hev_rhs.deriv_eq, hL, hR]
    exact hsymm.eq (0, u) (1, 0)

lemma uniform_taylor_bound {ε : ℝ} (hε : 0 < ε) {K U : Set EL.PlaneCoord}
    (hU : IsOpen U) (hK_comp : IsCompact (closure K)) (hKU : closure K ⊆ U)
    {h : ℝ × EL.PlaneCoord → ℝ} (hh : ContDiffOn ℝ 2 h (Metric.ball 0 ε ×ˢ U))
    (hh0 : ∀ y ∈ U, h (0, y) = 0) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ ∀ t : ℝ, |t| < δ → ∀ y ∈ closure K,
      |h (t, y) - t * deriv (fun s => h (s, y)) 0| ≤ η * |t| := by
  let dt : ℝ × EL.PlaneCoord → ℝ := fun q => fderiv ℝ h q (1, 0)
  have hdt_cont : ContinuousOn dt (Metric.ball 0 ε ×ˢ U) :=
    ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : EL.PlaneCoord))).continuous.comp_continuousOn
      ((hh.fderiv_of_isOpen (m := 1) (Metric.isOpen_ball.prod hU) (by norm_cast)).continuousOn))
  let diff : ℝ × EL.PlaneCoord → ℝ := fun q => |dt q - dt (0, q.2)|
  have hdiff_cont : ContinuousOn diff (Metric.ball 0 ε ×ˢ U) :=
    (hdt_cont.sub (hdt_cont.comp (continuous_const.prod_mk continuous_snd).continuousOn
      (fun q hq => ⟨Metric.mem_ball_self hε, hq.2⟩))).abs
  let P : Set (ℝ × EL.PlaneCoord) := (Metric.ball 0 ε ×ˢ U) ∩ diff ⁻¹' Set.Iio η
  have hP_open : IsOpen P := hdiff_cont.isOpen_inter_preimage (Metric.isOpen_ball.prod hU) isOpen_Iio
  obtain ⟨U₀, V₀, hU₀, _, h0U₀, hKV₀, hUV₀⟩ :=
    generalized_tube_lemma (isCompact_singleton (x := (0 : ℝ))) hK_comp hP_open (by
      rintro ⟨t, y⟩ ⟨ht, hy⟩
      rw [show t = 0 from Set.mem_singleton_iff.mp ht]
      exact ⟨⟨Metric.mem_ball_self hε, hKU hy⟩, by simp [diff, hη]⟩)
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.isOpen_iff.mp hU₀ 0 (h0U₀ rfl)
  let δ := min δ₀ ε
  have hδ : 0 < δ := lt_min hδ₀ hε
  refine ⟨δ, hδ, min_le_right _ _, fun t ht y hy => ?_⟩
  have hdt_eq : ∀ s ∈ Metric.ball (0 : ℝ) δ, HasDerivAt (fun r => h (r, y)) (dt (s, y)) s := by
    intro s hs
    have hsε : s ∈ Metric.ball (0 : ℝ) ε := Metric.ball_subset_ball (min_le_right _ _) hs
    have hd : DifferentiableAt ℝ h (s, y) :=
      ((hh (s, y) ⟨hsε, hKU hy⟩).contDiffAt ((Metric.isOpen_ball.prod hU).mem_nhds ⟨hsε, hKU hy⟩)).differentiableAt (by simp)
    simpa [dt] using (hd.hasFDerivAt.comp s ((hasFDerivAt_id s).prod (hasFDerivAt_const (𝕜 := ℝ) y s))).hasDerivAt
  have hderiv0 : deriv (fun s => h (s, y)) 0 = dt (0, y) := (hdt_eq 0 (Metric.mem_ball_self hδ)).deriv
  rw [hderiv0]
  let φ : ℝ → ℝ := fun s => h (s, y) - s * dt (0, y)
  have hφ_deriv : ∀ s ∈ Metric.ball (0 : ℝ) δ, HasDerivWithinAt φ (dt (s, y) - dt (0, y)) (Metric.ball 0 δ) s :=
    fun s hs => by simpa [φ, one_mul] using ((hdt_eq s hs).sub ((hasDerivAt_id s).mul_const (dt (0, y)))).hasDerivWithinAt
  have hφ_bound : ∀ s ∈ Metric.ball (0 : ℝ) δ, ‖dt (s, y) - dt (0, y)‖ ≤ η := fun s hs => by
    have hmem : (s, y) ∈ P := hUV₀ ⟨hball (Metric.ball_subset_ball (min_le_left _ _) hs), hKV₀ hy⟩
    exact le_of_lt hmem.2
  have ht_ball : t ∈ Metric.ball (0 : ℝ) δ := by simpa [Metric.mem_ball, Real.dist_eq] using ht
  have hmvt := (convex_ball (0 : ℝ) δ).norm_image_sub_le_of_norm_hasDerivWithin_le hφ_deriv hφ_bound
    (Metric.mem_ball_self hδ) ht_ball
  simpa [φ, hh0 y (hKU hy), Real.norm_eq_abs] using hmvt

lemma chartSobolevNorm_le_of_jet_bound {K : Set EL.PlaneCoord} {k : ℕ} {p B : ℝ}
    (hK : IsOpen K) (hK_comp : IsCompact (closure K)) (hp : 1 < p) (hB : 0 ≤ B)
    {g : EL.PlaneCoord → ℝ} {G : ℕ × ℕ → EL.PlaneCoord → ℝ}
    (hG : EL.HasChartWeakJet K k (ENNReal.ofReal p) g G)
    (hbound : ∀ ab ∈ EL.chartMultiIndices k, ∀ y ∈ K, |G ab y| ≤ B) :
    EL.chartSobolevNorm K k (ENNReal.ofReal p) g ≤
      B * (((EL.chartMultiIndices k).card : ℝ) * (volume K).toReal) ^ (1 / p) := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hp_toReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  rw [ImplicitAtlas.Full.GW.Vertical.Impl.norm_eq_jet hK hG, hp_toReal]
  have hK_lt : volume K < ⊤ := lt_of_le_of_lt (measure_mono subset_closure) hK_comp.measure_lt_top
  have hjet : EL.chartJetNormPow K k (ENNReal.ofReal p) G ≤
      ENNReal.ofReal (B ^ p * (((EL.chartMultiIndices k).card : ℝ) * (volume K).toReal)) := by
    unfold EL.chartJetNormPow
    rw [hp_toReal]
    calc ∑ ab ∈ EL.chartMultiIndices k, ∫⁻ y in K, (‖G ab y‖₊ : ℝ≥0∞) ^ p
        ≤ ∑ _ab ∈ EL.chartMultiIndices k, ∫⁻ _y in K, ENNReal.ofReal (B ^ p) := by
          refine Finset.sum_le_sum fun ab hab => lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem hK.measurableSet] with y hy
          rw [← ENNReal.ofReal_rpow_of_nonneg hB hp0.le]
          exact ENNReal.rpow_le_rpow (by simpa [Real.norm_eq_abs, ENNReal.ofReal_eq_coe_nnreal] using ENNReal.ofReal_le_ofReal (hbound ab hab y hy)) hp0.le
      _ = ((EL.chartMultiIndices k).card : ℝ≥0∞) * (ENNReal.ofReal (B ^ p) * volume K) := by
          simp [MeasureTheory.setLIntegral_const, Finset.sum_const, nsmul_eq_mul]
      _ = ENNReal.ofReal (B ^ p * (((EL.chartMultiIndices k).card : ℝ) * (volume K).toReal)) := by
          rw [ENNReal.ofReal_mul (Real.rpow_nonneg hB p), ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ENNReal.ofReal_toReal hK_lt.ne, ENNReal.ofReal_natCast]; ring
  have hrpow := ENNReal.rpow_le_rpow hjet (by positivity : 0 ≤ 1 / p)
  have hfin : ENNReal.ofReal (B ^ p * (((EL.chartMultiIndices k).card : ℝ) * (volume K).toReal)) ^ (1 / p) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  calc (EL.chartJetNormPow K k (ENNReal.ofReal p) G ^ (1 / p)).toReal
      ≤ (ENNReal.ofReal (B ^ p * (((EL.chartMultiIndices k).card : ℝ) * (volume K).toReal)) ^ (1 / p)).toReal :=
        ENNReal.toReal_mono hfin hrpow
    _ = (B ^ p * (((EL.chartMultiIndices k).card : ℝ) * (volume K).toReal)) ^ (1 / p) := by
        rw [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (by positivity)]
    _ = B * (((EL.chartMultiIndices k).card : ℝ) * (volume K).toReal) ^ (1 / p) := by
        rw [Real.mul_rpow (Real.rpow_nonneg hB p) (by positivity),
          ← Real.rpow_mul hB, mul_one_div_cancel hp0.ne', Real.rpow_one]

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Reg
