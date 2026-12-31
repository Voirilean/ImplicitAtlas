import ImplicitAtlas.Impl.Full.EL.SobolevChartEmbedding.Mollifier
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small.WeakLeibniz
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small.WeakJetSmooth
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small.WeakJetUnique

/-!
# Weak Product Rule for `C^1` Multipliers and Top-Order Weak Composition (`WeakProdComp`)

Provides:
1. `chartWeakDeriv_mul_c1`: weak product rule `(C^1) * (weakly diff)` via Friedrichs mollification.
2. `partialWord_comp_decomp` & `remComp_contDiffOn`: classical decomposition
   `partialWord w (F ∘ z) = (fderiv F ∘ z) (partialWord w z) + remComp F z w`
   with `remComp F z w` having one extra derivative of regularity (`C^{k - 2 - |w| + 1}`).
3. `hasCovJet_comp_top`: `HasCovJet U 0 (k - 1)` for `F ∘ z` when `F` is `C^∞` and `z` is
   `C^{k-2}` with `HasCovJet U 0 (k - 1) z Jz`.
4. `hasCovJet_mul_c1_jet`: `HasCovJet U 0 (k - 1)` for `A * g` when `A` is `C^{k-2}`, `g` is
   `C^{k-3}` (`6 ≤ k`), and both have `HasCovJet U 0 (k - 1)`.
-/

noncomputable section

open ImplicitAtlas.Full ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.RieszKernel (chartWordDeriv)
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.Mollifier
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small
open MeasureTheory Set Topology Filter
open scoped ContDiff Classical BigOperators

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Exist

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

/-! ### 1. `C^1` weak product rule -/

private lemma integrableOn_mul_cont_compact {K : Set PlaneCoord} (hK : IsCompact K)
    {c F : PlaneCoord → ℝ} (hc : ContinuousOn c K) (hF : IntegrableOn F K volume) :
    IntegrableOn (fun x => c x * F x) K volume := by
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hc
  have hbind : IntegrableOn (fun x => K.indicator c x * F x) K volume :=
    hF.bdd_mul ((hc.aestronglyMeasurable hKm).indicator hKm)
      ⟨max B 0, fun x => by
        by_cases hx : x ∈ K
        · simp only [Set.indicator_of_mem hx]; exact le_max_of_le_left (hB x hx)
        · simp [hx]⟩
  exact hbind.congr_fun (fun x hx => by simp [hx]) hKm

private lemma integrableOn_open_of_compact_zero {U K : Set PlaneCoord}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {c F : PlaneCoord → ℝ} (hc : ContinuousOn c K) (hF : IntegrableOn F K volume)
    (hF0 : ∀ x ∉ K, F x = 0) :
    IntegrableOn (fun x => c x * F x) U volume := by
  rw [← integrable_indicator_iff hU.measurableSet]
  have hK1 := integrableOn_mul_cont_compact hK hc hF
  rw [← integrable_indicator_iff hK.isClosed.measurableSet] at hK1
  exact hK1.congr (Eventually.of_forall fun x => by
    by_cases hx : x ∈ K
    · simp [hx, hKU hx]
    · by_cases hxU : x ∈ U <;> simp [hx, hxU, hF0 x hx])

private lemma integral_tendsto_of_uniform_on_compact {U K : Set PlaneCoord}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {h : ℝ → PlaneCoord → ℝ} {a F : PlaneCoord → ℝ}
    (hF_int : IntegrableOn F K volume)
    (hF_zero : ∀ x ∉ K, F x = 0)
    (hcont : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ContinuousOn (h ε) K)
    (ha_cont : ContinuousOn a K)
    (hunif : ∀ δ : ℝ, 0 < δ → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ K, |h ε x - a x| < δ) :
    Tendsto (fun ε => ∫ x in U, h ε x * F x) (𝓝[>] (0 : ℝ)) (𝓝 (∫ x in U, a x * F x)) := by
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hUm : MeasurableSet U := hU.measurableSet
  have hint_eq : ∀ b : PlaneCoord → ℝ, (∫ x in U, b x * F x) = ∫ x in K, b x * F x := by
    intro b
    rw [← integral_indicator hUm, ← integral_indicator hKm]
    congr 1; funext x
    by_cases hx : x ∈ K
    · simp [hx, hKU hx]
    · by_cases hxU : x ∈ U <;> simp [hx, hxU, hF_zero x hx]
  simp_rw [hint_eq]
  rw [Metric.tendsto_nhds]
  intro η hη
  have hnorm_int : IntegrableOn (fun x => ‖F x‖) K volume := hF_int.norm
  let M : ℝ := (∫ x in K, ‖F x‖) + 1
  have hM : 0 < M := by
    have : 0 ≤ ∫ x in K, ‖F x‖ := integral_nonneg fun _ => norm_nonneg _
    dsimp only [M]; linarith
  have hδ : 0 < η / M := div_pos hη hM
  filter_upwards [hunif (η / M) hδ, hcont] with ε hε hεc
  have h1 := integrableOn_mul_cont_compact hK hεc hF_int
  have h2 := integrableOn_mul_cont_compact hK ha_cont hF_int
  rw [Real.dist_eq, ← integral_sub h1 h2]
  calc |∫ x in K, (h ε x * F x - a x * F x)|
      = ‖∫ x in K, (h ε x - a x) * F x‖ := by
        rw [Real.norm_eq_abs]; congr 1
        refine setIntegral_congr_fun hKm fun x _ => by ring
    _ ≤ ∫ x in K, ‖(h ε x - a x) * F x‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x in K, (η / M) * ‖F x‖ := by
        refine setIntegral_mono_on
          ((h1.sub h2).norm.congr (Eventually.of_forall fun x => by simp [← sub_mul]))
          (hnorm_int.const_mul (η / M)) hKm fun x hx => ?_
        rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hε x hx).le (norm_nonneg _)
    _ = (η / M) * ∫ x in K, ‖F x‖ := integral_mul_left _ _
    _ < (η / M) * M := mul_lt_mul_of_pos_left (by dsimp only [M]; linarith) hδ
    _ = η := div_mul_cancel₀ η hM.ne'

/-- Weak product rule for a `C¹` multiplier `a` on an open set `U`. -/
lemma chartWeakDeriv_mul_c1 {U : Set PlaneCoord} (hU : IsOpen U) (v : PlaneCoord)
    {a f g : PlaneCoord → ℝ} (ha : ContDiffOn ℝ 1 a U) (hf : chartWeakDeriv U v f g) :
    chartWeakDeriv U v (fun x => a x * f x) (fun x => fderiv ℝ a x v * f x + a x * g x) := by
  have hac : ContinuousOn a U := ha.continuousOn
  have hdac : ContinuousOn (fun x => fderiv ℝ a x v) U :=
    (ha.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
  refine ⟨locallyIntegrableOn_mul_continuousOn hU hac hf.1,
    (locallyIntegrableOn_mul_continuousOn hU hdac hf.1).add
      (locallyIntegrableOn_mul_continuousOn hU hac hf.2.1), fun φ hφ => ?_⟩
  let K : Set PlaneCoord := tsupport φ
  have hK : IsCompact K := hφ.2.1
  have hKU : K ⊆ U := hφ.2.2
  obtain ⟨V, hV, hKV, hVU, hV_cpt⟩ := exists_open_between_and_isCompact_closure hK hU hKU
  obtain ⟨_, _, _, hunif⟩ := mollify_chartWordDeriv U hU 1 a ha V hV ⟨hV_cpt, hVU⟩
  have ha_loc : LocallyIntegrableOn a U volume := hac.locallyIntegrableOn hU.measurableSet
  have hφ_c1 : ContDiff ℝ 1 φ := hφ.1 1
  have hK_cl : K ⊆ closure V := hKV.trans subset_closure
  have hφ_zero : ∀ x ∉ K, φ x = 0 := fun x hx => image_eq_zero_of_nmem_tsupport hx
  have hdφ_zero : ∀ x ∉ K, fderiv ℝ φ x v = 0 := fun x hx => by
    have heq : φ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hx] with y hy
      exact image_eq_zero_of_nmem_tsupport hy
    rw [heq.fderiv_eq, fderiv_const]; simp
  have hF1_int : IntegrableOn (fun x => f x * fderiv ℝ φ x v) K volume := by
    simpa [mul_comm] using integrableOn_mul_cont_compact hK
      (((hφ_c1.continuous_fderiv le_rfl).clm_apply continuous_const).continuousOn)
      (hf.1.integrableOn_compact_subset hKU hK)
  have hF2_int : IntegrableOn (fun x => f x * φ x) K volume := by
    simpa [mul_comm] using integrableOn_mul_cont_compact hK hφ_c1.continuous.continuousOn
      (hf.1.integrableOn_compact_subset hKU hK)
  have hF3_int : IntegrableOn (fun x => g x * φ x) K volume := by
    simpa [mul_comm] using integrableOn_mul_cont_compact hK hφ_c1.continuous.continuousOn
      (hf.2.1.integrableOn_compact_subset hKU hK)
  have hLHS := integral_tendsto_of_uniform_on_compact hU hK hKU
    (h := fun ε => mollify U ε a) (a := a) (F := fun x => f x * fderiv ℝ φ x v)
    hF1_int (fun x hx => by simp [hdφ_zero x hx])
    (by filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        exact (mollify_contDiff U hU ε hε a ha_loc 0).continuous.continuousOn)
    (hac.mono hKU)
    (fun δ hδ => by
      filter_upwards [hunif [] (by simp) δ hδ] with ε hε x hx
      simpa [chartWordDeriv] using hε x (hK_cl hx))
  have hRHS1 := integral_tendsto_of_uniform_on_compact hU hK hKU
    (h := fun ε x => fderiv ℝ (mollify U ε a) x v) (a := fun x => fderiv ℝ a x v)
    (F := fun x => f x * φ x) hF2_int (fun x hx => by simp [hφ_zero x hx])
    (by filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        exact (((mollify_contDiff U hU ε hε a ha_loc 1).continuous_fderiv le_rfl).clm_apply
          continuous_const).continuousOn)
    (hdac.mono hKU)
    (fun δ hδ => by
      filter_upwards [hunif [v] (by simp) δ hδ] with ε hε x hx
      simpa [chartWordDeriv] using hε x (hK_cl hx))
  have hRHS2 := integral_tendsto_of_uniform_on_compact hU hK hKU
    (h := fun ε => mollify U ε a) (a := a) (F := fun x => g x * φ x)
    hF3_int (fun x hx => by simp [hφ_zero x hx])
    (by filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        exact (mollify_contDiff U hU ε hε a ha_loc 0).continuous.continuousOn)
    (hac.mono hKU)
    (fun δ hδ => by
      filter_upwards [hunif [] (by simp) δ hδ] with ε hε x hx
      simpa [chartWordDeriv] using hε x (hK_cl hx))
  have hRHS : Tendsto (fun ε => -∫ x in U, (fderiv ℝ (mollify U ε a) x v * f x +
        mollify U ε a x * g x) * φ x)
      (𝓝[>] (0 : ℝ))
      (𝓝 (-∫ x in U, (fderiv ℝ a x v * f x + a x * g x) * φ x)) := by
    have hsum := (hRHS1.add hRHS2).neg
    have heq1 : ∀ ε, 0 < ε →
        (∫ x in U, fderiv ℝ (mollify U ε a) x v * (f x * φ x)) +
        (∫ x in U, mollify U ε a x * (g x * φ x)) =
        ∫ x in U, (fderiv ℝ (mollify U ε a) x v * f x + mollify U ε a x * g x) * φ x := by
      intro ε hε
      have h1i := integrableOn_open_of_compact_zero hU hK hKU
        ((((mollify_contDiff U hU ε hε a ha_loc 1).continuous_fderiv le_rfl).clm_apply
          (continuous_const (y := v))).continuousOn) hF2_int (fun x hx => by simp [hφ_zero x hx])
      have h2i := integrableOn_open_of_compact_zero hU hK hKU
        ((mollify_contDiff U hU ε hε a ha_loc 0).continuous.continuousOn)
        hF3_int (fun x hx => by simp [hφ_zero x hx])
      rw [← integral_add h1i h2i]
      refine setIntegral_congr_fun hU.measurableSet fun x _ => by ring
    have heq2 : (∫ x in U, fderiv ℝ a x v * (f x * φ x)) + (∫ x in U, a x * (g x * φ x)) =
        ∫ x in U, (fderiv ℝ a x v * f x + a x * g x) * φ x := by
      have h1i := integrableOn_open_of_compact_zero hU hK hKU (hdac.mono hKU)
        hF2_int (fun x hx => by simp [hφ_zero x hx])
      have h2i := integrableOn_open_of_compact_zero hU hK hKU (hac.mono hKU)
        hF3_int (fun x hx => by simp [hφ_zero x hx])
      rw [← integral_add h1i h2i]
      refine setIntegral_congr_fun hU.measurableSet fun x _ => by ring
    rw [heq2] at hsum
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [heq1 ε hε]
  have heq_ev : (fun ε => ∫ x in U, mollify U ε a x * (f x * fderiv ℝ φ x v)) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun ε => -∫ x in U, (fderiv ℝ (mollify U ε a) x v * f x + mollify U ε a x * g x) * φ x) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hsm : ContDiffOn ℝ ∞ (mollify U ε a) U :=
      (contDiff_infty.mpr fun m => mollify_contDiff U hU ε hε a ha_loc m).contDiffOn
    have hstep := (chartWeakDeriv_mul_smooth hU v hsm hf).2.2 φ hφ
    simpa [mul_assoc] using hstep
  have huniq := tendsto_nhds_unique (hLHS.congr' heq_ev) hRHS
  simpa [mul_assoc] using huniq

/-! ### 2. `partialWord` finite-order regularity and composition remainder -/

lemma partialWord_contDiffOn_nat {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set PlaneCoord} (hU : IsOpen U) {m : ℕ} {f : PlaneCoord → E}
    (hf : ContDiffOn ℝ (m : WithTop ℕ∞) f U) :
    ∀ (w : List (Fin 2)), w.length ≤ m →
      ContDiffOn ℝ ((m - w.length : ℕ) : WithTop ℕ∞) (partialWord w f) U
  | [], _ => by simpa [partialWord] using hf
  | d :: w, hw => by
    have hw' : w.length ≤ m := Nat.le_of_succ_le hw
    have ih := partialWord_contDiffOn_nat hU hf w hw'
    have hsucc : ((m - (d :: w).length : ℕ) : WithTop ℕ∞) + 1 ≤
        ((m - w.length : ℕ) : WithTop ℕ∞) := by
      have : m - (d :: w).length + 1 = m - w.length := by
        simp only [List.length_cons] at hw ⊢; omega
      exact_mod_cast le_of_eq this
    exact ((ih.fderiv_of_isOpen hU hsucc).clm_apply contDiffOn_const)

/-- Classical lower-order remainder in `partialWord w (F ∘ z) = (D F ∘ z)(∂^w z) + remComp F z w`. -/
def remComp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → ℝ) (z : PlaneCoord → E) : List (Fin 2) → PlaneCoord → ℝ
  | [] => fun _ => 0
  | [_] => fun _ => 0
  | d :: d' :: w => fun y =>
      fderiv ℝ (fun x => fderiv ℝ F x) (z y) (partialWord [d] z y) (partialWord (d' :: w) z y) +
      fderiv ℝ (remComp F z (d' :: w)) y (planeDir d)

lemma partialWord_comp_decomp_and_rem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set PlaneCoord} (hU : IsOpen U) {Ω : Set E} (hΩ : IsOpen Ω)
    {F : E → ℝ} (hF : ContDiffOn ℝ ∞ F Ω)
    {m : ℕ} {z : PlaneCoord → E} (hz : ContDiffOn ℝ (m : WithTop ℕ∞) z U)
    (hzΩ : ∀ y ∈ U, z y ∈ Ω) :
    ∀ (w : List (Fin 2)), 1 ≤ w.length → w.length ≤ m →
      (∀ y ∈ U, partialWord w (F ∘ z) y = fderiv ℝ F (z y) (partialWord w z y) + remComp F z w y) ∧
      ContDiffOn ℝ ((m - w.length + 1 : ℕ) : WithTop ℕ∞) (remComp F z w) U
  | [], h1, _ => absurd h1 (by simp)
  | [d], _, hm => by
    refine ⟨fun y hy => ?_, by simpa [remComp] using contDiffOn_const⟩
    simp only [partialWord, remComp, add_zero]
    have hFz : HasFDerivAt (F ∘ z) ((fderiv ℝ F (z y)).comp (fderiv ℝ z y)) y := by
      have hdF := (hF.contDiffAt (hΩ.mem_nhds (hzΩ y hy))).differentiableAt (by simp)
      have hdz := (hz.contDiffAt (hU.mem_nhds hy)).differentiableAt (by
        have : (1 : WithTop ℕ∞) ≤ (m : WithTop ℕ∞) := by exact_mod_cast hm
        exact this)
      exact hdF.hasFDerivAt.comp y hdz.hasFDerivAt
    rw [hFz.fderiv]; rfl
  | d :: d' :: w, _, hm => by
    have hm' : (d' :: w).length ≤ m := Nat.le_of_succ_le hm
    obtain ⟨ih_eq, ih_cd⟩ := partialWord_comp_decomp_and_rem hU hΩ hF hz hzΩ (d' :: w) (by simp) hm'
    have hDF_cd : ContDiffOn ℝ ∞ (fun x => fderiv ℝ F x) Ω :=
      hF.fderiv_of_isOpen hΩ (by simp)
    have hD2F_cd : ContDiffOn ℝ ∞ (fun x => fderiv ℝ (fun x' => fderiv ℝ F x') x) Ω :=
      hDF_cd.fderiv_of_isOpen hΩ (by simp)
    have hlen_rem : (m - (d :: d' :: w).length + 1 : ℕ) = m - (d' :: w).length := by
      simp only [List.length_cons] at hm ⊢; omega
    have hdz1_cd : ContDiffOn ℝ ((m - (d' :: w).length : ℕ) : WithTop ℕ∞) (partialWord [d] z) U := by
      refine (partialWord_contDiffOn_nat hU hz [d]
        (by simp only [List.length_cons, List.length_nil] at hm ⊢; omega)).of_le ?_
      exact_mod_cast (show m - (d' :: w).length ≤ m - 1 by
        simp only [List.length_cons, List.length_nil]; omega)
    have hdzw_cd : ContDiffOn ℝ ((m - (d' :: w).length : ℕ) : WithTop ℕ∞)
        (partialWord (d' :: w) z) U :=
      partialWord_contDiffOn_nat hU hz (d' :: w) hm'
    have hD2Fz_cd : ContDiffOn ℝ ((m - (d' :: w).length : ℕ) : WithTop ℕ∞)
        (fun y => fderiv ℝ (fun x' => fderiv ℝ F x') (z y)) U :=
      (hD2F_cd.of_le (WithTop.coe_le_coe.mpr le_top)).comp
        (hz.of_le (by exact_mod_cast (Nat.sub_le m _))) (fun y hy => hzΩ y hy)
    have hterm1_cd : ContDiffOn ℝ ((m - (d' :: w).length : ℕ) : WithTop ℕ∞)
        (fun y => fderiv ℝ (fun x' => fderiv ℝ F x') (z y) (partialWord [d] z y)
          (partialWord (d' :: w) z y)) U :=
      (hD2Fz_cd.clm_apply hdz1_cd).clm_apply hdzw_cd
    have hterm2_cd : ContDiffOn ℝ ((m - (d' :: w).length : ℕ) : WithTop ℕ∞)
        (fun y => fderiv ℝ (remComp F z (d' :: w)) y (planeDir d)) U := by
      have hsucc : ((m - (d' :: w).length : ℕ) : WithTop ℕ∞) + 1 ≤
          ((m - (d' :: w).length + 1 : ℕ) : WithTop ℕ∞) := by
        exact_mod_cast le_rfl
      exact (ih_cd.fderiv_of_isOpen hU hsucc).clm_apply contDiffOn_const
    refine ⟨fun y hy => ?_, by rw [hlen_rem]; exact hterm1_cd.add hterm2_cd⟩
    have hev : partialWord (d' :: w) (F ∘ z) =ᶠ[𝓝 y]
        fun y' => fderiv ℝ F (z y') (partialWord (d' :: w) z y') + remComp F z (d' :: w) y' := by
      filter_upwards [hU.mem_nhds hy] with y' hy'; exact ih_eq y' hy'
    change fderiv ℝ (partialWord (d' :: w) (F ∘ z)) y (planeDir d) = _
    rw [hev.fderiv_eq]
    have hm1 : 1 ≤ m - (d' :: w).length := by simp only [List.length_cons] at hm ⊢; omega
    have hDFz_d : DifferentiableAt ℝ (fun y' => fderiv ℝ F (z y')) y := by
      have h1 := (hDF_cd.contDiffAt (hΩ.mem_nhds (hzΩ y hy))).differentiableAt (by simp)
      have h2 := (hz.contDiffAt (hU.mem_nhds hy)).differentiableAt (by
        have : (1 : WithTop ℕ∞) ≤ (m : WithTop ℕ∞) := by exact_mod_cast (show 1 ≤ m by omega)
        exact this)
      exact h1.comp y h2
    have hzw_d : DifferentiableAt ℝ (partialWord (d' :: w) z) y :=
      (hdzw_cd.contDiffAt (hU.mem_nhds hy)).differentiableAt (by exact_mod_cast hm1)
    have hrem_d : DifferentiableAt ℝ (remComp F z (d' :: w)) y :=
      (ih_cd.contDiffAt (hU.mem_nhds hy)).differentiableAt (by
        exact_mod_cast (show 1 ≤ m - (d' :: w).length + 1 by omega))
    have hclm := hDFz_d.hasFDerivAt.clm_apply hzw_d.hasFDerivAt
    have hadd := (hclm.add hrem_d.hasFDerivAt).fderiv
    rw [hadd]
    have hchain : fderiv ℝ (fun y' => fderiv ℝ F (z y')) y (planeDir d) =
        fderiv ℝ (fun x' => fderiv ℝ F x') (z y) (partialWord [d] z y) := by
      have h1 := (hDF_cd.contDiffAt (hΩ.mem_nhds (hzΩ y hy))).differentiableAt (by simp)
      have h2 := (hz.contDiffAt (hU.mem_nhds hy)).differentiableAt (by
        exact_mod_cast (show 1 ≤ m by simp only [List.length_cons] at hm; omega))
      change fderiv ℝ ((fun x' => fderiv ℝ F x') ∘ z) y (planeDir d) = _
      rw [(h1.hasFDerivAt.comp y h2.hasFDerivAt).fderiv]; rfl
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.comp_apply, hchain, partialWord, remComp]
    ring

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Exist
