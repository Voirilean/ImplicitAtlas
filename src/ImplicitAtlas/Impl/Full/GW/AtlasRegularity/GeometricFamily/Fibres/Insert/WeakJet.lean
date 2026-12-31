import ImplicitAtlas.Impl.Full.EL.WeakDerivatives.Uniqueness
import ImplicitAtlas.Impl.Full.AN.WeightedSobolev.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert.Geometry

/-!
# Weak Covariant Jet Calculus and Uniqueness of Weighted Norms

Proves:
1. Uniqueness of `HasCovJet` (for `Γ = 0`), `CompactSq`, `HasPieceNormSq`, `CylSq`,
   and `G.SourceSq`.
2. Closure of `HasCovJet U 0 k` under linear combinations, smooth scalar/matrix
   multiplication (iterated Leibniz rule via `wordSplits`), and the bubble seam
   involution `seam a`.
3. `L²` integrability and quantitative bounds on a bounded bubble neck period
   `[0, 1) × [0, 6S]` for smooth matrix multipliers and `seam a`-pulled-back jets.
-/

noncomputable section
open scoped Manifold ContDiff BigOperators
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyFibres
open MeasureTheory Set Topology Filter AN EL DM

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert

/-! ### Basic properties of `chartWeakDeriv` and `HasCovJet` for `Γ = 0` -/

theorem locallyIntegrableOn_congr_ae {U : Set PlaneCoord} {f g : PlaneCoord → ℝ}
    (hf : LocallyIntegrableOn f U volume) (heq : f =ᵐ[volume.restrict U] g) :
    LocallyIntegrableOn g U volume := by
  intro x hx
  obtain ⟨s, hs, hint⟩ := hf x hx
  refine ⟨s ∩ U, Filter.inter_mem hs self_mem_nhdsWithin, ?_⟩
  exact (hint.mono_set Set.inter_subset_left).congr
    (ae_restrict_of_ae_restrict_of_subset Set.inter_subset_right heq)

theorem chartWeakDeriv_congr {U : Set PlaneCoord} {v : PlaneCoord}
    {f f' g g' : PlaneCoord → ℝ}
    (hf : f =ᵐ[volume.restrict U] f') (hg : g =ᵐ[volume.restrict U] g')
    (h : chartWeakDeriv U v f g) : chartWeakDeriv U v f' g' := by
  refine ⟨locallyIntegrableOn_congr_ae h.1 hf, locallyIntegrableOn_congr_ae h.2.1 hg, fun φ hφ => ?_⟩
  have h1 : (fun x => f x * (fderiv ℝ φ x) v) =ᵐ[volume.restrict U]
      (fun x => f' x * (fderiv ℝ φ x) v) := by
    filter_upwards [hf] with x hx; rw [hx]
  have h2 : (fun x => g x * φ x) =ᵐ[volume.restrict U] (fun x => g' x * φ x) := by
    filter_upwards [hg] with x hx; rw [hx]
  rw [← integral_congr_ae h1, ← integral_congr_ae h2]
  exact h.2.2 φ hφ

theorem tsupport_fderiv_apply_subset {φ : PlaneCoord → ℝ} (v : PlaneCoord) :
    tsupport (fun x => (fderiv ℝ φ x) v) ⊆ tsupport φ := by
  refine closure_minimal ?_ isClosed_closure
  intro x hx
  by_contra hnot
  have hopen : IsOpen (tsupport φ)ᶜ := isClosed_closure.isOpen_compl
  have hzero : ∀ y ∈ (tsupport φ)ᶜ, φ y = 0 := fun y hy => image_eq_zero_of_nmem_tsupport hy
  have hfd : fderiv ℝ φ x = 0 := by
    have hev : φ =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨(tsupport φ)ᶜ, hopen.mem_nhds hnot, hzero⟩
    simp [hev.fderiv_eq, fderiv_const]
  exact hx (by simp [hfd])

theorem chartWeakDeriv_subset {U V : Set PlaneCoord} (hVU : V ⊆ U) (hV : MeasurableSet V)
    {v : PlaneCoord} {f g : PlaneCoord → ℝ} (h : chartWeakDeriv U v f g) :
    chartWeakDeriv V v f g := by
  refine ⟨h.1.mono_set hVU, h.2.1.mono_set hVU, fun φ hφ => ?_⟩
  have hφU : IsChartTestFunction U φ := ⟨hφ.1, hφ.2.1, hφ.2.2.trans hVU⟩
  have hz1 : ∀ x, x ∉ V → f x * (fderiv ℝ φ x) v = 0 := by
    intro x hx
    have : (fderiv ℝ φ x) v = 0 :=
      image_eq_zero_of_nmem_tsupport (f := fun x => (fderiv ℝ φ x) v)
        (fun hmem => hx (hφ.2.2 (tsupport_fderiv_apply_subset v hmem)))
    simp [this]
  have hz2 : ∀ x, x ∉ V → g x * φ x = 0 := by
    intro x hx
    have : φ x = 0 := image_eq_zero_of_nmem_tsupport (fun hmem => hx (hφ.2.2 hmem))
    simp [this]
  have h1 : ∫ x in V, f x * (fderiv ℝ φ x) v = ∫ x in U, f x * (fderiv ℝ φ x) v := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz1,
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => hz1 x (fun hv => hx (hVU hv)))]
  have h2 : ∫ x in V, g x * φ x = ∫ x in U, g x * φ x := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz2,
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => hz2 x (fun hv => hx (hVU hv)))]
  rw [h1, h2]
  exact h.2.2 φ hφU

theorem chartWeakDeriv_add {U : Set PlaneCoord} (hU : IsOpen U) {v : PlaneCoord}
    {f₁ f₂ g₁ g₂ : PlaneCoord → ℝ}
    (h₁ : chartWeakDeriv U v f₁ g₁) (h₂ : chartWeakDeriv U v f₂ g₂) :
    chartWeakDeriv U v (fun y => f₁ y + f₂ y) (fun y => g₁ y + g₂ y) := by
  refine ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1, fun φ hφ => ?_⟩
  have hφd : IsChartTestFunction U (fun x => (fderiv ℝ φ x) v) := by
    refine ⟨fun m => ?_, ?_, (tsupport_fderiv_apply_subset v).trans hφ.2.2⟩
    · have hc : ContDiff ℝ (m + 1 : ℕ) φ := hφ.1 (m + 1)
      have hfd := hc.fderiv_right (by norm_cast : (m : WithTop ℕ∞) + 1 ≤ (m + 1 : ℕ))
      exact hfd.clm_apply contDiff_const
    · exact hφ.2.1.of_isClosed_subset isClosed_closure (tsupport_fderiv_apply_subset v)
  have hf1 := hφd.integrableOn_mul hU h₁.1
  have hf2 := hφd.integrableOn_mul hU h₂.1
  have hg1 := hφ.integrableOn_mul hU h₁.2.1
  have hg2 := hφ.integrableOn_mul hU h₂.2.1
  have hadd1 : (fun x => (f₁ x + f₂ x) * (fderiv ℝ φ x) v) =
      fun x => f₁ x * (fderiv ℝ φ x) v + f₂ x * (fderiv ℝ φ x) v := by ext x; ring
  have hadd2 : (fun x => (g₁ x + g₂ x) * φ x) = fun x => g₁ x * φ x + g₂ x * φ x := by ext x; ring
  rw [hadd1, hadd2, integral_add hf1 hf2, integral_add hg1 hg2, h₁.2.2 φ hφ, h₂.2.2 φ hφ]
  ring

theorem chartWeakDeriv_const_mul {U : Set PlaneCoord} {v : PlaneCoord} (c : ℝ)
    {f g : PlaneCoord → ℝ} (h : chartWeakDeriv U v f g) :
    chartWeakDeriv U v (fun y => c * f y) (fun y => c * g y) := by
  have hcm : ∀ {u : PlaneCoord → ℝ}, LocallyIntegrableOn u U volume →
      LocallyIntegrableOn (fun y => c * u y) U volume := fun hu x hx => by
    obtain ⟨s, hs, hint⟩ := hu x hx
    exact ⟨s, hs, hint.const_mul c⟩
  refine ⟨hcm h.1, hcm h.2.1, fun φ hφ => ?_⟩
  have h1 : (fun x => c * f x * (fderiv ℝ φ x) v) = fun x => c * (f x * (fderiv ℝ φ x) v) := by
    ext x; ring
  have h2 : (fun x => c * g x * φ x) = fun x => c * (g x * φ x) := by ext x; ring
  rw [h1, h2, integral_mul_left, integral_mul_left, h.2.2 φ hφ]
  ring

theorem chartWeakDeriv_finset_sum {α : Type*} {U : Set PlaneCoord} (hU : IsOpen U) {v : PlaneCoord}
    (s : Finset α) (f g : α → PlaneCoord → ℝ)
    (h : ∀ i ∈ s, chartWeakDeriv U v (f i) (g i)) :
    chartWeakDeriv U v (fun y => ∑ i ∈ s, f i y) (fun y => ∑ i ∈ s, g i y) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨locallyIntegrableOn_const 0, locallyIntegrableOn_const 0, fun φ _ => by simp⟩
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact chartWeakDeriv_add hU (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem chartWeakDeriv_list_sum {α : Type*} {U : Set PlaneCoord} (hU : IsOpen U) {v : PlaneCoord}
    (l : List α) (f g : α → PlaneCoord → ℝ)
    (h : ∀ i ∈ l, chartWeakDeriv U v (f i) (g i)) :
    chartWeakDeriv U v (fun y => (l.map (fun i => f i y)).sum)
      (fun y => (l.map (fun i => g i y)).sum) := by
  induction l with
  | nil =>
    refine ⟨locallyIntegrableOn_const 0, locallyIntegrableOn_const 0, fun φ _ => by simp⟩
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    exact chartWeakDeriv_add hU (h a (List.mem_cons_self a t))
      (ih fun i hi => h i (List.mem_cons_of_mem a hi))

theorem chartWeakDeriv_const {U : Set PlaneCoord} (hU : IsOpen U) (v : PlaneCoord) (c : ℝ) :
    chartWeakDeriv U v (fun _ => c) (fun _ => 0) := by
  refine ⟨locallyIntegrableOn_const c, locallyIntegrableOn_const 0, fun φ hφ => ?_⟩
  simp only [zero_mul, integral_zero, neg_zero]
  have h1 : ∫ x in U, c * (fderiv ℝ φ x) v = c * ∫ x in U, (fderiv ℝ φ x) v := integral_mul_left c _
  rw [h1]
  suffices h0 : ∫ x in U, (fderiv ℝ φ x) v = 0 by rw [h0, mul_zero]
  have hz : ∀ x ∉ U, (fderiv ℝ φ x) v = 0 := fun x hx =>
    image_eq_zero_of_nmem_tsupport (f := fun x => (fderiv ℝ φ x) v)
      (fun hm => hx (hφ.2.2 (tsupport_fderiv_apply_subset v hm)))
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  have hφC1 : ContDiff ℝ 1 φ := hφ.1 1
  have htrans : ∀ t : ℝ, t ≠ 0 →
      ∫ x : PlaneCoord, t⁻¹ * (φ (x + t • v) - φ x) = 0 := by
    intro t _
    have hφint : Integrable φ volume := (hφ.1 0).continuous.integrable_of_hasCompactSupport hφ.2.1
    have hφint' : Integrable (fun x => φ (x + t • v)) volume := hφint.comp_add_right (t • v)
    rw [integral_mul_left, integral_sub hφint' hφint, integral_add_right_eq_self, sub_self, mul_zero]
  have hlim : Tendsto (fun n : ℕ => ∫ x : PlaneCoord, ((n + 1 : ℝ)⁻¹)⁻¹ *
      (φ (x + ((n + 1 : ℝ)⁻¹) • v) - φ x)) atTop (𝓝 (∫ x : PlaneCoord, (fderiv ℝ φ x) v)) := by
    have hK : IsCompact (tsupport φ) := hφ.2.1
    have hbound_exists : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : PlaneCoord, ‖(fderiv ℝ φ x) v‖ ≤ M := by
      rcases (tsupport φ).eq_empty_or_nonempty with hemp | hne
      · refine ⟨0, le_rfl, fun x => ?_⟩
        have hx : x ∉ tsupport φ := by simp [hemp]
        have : (fderiv ℝ φ x) v = 0 :=
          image_eq_zero_of_nmem_tsupport (f := fun x => (fderiv ℝ φ x) v)
            (fun hm => hx (tsupport_fderiv_apply_subset v hm))
        simp [this]
      · obtain ⟨x₀, _, hx₀⟩ := hK.exists_isMaxOn hne
          ((hφC1.continuous_fderiv le_rfl).clm_apply continuous_const).norm.continuousOn
        refine ⟨‖(fderiv ℝ φ x₀) v‖, norm_nonneg _, fun x => ?_⟩
        by_cases hx : x ∈ tsupport φ
        · exact hx₀ hx
        · have : (fderiv ℝ φ x) v = 0 :=
            image_eq_zero_of_nmem_tsupport (f := fun x => (fderiv ℝ φ x) v)
              (fun hm => hx (tsupport_fderiv_apply_subset v hm))
          simp [this]
    obtain ⟨M, hM0, hM⟩ := hbound_exists
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : PlaneCoord)
    set B : Set PlaneCoord := Metric.closedBall 0 (R + ‖v‖ + 1)
    have hB_meas : MeasurableSet B := measurableSet_closedBall
    have hB_int : Integrable (B.indicator fun _ => M) volume :=
      (integrableOn_const.mpr (Or.inr measure_closedBall_lt_top)).integrable_indicator hB_meas
    refine tendsto_integral_of_dominated_convergence (B.indicator fun _ => M) ?_ hB_int ?_ ?_
    · intro n
      have hc : Continuous (fun x => ((n + 1 : ℝ)⁻¹)⁻¹ * (φ (x + ((n + 1 : ℝ)⁻¹) • v) - φ x)) :=
        continuous_const.mul (((hφ.1 0).continuous.comp (continuous_id.add continuous_const)).sub
          (hφ.1 0).continuous)
      exact hc.aestronglyMeasurable
    · intro n
      filter_upwards with x
      set t : ℝ := ((n + 1 : ℝ)⁻¹)
      have htpos : 0 < t := by positivity
      have htle1 : t ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      by_cases hxB : x ∈ B
      · rw [Set.indicator_of_mem hxB]
        -- By MVT on `s ↦ φ (x + s • v)` on `[0, t]`
        let ψ : ℝ → ℝ := fun s => φ (x + s • v)
        have hψ : ∀ s ∈ Set.Icc 0 t, HasDerivAt ψ ((fderiv ℝ φ (x + s • v)) v) s := by
          intro s _
          have h1 : HasDerivAt (fun s : ℝ => x + s • v) v s := by
            simpa using (hasDerivAt_id s).smul_const v |>.const_add x
          exact ((hφC1.differentiable le_rfl (x + s • v)).hasFDerivAt).comp_hasDerivAt s h1
        have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun s hs => (hψ s hs).hasDerivWithinAt) (fun s _ => hM _) (convex_Icc 0 t)
          (Set.left_mem_Icc.mpr htpos.le) (Set.right_mem_Icc.mpr htpos.le)
        simp only [ψ, zero_smul, add_zero, Real.norm_eq_abs, sub_zero, abs_of_pos htpos] at hmvt
        rw [norm_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr htpos), Real.norm_eq_abs]
        calc t⁻¹ * |φ (x + t • v) - φ x| ≤ t⁻¹ * (M * t) :=
              mul_le_mul_of_nonneg_left hmvt (inv_nonneg.mpr htpos.le)
          _ = M := by field_simp [htpos.ne']
      · rw [Set.indicator_of_not_mem hxB]
        have hx1 : x ∉ tsupport φ := by
          intro hmem
          apply hxB
          have := hR hmem
          simp only [B, Metric.mem_closedBall, dist_zero_right] at this ⊢
          linarith [norm_nonneg v]
        have hx2 : x + t • v ∉ tsupport φ := by
          intro hmem
          apply hxB
          have h1 : ‖x + t • v‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem
          have h2 : ‖x‖ ≤ ‖x + t • v‖ + ‖t • v‖ := by
            simpa [add_sub_cancel_right] using norm_sub_le (x + t • v) (t • v)
          have h3 : ‖t • v‖ ≤ ‖v‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos htpos]
            exact mul_le_of_le_one_left (norm_nonneg v) htle1
          simp only [B, Metric.mem_closedBall, dist_zero_right]
          linarith
        rw [image_eq_zero_of_nmem_tsupport hx1, image_eq_zero_of_nmem_tsupport hx2]
        simp
    · filter_upwards with x
      have hlin : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const v |>.const_add x
      have hfd : HasFDerivAt φ (fderiv ℝ φ x) (x + (0 : ℝ) • v) := by
        simpa using (hφC1.differentiable le_rfl x).hasFDerivAt
      have h1 : HasDerivAt (fun s : ℝ => φ (x + s • v)) ((fderiv ℝ φ x) v) 0 :=
        hfd.comp_hasDerivAt 0 hlin
      have hslope := h1.tendsto_slope_zero_right
      have hseq0 : Tendsto (fun n : ℕ => ((n + 1 : ℝ)⁻¹)) atTop (𝓝 0) := by
        simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat
      have hseq : Tendsto (fun n : ℕ => ((n + 1 : ℝ)⁻¹)) atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          hseq0 (Eventually.of_forall fun n => show (0 : ℝ) < ((n : ℝ) + 1)⁻¹ by positivity)
      simpa [Function.comp_def, slope_def_field, div_eq_inv_mul, inv_inv] using hslope.comp hseq
  have hconst : (fun n : ℕ => ∫ x : PlaneCoord, ((n + 1 : ℝ)⁻¹)⁻¹ *
      (φ (x + ((n + 1 : ℝ)⁻¹) • v) - φ x)) = fun _ => 0 := by
    ext n; exact htrans _ (by positivity)
  rw [hconst] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-! ### Uniqueness of `HasCovJet`, `CompactSq`, `HasPieceNormSq`, `CylSq`, and `SourceSq` -/

theorem chartWeakCovDeriv_zero_iff {ι : Type*} [Fintype ι] {U : Set PlaneCoord} (d : Fin 2)
    (f g : PlaneCoord → ι → ℝ) :
    chartWeakCovDeriv U 0 d f g ↔ chartWeakDerivVec U (planeDir d) f g := by
  constructor
  · rintro ⟨h, hh, hgh⟩ i
    have hgi : (fun x => h x i) =ᵐ[volume.restrict U] (fun x => g x i) := by
      filter_upwards [hgh] with x hx
      simpa using (congrFun hx i).symm
    exact chartWeakDeriv_congr EventuallyEq.rfl hgi (hh i)
  · intro h
    exact ⟨g, h, Filter.Eventually.of_forall fun x => by simp⟩

theorem chartWeakCovWord_zero_ae_unique {ι : Type*} [Fintype ι] {U : Set PlaneCoord} (hU : IsOpen U) :
    ∀ (w : List (Fin 2)) {f₁ f₂ g₁ g₂ : PlaneCoord → ι → ℝ},
      f₁ =ᵐ[volume.restrict U] f₂ →
      chartWeakCovWord U 0 w f₁ g₁ →
      chartWeakCovWord U 0 w f₂ g₂ →
      g₁ =ᵐ[volume.restrict U] g₂
  | [], _, _, _, _, hf, h1, h2 => h1.symm.trans (hf.trans h2)
  | d :: w, _, _, g₁, g₂, hf, ⟨h1, hw1, hd1⟩, ⟨h2, hw2, hd2⟩ => by
    have hh : h1 =ᵐ[volume.restrict U] h2 := chartWeakCovWord_zero_ae_unique hU w hf hw1 hw2
    have hd1' : chartWeakDerivVec U (planeDir d) h1 g₁ := (chartWeakCovDeriv_zero_iff d h1 g₁).mp hd1
    have hd2' : chartWeakDerivVec U (planeDir d) h2 g₂ := (chartWeakCovDeriv_zero_iff d h2 g₂).mp hd2
    have hcomp : ∀ i, volume.restrict U {x | ¬ g₁ x i = g₂ x i} = 0 := by
      intro i
      have hhi : (fun x => h1 x i) =ᵐ[volume.restrict U] (fun x => h2 x i) := by
        filter_upwards [hh] with x hx; exact congrFun hx i
      exact ae_iff.mp (chartWeakDeriv.ae_unique hU (hd1' i)
        (chartWeakDeriv_congr hhi.symm EventuallyEq.rfl (hd2' i)))
    change ∀ᵐ x ∂(volume.restrict U), g₁ x = g₂ x
    rw [ae_iff]
    have hsub : {x | ¬ g₁ x = g₂ x} ⊆ ⋃ i : ι, {x | ¬ g₁ x i = g₂ x i} := by
      intro x hx
      by_contra hnot
      simp only [mem_iUnion, mem_setOf_eq, not_exists, not_not] at hnot
      exact hx (funext hnot)
    exact measure_mono_null hsub (measure_iUnion_null hcomp)

theorem HasCovJet.ae_unique {ι : Type*} [Fintype ι] {U : Set PlaneCoord} (hU : IsOpen U) {k : ℕ}
    {f₁ f₂ : PlaneCoord → ι → ℝ} {G₁ G₂ : List (Fin 2) → PlaneCoord → ι → ℝ}
    (hf : f₁ =ᵐ[volume.restrict U] f₂) (h₁ : HasCovJet U 0 k f₁ G₁) (h₂ : HasCovJet U 0 k f₂ G₂) :
    ∀ w : List (Fin 2), w.length ≤ k → G₁ w =ᵐ[volume.restrict U] G₂ w :=
  fun w hw => chartWeakCovWord_zero_ae_unique hU w hf (h₁ w hw) (h₂ w hw)

theorem CompactSq.congr {ι : Type} [Fintype ι] {k : ℕ} {f₁ f₂ : PlaneCoord → ι → ℝ} {r : ℝ}
    (heq : EqOn f₁ f₂ (disk 2)) (h : CompactSq k f₁ r) : CompactSq k f₂ r := by
  rcases h with ⟨hcont, J, hJ, hfin, hr⟩
  have hcont2 : ContinuousOn f₂ (disk 2) := hcont.congr (fun z hz => (heq hz).symm)
  have hdisk2 : IsOpen (disk 2) := Metric.isOpen_ball
  have hae2 : f₁ =ᵐ[volume.restrict (disk 2)] f₂ := by
    filter_upwards [ae_restrict_mem hdisk2.measurableSet] with z hz
    exact heq hz
  have hJ2 : HasCovJet (disk 2) 0 k f₂ J := by
    intro w hw
    induction w with
    | nil => exact hae2.symm.trans (hJ [] hw)
    | cons d w ih =>
      rcases hJ (d :: w) hw with ⟨h', hw', hd'⟩
      exact ⟨h', ih (Nat.le_of_succ_le hw) |> fun _ => by
        -- Use `chartWeakCovWord_zero_congr_left`
        clear ih
        have hstep : ∀ (u : List (Fin 2)) {a b c : PlaneCoord → ι → ℝ},
            a =ᵐ[volume.restrict (disk 2)] b → chartWeakCovWord (disk 2) 0 u a c →
            chartWeakCovWord (disk 2) 0 u b c := by
          intro u
          induction u with
          | nil => intro a b c hab hac; exact hab.symm.trans hac
          | cons d' u' ihu =>
            intro a b c hab ⟨m, hm, hdm⟩
            exact ⟨m, ihu hab hm, hdm⟩
        exact hstep w hae2 hw', hd'⟩
  have hdisk1_sub : disk 1 ⊆ disk 2 := by
    intro z hz; simp only [disk, Metric.mem_ball] at hz ⊢; linarith
  have hae1 : pieceJets 0 f₁ J =ᵐ[volume.restrict (disk 1)] pieceJets 0 f₂ J := by
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with z hz
    ext l
    cases l with
    | zero => simp [pieceJets, heq (hdisk1_sub hz)]
    | succ l => rfl
  refine ⟨hcont2, J, hJ2, ?_, ?_⟩
  · refine hfin.congr ?_
    filter_upwards [hae1] with z hz; simp [hz]
  · rw [hr]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hae1] with z hz; simp [hz]

theorem CompactSq.unique {ι : Type} [Fintype ι] {k : ℕ} {f : PlaneCoord → ι → ℝ} {r₁ r₂ : ℝ}
    (h₁ : CompactSq k f r₁) (h₂ : CompactSq k f r₂) : r₁ = r₂ := by
  rcases h₁ with ⟨_, J₁, hJ₁, _, hr₁⟩
  rcases h₂ with ⟨_, J₂, hJ₂, _, hr₂⟩
  have hdisk1_sub : disk 1 ⊆ disk 2 := by
    intro z hz; simp only [disk, Metric.mem_ball] at hz ⊢; linarith
  have hae_J : ∀ w : List (Fin 2), w.length ≤ k →
      J₁ w =ᵐ[volume.restrict (disk 1)] J₂ w := fun w hw =>
    ae_restrict_of_ae_restrict_of_subset hdisk1_sub
      (HasCovJet.ae_unique Metric.isOpen_ball EventuallyEq.rfl hJ₁ hJ₂ w hw)
  have hae_int : ∀ᵐ x ∂(volume.restrict (disk 1)),
      (∑ j ∈ Finset.range (k + 1), (pieceJets 0 f J₁ x j) ^ 2) * Real.exp (2 * 0 * 0) =
      (∑ j ∈ Finset.range (k + 1), (pieceJets 0 f J₂ x j) ^ 2) * Real.exp (2 * 0 * 0) := by
    have hall : ∀ᵐ x ∂(volume.restrict (disk 1)),
        ∀ j ∈ (Finset.range (k + 1) : Set ℕ), ∀ w : Fin j → Fin 2,
          J₁ (List.ofFn w) x = J₂ (List.ofFn w) x := by
      rw [ae_ball_iff (Finset.countable_toSet _)]
      intro j hj
      rw [ae_all_iff]
      intro w
      exact hae_J (List.ofFn w) (by simp [Finset.mem_range.mp hj |> Nat.lt_succ_iff.mp])
    filter_upwards [hall] with x hx
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    cases j with
    | zero => rfl
    | succ j =>
      simp only [pieceJets_succ_sq, covTensorNormSq]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [hx (j + 1) hj w]
  rw [hr₁, hr₂]
  congr 1
  exact integral_congr_ae hae_int

theorem volume_coord1_eq_zero (c : ℝ) : volume {x : PlaneCoord | x 1 = c} = 0 := by
  let e : PlaneCoord ≃ᵐ (ℝ × ℝ) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.toMeasurableEquiv.trans
      (MeasurableEquiv.finTwoArrow)
  have hemp : MeasurePreserving e volume (volume.prod volume) :=
    (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp
      (EuclideanSpace.volume_preserving_measurableEquiv (Fin 2))
  have hpre : e ⁻¹' (Set.univ ×ˢ ({c} : Set ℝ)) = {x : PlaneCoord | x 1 = c} := by
    ext x; simp [e, eq_comm]
  rw [← hpre, hemp.measure_preimage (MeasurableSet.univ.prod (measurableSet_singleton c)).nullMeasurableSet,
    Measure.prod_prod, Real.volume_singleton, mul_zero]

theorem volume_period_diff_strip (r : CylinderRegion) :
    volume (r.period \ r.strip) = 0 := by
  cases r with
  | positive a =>
    have hsub : (CylinderRegion.positive a).period \ (CylinderRegion.positive a).strip ⊆
        {x : PlaneCoord | x 1 = a} := by
      intro x ⟨hx1, hx2⟩
      simp only [CylinderRegion.period, CylinderRegion.strip, mem_setOf_eq, not_lt] at hx1 hx2
      exact le_antisymm hx2 hx1.2.2
    exact measure_mono_null hsub (volume_coord1_eq_zero a)
  | negative b =>
    have hsub : (CylinderRegion.negative b).period \ (CylinderRegion.negative b).strip ⊆
        {x : PlaneCoord | x 1 = b} := by
      intro x ⟨hx1, hx2⟩
      simp only [CylinderRegion.period, CylinderRegion.strip, mem_setOf_eq, not_lt] at hx1 hx2
      exact le_antisymm hx1.2.2 hx2
    exact measure_mono_null hsub (volume_coord1_eq_zero b)
  | finite a b =>
    have hsub : (CylinderRegion.finite a b).period \ (CylinderRegion.finite a b).strip ⊆
        {x : PlaneCoord | x 1 = a} ∪ {x : PlaneCoord | x 1 = b} := by
      intro x ⟨hx1, hx2⟩
      simp only [CylinderRegion.period, CylinderRegion.strip, mem_setOf_eq, not_and_or,
        not_lt] at hx1 hx2
      rcases hx2 with h | h
      · exact Or.inl (le_antisymm h hx1.2.2.1)
      · exact Or.inr (le_antisymm hx1.2.2.2 h)
    exact measure_mono_null hsub
      (measure_union_null (volume_coord1_eq_zero a) (volume_coord1_eq_zero b))

theorem ae_restrict_period_of_ae_restrict_strip {r : CylinderRegion} {P : PlaneCoord → Prop}
    (h : ∀ᵐ x ∂(volume.restrict r.strip), P x) :
    ∀ᵐ x ∂(volume.restrict r.period), P x := by
  have h1 : ∀ᵐ x ∂(volume.restrict (r.period ∩ r.strip)), P x :=
    ae_restrict_of_ae_restrict_of_subset Set.inter_subset_right h
  have h2 : volume.restrict r.period = volume.restrict (r.period ∩ r.strip) := by
    have hdiff : volume (r.period \ (r.period ∩ r.strip)) = 0 := by
      refine measure_mono_null ?_ (volume_period_diff_strip r)
      intro x ⟨hp, hnot⟩
      exact ⟨hp, fun hs => hnot ⟨hp, hs⟩⟩
    exact Measure.restrict_congr_set (ae_eq_set.mpr ⟨hdiff,
      by simp [Set.diff_eq_empty.mpr Set.inter_subset_left]⟩)
  rwa [h2]

theorem HasPieceNormSq.unique {ι : Type*} [Fintype ι] {r : CylinderRegion} {k : ℕ} {δ : ℝ}
    {c : ι → ℝ} {f : PlaneCoord → ι → ℝ} {v₁ v₂ : ℝ}
    (h₁ : HasPieceNormSq r 0 k δ c f v₁) (h₂ : HasPieceNormSq r 0 k δ c f v₂) : v₁ = v₂ := by
  rcases h₁ with ⟨G₁, hG₁, _, hv₁⟩
  rcases h₂ with ⟨G₂, hG₂, _, hv₂⟩
  have hae_G : ∀ w : List (Fin 2), w.length ≤ k →
      G₁ w =ᵐ[volume.restrict r.period] G₂ w := fun w hw =>
    ae_restrict_period_of_ae_restrict_strip
      (HasCovJet.ae_unique r.isOpen_strip EventuallyEq.rfl hG₁ hG₂ w hw)
  have hae_int : ∀ᵐ x ∂(volume.restrict r.period),
      (∑ j ∈ Finset.range (k + 1), (pieceJets c f G₁ x j) ^ 2) * Real.exp (2 * δ * r.distance x) =
      (∑ j ∈ Finset.range (k + 1), (pieceJets c f G₂ x j) ^ 2) * Real.exp (2 * δ * r.distance x) := by
    have hall : ∀ᵐ x ∂(volume.restrict r.period),
        ∀ j ∈ (Finset.range (k + 1) : Set ℕ), ∀ w : Fin j → Fin 2,
          G₁ (List.ofFn w) x = G₂ (List.ofFn w) x := by
      rw [ae_ball_iff (Finset.countable_toSet _)]
      intro j hj
      rw [ae_all_iff]
      intro w
      exact hae_G (List.ofFn w) (by simp [Finset.mem_range.mp hj |> Nat.lt_succ_iff.mp])
    filter_upwards [hall] with x hx
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    cases j with
    | zero => rfl
    | succ j =>
      simp only [pieceJets_succ_sq, covTensorNormSq]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [hx (j + 1) hj w]
  rw [hv₁, hv₂]
  congr 1
  exact integral_congr_ae hae_int

theorem CylSq.unique {ι : Type} [Fintype ι] {src : Bool} {k : ℕ} {δ : ℝ} {a : ℂ}
    {f : Bool → PlaneCoord → ι → ℝ} {v : ι → ℝ} {r₁ r₂ : ℝ}
    (h₁ : CylSq src k δ a f v r₁) (h₂ : CylSq src k δ a f v r₂) : r₁ = r₂ := by
  unfold CylSq at h₁ h₂
  cases src
  · simp only [Bool.false_eq_true, ↓reduceIte] at h₁ h₂
    split_ifs at h₁ h₂ with ha
    · rcases h₁ with ⟨x₁, y₁, hx₁, hy₁, hr₁⟩
      rcases h₂ with ⟨x₂, y₂, hx₂, hy₂, hr₂⟩
      rw [hr₁, hr₂, HasPieceNormSq.unique hx₁.2.2.2 hx₂.2.2.2,
        HasPieceNormSq.unique hy₁.2.2.2 hy₂.2.2.2]
    · rcases h₁ with ⟨c₁, hc₁⟩
      rcases h₂ with ⟨c₂, hc₂⟩
      have hc : c₁ = c₂ := hc₁.2.2.1.trans hc₂.2.2.1.symm
      subst hc
      exact HasPieceNormSq.unique hc₁.2.2.2 hc₂.2.2.2
  · simp only [↓reduceIte] at h₁ h₂
    split_ifs at h₁ h₂ with ha
    · rcases h₁ with ⟨x₁, y₁, hx₁, hy₁, hr₁⟩
      rcases h₂ with ⟨x₂, y₂, hx₂, hy₂, hr₂⟩
      rw [hr₁, hr₂, HasPieceNormSq.unique hx₁.2.2.2 hx₂.2.2.2,
        HasPieceNormSq.unique hy₁.2.2.2 hy₂.2.2.2]
    · rcases h₁ with ⟨c₁, hc₁⟩
      rcases h₂ with ⟨c₂, hc₂⟩
      have hc : c₁ = c₂ := hc₁.2.2.1.2.2.trans hc₂.2.2.1.2.2.symm
      subst hc
      exact HasPieceNormSq.unique hc₁.2.2.2 hc₂.2.2.2

theorem SourceSq.unique {I : Context} {g : G I} {p : g.D.P} {w : g.Field p} {e : g.D.S.E}
    {r₁ r₂ : ℝ} (h₁ : g.SourceSq p w e r₁) (h₂ : g.SourceSq p w e r₂) : r₁ = r₂ := by
  rcases h₁ with ⟨_, a₁, b₁, ha₁, hb₁, hr₁⟩
  rcases h₂ with ⟨_, a₂, b₂, ha₂, hb₂, hr₂⟩
  have ha : a₁ = a₂ := funext fun i => CompactSq.unique (ha₁ i) (ha₂ i)
  have hb : b₁ = b₂ := funext fun j => CylSq.unique (hb₁ j) (hb₂ j)
  rw [hr₁, hr₂, ha, hb]

/-! ### Smooth scalar multiplication and the iterated Leibniz rule -/

theorem test_mul_smooth {U : Set PlaneCoord} (hU : IsOpen U) {a φ : PlaneCoord → ℝ}
    (ha : ContDiffOn ℝ ∞ a U) (hφ : IsChartTestFunction U φ) :
    IsChartTestFunction U (fun x => a x * φ x) := by
  have htsub : tsupport (fun x => a x * φ x) ⊆ tsupport φ :=
    closure_minimal (fun x hx => subset_closure fun h0 => hx (by simp [h0])) isClosed_closure
  refine ⟨fun m => ?_, hφ.2.1.of_isClosed_subset isClosed_closure htsub, htsub.trans hφ.2.2⟩
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases hx : x ∈ U
  · exact ((ha.of_le (WithTop.coe_le_coe.mpr (le_top : (m : ℕ∞) ≤ ⊤))).mul (hφ.1 m).contDiffOn).contDiffAt (hU.mem_nhds hx)
  · have hnot : x ∉ tsupport φ := fun hm => hx (hφ.2.2 hm)
    have hopen : IsOpen (tsupport φ)ᶜ := isClosed_closure.isOpen_compl
    have hev : (fun y => a y * φ y) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨(tsupport φ)ᶜ, hopen.mem_nhds hnot, fun y hy => by
        simp [image_eq_zero_of_nmem_tsupport hy]⟩
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev

theorem chartWeakDeriv_mul_smooth {U : Set PlaneCoord} (hU : IsOpen U) {a : PlaneCoord → ℝ}
    (ha : ContDiffOn ℝ ∞ a U) (d : Fin 2) {f g : PlaneCoord → ℝ}
    (h : chartWeakDeriv U (planeDir d) f g) :
    chartWeakDeriv U (planeDir d) (fun x => a x * f x)
      (fun x => fderiv ℝ a x (planeDir d) * f x + a x * g x) := by
  have ha_cont : ContinuousOn a U := ha.continuousOn
  have hda_cont : ContinuousOn (fun x => fderiv ℝ a x (planeDir d)) U := by
    have h1 : ContDiffOn ℝ 1 a U := ha.of_le (by norm_cast)
    exact ((h1.continuousOn_fderivWithin hU.uniqueDiffOn le_rfl).congr fun x hx =>
      (fderivWithin_of_isOpen hU hx).symm).clm_apply continuousOn_const
  have hloc1 : LocallyIntegrableOn (fun x => a x * f x) U volume :=
    h.1.continuousOn_mul ha_cont hU.isLocallyClosed
  have hloc2 : LocallyIntegrableOn (fun x => fderiv ℝ a x (planeDir d) * f x + a x * g x) U volume :=
    (h.1.continuousOn_mul hda_cont hU.isLocallyClosed).add
      (h.2.1.continuousOn_mul ha_cont hU.isLocallyClosed)
  refine ⟨hloc1, hloc2, fun φ hφ => ?_⟩
  have haφ : IsChartTestFunction U (fun x => a x * φ x) := test_mul_smooth hU ha hφ
  have hkey := h.2.2 (fun x => a x * φ x) haφ
  -- Pointwise product rule for `fderiv ℝ (a * φ) x` on `U`
  have hprod : ∀ x ∈ U, fderiv ℝ (fun y => a y * φ y) x (planeDir d) =
      fderiv ℝ a x (planeDir d) * φ x + a x * fderiv ℝ φ x (planeDir d) := by
    intro x hx
    have hda : DifferentiableAt ℝ a x :=
      (ha.differentiableOn (by simp) x hx).differentiableAt (hU.mem_nhds hx)
    have hdφ : DifferentiableAt ℝ φ x := (hφ.1 1).differentiable le_rfl x
    have hmul := HasFDerivAt.mul hda.hasFDerivAt hdφ.hasFDerivAt
    have hfd := hmul.fderiv
    have := congrArg (fun L => L (planeDir d)) hfd
    simpa [add_comm, mul_comm] using this
  have hφd : IsChartTestFunction U (fun x => (fderiv ℝ φ x) (planeDir d)) := by
    refine ⟨fun m => ?_, hφ.2.1.of_isClosed_subset isClosed_closure (tsupport_fderiv_apply_subset _),
      (tsupport_fderiv_apply_subset _).trans hφ.2.2⟩
    exact ((hφ.1 (m + 1)).fderiv_right (by norm_cast : (m : WithTop ℕ∞) + 1 ≤ (m + 1 : ℕ))).clm_apply
      contDiff_const
  have haφd : IsChartTestFunction U (fun x => a x * (fderiv ℝ φ x) (planeDir d)) :=
    test_mul_smooth hU ha hφd
  have hdaφ : IsChartTestFunction U (fun x => fderiv ℝ a x (planeDir d) * φ x) := by
    have hda_sm : ContDiffOn ℝ ∞ (fun x => fderiv ℝ a x (planeDir d)) U := by
      have hfd := ha.fderivWithin hU.uniqueDiffOn (m := ∞) (by simp)
      exact (hfd.congr fun x hx => (fderivWithin_of_isOpen hU hx).symm).clm_apply contDiffOn_const
    exact test_mul_smooth hU hda_sm hφ
  have hi1 : IntegrableOn (fun x => f x * (fderiv ℝ a x (planeDir d) * φ x)) U volume :=
    hdaφ.integrableOn_mul hU h.1
  have hi2 : IntegrableOn (fun x => f x * (a x * (fderiv ℝ φ x) (planeDir d))) U volume :=
    haφd.integrableOn_mul hU h.1
  have hi3 : IntegrableOn (fun x => (fderiv ℝ a x (planeDir d) * f x) * φ x) U volume := by
    have : (fun x => (fderiv ℝ a x (planeDir d) * f x) * φ x) =
        fun x => f x * (fderiv ℝ a x (planeDir d) * φ x) := by ext x; ring
    rw [this]; exact hi1
  have hi4 : IntegrableOn (fun x => (a x * g x) * φ x) U volume := by
    have : (fun x => (a x * g x) * φ x) = fun x => g x * (a x * φ x) := by ext x; ring
    rw [this]; exact haφ.integrableOn_mul hU h.2.1
  have heq_lhs : ∫ x in U, f x * fderiv ℝ (fun y => a y * φ y) x (planeDir d) =
      (∫ x in U, f x * (fderiv ℝ a x (planeDir d) * φ x)) +
      (∫ x in U, f x * (a x * (fderiv ℝ φ x) (planeDir d))) := by
    rw [← integral_add hi1 hi2]
    refine setIntegral_congr_fun hU.measurableSet fun x hx => ?_
    rw [hprod x hx]; ring
  have heq_1 : ∫ x in U, (a x * f x) * (fderiv ℝ φ x) (planeDir d) =
      ∫ x in U, f x * (a x * (fderiv ℝ φ x) (planeDir d)) := by
    congr 1; ext x; ring
  have heq_2 : ∫ x in U, (fderiv ℝ a x (planeDir d) * f x + a x * g x) * φ x =
      (∫ x in U, f x * (fderiv ℝ a x (planeDir d) * φ x)) +
      (∫ x in U, g x * (a x * φ x)) := by
    have : (fun x => (fderiv ℝ a x (planeDir d) * f x + a x * g x) * φ x) =
        fun x => (fderiv ℝ a x (planeDir d) * f x) * φ x + (a x * g x) * φ x := by ext x; ring
    rw [this, integral_add hi3 hi4]
    congr 1 <;> [congr 1; congr 1] <;> ext x <;> ring
  rw [heq_1, heq_2]
  linarith

/-- Iterated classical directional derivative along a word of coordinate directions. -/
def dirDerivWord : List (Fin 2) → (PlaneCoord → ℝ) → PlaneCoord → ℝ
  | [], a => a
  | d :: w, a => fun x => fderiv ℝ (dirDerivWord w a) x (planeDir d)

theorem contDiffOn_dirDerivWord {U : Set PlaneCoord} (hU : IsOpen U) {a : PlaneCoord → ℝ}
    (ha : ContDiffOn ℝ ∞ a U) :
    ∀ w : List (Fin 2), ContDiffOn ℝ ∞ (dirDerivWord w a) U
  | [] => ha
  | d :: w => by
    have hw := contDiffOn_dirDerivWord hU ha w
    have hfd := hw.fderivWithin hU.uniqueDiffOn (m := ∞) (by simp)
    exact (hfd.congr fun x hx => (fderivWithin_of_isOpen hU hx).symm).clm_apply contDiffOn_const

/-- All ways of splitting a word into two subwords (preserving order). -/
def wordSplits : List (Fin 2) → List (List (Fin 2) × List (Fin 2))
  | [] => [([], [])]
  | d :: w => (wordSplits w).flatMap (fun p => [(d :: p.1, p.2), (p.1, d :: p.2)])

theorem wordSplits_cons_map_sum (d : Fin 2) (w : List (Fin 2))
    (F : List (Fin 2) × List (Fin 2) → ℝ) :
    ((wordSplits (d :: w)).map F).sum =
      ((wordSplits w).map fun p => F (d :: p.1, p.2) + F (p.1, d :: p.2)).sum := by
  have haux : ∀ L : List (List (Fin 2) × List (Fin 2)),
      ((L.flatMap fun p => [(d :: p.1, p.2), (p.1, d :: p.2)]).map F).sum =
        (L.map fun p => F (d :: p.1, p.2) + F (p.1, d :: p.2)).sum := by
    intro L
    induction L with
    | nil => rfl
    | cons p t ih => simp [List.flatMap_cons, ih, add_assoc]
  exact haux (wordSplits w)

theorem wordSplits_length_sum : ∀ (w : List (Fin 2)) (p : List (Fin 2) × List (Fin 2)),
    p ∈ wordSplits w → p.1.length + p.2.length = w.length
  | [], p, hp => by simp [wordSplits] at hp; rw [hp]; rfl
  | d :: w, p, hp => by
    simp only [wordSplits, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with ⟨q, hq, rfl | rfl⟩
    · have := wordSplits_length_sum w q hq; simp [List.length_cons]; omega
    · have := wordSplits_length_sum w q hq; simp [List.length_cons]; omega

/-- Leibniz jet for `a * f` (scalar `a`, vector `f`). -/
def leibnizJet {ι : Type*} (a : PlaneCoord → ℝ) (G : List (Fin 2) → PlaneCoord → ι → ℝ)
    (w : List (Fin 2)) (x : PlaneCoord) (i : ι) : ℝ :=
  ((wordSplits w).map (fun p => dirDerivWord p.1 a x * G p.2 x i)).sum

theorem hasCovJet_smul_smooth {ι : Type*} [Fintype ι] {U : Set PlaneCoord} (hU : IsOpen U)
    {k : ℕ} {a : PlaneCoord → ℝ} (ha : ContDiffOn ℝ ∞ a U)
    {f : PlaneCoord → ι → ℝ} {G : List (Fin 2) → PlaneCoord → ι → ℝ}
    (hG : HasCovJet U 0 k f G) :
    HasCovJet U 0 k (fun x => a x • f x) (leibnizJet a G) := by
  -- First show `chartWeakDerivVec U (planeDir d) (G w) (G (d :: w))` whenever `(d :: w).length ≤ k`
  have hstep : ∀ (d : Fin 2) (w : List (Fin 2)), (d :: w).length ≤ k →
      chartWeakDerivVec U (planeDir d) (G w) (G (d :: w)) := by
    intro d w hlen
    have h1 := hG w (Nat.le_of_succ_le hlen)
    rcases hG (d :: w) hlen with ⟨h', hw', hd'⟩
    have hh : G w =ᵐ[volume.restrict U] h' := chartWeakCovWord_zero_ae_unique hU w EventuallyEq.rfl h1 hw'
    intro i
    have hhi : (fun x => G w x i) =ᵐ[volume.restrict U] (fun x => h' x i) := by
      filter_upwards [hh] with x hx; exact congrFun hx i
    exact chartWeakDeriv_congr hhi.symm EventuallyEq.rfl ((chartWeakCovDeriv_zero_iff d h' _).mp hd' i)
  intro w hw
  induction w with
  | nil =>
    have h0 := hG [] (Nat.zero_le k)
    filter_upwards [h0] with x hx
    ext i
    simp [leibnizJet, wordSplits, dirDerivWord, hx]
  | cons d w ih =>
    refine ⟨leibnizJet a G w, ih (Nat.le_of_succ_le hw), ?_⟩
    rw [chartWeakCovDeriv_zero_iff]
    intro i
    have hsum := chartWeakDeriv_list_sum hU (wordSplits w)
      (fun p x => dirDerivWord p.1 a x * G p.2 x i)
      (fun p x => dirDerivWord (d :: p.1) a x * G p.2 x i + dirDerivWord p.1 a x * G (d :: p.2) x i)
      (fun p hp => by
        have hlen : p.2.length + 1 ≤ k := by
          have := wordSplits_length_sum w p hp
          simp only [List.length_cons] at hw
          omega
        exact chartWeakDeriv_mul_smooth hU (contDiffOn_dirDerivWord hU ha p.1) d
          (hstep d p.2 (by simpa [List.length_cons] using hlen) i))
    have heq_g : (fun x => ((wordSplits (d :: w)).map
        (fun p => dirDerivWord p.1 a x * G p.2 x i)).sum) =
        (fun x => ((wordSplits w).map (fun p =>
          dirDerivWord (d :: p.1) a x * G p.2 x i + dirDerivWord p.1 a x * G (d :: p.2) x i)).sum) := by
      ext x
      exact wordSplits_cons_map_sum d w (fun p => dirDerivWord p.1 a x * G p.2 x i)
    simpa [leibnizJet, heq_g] using hsum

theorem hasCovJet_add {ι : Type*} [Fintype ι] {U : Set PlaneCoord} (hU : IsOpen U) {k : ℕ}
    {f₁ f₂ : PlaneCoord → ι → ℝ} {G₁ G₂ : List (Fin 2) → PlaneCoord → ι → ℝ}
    (h₁ : HasCovJet U 0 k f₁ G₁) (h₂ : HasCovJet U 0 k f₂ G₂) :
    HasCovJet U 0 k (fun x => f₁ x + f₂ x) (fun w x => G₁ w x + G₂ w x) := by
  intro w hw
  induction w with
  | nil =>
    filter_upwards [h₁ [] hw, h₂ [] hw] with x hx1 hx2
    simp [hx1, hx2]
  | cons d w ih =>
    refine ⟨fun x => G₁ w x + G₂ w x, ih (Nat.le_of_succ_le hw), ?_⟩
    rw [chartWeakCovDeriv_zero_iff]
    intro i
    rcases h₁ (d :: w) hw with ⟨m₁, hm₁, hd₁⟩
    rcases h₂ (d :: w) hw with ⟨m₂, hm₂, hd₂⟩
    have heq₁ : G₁ w =ᵐ[volume.restrict U] m₁ :=
      chartWeakCovWord_zero_ae_unique hU w EventuallyEq.rfl (h₁ w (Nat.le_of_succ_le hw)) hm₁
    have heq₂ : G₂ w =ᵐ[volume.restrict U] m₂ :=
      chartWeakCovWord_zero_ae_unique hU w EventuallyEq.rfl (h₂ w (Nat.le_of_succ_le hw)) hm₂
    have heq₁i : (fun x => G₁ w x i) =ᵐ[volume.restrict U] (fun x => m₁ x i) :=
      heq₁.mono fun x hx => congrFun hx i
    have heq₂i : (fun x => G₂ w x i) =ᵐ[volume.restrict U] (fun x => m₂ x i) :=
      heq₂.mono fun x hx => congrFun hx i
    have h1' : chartWeakDeriv U (planeDir d) (fun x => G₁ w x i) (fun x => G₁ (d :: w) x i) :=
      chartWeakDeriv_congr heq₁i.symm EventuallyEq.rfl
        ((chartWeakCovDeriv_zero_iff d m₁ _).mp hd₁ i)
    have h2' : chartWeakDeriv U (planeDir d) (fun x => G₂ w x i) (fun x => G₂ (d :: w) x i) :=
      chartWeakDeriv_congr heq₂i.symm EventuallyEq.rfl
        ((chartWeakCovDeriv_zero_iff d m₂ _).mp hd₂ i)
    exact chartWeakDeriv_add hU h1' h2'

theorem hasCovJet_const {ι : Type*} [Fintype ι] {U : Set PlaneCoord} (hU : IsOpen U) {k : ℕ}
    (c : ι → ℝ) :
    HasCovJet U 0 k (fun _ => c) (fun w => if w = [] then fun _ => c else 0) := by
  intro w _
  cases w with
  | nil => exact EventuallyEq.rfl
  | cons d w =>
    cases w with
    | nil =>
      refine ⟨fun _ => c, EventuallyEq.rfl, ?_⟩
      rw [chartWeakCovDeriv_zero_iff]
      intro i
      simpa using chartWeakDeriv_const hU (planeDir d) (c i)
    | cons d' w' =>
      refine ⟨0, ?_, ?_⟩
      · have ih := hasCovJet_const (k := (d' :: w').length) hU c (d' :: w') le_rfl
        simpa using ih
      · rw [chartWeakCovDeriv_zero_iff]
        intro i
        simpa using chartWeakDeriv_const hU (planeDir d) 0

theorem hasCovJet_mono {ι : Type*} [Fintype ι] {U V : Set PlaneCoord} (hVU : V ⊆ U)
    (hV : MeasurableSet V) {k : ℕ}
    {f : PlaneCoord → ι → ℝ} {G : List (Fin 2) → PlaneCoord → ι → ℝ}
    (hG : HasCovJet U 0 k f G) : HasCovJet V 0 k f G := by
  intro w hw
  have hstep : ∀ (u : List (Fin 2)) {a b : PlaneCoord → ι → ℝ},
      chartWeakCovWord U 0 u a b → chartWeakCovWord V 0 u a b := by
    intro u
    induction u with
    | nil => intro a b hab; exact ae_restrict_of_ae_restrict_of_subset hVU hab
    | cons d u' ih =>
      intro a b ⟨m, hm, hdm⟩
      refine ⟨m, ih hm, ?_⟩
      rw [chartWeakCovDeriv_zero_iff] at hdm ⊢
      intro i
      exact chartWeakDeriv_subset hVU hV (hdm i)
  exact hstep w (hG w hw)

/-! ### Bubble seam involution `seam a` on `HasCovJet` -/

theorem seam_eq_sub (a : ℂ) (y : PlaneCoord) :
    seam a y = !₂[twist a, 6 * length a] - y := by
  ext i; fin_cases i <;> simp [seam]

theorem measurePreserving_seam (a : ℂ) : MeasurePreserving (seam a) volume volume := by
  have heq : seam a = fun y => !₂[twist a, 6 * length a] - y := funext (seam_eq_sub a)
  rw [heq]
  exact Measure.measurePreserving_sub_left volume !₂[twist a, 6 * length a]

theorem seam_image_strip (a : ℂ) :
    seam a '' (PieceKind.bubbleNeck (length a)).region.strip =
      (PieceKind.bubbleNeck (length a)).region.strip := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    simp only [PieceKind.region, CylinderRegion.strip, mem_setOf_eq, seam_apply_one] at hx ⊢
    constructor <;> linarith
  · intro hy
    refine ⟨seam a y, ?_, seam_involutive a y⟩
    simp only [PieceKind.region, CylinderRegion.strip, mem_setOf_eq, seam_apply_one] at hy ⊢
    constructor <;> linarith

theorem tsupport_comp_homeomorph (φ : PlaneCoord → ℝ) (e : PlaneCoord ≃ₜ PlaneCoord) :
    tsupport (fun x => φ (e x)) = e ⁻¹' tsupport φ := by
  have hsup : Function.support (fun x => φ (e x)) = e ⁻¹' Function.support φ := by
    ext x; simp [Function.mem_support]
  unfold tsupport
  rw [hsup, e.preimage_closure]

theorem isChartTestFunction_comp_seam (a : ℂ) {φ : PlaneCoord → ℝ}
    (hφ : IsChartTestFunction (PieceKind.bubbleNeck (length a)).region.strip φ) :
    IsChartTestFunction (PieceKind.bubbleNeck (length a)).region.strip (fun x => φ (seam a x)) := by
  set U := (PieceKind.bubbleNeck (length a)).region.strip
  have hseam_sm : ContDiff ℝ ∞ (seam a) := by
    rw [show seam a = fun y => !₂[twist a, 6 * length a] - y from funext (seam_eq_sub a)]
    exact contDiff_const.sub contDiff_id
  let hhomeo : Homeomorph PlaneCoord PlaneCoord :=
    { toFun := seam a
      invFun := seam a
      left_inv := seam_involutive a
      right_inv := seam_involutive a
      continuous_toFun := hseam_sm.continuous
      continuous_invFun := hseam_sm.continuous }
  have hts : tsupport (fun x => φ (seam a x)) = seam a ⁻¹' tsupport φ := by
    simpa [hhomeo] using tsupport_comp_homeomorph φ hhomeo
  refine ⟨fun m => (hφ.1 m).comp (hseam_sm.of_le (WithTop.coe_le_coe.mpr (le_top : (m : ℕ∞) ≤ ⊤))), ?_, ?_⟩
  · rw [HasCompactSupport, hts]
    have : seam a ⁻¹' tsupport φ = seam a '' tsupport φ := by
      ext x; constructor
      · intro hx; exact ⟨seam a x, hx, seam_involutive a x⟩
      · rintro ⟨y, hy, rfl⟩; simpa [seam_involutive] using hy
    rw [this]
    exact hφ.2.1.image hseam_sm.continuous
  · rw [hts]
    intro x hx
    have hmem : seam a x ∈ U := hφ.2.2 hx
    have : seam a (seam a x) ∈ seam a '' U := ⟨seam a x, hmem, rfl⟩
    rw [seam_involutive, seam_image_strip] at this
    exact this

theorem chartWeakDeriv_comp_seam (a : ℂ) (d : Fin 2) {f g : PlaneCoord → ℝ}
    (h : chartWeakDeriv (PieceKind.bubbleNeck (length a)).region.strip (planeDir d) f g) :
    chartWeakDeriv (PieceKind.bubbleNeck (length a)).region.strip (planeDir d)
      (fun x => f (seam a x)) (fun x => -(g (seam a x))) := by
  set U := (PieceKind.bubbleNeck (length a)).region.strip
  have hU : IsOpen U := (PieceKind.bubbleNeck (length a)).region.isOpen_strip
  have hmp := measurePreserving_seam a
  have hcont : Continuous (seam a) := by
    rw [show seam a = fun y => !₂[twist a, 6 * length a] - y from funext (seam_eq_sub a)]
    exact continuous_const.sub continuous_id
  have hseam_inv : seam a ⁻¹' U = U := by
    ext x; simp only [mem_preimage]
    have hU_eq : seam a '' U = U := seam_image_strip a
    constructor
    · intro hx; rw [← hU_eq]; exact ⟨seam a x, hx, seam_involutive a x⟩
    · intro hx; rw [← hU_eq]; exact ⟨x, hx, rfl⟩
  have hmpU : MeasurePreserving (seam a) (volume.restrict U) (volume.restrict U) := by
    have := hmp.restrict_preimage hU.measurableSet
    rwa [hseam_inv] at this
  let e : PlaneCoord ≃ᵐ PlaneCoord :=
    { toFun := seam a
      invFun := seam a
      left_inv := seam_involutive a
      right_inv := seam_involutive a
      measurable_toFun := hmp.measurable
      measurable_invFun := hmp.measurable }
  have hloc_comp : ∀ {u : PlaneCoord → ℝ}, LocallyIntegrableOn u U volume →
      LocallyIntegrableOn (fun x => u (seam a x)) U volume := by
    intro u hu x hx
    have hx' : seam a x ∈ U := by rwa [← hseam_inv] at hx
    obtain ⟨s, hs, hint⟩ := hu (seam a x) hx'
    rw [nhdsWithin_eq_nhds.mpr (hU.mem_nhds hx')] at hs
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hs
    have hsub : Metric.closedBall (seam a x) (ε / 2) ⊆ s :=
      (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball
    have hint_cb : IntegrableOn u (Metric.closedBall (seam a x) (ε / 2)) volume :=
      hint.mono_set hsub
    have hpre_mem : seam a ⁻¹' Metric.closedBall (seam a x) (ε / 2) ∈ 𝓝[U] x :=
      nhdsWithin_le_nhds (hcont.continuousAt.preimage_mem_nhds (Metric.closedBall_mem_nhds _ (half_pos hε)))
    refine ⟨seam a ⁻¹' Metric.closedBall (seam a x) (ε / 2), hpre_mem, ?_⟩
    exact ((hmp.restrict_preimage measurableSet_closedBall).integrable_comp_emb
      e.measurableEmbedding).mpr hint_cb
  refine ⟨hloc_comp h.1, (hloc_comp h.2.1).neg, fun φ hφ => ?_⟩
  have hφ' : IsChartTestFunction U (fun x => φ (seam a x)) := isChartTestFunction_comp_seam a hφ
  have hderiv : ∀ x, fderiv ℝ (fun y => φ (seam a y)) x (planeDir d) =
      -(fderiv ℝ φ (seam a x) (planeDir d)) := by
    intro x
    have h1 : HasFDerivAt (seam a) (-ContinuousLinearMap.id ℝ PlaneCoord) x := by
      have : seam a = fun y => !₂[twist a, 6 * length a] - y := funext (seam_eq_sub a)
      rw [this]
      simpa [zero_sub] using (hasFDerivAt_const (c := !₂[twist a, 6 * length a]) (x := x)).sub
        (hasFDerivAt_id (𝕜 := ℝ) x)
    have h2 : HasFDerivAt φ (fderiv ℝ φ (seam a x)) (seam a x) :=
      ((hφ.1 1).differentiable le_rfl (seam a x)).hasFDerivAt
    have hcomp := h2.comp x h1
    change (fderiv ℝ (φ ∘ seam a) x) (planeDir d) = _
    rw [hcomp.fderiv]
    simp
  have hkey := h.2.2 (fun y => φ (seam a y)) hφ'
  have he_mp : MeasurePreserving e (volume.restrict U) (volume.restrict U) := hmpU
  have hstep1 : ∫ x in U, f (seam a x) * (fderiv ℝ φ x) (planeDir d) =
      ∫ y in U, f y * (fderiv ℝ φ (seam a y)) (planeDir d) := by
    have := he_mp.integral_comp' (g := fun y => f y * (fderiv ℝ φ (seam a y)) (planeDir d))
    simpa [e, seam_involutive] using this
  have hstep2 : ∫ x in U, -(g (seam a x)) * φ x =
      -(∫ y in U, g y * φ (seam a y)) := by
    have hswap : ∫ x in U, g (seam a x) * φ x = ∫ y in U, g y * φ (seam a y) := by
      have := he_mp.integral_comp' (g := fun y => g y * φ (seam a y))
      simpa [e, seam_involutive] using this
    have hneg : (fun x => -(g (seam a x)) * φ x) = fun x => -(g (seam a x) * φ x) := by
      ext x; ring
    rw [hneg, integral_neg, hswap]
  have hstep3 : ∫ y in U, f y * fderiv ℝ (fun z => φ (seam a z)) y (planeDir d) =
      -(∫ y in U, f y * (fderiv ℝ φ (seam a y)) (planeDir d)) := by
    have : (fun y => f y * fderiv ℝ (fun z => φ (seam a z)) y (planeDir d)) =
        fun y => -(f y * (fderiv ℝ φ (seam a y)) (planeDir d)) := by
      ext y; rw [hderiv y]; ring
    rw [this, integral_neg]
  rw [hstep1, hstep2]
  linarith

theorem hasCovJet_comp_seam {ι : Type*} [Fintype ι] (a : ℂ) {k : ℕ}
    {f : PlaneCoord → ι → ℝ} {G : List (Fin 2) → PlaneCoord → ι → ℝ}
    (hG : HasCovJet (PieceKind.bubbleNeck (length a)).region.strip 0 k f G) :
    HasCovJet (PieceKind.bubbleNeck (length a)).region.strip 0 k (fun x => f (seam a x))
      (fun w x => (-1 : ℝ) ^ w.length • G w (seam a x)) := by
  set U := (PieceKind.bubbleNeck (length a)).region.strip
  have hU : IsOpen U := (PieceKind.bubbleNeck (length a)).region.isOpen_strip
  have hmp := measurePreserving_seam a
  have hseam_inv : seam a ⁻¹' U = U := by
    ext x; simp only [mem_preimage]
    have hU_eq : seam a '' U = U := seam_image_strip a
    constructor
    · intro hx; rw [← hU_eq]; exact ⟨seam a x, hx, seam_involutive a x⟩
    · intro hx; rw [← hU_eq]; exact ⟨x, hx, rfl⟩
  have hmpU : MeasurePreserving (seam a) (volume.restrict U) (volume.restrict U) := by
    have := hmp.restrict_preimage hU.measurableSet
    rwa [hseam_inv] at this
  intro w hw
  induction w with
  | nil =>
    have h0 := hG [] hw
    have hcomp := hmpU.quasiMeasurePreserving.ae_eq_comp h0
    filter_upwards [hcomp] with x hx
    simpa using hx
  | cons d w ih =>
    refine ⟨fun x => (-1 : ℝ) ^ w.length • G w (seam a x), ih (Nat.le_of_succ_le hw), ?_⟩
    rw [chartWeakCovDeriv_zero_iff]
    intro i
    rcases hG (d :: w) hw with ⟨m, hm, hd⟩
    have heq : G w =ᵐ[volume.restrict U] m :=
      chartWeakCovWord_zero_ae_unique hU w EventuallyEq.rfl (hG w (Nat.le_of_succ_le hw)) hm
    have heqi : (fun x => G w x i) =ᵐ[volume.restrict U] (fun x => m x i) :=
      heq.mono fun x hx => congrFun hx i
    have h1 : chartWeakDeriv U (planeDir d) (fun x => G w x i) (fun x => G (d :: w) x i) :=
      chartWeakDeriv_congr heqi.symm EventuallyEq.rfl
        ((chartWeakCovDeriv_zero_iff d m _).mp hd i)
    have h2 := chartWeakDeriv_comp_seam a d h1
    have h3 := chartWeakDeriv_const_mul ((-1 : ℝ) ^ w.length) h2
    have hpow : ∀ x, (-1 : ℝ) ^ w.length * -(G (d :: w) (seam a x) i) =
        ((-1 : ℝ) ^ (d :: w).length • G (d :: w) (seam a x)) i := by
      intro x; simp [pow_succ]
    simpa [hpow] using h3

/-! ### Smooth matrix multiplication on `HasCovJet` -/

/-- Leibniz jet for a matrix-valued multiplier `M : PlaneCoord → ι → ι → ℝ` acting on `f`. -/
def matrixJet {ι : Type*} [Fintype ι] (M : PlaneCoord → ι → ι → ℝ)
    (G : List (Fin 2) → PlaneCoord → ι → ℝ) (w : List (Fin 2)) (x : PlaneCoord) (r : ι) : ℝ :=
  ∑ c : ι, ((wordSplits w).map (fun p => dirDerivWord p.1 (fun y => M y r c) x * G p.2 x c)).sum

private theorem chartWeakDeriv_matrix_col {ι : Type*} {U : Set PlaneCoord} (hU : IsOpen U)
    {k : ℕ} {M : PlaneCoord → ι → ι → ℝ}
    (hM : ∀ r c, ContDiffOn ℝ ∞ (fun x => M x r c) U)
    {G : List (Fin 2) → PlaneCoord → ι → ℝ}
    (hstep : ∀ (d : Fin 2) (w : List (Fin 2)), (d :: w).length ≤ k →
      chartWeakDerivVec U (planeDir d) (G w) (G (d :: w)))
    (d : Fin 2) (w : List (Fin 2)) (hw : (d :: w).length ≤ k) (r c : ι) :
    chartWeakDeriv U (planeDir d)
      (fun x => ((wordSplits w).map (fun p => dirDerivWord p.1 (fun y => M y r c) x * G p.2 x c)).sum)
      (fun x => ((wordSplits (d :: w)).map (fun p => dirDerivWord p.1 (fun y => M y r c) x * G p.2 x c)).sum) := by
  have hsum := chartWeakDeriv_list_sum hU (wordSplits w)
    (fun p x => dirDerivWord p.1 (fun y => M y r c) x * G p.2 x c)
    (fun p x => dirDerivWord (d :: p.1) (fun y => M y r c) x * G p.2 x c +
      dirDerivWord p.1 (fun y => M y r c) x * G (d :: p.2) x c)
    (fun p hp => by
      have hlen : p.2.length + 1 ≤ k := by
        have := wordSplits_length_sum w p hp
        simp only [List.length_cons] at hw
        omega
      exact chartWeakDeriv_mul_smooth hU (contDiffOn_dirDerivWord hU (hM r c) p.1) d
        (hstep d p.2 (by simpa [List.length_cons] using hlen) c))
  have heq : (fun x => ((wordSplits (d :: w)).map
      (fun p => dirDerivWord p.1 (fun y => M y r c) x * G p.2 x c)).sum) =
      (fun x => ((wordSplits w).map (fun p =>
        dirDerivWord (d :: p.1) (fun y => M y r c) x * G p.2 x c +
        dirDerivWord p.1 (fun y => M y r c) x * G (d :: p.2) x c)).sum) := by
    ext x
    exact wordSplits_cons_map_sum d w (fun p => dirDerivWord p.1 (fun y => M y r c) x * G p.2 x c)
  exact chartWeakDeriv_congr EventuallyEq.rfl (EventuallyEq.of_eq heq.symm) hsum

set_option maxHeartbeats 800000 in
theorem hasCovJet_matrix_smooth {ι : Type*} [Fintype ι] {U : Set PlaneCoord} (hU : IsOpen U)
    {k : ℕ} {M : PlaneCoord → ι → ι → ℝ}
    (hM : ∀ r c, ContDiffOn ℝ ∞ (fun x => M x r c) U)
    {f : PlaneCoord → ι → ℝ} {G : List (Fin 2) → PlaneCoord → ι → ℝ}
    (hG : HasCovJet U 0 k f G) :
    HasCovJet U 0 k (fun x r => ∑ c : ι, M x r c * f x c) (matrixJet M G) := by
  have hstep : ∀ (d : Fin 2) (w : List (Fin 2)), (d :: w).length ≤ k →
      chartWeakDerivVec U (planeDir d) (G w) (G (d :: w)) := by
    intro d w hlen
    have h1 := hG w (Nat.le_of_succ_le hlen)
    rcases hG (d :: w) hlen with ⟨h', hw', hd'⟩
    have hh : G w =ᵐ[volume.restrict U] h' :=
      chartWeakCovWord_zero_ae_unique hU w EventuallyEq.rfl h1 hw'
    intro i
    have hhi : (fun x => G w x i) =ᵐ[volume.restrict U] (fun x => h' x i) :=
      hh.mono fun x hx => congrFun hx i
    exact chartWeakDeriv_congr hhi.symm EventuallyEq.rfl
      ((chartWeakCovDeriv_zero_iff d h' _).mp hd' i)
  intro w hw
  induction w with
  | nil =>
    filter_upwards [hG [] (Nat.zero_le k)] with x hx
    ext r
    simp [matrixJet, wordSplits, dirDerivWord, hx]
  | cons d w ih =>
    refine ⟨matrixJet M G w, ih (Nat.le_of_succ_le hw), ?_⟩
    rw [chartWeakCovDeriv_zero_iff]
    intro r
    refine chartWeakDeriv_congr (EventuallyEq.of_eq (by ext x; unfold matrixJet; rfl))
      (EventuallyEq.of_eq (by ext x; unfold matrixJet; rfl))
      (chartWeakDeriv_finset_sum hU (Finset.univ : Finset ι) _ _
        (fun c _ => chartWeakDeriv_matrix_col hU hM hstep d w hw r c))

/-! ### Periodicity and `L²` integral bounds on a bubble neck period -/

theorem volume_coord0_eq_zero (c : ℝ) : volume {x : PlaneCoord | x 0 = c} = 0 := by
  let e : PlaneCoord ≃ᵐ (ℝ × ℝ) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.toMeasurableEquiv.trans
      (MeasurableEquiv.finTwoArrow)
  have hemp : MeasurePreserving e volume (volume.prod volume) :=
    (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp
      (EuclideanSpace.volume_preserving_measurableEquiv (Fin 2))
  have hpre : e ⁻¹' (({c} : Set ℝ) ×ˢ Set.univ) = {x : PlaneCoord | x 0 = c} := by
    ext x; simp [e, eq_comm]
  rw [← hpre, hemp.measure_preimage ((measurableSet_singleton c).prod MeasurableSet.univ).nullMeasurableSet,
    Measure.prod_prod, Real.volume_singleton, zero_mul]

theorem ae_periodic_int_strip {r : CylinderRegion} {f : PlaneCoord → ℝ}
    (hper : ∀ᵐ y ∂(volume.restrict r.strip), f (y + planeDir 0) = f y) (m : ℤ) :
    ∀ᵐ y ∂(volume.restrict r.strip), f (y + (m : ℝ) • planeDir 0) = f y := by
  have hshift : ∀ (c : ℝ), MeasurePreserving (fun y : PlaneCoord => y + c • planeDir 0)
      (volume.restrict r.strip) (volume.restrict r.strip) := by
    intro c
    have hpre : (fun y : PlaneCoord => y + c • planeDir 0) ⁻¹' r.strip = r.strip := by
      ext y
      have h1 : (y + c • planeDir 0) 1 = y 1 := by simp [planeDir, EuclideanSpace.single_apply]
      cases r <;> simp only [CylinderRegion.strip, mem_preimage, mem_setOf_eq, h1]
    have h := (measurePreserving_add_right volume (c • planeDir 0)).restrict_preimage
      r.isOpen_strip.measurableSet
    rwa [hpre] at h
  have hnat : ∀ n : ℕ, ∀ᵐ y ∂(volume.restrict r.strip), f (y + (n : ℝ) • planeDir 0) = f y := by
    intro n
    induction n with
    | zero => exact Filter.Eventually.of_forall fun y => by simp
    | succ n ih =>
      have h1 := (hshift (n : ℝ)).quasiMeasurePreserving.ae_eq_comp hper
      filter_upwards [ih, h1] with y hy1 hy2
      simp only [Function.comp_apply] at hy2
      have hadd : y + ((n + 1 : ℕ) : ℝ) • planeDir 0 = (y + (n : ℝ) • planeDir 0) + planeDir 0 := by
        push_cast; rw [add_smul, one_smul, add_assoc]
      rw [hadd, hy2, hy1]
  cases m with
  | ofNat n => simpa using hnat n
  | negSucc n =>
    have h1 := (hshift (-((n + 1 : ℕ) : ℝ))).quasiMeasurePreserving.ae_eq_comp (hnat (n + 1))
    filter_upwards [h1] with y hy
    simp only [Function.comp_apply] at hy
    have hcancel : y + (-((n + 1 : ℕ) : ℝ)) • planeDir 0 + ((n + 1 : ℕ) : ℝ) • planeDir 0 = y := by
      rw [add_assoc, ← add_smul, neg_add_cancel, zero_smul, add_zero]
    rw [hcancel] at hy
    simpa [Int.cast_negSucc] using hy.symm

set_option maxHeartbeats 400000 in
theorem integrableOn_comp_seam_of_periodic {a : ℂ} (hS : 0 < length a) {g : PlaneCoord → ℝ}
    (hper : ∀ᵐ y ∂(volume.restrict (PieceKind.bubbleNeck (length a)).region.strip),
      g (y + planeDir 0) = g y)
    (hint : IntegrableOn g (PieceKind.bubbleNeck (length a)).region.period volume) :
    IntegrableOn (fun y => g (seam a y)) (PieceKind.bubbleNeck (length a)).region.period volume ∧
    (∫ y in (PieceKind.bubbleNeck (length a)).region.period, g (seam a y)) =
      ∫ y in (PieceKind.bubbleNeck (length a)).region.period, g y := by
  set S := length a
  set θ := twist a
  set P := (PieceKind.bubbleNeck S).region.period
  set U := (PieceKind.bubbleNeck S).region.strip
  have hP_meas : MeasurableSet P := by
    change MeasurableSet {x : PlaneCoord | 0 ≤ x 0 ∧ x 0 < 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 6 * S}
    exact ((isClosed_le continuous_const (ContinuousLinearMap.continuous (EuclideanSpace.proj 0))).measurableSet).inter
      (((isOpen_lt (ContinuousLinearMap.continuous (EuclideanSpace.proj 0)) continuous_const).measurableSet).inter
        (((isClosed_le continuous_const (ContinuousLinearMap.continuous (EuclideanSpace.proj 1))).measurableSet).inter
          (isClosed_le (ContinuousLinearMap.continuous (EuclideanSpace.proj 1)) continuous_const).measurableSet))
  let m : ℤ := ⌊θ⌋
  have hm_le : (m : ℝ) ≤ θ := Int.floor_le θ
  have hm_lt : θ < (m : ℝ) + 1 := Int.lt_floor_add_one θ
  set c : ℝ := θ - m with hc_def
  have hc0 : 0 ≤ c := by rw [hc_def]; linarith
  have hc1 : c < 1 := by rw [hc_def]; linarith
  let P₁ : Set PlaneCoord := {y ∈ P | y 0 < c}
  let P₂ : Set PlaneCoord := {y ∈ P | c ≤ y 0}
  have hP₁_meas : MeasurableSet P₁ :=
    hP_meas.inter (isOpen_lt (ContinuousLinearMap.continuous (EuclideanSpace.proj 0)) continuous_const).measurableSet
  have hP₂_meas : MeasurableSet P₂ :=
    hP_meas.inter (isClosed_le continuous_const (ContinuousLinearMap.continuous (EuclideanSpace.proj 0))).measurableSet
  have hP_union : P = P₁ ∪ P₂ := by
    ext y; simp only [P₁, P₂, mem_union, mem_setOf_eq]
    constructor
    · intro hy; rcases lt_or_ge (y 0) c with h | h <;> [exact Or.inl ⟨hy, h⟩; exact Or.inr ⟨hy, h⟩]
    · rintro (⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy
  have hP_disj : Disjoint P₁ P₂ := Set.disjoint_left.mpr fun y h1 h2 => not_lt_of_ge h2.2 h1.2
  let Q₁ : Set PlaneCoord := {y ∈ P | y 0 ≤ c}
  let Q₂ : Set PlaneCoord := {y ∈ P | c < y 0}
  have hQ₁_meas : MeasurableSet Q₁ :=
    hP_meas.inter (isClosed_le (ContinuousLinearMap.continuous (EuclideanSpace.proj 0)) continuous_const).measurableSet
  have hQ₂_meas : MeasurableSet Q₂ :=
    hP_meas.inter (isOpen_lt continuous_const (ContinuousLinearMap.continuous (EuclideanSpace.proj 0))).measurableSet
  have hQ_union : P = Q₁ ∪ Q₂ := by
    ext y; simp only [Q₁, Q₂, mem_union, mem_setOf_eq]
    constructor
    · intro hy; rcases le_or_gt (y 0) c with h | h <;> [exact Or.inl ⟨hy, h⟩; exact Or.inr ⟨hy, h⟩]
    · rintro (⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy
  have hQ_disj : Disjoint Q₁ Q₂ := Set.disjoint_left.mpr fun y h1 h2 => not_lt_of_ge h1.2 h2.2
  let T₁ : PlaneCoord → PlaneCoord := fun y => seam a y + ((-m : ℤ) : ℝ) • planeDir 0
  let T₂ : PlaneCoord → PlaneCoord := fun y => seam a y + ((1 - m : ℤ) : ℝ) • planeDir 0
  have hT₁_mp : MeasurePreserving T₁ volume volume :=
    (measurePreserving_add_right volume (((-m : ℤ) : ℝ) • planeDir 0)).comp (measurePreserving_seam a)
  have hT₂_mp : MeasurePreserving T₂ volume volume :=
    (measurePreserving_add_right volume (((1 - m : ℤ) : ℝ) • planeDir 0)).comp (measurePreserving_seam a)
  have hT₁_inv : ∀ y, T₁ (T₁ y) = y := by
    intro y; ext i; fin_cases i
    · simp [T₁, seam_apply_zero, planeDir_zero_apply]; ring
    · simp [T₁, seam_apply_one, planeDir_zero_apply]
  have hT₂_inv : ∀ y, T₂ (T₂ y) = y := by
    intro y; ext i; fin_cases i
    · simp [T₂, seam_apply_zero, planeDir_zero_apply]; ring
    · simp [T₂, seam_apply_one, planeDir_zero_apply]
  have hT₁_0 : ∀ y, T₁ y 0 = c - y 0 := fun y => by
    simp only [T₁, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, seam_apply_zero,
      planeDir_zero_apply, ↓reduceIte, mul_one, Int.cast_neg, hc_def, θ]; ring
  have hT₁_1 : ∀ y, T₁ y 1 = 6 * S - y 1 := fun y => by
    simp [T₁, seam_apply_one, planeDir_zero_apply, S]
  have hT₂_0 : ∀ y, T₂ y 0 = 1 + c - y 0 := fun y => by
    simp only [T₂, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, seam_apply_zero,
      planeDir_zero_apply, ↓reduceIte, mul_one, Int.cast_sub, Int.cast_one, hc_def, θ]; ring
  have hT₂_1 : ∀ y, T₂ y 1 = 6 * S - y 1 := fun y => by
    simp [T₂, seam_apply_one, planeDir_zero_apply, S]
  have hT₁_pre : T₁ ⁻¹' P₁ =ᵐ[volume] Q₁ := by
    have hdiff1 : volume ((T₁ ⁻¹' P₁) \ Q₁) = 0 := by
      refine measure_mono_null ?_ (volume_coord0_eq_zero 0)
      intro y ⟨h1, h2⟩
      simp only [mem_preimage, P₁, Q₁, P, PieceKind.region, CylinderRegion.period, mem_setOf_eq,
        hT₁_0, hT₁_1] at h1 h2
      exfalso; apply h2
      exact ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, by linarith⟩
    have hdiff2 : volume (Q₁ \ (T₁ ⁻¹' P₁)) = 0 := by
      refine measure_mono_null ?_ (volume_coord0_eq_zero 0)
      intro y ⟨h1, h2⟩
      simp only [mem_preimage, P₁, Q₁, P, PieceKind.region, CylinderRegion.period, mem_setOf_eq,
        hT₁_0, hT₁_1] at h1 h2
      by_contra hne
      apply h2
      have hpos : 0 < y 0 := lt_of_le_of_ne h1.1.1 (Ne.symm hne)
      exact ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, by linarith⟩
    exact ae_eq_set.mpr ⟨hdiff1, hdiff2⟩
  have hT₂_pre : T₂ ⁻¹' P₂ =ᵐ[volume] Q₂ := by
    have hdiff1 : volume ((T₂ ⁻¹' P₂) \ Q₂) = 0 := by
      refine measure_mono_null ?_ (volume_coord0_eq_zero 1)
      intro y ⟨h1, h2⟩
      simp only [mem_preimage, P₂, Q₂, P, PieceKind.region, CylinderRegion.period, mem_setOf_eq,
        hT₂_0, hT₂_1] at h1 h2
      by_contra hne
      apply h2
      have hle : y 0 ≤ 1 := by linarith
      exact ⟨⟨by linarith, lt_of_le_of_ne hle hne, by linarith, by linarith⟩, by linarith⟩
    have hdiff2 : volume (Q₂ \ (T₂ ⁻¹' P₂)) = 0 := by
      refine measure_mono_null ?_ (volume_coord0_eq_zero c)
      intro y ⟨h1, h2⟩
      simp only [mem_preimage, P₂, Q₂, P, PieceKind.region, CylinderRegion.period, mem_setOf_eq,
        hT₂_0, hT₂_1] at h1 h2
      exfalso; apply h2
      exact ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, by linarith⟩
    exact ae_eq_set.mpr ⟨hdiff1, hdiff2⟩
  have hseam_inv : seam a ⁻¹' U = U := by
    ext x; simp only [mem_preimage]
    have hU_eq : seam a '' U = U := seam_image_strip a
    constructor
    · intro hx; rw [← hU_eq]; exact ⟨seam a x, hx, seam_involutive a x⟩
    · intro hx; rw [← hU_eq]; exact ⟨x, hx, rfl⟩
  have hmpU : MeasurePreserving (seam a) (volume.restrict U) (volume.restrict U) := by
    have := (measurePreserving_seam a).restrict_preimage (PieceKind.bubbleNeck S).region.isOpen_strip.measurableSet
    rwa [hseam_inv] at this
  have hper1 : (fun y => g (seam a y)) =ᵐ[volume.restrict Q₁] (fun y => g (T₁ y)) := by
    have h1 : ∀ᵐ y ∂(volume.restrict U), g (y + ((-m : ℤ) : ℝ) • planeDir 0) = g y :=
      ae_periodic_int_strip hper (-m)
    have h2 : ∀ᵐ y ∂(volume.restrict U), g (T₁ y) = g (seam a y) := by
      have hc := hmpU.quasiMeasurePreserving.ae_eq_comp h1
      filter_upwards [hc] with y hy
      exact hy
    have h3 : ∀ᵐ y ∂(volume.restrict P), g (T₁ y) = g (seam a y) :=
      ae_restrict_period_of_ae_restrict_strip h2
    exact (ae_restrict_of_ae_restrict_of_subset (s := Q₁) (fun y hy => hy.1) h3).mono fun _ h => h.symm
  have hper2 : (fun y => g (seam a y)) =ᵐ[volume.restrict Q₂] (fun y => g (T₂ y)) := by
    have h1 : ∀ᵐ y ∂(volume.restrict U), g (y + ((1 - m : ℤ) : ℝ) • planeDir 0) = g y :=
      ae_periodic_int_strip hper (1 - m)
    have h2 : ∀ᵐ y ∂(volume.restrict U), g (T₂ y) = g (seam a y) := by
      have hc := hmpU.quasiMeasurePreserving.ae_eq_comp h1
      filter_upwards [hc] with y hy
      exact hy
    have h3 : ∀ᵐ y ∂(volume.restrict P), g (T₂ y) = g (seam a y) :=
      ae_restrict_period_of_ae_restrict_strip h2
    exact (ae_restrict_of_ae_restrict_of_subset (s := Q₂) (fun y hy => hy.1) h3).mono fun _ h => h.symm
  let e₁ : PlaneCoord ≃ᵐ PlaneCoord :=
    { toFun := T₁, invFun := T₁, left_inv := hT₁_inv, right_inv := hT₁_inv,
      measurable_toFun := hT₁_mp.measurable, measurable_invFun := hT₁_mp.measurable }
  let e₂ : PlaneCoord ≃ᵐ PlaneCoord :=
    { toFun := T₂, invFun := T₂, left_inv := hT₂_inv, right_inv := hT₂_inv,
      measurable_toFun := hT₂_mp.measurable, measurable_invFun := hT₂_mp.measurable }
  have hint_P₁ : IntegrableOn g P₁ volume := hint.mono_set (fun y hy => hy.1)
  have hint_P₂ : IntegrableOn g P₂ volume := hint.mono_set (fun y hy => hy.1)
  have hint_T₁ : IntegrableOn (fun y => g (T₁ y)) (T₁ ⁻¹' P₁) volume :=
    ((hT₁_mp.restrict_preimage hP₁_meas).integrable_comp_emb e₁.measurableEmbedding).mpr hint_P₁
  have hint_T₂ : IntegrableOn (fun y => g (T₂ y)) (T₂ ⁻¹' P₂) volume :=
    ((hT₂_mp.restrict_preimage hP₂_meas).integrable_comp_emb e₂.measurableEmbedding).mpr hint_P₂
  have hint_Q₁ : IntegrableOn (fun y => g (seam a y)) Q₁ volume := by
    have h1 : IntegrableOn (fun y => g (T₁ y)) Q₁ volume :=
      hint_T₁.congr_set_ae hT₁_pre.symm
    exact h1.congr hper1.symm
  have hint_Q₂ : IntegrableOn (fun y => g (seam a y)) Q₂ volume := by
    have h1 : IntegrableOn (fun y => g (T₂ y)) Q₂ volume :=
      hint_T₂.congr_set_ae hT₂_pre.symm
    exact h1.congr hper2.symm
  have hint_Q : IntegrableOn (fun y => g (seam a y)) P volume := by
    rw [hQ_union]; exact hint_Q₁.union hint_Q₂
  have heq1 : ∫ y in Q₁, g (seam a y) = ∫ y in P₁, g y := by
    rw [integral_congr_ae hper1, ← setIntegral_congr_set hT₁_pre]
    have hmp1 : MeasurePreserving e₁ (volume.restrict (T₁ ⁻¹' P₁)) (volume.restrict P₁) :=
      hT₁_mp.restrict_preimage hP₁_meas
    exact hmp1.integral_comp' (g := g)
  have heq2 : ∫ y in Q₂, g (seam a y) = ∫ y in P₂, g y := by
    rw [integral_congr_ae hper2, ← setIntegral_congr_set hT₂_pre]
    have hmp2 : MeasurePreserving e₂ (volume.restrict (T₂ ⁻¹' P₂)) (volume.restrict P₂) :=
      hT₂_mp.restrict_preimage hP₂_meas
    exact hmp2.integral_comp' (g := g)
  refine ⟨hint_Q, ?_⟩
  calc ∫ y in P, g (seam a y)
      = (∫ y in Q₁, g (seam a y)) + ∫ y in Q₂, g (seam a y) := by
          rw [hQ_union, setIntegral_union hQ_disj hQ₂_meas hint_Q₁ hint_Q₂]
    _ = (∫ y in P₁, g y) + ∫ y in P₂, g y := by rw [heq1, heq2]
    _ = ∫ y in P, g y := by
          rw [hP_union, setIntegral_union hP_disj hP₂_meas hint_P₁ hint_P₂]

/-! ### Quantitative `L²` bound on a bubble neck for smooth matrix combinations -/

theorem sum_sq_le_card_mul_sum_sq {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  have h := sq_sum_le_card_mul_sum_sq (s := s) (f := f)
  simpa using h

theorem list_sum_sq_le {α : Type*} (l : List α) (f : α → ℝ) :
    ((l.map f).sum) ^ 2 ≤ (l.length : ℝ) * ((l.map (fun x => (f x) ^ 2)).sum) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have hcross : ∀ u : List α,
        2 * f a * (u.map f).sum ≤ (u.length : ℝ) * (f a) ^ 2 + (u.map (fun x => (f x) ^ 2)).sum := by
      intro u
      induction u with
      | nil => simp
      | cons b ts iht =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        nlinarith [sq_nonneg (f a - f b)]
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    nlinarith [hcross t]

theorem compact_bound_dirDerivWord {U : Set PlaneCoord} (hU : IsOpen U) {K : Set PlaneCoord}
    (hK : IsCompact K) (hKU : K ⊆ U) {a : PlaneCoord → ℝ} (ha : ContDiffOn ℝ ∞ a U)
    (w : List (Fin 2)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ K, |dirDerivWord w a x| ≤ B := by
  have hcont : ContinuousOn (fun x => |dirDerivWord w a x|) K :=
    ((contDiffOn_dirDerivWord hU ha w).continuousOn.mono hKU).abs
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, le_rfl, fun x hx => False.elim hx⟩
  · obtain ⟨x₀, _, hx₀⟩ := hK.exists_isMaxOn hne hcont
    exact ⟨|dirDerivWord w a x₀|, abs_nonneg _, fun x hx => hx₀ hx⟩

theorem hasPieceNormSq_bubbleEnd_L2_bound {ι : Type*} [Fintype ι] {k : ℕ} (hk : 1 ≤ k) {δ S : ℝ}
    (hδ : 0 ≤ δ) (hS : 0 < S) {c₀ : ι → ℝ} {f : PlaneCoord → ι → ℝ} {G : List (Fin 2) → PlaneCoord → ι → ℝ}
    {s : ℝ}
    (hG : HasCovJet PieceKind.bubbleEnd.region.strip 0 k f G)
    (hW : HasWeightedNormSq (volume.restrict PieceKind.bubbleEnd.region.period) k δ
      PieceKind.bubbleEnd.region.distance (frameNormSq c₀) (pieceJets c₀ f G) s) :
    0 ≤ s ∧ frameNormSq c₀ ≤ s ∧
    (∀ w : List (Fin 2), w.length ≤ k → ∀ i : ι,
      IntegrableOn (fun y => (G w y i) ^ 2) (PieceKind.bubbleNeck S).region.period volume ∧
      (∫ y in (PieceKind.bubbleNeck S).region.period, (G w y i) ^ 2) ≤ (2 + 12 * S) * s) := by
  set P₀ := PieceKind.bubbleEnd.region.period
  set P := (PieceKind.bubbleNeck S).region.period
  have hP_sub : P ⊆ P₀ := by
    intro y hy
    simp only [P, P₀, PieceKind.region, CylinderRegion.period, mem_setOf_eq] at hy ⊢
    exact ⟨hy.1, hy.2.1, hy.2.2.1⟩
  have hP_meas : MeasurableSet P := by
    change MeasurableSet {x : PlaneCoord | 0 ≤ x 0 ∧ x 0 < 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 6 * S}
    exact ((isClosed_le continuous_const (ContinuousLinearMap.continuous (EuclideanSpace.proj 0))).measurableSet).inter
      (((isOpen_lt (ContinuousLinearMap.continuous (EuclideanSpace.proj 0)) continuous_const).measurableSet).inter
        (((isClosed_le continuous_const (ContinuousLinearMap.continuous (EuclideanSpace.proj 1))).measurableSet).inter
          (isClosed_le (ContinuousLinearMap.continuous (EuclideanSpace.proj 1)) continuous_const).measurableSet))
  have hvolP : (volume P).toReal = 6 * S := by
    let e : PlaneCoord ≃ᵐ (ℝ × ℝ) :=
      (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.toMeasurableEquiv.trans
        (MeasurableEquiv.finTwoArrow)
    have hemp : MeasurePreserving e volume (volume.prod volume) := by
      have h1 := EuclideanSpace.volume_preserving_measurableEquiv (Fin 2)
      have h2 := MeasureTheory.volume_preserving_finTwoArrow ℝ
      exact h2.comp h1
    have hpre : e ⁻¹' (Set.Ico (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (6 * S)) = P := by
      ext y; simp [e, P, PieceKind.region, CylinderRegion.period, Set.Ico, Set.Icc]; tauto
    have hvol : volume P = (volume.prod volume) (Set.Ico (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (6 * S)) := by
      rw [← hpre, hemp.measure_preimage (measurableSet_Ico.prod measurableSet_Icc).nullMeasurableSet]
    rw [hvol, Measure.prod_prod, Real.volume_Ico, Real.volume_Icc]
    simp [ENNReal.toReal_mul, sub_zero, ENNReal.toReal_ofReal (show 0 ≤ 6 * S by linarith)]
  have hfin : IntegrableOn (fun y => (∑ l ∈ Finset.range (k + 1), (pieceJets c₀ f G y l) ^ 2) *
      Real.exp (2 * δ * PieceKind.bubbleEnd.region.distance y)) P₀ volume := hW.1
  have hint_nonneg : 0 ≤ weightedIntegral (volume.restrict P₀) k δ
      PieceKind.bubbleEnd.region.distance (pieceJets c₀ f G) := by
    refine integral_nonneg fun y => mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Real.exp_pos _).le
  have hc₀_le : frameNormSq c₀ ≤ s := by linarith [hW.2]
  have hs_nonneg : 0 ≤ s := le_trans (frameNormSq_nonneg c₀) hc₀_le
  -- Bound the integral over `P` by `s`
  have hfinP : IntegrableOn (fun y => (∑ l ∈ Finset.range (k + 1), (pieceJets c₀ f G y l) ^ 2) *
      Real.exp (2 * δ * PieceKind.bubbleEnd.region.distance y)) P volume := hfin.mono_set hP_sub
  have hintP_le : (∫ y in P, (∑ l ∈ Finset.range (k + 1), (pieceJets c₀ f G y l) ^ 2) *
      Real.exp (2 * δ * PieceKind.bubbleEnd.region.distance y)) ≤ s := by
    have hle1 : (∫ y in P, (∑ l ∈ Finset.range (k + 1), (pieceJets c₀ f G y l) ^ 2) *
        Real.exp (2 * δ * PieceKind.bubbleEnd.region.distance y)) ≤
        ∫ y in P₀, (∑ l ∈ Finset.range (k + 1), (pieceJets c₀ f G y l) ^ 2) *
          Real.exp (2 * δ * PieceKind.bubbleEnd.region.distance y) :=
      setIntegral_mono_set hfin (Filter.Eventually.of_forall fun y =>
        mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Real.exp_pos _).le)
        (Filter.Eventually.of_forall hP_sub)
    have hW2 : frameNormSq c₀ + ∫ y in P₀, (∑ l ∈ Finset.range (k + 1), (pieceJets c₀ f G y l) ^ 2) *
        Real.exp (2 * δ * PieceKind.bubbleEnd.region.distance y) = s := hW.2.symm
    linarith [hW2, frameNormSq_nonneg c₀]
  -- `G w` is AEStronglyMeasurable on `P` because `G w` is locally integrable on `bubbleEnd.strip`
  have hG_meas : ∀ w : List (Fin 2), w.length ≤ k → ∀ i : ι,
      AEStronglyMeasurable (fun y => (G w y i) ^ 2) (volume.restrict P) := by
    intro w hw i
    have hloc : LocallyIntegrableOn (fun y => G w y i) PieceKind.bubbleEnd.region.strip volume := by
      cases w with
      | nil =>
        rcases hG [0] hk with ⟨m, hm, hd⟩
        have heq : G [] =ᵐ[volume.restrict PieceKind.bubbleEnd.region.strip] m :=
          chartWeakCovWord_zero_ae_unique PieceKind.bubbleEnd.region.isOpen_strip []
            EventuallyEq.rfl (hG [] (Nat.zero_le k)) hm
        have hdi := (chartWeakCovDeriv_zero_iff 0 m _).mp hd i
        have heqi : (fun x => G [] x i) =ᵐ[volume.restrict PieceKind.bubbleEnd.region.strip] (fun x => m x i) :=
          heq.mono fun x hx => congrFun hx i
        exact locallyIntegrableOn_congr_ae hdi.1 heqi.symm
      | cons d w' =>
        rcases hG (d :: w') hw with ⟨m, _, hd⟩
        exact ((chartWeakCovDeriv_zero_iff d m _).mp hd i).2.1
    have hsm : AEStronglyMeasurable (fun y => G w y i) (volume.restrict P) := by
      have h1 : AEStronglyMeasurable (fun y => G w y i)
          (volume.restrict PieceKind.bubbleEnd.region.strip) := hloc.aestronglyMeasurable
      have h2 : AEStronglyMeasurable (fun y => G w y i) (volume.restrict (P ∩ PieceKind.bubbleEnd.region.strip)) :=
        h1.mono_measure (Measure.restrict_mono Set.inter_subset_right le_rfl)
      have hP_eq : volume.restrict P = volume.restrict (P ∩ PieceKind.bubbleEnd.region.strip) := by
        have hdiff : volume (P \ (P ∩ PieceKind.bubbleEnd.region.strip)) = 0 := by
          refine measure_mono_null ?_ (volume_coord1_eq_zero 0)
          intro y ⟨hy1, hy2⟩
          simp only [P, PieceKind.region, CylinderRegion.period, CylinderRegion.strip, mem_inter_iff,
            mem_setOf_eq, not_and, not_lt] at hy1 hy2
          exact le_antisymm (hy2 hy1) hy1.2.2.1
        exact Measure.restrict_congr_set (ae_eq_set.mpr ⟨hdiff, by simp [Set.diff_eq_empty.mpr Set.inter_subset_left]⟩)
      rwa [hP_eq]
    exact hsm.pow 2
  refine ⟨hs_nonneg, hc₀_le, fun w hw i => ?_⟩
  cases w with
  | nil =>
    -- `G [] =ᵐ f` on `P`, and `(f y i)^2 ≤ 2 * (f y i - c₀ i)^2 + 2 * (c₀ i)^2`
    have hae0 : G [] =ᵐ[volume.restrict P] f := by
      have h1 := (hG [] hw).symm
      have h2 : G [] =ᵐ[volume.restrict (P ∩ PieceKind.bubbleEnd.region.strip)] f :=
        ae_restrict_of_ae_restrict_of_subset Set.inter_subset_right h1
      have hP_eq : volume.restrict P = volume.restrict (P ∩ PieceKind.bubbleEnd.region.strip) := by
        have hdiff : volume (P \ (P ∩ PieceKind.bubbleEnd.region.strip)) = 0 := by
          refine measure_mono_null ?_ (volume_coord1_eq_zero 0)
          intro y ⟨hy1, hy2⟩
          simp only [P, PieceKind.region, CylinderRegion.period, CylinderRegion.strip, mem_inter_iff,
            mem_setOf_eq, not_and, not_lt] at hy1 hy2
          exact le_antisymm (hy2 hy1) hy1.2.2.1
        exact Measure.restrict_congr_set (ae_eq_set.mpr ⟨hdiff, by simp [Set.diff_eq_empty.mpr Set.inter_subset_left]⟩)
      rwa [hP_eq]
    have hdom_int : IntegrableOn (fun y => 2 * ((∑ l ∈ Finset.range (k + 1), (pieceJets c₀ f G y l) ^ 2) *
        Real.exp (2 * δ * PieceKind.bubbleEnd.region.distance y)) + 2 * (c₀ i) ^ 2) P volume :=
      (hfinP.const_mul 2).add (integrableOn_const.mpr (Or.inr (by
        have : volume P ≠ ⊤ := by
          intro htop
          have := hvolP; rw [htop] at this; simp at this; linarith
        exact lt_top_iff_ne_top.mpr this)))
    have hbound : ∀ᵐ y ∂(volume.restrict P), ‖(G [] y i) ^ 2‖ ≤
        2 * ((∑ l ∈ Finset.range (k + 1), (pieceJets c₀ f G y l) ^ 2) *
          Real.exp (2 * δ * PieceKind.bubbleEnd.region.distance y)) + 2 * (c₀ i) ^ 2 := by
      filter_upwards [hae0, ae_restrict_mem hP_meas] with y hy hyP
      rw [hy, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hexp1 : 1 ≤ Real.exp (2 * δ * PieceKind.bubbleEnd.region.distance y) := by
        refine Real.one_le_exp ?_
        have : 0 ≤ y 1 := hyP.2.2.1
        simp only [PieceKind.region, CylinderRegion.distance, sub_zero]
        positivity
      have hterm0 : (f y i - c₀ i) ^ 2 ≤ ∑ l ∈ Finset.range (k + 1), (pieceJets c₀ f G y l) ^ 2 := by
        calc (f y i - c₀ i) ^ 2 ≤ frameNormSq (f y - c₀) :=
              Finset.single_le_sum (f := fun j => (f y j - c₀ j) ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
          _ = (pieceJets c₀ f G y 0) ^ 2 := (pieceJets_zero_sq c₀ f G y).symm
          _ ≤ ∑ l ∈ Finset.range (k + 1), (pieceJets c₀ f G y l) ^ 2 :=
              Finset.single_le_sum (f := fun l => (pieceJets c₀ f G y l) ^ 2) (fun l _ => sq_nonneg _) (Finset.mem_range.mpr (Nat.zero_lt_succ k))
      have hmul : (f y i - c₀ i) ^ 2 ≤ (∑ l ∈ Finset.range (k + 1), (pieceJets c₀ f G y l) ^ 2) *
          Real.exp (2 * δ * PieceKind.bubbleEnd.region.distance y) := by
        nlinarith [sq_nonneg (f y i - c₀ i)]
      nlinarith [sq_nonneg (f y i - 2 * c₀ i)]
    have hintG : IntegrableOn (fun y => (G [] y i) ^ 2) P volume :=
      Integrable.mono' hdom_int (hG_meas [] hw i) hbound
    refine ⟨hintG, ?_⟩
    have hle := integral_mono_ae hintG hdom_int (hbound.mono fun y hy => le_trans (le_abs_self _) hy)
    rw [integral_add (hfinP.const_mul 2) (integrableOn_const.mpr (Or.inr (by
      have : volume P ≠ ⊤ := by intro htop; have := hvolP; rw [htop] at this; simp at this; linarith
      exact lt_top_iff_ne_top.mpr this)))] at hle
    rw [integral_mul_left, setIntegral_const, smul_eq_mul, hvolP] at hle
    have hci_le : (c₀ i) ^ 2 ≤ s :=
      le_trans (Finset.single_le_sum (f := fun j => (c₀ j) ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)) hc₀_le
    nlinarith
  | cons d w' =>
    set m := (d :: w').length
    have hm1 : 1 ≤ m := by simp [m]
    have hmk : m ≤ k := hw
    have hbound : ∀ᵐ y ∂(volume.restrict P), ‖(G (d :: w') y i) ^ 2‖ ≤
        (∑ l ∈ Finset.range (k + 1), (pieceJets c₀ f G y l) ^ 2) *
          Real.exp (2 * δ * PieceKind.bubbleEnd.region.distance y) := by
      filter_upwards [ae_restrict_mem hP_meas] with y hyP
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hexp1 : 1 ≤ Real.exp (2 * δ * PieceKind.bubbleEnd.region.distance y) := by
        refine Real.one_le_exp ?_
        have : 0 ≤ y 1 := hyP.2.2.1
        simp only [PieceKind.region, CylinderRegion.distance, sub_zero]
        positivity
      let wfn : Fin m → Fin 2 := fun t => (d :: w').get t
      have hofFn : List.ofFn wfn = d :: w' := List.ofFn_get (d :: w')
      have hterm : (G (d :: w') y i) ^ 2 ≤ (pieceJets c₀ f G y m) ^ 2 := by
        change (G (d :: w') y i) ^ 2 ≤ (pieceJets c₀ f G y (w'.length + 1)) ^ 2
        rw [pieceJets_succ_sq, covTensorNormSq]
        have h1 : (G (d :: w') y i) ^ 2 ≤ frameNormSq (G (d :: w') y) :=
          Finset.single_le_sum (f := fun j => (G (d :: w') y j) ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
        let wfn' : Fin (w'.length + 1) → Fin 2 := fun t => (d :: w').get t
        have hofFn' : List.ofFn wfn' = d :: w' := List.ofFn_get (d :: w')
        have h2 : frameNormSq (G (d :: w') y) ≤ ∑ u : Fin (w'.length + 1) → Fin 2, frameNormSq (G (List.ofFn u) y) := by
          rw [← hofFn']
          exact Finset.single_le_sum (f := fun u : Fin (w'.length + 1) → Fin 2 => frameNormSq (G (List.ofFn u) y)) (fun u _ => frameNormSq_nonneg _) (Finset.mem_univ wfn')
        exact le_trans h1 h2
      have hsum : (pieceJets c₀ f G y m) ^ 2 ≤ ∑ l ∈ Finset.range (k + 1), (pieceJets c₀ f G y l) ^ 2 :=
        Finset.single_le_sum (f := fun l => (pieceJets c₀ f G y l) ^ 2) (fun l _ => sq_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hmk))
      nlinarith [sq_nonneg (G (d :: w') y i)]
    have hintG : IntegrableOn (fun y => (G (d :: w') y i) ^ 2) P volume :=
      Integrable.mono' hfinP (hG_meas (d :: w') hw i) hbound
    refine ⟨hintG, ?_⟩
    have hle := integral_mono_ae hintG hfinP (hbound.mono fun y hy => le_trans (le_abs_self _) hy)
    nlinarith

private theorem chartWeakDeriv_shift_dir0 {U : Set PlaneCoord} (hU : IsOpen U)
    (hpre : (fun y : PlaneCoord => y + planeDir 0) ⁻¹' U = U)
    {d : Fin 2} {u v : PlaneCoord → ℝ}
    (huv : chartWeakDeriv U (planeDir d) u v) :
    chartWeakDeriv U (planeDir d) (fun y => u (y + planeDir 0)) (fun y => v (y + planeDir 0)) := by
  let e : PlaneCoord ≃ᵐ PlaneCoord :=
    { toFun := fun y => y + planeDir 0
      invFun := fun y => y - planeDir 0
      left_inv := fun y => add_sub_cancel_right y _
      right_inv := fun y => sub_add_cancel y _
      measurable_toFun := measurable_id.add_const _
      measurable_invFun := measurable_id.sub_const _ }
  have hmp : MeasurePreserving e (volume.restrict U) (volume.restrict U) := by
    have h := (measurePreserving_add_right volume (planeDir 0)).restrict_preimage hU.measurableSet
    rwa [hpre] at h
  have hloc_t : ∀ {z : PlaneCoord → ℝ},
      LocallyIntegrableOn z U volume →
      LocallyIntegrableOn (fun y => z (y + planeDir 0)) U volume := by
    intro z hz x hx
    have hfx : e x ∈ U := by
      have : x ∈ (fun y : PlaneCoord => y + planeDir 0) ⁻¹' U := by rwa [hpre]
      exact this
    obtain ⟨s, hs, hint⟩ := hz (e x) hfx
    rw [nhdsWithin_eq_nhds.mpr (hU.mem_nhds hfx)] at hs
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hs
    have hcb_sub : Metric.closedBall (e x) (ε / 2) ⊆ s :=
      (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball
    have hint_cb : IntegrableOn z (Metric.closedBall (e x) (ε / 2)) volume :=
      hint.mono_set hcb_sub
    refine ⟨e ⁻¹' Metric.closedBall (e x) (ε / 2),
      nhdsWithin_le_nhds ((continuous_id.add continuous_const).continuousAt.preimage_mem_nhds
        (Metric.closedBall_mem_nhds _ (half_pos hε))), ?_⟩
    exact (((measurePreserving_add_right volume (planeDir 0)).restrict_preimage
      measurableSet_closedBall).integrable_comp_emb e.measurableEmbedding).mpr hint_cb
  refine ⟨hloc_t huv.1, hloc_t huv.2.1, fun φ hφ => ?_⟩
  have hφ' : IsChartTestFunction U (fun y => φ (y - planeDir 0)) := by
    let hhomeo : Homeomorph PlaneCoord PlaneCoord := Homeomorph.subRight (planeDir 0)
    have hts : tsupport (fun y => φ (y - planeDir 0)) = (· - planeDir 0) ⁻¹' tsupport φ := by
      simpa [hhomeo] using tsupport_comp_homeomorph φ hhomeo
    refine ⟨fun m => (hφ.1 m).comp (contDiff_id.sub contDiff_const), ?_, ?_⟩
    · rw [HasCompactSupport, hts]
      have : (· - planeDir 0) ⁻¹' tsupport φ = (· + planeDir 0) '' tsupport φ := by
        ext y; constructor
        · intro hy; exact ⟨y - planeDir 0, hy, sub_add_cancel y _⟩
        · rintro ⟨z, hz, rfl⟩; simpa using hz
      rw [this]
      exact hφ.2.1.image (continuous_id.add continuous_const)
    · rw [hts]
      intro y hy
      have hz : y - planeDir 0 ∈ U := hφ.2.2 hy
      have : y - planeDir 0 ∈ (fun z : PlaneCoord => z + planeDir 0) ⁻¹' U := by rwa [hpre]
      simpa [sub_add_cancel] using this
  have hderiv : ∀ y, fderiv ℝ (fun z => φ (z - planeDir 0)) y (planeDir d) =
      fderiv ℝ φ (y - planeDir 0) (planeDir d) := by
    intro y
    have h1 : HasFDerivAt (fun z : PlaneCoord => z - planeDir 0) (ContinuousLinearMap.id ℝ PlaneCoord) y :=
      (hasFDerivAt_id y).sub_const _
    have h2 : HasFDerivAt φ (fderiv ℝ φ (y - planeDir 0)) (y - planeDir 0) :=
      ((hφ.1 1).differentiable le_rfl (y - planeDir 0)).hasFDerivAt
    have hcomp : (fun z => φ (z - planeDir 0)) = φ ∘ (fun z => z - planeDir 0) := rfl
    rw [hcomp, (h2.comp y h1).fderiv]; simp
  have hkey := huv.2.2 (fun z => φ (z - planeDir 0)) hφ'
  have h1 : ∫ y in U, u (y + planeDir 0) * fderiv ℝ φ y (planeDir d) =
      ∫ y in U, u y * fderiv ℝ (fun z => φ (z - planeDir 0)) y (planeDir d) := by
    have h1a := hmp.integral_comp' (g := fun y => u y * fderiv ℝ (fun z => φ (z - planeDir 0)) y (planeDir d))
    have h1b : (fun y => u (e y) * fderiv ℝ (fun z => φ (z - planeDir 0)) (e y) (planeDir d)) =
        fun y => u (y + planeDir 0) * fderiv ℝ φ y (planeDir d) := by
      ext y; simp only [e, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, hderiv, add_sub_cancel_right]
    rwa [h1b] at h1a
  have h2 : ∫ y in U, v (y + planeDir 0) * φ y =
      ∫ y in U, v y * φ (y - planeDir 0) := by
    have := hmp.integral_comp' (g := fun y => v y * φ (y - planeDir 0))
    simp only [e, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, add_sub_cancel_right] at this
    exact this
  rw [h1, h2]; exact hkey

theorem hasCovJet_bubbleEnd_periodic_ae {ι : Type*} [Fintype ι] {k : ℕ}
    {f : PlaneCoord → ι → ℝ} {G : List (Fin 2) → PlaneCoord → ι → ℝ}
    (hper : IsPeriodicIn PieceKind.bubbleEnd.region f)
    (hG : HasCovJet PieceKind.bubbleEnd.region.strip 0 k f G)
    (w : List (Fin 2)) (hw : w.length ≤ k) :
    (fun y => G w (y + planeDir 0)) =ᵐ[volume.restrict PieceKind.bubbleEnd.region.strip] G w := by
  have hpre : (fun y : PlaneCoord => y + planeDir 0) ⁻¹' PieceKind.bubbleEnd.region.strip =
      PieceKind.bubbleEnd.region.strip := by
    ext y; simp [PieceKind.region, CylinderRegion.strip, planeDir_zero_apply]
  have hmp : MeasurePreserving (fun y : PlaneCoord => y + planeDir 0)
      (volume.restrict PieceKind.bubbleEnd.region.strip)
      (volume.restrict PieceKind.bubbleEnd.region.strip) := by
    have h := (measurePreserving_add_right volume (planeDir 0)).restrict_preimage
      PieceKind.bubbleEnd.region.isOpen_strip.measurableSet
    rwa [hpre] at h
  have htr : HasCovJet PieceKind.bubbleEnd.region.strip 0 k (fun y => f (y + planeDir 0))
      (fun u y => G u (y + planeDir 0)) := by
    intro u hu
    induction u with
    | nil => exact hmp.quasiMeasurePreserving.ae_eq_comp (hG [] hu)
    | cons d u' ih =>
      refine ⟨fun y => G u' (y + planeDir 0), ih (Nat.le_of_succ_le hu), ?_⟩
      rw [chartWeakCovDeriv_zero_iff]
      intro i
      rcases hG (d :: u') hu with ⟨m, hm, hd⟩
      have heq := chartWeakCovWord_zero_ae_unique PieceKind.bubbleEnd.region.isOpen_strip u'
        EventuallyEq.rfl (hG u' (Nat.le_of_succ_le hu)) hm
      have heqi : (fun x => G u' x i) =ᵐ[volume.restrict PieceKind.bubbleEnd.region.strip] (fun x => m x i) :=
        heq.mono fun x hx => congrFun hx i
      have h1 : chartWeakDeriv PieceKind.bubbleEnd.region.strip (planeDir d)
          (fun x => G u' x i) (fun x => G (d :: u') x i) :=
        chartWeakDeriv_congr heqi.symm EventuallyEq.rfl
          ((chartWeakCovDeriv_zero_iff d m _).mp hd i)
      have h2 := chartWeakDeriv_shift_dir0 PieceKind.bubbleEnd.region.isOpen_strip hpre h1
      exact h2
  have hper_eq : (fun y => f (y + planeDir 0)) =ᵐ[volume.restrict PieceKind.bubbleEnd.region.strip] f :=
    hper.mono fun _ h => h
  exact HasCovJet.ae_unique PieceKind.bubbleEnd.region.isOpen_strip hper_eq htr hG w hw

private theorem integrableOn_list_sum {α : Type*} {s : Set PlaneCoord}
    (L : List α) (g : α → PlaneCoord → ℝ)
    (hg : ∀ a ∈ L, IntegrableOn (g a) s volume) :
    IntegrableOn (fun y => (L.map (fun a => g a y)).sum) s volume ∧
    (∫ y in s, (L.map (fun a => g a y)).sum) = (L.map (fun a => ∫ y in s, g a y)).sum := by
  induction L with
  | nil => simp [integrableOn_zero]
  | cons a t ih =>
    have ha : IntegrableOn (g a) s volume := hg a (List.mem_cons_self _ _)
    obtain ⟨ht_int, ht_eq⟩ := ih (fun b hb => hg b (List.mem_cons_of_mem _ hb))
    refine ⟨ha.add ht_int, ?_⟩
    simp only [List.map_cons, List.sum_cons]
    rw [integral_add ha ht_int, ht_eq]

set_option maxHeartbeats 4000000 in
/-- Master bubble-neck Sobolev bound: combining `f₁`, `f₂ ∘ seam a`, and `ψ(y 1) • c₀`
with smooth matrix coefficients `A_L, A_R` on `wide a` yields `HasPieceNormSq` on the
bubble neck `[0, 6S]` with norm squared bounded linearly in `|c|² + |c₀|² + s₁ + s₂`
by a constant depending only on `(k, δ, a, A_L, A_R, ψ)`. -/
theorem hasPieceNormSq_bubbleNeck_bound {ι : Type*} [Fintype ι] {k : ℕ} (hk : 1 ≤ k)
    {δ : ℝ} (hδ : 0 ≤ δ) {a : ℂ} (hS : 0 < length a)
    {A_L A_R : PlaneCoord → ι → ι → ℝ} {ψ : ℝ → ℝ}
    (hAL : ∀ r c, ContDiffOn ℝ ∞ (fun y => A_L y r c) (wide a))
    (hAR : ∀ r c, ContDiffOn ℝ ∞ (fun y => A_R y r c) (wide a))
    (hψ : ContDiff ℝ ∞ ψ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {c₀ c : ι → ℝ} {f₁ f₂ : PlaneCoord → ι → ℝ} {s₁ s₂ : ℝ},
        IsPeriodicIn PieceKind.bubbleEnd.region f₂ →
        HasPieceNormSq PieceKind.bubbleEnd.region 0 k δ c₀ f₁ s₁ →
        HasPieceNormSq PieceKind.bubbleEnd.region 0 k δ c₀ f₂ s₂ →
        let f : PlaneCoord → ι → ℝ := fun y r =>
          (∑ col : ι, A_L y r col * f₁ y col) +
          (∑ col : ι, A_R y r col * f₂ (seam a y) col) +
          ψ (y 1) * c₀ r
        ∃ v : ℝ, HasPieceNormSq (PieceKind.bubbleNeck (length a)).region 0 k δ c f v ∧
          v ≤ frameNormSq c + C * (frameNormSq c + s₁ + s₂) := by
  set S := length a
  set U := (PieceKind.bubbleNeck S).region.strip
  set P := (PieceKind.bubbleNeck S).region.period
  have hU : IsOpen U := (PieceKind.bubbleNeck S).region.isOpen_strip
  have hU_sub_wide : U ⊆ wide a := by
    intro y hy
    simp only [U, PieceKind.region, CylinderRegion.strip, mem_setOf_eq] at hy
    exact ⟨by linarith [hy.1], Or.inr (by linarith [hy.2])⟩
  have hU_sub_end : U ⊆ PieceKind.bubbleEnd.region.strip := by
    intro y hy; exact hy.1
  have hwide_open : IsOpen (wide a) := by
    unfold wide
    by_cases ha : a = 0
    · simp only [ha, true_or, and_true]
      exact isOpen_lt continuous_const (ContinuousLinearMap.continuous (EuclideanSpace.proj 1))
    · simp only [ha, false_or]
      exact (isOpen_lt continuous_const (ContinuousLinearMap.continuous (EuclideanSpace.proj 1))).inter
        (isOpen_lt (ContinuousLinearMap.continuous (EuclideanSpace.proj 1)) continuous_const)
  -- Compact box `K = [0, 1] × [0, 6S] ⊆ wide a` containing `P`
  let K : Set PlaneCoord := {y | 0 ≤ y 0 ∧ y 0 ≤ 1 ∧ 0 ≤ y 1 ∧ y 1 ≤ 6 * S}
  have hK_compact : IsCompact K := by
    let e : PlaneCoord ≃ₜ (ℝ × ℝ) :=
      (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.trans
        { toFun := fun f => (f 0, f 1)
          invFun := fun p i => if i = 0 then p.1 else p.2
          left_inv := fun f => by ext i; fin_cases i <;> rfl
          right_inv := fun p => rfl
          continuous_toFun := (continuous_apply 0).prod_mk (continuous_apply 1)
          continuous_invFun := continuous_pi fun i => by fin_cases i <;> [exact continuous_fst; exact continuous_snd] }
    have hK_eq : K = e.symm '' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (6 * S)) := by
      ext y; constructor
      · intro hy
        refine ⟨(y 0, y 1), ⟨⟨hy.1, hy.2.1⟩, ⟨hy.2.2.1, hy.2.2.2⟩⟩, ?_⟩
        ext i; fin_cases i <;> rfl
      · rintro ⟨⟨t, s⟩, ⟨⟨ht0, ht1⟩, ⟨hs0, hs1⟩⟩, rfl⟩
        exact ⟨ht0, ht1, hs0, hs1⟩
    rw [hK_eq]
    exact (isCompact_Icc.prod isCompact_Icc).image e.symm.continuous
  have hKU : K ⊆ wide a := fun y hy => ⟨by linarith [hy.2.2.1], Or.inr (by linarith [hy.2.2.2])⟩
  have hPK : P ⊆ K := fun y hy => ⟨hy.1, hy.2.1.le, hy.2.2.1, hy.2.2.2⟩
  -- Uniform bound `M` for all derivatives up to order `k` of `A_L`, `A_R`, and `y ↦ ψ (y 1)` on `K`
  have hψ_wide : ContDiffOn ℝ ∞ (fun y : PlaneCoord => ψ (y 1)) (wide a) :=
    (hψ.comp (ContinuousLinearMap.contDiff (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)))).contDiffOn
  let words : Finset (List (Fin 2)) :=
    (Finset.range (k + 1)).biUnion fun l => Finset.univ.image (fun w : Fin l → Fin 2 => List.ofFn w)
  have hmem_words : ∀ w : List (Fin 2), w.length ≤ k → w ∈ words := by
    intro w hw
    simp only [words, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨w.length, Nat.lt_succ_of_le hw, fun i => w.get i, List.ofFn_get w⟩
  have hB_exists : ∃ B : ℝ, 1 ≤ B ∧
      ∀ w ∈ words, ∀ y ∈ K,
        (∀ r c, |dirDerivWord w (fun z => A_L z r c) y| ≤ B) ∧
        (∀ r c, |dirDerivWord w (fun z => A_R z r c) y| ≤ B) ∧
        |dirDerivWord w (fun z => ψ (z 1)) y| ≤ B := by
    have hAL_b : ∀ (w : List (Fin 2)) (r c : ι), ∃ B, 0 ≤ B ∧ ∀ y ∈ K, |dirDerivWord w (fun z => A_L z r c) y| ≤ B :=
      fun w r c => compact_bound_dirDerivWord hwide_open hK_compact hKU (hAL r c) w
    have hAR_b : ∀ (w : List (Fin 2)) (r c : ι), ∃ B, 0 ≤ B ∧ ∀ y ∈ K, |dirDerivWord w (fun z => A_R z r c) y| ≤ B :=
      fun w r c => compact_bound_dirDerivWord hwide_open hK_compact hKU (hAR r c) w
    have hψ_b : ∀ (w : List (Fin 2)), ∃ B, 0 ≤ B ∧ ∀ y ∈ K, |dirDerivWord w (fun z => ψ (z 1)) y| ≤ B :=
      fun w => compact_bound_dirDerivWord hwide_open hK_compact hKU hψ_wide w
    choose BL hBL0 hBL using hAL_b
    choose BR hBR0 hBR using hAR_b
    choose Bψ hBψ0 hBψ using hψ_b
    let B := 1 + ∑ w ∈ words, ((∑ r : ι, ∑ c : ι, (BL w r c + BR w r c)) + Bψ w)
    refine ⟨B, ?_, fun w hw y hy => ?_⟩
    · have : 0 ≤ ∑ w ∈ words, ((∑ r : ι, ∑ c : ι, (BL w r c + BR w r c)) + Bψ w) :=
        Finset.sum_nonneg fun w _ => add_nonneg
          (Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun c _ => add_nonneg (hBL0 w r c) (hBR0 w r c))
          (hBψ0 w)
      dsimp only [B]; linarith
    · have hterm_le : (∑ r : ι, ∑ c : ι, (BL w r c + BR w r c)) + Bψ w ≤ B := by
        have h1 : (∑ r : ι, ∑ c : ι, (BL w r c + BR w r c)) + Bψ w ≤
            ∑ w' ∈ words, ((∑ r : ι, ∑ c : ι, (BL w' r c + BR w' r c)) + Bψ w') :=
          Finset.single_le_sum (fun w' _ => add_nonneg
            (Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun c _ => add_nonneg (hBL0 w' r c) (hBR0 w' r c))
            (hBψ0 w')) hw
        dsimp only [B]; linarith
      refine ⟨fun r c => ?_, fun r c => ?_, ?_⟩
      · have : BL w r c ≤ ∑ r' : ι, ∑ c' : ι, (BL w r' c' + BR w r' c') :=
          le_trans (le_add_of_nonneg_right (hBR0 w r c))
            (le_trans (Finset.single_le_sum (fun c' _ => add_nonneg (hBL0 w r c') (hBR0 w r c')) (Finset.mem_univ c))
              (Finset.single_le_sum (fun r' _ => Finset.sum_nonneg fun c' _ => add_nonneg (hBL0 w r' c') (hBR0 w r' c')) (Finset.mem_univ r)))
        linarith [hBL w r c y hy, hBψ0 w]
      · have : BR w r c ≤ ∑ r' : ι, ∑ c' : ι, (BL w r' c' + BR w r' c') :=
          le_trans (le_add_of_nonneg_left (hBL0 w r c))
            (le_trans (Finset.single_le_sum (fun c' _ => add_nonneg (hBL0 w r c') (hBR0 w r c')) (Finset.mem_univ c))
              (Finset.single_le_sum (fun r' _ => Finset.sum_nonneg fun c' _ => add_nonneg (hBL0 w r' c') (hBR0 w r' c')) (Finset.mem_univ r)))
        linarith [hBR w r c y hy, hBψ0 w]
      · have : 0 ≤ ∑ r' : ι, ∑ c' : ι, (BL w r' c' + BR w r' c') :=
          Finset.sum_nonneg fun r' _ => Finset.sum_nonneg fun c' _ => add_nonneg (hBL0 w r' c') (hBR0 w r' c')
        linarith [hBψ w y hy]
  obtain ⟨B, hB1, hB⟩ := hB_exists
  -- Weight bound on `P`: `exp (2 * δ * dist y) ≤ exp (6 * δ * S)`
  set W : ℝ := Real.exp (6 * δ * S)
  set d_ι : ℝ := (Fintype.card ι : ℝ)
  -- Actually let's pick a clean generous constant `C` after computing the exact bound per word!
  -- Per word `w` of length `l ≤ k` and component `r : ι`:
  -- `G_f w y r = matrixJet A_L G₁ w y r + matrixJet A_R G₂' w y r + dirDerivWord w (ψ ∘ · 1) y * c₀ r`
  -- where `(a + b + c)^2 ≤ 3 a^2 + 3 b^2 + 3 c^2`.
  -- For `matrixJet A_L G₁ w y r`:
  -- `(∑ c, ((wordSplits w).map ...).sum)^2 ≤ d_ι * ∑ c, (2^l) * ∑ p ∈ wordSplits w, B^2 * (G₁ p.2 y c)^2`.
  -- Integrating over `P`: each `(G₁ p.2 y c)^2` has integral `≤ (2 + 12 S) * s₁`!
  -- Summing over `p ∈ wordSplits w` (at most `2^k` terms) and `c : ι` (`d_ι` terms):
  -- `∫_P (matrixJet A_L G₁ w y r)^2 ≤ d_ι^2 * (2^k)^2 * B^2 * (2 + 12*S) * s₁`!
  -- Same for `matrixJet A_R G₂' w y r` with `s₂`!
  -- For `dirDerivWord w (ψ ∘ · 1) y * c₀ r`: integral over `P` is `≤ (6 * S) * B^2 * (c₀ r)^2`!
  -- Summing over `r : ι` (`d_ι` terms for the first two, `frameNormSq c₀ ≤ s₁` for the third):
  -- `∫_P frameNormSq (G_f w y) ≤ 3 * d_ι^3 * (2^k)^2 * B^2 * (2 + 12*S) * (s₁ + s₂) + 3 * (6*S) * B^2 * s₁`!
  -- Let `K_word := 3 * d_ι ^ 3 * (2 ^ k : ℝ) ^ 2 * B ^ 2 * (2 + 12 * S) + 3 * (6 * S) * B ^ 2`.
  -- Summing over all `l ≤ k` (`2^l ≤ 2^k` words per level, `k + 1` levels) + zero-order `2 * (frameNormSq f + frameNormSq c)`:
  let K_word : ℝ := 3 * d_ι ^ 3 * (2 ^ k : ℝ) ^ 2 * B ^ 2 * (2 + 12 * S) + 3 * (6 * S) * B ^ 2
  let C : ℝ := W * (2 * (6 * S) + (2 + (k : ℝ) * (2 ^ k : ℝ)) * K_word)
  have hK_word_nn : 0 ≤ K_word := by positivity
  have hC_nn : 0 ≤ C := by positivity
  refine ⟨C, hC_nn, ?_⟩
  intro c₀ c f₁ f₂ s₁ s₂ hper₂ hP₁ hP₂
  rcases hP₁ with ⟨G₁, hG₁, hW₁⟩
  rcases hP₂ with ⟨G₂, hG₂, hW₂⟩
  have hb₁ := hasPieceNormSq_bubbleEnd_L2_bound hk hδ hS hG₁ hW₁
  have hb₂ := hasPieceNormSq_bubbleEnd_L2_bound hk hδ hS hG₂ hW₂
  have hG₁_U : HasCovJet U 0 k f₁ G₁ := hasCovJet_mono hU_sub_end hU.measurableSet hG₁
  have hG₂_U : HasCovJet U 0 k f₂ G₂ := hasCovJet_mono hU_sub_end hU.measurableSet hG₂
  let G₂s : List (Fin 2) → PlaneCoord → ι → ℝ := fun w y => (-1 : ℝ) ^ w.length • G₂ w (seam a y)
  have hG₂s : HasCovJet U 0 k (fun y => f₂ (seam a y)) G₂s := hasCovJet_comp_seam a hG₂_U
  have hAL_U : ∀ r col, ContDiffOn ℝ ∞ (fun y => A_L y r col) U := fun r col => (hAL r col).mono hU_sub_wide
  have hAR_U : ∀ r col, ContDiffOn ℝ ∞ (fun y => A_R y r col) U := fun r col => (hAR r col).mono hU_sub_wide
  have hψ_U : ContDiffOn ℝ ∞ (fun y : PlaneCoord => ψ (y 1)) U := hψ_wide.mono hU_sub_wide
  have hJ₁ := hasCovJet_matrix_smooth hU hAL_U hG₁_U
  have hJ₂ := hasCovJet_matrix_smooth hU hAR_U hG₂s
  have hJ₃ := hasCovJet_smul_smooth hU hψ_U (hasCovJet_const hU (k := k) c₀)
  -- Wait: `leibnizJet (ψ ∘ · 1) (constJet c₀) w y r = dirDerivWord w (ψ ∘ · 1) y * c₀ r`!
  let G_f : List (Fin 2) → PlaneCoord → ι → ℝ := fun w y =>
    (matrixJet A_L G₁ w y + matrixJet A_R G₂s w y) +
      leibnizJet (fun z => ψ (z 1)) (fun u => if u = [] then fun _ => c₀ else 0) w y
  have hG_f : HasCovJet U 0 k
      (fun y r => (∑ col : ι, A_L y r col * f₁ y col) +
        (∑ col : ι, A_R y r col * f₂ (seam a y) col) + ψ (y 1) * c₀ r) G_f :=
    hasCovJet_add hU (hasCovJet_add hU hJ₁ hJ₂) hJ₃
  -- Show `G₂ w` is `1`-periodic a.e. on `U` so `integrableOn_comp_seam_of_periodic` applies!
  have hG₂_per : ∀ w : List (Fin 2), w.length ≤ k → ∀ col : ι,
      ∀ᵐ y ∂(volume.restrict U), (G₂ w (y + planeDir 0) col) ^ 2 = (G₂ w y col) ^ 2 := by
    intro w hw col
    have hae := hasCovJet_bubbleEnd_periodic_ae hper₂ hG₂ w hw
    have haeU := ae_restrict_of_ae_restrict_of_subset hU_sub_end hae
    filter_upwards [haeU] with y hy
    rw [congrFun hy col]
  -- Now bound `∫_P (G₂s w y col)^2` using `integrableOn_comp_seam_of_periodic`
  have hb₂s : ∀ w : List (Fin 2), w.length ≤ k → ∀ col : ι,
      IntegrableOn (fun y => (G₂s w y col) ^ 2) P volume ∧
      (∫ y in P, (G₂s w y col) ^ 2) ≤ (2 + 12 * S) * s₂ := by
    intro w hw col
    have hsq : (fun y => (G₂s w y col) ^ 2) = fun y => (G₂ w (seam a y) col) ^ 2 := by
      ext y; simp only [G₂s, Pi.smul_apply, smul_eq_mul, mul_pow]
      have : ((-1 : ℝ) ^ w.length) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [this, one_mul]
    rw [hsq]
    obtain ⟨hint_s, heq_s⟩ := integrableOn_comp_seam_of_periodic (g := fun y => (G₂ w y col) ^ 2)
      hS (hG₂_per w hw col) (hb₂.2.2 w hw col).1
    exact ⟨hint_s, heq_s.le.trans (hb₂.2.2 w hw col).2⟩
  -- Measurability and `L²` bound for `G_f w` on `P`
  have hP_meas : MeasurableSet P := by
    change MeasurableSet {x : PlaneCoord | 0 ≤ x 0 ∧ x 0 < 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 6 * S}
    exact ((isClosed_le continuous_const (ContinuousLinearMap.continuous (EuclideanSpace.proj 0))).measurableSet).inter
      (((isOpen_lt (ContinuousLinearMap.continuous (EuclideanSpace.proj 0)) continuous_const).measurableSet).inter
        (((isClosed_le continuous_const (ContinuousLinearMap.continuous (EuclideanSpace.proj 1))).measurableSet).inter
          (isClosed_le (ContinuousLinearMap.continuous (EuclideanSpace.proj 1)) continuous_const).measurableSet))
  have hvolP_lt : volume P < ⊤ := by
    have hsub : P ⊆ K := hPK
    exact lt_of_le_of_lt (measure_mono hsub) hK_compact.measure_lt_top
  have hvolP : (volume P).toReal = 6 * S := by
    let e : PlaneCoord ≃ᵐ (ℝ × ℝ) :=
      (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.toMeasurableEquiv.trans
        (MeasurableEquiv.finTwoArrow)
    have hemp : MeasurePreserving e volume (volume.prod volume) :=
      (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp (EuclideanSpace.volume_preserving_measurableEquiv (Fin 2))
    have hpre : e ⁻¹' (Set.Ico (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (6 * S)) = P := by
      ext y; simp [e, P, PieceKind.region, CylinderRegion.period, Set.Ico, Set.Icc]; tauto
    have hvol : volume P = (volume.prod volume) (Set.Ico (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (6 * S)) := by
      rw [← hpre, hemp.measure_preimage (measurableSet_Ico.prod measurableSet_Icc).nullMeasurableSet]
    rw [hvol, Measure.prod_prod, Real.volume_Ico, Real.volume_Icc]
    simp [ENNReal.toReal_mul, sub_zero, ENNReal.toReal_ofReal (show 0 ≤ 6 * S by linarith)]
  have hG_f_meas : ∀ w : List (Fin 2), w.length ≤ k → ∀ r : ι,
      AEStronglyMeasurable (fun y => (G_f w y r) ^ 2) (volume.restrict P) := by
    intro w hw r
    have hloc : LocallyIntegrableOn (fun y => G_f w y r) U volume := by
      cases w with
      | nil =>
        rcases hG_f [0] hk with ⟨m, hm, hd⟩
        have heq := chartWeakCovWord_zero_ae_unique hU [] EventuallyEq.rfl (hG_f [] (Nat.zero_le k)) hm
        have heqi : (fun x => G_f [] x r) =ᵐ[volume.restrict U] (fun x => m x r) :=
          heq.mono fun x hx => congrFun hx r
        exact locallyIntegrableOn_congr_ae ((chartWeakCovDeriv_zero_iff 0 m _).mp hd r).1 heqi.symm
      | cons d w' =>
        rcases hG_f (d :: w') hw with ⟨m, _, hd⟩
        exact ((chartWeakCovDeriv_zero_iff d m _).mp hd r).2.1
    have h1 : AEStronglyMeasurable (fun y => G_f w y r) (volume.restrict (P ∩ U)) :=
      hloc.aestronglyMeasurable.mono_measure
        (Measure.restrict_mono (Set.inter_subset_right (s := P) (t := U)) le_rfl)
    have hP_eq : volume.restrict P = volume.restrict (P ∩ U) := by
      have hdiff : volume (P \ (P ∩ U)) = 0 := by
        refine measure_mono_null ?_ (volume_period_diff_strip (PieceKind.bubbleNeck S).region)
        intro y ⟨hp, hn⟩; exact ⟨hp, fun hu => hn ⟨hp, hu⟩⟩
      exact Measure.restrict_congr_set (ae_eq_set.mpr ⟨hdiff, by simp [Set.diff_eq_empty.mpr Set.inter_subset_left]⟩)
    rw [hP_eq]
    exact h1.pow 2
  -- Pointwise domination of `frameNormSq (G_f w y)` on `P`
  have hwordSplits_len : ∀ w : List (Fin 2), (wordSplits w).length = 2 ^ w.length := by
    intro w
    induction w with
    | nil => rfl
    | cons d w ih =>
      have haux : ∀ L : List (List (Fin 2) × List (Fin 2)),
          (L.map (List.length ∘ fun p => [(d :: p.1, p.2), (p.1, d :: p.2)])).sum = 2 * L.length := by
        intro L
        induction L with
        | nil => simp
        | cons x xs ihL =>
          simp only [List.map_cons, Function.comp_apply, List.length_cons, List.length_nil, List.sum_cons, ihL]
          omega
      simp only [wordSplits, List.length_flatMap, haux, ih, List.length_cons, pow_succ]
      ring
  have hleib_const : ∀ (w : List (Fin 2)) (y : PlaneCoord) (r : ι),
      leibnizJet (fun z => ψ (z 1)) (fun u => if u = [] then fun _ => c₀ else 0) w y r =
        dirDerivWord w (fun z => ψ (z 1)) y * c₀ r := by
    intro w y r
    have hfilter : ∀ v : List (Fin 2),
        (wordSplits v).filter (fun p => p.2.isEmpty) = [(v, [])] := by
      intro v
      induction v with
      | nil => rfl
      | cons d v ih =>
        simp only [wordSplits, List.filter_flatMap]
        have h1 : ∀ p : List (Fin 2) × List (Fin 2),
            List.filter (fun q => q.2.isEmpty) [(d :: p.1, p.2), (p.1, d :: p.2)] =
              if p.2.isEmpty then [(d :: p.1, p.2)] else [] := by
          intro p; cases hp : p.2 <;> simp
        simp_rw [h1]
        have h2 : ∀ (L : List (List (Fin 2) × List (Fin 2))),
            (L.flatMap fun p => if p.2.isEmpty then [(d :: p.1, p.2)] else []) =
              (L.filter fun p => p.2.isEmpty).map (fun p => (d :: p.1, p.2)) := by
          intro L
          induction L with
          | nil => rfl
          | cons x xs ihL =>
            cases hx : x.2 with
            | nil =>
              simp only [List.flatMap_cons, List.filter_cons, List.map_cons, hx,
                List.isEmpty_nil, ↓reduceIte, List.cons_append, List.nil_append, ihL]
            | cons _ _ =>
              simp only [List.flatMap_cons, List.filter_cons, hx,
                List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.nil_append, ihL]
        rw [h2, ih]
        rfl
    have hsum_filter : ∀ (L : List (List (Fin 2) × List (Fin 2)))
        (g : List (Fin 2) × List (Fin 2) → ℝ),
        (∀ p, ¬p.2.isEmpty → g p = 0) →
        (L.map g).sum = ((L.filter fun p => p.2.isEmpty).map g).sum := by
      intro L g hg
      induction L with
      | nil => rfl
      | cons x xs ih =>
        cases hx : x.2.isEmpty
        · simp [hx, hg x (by simp [hx]), ih]
        · simp [hx, ih]
    unfold leibnizJet
    rw [hsum_filter (wordSplits w) _ (fun p hp => by
      have hne : p.2 ≠ [] := by intro h; simp [h] at hp
      simp [hne])]
    rw [hfilter w]
    simp
  have hG_f_bound : ∀ w : List (Fin 2), w.length ≤ k →
      IntegrableOn (fun y => frameNormSq (G_f w y)) P volume ∧
      (∫ y in P, frameNormSq (G_f w y)) ≤ K_word * (s₁ + s₂) := by
    intro w hw
    have hw_len_le : ((wordSplits w).length : ℝ) ≤ (2 ^ k : ℝ) := by
      rw [hwordSplits_len w]
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) hw
    let dom_w : PlaneCoord → ℝ := fun y =>
      3 * d_ι ^ 2 * (2 ^ k : ℝ) * B ^ 2 *
        (∑ col : ι, ((wordSplits w).map (fun p => (G₁ p.2 y col) ^ 2 + (G₂s p.2 y col) ^ 2)).sum) +
      3 * B ^ 2 * frameNormSq c₀
    have hdom_col : ∀ col : ι,
        IntegrableOn (fun y => ((wordSplits w).map (fun p => (G₁ p.2 y col) ^ 2 + (G₂s p.2 y col) ^ 2)).sum) P volume ∧
        (∫ y in P, ((wordSplits w).map (fun p => (G₁ p.2 y col) ^ 2 + (G₂s p.2 y col) ^ 2)).sum) ≤
          (2 ^ k : ℝ) * ((2 + 12 * S) * (s₁ + s₂)) := by
      intro col
      have hterm : ∀ p ∈ wordSplits w,
          IntegrableOn (fun y => (G₁ p.2 y col) ^ 2 + (G₂s p.2 y col) ^ 2) P volume ∧
          (∫ y in P, ((G₁ p.2 y col) ^ 2 + (G₂s p.2 y col) ^ 2)) ≤ (2 + 12 * S) * (s₁ + s₂) := by
        intro p hp
        have hp2 : p.2.length ≤ k := by have := wordSplits_length_sum w p hp; omega
        have hi1 := (hb₁.2.2 p.2 hp2 col).1
        have hi2 := (hb₂s p.2 hp2 col).1
        refine ⟨hi1.add hi2, ?_⟩
        rw [integral_add hi1 hi2]
        linarith [(hb₁.2.2 p.2 hp2 col).2, (hb₂s p.2 hp2 col).2]
      have hterm1 : ∀ p ∈ wordSplits w,
          IntegrableOn (fun y => (G₁ p.2 y col) ^ 2 + (G₂s p.2 y col) ^ 2) P volume :=
        fun p hp => (hterm p hp).1
      obtain ⟨hint_l, heq_l⟩ := integrableOn_list_sum (s := P) (wordSplits w)
        (fun p y => (G₁ p.2 y col) ^ 2 + (G₂s p.2 y col) ^ 2) hterm1
      refine ⟨hint_l, ?_⟩
      rw [heq_l]
      have hle_sum : ((wordSplits w).map (fun p => ∫ y in P, ((G₁ p.2 y col) ^ 2 + (G₂s p.2 y col) ^ 2))).sum ≤
          ((wordSplits w).length : ℝ) * ((2 + 12 * S) * (s₁ + s₂)) := by
        have haux : ∀ (L : List (List (Fin 2) × List (Fin 2))),
            (∀ p ∈ L, (∫ y in P, ((G₁ p.2 y col) ^ 2 + (G₂s p.2 y col) ^ 2)) ≤ (2 + 12 * S) * (s₁ + s₂)) →
            (L.map (fun p => ∫ y in P, ((G₁ p.2 y col) ^ 2 + (G₂s p.2 y col) ^ 2))).sum ≤
              (L.length : ℝ) * ((2 + 12 * S) * (s₁ + s₂)) := by
          intro L hL
          induction L with
          | nil => simp
          | cons a t iht =>
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
            have ha := hL a (List.mem_cons_self _ _)
            have ht := iht (fun b hb => hL b (List.mem_cons_of_mem _ hb))
            linarith
        exact haux (wordSplits w) (fun p hp => (hterm p hp).2)
      have hnonneg : 0 ≤ (2 + 12 * S) * (s₁ + s₂) := by
        have := hb₁.1; have := hb₂.1; positivity
      exact hle_sum.trans (mul_le_mul_of_nonneg_right hw_len_le hnonneg)
    have hdom_sum_int : IntegrableOn (fun y =>
        ∑ col : ι, ((wordSplits w).map (fun p => (G₁ p.2 y col) ^ 2 + (G₂s p.2 y col) ^ 2)).sum) P volume :=
      integrable_finset_sum _ fun col _ => (hdom_col col).1
    have hconst_int : IntegrableOn (fun _ : PlaneCoord => 3 * B ^ 2 * frameNormSq c₀) P volume :=
      integrableOn_const.mpr (Or.inr hvolP_lt)
    have hdom_int : IntegrableOn dom_w P volume :=
      (hdom_sum_int.const_mul _).add hconst_int
    have hpw : ∀ y ∈ P, ‖frameNormSq (G_f w y)‖ ≤ dom_w y := by
      intro y hyP
      have hyK : y ∈ K := hPK hyP
      rw [Real.norm_eq_abs, abs_of_nonneg (frameNormSq_nonneg _)]
      have hcomp : ∀ r : ι, (G_f w y r) ^ 2 ≤
          3 * d_ι * (2 ^ k : ℝ) * B ^ 2 *
            (∑ col : ι, ((wordSplits w).map (fun p => (G₁ p.2 y col) ^ 2 + (G₂s p.2 y col) ^ 2)).sum) +
          3 * B ^ 2 * (c₀ r) ^ 2 := by
        intro r
        have hGf_eq : G_f w y r = matrixJet A_L G₁ w y r + matrixJet A_R G₂s w y r +
            dirDerivWord w (fun z => ψ (z 1)) y * c₀ r := by
          simp only [G_f, Pi.add_apply, hleib_const]
        have h3 : (G_f w y r) ^ 2 ≤
            3 * (matrixJet A_L G₁ w y r) ^ 2 +
            3 * (matrixJet A_R G₂s w y r) ^ 2 +
            3 * (dirDerivWord w (fun z => ψ (z 1)) y * c₀ r) ^ 2 := by
          rw [hGf_eq]
          nlinarith [sq_nonneg (matrixJet A_L G₁ w y r - matrixJet A_R G₂s w y r),
            sq_nonneg (matrixJet A_R G₂s w y r - dirDerivWord w (fun z => ψ (z 1)) y * c₀ r),
            sq_nonneg (dirDerivWord w (fun z => ψ (z 1)) y * c₀ r - matrixJet A_L G₁ w y r)]
        have hL_bound : (matrixJet A_L G₁ w y r) ^ 2 ≤
            d_ι * (2 ^ k : ℝ) * B ^ 2 *
              ∑ col : ι, ((wordSplits w).map (fun p => (G₁ p.2 y col) ^ 2)).sum := by
          have h1 := sum_sq_le_card_mul_sum_sq Finset.univ (fun col : ι =>
            ((wordSplits w).map (fun p => dirDerivWord p.1 (fun z => A_L z r col) y * G₁ p.2 y col)).sum)
          have h2 : ∀ col : ι,
              (((wordSplits w).map (fun p => dirDerivWord p.1 (fun z => A_L z r col) y * G₁ p.2 y col)).sum) ^ 2 ≤
              (2 ^ k : ℝ) * B ^ 2 * ((wordSplits w).map (fun p => (G₁ p.2 y col) ^ 2)).sum := by
            intro col
            have hls := list_sum_sq_le (wordSplits w)
              (fun p => dirDerivWord p.1 (fun z => A_L z r col) y * G₁ p.2 y col)
            have hsum_le : ((wordSplits w).map (fun p => (dirDerivWord p.1 (fun z => A_L z r col) y * G₁ p.2 y col) ^ 2)).sum ≤
                B ^ 2 * ((wordSplits w).map (fun p => (G₁ p.2 y col) ^ 2)).sum := by
              have haux : ∀ (L : List (List (Fin 2) × List (Fin 2))),
                  (∀ p ∈ L, p.1.length ≤ k) →
                  (L.map (fun p => (dirDerivWord p.1 (fun z => A_L z r col) y * G₁ p.2 y col) ^ 2)).sum ≤
                  B ^ 2 * (L.map (fun p => (G₁ p.2 y col) ^ 2)).sum := by
                intro L hL
                induction L with
                | nil => simp
                | cons a t iht =>
                  simp only [List.map_cons, List.sum_cons, mul_add]
                  have ha_len := hL a (List.mem_cons_self _ _)
                  have ha_B : |dirDerivWord a.1 (fun z => A_L z r col) y| ≤ B :=
                    (hB a.1 (hmem_words a.1 ha_len) y hyK).1 r col
                  have ha_sq : (dirDerivWord a.1 (fun z => A_L z r col) y) ^ 2 ≤ B ^ 2 := by
                    nlinarith [sq_abs (dirDerivWord a.1 (fun z => A_L z r col) y), abs_nonneg (dirDerivWord a.1 (fun z => A_L z r col) y)]
                  have hterm : (dirDerivWord a.1 (fun z => A_L z r col) y * G₁ a.2 y col) ^ 2 ≤
                      B ^ 2 * (G₁ a.2 y col) ^ 2 := by
                    rw [mul_pow]; exact mul_le_mul_of_nonneg_right ha_sq (sq_nonneg _)
                  have ht := iht (fun b hb => hL b (List.mem_cons_of_mem _ hb))
                  linarith
              exact haux (wordSplits w) (fun p hp => by have := wordSplits_length_sum w p hp; omega)
            have hnonneg : 0 ≤ B ^ 2 * ((wordSplits w).map (fun p => (G₁ p.2 y col) ^ 2)).sum :=
              mul_nonneg (sq_nonneg _) (List.sum_nonneg fun x hx => by
                rcases List.mem_map.mp hx with ⟨p, _, rfl⟩; exact sq_nonneg _)
            calc (((wordSplits w).map (fun p => dirDerivWord p.1 (fun z => A_L z r col) y * G₁ p.2 y col)).sum) ^ 2
                ≤ ((wordSplits w).length : ℝ) *
                    ((wordSplits w).map (fun p => (dirDerivWord p.1 (fun z => A_L z r col) y * G₁ p.2 y col) ^ 2)).sum := hls
              _ ≤ ((wordSplits w).length : ℝ) * (B ^ 2 * ((wordSplits w).map (fun p => (G₁ p.2 y col) ^ 2)).sum) :=
                  mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg _)
              _ ≤ (2 ^ k : ℝ) * (B ^ 2 * ((wordSplits w).map (fun p => (G₁ p.2 y col) ^ 2)).sum) :=
                  mul_le_mul_of_nonneg_right hw_len_le hnonneg
              _ = (2 ^ k : ℝ) * B ^ 2 * ((wordSplits w).map (fun p => (G₁ p.2 y col) ^ 2)).sum := by ring
          have hsum_cols := Finset.sum_le_sum fun col (_ : col ∈ Finset.univ) => h2 col
          rw [← Finset.mul_sum] at hsum_cols
          calc (matrixJet A_L G₁ w y r) ^ 2
              ≤ d_ι * ∑ col : ι, (((wordSplits w).map (fun p => dirDerivWord p.1 (fun z => A_L z r col) y * G₁ p.2 y col)).sum) ^ 2 := by
                simpa [matrixJet, leibnizJet, d_ι] using h1
            _ ≤ d_ι * ((2 ^ k : ℝ) * B ^ 2 * ∑ col : ι, ((wordSplits w).map (fun p => (G₁ p.2 y col) ^ 2)).sum) :=
                mul_le_mul_of_nonneg_left hsum_cols (Nat.cast_nonneg _)
            _ = d_ι * (2 ^ k : ℝ) * B ^ 2 * ∑ col : ι, ((wordSplits w).map (fun p => (G₁ p.2 y col) ^ 2)).sum := by ring
        have hR_bound : (matrixJet A_R G₂s w y r) ^ 2 ≤
            d_ι * (2 ^ k : ℝ) * B ^ 2 *
              ∑ col : ι, ((wordSplits w).map (fun p => (G₂s p.2 y col) ^ 2)).sum := by
          have h1 := sum_sq_le_card_mul_sum_sq Finset.univ (fun col : ι =>
            ((wordSplits w).map (fun p => dirDerivWord p.1 (fun z => A_R z r col) y * G₂s p.2 y col)).sum)
          have h2 : ∀ col : ι,
              (((wordSplits w).map (fun p => dirDerivWord p.1 (fun z => A_R z r col) y * G₂s p.2 y col)).sum) ^ 2 ≤
              (2 ^ k : ℝ) * B ^ 2 * ((wordSplits w).map (fun p => (G₂s p.2 y col) ^ 2)).sum := by
            intro col
            have hls := list_sum_sq_le (wordSplits w)
              (fun p => dirDerivWord p.1 (fun z => A_R z r col) y * G₂s p.2 y col)
            have hsum_le : ((wordSplits w).map (fun p => (dirDerivWord p.1 (fun z => A_R z r col) y * G₂s p.2 y col) ^ 2)).sum ≤
                B ^ 2 * ((wordSplits w).map (fun p => (G₂s p.2 y col) ^ 2)).sum := by
              have haux : ∀ (L : List (List (Fin 2) × List (Fin 2))),
                  (∀ p ∈ L, p.1.length ≤ k) →
                  (L.map (fun p => (dirDerivWord p.1 (fun z => A_R z r col) y * G₂s p.2 y col) ^ 2)).sum ≤
                  B ^ 2 * (L.map (fun p => (G₂s p.2 y col) ^ 2)).sum := by
                intro L hL
                induction L with
                | nil => simp
                | cons a t iht =>
                  simp only [List.map_cons, List.sum_cons, mul_add]
                  have ha_len := hL a (List.mem_cons_self _ _)
                  have ha_B : |dirDerivWord a.1 (fun z => A_R z r col) y| ≤ B :=
                    (hB a.1 (hmem_words a.1 ha_len) y hyK).2.1 r col
                  have ha_sq : (dirDerivWord a.1 (fun z => A_R z r col) y) ^ 2 ≤ B ^ 2 := by
                    nlinarith [sq_abs (dirDerivWord a.1 (fun z => A_R z r col) y), abs_nonneg (dirDerivWord a.1 (fun z => A_R z r col) y)]
                  have hterm : (dirDerivWord a.1 (fun z => A_R z r col) y * G₂s a.2 y col) ^ 2 ≤
                      B ^ 2 * (G₂s a.2 y col) ^ 2 := by
                    rw [mul_pow]; exact mul_le_mul_of_nonneg_right ha_sq (sq_nonneg _)
                  have ht := iht (fun b hb => hL b (List.mem_cons_of_mem _ hb))
                  linarith
              exact haux (wordSplits w) (fun p hp => by have := wordSplits_length_sum w p hp; omega)
            have hnonneg : 0 ≤ B ^ 2 * ((wordSplits w).map (fun p => (G₂s p.2 y col) ^ 2)).sum :=
              mul_nonneg (sq_nonneg _) (List.sum_nonneg fun x hx => by
                rcases List.mem_map.mp hx with ⟨p, _, rfl⟩; exact sq_nonneg _)
            calc (((wordSplits w).map (fun p => dirDerivWord p.1 (fun z => A_R z r col) y * G₂s p.2 y col)).sum) ^ 2
                ≤ ((wordSplits w).length : ℝ) *
                    ((wordSplits w).map (fun p => (dirDerivWord p.1 (fun z => A_R z r col) y * G₂s p.2 y col) ^ 2)).sum := hls
              _ ≤ ((wordSplits w).length : ℝ) * (B ^ 2 * ((wordSplits w).map (fun p => (G₂s p.2 y col) ^ 2)).sum) :=
                  mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg _)
              _ ≤ (2 ^ k : ℝ) * (B ^ 2 * ((wordSplits w).map (fun p => (G₂s p.2 y col) ^ 2)).sum) :=
                  mul_le_mul_of_nonneg_right hw_len_le hnonneg
              _ = (2 ^ k : ℝ) * B ^ 2 * ((wordSplits w).map (fun p => (G₂s p.2 y col) ^ 2)).sum := by ring
          have hsum_cols := Finset.sum_le_sum fun col (_ : col ∈ Finset.univ) => h2 col
          rw [← Finset.mul_sum] at hsum_cols
          calc (matrixJet A_R G₂s w y r) ^ 2
              ≤ d_ι * ∑ col : ι, (((wordSplits w).map (fun p => dirDerivWord p.1 (fun z => A_R z r col) y * G₂s p.2 y col)).sum) ^ 2 := by
                simpa [matrixJet, leibnizJet, d_ι] using h1
            _ ≤ d_ι * ((2 ^ k : ℝ) * B ^ 2 * ∑ col : ι, ((wordSplits w).map (fun p => (G₂s p.2 y col) ^ 2)).sum) :=
                mul_le_mul_of_nonneg_left hsum_cols (Nat.cast_nonneg _)
            _ = d_ι * (2 ^ k : ℝ) * B ^ 2 * ∑ col : ι, ((wordSplits w).map (fun p => (G₂s p.2 y col) ^ 2)).sum := by ring
        have hψ_bound : (dirDerivWord w (fun z => ψ (z 1)) y * c₀ r) ^ 2 ≤ B ^ 2 * (c₀ r) ^ 2 := by
          have hBψ : |dirDerivWord w (fun z => ψ (z 1)) y| ≤ B := (hB w (hmem_words w hw) y hyK).2.2
          have hsq : (dirDerivWord w (fun z => ψ (z 1)) y) ^ 2 ≤ B ^ 2 := by
            nlinarith [sq_abs (dirDerivWord w (fun z => ψ (z 1)) y), abs_nonneg (dirDerivWord w (fun z => ψ (z 1)) y)]
          rw [mul_pow]; exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
        have hsplit_add : ∀ col : ι,
            ((wordSplits w).map (fun p => (G₁ p.2 y col) ^ 2)).sum +
            ((wordSplits w).map (fun p => (G₂s p.2 y col) ^ 2)).sum =
            ((wordSplits w).map (fun p => (G₁ p.2 y col) ^ 2 + (G₂s p.2 y col) ^ 2)).sum := by
          intro col
          induction wordSplits w with
          | nil => simp
          | cons a t iht => simp only [List.map_cons, List.sum_cons]; linarith
        have hadd_cols : (∑ col : ι, ((wordSplits w).map (fun p => (G₁ p.2 y col) ^ 2)).sum) +
            (∑ col : ι, ((wordSplits w).map (fun p => (G₂s p.2 y col) ^ 2)).sum) =
            ∑ col : ι, ((wordSplits w).map (fun p => (G₁ p.2 y col) ^ 2 + (G₂s p.2 y col) ^ 2)).sum := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun col _ => hsplit_add col
        have hcomb : 3 * (d_ι * (2 ^ k : ℝ) * B ^ 2 *
              ∑ col : ι, ((wordSplits w).map (fun p => (G₁ p.2 y col) ^ 2)).sum) +
            3 * (d_ι * (2 ^ k : ℝ) * B ^ 2 *
              ∑ col : ι, ((wordSplits w).map (fun p => (G₂s p.2 y col) ^ 2)).sum) =
            3 * d_ι * (2 ^ k : ℝ) * B ^ 2 *
              ∑ col : ι, ((wordSplits w).map (fun p => (G₁ p.2 y col) ^ 2 + (G₂s p.2 y col) ^ 2)).sum := by
          rw [← hadd_cols]; ring
        linarith
      have hsum_r := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => hcomp r
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum] at hsum_r
      change frameNormSq (G_f w y) ≤ _ at hsum_r
      have hdom_eq : d_ι * (3 * d_ι * (2 ^ k : ℝ) * B ^ 2 *
          ∑ col : ι, ((wordSplits w).map (fun p => (G₁ p.2 y col) ^ 2 + (G₂s p.2 y col) ^ 2)).sum) +
          3 * B ^ 2 * frameNormSq c₀ = dom_w y := by
        dsimp only [dom_w]; ring
      rw [← hdom_eq]
      exact hsum_r
    have hmeas_w : AEStronglyMeasurable (fun y => frameNormSq (G_f w y)) (volume.restrict P) :=
      Finset.aestronglyMeasurable_sum _ fun r _ => hG_f_meas w hw r
    have hbound_ae : ∀ᵐ y ∂(volume.restrict P), ‖frameNormSq (G_f w y)‖ ≤ dom_w y := by
      filter_upwards [ae_restrict_mem hP_meas] with y hyP
      exact hpw y hyP
    have hint_w : IntegrableOn (fun y => frameNormSq (G_f w y)) P volume :=
      Integrable.mono' hdom_int hmeas_w hbound_ae
    refine ⟨hint_w, ?_⟩
    have hle := integral_mono_ae hint_w hdom_int (hbound_ae.mono fun y hy => le_trans (le_abs_self _) hy)
    rw [integral_add (hdom_sum_int.const_mul _) hconst_int, integral_mul_left,
      integral_finset_sum _ (fun col _ => (hdom_col col).1),
      setIntegral_const, smul_eq_mul, hvolP] at hle
    have hsum_col_le : (∑ col : ι, ∫ y in P,
        ((wordSplits w).map (fun p => (G₁ p.2 y col) ^ 2 + (G₂s p.2 y col) ^ 2)).sum) ≤
        d_ι * ((2 ^ k : ℝ) * ((2 + 12 * S) * (s₁ + s₂))) := by
      calc (∑ col : ι, ∫ y in P, ((wordSplits w).map (fun p => (G₁ p.2 y col) ^ 2 + (G₂s p.2 y col) ^ 2)).sum)
          ≤ ∑ _col : ι, (2 ^ k : ℝ) * ((2 + 12 * S) * (s₁ + s₂)) :=
            Finset.sum_le_sum fun col _ => (hdom_col col).2
        _ = d_ι * ((2 ^ k : ℝ) * ((2 + 12 * S) * (s₁ + s₂))) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcoeff_nn : 0 ≤ 3 * d_ι ^ 2 * (2 ^ k : ℝ) * B ^ 2 := by positivity
    have h1 := mul_le_mul_of_nonneg_left hsum_col_le hcoeff_nn
    have hc0_le : frameNormSq c₀ ≤ s₁ + s₂ := by linarith [hb₁.2.1, hb₂.1]
    have h2 : 6 * S * (3 * B ^ 2 * frameNormSq c₀) ≤ 3 * (6 * S) * B ^ 2 * (s₁ + s₂) := by
      have : 0 ≤ 3 * (6 * S) * B ^ 2 := by positivity
      nlinarith
    have hK_expand : 3 * d_ι ^ 2 * (2 ^ k : ℝ) * B ^ 2 * (d_ι * ((2 ^ k : ℝ) * ((2 + 12 * S) * (s₁ + s₂)))) +
        3 * (6 * S) * B ^ 2 * (s₁ + s₂) = K_word * (s₁ + s₂) := by
      simp only [K_word]; ring
    linarith
  -- Assemble the weighted integral on `P`
  let f : PlaneCoord → ι → ℝ := fun y r =>
    (∑ col : ι, A_L y r col * f₁ y col) +
    (∑ col : ι, A_R y r col * f₂ (seam a y) col) +
    ψ (y 1) * c₀ r
  have hf_ae_P : f =ᵐ[volume.restrict P] G_f [] :=
    ae_restrict_period_of_ae_restrict_strip (hG_f [] (Nat.zero_le k))
  have hjet0 : IntegrableOn (fun y => (pieceJets c f G_f y 0) ^ 2) P volume ∧
      (∫ y in P, (pieceJets c f G_f y 0) ^ 2) ≤ 2 * K_word * (s₁ + s₂) + 2 * (6 * S) * frameNormSq c := by
    have hdom0 : IntegrableOn (fun y => 2 * frameNormSq (G_f [] y) + 2 * frameNormSq c) P volume :=
      ((hG_f_bound [] (Nat.zero_le k)).1.const_mul 2).add (integrableOn_const.mpr (Or.inr hvolP_lt))
    have hmeas0 : AEStronglyMeasurable (fun y => (pieceJets c f G_f y 0) ^ 2) (volume.restrict P) := by
      have heq : (fun y => (pieceJets c f G_f y 0) ^ 2) =ᵐ[volume.restrict P]
          (fun y => ∑ r : ι, (G_f [] y r - c r) ^ 2) := by
        filter_upwards [hf_ae_P] with y hy
        rw [pieceJets_zero_sq, hy]; rfl
      refine AEStronglyMeasurable.congr ?_ heq.symm
      refine Finset.aestronglyMeasurable_sum _ fun r _ => ?_
      have hG0 : AEStronglyMeasurable (fun y => G_f [] y r) (volume.restrict P) := by
        rcases hG_f [0] hk with ⟨m, hm, hd⟩
        have heq0 := chartWeakCovWord_zero_ae_unique hU [] EventuallyEq.rfl (hG_f [] (Nat.zero_le k)) hm
        have heq0i : (fun x => G_f [] x r) =ᵐ[volume.restrict U] (fun x => m x r) :=
          heq0.mono fun x hx => congrFun hx r
        have hloc := locallyIntegrableOn_congr_ae ((chartWeakCovDeriv_zero_iff 0 m _).mp hd r).1 heq0i.symm
        have h1 := hloc.aestronglyMeasurable.mono_measure
          (Measure.restrict_mono (Set.inter_subset_right (s := P) (t := U)) le_rfl)
        have hP_eq : volume.restrict P = volume.restrict (P ∩ U) := by
          have hdiff : volume (P \ (P ∩ U)) = 0 := by
            refine measure_mono_null ?_ (volume_period_diff_strip (PieceKind.bubbleNeck S).region)
            intro y ⟨hp, hn⟩; exact ⟨hp, fun hu => hn ⟨hp, hu⟩⟩
          exact Measure.restrict_congr_set (ae_eq_set.mpr ⟨hdiff, by simp [Set.diff_eq_empty.mpr Set.inter_subset_left]⟩)
        rwa [hP_eq]
      exact (hG0.sub aestronglyMeasurable_const).pow 2
    have hbound0 : ∀ᵐ y ∂(volume.restrict P),
        ‖(pieceJets c f G_f y 0) ^ 2‖ ≤ 2 * frameNormSq (G_f [] y) + 2 * frameNormSq c := by
      filter_upwards [hf_ae_P] with y hy
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), pieceJets_zero_sq, hy]
      have hpw : frameNormSq (G_f [] y - c) ≤ 2 * frameNormSq (G_f [] y) + 2 * frameNormSq c := by
        simp only [frameNormSq, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun r _ => by nlinarith [sq_nonneg (G_f [] y r + c r)]
      exact hpw
    have hint0 : IntegrableOn (fun y => (pieceJets c f G_f y 0) ^ 2) P volume :=
      Integrable.mono' hdom0 hmeas0 hbound0
    refine ⟨hint0, ?_⟩
    have hle := integral_mono_ae hint0 hdom0 (hbound0.mono fun y hy => le_trans (le_abs_self _) hy)
    rw [integral_add ((hG_f_bound [] (Nat.zero_le k)).1.const_mul 2)
        (integrableOn_const.mpr (Or.inr hvolP_lt)),
      integral_mul_left, setIntegral_const, smul_eq_mul, hvolP] at hle
    linarith [(hG_f_bound [] (Nat.zero_le k)).2]
  have hjet_succ : ∀ l : ℕ, l + 1 ≤ k →
      IntegrableOn (fun y => (pieceJets c f G_f y (l + 1)) ^ 2) P volume ∧
      (∫ y in P, (pieceJets c f G_f y (l + 1)) ^ 2) ≤ (2 ^ k : ℝ) * (K_word * (s₁ + s₂)) := by
    intro l hl
    have heq : (fun y => (pieceJets c f G_f y (l + 1)) ^ 2) =
        fun y => ∑ u : Fin (l + 1) → Fin 2, frameNormSq (G_f (List.ofFn u) y) := by
      ext y; rw [pieceJets_succ_sq]; rfl
    rw [heq]
    have hterm : ∀ u : Fin (l + 1) → Fin 2,
        IntegrableOn (fun y => frameNormSq (G_f (List.ofFn u) y)) P volume ∧
        (∫ y in P, frameNormSq (G_f (List.ofFn u) y)) ≤ K_word * (s₁ + s₂) :=
      fun u => hG_f_bound (List.ofFn u) (by simp [hl])
    have hint_s : IntegrableOn (fun y => ∑ u : Fin (l + 1) → Fin 2, frameNormSq (G_f (List.ofFn u) y)) P volume :=
      integrable_finset_sum _ fun u _ => (hterm u).1
    refine ⟨hint_s, ?_⟩
    rw [integral_finset_sum _ fun u _ => (hterm u).1]
    have hcard : ((Finset.univ : Finset (Fin (l + 1) → Fin 2)).card : ℝ) ≤ (2 ^ k : ℝ) := by
      simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) hl
    have hnn : 0 ≤ K_word * (s₁ + s₂) := mul_nonneg hK_word_nn (add_nonneg hb₁.1 hb₂.1)
    calc (∑ u : Fin (l + 1) → Fin 2, ∫ y in P, frameNormSq (G_f (List.ofFn u) y))
        ≤ ∑ _u : Fin (l + 1) → Fin 2, K_word * (s₁ + s₂) :=
          Finset.sum_le_sum fun u _ => (hterm u).2
      _ = ((Finset.univ : Finset (Fin (l + 1) → Fin 2)).card : ℝ) * (K_word * (s₁ + s₂)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 ^ k : ℝ) * (K_word * (s₁ + s₂)) := mul_le_mul_of_nonneg_right hcard hnn
  have hsum_unw : IntegrableOn (fun y => ∑ l ∈ Finset.range (k + 1), (pieceJets c f G_f y l) ^ 2) P volume ∧
      (∫ y in P, ∑ l ∈ Finset.range (k + 1), (pieceJets c f G_f y l) ^ 2) ≤
        2 * (6 * S) * frameNormSq c + (2 + (k : ℝ) * (2 ^ k : ℝ)) * K_word * (s₁ + s₂) := by
    have hterm_all : ∀ l ∈ Finset.range (k + 1),
        IntegrableOn (fun y => (pieceJets c f G_f y l) ^ 2) P volume := by
      intro l hl
      cases l with
      | zero => exact hjet0.1
      | succ l' => exact (hjet_succ l' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))).1
    have hint_all : IntegrableOn (fun y => ∑ l ∈ Finset.range (k + 1), (pieceJets c f G_f y l) ^ 2) P volume :=
      integrable_finset_sum _ hterm_all
    refine ⟨hint_all, ?_⟩
    rw [integral_finset_sum _ hterm_all, Finset.sum_range_succ']
    have hsucc_sum : (∑ l ∈ Finset.range k, ∫ y in P, (pieceJets c f G_f y (l + 1)) ^ 2) ≤
        (k : ℝ) * ((2 ^ k : ℝ) * (K_word * (s₁ + s₂))) := by
      calc (∑ l ∈ Finset.range k, ∫ y in P, (pieceJets c f G_f y (l + 1)) ^ 2)
          ≤ ∑ _l ∈ Finset.range k, (2 ^ k : ℝ) * (K_word * (s₁ + s₂)) :=
            Finset.sum_le_sum fun l hl => (hjet_succ l (Nat.succ_le_of_lt (Finset.mem_range.mp hl))).2
        _ = (k : ℝ) * ((2 ^ k : ℝ) * (K_word * (s₁ + s₂))) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    linarith [hjet0.2]
  -- Multiply by the bounded weight `exp (2 * δ * distance y) ≤ W` on `P`
  have hdist_le : ∀ y ∈ P, Real.exp (2 * δ * (PieceKind.bubbleNeck S).region.distance y) ≤ W := by
    intro y hyP
    apply Real.exp_le_exp.mpr
    have h1 : (PieceKind.bubbleNeck S).region.distance y ≤ 3 * S := by
      simp only [PieceKind.region, CylinderRegion.distance, sub_zero]
      rcases le_total (y 1) (3 * S) with h | h
      · exact (min_le_left _ _).trans h
      · exact (min_le_right _ _).trans (by linarith)
    nlinarith
  have hweight_cont : Continuous (fun y : PlaneCoord =>
      Real.exp (2 * δ * (PieceKind.bubbleNeck S).region.distance y)) := by
    have h1 : Continuous (fun y : PlaneCoord => y 1) :=
      ContinuousLinearMap.continuous (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
    exact Real.continuous_exp.comp (continuous_const.mul ((h1.sub continuous_const).min (continuous_const.sub h1)))
  have hweight_meas : AEStronglyMeasurable (fun y =>
      (∑ l ∈ Finset.range (k + 1), (pieceJets c f G_f y l) ^ 2) *
        Real.exp (2 * δ * (PieceKind.bubbleNeck S).region.distance y)) (volume.restrict P) :=
    hsum_unw.1.aestronglyMeasurable.mul hweight_cont.aestronglyMeasurable
  have hweight_bound : ∀ᵐ y ∂(volume.restrict P),
      ‖(∑ l ∈ Finset.range (k + 1), (pieceJets c f G_f y l) ^ 2) *
        Real.exp (2 * δ * (PieceKind.bubbleNeck S).region.distance y)‖ ≤
      W * (∑ l ∈ Finset.range (k + 1), (pieceJets c f G_f y l) ^ 2) := by
    filter_upwards [ae_restrict_mem hP_meas] with y hyP
    have hnn : 0 ≤ ∑ l ∈ Finset.range (k + 1), (pieceJets c f G_f y l) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hnn (Real.exp_pos _).le)]
    calc (∑ l ∈ Finset.range (k + 1), (pieceJets c f G_f y l) ^ 2) *
          Real.exp (2 * δ * (PieceKind.bubbleNeck S).region.distance y)
        ≤ (∑ l ∈ Finset.range (k + 1), (pieceJets c f G_f y l) ^ 2) * W :=
          mul_le_mul_of_nonneg_left (hdist_le y hyP) hnn
      _ = W * (∑ l ∈ Finset.range (k + 1), (pieceJets c f G_f y l) ^ 2) := mul_comm _ _
  have hfin_w : IntegrableOn (fun y =>
      (∑ l ∈ Finset.range (k + 1), (pieceJets c f G_f y l) ^ 2) *
        Real.exp (2 * δ * (PieceKind.bubbleNeck S).region.distance y)) P volume :=
    Integrable.mono' (hsum_unw.1.const_mul W) hweight_meas hweight_bound
  refine ⟨frameNormSq c + weightedIntegral (volume.restrict P) k δ
      (PieceKind.bubbleNeck S).region.distance (pieceJets c f G_f),
    ⟨G_f, hG_f, hfin_w, rfl⟩, ?_⟩
  have hint_le := integral_mono_ae hfin_w (hsum_unw.1.const_mul W)
    (hweight_bound.mono fun y hy => le_trans (le_abs_self _) hy)
  rw [integral_mul_left] at hint_le
  have hW_nn : 0 ≤ W := (Real.exp_pos _).le
  have h1 : W * (∫ y in P, ∑ l ∈ Finset.range (k + 1), (pieceJets c f G_f y l) ^ 2) ≤
      W * (2 * (6 * S) * frameNormSq c + (2 + (k : ℝ) * (2 ^ k : ℝ)) * K_word * (s₁ + s₂)) :=
    mul_le_mul_of_nonneg_left hsum_unw.2 hW_nn
  have h2 : 2 * (6 * S) * frameNormSq c + (2 + (k : ℝ) * (2 ^ k : ℝ)) * K_word * (s₁ + s₂) ≤
      (2 * (6 * S) + (2 + (k : ℝ) * (2 ^ k : ℝ)) * K_word) * (frameNormSq c + s₁ + s₂) := by
    have ha : 0 ≤ 2 * (6 * S) := by positivity
    have hb : 0 ≤ (2 + (k : ℝ) * (2 ^ k : ℝ)) * K_word := by positivity
    have hc_nn : 0 ≤ frameNormSq c := frameNormSq_nonneg c
    have hs_nn : 0 ≤ s₁ + s₂ := add_nonneg hb₁.1 hb₂.1
    nlinarith
  have h3 : W * (2 * (6 * S) * frameNormSq c + (2 + (k : ℝ) * (2 ^ k : ℝ)) * K_word * (s₁ + s₂)) ≤
      C * (frameNormSq c + s₁ + s₂) := by
    simpa [C, mul_assoc] using mul_le_mul_of_nonneg_left h2 hW_nn
  unfold weightedIntegral
  linarith

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert

