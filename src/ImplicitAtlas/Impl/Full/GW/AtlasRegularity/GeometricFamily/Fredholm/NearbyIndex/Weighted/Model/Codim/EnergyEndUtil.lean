import Mathlib
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Codim.EnergyPieces
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Limits.WeakCalc
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.SameStage.EllipticBootstrapCore

/-!
# Cylindrical End Weak-Derivative & Exponential-Leibniz Helpers

Provides translation invariance of `IsEndSobolev`, conversion from `HasEndWeakJet` to `HasCovJet`,
and pointwise exponential-weight bounds for `Limits.leibR` used by `EnergyEnd.lean`.
-/

noncomputable section

open scoped Manifold ContDiff Topology ENNReal BigOperators
open MeasureTheory Set Metric Topology Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces (degree degree_length degree_mem derive_iff)
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Limits (leibR pd prof contDiff_prof pd_prof)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.SameStage
  (chartWeakDeriv_comm)

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Codim

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

/-! ### 1. Translation invariance of weak derivatives and `IsEndSobolev` -/

lemma locallyIntegrableOn_comp_add_right {U V : Set PlaneCoord} (hV : IsOpen V) (v : PlaneCoord)
    (hUV : ∀ x ∈ U, x + v ∈ V) {f : PlaneCoord → ℝ} (hf : LocallyIntegrableOn f V volume) :
    LocallyIntegrableOn (fun x => f (x + v)) U volume := by
  intro x hx
  obtain ⟨r, hr, hcb⟩ := (Metric.nhds_basis_closedBall (x := x + v)).mem_iff.mp
    (hV.mem_nhds (hUV x hx))
  have hint_cb : IntegrableOn f (closedBall (x + v) r) volume :=
    hf.integrableOn_compact_subset hcb (isCompact_closedBall (x + v) r)
  have hpre : (fun z : PlaneCoord => z + v) ⁻¹' closedBall (x + v) r = closedBall x r := by
    ext z; simp [Metric.mem_closedBall, dist_eq_norm]
  have hint_x : IntegrableOn (fun z => f (z + v)) (closedBall x r) volume := by
    rw [← hpre]
    exact (measurePreserving_add_right volume v).integrableOn_comp_preimage
      (Homeomorph.addRight v).measurableEmbedding |>.mpr hint_cb
  exact ⟨closedBall x r, nhdsWithin_le_nhds (closedBall_mem_nhds x hr), hint_x⟩

lemma chartWeakDeriv_translate {U V : Set PlaneCoord} (hV : IsOpen V) (v : PlaneCoord)
    (hUV : ∀ x ∈ U, x + v ∈ V) {d : PlaneCoord} {f g : PlaneCoord → ℝ}
    (h : chartWeakDeriv V d f g) :
    chartWeakDeriv U d (fun x => f (x + v)) (fun x => g (x + v)) := by
  refine ⟨locallyIntegrableOn_comp_add_right hV v hUV h.1,
    locallyIntegrableOn_comp_add_right hV v hUV h.2.1, fun φ hφ => ?_⟩
  let ψ : PlaneCoord → ℝ := fun y => φ (y - v)
  have hsupp : Function.support ψ = (fun x => x + v) '' Function.support φ := by
    ext y; constructor
    · intro hy; exact ⟨y - v, hy, sub_add_cancel y v⟩
    · rintro ⟨x, hx, rfl⟩; simpa [ψ] using hx
  have htsupp : tsupport ψ = (fun x => x + v) '' tsupport φ := by
    change closure (Function.support ψ) = (Homeomorph.addRight v) '' closure (Function.support φ)
    rw [hsupp]
    exact ((Homeomorph.addRight v).image_closure (Function.support φ)).symm
  have hψ : IsChartTestFunction V ψ := by
    refine ⟨fun m => (hφ.1 m).comp (contDiff_id.sub contDiff_const), ?_, ?_⟩
    · rw [HasCompactSupport, htsupp]
      exact hφ.2.1.image (continuous_add_right v)
    · rw [htsupp]
      rintro _ ⟨x, hx, rfl⟩
      exact hUV x (hφ.2.2 hx)
  have hfderiv : ∀ x : PlaneCoord, fderiv ℝ ψ (x + v) d = fderiv ℝ φ x d := fun x => by
    have h1 : HasFDerivAt (fun y : PlaneCoord => y - v)
        (ContinuousLinearMap.id ℝ PlaneCoord) (x + v) := (hasFDerivAt_id (x + v)).sub_const v
    have h2 : HasFDerivAt φ (fderiv ℝ φ x) ((x + v) - v) := by
      simpa [add_sub_cancel_right] using ((hφ.1 1).differentiable le_rfl x).hasFDerivAt
    have h3 : HasFDerivAt ψ ((fderiv ℝ φ x).comp (ContinuousLinearMap.id ℝ PlaneCoord)) (x + v) :=
      h2.comp (x + v) h1
    rw [h3.fderiv]
    simp
  have h1 : (∫ x in U, f (x + v) * (fderiv ℝ φ x) d) = ∫ x, f (x + v) * (fderiv ℝ φ x) d := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    have hnx : x ∉ tsupport φ := fun hmem => hx (hφ.2.2 hmem)
    have h0 : fderiv ℝ φ x = 0 := by
      have hopen : IsOpen (tsupport φ)ᶜ := (isClosed_tsupport φ).isOpen_compl
      have hev : φ =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := Filter.eventually_of_mem (hopen.mem_nhds hnx) fun z hz =>
        image_eq_zero_of_nmem_tsupport hz
      rw [hev.fderiv_eq, fderiv_const]; rfl
    simp [h0]
  have h2 : (∫ y in V, f y * (fderiv ℝ ψ y) d) = ∫ y, f y * (fderiv ℝ ψ y) d := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
    have hny : y ∉ tsupport ψ := fun hmem => hy (hψ.2.2 hmem)
    have h0 : fderiv ℝ ψ y = 0 := by
      have hopen : IsOpen (tsupport ψ)ᶜ := (isClosed_tsupport ψ).isOpen_compl
      have hev : ψ =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) := Filter.eventually_of_mem (hopen.mem_nhds hny) fun z hz =>
        image_eq_zero_of_nmem_tsupport hz
      rw [hev.fderiv_eq, fderiv_const]; rfl
    simp [h0]
  have h3 : (∫ x in U, g (x + v) * φ x) = ∫ x, g (x + v) * φ x := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    rw [image_eq_zero_of_nmem_tsupport (fun hmem => hx (hφ.2.2 hmem)), mul_zero]
  have h4 : (∫ y in V, g y * ψ y) = ∫ y, g y * ψ y := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
    rw [image_eq_zero_of_nmem_tsupport (fun hmem => hy (hψ.2.2 hmem)), mul_zero]
  rw [h1, h3]
  have hl : (∫ x, f (x + v) * (fderiv ℝ φ x) d) = ∫ y, f y * (fderiv ℝ ψ y) d := by
    have heq : (fun x => f (x + v) * (fderiv ℝ φ x) d) =
        fun x => f (x + v) * (fderiv ℝ ψ (x + v)) d := by
      funext x; rw [hfderiv x]
    rw [heq]
    exact MeasureTheory.integral_add_right_eq_self (fun y => f y * (fderiv ℝ ψ y) d) v
  have hr : (∫ x, g (x + v) * φ x) = ∫ y, g y * ψ y := by
    have heq : (fun x => g (x + v) * φ x) = fun x => g (x + v) * ψ (x + v) := by
      funext x; simp [ψ]
    rw [heq]
    exact MeasureTheory.integral_add_right_eq_self (fun y => g y * ψ y) v
  rw [hl, hr, ← h2, ← h4]
  exact h.2.2 ψ hψ

lemma chartWeakDerivWord_translate {U V : Set PlaneCoord} (hU : IsOpen U) (hV : IsOpen V)
    (v : PlaneCoord) (hUV : ∀ x ∈ U, x + v ∈ V) :
    ∀ (w : List PlaneCoord) {f g : PlaneCoord → ℝ},
      chartWeakDerivWord V w f g →
      chartWeakDerivWord U w (fun x => f (x + v)) (fun x => g (x + v))
  | [], f, g, h => by
    change f =ᵐ[volume.restrict V] g at h
    change (fun x => f (x + v)) =ᵐ[volume.restrict U] (fun x => g (x + v))
    rw [Filter.EventuallyEq, ae_restrict_iff' hV.measurableSet] at h
    rw [Filter.EventuallyEq, ae_restrict_iff' hU.measurableSet]
    have hcomp := (measurePreserving_add_right volume v).quasiMeasurePreserving.ae h
    filter_upwards [hcomp] with x hx hxU
    exact hx (hUV x hxU)
  | d :: w, f, g, ⟨h', hw, hd⟩ =>
    ⟨fun x => h' (x + v), chartWeakDerivWord_translate hU hV v hUV w hw,
      chartWeakDeriv_translate hV v hUV hd⟩

lemma isEndSobolev_shift_vert {k : ℕ} (n : ℕ) {f : PlaneCoord → ℝ}
    (hf : IsEndSobolev (.positive 1) k f) :
    IsEndSobolev (.positive 1) k (fun y => f (y + (n : ℝ) • planeDir 1)) ∧
      endSobolevNorm (.positive 1) k (fun y => f (y + (n : ℝ) • planeDir 1)) ≤
        endSobolevNorm (.positive 1) k f := by
  let v : PlaneCoord := (n : ℝ) • planeDir 1
  have hv0 : v 0 = 0 := by simp [v, planeDir, EuclideanSpace.single_apply]
  have hv1 : v 1 = (n : ℝ) := by simp [v, planeDir, EuclideanSpace.single_apply]
  have hstrip : ∀ y ∈ (CylinderRegion.positive 1).strip, y + v ∈ (CylinderRegion.positive 1).strip := by
    intro y hy
    change 1 < (y + v) 1
    simp only [PiLp.add_apply, hv1]
    linarith [show 1 < y 1 from hy, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hper_sub : (fun y => y + v) '' (CylinderRegion.positive 1).period ⊆
      (CylinderRegion.positive 1).period := by
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · simp only [PiLp.add_apply, hv0, add_zero]; exact hy.1
    · simp only [PiLp.add_apply, hv0, add_zero]; exact hy.2.1
    · simp only [PiLp.add_apply, hv1]
      linarith [show 1 ≤ y 1 from hy.2.2, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hper : IsEndPeriodic (.positive 1) (fun y => f (y + v)) := by
    have h1 := (ae_restrict_iff' (CylinderRegion.positive 1).isOpen_strip.measurableSet).mp hf.1
    rw [IsEndPeriodic, ae_restrict_iff' (CylinderRegion.positive 1).isOpen_strip.measurableSet]
    filter_upwards [(measurePreserving_add_right volume v).quasiMeasurePreserving.ae h1] with y hy hyS
    have heq : y + planeDir 0 + v = y + v + planeDir 0 := by abel
    rw [heq]
    exact hy (hstrip y hyS)
  have hjet : ∀ G, HasEndWeakJet (.positive 1) k f G →
      HasEndWeakJet (.positive 1) k (fun y => f (y + v)) (fun ab y => G ab (y + v)) ∧
        endJetNormPow (.positive 1) k (fun ab y => G ab (y + v)) ≤
          endJetNormPow (.positive 1) k G := by
    intro G hG
    have hle : ∀ ab ∈ chartMultiIndices k,
        ∫⁻ y in (CylinderRegion.positive 1).period, (‖G ab (y + v)‖₊ : ℝ≥0∞) ^ (2 : ℝ) ≤
          ∫⁻ y in (CylinderRegion.positive 1).period, (‖G ab y‖₊ : ℝ≥0∞) ^ (2 : ℝ) := by
      intro ab _
      have heq : ∫⁻ y in (CylinderRegion.positive 1).period, (‖G ab (y + v)‖₊ : ℝ≥0∞) ^ (2 : ℝ) =
          ∫⁻ z in (fun y => y + v) '' (CylinderRegion.positive 1).period,
            (‖G ab z‖₊ : ℝ≥0∞) ^ (2 : ℝ) := by
        have hpre : (fun y => y + v) ⁻¹' ((fun y => y + v) '' (CylinderRegion.positive 1).period) =
            (CylinderRegion.positive 1).period :=
          Set.preimage_image_eq _ (Homeomorph.addRight v).injective
        conv_lhs => rw [← hpre]
        exact (measurePreserving_add_right volume v).setLIntegral_comp_preimage_emb
          (Homeomorph.addRight v).measurableEmbedding
          (fun z => (‖G ab z‖₊ : ℝ≥0∞) ^ (2 : ℝ)) _
      rw [heq]
      exact lintegral_mono_set hper_sub
    refine ⟨fun ab hab => ⟨chartWeakDerivWord_translate
        (CylinderRegion.positive 1).isOpen_strip (CylinderRegion.positive 1).isOpen_strip
        v hstrip _ (hG ab hab).1, lt_of_le_of_lt (hle ab hab) (hG ab hab).2⟩,
      Finset.sum_le_sum hle⟩
  obtain ⟨G₀, hG₀⟩ := hf.2
  refine ⟨⟨hper, _, (hjet G₀ hG₀).1⟩, ?_⟩
  unfold endSobolevNorm
  have hfin : (⨅ G, ⨅ (_ : HasEndWeakJet (.positive 1) k f G),
      endJetNormPow (.positive 1) k G) ^ (1 / 2 : ℝ) ≠ ⊤ := by
    refine ne_of_lt (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ne_of_lt ?_))
    refine lt_of_le_of_lt (iInf₂_le G₀ hG₀) ?_
    exact ENNReal.sum_lt_top.mpr fun ab hab => (hG₀ ab hab).2
  refine ENNReal.toReal_mono hfin (ENNReal.rpow_le_rpow ?_ (by norm_num))
  refine le_iInf₂ fun G hG => ?_
  exact (iInf₂_le (fun ab y => G ab (y + v)) (hjet G hG).1).trans (hjet G hG).2

/-! ### 2. Converting `HasEndWeakJet` to `HasCovJet` -/

lemma locallyIntegrableOn_congr_ae {U : Set PlaneCoord} {f₁ f₂ : PlaneCoord → ℝ}
    (h : LocallyIntegrableOn f₁ U volume) (hf : f₁ =ᵐ[volume.restrict U] f₂) :
    LocallyIntegrableOn f₂ U volume := fun x hx => by
  obtain ⟨s, hs, hint⟩ := h x hx
  exact ⟨s ∩ U, Filter.inter_mem hs self_mem_nhdsWithin,
    (hint.mono_set Set.inter_subset_left).congr
      (ae_restrict_of_ae_restrict_of_subset Set.inter_subset_right hf)⟩

private lemma chartWeakDeriv_congr {U : Set PlaneCoord} {d : PlaneCoord}
    {f₁ f₂ g₁ g₂ : PlaneCoord → ℝ} (h : chartWeakDeriv U d f₁ g₁)
    (hf : f₁ =ᵐ[volume.restrict U] f₂) (hg : g₁ =ᵐ[volume.restrict U] g₂) :
    chartWeakDeriv U d f₂ g₂ :=
  ⟨locallyIntegrableOn_congr_ae h.1 hf, locallyIntegrableOn_congr_ae h.2.1 hg, fun φ hφ => by
    have h1 := integral_congr_ae (hf.mono fun x hx =>
      show f₁ x * (fderiv ℝ φ x) d = f₂ x * (fderiv ℝ φ x) d by rw [hx])
    have h2 := integral_congr_ae (hg.mono fun x hx =>
      show g₁ x * φ x = g₂ x * φ x by rw [hx])
    rw [← h1, ← h2]; exact h.2.2 φ hφ⟩

lemma endWeakJet_to_hasCovJet {ι : Type} [Fintype ι] {r : CylinderRegion} {k : ℕ}
    {f : PlaneCoord → ι → ℝ} {G : ι → ℕ × ℕ → PlaneCoord → ℝ}
    (hG : ∀ i, HasEndWeakJet r k (fun y => f y i) (G i)) :
    HasCovJet r.strip 0 k f (fun w y i => G i (degree w) y) := by
  have hU := r.isOpen_strip
  have hmem : ∀ a b, a + b ≤ k → (a, b) ∈ chartMultiIndices k := fun a b hab => by
    simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
  have hstep : ∀ (i : ι) (a b : ℕ), a + b < k →
      chartWeakDeriv r.strip (planeDir 0) (G i (a, b)) (G i (a + 1, b)) ∧
      chartWeakDeriv r.strip (planeDir 1) (G i (a, b)) (G i (a, b + 1)) := by
    intro i a b hab
    have h0 : ∀ a' b', a' + b' < k →
        chartWeakDeriv r.strip (planeDir 0) (G i (a', b')) (G i (a' + 1, b')) := by
      intro a' b' h'
      have hs := (hG i (a' + 1, b') (hmem (a' + 1) b' (by omega))).1
      change ∃ h, chartWeakDerivWord r.strip (chartDirectionWord (a', b')) (fun y => f y i) h ∧
        chartWeakDeriv r.strip (planeDir 0) h (G i (a' + 1, b')) at hs
      obtain ⟨h, hh, hd⟩ := hs
      have hae := weakWordUnique_ae r.strip hU (chartDirectionWord (a', b'))
        (fun y => f y i) (fun y => f y i) h (G i (a', b')) EventuallyEq.rfl hh
        (hG i (a', b') (hmem a' b' (by omega))).1
      exact chartWeakDeriv_congr hd hae EventuallyEq.rfl
    refine ⟨h0 a b hab, ?_⟩
    induction a with
    | zero =>
      have hs := (hG i (0, b + 1) (hmem 0 (b + 1) (by omega))).1
      change ∃ h, chartWeakDerivWord r.strip (chartDirectionWord (0, b)) (fun y => f y i) h ∧
        chartWeakDeriv r.strip (planeDir 1) h (G i (0, b + 1)) at hs
      obtain ⟨h, hh, hd⟩ := hs
      have hae := weakWordUnique_ae r.strip hU (chartDirectionWord (0, b))
        (fun y => f y i) (fun y => f y i) h (G i (0, b)) EventuallyEq.rfl hh
        (hG i (0, b) (hmem 0 b (by omega))).1
      exact chartWeakDeriv_congr hd hae EventuallyEq.rfl
    | succ a ih =>
      exact chartWeakDeriv_comm (ih (by omega)) (h0 a b (by omega)) (h0 a (b + 1) (by omega))
  intro w hw
  induction w with
  | nil =>
    have hh : ∀ᵐ y ∂volume.restrict r.strip, ∀ i, f y i = G i (degree []) y :=
      ae_all_iff.mpr fun i => (hG i _ (degree_mem hw)).1
    exact hh.mono fun _ hy => funext hy
  | cons d w ih =>
    have hw' : w.length < k := hw
    refine ⟨fun y i => G i (degree w) y, ih hw'.le, derive_iff.mpr ?_⟩
    intro i
    have hs := hstep i (degree w).1 (degree w).2 (by rw [degree_length]; omega)
    fin_cases d
    · exact hs.1
    · exact hs.2

/-! ### 3. Pointwise exponential-weight bound for `Limits.leibR` -/

lemma leibR_zero_chi {ι : Type} (r : List (Fin 2)) (J : List (Fin 2) → PlaneCoord → ι → ℝ)
    (y : PlaneCoord) (i : ι) :
    leibR r (fun _ => 0) J y i = 0 := by
  induction r generalizing J with
  | nil => simp [leibR]
  | cons d r ih =>
    have hpd : pd d (fun _ : PlaneCoord => (0 : ℝ)) = fun _ => 0 := by funext z; simp [pd]
    simp [leibR, hpd, ih]

lemma leibR_prof_exp_bound {ι : Type} (δ : ℝ) (hδ : 0 ≤ δ) :
    ∀ (r : List (Fin 2)) (a : ℝ) (J : List (Fin 2) → PlaneCoord → ι → ℝ)
      (y : PlaneCoord) (i : ι) (B : ℝ),
      0 ≤ B → (∀ w : List (Fin 2), w.length ≤ r.length → |J w y i| ≤ B) →
      |leibR r (prof (fun t => a * Real.exp (-δ * t)) 1) J y i| ≤
        |a| * (1 + δ) ^ r.length * Real.exp (-δ * (y 1 - 1)) * B
  | [], a, J, y, i, B, _, hB => by
    simp only [leibR, prof, List.length_nil, pow_zero, mul_one, abs_mul,
      abs_of_pos (Real.exp_pos _)]
    have h1 := hB [] le_rfl
    have h2 : 0 ≤ |a| * Real.exp (-δ * (y 1 - 1)) := mul_nonneg (abs_nonneg a) (Real.exp_pos _).le
    calc |a| * Real.exp (-δ * (y 1 - 1)) * |J [] y i|
        ≤ |a| * Real.exp (-δ * (y 1 - 1)) * B := mul_le_mul_of_nonneg_left h1 h2
  | d :: r, a, J, y, i, B, hB0, hB => by
    have hsm : ContDiff ℝ ∞ (fun t : ℝ => a * Real.exp (-δ * t)) :=
      contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
    have h1 := leibR_prof_exp_bound δ hδ r a (fun w => J (w ++ [d])) y i B hB0
      (fun w hw => hB (w ++ [d]) (by simpa using hw))
    have h2 : |leibR r (pd d (prof (fun t => a * Real.exp (-δ * t)) 1)) J y i| ≤
        δ * |a| * (1 + δ) ^ r.length * Real.exp (-δ * (y 1 - 1)) * B := by
      rw [pd_prof hsm 1 d]
      split_ifs with hd
      · have hderiv : deriv (fun t : ℝ => a * Real.exp (-δ * t)) =
            fun t => (-δ * a) * Real.exp (-δ * t) := by
          funext t
          have hd1 : HasDerivAt (fun s : ℝ => -δ * s) (-δ) t := by
            simpa using (hasDerivAt_id t).const_mul (-δ)
          have hd2 : HasDerivAt (fun s : ℝ => Real.exp (-δ * s))
              (Real.exp (-δ * t) * (-δ)) t := hd1.exp
          have hd3 := hd2.const_mul a
          rw [hd3.deriv]; ring
        rw [hderiv]
        have hb := leibR_prof_exp_bound δ hδ r (-δ * a) J y i B hB0
          (fun w hw => hB w (le_trans hw (by simp)))
        rwa [abs_mul, abs_neg, abs_of_nonneg hδ] at hb
      · rw [leibR_zero_chi, abs_zero]
        positivity
    simp only [leibR, List.length_cons, pow_succ]
    exact (abs_add _ _).trans (by nlinarith)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Codim
