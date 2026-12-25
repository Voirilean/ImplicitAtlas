import Mathlib
import ImplicitAtlas.Specs.Full.EL.NormalizedSobolev
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.SectionExp.Comp.Embed
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.SectionExp.Comp.Jet
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionExp.Product.Hoelder.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionExp.Product.Leibniz.Convergence
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization.Extension.Basic

/-!
# The composition bound `z ↦ Φ (·, z ·)` in `W^{k,p}`, `kp > 2`

Cut `Φ` off to a compactly supported smooth `Φ'`, mollify `z`, bound every term of the chain
rule by the Sobolev embedding and Hölder, and pass to the limit.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.SectionExp.Comp

open MeasureTheory Filter Metric Set
open scoped ENNReal NNReal Topology ContDiff Manifold
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.RieszKernel
  (chartWordDeriv chartWordDeriv_eq_iteratedFDeriv)
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.Mollifier
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Mollified
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionExp.Product
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization
  (extClassical_weak)

/-- Smooth compactly supported replacement of `Φ` near the compact set `Q`. -/
theorem cutoff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω Q : Set E} (hΩ : IsOpen Ω) (hQ : IsCompact Q) (hQΩ : Q ⊆ Ω) (Φ : E → ℝ)
    (hΦ : ∀ r : ℕ, ContDiffOn ℝ r Φ Ω) :
    ∃ Φ' : E → ℝ, ContDiff ℝ ∞ Φ' ∧ HasCompactSupport Φ' ∧ ∀ z ∈ Q, Φ' z = Φ z := by
  obtain ⟨δ, hδ, hsub⟩ := hQ.exists_cthickening_subset_open hΩ hQΩ
  have hd : Disjoint (thickening δ Q)ᶜ (cthickening (δ / 2) Q) :=
    disjoint_compl_left_iff_subset.2 (cthickening_subset_thickening' hδ (half_lt_self hδ) Q)
  obtain ⟨f, hf0, hf1, -⟩ := exists_smooth_zero_one_of_isClosed
    (modelWithCornersSelf ℝ E) (M := E) isOpen_thickening.isClosed_compl
    isClosed_cthickening hd
  have hts : tsupport (f : E → ℝ) ⊆ cthickening δ Q := by
    refine closure_minimal (fun y hy => ?_) isClosed_cthickening
    refine thickening_subset_cthickening _ _ (by_contra fun h => hy ?_)
    exact hf0 h
  have hf : ContDiff ℝ ∞ (f : E → ℝ) := f.contMDiff.contDiff
  have hfc : HasCompactSupport (f : E → ℝ) :=
    IsCompact.of_isClosed_subset hQ.cthickening (isClosed_tsupport _) hts
  refine ⟨fun z => f z * Φ z, ?_, ?_, fun z hz => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ Ω
    · exact hf.contDiffAt.mul ((contDiffOn_infty.2 hΦ).contDiffAt (hΩ.mem_nhds hz))
    · have hn : z ∉ tsupport (f : E → ℝ) := fun h => hz (hsub (hts h))
      have hnh := (isClosed_tsupport (f : E → ℝ)).isOpen_compl.mem_nhds hn
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hnh] with y hy
      have h0 : f y = 0 := image_eq_zero_of_nmem_tsupport hy
      simp [h0]
  · exact hfc.mul_right
  · have h1 : f z = 1 :=
      hf1 (thickening_subset_cthickening _ _ (self_subset_thickening (half_pos hδ) Q hz))
    show f z * Φ z = Φ z
    rw [h1, one_mul]

theorem derivative_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : E → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (hc : HasCompactSupport Φ) :
    ∃ Bd : ℕ → ℝ, (∀ n, 0 ≤ Bd n) ∧ ∀ n y, ‖iteratedFDeriv ℝ n Φ y‖ ≤ Bd n := by
  have h : ∀ r : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ y, ‖iteratedFDeriv ℝ r Φ y‖ ≤ C := by
    intro r
    have hcont : Continuous (iteratedFDeriv ℝ r Φ) :=
      hΦ.continuous_iteratedFDeriv (by exact_mod_cast le_top)
    obtain ⟨C, hC⟩ := hc.isCompact.exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨max C 0, le_max_right _ _, fun y => ?_⟩
    by_cases hy : y ∈ tsupport Φ
    · exact (hC y hy).trans (le_max_left _ _)
    · have h0 : iteratedFDeriv ℝ r Φ y = 0 := by
        by_contra hne
        exact hy (support_iteratedFDeriv_subset r hne)
      rw [h0, norm_zero]
      exact le_max_right _ _
  choose Bd hBd0 hBd using h
  exact ⟨Bd, hBd0, hBd⟩

/-- The uniform `L^p` bound for one term of the chain rule. -/
theorem term_bound {κ : Type} [Fintype κ] (U W V : Set PlaneCoord) (hU : IsOpen U)
    (hW : IsOpen W) (hV : IsOpen V) (hWU : IsChartRelCompact W U) (hVW : V ⊆ W)
    (hVb : volume V < ⊤) (k : ℕ) (p : ℝ≥0∞) (hp : IsSobolevExponent p)
    (hk : 2 < (k : ℝ) * p.toReal) (M : ℝ) (r : ℕ) (hr : r ≤ k) (c : OrderedFinpartition r)
    (f : (i : Fin c.length) → Option (κ × (Fin (c.partSize i) → Fin 2))) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ (z : κ → PlaneCoord → ℝ) (G : κ → ℕ × ℕ → PlaneCoord → ℝ),
      (∀ j, HasChartWeakJet U k p (z j) (G j)) → (∀ j, chartSobolevNorm U k p (z j) ≤ M) →
      ∀ ε : ℝ, 0 < ε →
        eLpNorm (fun x => ∏ i, valueBound (fun j β => mollify W ε (G j β)) (c.partSize i) (f i) x)
          p (volume.restrict V) ≤ K := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := hp.1.le
  haveI : IsFiniteMeasure (volume.restrict V) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  rcases Nat.eq_zero_or_pos c.length with h0 | hm
  · haveI : IsEmpty (Fin c.length) := by
      rw [h0]
      infer_instance
    refine ⟨eLpNorm (fun _ : PlaneCoord => (1 : ℝ)) p (volume.restrict V),
      (memℒp_const (1 : ℝ)).eLpNorm_ne_top, fun z G _ _ ε _ => ?_⟩
    refine le_of_eq (congrArg (fun g => eLpNorm g p (volume.restrict V)) (funext fun x => ?_))
    exact Fintype.prod_empty _
  have hsize : ∑ i : Fin c.length, c.partSize i = r := by
    have := Fintype.card_congr c.equivSigma
    simpa [Fintype.card_sigma] using this
  let α : Fin c.length → ℕ × ℕ := fun i => (f i).elim (0, 0) (fun t => beta t.2)
  have hα : ∀ i, (α i).1 + (α i).2 ≤ c.partSize i := by
    intro i
    simp only [α]
    cases f i with
    | none => simp
    | some t => exact (beta_sum t.2).le
  have ha : ∑ i, ((α i).1 + (α i).2 : ℕ) ≤ k - ∑ _i : Fin c.length, (0 : ℕ) := by
    rw [Finset.sum_const_zero, Nat.sub_zero]
    exact (Finset.sum_le_sum fun i _ => hα i).trans (hsize.le.trans hr)
  obtain ⟨q, hq, hqsum, hqlow⟩ := Hoelder.hoelderExponents c.length hm p hp k hk (fun _ => 0)
    (by simp) α ha
  have hq1 : ∀ i, (1 : ℝ≥0∞) ≤ q i := fun i => hp1.trans (hq i).1
  have hfac : ∀ i : Fin c.length, ∃ K : ℝ≥0∞, K ≠ ⊤ ∧
      ∀ (z : κ → PlaneCoord → ℝ) (G : κ → ℕ × ℕ → PlaneCoord → ℝ),
      (∀ j, HasChartWeakJet U k p (z j) (G j)) → (∀ j, chartSobolevNorm U k p (z j) ≤ M) →
      ∀ ε : ℝ, 0 < ε →
        Memℒp (valueBound (fun j β => mollify W ε (G j β)) (c.partSize i) (f i)) (q i)
            (volume.restrict V) ∧
          eLpNorm (valueBound (fun j β => mollify W ε (G j β)) (c.partSize i) (f i)) (q i)
            (volume.restrict V) ≤ K := by
    intro i
    cases hfi : f i with
    | none =>
      refine ⟨eLpNorm (fun _ : PlaneCoord => (1 : ℝ)) (q i) (volume.restrict V),
        (memℒp_const (1 : ℝ)).eLpNorm_ne_top, fun z G _ _ ε _ => ?_⟩
      have hb : ∀ x, ‖valueBound (fun j β => mollify W ε (G j β)) (c.partSize i) none x‖ ≤
          ‖(1 : ℝ)‖ := by
        intro x
        simp only [valueBound]
        split_ifs <;> simp
      refine ⟨?_, eLpNorm_mono hb⟩
      exact memℒp_const (if c.partSize i = 1 then (1 : ℝ) else 0)
    | some t =>
      have hαi : α i = beta t.2 := by simp [α, hfi]
      have hβ : (beta t.2).1 + (beta t.2).2 ≤ k := by
        rw [beta_sum]
        exact (c.partSize_le i).trans hr
      have htop : q i = ⊤ →
          2 < ((k : ℝ) - (((beta t.2).1 + (beta t.2).2 : ℕ) : ℝ)) * p.toReal := by
        intro h
        have := (hq i).2 h
        rw [hαi] at this
        simpa using this
      have hlow : 1 / p.toReal - ((k : ℝ) - (((beta t.2).1 + (beta t.2).2 : ℕ) : ℝ)) / 2 ≤
          1 / (q i).toReal := by
        have := hqlow i
        rw [hαi] at this
        simpa using this
      obtain ⟨C, hC, hCb⟩ := factorBound U W hU hW hWU k p (q i) hp (beta t.2) hβ (hq i).1
        htop hlow
      refine ⟨ENNReal.ofReal (C * M), ENNReal.ofReal_ne_top, fun z G hG hM ε hε => ?_⟩
      have hGq : eLpNorm (G t.1 (beta t.2)) (q i) (volume.restrict W) ≤
          ENNReal.ofReal (C * M) :=
        (hCb _ _ (hG t.1)).trans
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hM t.1) hC.le))
      have hmem : beta t.2 ∈ chartMultiIndices k := by
        simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        omega
      have hGp : Memℒp (G t.1 (beta t.2)) p (volume.restrict W) :=
        (hG t.1 _ hmem).2.mono_measure (Measure.restrict_mono
          (subset_closure.trans hWU.2) le_rfl)
      have hGqm : Memℒp (G t.1 (beta t.2)) (q i) (volume.restrict W) :=
        ⟨hGp.1, hGq.trans_lt ENNReal.ofReal_lt_top⟩
      have hmol := Leibniz.mollify_bound hW hε hp1 (hq1 i) hGp hGqm
      have hres : volume.restrict V ≤ volume.restrict W := Measure.restrict_mono hVW le_rfl
      have hm1 : Memℒp (mollify W ε (G t.1 (beta t.2))) (q i) (volume.restrict V) :=
        hmol.1.mono_measure hres
      refine ⟨hm1.norm, ?_⟩
      change eLpNorm (fun x => ‖mollify W ε (G t.1 (beta t.2)) x‖) (q i) (volume.restrict V) ≤ _
      rw [eLpNorm_norm]
      exact (eLpNorm_mono_measure _ hres).trans (hmol.2.trans hGq)
  choose K hKtop hK using hfac
  refine ⟨∏ i, K i, (ENNReal.prod_lt_top fun i _ => (hKtop i).lt_top).ne,
    fun z G hG hM ε hε => ?_⟩
  exact (Hoelder.eLpNorm_prod_le c.length V p hp1 q hq1 hqsum _
    fun i => (hK i z G hG hM ε hε).1).trans
    (Finset.prod_le_prod' fun i _ => (hK i z G hG hM ε hε).2)

theorem exists_subseq_ae {ι : Type*} (S : Finset ι) {μ : Measure PlaneCoord}
    (f : ι → ℕ → PlaneCoord → ℝ) (g : ι → PlaneCoord → ℝ)
    (h : ∀ i ∈ S, TendstoInMeasure μ (f i) atTop (g i)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∀ᵐ x ∂μ, ∀ i ∈ S, Tendsto (fun n => f i (ns n) x) atTop (𝓝 (g i x)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨id, strictMono_id,
      Eventually.of_forall fun _ i hi => absurd hi (Finset.not_mem_empty i)⟩
  | @insert a S _ ih =>
    obtain ⟨ns, hns, hae⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have h' : TendstoInMeasure μ (fun n => f a (ns n)) atTop (g a) :=
      fun ε hε => (h a (Finset.mem_insert_self a S) ε hε).comp hns.tendsto_atTop
    obtain ⟨ms, hms, hae'⟩ := h'.exists_seq_tendsto_ae
    refine ⟨ns ∘ ms, hns.comp hms, ?_⟩
    filter_upwards [hae, hae'] with x hx hx' i hi
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact hx'
    · exact (hx i hi).comp hms.tendsto_atTop

theorem tendsto_integral_mul {V : Set PlaneCoord} [IsFiniteMeasure (volume.restrict V)]
    {p : ℝ≥0∞} (hp : IsSobolevExponent p) {f : ℕ → PlaneCoord → ℝ} {F ψ : PlaneCoord → ℝ}
    (hf : ∀ n, AEStronglyMeasurable (f n) (volume.restrict V)) (C : ℝ≥0∞) (hC : C ≠ ⊤)
    (hb : ∀ n, eLpNorm (f n) p (volume.restrict V) ≤ C)
    (hae : ∀ᵐ x ∂volume.restrict V, Tendsto (fun n => f n x) atTop (𝓝 (F x)))
    (hψ : Continuous ψ) (B : ℝ) (hψB : ∀ x, ‖ψ x‖ ≤ B) :
    Tendsto (fun n => ∫ x in V, ψ x * f n x) atTop (𝓝 (∫ x in V, ψ x * F x)) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp.1).ne'
  have hpt : p ≠ ⊤ := hp.2.ne
  have hpr : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hpt).2 hp.1
  have hFm : AEStronglyMeasurable F (volume.restrict V) :=
    aestronglyMeasurable_of_tendsto_ae atTop hf hae
  have hF : eLpNorm F p (volume.restrict V) ≤ C :=
    (Lp.eLpNorm_lim_le_liminf_eLpNorm (p := p) hf F hae).trans
      (liminf_le_of_frequently_le' (Eventually.of_forall hb).frequently)
  have hFp : Memℒp F p (volume.restrict V) := ⟨hFm, hF.trans_lt hC.lt_top⟩
  have hF1 : Memℒp F 1 (volume.restrict V) := hFp.memℒp_of_exponent_le hp.1.le
  have hf1 : ∀ n, Memℒp (f n) 1 (volume.restrict V) := fun n =>
    (show Memℒp (f n) p (volume.restrict V) from ⟨hf n, (hb n).trans_lt hC.lt_top⟩).memℒp_of_exponent_le
      hp.1.le
  set θ : ℝ := 1 - 1 / p.toReal with hθ
  have hθ0 : 0 < θ := by
    have : 1 / p.toReal < 1 := by
      rw [div_lt_one (by linarith)]
      exact hpr
    show 0 < 1 - 1 / p.toReal
    linarith
  have hui : UnifIntegrable f 1 (volume.restrict V) := by
    intro ε hε
    have hC0 : (0 : ℝ) < C.toReal + 1 := by positivity
    set δ : ℝ := (ε / (C.toReal + 1)) ^ (1 / θ) with hδ
    have hδ0 : 0 < δ := Real.rpow_pos_of_pos (div_pos hε hC0) _
    refine ⟨δ, hδ0, fun n t ht htμ => ?_⟩
    rw [eLpNorm_indicator_eq_eLpNorm_restrict ht]
    have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := (volume.restrict V).restrict t)
      hp.1.le (hf n).restrict
    rw [Measure.restrict_apply_univ, ENNReal.one_toReal, one_div_one] at h1
    refine h1.trans ?_
    have h2 : eLpNorm (f n) p ((volume.restrict V).restrict t) ≤ C :=
      (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hb n)
    refine (mul_le_mul' h2 (ENNReal.rpow_le_rpow htμ hθ0.le)).trans ?_
    have h3 : δ ^ θ = ε / (C.toReal + 1) := by
      rw [hδ, ← Real.rpow_mul (div_pos hε hC0).le, one_div_mul_cancel hθ0.ne', Real.rpow_one]
    have h4 : C * ENNReal.ofReal (ε / (C.toReal + 1)) =
        ENNReal.ofReal (C.toReal * (ε / (C.toReal + 1))) := by
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hC]
    rw [ENNReal.ofReal_rpow_of_pos hδ0, h3, h4]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_div_assoc', div_le_iff₀ hC0]
    nlinarith [ENNReal.toReal_nonneg (a := C)]
  have hL1 : Tendsto (fun n => eLpNorm (f n - F) 1 (volume.restrict V)) atTop (𝓝 0) :=
    tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top hf hF1 hui hae
  have hint : ∀ {g : PlaneCoord → ℝ}, Memℒp g 1 (volume.restrict V) →
      Integrable (fun x => ψ x * g x) (volume.restrict V) := fun hg =>
    (memℒp_one_iff_integrable.1 hg).bdd_mul hψ.aestronglyMeasurable ⟨B, hψB⟩
  refine tendsto_integral_of_L1 (fun x => ψ x * F x) (hint hF1)
    (Eventually.of_forall fun n => hint (hf1 n)) ?_
  have hbound : ∀ n, (∫⁻ x in V, (‖ψ x * f n x - ψ x * F x‖₊ : ℝ≥0∞)) ≤
      ENNReal.ofReal B * eLpNorm (f n - F) 1 (volume.restrict V) := by
    intro n
    have h := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (μ := volume.restrict V)
      (f := fun x => ψ x * f n x - ψ x * F x) (g := f n - F) (c := B)
      (Eventually.of_forall fun x => by
        show ‖ψ x * f n x - ψ x * F x‖ ≤ B * ‖f n x - F x‖
        rw [← mul_sub, norm_mul]
        exact mul_le_mul_of_nonneg_right (hψB x) (norm_nonneg _)) 1
    rw [eLpNorm_one_eq_lintegral_nnnorm] at h
    exact h
  have hlim : Tendsto (fun n => ENNReal.ofReal B * eLpNorm (f n - F) 1 (volume.restrict V)) atTop
      (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal B) hL1 (Or.inr ENNReal.ofReal_ne_top)
    rwa [mul_zero] at this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => zero_le _) hbound

theorem deriv_restrict {U W : Set PlaneCoord} (hU : IsOpen U) (hWU : W ⊆ U)
    {v : PlaneCoord} {f g : PlaneCoord → ℝ} (h : chartWeakDeriv U v f g) :
    chartWeakDeriv W v f g := by
  refine ⟨h.1.mono_set hWU, h.2.1.mono_set hWU, fun φ hφ => ?_⟩
  have e := h.2.2 φ ⟨hφ.1, hφ.2.1, hφ.2.2.trans hWU⟩
  have h1 : ∫ x in U, f x * (fderiv ℝ φ x) v = ∫ x in W, f x * (fderiv ℝ φ x) v := by
    refine setIntegral_eq_of_subset_of_forall_diff_eq_zero hU.measurableSet hWU fun x hx => ?_
    have h0 : fderiv ℝ φ x = 0 := by
      by_contra hne
      exact hx.2 (hφ.2.2 (support_fderiv_subset ℝ hne))
    simp [h0]
  have h2 : ∫ x in U, g x * φ x = ∫ x in W, g x * φ x := by
    refine setIntegral_eq_of_subset_of_forall_diff_eq_zero hU.measurableSet hWU fun x hx => ?_
    have h0 : φ x = 0 := image_eq_zero_of_nmem_tsupport fun h => hx.2 (hφ.2.2 h)
    rw [h0, mul_zero]
  rw [← h1, ← h2]
  exact e

theorem word_restrict {U W : Set PlaneCoord} (hU : IsOpen U) (hWU : W ⊆ U) :
    ∀ (w : List PlaneCoord) {f g : PlaneCoord → ℝ}, chartWeakDerivWord U w f g →
      chartWeakDerivWord W w f g
  | [], _, _, h => ae_restrict_of_ae_restrict_of_subset hWU h
  | _ :: w, _, _, ⟨h, h1, h2⟩ => ⟨h, word_restrict hU hWU w h1, deriv_restrict hU hWU h2⟩

theorem jet_restrict {U W : Set PlaneCoord} (hU : IsOpen U) (hWU : W ⊆ U) {k : ℕ}
    {p : ℝ≥0∞} {f : PlaneCoord → ℝ} {G : ℕ × ℕ → PlaneCoord → ℝ}
    (hG : HasChartWeakJet U k p f G) : HasChartWeakJet W k p f G := fun ab hab =>
  ⟨word_restrict hU hWU _ (hG ab hab).1,
    (hG ab hab).2.mono_measure (Measure.restrict_mono hWU le_rfl)⟩

theorem word_contDiff {u : PlaneCoord → ℝ} (hu : ContDiff ℝ ∞ u) :
    ∀ w : List PlaneCoord, ContDiff ℝ ∞ (chartWordDeriv w u)
  | [] => hu
  | v :: w => by
    have h := word_contDiff hu w
    exact (h.fderiv_right (m := ∞) (by exact_mod_cast le_top)).clm_apply contDiff_const

set_option maxHeartbeats 3200000 in
theorem comp_bound :
    ∀ (U V : Set PlaneCoord), IsOpen U → IsOpen V → IsChartRelCompact V U →
    ∀ (κ : Type) [Fintype κ] (Ω : Set (PlaneCoord × (κ → ℝ))), IsOpen Ω →
    ∀ (Φ : PlaneCoord × (κ → ℝ) → ℝ), (∀ r : ℕ, ContDiffOn ℝ r Φ Ω) →
    ∀ (Q : Set (PlaneCoord × (κ → ℝ))), IsCompact Q → Q ⊆ Ω →
    ∀ (k : ℕ) (p : ℝ≥0∞), IsSobolevExponent p → ChartSobolevPointwiseCondition k 0 p →
    ∀ M : ℝ, ∃ C : ℝ, ∀ z : PlaneCoord → κ → ℝ,
      ContinuousOn z U → (∀ y ∈ U, (y, z y) ∈ Q) →
      (∀ c, IsChartSobolev U k p (fun y => z y c)) →
      (∀ c, chartSobolevNorm U k p (fun y => z y c) ≤ M) →
      IsChartSobolev V k p (fun y => Φ (y, z y)) ∧
        chartSobolevNorm V k p (fun y => Φ (y, z y)) ≤ C := by
  intro U V hU hV hVU κ _ Ω hΩ Φ hΦ Q hQ hQΩ k p hp hk M
  classical
  have hk' : 2 < (k : ℝ) * p.toReal := by simpa [ChartSobolevPointwiseCondition] using hk
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp.1).ne'
  obtain ⟨Φ', hΦ', hΦ'c, hΦ'eq⟩ := cutoff hΩ hQ hQΩ Φ hΦ
  obtain ⟨Bd, hBd0, hBd⟩ := derivative_bound hΦ' hΦ'c
  obtain ⟨δ, hδ, hsub⟩ := hVU.1.exists_cthickening_subset_open hU hVU.2
  set W := thickening (δ / 2) (closure V) with hWdef
  have hW : IsOpen W := isOpen_thickening
  have hWcl : closure W ⊆ cthickening (δ / 2) (closure V) :=
    closure_thickening_subset_cthickening _ _
  have hWU : IsChartRelCompact W U :=
    ⟨(hVU.1.cthickening).of_isClosed_subset isClosed_closure hWcl,
      hWcl.trans ((cthickening_mono (half_le_self hδ.le) _).trans hsub)⟩
  have hVW : IsChartRelCompact V W := ⟨hVU.1, self_subset_thickening (half_pos hδ) _⟩
  have hVsubW : V ⊆ W := subset_closure.trans hVW.2
  have hWsubU : W ⊆ U := subset_closure.trans hWU.2
  have hVsubU : V ⊆ U := hVsubW.trans hWsubU
  have hVb : volume V < ⊤ := (measure_mono subset_closure).trans_lt hVU.1.measure_lt_top
  haveI : IsFiniteMeasure (volume.restrict V) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  have hterm := fun (r : ℕ) (hr : r ≤ k) (c : OrderedFinpartition r)
      (f : (i : Fin c.length) → Option (κ × (Fin (c.partSize i) → Fin 2))) =>
    term_bound U W V hU hW hV hWU hVsubW hVb k p hp hk' M r hr c f
  choose K hKtop hK using hterm
  let Bα : ℕ × ℕ → ℝ≥0∞ := fun α => if h : α.1 + α.2 ≤ k then
      ∑ c : OrderedFinpartition (α.1 + α.2),
        ∑ f : (i : Fin c.length) → Option (κ × (Fin (c.partSize i) → Fin 2)),
          ENNReal.ofReal (Bd c.length) * K _ h c f
    else 0
  have hBα : ∀ α, Bα α ≠ ⊤ := by
    intro α
    simp only [Bα]
    split_ifs with h
    · exact ENNReal.sum_ne_top.2 fun c _ => ENNReal.sum_ne_top.2 fun f _ =>
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hKtop _ h c f)
    · exact ENNReal.zero_ne_top
  have hsumtop : (∑ α ∈ chartMultiIndices k, Bα α ^ p.toReal) ≠ ⊤ :=
    ENNReal.sum_ne_top.2 fun α _ => ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg (hBα α)
  refine ⟨((∑ α ∈ chartMultiIndices k, Bα α ^ p.toReal) ^ (1 / p.toReal)).toReal, ?_⟩
  intro z _ hzQ hzS hzM
  choose G hG using hzS
  have hGW : ∀ j, HasChartWeakJet W k p (fun y => z y j) (G j) := fun j =>
    jet_restrict hU hWsubU (hG j)
  have happ := fun j => mollifiedApproximants W V hW hV hVW k p hp (fun y => z y j) (G j) (hGW j)
  unfold MollifiedApproximants at happ
  choose ε₀ hε₀ happ using happ
  obtain ⟨e₀, he₀, he₀le⟩ : ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ j, e₀ ≤ ε₀ j := by
    refine ⟨(insert 1 (Finset.univ.image ε₀)).min' (Finset.insert_nonempty _ _), ?_, fun j => ?_⟩
    · rw [Finset.lt_min'_iff]
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact one_pos
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hx
        exact hε₀ j
    · exact Finset.min'_le _ _
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  set e : ℕ → ℝ := fun n => e₀ / ((n : ℝ) + 2) with hedef
  have he : ∀ n, 0 < e n := fun n => div_pos he₀ (by positivity)
  have heI : ∀ j n, e n ∈ Ioo 0 (ε₀ j) := by
    intro j n
    refine ⟨he n, lt_of_lt_of_le ?_ (he₀le j)⟩
    exact div_lt_self he₀ (by have := n.cast_nonneg (α := ℝ); linarith)
  have het : Tendsto e atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall he⟩
    exact Tendsto.div_atTop tendsto_const_nhds
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hloc : ∀ j β, β ∈ chartMultiIndices k → LocallyIntegrableOn (G j β) W volume :=
    fun j β h => locallyIntegrableOn_of_locallyIntegrable_restrict
      ((hGW j β h).2.locallyIntegrable hp.1.le)
  have htm : ∀ i ∈ (Finset.univ : Finset κ) ×ˢ chartMultiIndices k,
      TendstoInMeasure (volume.restrict V) (fun n => mollify W (e n) (G i.1 i.2)) atTop
        (G i.1 i.2) := by
    intro i hi
    have hi2 := (Finset.mem_product.1 hi).2
    have hmem := (hGW i.1 i.2 hi2).2
    have hconv := (mollify_tendsto_eLpNorm W hW p hp (G i.1 i.2) hmem).comp het
    have hconvV : Tendsto (fun n => eLpNorm (mollify W (e n) (G i.1 i.2) - G i.1 i.2) p
        (volume.restrict V)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hconv (fun _ => zero_le _)
        fun n => eLpNorm_mono_measure _ (Measure.restrict_mono hVsubW le_rfl)
    exact tendstoInMeasure_of_tendsto_eLpNorm hp0
      (fun n => (mollify_contDiff W hW (e n) (he n) _ (hloc i.1 i.2 hi2)
        0).continuous.aestronglyMeasurable)
      (hmem.1.mono_measure (Measure.restrict_mono hVsubW le_rfl)) hconvV
  obtain ⟨ns, hns, haeG⟩ := exists_subseq_ae _ (fun (i : κ × ℕ × ℕ) n =>
    mollify W (e n) (G i.1 i.2)) (fun i => G i.1 i.2) htm
  set zn : ℕ → κ → PlaneCoord → ℝ := fun n j => mollify W (e (ns n)) (fun y => z y j) with hzndef
  have hzn : ∀ n j (m : ℕ), ContDiff ℝ m (zn n j) := fun n j => (happ j _ (heI j (ns n))).1
  have hword : ∀ n j (β : ℕ × ℕ), β.1 + β.2 ≤ k → ∀ x ∈ V,
      chartWordDeriv (chartDirectionWord β) (zn n j) x = mollify W (e (ns n)) (G j β) x := by
    intro n j β hβ x hx
    refine (happ j _ (heI j (ns n))).2.1 β ?_ x hx
    simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega
  set u : ℕ → PlaneCoord → ℝ := fun n => Φ' ∘ graphMap (zn n) with hudef
  have hu : ∀ n, ContDiff ℝ ∞ (u n) := fun n => hΦ'.comp (graph_contDiff (hzn n))
  have hum : ∀ n (m : ℕ), ContDiff ℝ m (u n) := fun n => contDiff_infty.1 (hu n)
  set fn : ℕ × ℕ → ℕ → PlaneCoord → ℝ :=
    fun α n => chartWordDeriv (chartDirectionWord α) (u n) with hfndef
  have hfnc : ∀ α n, Continuous (fn α n) := fun α n => (word_contDiff (hu n) _).continuous
  let vecLim : PlaneCoord → (s : ℕ) → (Fin s → PlaneCoord) → PlaneCoord × (κ → ℝ) :=
    fun x s vs => (iteratedFDeriv ℝ s (id : PlaneCoord → PlaneCoord) x vs,
      fun j => ∑ w : Fin s → Fin 2, basisForm w vs * G j (beta w) x)
  let H : ℕ × ℕ → PlaneCoord → ℝ := fun α x =>
    ∑ c : OrderedFinpartition (chartDirectionWord α).length,
      iteratedFDeriv ℝ c.length Φ' (x, fun j => G j (0, 0) x)
        (fun m => vecLim x (c.partSize m) ((chartDirectionWord α).get ∘ c.emb m))
  have hlen : ∀ α : ℕ × ℕ, (chartDirectionWord α).length = α.1 + α.2 := by
    intro α
    simp [chartDirectionWord]
  have hae : ∀ α : ℕ × ℕ, α.1 + α.2 ≤ k → ∀ᵐ x ∂volume.restrict V,
      Tendsto (fun n => fn α n x) atTop (𝓝 (H α x)) := by
    intro α hα
    filter_upwards [haeG, ae_restrict_mem hV.measurableSet] with x hx hxV
    have hmemI : ∀ (j : κ) (β : ℕ × ℕ), β.1 + β.2 ≤ k →
        Tendsto (fun n => mollify W (e (ns n)) (G j β) x) atTop (𝓝 (G j β x)) := by
      intro j β hβ
      refine hx (j, β) (Finset.mem_product.2 ⟨Finset.mem_univ _, ?_⟩)
      simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      omega
    have h00 : (0 : ℕ) + 0 ≤ k := by omega
    have hg : Tendsto (fun n => graphMap (zn n) x) atTop (𝓝 (x, fun j => G j (0, 0) x)) := by
      refine tendsto_const_nhds.prod_mk_nhds (tendsto_pi_nhds.2 fun j => ?_)
      refine (hmemI j (0, 0) h00).congr fun n => ?_
      exact (hword n j (0, 0) h00 x hxV).symm
    have hform : ∀ n, fn α n x = ∑ c : OrderedFinpartition (chartDirectionWord α).length,
        iteratedFDeriv ℝ c.length Φ' (graphMap (zn n) x)
          (fun m => iteratedFDeriv ℝ (c.partSize m) (graphMap (zn n)) x
            ((chartDirectionWord α).get ∘ c.emb m)) := by
      intro n
      show chartWordDeriv (chartDirectionWord α) (u n) x = _
      rw [chartWordDeriv_eq_iteratedFDeriv _ _ (hum n)]
      simp only [hudef]
      rw [iteratedFDeriv_comp hΦ'.contDiffAt (graph_contDiff (hzn n)).contDiffAt
        (by exact_mod_cast le_top)]
      change (∑ c : OrderedFinpartition (chartDirectionWord α).length,
        c.compAlongOrderedFinpartition (iteratedFDeriv ℝ c.length Φ' (graphMap (zn n) x))
          (fun i => iteratedFDeriv ℝ (c.partSize i) (graphMap (zn n)) x))
          (fun i => (chartDirectionWord α).get i) = _
      rw [ContinuousMultilinearMap.sum_apply]
      rfl
    refine Tendsto.congr (fun n => (hform n).symm) ?_
    refine tendsto_finset_sum _ fun c _ => ?_
    have hvec : Tendsto (fun n => fun m : Fin c.length =>
        iteratedFDeriv ℝ (c.partSize m) (graphMap (zn n)) x
          ((chartDirectionWord α).get ∘ c.emb m)) atTop
        (𝓝 (fun m => vecLim x (c.partSize m) ((chartDirectionWord α).get ∘ c.emb m))) := by
      refine tendsto_pi_nhds.2 fun m => ?_
      have hsize : c.partSize m ≤ k :=
        (c.partSize_le m).trans ((hlen α).le.trans hα)
      have hcongr : ∀ n, iteratedFDeriv ℝ (c.partSize m) (graphMap (zn n)) x
          ((chartDirectionWord α).get ∘ c.emb m) =
          (iteratedFDeriv ℝ (c.partSize m) (id : PlaneCoord → PlaneCoord) x
              ((chartDirectionWord α).get ∘ c.emb m),
            fun j => ∑ w : Fin (c.partSize m) → Fin 2,
              basisForm w ((chartDirectionWord α).get ∘ c.emb m) *
                mollify W (e (ns n)) (G j (beta w)) x) := by
        intro n
        rw [iterated_graph (hzn n)]
        refine Prod.ext rfl (funext fun j => ?_)
        show iteratedFDeriv ℝ (c.partSize m) (zn n j) x _ = _
        rw [iterated_scalar (hzn n j)]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [hword n j (beta w) ((beta_sum w).le.trans hsize) x hxV]
      refine Tendsto.congr (fun n => (hcongr n).symm) ?_
      refine tendsto_const_nhds.prod_mk_nhds (tendsto_pi_nhds.2 fun j => ?_)
      refine tendsto_finset_sum _ fun w _ => tendsto_const_nhds.mul ?_
      exact hmemI j (beta w) ((beta_sum w).le.trans hsize)
    have hm : Tendsto (fun n => iteratedFDeriv ℝ c.length Φ' (graphMap (zn n) x)) atTop
        (𝓝 (iteratedFDeriv ℝ c.length Φ' (x, fun j => G j (0, 0) x))) :=
      ((hΦ'.continuous_iteratedFDeriv (by exact_mod_cast le_top)).tendsto _).comp hg
    exact (ContinuousMultilinearMap.continuous_eval.tendsto _).comp (hm.prod_mk_nhds hvec)
  have hfnb : ∀ α : ℕ × ℕ, α.1 + α.2 ≤ k → ∀ n,
      eLpNorm (fn α n) p (volume.restrict V) ≤ Bα α := by
    intro α hα n
    set J : κ → ℕ × ℕ → PlaneCoord → ℝ := fun j β => mollify W (e (ns n)) (G j β) with hJdef
    set P : (c : OrderedFinpartition (α.1 + α.2)) →
        ((i : Fin c.length) → Option (κ × (Fin (c.partSize i) → Fin 2))) → PlaneCoord → ℝ :=
      fun c f x => ∏ i, valueBound J (c.partSize i) (f i) x with hPdef
    have hPc : ∀ c f, Continuous (P c f) := by
      intro c f
      refine continuous_finset_prod _ fun i _ => ?_
      cases hfi : f i with
      | none => exact continuous_const
      | some t =>
        have hmem : beta t.2 ∈ chartMultiIndices k := by
          have h1 := beta_sum t.2
          have h2 := c.partSize_le i
          simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
          omega
        exact ((mollify_contDiff W hW (e (ns n)) (he _) _ (hloc t.1 _ hmem) 0).continuous).abs
    have h1 : ∀ᵐ x ∂volume.restrict V, ‖fn α n x‖ ≤
        (∑ c : OrderedFinpartition (α.1 + α.2),
          ∑ f : (i : Fin c.length) → Option (κ × (Fin (c.partSize i) → Fin 2)),
            fun x => Bd c.length * P c f x) x := by
      filter_upwards [ae_restrict_mem hV.measurableSet] with x hxV
      simp only [Finset.sum_apply]
      exact word_comp_bound hΦ' Bd hBd (hzn n) α x fun j β hβ =>
        hword n j β (hβ.trans hα) x hxV
    refine (eLpNorm_mono_ae_real h1).trans ?_
    have hmeas : ∀ (c : OrderedFinpartition (α.1 + α.2))
        (f : (i : Fin c.length) → Option (κ × (Fin (c.partSize i) → Fin 2))),
        AEStronglyMeasurable (fun x => Bd c.length * P c f x) (volume.restrict V) :=
      fun c f => (continuous_const.mul (hPc c f)).aestronglyMeasurable
    simp only [Bα, dif_pos hα]
    refine (eLpNorm_sum_le (fun c _ => Finset.aestronglyMeasurable_sum' _ fun f _ => hmeas c f)
      hp.1.le).trans (Finset.sum_le_sum fun c _ => ?_)
    refine (eLpNorm_sum_le (fun f _ => hmeas c f) hp.1.le).trans
      (Finset.sum_le_sum fun f _ => ?_)
    have h2 := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (μ := volume.restrict V)
      (f := fun x => Bd c.length * P c f x) (g := P c f) (c := Bd c.length)
      (Eventually.of_forall fun x => by rw [norm_mul, Real.norm_of_nonneg (hBd0 _)]) p
    exact h2.trans (mul_le_mul_left' (hK _ hα c f (fun j y => z y j) G hG hzM _ (he _)) _)
  have hHm : ∀ α : ℕ × ℕ, α.1 + α.2 ≤ k → AEStronglyMeasurable (H α) (volume.restrict V) :=
    fun α hα => aestronglyMeasurable_of_tendsto_ae atTop
      (fun n => (hfnc α n).aestronglyMeasurable) (hae α hα)
  have hHb : ∀ α : ℕ × ℕ, α.1 + α.2 ≤ k → eLpNorm (H α) p (volume.restrict V) ≤ Bα α :=
    fun α hα => (Lp.eLpNorm_lim_le_liminf_eLpNorm (p := p)
      (fun n => (hfnc α n).aestronglyMeasurable) (H α) (hae α hα)).trans
      (liminf_le_of_frequently_le' (Eventually.of_forall fun n => hfnb α hα n).frequently)
  have hHp : ∀ α : ℕ × ℕ, α.1 + α.2 ≤ k → Memℒp (H α) p (volume.restrict V) :=
    fun α hα => ⟨hHm α hα, (hHb α hα).trans_lt (hBα α).lt_top⟩
  have hHl : ∀ α : ℕ × ℕ, α.1 + α.2 ≤ k → LocallyIntegrableOn (H α) V volume :=
    fun α hα => locallyIntegrableOn_of_locallyIntegrable_restrict
      ((hHp α hα).locallyIntegrable hp.1.le)
  have hstep : ∀ (α α' : ℕ × ℕ) (d : PlaneCoord), α.1 + α.2 ≤ k → α'.1 + α'.2 ≤ k →
      chartDirectionWord α' = d :: chartDirectionWord α →
      chartWeakDeriv V d (H α) (H α') := by
    intro α α' d hα hα' hw
    refine ⟨hHl α hα, hHl α' hα', fun φ hφ => ?_⟩
    have hφd : ContDiff ℝ 1 φ := hφ.1 1
    have hψc : Continuous (fun x => fderiv ℝ φ x d) :=
      (hφd.continuous_fderiv le_rfl).clm_apply continuous_const
    have hψs : HasCompactSupport (fun x => fderiv ℝ φ x d) :=
      (hφ.2.1.fderiv ℝ).comp_left (g := fun L : PlaneCoord →L[ℝ] ℝ => L d) rfl
    obtain ⟨B1, hB1⟩ := hψs.exists_bound_of_continuous hψc
    obtain ⟨B2, hB2⟩ := hφ.2.1.exists_bound_of_continuous hφd.continuous
    have l1 := tendsto_integral_mul (V := V) hp (f := fn α) (F := H α)
      (fun n => (hfnc α n).aestronglyMeasurable) (Bα α) (hBα α) (hfnb α hα) (hae α hα)
      hψc B1 hB1
    have l2 := tendsto_integral_mul (V := V) hp (f := fn α') (F := H α')
      (fun n => (hfnc α' n).aestronglyMeasurable) (Bα α') (hBα α') (hfnb α' hα') (hae α' hα')
      hφd.continuous B2 hB2
    have heq : ∀ n, (∫ x in V, fderiv ℝ φ x d * fn α n x) =
        -(∫ x in V, φ x * fn α' n x) := by
      intro n
      have h1 : ContDiffOn ℝ 1 (fn α n) V :=
        (contDiff_infty.1 (word_contDiff (hu n) _) 1).contDiffOn
      have h2 := (extClassical_weak (v := d) hV h1).2.2 φ hφ
      have h3 : (fun x => fderiv ℝ (fn α n) x d) = fn α' n := by
        show _ = chartWordDeriv (chartDirectionWord α') (u n)
        rw [hw]
        rfl
      calc (∫ x in V, fderiv ℝ φ x d * fn α n x)
          = ∫ x in V, fn α n x * fderiv ℝ φ x d := by simp only [mul_comm]
        _ = -(∫ x in V, fderiv ℝ (fn α n) x d * φ x) := h2
        _ = -(∫ x in V, φ x * fn α' n x) := by
          rw [← h3]
          simp only [mul_comm]
    have l3 := tendsto_nhds_unique (l1.congr heq) l2.neg
    calc (∫ x in V, H α x * fderiv ℝ φ x d)
        = ∫ x in V, fderiv ℝ φ x d * H α x := by simp only [mul_comm]
      _ = -(∫ x in V, φ x * H α' x) := l3
      _ = -(∫ x in V, H α' x * φ x) := by simp only [mul_comm]
  set u0 : PlaneCoord → ℝ := fun y => Φ (y, z y) with hu0
  have h00 : (0 : ℕ) + 0 ≤ k := by omega
  have hbase : u0 =ᵐ[volume.restrict V] H (0, 0) := by
    have hG00 : ∀ᵐ x ∂volume.restrict V, ∀ j : κ, z x j = G j (0, 0) x := by
      rw [ae_all_iff]
      intro j
      have h0 : ((0, 0) : ℕ × ℕ) ∈ chartMultiIndices k := by simp [chartMultiIndices]
      exact ae_restrict_of_ae_restrict_of_subset hVsubU (hG j _ h0).1
    filter_upwards [hae (0, 0) h00, haeG, hG00, ae_restrict_mem hV.measurableSet]
      with x hx hxG hxz hxV
    have h1 : Tendsto (fun n => fn (0, 0) n x) atTop (𝓝 (Φ' (x, fun j => G j (0, 0) x))) := by
      have hg : Tendsto (fun n => graphMap (zn n) x) atTop (𝓝 (x, fun j => G j (0, 0) x)) := by
        refine tendsto_const_nhds.prod_mk_nhds (tendsto_pi_nhds.2 fun j => ?_)
        have h0 : ((0, 0) : ℕ × ℕ) ∈ chartMultiIndices k := by simp [chartMultiIndices]
        refine (hxG (j, (0, 0)) (Finset.mem_product.2 ⟨Finset.mem_univ _, h0⟩)).congr fun n => ?_
        exact (hword n j (0, 0) h00 x hxV).symm
      exact (hΦ'.continuous.tendsto _).comp hg
    have h2 := tendsto_nhds_unique hx h1
    have h3 : (fun j => G j (0, 0) x) = z x := funext fun j => (hxz j).symm
    rw [h2, h3]
    exact (hΦ'eq _ (hzQ x (hVsubU hxV))).symm
  have hW0 : ∀ b : ℕ, b ≤ k → chartWeakDerivWord V (chartDirectionWord (0, b)) u0 (H (0, b)) := by
    intro b
    induction b with
    | zero =>
      intro _
      exact hbase
    | succ b ih =>
      intro hb
      have hw : chartDirectionWord (0, b + 1) = planeDir 1 :: chartDirectionWord (0, b) := by
        simp [chartDirectionWord, List.replicate_succ]
      have h := hstep (0, b) (0, b + 1) (planeDir 1) (by simp; omega) (by simpa using hb) hw
      rw [hw]
      exact ⟨H (0, b), ih (by omega), h⟩
  have hWab : ∀ a b : ℕ, a + b ≤ k →
      chartWeakDerivWord V (chartDirectionWord (a, b)) u0 (H (a, b)) := by
    intro a b
    induction a with
    | zero =>
      intro h
      exact hW0 b (by omega)
    | succ a ih =>
      intro h
      have hw : chartDirectionWord (a + 1, b) = planeDir 0 :: chartDirectionWord (a, b) := by
        simp [chartDirectionWord, List.replicate_succ]
      have h' := hstep (a, b) (a + 1, b) (planeDir 0) (by simp; omega) (by simpa using h) hw
      rw [hw]
      exact ⟨H (a, b), ih (by omega), h'⟩
  have hmem : ∀ ab ∈ chartMultiIndices k, ab.1 + ab.2 ≤ k := by
    intro ab hab
    simp only [chartMultiIndices, Finset.mem_filter] at hab
    exact hab.2
  have hjet : HasChartWeakJet V k p u0 H := fun ab hab =>
    ⟨hWab ab.1 ab.2 (hmem ab hab), hHp ab (hmem ab hab)⟩
  refine ⟨⟨H, hjet⟩, ?_⟩
  have h1 : chartSobolevNormPow V k p u0 ≤ ∑ α ∈ chartMultiIndices k, Bα α ^ p.toReal := by
    refine (iInf₂_le H hjet).trans (Finset.sum_le_sum fun α hα => ?_)
    rw [lintegral_pow_eq hp]
    exact ENNReal.rpow_le_rpow (hHb α (hmem α hα)) ENNReal.toReal_nonneg
  unfold chartSobolevNorm chartSobolevENorm
  refine ENNReal.toReal_mono (ENNReal.rpow_ne_top_of_nonneg (by positivity) hsumtop) ?_
  exact ENNReal.rpow_le_rpow h1 (by positivity)

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.SectionExp.Comp

end
