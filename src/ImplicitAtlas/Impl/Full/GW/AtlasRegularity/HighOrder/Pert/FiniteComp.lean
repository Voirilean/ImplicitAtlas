import Mathlib
import ImplicitAtlas.Specs.Full.EL.NormalizedSobolev
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.SectionExp.Comp.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.SectionExp.Nem.Basic

/-!
# Finite-order Nemytskii composition and Taylor remainder lemmas

Refines `SectionExp.Comp.comp_bound`, `SectionExp.Nem.contDiff_rem`, and `SectionExp.Nem.taylor`
from `C^∞` to finite differentiability order `N : ℕ`, so that local `ContDiffAt ℝ ∞` maps
(which yield `ContDiffOn ℝ N` on a single open neighborhood for any fixed finite `N : ℕ`)
can be fed into `LocalNem.contDiffOn_localNem`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Pert.FiniteComp

open MeasureTheory Filter Metric Set
open scoped ENNReal NNReal Topology ContDiff Manifold
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.RieszKernel (chartWordDeriv)
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.Mollifier
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Mollified
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionExp.Product
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization
  (extClassical_weak)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.SectionExp.Comp
  (term_bound exists_subseq_ae tendsto_integral_mul jet_restrict graphMap graph_contDiff
    iterated_graph iterated_scalar valueBound beta beta_sum basisForm norm_iterated_graph_le
    lintegral_pow_eq)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.SectionExp.Nem
  (sum_single D2 rem)

set_option maxHeartbeats 1600000

/-! ### Finite-order cutoffs and derivative bounds -/

/-- `C^N` compactly supported replacement of `Φ` near a compact set `Q ⊆ Ω`. -/
theorem cutoff_finite {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω Q : Set E} (hΩ : IsOpen Ω) (hQ : IsCompact Q) (hQΩ : Q ⊆ Ω) (N : ℕ) (Φ : E → F)
    (hΦ : ContDiffOn ℝ N Φ Ω) :
    ∃ Φ' : E → F, ContDiff ℝ N Φ' ∧ HasCompactSupport Φ' ∧ ∀ z ∈ Q, Φ' z = Φ z := by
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
  have hf : ContDiff ℝ N (f : E → ℝ) :=
    f.contMDiff.contDiff.of_le (by exact_mod_cast (le_top : (N : ℕ∞) ≤ ⊤))
  have hfc : HasCompactSupport (f : E → ℝ) :=
    IsCompact.of_isClosed_subset hQ.cthickening (isClosed_tsupport _) hts
  refine ⟨fun z => f z • Φ z, ?_, ?_, fun z hz => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ Ω
    · exact hf.contDiffAt.smul (hΦ.contDiffAt (hΩ.mem_nhds hz))
    · have hn : z ∉ tsupport (f : E → ℝ) := fun h => hz (hsub (hts h))
      have hnh := (isClosed_tsupport (f : E → ℝ)).isOpen_compl.mem_nhds hn
      refine (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_
      filter_upwards [hnh] with y hy
      have h0 : f y = 0 := image_eq_zero_of_nmem_tsupport hy
      simp [h0]
  · exact hfc.smul_right
  · have h1 : f z = 1 :=
      hf1 (thickening_subset_cthickening _ _ (self_subset_thickening (half_pos hδ) Q hz))
    show f z • Φ z = Φ z
    rw [h1, one_smul]

/-- `C^N` compactly supported cutoff agreeing with `Φ` on a `δ`-thickening of `K ⊆ Ω`. -/
theorem exists_cutoff_finite {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω K : Set E} (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω) (N : ℕ) (Φ : E → F)
    (hΦ : ContDiffOn ℝ N Φ Ω) :
    ∃ (Φ' : E → F), ContDiff ℝ N Φ' ∧ HasCompactSupport Φ' ∧
      ∃ δ : ℝ, 0 < δ ∧ thickening δ K ⊆ Ω ∧ ∀ z ∈ thickening δ K, Φ' z = Φ z := by
  obtain ⟨r, hr, hsub⟩ := hK.exists_cthickening_subset_open hΩ hKΩ
  obtain ⟨Φ', hΦ', hΦ'c, heq⟩ := cutoff_finite hΩ hK.cthickening hsub N Φ hΦ
  refine ⟨Φ', hΦ', hΦ'c, r / 2, half_pos hr, ?_, fun z hz => heq z ?_⟩
  · exact (thickening_subset_cthickening _ _).trans
      ((cthickening_mono (half_le_self hr.le) K).trans hsub)
  · exact (thickening_subset_cthickening _ _).trans (cthickening_mono (half_le_self hr.le) K) hz

theorem derivative_bound_finite {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} {Φ : E → ℝ} (hΦ : ContDiff ℝ N Φ) (hc : HasCompactSupport Φ) :
    ∃ Bd : ℕ → ℝ, (∀ n, 0 ≤ Bd n) ∧ ∀ n ≤ N, ∀ y, ‖iteratedFDeriv ℝ n Φ y‖ ≤ Bd n := by
  have h : ∀ r : ℕ, ∃ C : ℝ, 0 ≤ C ∧ (r ≤ N → ∀ y, ‖iteratedFDeriv ℝ r Φ y‖ ≤ C) := by
    intro r
    by_cases hr : r ≤ N
    · have hcont : Continuous (iteratedFDeriv ℝ r Φ) :=
        hΦ.continuous_iteratedFDeriv (by exact_mod_cast hr)
      obtain ⟨C, hC⟩ := hc.isCompact.exists_bound_of_continuousOn hcont.continuousOn
      refine ⟨max C 0, le_max_right _ _, fun _ y => ?_⟩
      by_cases hy : y ∈ tsupport Φ
      · exact (hC y hy).trans (le_max_left _ _)
      · have h0 : iteratedFDeriv ℝ r Φ y = 0 := by
          by_contra hne
          exact hy (support_iteratedFDeriv_subset r hne)
        rw [h0, norm_zero]
        exact le_max_right _ _
    · exact ⟨0, le_rfl, fun h => absurd h hr⟩
  choose Bd hBd0 hBd using h
  exact ⟨Bd, hBd0, fun n hn => hBd n hn⟩

/-! ### Finite-order word derivatives and composition bound -/

theorem word_contDiff_finite {N : ℕ} {u : PlaneCoord → ℝ} (hu : ContDiff ℝ N u) :
    ∀ (w : List PlaneCoord), w.length ≤ N →
      ContDiff ℝ ((N - w.length : ℕ) : WithTop ℕ∞) (chartWordDeriv w u)
  | [], _ => by simpa [chartWordDeriv] using hu
  | v :: w, hw => by
    simp only [List.length_cons] at hw ⊢
    have h1 := word_contDiff_finite hu w (by omega)
    have hle : ((N - (w.length + 1) : ℕ) : WithTop ℕ∞) + 1 ≤ ((N - w.length : ℕ) : WithTop ℕ∞) := by
      have : N - (w.length + 1) + 1 ≤ N - w.length := by omega
      exact_mod_cast this
    exact (h1.fderiv_right hle).clm_apply contDiff_const

theorem chartWordDeriv_eq_iteratedFDeriv_finite :
    ∀ (w : List PlaneCoord) (f : PlaneCoord → ℝ),
      ContDiff ℝ (w.length : WithTop ℕ∞) f → ∀ x : PlaneCoord,
        chartWordDeriv w f x = iteratedFDeriv ℝ w.length f x (fun i => w.get i)
  | [], f, _, x => by
    simp [chartWordDeriv, iteratedFDeriv_zero_apply]
  | v :: w, f, hf, x => by
    simp only [List.length_cons] at hf ⊢
    have hfw : ContDiff ℝ (w.length : WithTop ℕ∞) f :=
      hf.of_le (by exact_mod_cast Nat.le_succ w.length)
    have hfun : chartWordDeriv w f = fun y => iteratedFDeriv ℝ w.length f y (fun i => w.get i) :=
      funext fun y => chartWordDeriv_eq_iteratedFDeriv_finite w f hfw y
    let L : ContinuousMultilinearMap ℝ (fun _ : Fin w.length => PlaneCoord) ℝ →L[ℝ] ℝ :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin w.length => PlaneCoord) ℝ (fun i => w.get i)
    have hdiff_it : DifferentiableAt ℝ (iteratedFDeriv ℝ w.length f) x := by
      have h1 : ContDiff ℝ (1 : WithTop ℕ∞) (iteratedFDeriv ℝ w.length f) :=
        hf.iteratedFDeriv_right (by exact_mod_cast (show 1 + w.length ≤ w.length + 1 by omega))
      exact h1.differentiable le_rfl x
    have hfd : HasFDerivAt (chartWordDeriv w f) (L.comp (fderiv ℝ (iteratedFDeriv ℝ w.length f) x)) x := by
      rw [hfun]
      exact L.hasFDerivAt.comp x hdiff_it.hasFDerivAt
    show fderiv ℝ (chartWordDeriv w f) x v = _
    rw [hfd.fderiv]
    simp only [ContinuousLinearMap.comp_apply, L, ContinuousMultilinearMap.apply_apply]
    rw [iteratedFDeriv_succ_apply_left]
    rfl

theorem word_comp_bound_finite {κ : Type} [Fintype κ] {k : ℕ} {Φ : PlaneCoord × (κ → ℝ) → ℝ}
    (hΦ : ContDiff ℝ (k : WithTop ℕ∞) Φ) (Bd : ℕ → ℝ)
    (hBd : ∀ n ≤ k, ∀ p, ‖iteratedFDeriv ℝ n Φ p‖ ≤ Bd n)
    {z : κ → PlaneCoord → ℝ} {J : κ → ℕ × ℕ → PlaneCoord → ℝ}
    (hz : ∀ j (m : ℕ), ContDiff ℝ m (z j)) (α : ℕ × ℕ) (hα : α.1 + α.2 ≤ k)
    (x : PlaneCoord) (hJ : ∀ j (β : ℕ × ℕ), β.1 + β.2 ≤ α.1 + α.2 →
      chartWordDeriv (chartDirectionWord β) (z j) x = J j β x) :
    ‖chartWordDeriv (chartDirectionWord α) (Φ ∘ graphMap z) x‖ ≤
      ∑ c : OrderedFinpartition (α.1 + α.2),
        ∑ f : (i : Fin c.length) → Option (κ × (Fin (c.partSize i) → Fin 2)),
          Bd c.length * ∏ i, valueBound J (c.partSize i) (f i) x := by
  classical
  have hg := graph_contDiff hz
  have hlen : (chartDirectionWord α).length = α.1 + α.2 := by simp [chartDirectionWord]
  have hu : ContDiff ℝ ((chartDirectionWord α).length : WithTop ℕ∞) (Φ ∘ graphMap z) :=
    (hΦ.of_le (by exact_mod_cast (hlen.le.trans hα))).comp
      (hg.of_le (by exact_mod_cast (le_top : ((chartDirectionWord α).length : ℕ∞) ≤ ⊤)))
  have hunit : ∀ v ∈ chartDirectionWord α, ‖v‖ = 1 := by
    intro v hv
    simp only [chartDirectionWord, List.mem_append, List.mem_replicate] at hv
    rcases hv with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [planeDir]
  have h1 : ‖chartWordDeriv (chartDirectionWord α) (Φ ∘ graphMap z) x‖ ≤
      ‖iteratedFDeriv ℝ (α.1 + α.2) (Φ ∘ graphMap z) x‖ := by
    rw [chartWordDeriv_eq_iteratedFDeriv_finite _ _ hu, ← hlen]
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
    have h2 : ∏ i : Fin (chartDirectionWord α).length, ‖(chartDirectionWord α).get i‖ = 1 :=
      Finset.prod_eq_one fun i _ => hunit _ (List.mem_iff_get.2 ⟨i, rfl⟩)
    rw [h2, mul_one]
  refine h1.trans ?_
  rw [iteratedFDeriv_comp hΦ.contDiffAt
    (hg.of_le (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤))).contDiffAt (by exact_mod_cast hα)]
  change ‖∑ c : OrderedFinpartition (α.1 + α.2), c.compAlongOrderedFinpartition
    (iteratedFDeriv ℝ c.length Φ (graphMap z x))
    (fun i => iteratedFDeriv ℝ (c.partSize i) (graphMap z) x)‖ ≤ _
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
  refine (c.norm_compAlongOrderedFinpartition_le _ _).trans ?_
  rw [← Finset.mul_sum]
  have hclen : c.length ≤ k := c.length_le.trans hα
  have hB0 : 0 ≤ Bd c.length := (norm_nonneg _).trans (hBd c.length hclen (graphMap z x))
  refine mul_le_mul (hBd c.length hclen _) ?_ (Finset.prod_nonneg fun _ _ => norm_nonneg _) hB0
  refine le_trans ?_ (Fintype.prod_sum fun i t => valueBound J (c.partSize i) t x).le
  refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => ?_
  refine norm_iterated_graph_le hz (c.partSize_pos i) x fun j w => hJ j _ ?_
  rw [beta_sum]
  exact c.partSize_le i

set_option maxHeartbeats 3200000 in
/-- Finite-order version of `SectionExp.Comp.comp_bound`: only requires `ContDiffOn ℝ k Φ Ω`. -/
theorem comp_bound_finite :
    ∀ (U V : Set PlaneCoord), IsOpen U → IsOpen V → IsChartRelCompact V U →
    ∀ (κ : Type) [Fintype κ] (Ω : Set (PlaneCoord × (κ → ℝ))), IsOpen Ω →
    ∀ (k : ℕ) (Φ : PlaneCoord × (κ → ℝ) → ℝ), ContDiffOn ℝ k Φ Ω →
    ∀ (Q : Set (PlaneCoord × (κ → ℝ))), IsCompact Q → Q ⊆ Ω →
    ∀ (p : ℝ≥0∞), IsSobolevExponent p → ChartSobolevPointwiseCondition k 0 p →
    ∀ M : ℝ, ∃ C : ℝ, ∀ z : PlaneCoord → κ → ℝ,
      ContinuousOn z U → (∀ y ∈ U, (y, z y) ∈ Q) →
      (∀ c, IsChartSobolev U k p (fun y => z y c)) →
      (∀ c, chartSobolevNorm U k p (fun y => z y c) ≤ M) →
      IsChartSobolev V k p (fun y => Φ (y, z y)) ∧
        chartSobolevNorm V k p (fun y => Φ (y, z y)) ≤ C := by
  intro U V hU hV hVU κ _ Ω hΩ k Φ hΦ Q hQ hQΩ p hp hk M
  classical
  have hk' : 2 < (k : ℝ) * p.toReal := by simpa [ChartSobolevPointwiseCondition] using hk
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp.1).ne'
  obtain ⟨Φ', hΦ', hΦ'c, hΦ'eq⟩ := cutoff_finite hΩ hQ hQΩ k Φ hΦ
  obtain ⟨Bd, hBd0, hBd⟩ := derivative_bound_finite hΦ' hΦ'c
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
  have hu : ∀ n, ContDiff ℝ (k : WithTop ℕ∞) (u n) := fun n =>
    hΦ'.comp ((graph_contDiff (hzn n)).of_le (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤)))
  set fn : ℕ × ℕ → ℕ → PlaneCoord → ℝ :=
    fun α n => chartWordDeriv (chartDirectionWord α) (u n) with hfndef
  have hlen : ∀ α : ℕ × ℕ, (chartDirectionWord α).length = α.1 + α.2 := by
    intro α; simp [chartDirectionWord]
  have hfnc : ∀ α : ℕ × ℕ, α.1 + α.2 ≤ k → ∀ n, Continuous (fn α n) := fun α hα n =>
    (word_contDiff_finite (hu n) (chartDirectionWord α) (by rw [hlen]; exact hα)).continuous
  let vecLim : PlaneCoord → (s : ℕ) → (Fin s → PlaneCoord) → PlaneCoord × (κ → ℝ) :=
    fun x s vs => (iteratedFDeriv ℝ s (id : PlaneCoord → PlaneCoord) x vs,
      fun j => ∑ w : Fin s → Fin 2, basisForm w vs * G j (beta w) x)
  let H : ℕ × ℕ → PlaneCoord → ℝ := fun α x =>
    ∑ c : OrderedFinpartition (chartDirectionWord α).length,
      iteratedFDeriv ℝ c.length Φ' (x, fun j => G j (0, 0) x)
        (fun m => vecLim x (c.partSize m) ((chartDirectionWord α).get ∘ c.emb m))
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
      have hun_len : ContDiff ℝ ((chartDirectionWord α).length : WithTop ℕ∞) (u n) :=
        (hu n).of_le (by exact_mod_cast (hlen α ▸ hα))
      rw [chartWordDeriv_eq_iteratedFDeriv_finite _ _ hun_len]
      simp only [hudef]
      rw [iteratedFDeriv_comp hΦ'.contDiffAt
        ((graph_contDiff (hzn n)).of_le (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤))).contDiffAt
        (by exact_mod_cast (hlen α ▸ hα))]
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
    have hclen : c.length ≤ k := c.length_le.trans ((hlen α).le.trans hα)
    have hm : Tendsto (fun n => iteratedFDeriv ℝ c.length Φ' (graphMap (zn n) x)) atTop
        (𝓝 (iteratedFDeriv ℝ c.length Φ' (x, fun j => G j (0, 0) x))) :=
      ((hΦ'.continuous_iteratedFDeriv (by exact_mod_cast hclen)).tendsto _).comp hg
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
      exact word_comp_bound_finite hΦ' Bd hBd (hzn n) α hα x fun j β hβ =>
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
      (fun n => (hfnc α hα n).aestronglyMeasurable) (hae α hα)
  have hHb : ∀ α : ℕ × ℕ, α.1 + α.2 ≤ k → eLpNorm (H α) p (volume.restrict V) ≤ Bα α :=
    fun α hα => (Lp.eLpNorm_lim_le_liminf_eLpNorm (p := p)
      (fun n => (hfnc α hα n).aestronglyMeasurable) (H α) (hae α hα)).trans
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
      (fun n => (hfnc α hα n).aestronglyMeasurable) (Bα α) (hBα α) (hfnb α hα) (hae α hα)
      hψc B1 hB1
    have l2 := tendsto_integral_mul (V := V) hp (f := fn α') (F := H α')
      (fun n => (hfnc α' hα' n).aestronglyMeasurable) (Bα α') (hBα α') (hfnb α' hα') (hae α' hα')
      hφd.continuous B2 hB2
    have hlen_lt : (chartDirectionWord α).length + 1 ≤ k := by
      have := congrArg List.length hw
      simp only [List.length_cons, hlen] at this ⊢
      omega
    have heq : ∀ n, (∫ x in V, fderiv ℝ φ x d * fn α n x) =
        -(∫ x in V, φ x * fn α' n x) := by
      intro n
      have h1 : ContDiffOn ℝ 1 (fn α n) V :=
        ((word_contDiff_finite (hu n) (chartDirectionWord α) (by omega)).of_le
          (by exact_mod_cast (show 1 ≤ k - (chartDirectionWord α).length by omega))).contDiffOn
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
    | zero => intro _; exact hbase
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
    | zero => intro h; exact hW0 b (by omega)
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

/-! ### Finite-order parametric integral and Taylor remainder -/

theorem contDiff_weighted_finite {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (n : ℕ) :
    ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      (G : E → F), ContDiff ℝ n G → HasCompactSupport G →
      ∀ w : ℝ → ℝ, Continuous w →
      ContDiff ℝ n (fun z : E × E => ∫ t in (0:ℝ)..1, w t • G (z.1 + t • z.2)) := by
  have hcont : ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
      [CompleteSpace F] (G : E → F), Continuous G → ∀ w : ℝ → ℝ, Continuous w →
      Continuous (fun z : E × E => ∫ t in (0:ℝ)..1, w t • G (z.1 + t • z.2)) := by
    intro F _ _ _ G hG w hw
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    have h1 : Continuous (fun q : (E × E) × ℝ => q.1.1 + q.2 • q.1.2) :=
      (continuous_fst.comp continuous_fst).add
        (continuous_snd.smul (continuous_snd.comp continuous_fst))
    exact (hw.comp continuous_snd).smul (hG.comp h1)
  induction n with
  | zero =>
    intro F _ _ _ G hG _ w hw
    rw [Nat.cast_zero, contDiff_zero]
    exact hcont F G hG.continuous w hw
  | succ n ih =>
    intro F _ _ _ G hG hGc w hw
    have hD : ContDiff ℝ n (fderiv ℝ G) :=
      hG.fderiv_right (by exact_mod_cast (show n + 1 ≤ n + 1 from le_rfl))
    have hDc : HasCompactSupport (fderiv ℝ G) := hGc.fderiv ℝ
    obtain ⟨M, hM⟩ := hDc.exists_bound_of_continuous hD.continuous
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
    set L : ℝ → (E × E) →L[ℝ] E := fun t =>
      ContinuousLinearMap.fst ℝ E E + t • ContinuousLinearMap.snd ℝ E E with hLdef
    have hLcont : Continuous L := continuous_const.add (continuous_id.smul continuous_const)
    have hLnorm : ∀ t ∈ Set.uIoc (0:ℝ) 1, ‖L t‖ ≤ 2 := by
      intro t ht
      rw [Set.uIoc_of_le (zero_le_one' ℝ)] at ht
      refine (norm_add_le _ _).trans ?_
      have h2 : ‖t • ContinuousLinearMap.snd ℝ E E‖ ≤ 1 := by
        refine (ContinuousLinearMap.opNorm_smul_le t _).trans ?_
        rw [Real.norm_eq_abs, abs_of_pos ht.1]
        exact mul_le_one₀ ht.2 (norm_nonneg _) (ContinuousLinearMap.norm_snd_le _ _ _)
      have h1 := ContinuousLinearMap.norm_fst_le ℝ E E
      linarith
    have hint : ∀ z : E × E, Continuous (fun t : ℝ => z.1 + t • z.2) := fun z =>
      continuous_const.add (continuous_id.smul continuous_const)
    have hF' : ∀ z : E × E, Continuous
        (fun t : ℝ => w t • (fderiv ℝ G (z.1 + t • z.2)).comp (L t)) := fun z =>
      hw.smul ((hD.continuous.comp (hint z)).clm_comp hLcont)
    have hfd : ∀ z₀ : E × E, HasFDerivAt
        (fun z : E × E => ∫ t in (0:ℝ)..1, w t • G (z.1 + t • z.2))
        (∫ t in (0:ℝ)..1, w t • (fderiv ℝ G (z₀.1 + t • z₀.2)).comp (L t)) z₀ := by
      intro z₀
      apply intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
        (F := fun (z : E × E) (t : ℝ) => w t • G (z.1 + t • z.2))
        (F' := fun (z : E × E) (t : ℝ) => w t • (fderiv ℝ G (z.1 + t • z.2)).comp (L t))
        (bound := fun t => |w t| * (M * 2)) (ε := 1) one_pos
      · exact Eventually.of_forall fun z =>
          (hw.smul (hG.continuous.comp (hint z))).aestronglyMeasurable
      · exact (hw.smul (hG.continuous.comp (hint z₀))).intervalIntegrable _ _
      · haveI : SecondCountableTopologyEither ℝ (E × E →L[ℝ] F) :=
          ⟨Or.inl inferInstance⟩
        exact (hF' z₀).aestronglyMeasurable
      · refine Eventually.of_forall fun t ht z _ => ?_
        refine (ContinuousLinearMap.opNorm_smul_le (w t) _).trans ?_
        rw [Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul (hM _) (hLnorm t ht) (norm_nonneg _) hM0)
      · exact (hw.abs.mul continuous_const).intervalIntegrable _ _
      · refine Eventually.of_forall fun t _ z _ => ?_
        have hA : HasFDerivAt (fun z : E × E => z.1 + t • z.2) (L t) z :=
          (hasFDerivAt_fst).add ((hasFDerivAt_snd).const_smul t)
        exact ((hG.differentiable (by exact_mod_cast Nat.succ_pos n) _).hasFDerivAt.comp z hA).const_smul
          (w t)
    have hfderiv : fderiv ℝ (fun z : E × E => ∫ t in (0:ℝ)..1, w t • G (z.1 + t • z.2)) =
        fun z =>
          (ContinuousLinearMap.compL ℝ (E × E) E F).flip (ContinuousLinearMap.fst ℝ E E)
              (∫ t in (0:ℝ)..1, w t • fderiv ℝ G (z.1 + t • z.2)) +
          (ContinuousLinearMap.compL ℝ (E × E) E F).flip (ContinuousLinearMap.snd ℝ E E)
              (∫ t in (0:ℝ)..1, (t * w t) • fderiv ℝ G (z.1 + t • z.2)) := by
      funext z
      rw [(hfd z).fderiv]
      have i1 : IntervalIntegrable (fun t => w t • fderiv ℝ G (z.1 + t • z.2)) volume 0 1 :=
        (hw.smul (hD.continuous.comp (hint z))).intervalIntegrable _ _
      have i2 : IntervalIntegrable (fun t => (t * w t) • fderiv ℝ G (z.1 + t • z.2))
          volume 0 1 :=
        ((continuous_id.mul hw).smul (hD.continuous.comp (hint z))).intervalIntegrable _ _
      rw [← ContinuousLinearMap.intervalIntegral_comp_comm _ i1,
        ← ContinuousLinearMap.intervalIntegral_comp_comm _ i2,
        ← intervalIntegral.integral_add]
      · refine intervalIntegral.integral_congr fun t _ => ?_
        refine ContinuousLinearMap.ext fun v => ?_
        simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply,
          ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.add_apply, hLdef, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_snd', map_add]
        rw [smul_add, ContinuousLinearMap.map_smul, smul_smul, mul_comm (w t) t]
      · exact ((ContinuousLinearMap.compL ℝ (E × E) E F).flip
          (ContinuousLinearMap.fst ℝ E E)).continuous.comp
          (hw.smul (hD.continuous.comp (hint z))) |>.intervalIntegrable _ _
      · exact ((ContinuousLinearMap.compL ℝ (E × E) E F).flip
          (ContinuousLinearMap.snd ℝ E E)).continuous.comp
          ((continuous_id.mul hw).smul (hD.continuous.comp (hint z))) |>.intervalIntegrable _ _
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun z => (hfd z).differentiableAt, fun h => absurd h (WithTop.natCast_ne_top n), ?_⟩
    rw [hfderiv]
    exact (((ContinuousLinearMap.compL ℝ (E × E) E F).flip
          (ContinuousLinearMap.fst ℝ E E)).contDiff.comp (ih (E →L[ℝ] F) _ hD hDc w hw)).add
      (((ContinuousLinearMap.compL ℝ (E × E) E F).flip
          (ContinuousLinearMap.snd ℝ E E)).contDiff.comp
        (ih (E →L[ℝ] F) _ hD hDc (fun t => t * w t) (continuous_id.mul hw)))

theorem contDiff_rem_finite {κ μ : Type} [Fintype κ] [DecidableEq κ] [Fintype μ]
    {n : ℕ} {Φ : (κ → ℝ) → (μ → ℝ)} (hΦ : ContDiff ℝ ((n + 2 : ℕ) : WithTop ℕ∞) Φ)
    (hc : HasCompactSupport Φ) (i j : κ) :
    ContDiff ℝ (n : WithTop ℕ∞) (rem Φ i j) := by
  have h1 : ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (fderiv ℝ Φ) :=
    hΦ.fderiv_right (by exact_mod_cast (show n + 1 + 1 ≤ n + 2 by omega))
  have h2 : ContDiff ℝ (n : WithTop ℕ∞) (fderiv ℝ (fderiv ℝ Φ)) :=
    h1.fderiv_right (by exact_mod_cast (show n + 1 ≤ n + 1 by omega))
  have hD : ContDiff ℝ (n : WithTop ℕ∞) (D2 Φ i j) :=
    (h2.clm_apply contDiff_const).clm_apply contDiff_const
  have hDc : HasCompactSupport (D2 Φ i j) :=
    ((hc.fderiv ℝ).fderiv ℝ).comp_left
      (g := fun L : (κ → ℝ) →L[ℝ] (κ → ℝ) →L[ℝ] (μ → ℝ) => L (Pi.single i 1) (Pi.single j 1))
      (by simp)
  exact contDiff_weighted_finite n (μ → ℝ) (D2 Φ i j) hD hDc (fun t => 1 - t)
    (continuous_const.sub continuous_id)

theorem taylor_finite {κ μ : Type} [Fintype κ] [DecidableEq κ] [Fintype μ]
    {Φ : (κ → ℝ) → (μ → ℝ)} (hΦ : ContDiff ℝ 2 Φ) (z v : κ → ℝ) :
    Φ (z + v) - Φ z - fderiv ℝ Φ z v = ∑ i, ∑ j, (v i * v j) • rem Φ i j (z, v) := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ Φ) := hΦ.fderiv_right (by norm_cast)
  have h2 : ContDiff ℝ 0 (fderiv ℝ (fderiv ℝ Φ)) := h1.fderiv_right (by norm_cast)
  have hline : ∀ t : ℝ, HasDerivAt (fun t : ℝ => z + t • v) v t := by
    intro t
    have h := ((hasDerivAt_id t).smul_const v).const_add z
    rwa [one_smul] at h
  have hg : ∀ t : ℝ, HasDerivAt
      (fun t : ℝ => Φ (z + t • v) + (1 - t) • fderiv ℝ Φ (z + t • v) v)
      ((1 - t) • fderiv ℝ (fderiv ℝ Φ) (z + t • v) v v) t := by
    intro t
    have a : HasDerivAt (fun t : ℝ => Φ (z + t • v)) (fderiv ℝ Φ (z + t • v) v) t :=
      (hΦ.differentiable (by norm_cast) _).hasFDerivAt.comp_hasDerivAt t (hline t)
    have b : HasDerivAt (fun t : ℝ => fderiv ℝ Φ (z + t • v))
        (fderiv ℝ (fderiv ℝ Φ) (z + t • v) v) t :=
      (h1.differentiable le_rfl _).hasFDerivAt.comp_hasDerivAt t (hline t)
    have c : HasDerivAt (fun t : ℝ => fderiv ℝ Φ (z + t • v) v)
        (fderiv ℝ (fderiv ℝ Φ) (z + t • v) v v) t := by
      have h := b.clm_apply (hasDerivAt_const t v)
      simpa using h
    have d : HasDerivAt (fun t : ℝ => 1 - t) (-1) t := (hasDerivAt_id t).const_sub 1
    have e := a.add (d.smul c)
    have key : fderiv ℝ Φ (z + t • v) v +
        ((1 - t) • fderiv ℝ (fderiv ℝ Φ) (z + t • v) v v +
          (-1 : ℝ) • fderiv ℝ Φ (z + t • v) v) =
        (1 - t) • fderiv ℝ (fderiv ℝ Φ) (z + t • v) v v := by
      rw [neg_one_smul]
      abel
    rw [key] at e
    exact e
  have hcont : Continuous (fun t : ℝ => z + t • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hint : IntervalIntegrable
      (fun t : ℝ => (1 - t) • fderiv ℝ (fderiv ℝ Φ) (z + t • v) v v) volume 0 1 :=
    ((continuous_const.sub continuous_id).smul
      (((h2.continuous.comp hcont).clm_apply continuous_const).clm_apply
        continuous_const)).intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hg t) hint
  have hlhs : Φ (z + v) - Φ z - fderiv ℝ Φ z v =
      ∫ t in (0:ℝ)..1, (1 - t) • fderiv ℝ (fderiv ℝ Φ) (z + t • v) v v := by
    rw [hftc]
    simp only [one_smul, sub_self, zero_smul, add_zero, sub_zero]
    abel
  have hexp : ∀ w : κ → ℝ, fderiv ℝ (fderiv ℝ Φ) w v v =
      ∑ i, ∑ j, (v i * v j) • D2 Φ i j w := by
    intro w
    have h : ∀ L : (κ → ℝ) →L[ℝ] (κ → ℝ) →L[ℝ] (μ → ℝ),
        L v v = ∑ i, ∑ j, (v i * v j) • L (Pi.single i 1) (Pi.single j 1) := by
      intro L
      calc L v v = L (∑ i, v i • (Pi.single i 1 : κ → ℝ))
            (∑ j, v j • (Pi.single j 1 : κ → ℝ)) := by rw [sum_single]
        _ = _ := by
          rw [map_sum L, ContinuousLinearMap.sum_apply]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [ContinuousLinearMap.map_smul L, ContinuousLinearMap.smul_apply,
            map_sum (L (Pi.single i 1)), Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [ContinuousLinearMap.map_smul, smul_smul]
    exact h _
  have hterm : ∀ i j : κ, IntervalIntegrable
      (fun t : ℝ => (v i * v j) • ((1 - t) • D2 Φ i j (z + t • v))) volume 0 1 := by
    intro i j
    exact (continuous_const.smul ((continuous_const.sub continuous_id).smul
      (((h2.continuous.comp hcont).clm_apply continuous_const).clm_apply
        continuous_const))).intervalIntegrable _ _
  rw [hlhs]
  have hcongr : (∫ t in (0:ℝ)..1, (1 - t) • fderiv ℝ (fderiv ℝ Φ) (z + t • v) v v) =
      ∫ t in (0:ℝ)..1, ∑ i, ∑ j, (v i * v j) • ((1 - t) • D2 Φ i j (z + t • v)) := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [hexp, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [smul_comm]
  rw [hcongr, intervalIntegral.integral_finset_sum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_finset_sum]
    · refine Finset.sum_congr rfl fun j _ => ?_
      exact intervalIntegral.integral_smul (v i * v j) _
    · intro j _; exact hterm i j
  · intro i _
    exact (continuous_finset_sum Finset.univ fun j _ =>
      continuous_const.smul ((continuous_const.sub continuous_id).smul
        (((h2.continuous.comp hcont).clm_apply continuous_const).clm_apply
          continuous_const))).intervalIntegrable _ _

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Pert.FiniteComp
