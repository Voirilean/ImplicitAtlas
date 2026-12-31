import Mathlib
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.SectionExp.Comp.Basic

/-!
# Finite-regularity composition bound `z ↦ Φ (·, z ·)` in `W^{k,p}`, `kp > 2`

Adapts `SectionExp.Comp.comp_bound` from `C^∞` nonlinearity `Φ` to finite `ContDiffOn ℝ N Φ Ω`
with `k ≤ N`, reusing the Hölder, mollifier, and convergence lemmas from `Comp.Basic` and `Comp.Jet`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Dbar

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

/-- Finite-regularity compactly supported cutoff of `Φ` near a compact subset `Q ⊆ Ω`. -/
theorem cutoff_finite {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω Q : Set E} (hΩ : IsOpen Ω) (hQ : IsCompact Q) (hQΩ : Q ⊆ Ω) (N : ℕ) (Φ : E → ℝ)
    (hΦ : ContDiffOn ℝ N Φ Ω) :
    ∃ Φ' : E → ℝ, ContDiff ℝ N Φ' ∧ HasCompactSupport Φ' ∧ ∀ z ∈ Q, Φ' z = Φ z := by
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
  have hf : ContDiff ℝ N (f : E → ℝ) := f.contMDiff.contDiff.of_le (mod_cast le_top)
  have hfc : HasCompactSupport (f : E → ℝ) :=
    IsCompact.of_isClosed_subset hQ.cthickening (isClosed_tsupport _) hts
  refine ⟨fun z => f z * Φ z, ?_, ?_, fun z hz => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ Ω
    · exact hf.contDiffAt.mul (hΦ.contDiffAt (hΩ.mem_nhds hz))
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
    · exact ⟨0, le_rfl, fun hle => absurd hle hr⟩
  choose Bd hBd0 hBd using h
  exact ⟨Bd, hBd0, fun n hn => hBd n hn⟩

theorem word_contDiff_finite {u : PlaneCoord → ℝ} {N : ℕ} (hu : ContDiff ℝ N u) :
    ∀ (w : List PlaneCoord), w.length ≤ N →
      ContDiff ℝ ((N - w.length : ℕ) : ℕ∞) (chartWordDeriv w u)
  | [], _ => by simpa using hu
  | v :: w, hlen => by
    have h := word_contDiff_finite hu w (by simp at hlen; omega)
    have hstep : (((N - (v :: w).length : ℕ) : ℕ∞) : WithTop ℕ∞) + 1 ≤
        (((N - w.length : ℕ) : ℕ∞) : WithTop ℕ∞) := by
      have : N - (v :: w).length + 1 ≤ N - w.length := by simp at hlen ⊢; omega
      exact_mod_cast this
    exact (h.fderiv_right hstep).clm_apply contDiff_const

theorem chartWordDeriv_eq_iteratedFDeriv_finite {u : PlaneCoord → ℝ} :
    ∀ (w : List PlaneCoord), ContDiff ℝ (w.length : ℕ) u → ∀ x,
      chartWordDeriv w u x = iteratedFDeriv ℝ w.length u x (fun i => w.get i)
  | [], _, x => by
    simp [chartWordDeriv, iteratedFDeriv_zero_apply]
  | v :: ws, hu, x => by
    have hws : ContDiff ℝ (ws.length : ℕ) u := hu.of_le (by simp)
    have ih : chartWordDeriv ws u = fun y => iteratedFDeriv ℝ ws.length u y (fun i => ws.get i) :=
      funext (chartWordDeriv_eq_iteratedFDeriv_finite ws hws)
    show fderiv ℝ (chartWordDeriv ws u) x v =
      iteratedFDeriv ℝ (ws.length + 1) u x (fun i => (v :: ws).get i)
    rw [ih]
    have h1 : ContDiff ℝ 1 (iteratedFDeriv ℝ ws.length u) :=
      hu.iteratedFDeriv_right (m := 1) (by
        have : 1 + ws.length = (v :: ws).length := by simp [add_comm]
        exact_mod_cast this.le)
    have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ ws.length u) x :=
      h1.differentiable le_rfl x
    let ev : ContinuousMultilinearMap ℝ (fun _ : Fin ws.length => PlaneCoord) ℝ →L[ℝ] ℝ :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin ws.length => PlaneCoord) ℝ (fun i => ws.get i)
    have hfd : fderiv ℝ (fun y => ev (iteratedFDeriv ℝ ws.length u y)) x =
        ev.comp (fderiv ℝ (iteratedFDeriv ℝ ws.length u) x) :=
      (ev.hasFDerivAt.comp x hdiff.hasFDerivAt).fderiv
    change fderiv ℝ (fun y => ev (iteratedFDeriv ℝ ws.length u y)) x v = _
    rw [hfd, ContinuousLinearMap.comp_apply]
    change fderiv ℝ (iteratedFDeriv ℝ ws.length u) x v (fun i => ws.get i) = _
    rw [iteratedFDeriv_succ_apply_left]
    rfl

theorem orderedFinpartition_length_le {r : ℕ} (c : OrderedFinpartition r) : c.length ≤ r := by
  have hsize : ∑ i : Fin c.length, c.partSize i = r := by
    have := Fintype.card_congr c.equivSigma
    simpa [Fintype.card_sigma] using this
  calc c.length = ∑ _i : Fin c.length, 1 := by simp
    _ ≤ ∑ i : Fin c.length, c.partSize i := Finset.sum_le_sum fun i _ => c.partSize_pos i
    _ = r := hsize

theorem word_comp_bound_finite {κ : Type} [Fintype κ] {N : ℕ}
    {Φ : PlaneCoord × (κ → ℝ) → ℝ} (hΦ : ContDiff ℝ N Φ) (Bd : ℕ → ℝ)
    (hBd : ∀ n ≤ N, ∀ p, ‖iteratedFDeriv ℝ n Φ p‖ ≤ Bd n) {z : κ → PlaneCoord → ℝ}
    {J : κ → ℕ × ℕ → PlaneCoord → ℝ} (hz : ∀ j (m : ℕ), ContDiff ℝ m (z j)) (α : ℕ × ℕ)
    (hαN : α.1 + α.2 ≤ N) (x : PlaneCoord)
    (hJ : ∀ j (β : ℕ × ℕ), β.1 + β.2 ≤ α.1 + α.2 →
      chartWordDeriv (chartDirectionWord β) (z j) x = J j β x) :
    ‖chartWordDeriv (chartDirectionWord α) (Φ ∘ graphMap z) x‖ ≤
      ∑ c : OrderedFinpartition (α.1 + α.2),
        ∑ f : (i : Fin c.length) → Option (κ × (Fin (c.partSize i) → Fin 2)),
          Bd c.length * ∏ i, valueBound J (c.partSize i) (f i) x := by
  classical
  have hg := graph_contDiff hz
  have hu : ContDiff ℝ N (Φ ∘ graphMap z) := hΦ.comp (hg.of_le (mod_cast le_top))
  have hlen : (chartDirectionWord α).length = α.1 + α.2 := by simp [chartDirectionWord]
  have hunit : ∀ v ∈ chartDirectionWord α, ‖v‖ = 1 := by
    intro v hv
    simp only [chartDirectionWord, List.mem_append, List.mem_replicate] at hv
    rcases hv with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [planeDir]
  have h1 : ‖chartWordDeriv (chartDirectionWord α) (Φ ∘ graphMap z) x‖ ≤
      ‖iteratedFDeriv ℝ (α.1 + α.2) (Φ ∘ graphMap z) x‖ := by
    rw [chartWordDeriv_eq_iteratedFDeriv_finite _ (hu.of_le (by rw [hlen]; exact_mod_cast hαN)),
      ← hlen]
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
    have h2 : ∏ i : Fin (chartDirectionWord α).length, ‖(chartDirectionWord α).get i‖ = 1 :=
      Finset.prod_eq_one fun i _ => hunit _ (List.mem_iff_get.2 ⟨i, rfl⟩)
    rw [h2, mul_one]
  refine h1.trans ?_
  rw [iteratedFDeriv_comp hΦ.contDiffAt (hg.of_le (mod_cast le_top)).contDiffAt
    (by exact_mod_cast hαN)]
  change ‖∑ c : OrderedFinpartition (α.1 + α.2), c.compAlongOrderedFinpartition
    (iteratedFDeriv ℝ c.length Φ (graphMap z x))
    (fun i => iteratedFDeriv ℝ (c.partSize i) (graphMap z) x)‖ ≤ _
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
  refine (c.norm_compAlongOrderedFinpartition_le _ _).trans ?_
  rw [← Finset.mul_sum]
  have hcN : c.length ≤ N := (orderedFinpartition_length_le c).trans hαN
  have hB0 : 0 ≤ Bd c.length := (norm_nonneg _).trans (hBd _ hcN (graphMap z x))
  refine mul_le_mul (hBd _ hcN _) ?_ (Finset.prod_nonneg fun _ _ => norm_nonneg _) hB0
  refine le_trans ?_ (Fintype.prod_sum fun i t => valueBound J (c.partSize i) t x).le
  refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => ?_
  refine norm_iterated_graph_le hz (c.partSize_pos i) x fun j w => hJ j _ ?_
  rw [beta_sum]
  exact c.partSize_le i

set_option maxHeartbeats 3200000 in
/-- Finite-regularity version of `Comp.comp_bound`: requires only `ContDiffOn ℝ N Φ Ω` with
`k ≤ N`. -/
theorem comp_bound_finite
    (U V : Set PlaneCoord) (hU : IsOpen U) (hV : IsOpen V) (hVU : IsChartRelCompact V U)
    (κ : Type) [Fintype κ] (Ω : Set (PlaneCoord × (κ → ℝ))) (hΩ : IsOpen Ω)
    (N : ℕ) (Φ : PlaneCoord × (κ → ℝ) → ℝ) (hΦ : ContDiffOn ℝ N Φ Ω)
    (Q : Set (PlaneCoord × (κ → ℝ))) (hQ : IsCompact Q) (hQΩ : Q ⊆ Ω)
    (k : ℕ) (hkN : k ≤ N) (p : ℝ≥0∞) (hp : IsSobolevExponent p)
    (hk : ChartSobolevPointwiseCondition k 0 p) (M : ℝ) :
    ∃ C : ℝ, ∀ z : PlaneCoord → κ → ℝ,
      ContinuousOn z U → (∀ y ∈ U, (y, z y) ∈ Q) →
      (∀ c, IsChartSobolev U k p (fun y => z y c)) →
      (∀ c, chartSobolevNorm U k p (fun y => z y c) ≤ M) →
      IsChartSobolev V k p (fun y => Φ (y, z y)) ∧
        chartSobolevNorm V k p (fun y => Φ (y, z y)) ≤ C := by
  classical
  have hk' : 2 < (k : ℝ) * p.toReal := by simpa [ChartSobolevPointwiseCondition] using hk
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp.1).ne'
  obtain ⟨Φ', hΦ', hΦ'c, hΦ'eq⟩ := cutoff_finite hΩ hQ hQΩ N Φ hΦ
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
  have hu : ∀ n, ContDiff ℝ N (u n) := fun n => hΦ'.comp ((graph_contDiff (hzn n)).of_le (mod_cast le_top))
  set fn : ℕ × ℕ → ℕ → PlaneCoord → ℝ :=
    fun α n => chartWordDeriv (chartDirectionWord α) (u n) with hfndef
  have hlen : ∀ α : ℕ × ℕ, (chartDirectionWord α).length = α.1 + α.2 := by
    intro α; simp [chartDirectionWord]
  have hfnc : ∀ α : ℕ × ℕ, α.1 + α.2 ≤ k → ∀ n, Continuous (fn α n) := fun α hα n =>
    (word_contDiff_finite (hu n) _ (by rw [hlen]; omega)).continuous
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
      rw [chartWordDeriv_eq_iteratedFDeriv_finite _ ((hu n).of_le (by rw [hlen]; exact_mod_cast (hα.trans hkN)))]
      simp only [hudef]
      rw [iteratedFDeriv_comp hΦ'.contDiffAt ((graph_contDiff (hzn n)).of_le (mod_cast le_top)).contDiffAt
        (by rw [hlen]; exact_mod_cast (hα.trans hkN))]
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
    have hcN : c.length ≤ N := (orderedFinpartition_length_le c).trans ((hlen α).le.trans (hα.trans hkN))
    have hm : Tendsto (fun n => iteratedFDeriv ℝ c.length Φ' (graphMap (zn n) x)) atTop
        (𝓝 (iteratedFDeriv ℝ c.length Φ' (x, fun j => G j (0, 0) x))) :=
      ((hΦ'.continuous_iteratedFDeriv (by exact_mod_cast hcN)).tendsto _).comp hg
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
      exact word_comp_bound_finite hΦ' Bd hBd (hzn n) α (hα.trans hkN) x fun j β hβ =>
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
    have hlen_lt : (chartDirectionWord α).length + 1 ≤ N := by
      have h1 : (chartDirectionWord α').length = (chartDirectionWord α).length + 1 := by
        rw [hw]; simp
      rw [hlen] at h1
      omega
    have heq : ∀ n, (∫ x in V, fderiv ℝ φ x d * fn α n x) =
        -(∫ x in V, φ x * fn α' n x) := by
      intro n
      have h1 : ContDiffOn ℝ 1 (fn α n) V :=
        ((word_contDiff_finite (hu n) _ (by omega)).of_le
          (show ((1 : ℕ) : WithTop ℕ∞) ≤ (((N - (chartDirectionWord α).length : ℕ) : ℕ∞) : WithTop ℕ∞) from
            WithTop.coe_le_coe.mpr (Nat.cast_le.mpr (by omega)))).contDiffOn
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

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Dbar

end
