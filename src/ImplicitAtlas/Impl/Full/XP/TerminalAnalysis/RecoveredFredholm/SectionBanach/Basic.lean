import ImplicitAtlas.Impl.Full.EL.SobolevSectionsBanach.Algebra
import ImplicitAtlas.Impl.Full.EL.SobolevChartCalculus.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionAtlas.ChartGeometry.Basic
import ImplicitAtlas.Specs.Full.EL.SectionBanach

/-!
# The Sobolev sections of a bundle form a Banach space up to almost-everywhere equivalence

Pardon, arXiv:1309.2370v6, (B.1.6) and §B.4 (with Remark C.4.2): `W^{k,p}(C̃, E)` with the norm
computed on the cores of a finite atlas is complete and its norm is definite, `1 < p < ∞`.

* definiteness: a section of norm zero vanishes on every core; the chart changes preserve null
  sets and the transition matrices are invertible, so it vanishes on every full chart target;
* completeness: the components converge in `W^{k,p}` of every core; the limits are compatible on
  overlaps; they are glued by choosing at every point a chart whose core contains it, and the
  norm convergence on a core follows from a finite cover by discs.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionBanach

open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
open ImplicitAtlas.Full.EL.Impl.SobolevChartBanach
open ImplicitAtlas.Full.EL.Impl.SobolevSectionsBanach.Algebra
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionAtlas.ChartGeometry
open MeasureTheory Filter
open scoped ENNReal Topology

/-! ### Restriction of weak jets -/

private theorem setIntegral_eq_of_vanish' {W : Set PlaneCoord} {h : PlaneCoord → ℝ}
    (hh : ∀ x, x ∉ W → h x = 0) : ∫ x in W, h x = ∫ x, h x :=
  setIntegral_eq_integral_of_forall_compl_eq_zero hh

private theorem weakDeriv_restrict' {U V : Set PlaneCoord} (hVU : V ⊆ U) {v : PlaneCoord}
    {f g : PlaneCoord → ℝ} (h : chartWeakDeriv U v f g) : chartWeakDeriv V v f g := by
  refine ⟨h.1.mono_set hVU, h.2.1.mono_set hVU, fun φ hφ => ?_⟩
  have hφU : IsChartTestFunction U φ := ⟨hφ.1, hφ.2.1, hφ.2.2.trans hVU⟩
  have h0 : ∀ x, x ∉ V → φ x = 0 := fun x hx =>
    image_eq_zero_of_nmem_tsupport fun hm => hx (hφ.2.2 hm)
  have h1 : ∀ x, x ∉ V → fderiv ℝ φ x = 0 := fun x hx => by
    by_contra hne
    exact hx (hφ.2.2 (support_fderiv_subset ℝ hne))
  have hV1 : ∀ x, x ∉ V → f x * (fderiv ℝ φ x) v = 0 := fun x hx => by simp [h1 x hx]
  have hV2 : ∀ x, x ∉ V → g x * φ x = 0 := fun x hx => by simp [h0 x hx]
  rw [setIntegral_eq_of_vanish' hV1, setIntegral_eq_of_vanish' hV2,
    ← setIntegral_eq_of_vanish' (W := U) fun x hx => hV1 x fun hm => hx (hVU hm),
    ← setIntegral_eq_of_vanish' (W := U) fun x hx => hV2 x fun hm => hx (hVU hm)]
  exact h.2.2 φ hφU

private theorem weakWord_restrict' {U V : Set PlaneCoord} (hVU : V ⊆ U) (w : List PlaneCoord)
    {f g : PlaneCoord → ℝ} (h : chartWeakDerivWord U w f g) : chartWeakDerivWord V w f g := by
  induction w generalizing g with
  | nil =>
    change f =ᵐ[volume.restrict U] g at h
    exact ae_restrict_of_ae_restrict_of_subset hVU h
  | cons v w ih =>
    obtain ⟨f', hw, hv⟩ := h
    exact ⟨f', ih hw, weakDeriv_restrict' hVU hv⟩

private theorem jet_restrict' {U V : Set PlaneCoord} (hVU : V ⊆ U) {k : ℕ} {p : ℝ≥0∞}
    {f : PlaneCoord → ℝ} {G : ℕ × ℕ → PlaneCoord → ℝ} (h : HasChartWeakJet U k p f G) :
    HasChartWeakJet V k p f G := fun ab hab =>
  ⟨weakWord_restrict' hVU _ (h ab hab).1,
    (h ab hab).2.mono_measure (Measure.restrict_mono hVU le_rfl)⟩

/-! ### Facts about one chart -/

private theorem zero_mem_idx (k : ℕ) : (0, 0) ∈ chartMultiIndices k := by
  simp [chartMultiIndices]

private theorem aesm_of_sobolev {U : Set PlaneCoord} {k : ℕ} {p : ℝ≥0∞} {f : PlaneCoord → ℝ}
    (hf : IsChartSobolev U k p f) : AEStronglyMeasurable f (volume.restrict U) := by
  obtain ⟨G, hG⟩ := hf
  have h := hG (0, 0) (zero_mem_idx k)
  have e : f =ᵐ[volume.restrict U] G (0, 0) := h.1
  exact h.2.aestronglyMeasurable.congr e.symm

private theorem sob_neg {U : Set PlaneCoord} {k : ℕ} {p : ℝ≥0∞} {g : PlaneCoord → ℝ}
    (hg : IsChartSobolev U k p g) : IsChartSobolev U k p (fun x => -1 * g x) := by
  obtain ⟨G, hG⟩ := hg
  exact ⟨_, smulJet U k p (-1) g G hG⟩

private theorem sob_sub {U : Set PlaneCoord} (hU : IsOpen U) {k : ℕ} {p : ℝ≥0∞}
    (hp : IsSobolevExponent p) {f g : PlaneCoord → ℝ} (hf : IsChartSobolev U k p f)
    (hg : IsChartSobolev U k p g) : IsChartSobolev U k p (fun x => f x - g x) := by
  obtain ⟨F, hF⟩ := hf
  obtain ⟨G, hG⟩ := hg
  have h := addJet U hU k p hp f (fun x => -1 * g x) F _ hF (smulJet U k p (-1) g G hG)
  exact ⟨_, by simpa only [neg_one_mul, ← sub_eq_add_neg] using h⟩

private theorem norm_sub_le' {U : Set PlaneCoord} (hU : IsOpen U) {k : ℕ} {p : ℝ≥0∞}
    (hp : IsSobolevExponent p) {f g : PlaneCoord → ℝ} (hf : IsChartSobolev U k p f)
    (hg : IsChartSobolev U k p g) :
    chartSobolevNorm U k p (fun x => f x - g x) ≤
      chartSobolevNorm U k p f + chartSobolevNorm U k p g := by
  have h := chartNorm_add_le U hU k p hp f _ hf (sob_neg hg)
  rw [chartNorm_smul U hU k p hp (-1) g hg, abs_neg, abs_one, one_mul] at h
  simpa only [neg_one_mul, ← sub_eq_add_neg] using h

/-- Completeness of `W^{k,p}(U)` for functions. -/
private theorem chart_complete (U : Set PlaneCoord) (hU : IsOpen U) (k : ℕ) (p : ℝ≥0∞)
    (hp : IsSobolevExponent p) (f : ℕ → PlaneCoord → ℝ) (hf : ∀ n, IsChartSobolev U k p (f n))
    (hc : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ m n, N ≤ m → N ≤ n →
      chartSobolevNorm U k p (fun x => f m x - f n x) < ε) :
    ∃ g, IsChartSobolev U k p g ∧
      Tendsto (fun n => chartSobolevNorm U k p (fun x => f n x - g x)) atTop (𝓝 0) := by
  let u : ℕ → PlaneCoord →ₘ[volume.restrict U] ℝ :=
    fun n => AEEqFun.mk (f n) (aesm_of_sobolev (hf n))
  have hco (n : ℕ) : (u n : PlaneCoord → ℝ) =ᵐ[volume.restrict U] f n := AEEqFun.coeFn_mk _ _
  have hmem (n : ℕ) : u n ∈ ChartSobolevClasses U k p := by
    obtain ⟨G, hG⟩ := hf n
    exact ⟨G, (hasChartWeakJet_congr (hco n).symm G).mp hG⟩
  have hdiff (m n : ℕ) : ((u m - u n : PlaneCoord →ₘ[volume.restrict U] ℝ) : PlaneCoord → ℝ)
      =ᵐ[volume.restrict U] fun x => f m x - f n x :=
    (AEEqFun.coeFn_sub _ _).trans ((hco m).sub (hco n))
  obtain ⟨v, hv, hlim⟩ := (chartClassBanach U hU k p hp).2.2.2.2 u hmem (fun ε hε => by
    obtain ⟨N, hN⟩ := hc ε hε
    refine ⟨N, fun i j hi hj => ?_⟩
    show chartSobolevNorm U k p
      ((u i - u j : PlaneCoord →ₘ[volume.restrict U] ℝ) : PlaneCoord → ℝ) < ε
    rw [chartSobolevNorm_congr_ae (hdiff i j)]
    exact hN i j hi hj)
  refine ⟨v, hv, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := hlim ε hε
  refine ⟨N, fun n hn => ?_⟩
  have e : ((u n - v : PlaneCoord →ₘ[volume.restrict U] ℝ) : PlaneCoord → ℝ)
      =ᵐ[volume.restrict U] fun x => f n x - v x :=
    (AEEqFun.coeFn_sub _ _).trans ((hco n).sub (Filter.EventuallyEq.refl _ _))
  have h : chartSobolevNorm U k p
      ((u n - v : PlaneCoord →ₘ[volume.restrict U] ℝ) : PlaneCoord → ℝ) < ε := hN n hn
  rw [chartSobolevNorm_congr_ae e] at h
  have h0 : 0 ≤ chartSobolevNorm U k p (fun x => f n x - v x) := ENNReal.toReal_nonneg
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
  exact h

/-- The `p`-th power of the norm is subadditive over a finite open cover. -/
private theorem normPow_le_cover {U : Set PlaneCoord} (hU : IsOpen U) {m : ℕ}
    (W : Fin m → Set PlaneCoord) (hW : ∀ j, IsOpen (W j)) (hcov : U ⊆ ⋃ j, W j) {k : ℕ}
    {p : ℝ≥0∞} {f : PlaneCoord → ℝ} (hfU : IsChartSobolev U k p f)
    (hfW : ∀ j, IsChartSobolev (W j) k p f) :
    chartSobolevNormPow U k p f ≤ ∑ j, chartSobolevNormPow (W j) k p f := by
  obtain ⟨H, hH⟩ := hfU
  rw [weakJetNormAgreement_ae U hU k p f H hH]
  have hsplit : chartJetNormPow U k p H ≤ ∑ j, chartJetNormPow (U ∩ W j) k p H := by
    unfold chartJetNormPow
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun ab _ => ?_
    have hsub : U ⊆ ⋃ j, U ∩ W j := fun x hx => by
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hcov hx)
      exact Set.mem_iUnion.mpr ⟨j, hx, hj⟩
    refine (lintegral_mono_set hsub).trans ((lintegral_iUnion_le _ _).trans ?_)
    rw [tsum_fintype]
  refine hsplit.trans (Finset.sum_le_sum fun j _ => ?_)
  obtain ⟨G, hG⟩ := hfW j
  have hUW : IsOpen (U ∩ W j) := hU.inter (hW j)
  rw [← weakJetNormAgreement_ae (U ∩ W j) hUW k p f H (jet_restrict' Set.inter_subset_left hH),
    weakJetNormAgreement_ae (W j) (hW j) k p f G hG]
  refine (iInf₂_le G (jet_restrict' Set.inter_subset_right hG)).trans ?_
  exact Finset.sum_le_sum fun _ _ =>
    lintegral_mono' (Measure.restrict_mono Set.inter_subset_right le_rfl) le_rfl

private theorem normPow_eq {U : Set PlaneCoord} (hU : IsOpen U) {k : ℕ} {p : ℝ≥0∞}
    (hp : IsSobolevExponent p) {f : PlaneCoord → ℝ} (hf : IsChartSobolev U k p f) :
    chartSobolevNormPow U k p f = ENNReal.ofReal (chartSobolevNorm U k p f) ^ p.toReal := by
  have hq : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp.1).ne' hp.2.ne
  have hfin : chartSobolevENorm U k p f ≠ ⊤ :=
    (aeInvariant U hU k p hp f f (Filter.EventuallyEq.refl _ _) hf).2.1
  unfold chartSobolevNorm
  rw [ENNReal.ofReal_toReal hfin]
  unfold chartSobolevENorm
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hq.ne', ENNReal.rpow_one]

private theorem tendsto_norm_cover {U : Set PlaneCoord} (hU : IsOpen U) {m : ℕ}
    (W : Fin m → Set PlaneCoord) (hW : ∀ j, IsOpen (W j)) (hcov : U ⊆ ⋃ j, W j) {k : ℕ}
    {p : ℝ≥0∞} (hp : IsSobolevExponent p) (F : ℕ → PlaneCoord → ℝ)
    (hFU : ∀ n, IsChartSobolev U k p (F n)) (hFW : ∀ n j, IsChartSobolev (W j) k p (F n))
    (hlim : ∀ j, Tendsto (fun n => chartSobolevNorm (W j) k p (F n)) atTop (𝓝 0)) :
    Tendsto (fun n => chartSobolevNorm U k p (F n)) atTop (𝓝 0) := by
  have hq : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp.1).ne' hp.2.ne
  have hpiece (j : Fin m) :
      Tendsto (fun n => chartSobolevNormPow (W j) k p (F n)) atTop (𝓝 0) := by
    have h := (ENNReal.tendsto_ofReal (hlim j)).ennrpow_const p.toReal
    rw [ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hq] at h
    exact h.congr fun n => (normPow_eq (hW j) hp (hFW n j)).symm
  have hsum : Tendsto (fun n => ∑ j, chartSobolevNormPow (W j) k p (F n)) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finset_sum Finset.univ fun j _ => hpiece j
  have hUpow : Tendsto (fun n => chartSobolevNormPow U k p (F n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le _)
      (fun n => normPow_le_cover hU W hW hcov (hFU n) (hFW n))
  have h := hUpow.ennrpow_const (1 / p.toReal)
  rw [ENNReal.zero_rpow_of_pos (by positivity)] at h
  exact (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h

private theorem ae_of_locally {α : Type*} {D : Set PlaneCoord} (hD : IsOpen D)
    (f g : PlaneCoord → α)
    (h : ∀ y ∈ D, ∃ r : ℝ, 0 < r ∧ Metric.closedBall y r ⊆ D ∧
      f =ᵐ[volume.restrict (Metric.ball y r)] g) :
    f =ᵐ[volume.restrict D] g := by
  rw [Filter.EventuallyEq, ae_iff, Measure.restrict_apply' hD.measurableSet]
  apply measure_null_of_locally_null
  intro y hy
  obtain ⟨r, hr, _, hae⟩ := h y hy.2
  refine ⟨Metric.ball y r ∩ ({x | ¬ f x = g x} ∩ D), ?_, ?_⟩
  · exact inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds y hr)) self_mem_nhdsWithin
  · rw [Filter.EventuallyEq, ae_iff, Measure.restrict_apply' Metric.isOpen_ball.measurableSet]
      at hae
    refine measure_mono_null ?_ hae
    intro x hx
    exact ⟨hx.2.1, hx.1⟩

/-! ### The bundle over the atlas -/

section Sections

variable {Surf A ι : Type} [TopologicalSpace Surf] [Fintype A] [Fintype ι] [DecidableEq ι]
  (S : ChartSystem Surf A) (T : BundleCocycle S ι) (hS : SmoothNormalizedAtlas S T)
  (k : ℕ) (p : ℝ≥0∞) (hp : IsSobolevExponent p)

/-- A compatible family is obtained on a chart `b` from its expression in the chart `a`. -/
private theorem compat_on {s : SectionFamily A ι} (hs : IsCompatibleFamily S T s) (a b : A)
    (W : Set PlaneCoord) (hW : W ⊆ coreChangeSet S S a b) (hWm : MeasurableSet W) :
    s b =ᵐ[volume.restrict W] fun y =>
      (T.trans a b ((S.chart b).symm y)).mulVec (s a (S.chart a ((S.chart b).symm y))) := by
  have hsub : W ⊆ ((S.chart b).symm.trans (S.chart a)).source := fun y hy =>
    ⟨(hW hy).1, (hW hy).2.1⟩
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (hs b a), ae_restrict_mem hWm]
    with y h hy
  have hb : (S.chart b).symm y ∈ (S.chart b).source := (S.chart b).map_target (hW hy).1
  have ha : (S.chart b).symm y ∈ (S.chart a).source := (hW hy).2.1
  rw [h, Matrix.mulVec_mulVec, T.trans_comp b a b _ hb ha hb, T.trans_self b _ hb,
    Matrix.one_mulVec]

include hS hp in
/-- Transport of a section from the core of the chart `a` to a disc in the chart `b`. -/
private theorem transfer (a b : A) (W : Set PlaneCoord) (hW : IsOpen W)
    (hWc : IsChartRelCompact W (coreChangeSet S S a b)) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : PlaneCoord → ι → ℝ, IsChartSobolevVec (S.core a) k p f →
      IsChartSobolevVec W k p (fun y =>
        (T.trans a b ((S.chart b).symm y)).mulVec (f (S.chart a ((S.chart b).symm y)))) ∧
      chartSobolevNormVec W k p (fun y =>
        (T.trans a b ((S.chart b).symm y)).mulVec (f (S.chart a ((S.chart b).symm y)))) ≤
        C * chartSobolevNormVec (S.core a) k p f := by
  set D := coreChangeSet S S a b with hDdef
  have hD : IsOpen D := isOpen_coreChangeSet S T hS S T hS a b
  have hDU : D ⊆ ((S.chart b).symm.trans (S.chart a)).source := fun y hy => ⟨hy.1, hy.2.1⟩
  have hsm : ∀ r : ℕ, ContDiffOn ℝ r (fun y => S.chart a ((S.chart b).symm y)) D :=
    fun r => ((hS.2 b a).1 r).mono hDU
  have hmaps : Set.MapsTo (fun y => S.chart a ((S.chart b).symm y)) D (S.core a) :=
    fun y hy => hy.2.2
  have hinv := change_hasSmoothChartInverse S T hS S T hS (isSmoothChange_self S T hS b a) D hD hDU
  obtain ⟨C, hC, V', hV', hV'c, _, hpull⟩ := chartCalculus.2.1 ι D (S.core a) hD (S.isOpen_core a)
    _ hsm hmaps hinv k p hp W hW hWc
  have hM : ∀ r : ℕ, ContDiffOn ℝ r
      (fun y i j => T.trans a b ((S.chart b).symm y) i j)
      ((S.chart b).symm.trans (S.chart a)).source := fun r =>
    smooth_matrix_change S S (isSmoothChange_self S T hS a b) (fun a b x => T.trans a b x)
      (fun r => (hS.2 a b).2 r) r
  obtain ⟨C', hC', hmul⟩ := chartCalculus.2.2.1 ι ((S.chart b).symm.trans (S.chart a)).source
    (isOpen_changeDomain S T hS S T hS b a) (fun y => T.trans a b ((S.chart b).symm y)) hM k p hp
    W hW ⟨hWc.1, hWc.2.trans hDU⟩
  have hV'sub : V' ⊆ S.core a := subset_closure.trans hV'c.2
  refine ⟨C' * C, mul_pos hC' hC, fun f hf => ?_⟩
  have hfV := isChartSobolevVec_restrict (S.core a) V' hV' hV'sub k p hf
  obtain ⟨h1, h2⟩ := hpull f hfV
  obtain ⟨h3, h4⟩ := hmul _ h1
  refine ⟨h3, h4.trans ?_⟩
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (h2.trans ?_) hC'.le
  exact mul_le_mul_of_nonneg_left
    (chartSobolevNormVec_restrict (S.core a) V' hV' hV'sub k p hf) hC.le

private theorem normVec_nonneg (U : Set PlaneCoord) (f : PlaneCoord → ι → ℝ) :
    0 ≤ chartSobolevNormVec U k p f :=
  Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg

private theorem norm_le_normVec (U : Set PlaneCoord) (f : PlaneCoord → ι → ℝ) (i : ι) :
    chartSobolevNorm U k p (fun x => f x i) ≤ chartSobolevNormVec U k p f :=
  Finset.single_le_sum (f := fun i => chartSobolevNorm U k p fun x => f x i)
    (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ i)

include hS hp in
/-- **Definiteness** of the norm on almost-everywhere classes. -/
theorem sections_definite : SectionNormDefinite S T k p := by
  intro s hs
  constructor
  · intro h0 a
    have hcore (b : A) : s b =ᵐ[volume.restrict (S.core b)] 0 := by
      have hb : chartSobolevNormVec (S.core b) k p (s b) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun a _ => normVec_nonneg k p (S.core a) (s a)).mp h0 b
          (Finset.mem_univ b)
      have hi (i : ι) : ∀ᵐ x ∂(volume.restrict (S.core b)), s b x i = 0 := by
        have h : chartSobolevNorm (S.core b) k p (fun x => s b x i) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun i _ => ENNReal.toReal_nonneg).mp hb i
            (Finset.mem_univ i)
        exact (chartNorm_eq_zero_iff (S.core b) (S.isOpen_core b) k p hp _ (hs.2 b i)).mp h
      filter_upwards [ae_all_iff.mpr hi] with x hx
      exact funext hx
    have hz (b : A) : s a =ᵐ[volume.restrict (coreChangeSet S S b a)] 0 := by
      set W := coreChangeSet S S b a with hWdef
      have hW : IsOpen W := isOpen_coreChangeSet S T hS S T hS b a
      have hWsub : W ⊆ ((S.chart a).symm.trans (S.chart b)).source := fun y hy => ⟨hy.1, hy.2.1⟩
      have h1 := change_ae S S (isSmoothChange_self S T hS a b) (S.core b) W hW hWsub
        (fun y hy => hy.2.2) (s b) 0 (hcore b)
      filter_upwards [compat_on S T hs.1 b a W le_rfl hW.measurableSet, h1] with y hy h
      rw [hy, h]
      exact Matrix.mulVec_zero _
    exact ae_of_ae_of_cover (S.chart a).target (fun b => coreChangeSet S S b a)
      (fun b => isOpen_coreChangeSet S T hS S T hS b a)
      (target_subset_iUnion_coreChangeSet S S a) (s a) 0 hz
  · intro h
    rw [sobolevNorm_congr_ae S h k p]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun i _ => ?_
    exact chartNorm_zero (S.core a) (S.isOpen_core a) k p hp

include hS hp in
/-- The limits of the components are compatible on the overlaps of the cores. -/
private theorem limit_compat (s : ℕ → SectionFamily A ι) (hs : ∀ n, IsCompatibleFamily S T (s n))
    (hsm : ∀ n a, IsChartSobolevVec (S.core a) k p (s n a)) (G : A → PlaneCoord → ι → ℝ)
    (hG : ∀ a, IsChartSobolevVec (S.core a) k p (G a))
    (hGt : ∀ a, Tendsto (fun n => chartSobolevNormVec (S.core a) k p (fun x => s n a x - G a x))
      atTop (𝓝 0)) (a b : A) :
    G a =ᵐ[volume.restrict (coreChangeSet S S b a ∩ S.core a)] fun y =>
      (T.trans b a ((S.chart a).symm y)).mulVec (G b (S.chart b ((S.chart a).symm y))) := by
  have hD : IsOpen (coreChangeSet S S b a ∩ S.core a) :=
    (isOpen_coreChangeSet S T hS S T hS b a).inter (S.isOpen_core a)
  refine ae_of_locally hD _ _ fun y hy => ?_
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hD.mem_nhds hy)
  refine ⟨r, hr, hsub, ?_⟩
  set B := Metric.ball y r with hBdef
  have hB : IsOpen B := Metric.isOpen_ball
  have hcl : closure B ⊆ Metric.closedBall y r := Metric.closure_ball_subset_closedBall
  have hBc : IsCompact (closure B) :=
    (isCompact_closedBall y r).of_isClosed_subset isClosed_closure hcl
  have hBD : B ⊆ coreChangeSet S S b a := fun x hx =>
    (hsub (Metric.ball_subset_closedBall hx)).1
  have hBa : B ⊆ S.core a := fun x hx => (hsub (Metric.ball_subset_closedBall hx)).2
  obtain ⟨C, hC, htr⟩ := transfer S T hS k p hp b a B hB
    ⟨hBc, hcl.trans (hsub.trans Set.inter_subset_left)⟩
  have hcomp (i : ι) : ∀ᵐ x ∂(volume.restrict B), G a x i =
      (T.trans b a ((S.chart a).symm x)).mulVec (G b (S.chart b ((S.chart a).symm x))) i := by
    have hGa := isChartSobolevVec_restrict (S.core a) B hB hBa k p (hG a)
    have hMG := (htr (G b) (hG b)).1
    have hmem : IsChartSobolev B k p (fun x => G a x i -
        (T.trans b a ((S.chart a).symm x)).mulVec (G b (S.chart b ((S.chart a).symm x))) i) :=
      sob_sub hB hp (hGa i) (hMG i)
    have hbound (n : ℕ) : chartSobolevNorm B k p (fun x => G a x i -
          (T.trans b a ((S.chart a).symm x)).mulVec (G b (S.chart b ((S.chart a).symm x))) i) ≤
        C * chartSobolevNormVec (S.core b) k p (fun x => s n b x - G b x) +
          chartSobolevNormVec (S.core a) k p (fun x => s n a x - G a x) := by
      have hda : IsChartSobolevVec (S.core a) k p (fun x => s n a x - G a x) := fun j =>
        sob_sub (S.isOpen_core a) hp (hsm n a j) (hG a j)
      have hdb : IsChartSobolevVec (S.core b) k p (fun x => s n b x - G b x) := fun j =>
        sob_sub (S.isOpen_core b) hp (hsm n b j) (hG b j)
      have hda' := isChartSobolevVec_restrict (S.core a) B hB hBa k p hda
      obtain ⟨h1, h2⟩ := htr _ hdb
      have hae : (fun x => G a x i -
            (T.trans b a ((S.chart a).symm x)).mulVec (G b (S.chart b ((S.chart a).symm x))) i)
          =ᵐ[volume.restrict B] fun x =>
            (T.trans b a ((S.chart a).symm x)).mulVec
              (s n b (S.chart b ((S.chart a).symm x)) - G b (S.chart b ((S.chart a).symm x))) i -
            (s n a x i - G a x i) := by
        filter_upwards [compat_on S T (hs n) b a B hBD hB.measurableSet] with x hx
        have hxi := congrFun hx i
        rw [Matrix.mulVec_sub, Pi.sub_apply, ← hxi]
        ring
      rw [chartSobolevNorm_congr_ae hae]
      refine (norm_sub_le' hB hp (h1 i) (hda' i)).trans (add_le_add ?_ ?_)
      · exact (norm_le_normVec k p B _ i).trans h2
      · exact (chartSobolevNorm_restrict hBa (hda i)).trans
          (norm_le_normVec k p (S.core a) (fun x => s n a x - G a x) i)
    have hzero : chartSobolevNorm B k p (fun x => G a x i -
        (T.trans b a ((S.chart a).symm x)).mulVec (G b (S.chart b ((S.chart a).symm x))) i) = 0 := by
      have ht : Tendsto (fun n => C * chartSobolevNormVec (S.core b) k p (fun x => s n b x - G b x) +
          chartSobolevNormVec (S.core a) k p (fun x => s n a x - G a x)) atTop (𝓝 0) := by
        simpa only [mul_zero, add_zero] using ((hGt b).const_mul C).add (hGt a)
      exact le_antisymm (ge_of_tendsto' ht hbound) ENNReal.toReal_nonneg
    filter_upwards [(chartNorm_eq_zero_iff B hB k p hp _ hmem).mp hzero] with x hx
    exact sub_eq_zero.mp hx
  filter_upwards [ae_all_iff.mpr hcomp] with x hx
  exact funext hx

/-- The chart chosen at a point: its core contains the point. -/
private def chosen (x : Surf) : A := Classical.choose (S.core_cover x)

private theorem chosen_source (x : Surf) : x ∈ (S.chart (chosen S x)).source :=
  (Classical.choose_spec (S.core_cover x)).1

private theorem chosen_core (x : Surf) : S.chart (chosen S x) x ∈ S.core (chosen S x) :=
  (Classical.choose_spec (S.core_cover x)).2

open Classical in
/-- The section glued from local expressions on the cores. -/
private def glued (G : A → PlaneCoord → ι → ℝ) : SectionFamily A ι := fun b y =>
  if y ∈ (S.chart b).target then
    (T.trans (chosen S ((S.chart b).symm y)) b ((S.chart b).symm y)).mulVec
      (G (chosen S ((S.chart b).symm y))
        (S.chart (chosen S ((S.chart b).symm y)) ((S.chart b).symm y)))
  else 0

include hS in
private theorem glued_compatible (G : A → PlaneCoord → ι → ℝ) :
    IsCompatibleFamily S T (glued S T G) := by
  intro a b
  refine (ae_restrict_iff' (isOpen_changeDomain S T hS S T hS a b).measurableSet).mpr
    (Eventually.of_forall fun y hy => ?_)
  obtain ⟨h1, h2⟩ := hy
  have h1' : y ∈ (S.chart a).target := h1
  have hxa : (S.chart a).symm y ∈ (S.chart a).source := (S.chart a).map_target h1'
  have hxb : (S.chart a).symm y ∈ (S.chart b).source := h2
  have hφ : S.chart b ((S.chart a).symm y) ∈ (S.chart b).target := (S.chart b).map_source hxb
  have hx : (S.chart b).symm (S.chart b ((S.chart a).symm y)) = (S.chart a).symm y :=
    (S.chart b).left_inv hxb
  simp only [glued, if_pos hφ, if_pos h1', hx]
  rw [Matrix.mulVec_mulVec, T.trans_comp _ a b _ (chosen_source S _) hxa hxb]

include hS in
private theorem glued_ae (G : A → PlaneCoord → ι → ℝ)
    (hK : ∀ a b, G a =ᵐ[volume.restrict (coreChangeSet S S b a ∩ S.core a)] fun y =>
      (T.trans b a ((S.chart a).symm y)).mulVec (G b (S.chart b ((S.chart a).symm y))))
    (a b : A) :
    glued S T G b =ᵐ[volume.restrict (coreChangeSet S S a b)] fun y =>
      (T.trans a b ((S.chart b).symm y)).mulVec (G a (S.chart a ((S.chart b).symm y))) := by
  have hopen (c : A) : IsOpen (coreChangeSet S S c b) := isOpen_coreChangeSet S T hS S T hS c b
  have hpair (c : A) : ∀ᵐ y ∂(volume.restrict (coreChangeSet S S a b)),
      y ∈ coreChangeSet S S c b →
        (T.trans c b ((S.chart b).symm y)).mulVec (G c (S.chart c ((S.chart b).symm y))) =
          (T.trans a b ((S.chart b).symm y)).mulVec (G a (S.chart a ((S.chart b).symm y))) := by
    set W := coreChangeSet S S a b ∩ coreChangeSet S S c b with hWdef
    have hW : IsOpen W := (hopen a).inter (hopen c)
    have hWsub : W ⊆ ((S.chart b).symm.trans (S.chart c)).source := fun y hy =>
      ⟨hy.1.1, hy.2.2.1⟩
    have hmaps : Set.MapsTo (fun y => S.chart c ((S.chart b).symm y)) W
        (coreChangeSet S S a c ∩ S.core c) := by
      intro y hy
      have hxc : (S.chart b).symm y ∈ (S.chart c).source := hy.2.2.1
      have hx : (S.chart c).symm (S.chart c ((S.chart b).symm y)) = (S.chart b).symm y :=
        (S.chart c).left_inv hxc
      refine ⟨⟨(S.chart c).map_source hxc, ?_, ?_⟩, hy.2.2.2⟩
      · rw [hx]
        exact hy.1.2.1
      · rw [hx]
        exact hy.1.2.2
    have h := change_ae S S (isSmoothChange_self S T hS b c) _ W hW hWsub hmaps _ _ (hK c a)
    have hQ : ∀ᵐ y ∂(volume.restrict W),
        (T.trans c b ((S.chart b).symm y)).mulVec (G c (S.chart c ((S.chart b).symm y))) =
          (T.trans a b ((S.chart b).symm y)).mulVec (G a (S.chart a ((S.chart b).symm y))) := by
      filter_upwards [h, ae_restrict_mem hW.measurableSet] with y hy hyW
      have hxc : (S.chart b).symm y ∈ (S.chart c).source := hyW.2.2.1
      have hxa : (S.chart b).symm y ∈ (S.chart a).source := hyW.1.2.1
      have hxb : (S.chart b).symm y ∈ (S.chart b).source := (S.chart b).map_target hyW.1.1
      have hx : (S.chart c).symm (S.chart c ((S.chart b).symm y)) = (S.chart b).symm y :=
        (S.chart c).left_inv hxc
      rw [hx] at hy
      rw [hy, Matrix.mulVec_mulVec, T.trans_comp a c b _ hxa hxc hxb]
    rw [ae_restrict_iff' (hopen a).measurableSet]
    rw [ae_restrict_iff' hW.measurableSet] at hQ
    filter_upwards [hQ] with y hy h1 h2
    exact hy ⟨h1, h2⟩
  filter_upwards [ae_all_iff.mpr hpair, ae_restrict_mem (hopen a).measurableSet] with y hy hya
  have hyt : y ∈ (S.chart b).target := hya.1
  have hmem : y ∈ coreChangeSet S S (chosen S ((S.chart b).symm y)) b :=
    ⟨hyt, chosen_source S _, chosen_core S _⟩
  simp only [glued, if_pos hyt]
  exact hy _ hmem

include hS in
/-- **Completeness** of the Sobolev sections. -/
theorem sections_complete (pr : ℝ) : SobolevSectionsComplete S T k pr := by
  intro hpr s hs hc
  have hp : IsSobolevExponent (ENNReal.ofReal pr) :=
    ⟨ENNReal.one_lt_ofReal.mpr hpr, ENNReal.ofReal_lt_top⟩
  generalize ENNReal.ofReal pr = p at hp hs hc ⊢
  have hlim : ∀ (a : A) (i : ι), ∃ g : PlaneCoord → ℝ, IsChartSobolev (S.core a) k p g ∧
      Tendsto (fun n => chartSobolevNorm (S.core a) k p (fun x => s n a x i - g x))
        atTop (𝓝 0) := by
    intro a i
    refine chart_complete (S.core a) (S.isOpen_core a) k p hp (fun n x => s n a x i)
      (fun n => (hs n).2 a i) fun ε hε => ?_
    obtain ⟨N, hN⟩ := hc ε hε
    refine ⟨N, fun m n hm hn => lt_of_le_of_lt ?_ (hN m n hm hn)⟩
    exact (norm_le_normVec k p (S.core a) ((s m - s n) a) i).trans
      (Finset.single_le_sum (f := fun a => chartSobolevNormVec (S.core a) k p ((s m - s n) a))
        (fun a _ => normVec_nonneg k p _ _) (Finset.mem_univ a))
  choose g hg hgt using hlim
  obtain ⟨G, hGdef⟩ : ∃ G : A → PlaneCoord → ι → ℝ, ∀ a x i, G a x i = g a i x :=
    ⟨fun a x i => g a i x, fun _ _ _ => rfl⟩
  have hGfun (a : A) (i : ι) : (fun x => G a x i) = g a i := funext fun x => hGdef a x i
  have hG (a : A) : IsChartSobolevVec (S.core a) k p (G a) := fun i => by
    rw [hGfun]
    exact hg a i
  have hdiff (n : ℕ) (a : A) (i : ι) :
      (fun x => (s n a x - G a x) i) = fun x => s n a x i - g a i x :=
    funext fun x => by rw [Pi.sub_apply, hGdef]
  have hGt (a : A) : Tendsto (fun n => chartSobolevNormVec (S.core a) k p
      (fun x => s n a x - G a x)) atTop (𝓝 0) := by
    have h := tendsto_finset_sum Finset.univ fun (i : ι) _ => hgt a i
    rw [Finset.sum_const_zero] at h
    refine h.congr fun n => ?_
    exact Finset.sum_congr rfl fun i _ => by rw [hdiff]
  have hK := limit_compat S T hS k p hp s (fun n => (hs n).1) (fun n => (hs n).2) G hG hGt
  have hae := glued_ae S T hS G hK
  have hcover (b : A) : ∃ (m : ℕ) (Bv : Fin m → Set PlaneCoord) (idx : Fin m → A),
      (∀ j, IsOpen (Bv j) ∧ IsCompact (closure (Bv j)) ∧
        closure (Bv j) ⊆ coreChangeSet S S (idx j) b) ∧ S.core b ⊆ ⋃ j, Bv j := by
    have hcl : closure (S.core b) ⊆ (S.chart b).target := (S.relCompact_core b).2
    obtain ⟨m, Bv, idx, h1, h2⟩ := exists_ball_refinement (S.chart b).target (S.isOpen_target b)
      (fun a => coreChangeSet S S a b) (fun a => isOpen_coreChangeSet S T hS S T hS a b)
      (closure (S.core b)) (S.relCompact_core b).1 hcl
      (hcl.trans (target_subset_iUnion_coreChangeSet S S b))
    exact ⟨m, Bv, idx, fun j => ⟨(h1 j).1, (h1 j).2.1, (h1 j).2.2.trans Set.inter_subset_right⟩,
      subset_closure.trans h2⟩
  have hmem : ∀ b, IsChartSobolevVec (S.core b) k p (glued S T G b) := by
    intro b i
    obtain ⟨m, Bv, idx, hB, hcov⟩ := hcover b
    have hloc (j : Fin m) : IsChartSobolev (Bv j) k p (fun y =>
        (T.trans (idx j) b ((S.chart b).symm y)).mulVec
          (G (idx j) (S.chart (idx j) ((S.chart b).symm y))) i) := by
      obtain ⟨C, _, htr⟩ := transfer S T hS k p hp (idx j) b (Bv j) (hB j).1 (hB j).2
      exact (htr (G (idx j)) (hG (idx j))).1 i
    refine (chartCalculus.2.2.2 (Fin m) (S.core b) (S.isOpen_core b) Bv (fun j => (hB j).1) hcov
      k p hp _ hloc (fun y => glued S T G b y i) fun j => ?_).1
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (subset_closure.trans (hB j).2.2) (hae (idx j) b)] with y hy
    exact congrFun hy i
  have hsec : glued S T G ∈ sobolevSections S T k p := ⟨glued_compatible S T hS G, hmem⟩
  have hconv : ∀ (b : A) (i : ι), Tendsto (fun n => chartSobolevNorm (S.core b) k p
      (fun y => s n b y i - glued S T G b y i)) atTop (𝓝 0) := by
    intro b i
    obtain ⟨m, Bv, idx, hB, hcov⟩ := hcover b
    have hpiece (j : Fin m) : (∀ n, IsChartSobolev (Bv j) k p
          (fun y => s n b y i - glued S T G b y i)) ∧
        Tendsto (fun n => chartSobolevNorm (Bv j) k p
          (fun y => s n b y i - glued S T G b y i)) atTop (𝓝 0) := by
      set a := idx j with hadef
      obtain ⟨C, hC, htr⟩ := transfer S T hS k p hp a b (Bv j) (hB j).1 (hB j).2
      have hBD : Bv j ⊆ coreChangeSet S S a b := subset_closure.trans (hB j).2.2
      have hda (n : ℕ) : IsChartSobolevVec (S.core a) k p (fun x => s n a x - G a x) := fun i => by
        rw [hdiff]
        exact sob_sub (S.isOpen_core a) hp ((hs n).2 a i) (hg a i)
      have heq (n : ℕ) : (fun y => s n b y i - glued S T G b y i)
          =ᵐ[volume.restrict (Bv j)] fun y =>
            (T.trans a b ((S.chart b).symm y)).mulVec
              (s n a (S.chart a ((S.chart b).symm y)) - G a (S.chart a ((S.chart b).symm y))) i := by
        filter_upwards [compat_on S T (hs n).1 a b (Bv j) hBD (hB j).1.measurableSet,
          ae_restrict_of_ae_restrict_of_subset hBD (hae a b)] with y h1 h2
        rw [h1, h2, Matrix.mulVec_sub, Pi.sub_apply]
      have hmemj (n : ℕ) : IsChartSobolev (Bv j) k p
          (fun y => s n b y i - glued S T G b y i) :=
        (aeInvariant (Bv j) (hB j).1 k p hp _ _ (heq n).symm ((htr _ (hda n)).1 i)).1
      refine ⟨hmemj, ?_⟩
      have ht : Tendsto (fun n => C * chartSobolevNormVec (S.core a) k p
          (fun x => s n a x - G a x)) atTop (𝓝 0) := by
        simpa only [mul_zero] using (hGt a).const_mul C
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
        (fun n => ENNReal.toReal_nonneg) fun n => ?_
      show chartSobolevNorm (Bv j) k p (fun y => s n b y i - glued S T G b y i) ≤
        C * chartSobolevNormVec (S.core a) k p (fun x => s n a x - G a x)
      rw [chartSobolevNorm_congr_ae (heq n)]
      exact (norm_le_normVec k p (Bv j) _ i).trans (htr _ (hda n)).2
    exact tendsto_norm_cover (S.isOpen_core b) Bv (fun j => (hB j).1) hcov hp _
      (fun n => sob_sub (S.isOpen_core b) hp ((hs n).2 b i) (hmem b i))
      (fun n j => (hpiece j).1 n) (fun j => (hpiece j).2)
  refine ⟨glued S T G, hsec, fun ε hε => ?_⟩
  have htot : Tendsto (fun n => sobolevNorm S k p (s n - glued S T G)) atTop (𝓝 0) := by
    have h := tendsto_finset_sum Finset.univ fun (b : A) _ =>
      tendsto_finset_sum Finset.univ fun (i : ι) _ => hconv b i
    simp only [Finset.sum_const_zero] at h
    exact h
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htot ε hε
  refine ⟨N, fun n hn => ?_⟩
  have h := hN n hn
  rw [Real.dist_eq, sub_zero] at h
  exact (le_abs_self _).trans_lt h

end Sections

/-- **The analysis of the Banach structure on the normalized sections** (Pardon (B.1.6), B.4). -/
theorem sectionBanachAnalysis : SectionBanachAnalysis := by
  intro Surf A ι _ _ _ _ _ _ S T hS k p hp
  obtain ⟨hL, hT, hH⟩ := sectionAlgebraFacts S T k p hp
  exact ⟨hL, sections_complete S T hS k p.toReal, sections_definite S T hS k p hp, hT, hH⟩

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionBanach

end
