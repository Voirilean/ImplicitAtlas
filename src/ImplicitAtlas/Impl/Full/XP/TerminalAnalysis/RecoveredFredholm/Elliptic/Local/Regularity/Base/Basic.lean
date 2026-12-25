import ImplicitAtlas.Specs.Full.EL.EllipticLocal
import ImplicitAtlas.Impl.Full.EL.SobolevChartCalculus.Basic
import ImplicitAtlas.Impl.Full.EL.SobolevChartEmbedding.Mollifier
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Mollified.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Extraction.Basic

/-!
# Interior elliptic regularity, base case `k = 1`

Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
pseudo-holomorphic curves*, B.5.2, (B.5.8): a weak solution of a smooth elliptic first order
system which is locally square integrable (or continuous), with locally square integrable right
hand side, is of class `W^{1,2}_loc` (Evans, *PDE*, §5.3 and §5.8).

The proof cuts the solution off, uses the uniform bound on the gradients of the mollifications
of the cut-off solution, extracts square integrable weak derivatives, and glues the local
statements by a finite cover.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Base

open MeasureTheory Set Filter Metric
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.Mollifier
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Mollified
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Extraction
open scoped Topology ContDiff ENNReal

/-! ## Restriction of weak derivatives -/

/-- A weak derivative restricts to a smaller domain. -/
theorem weakDeriv_mono {V W : Set PlaneCoord} (hVW : V ⊆ W) {v : PlaneCoord}
    {f g : PlaneCoord → ℝ} (h : chartWeakDeriv W v f g) : chartWeakDeriv V v f g := by
  refine ⟨h.1.mono_set hVW, h.2.1.mono_set hVW, fun φ hφ => ?_⟩
  have hφW : IsChartTestFunction W φ := ⟨hφ.1, hφ.2.1, hφ.2.2.trans hVW⟩
  have h1 : ∀ x : PlaneCoord, x ∉ tsupport φ → f x * (fderiv ℝ φ x) v = 0 := fun x hx => by
    rw [fderiv_of_not_mem_tsupport ℝ hx]
    simp
  have h2 : ∀ x : PlaneCoord, x ∉ tsupport φ → g x * φ x = 0 := fun x hx => by
    rw [image_eq_zero_of_nmem_tsupport hx, mul_zero]
  have e := h.2.2 φ hφW
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => h1 x fun hs => hx (hφW.2.2 hs)),
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => h2 x fun hs => hx (hφW.2.2 hs))] at e
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => h1 x fun hs => hx (hφ.2.2 hs)),
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => h2 x fun hs => hx (hφ.2.2 hs))]
  exact e

/-- An iterated weak derivative restricts to a smaller domain. -/
theorem weakWord_mono {V W : Set PlaneCoord} (hVW : V ⊆ W) :
    ∀ (w : List PlaneCoord) (f g : PlaneCoord → ℝ),
      chartWeakDerivWord W w f g → chartWeakDerivWord V w f g
  | [], _, _, h => ae_restrict_of_ae_restrict_of_subset hVW h
  | _ :: w, f, _, ⟨h, h1, h2⟩ => ⟨h, weakWord_mono hVW w f h h1, weakDeriv_mono hVW h2⟩

/-- Membership in `W^{k,p}` restricts to a smaller domain. -/
theorem sobolev_mono {V W : Set PlaneCoord} (hVW : V ⊆ W) {k : ℕ} {p : ℝ≥0∞}
    {f : PlaneCoord → ℝ} (h : IsChartSobolev W k p f) : IsChartSobolev V k p f := by
  obtain ⟨G, hG⟩ := h
  refine ⟨G, fun ab hab => ⟨weakWord_mono hVW _ _ _ (hG ab hab).1, ?_⟩⟩
  exact (hG ab hab).2.mono_measure (Measure.restrict_mono hVW le_rfl)

/-! ## Square integrability -/

/-- A function which is continuous on `U` is locally square integrable there. -/
theorem sobolevLoc_zero_of_continuousOn {U : Set PlaneCoord} {f : PlaneCoord → ℝ}
    (hf : ContinuousOn f U) : IsChartSobolevLoc U 0 2 f := by
  intro V hV hVU
  refine ⟨fun _ => f, fun ab hab => ?_⟩
  obtain ⟨a, b⟩ := ab
  have h0 : a = 0 ∧ b = 0 := by
    simp only [chartMultiIndices, Finset.mem_filter] at hab
    omega
  obtain ⟨rfl, rfl⟩ := h0
  refine ⟨Filter.EventuallyEq.rfl, ?_⟩
  obtain ⟨C, hC⟩ := hVU.1.exists_bound_of_continuousOn (hf.mono hVU.2)
  have hfin : IsFiniteMeasure (volume.restrict V) := by
    constructor
    rw [Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono subset_closure) hVU.1.measure_lt_top
  refine Memℒp.of_bound ((hf.mono (subset_closure.trans hVU.2)).aestronglyMeasurable
    hV.measurableSet) C ?_
  exact (ae_restrict_iff' hV.measurableSet).2
    (Eventually.of_forall fun x hx => hC x (subset_closure hx))

/-- A locally square integrable function is square integrable on relatively compact open
sets. -/
theorem memLp_of_sobolevLoc {U V : Set PlaneCoord} {f : PlaneCoord → ℝ}
    (hf : IsChartSobolevLoc U 0 2 f) (hV : IsOpen V) (hVU : IsChartRelCompact V U) :
    Memℒp f 2 (volume.restrict V) := by
  obtain ⟨G, hG⟩ := hf V hV hVU
  have h := hG (0, 0) (by simp [chartMultiIndices])
  have hae : f =ᵐ[volume.restrict V] G (0, 0) := h.1
  exact h.2.ae_eq hae.symm

/-- The cut-off of a locally square integrable function is square integrable. -/
theorem memLp_cutoff {U V : Set PlaneCoord} {f χ : PlaneCoord → ℝ}
    (hf : IsChartSobolevLoc U 0 2 f) (hV : IsOpen V) (hVU : IsChartRelCompact V U)
    (hχ : Continuous χ) (h0 : ∀ x, 0 ≤ χ x) (h1 : ∀ x, χ x ≤ 1) (hs : ∀ x, x ∉ V → χ x = 0) :
    Memℒp (fun y => χ y * f y) 2 volume := by
  have hfV := memLp_of_sobolevLoc hf hV hVU
  have h2 : Memℒp (fun y => χ y * f y) 2 (volume.restrict V) := by
    refine hfV.of_le (hχ.aestronglyMeasurable.mul hfV.1) (Eventually.of_forall fun x => ?_)
    rw [norm_mul, Real.norm_of_nonneg (h0 x)]
    exact mul_le_of_le_one_left (norm_nonneg _) (h1 x)
  have h3 := (memℒp_indicator_iff_restrict hV.measurableSet).2 h2
  have h4 : V.indicator (fun y => χ y * f y) = fun y => χ y * f y := by
    funext y
    by_cases hy : y ∈ V
    · rw [indicator_of_mem hy]
    · rw [indicator_of_not_mem hy, hs y hy, zero_mul]
  rwa [h4] at h3

/-! ## Mollifications of compactly supported functions -/

theorem mollify_hasCompactSupport {ε : ℝ} (hε : 0 < ε) (g : PlaneCoord → ℝ) :
    HasCompactSupport (mollify Set.univ ε g) := by
  rw [mollify_eq_conv]
  refine HasCompactSupport.convolution _ ?_ (mollKer_compactSupport hε)
  exact HasCompactSupport.intro (isCompact_goodSet Set.univ ε) fun x hx =>
    indicator_of_not_mem hx g

theorem integrable_sq_deriv {ε : ℝ} (hε : 0 < ε) {g : PlaneCoord → ℝ}
    (hg : LocallyIntegrable g volume) (v : PlaneCoord) :
    Integrable (fun x => |fderiv ℝ (mollify Set.univ ε g) x v| ^ 2) volume := by
  have hc : ContDiff ℝ 1 (mollify Set.univ ε g) :=
    mollify_contDiff Set.univ isOpen_univ ε hε g (hg.locallyIntegrableOn _) 1
  have h1 : Continuous fun x => |fderiv ℝ (mollify Set.univ ε g) x v| ^ 2 :=
    (((hc.continuous_fderiv le_rfl).clm_apply continuous_const).abs).pow 2
  refine h1.integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.intro (mollify_hasCompactSupport hε g) fun x hx => ?_
  rw [fderiv_of_not_mem_tsupport ℝ hx]
  simp

/-! ## The regularity statement -/

/-- **Interior regularity, base case.** -/
theorem chartInteriorRegularityOne {ι : Type} [Fintype ι] (D : ChartFirstOrder ι)
    (U : Set PlaneCoord) (hU : IsOpen U) (hD : D.SmoothEllipticOn U) (u η : PlaneCoord → ι → ℝ)
    (heq : D.WeakEquation U u η) (hu : IsChartSobolevLocVec U 0 2 u ∨ ContinuousOn u U)
    (hη : IsChartSobolevLocVec U 0 2 η) : IsChartSobolevLocVec U 1 2 u := by
  classical
  have hu0 : IsChartSobolevLocVec U 0 2 u := by
    rcases hu with hu | hu
    · exact hu
    · intro i
      exact sobolevLoc_zero_of_continuousOn ((continuous_apply i).comp_continuousOn hu)
  intro i V hV hVU
  -- a radius at every point of the closure
  have hr : ∀ x : closure V, ∃ r : ℝ, 0 < r ∧ closedBall (x : PlaneCoord) (3 * r) ⊆ U := by
    intro x
    obtain ⟨ρ, hρ, hρU⟩ := Metric.isOpen_iff.1 hU x.1 (hVU.2 x.2)
    refine ⟨ρ / 4, by positivity, fun y hy => hρU ?_⟩
    rw [mem_closedBall] at hy
    rw [mem_ball]
    linarith
  choose r hr0 hrU using hr
  -- the local statement
  have hloc : ∀ x : closure V, IsChartSobolev (ball (x : PlaneCoord) (r x)) 1 2
      (fun y => (⟨r x, 2 * r x, hr0 x, by linarith [hr0 x]⟩ : ContDiffBump (x : PlaneCoord)) y *
        u y i) := by
    intro x
    set χ : ContDiffBump (x : PlaneCoord) :=
      ⟨r x, 2 * r x, hr0 x, by linarith [hr0 x]⟩ with hχ
    have hrIn : χ.rIn = r x := rfl
    have hrOut : χ.rOut = 2 * r x := rfl
    have hsub2 : closedBall (x : PlaneCoord) (2 * r x) ⊆ ball (x : PlaneCoord) (3 * r x) :=
      closedBall_subset_ball (by linarith [hr0 x])
    have hV' : IsChartRelCompact (ball (x : PlaneCoord) (3 * r x)) U := by
      refine ⟨?_, closure_ball_subset_closedBall.trans (hrU x)⟩
      exact (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
        closure_ball_subset_closedBall
    have htest : IsChartTestFunction U χ := by
      refine ⟨fun m => χ.contDiff, χ.hasCompactSupport, ?_⟩
      rw [χ.tsupport_eq, hrOut]
      exact hsub2.trans (ball_subset_closedBall.trans (hrU x))
    have hzero : ∀ y, y ∉ ball (x : PlaneCoord) (3 * r x) → χ y = 0 := by
      intro y hy
      refine χ.zero_of_le_dist ?_
      rw [mem_ball, not_lt] at hy
      rw [hrOut]
      linarith [hr0 x]
    have hg : ∀ j, Memℒp (fun y => χ y * u y j) 2 volume := fun j =>
      memLp_cutoff (hu0 j) isOpen_ball hV' χ.continuous (fun y => χ.nonneg) (fun y => χ.le_one)
        hzero
    have hgl : ∀ j, LocallyIntegrable (fun y => χ y * u y j) volume := fun j =>
      (hg j).locallyIntegrable (by norm_num)
    obtain ⟨C, ε₀, hε₀, hC⟩ := mollifiedCutoffBound D hU hD heq hu0 hη htest
    have hw : ∀ d : Fin 2, ∃ h : PlaneCoord → ℝ,
        chartWeakDeriv Set.univ (planeDir d) (fun y => χ y * u y i) h ∧
          Memℒp h 2 (volume.restrict Set.univ) := by
      intro d
      refine weakDerivOfBoundedMollified (hg i) ⟨C, ε₀, hε₀, fun ε hε => ?_⟩
      have hint : ∀ (d' : Fin 2) (j : ι), Integrable (fun z =>
          |fderiv ℝ (mollify Set.univ ε (fun y => χ y * u y j)) z (planeDir d')| ^ 2) volume :=
        fun d' j => integrable_sq_deriv hε.1 (hgl j) (planeDir d')
      refine le_trans ?_ (hC ε hε)
      refine integral_mono (by simpa only [sq_abs] using hint d i)
        (integrable_finset_sum _ fun d' _ => integrable_finset_sum _ fun j _ => hint d' j)
        fun z => ?_
      refine le_trans (le_of_eq (sq_abs _).symm) ?_
      refine le_trans ?_ (Finset.single_le_sum (f := fun d' : Fin 2 => ∑ j,
        |fderiv ℝ (mollify Set.univ ε (fun y => χ y * u y j)) z (planeDir d')| ^ 2)
        (fun d' _ => Finset.sum_nonneg fun j _ => sq_nonneg _) (Finset.mem_univ d))
      exact Finset.single_le_sum (f := fun j =>
        |fderiv ℝ (mollify Set.univ ε (fun y => χ y * u y j)) z (planeDir d)| ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    choose h hwd hwm using hw
    have hall : IsChartSobolev Set.univ 1 2 (fun y => χ y * u y i) := by
      refine ⟨fun ab => if ab = (0, 0) then (fun y => χ y * u y i)
        else if ab = (1, 0) then h 0 else h 1, fun ab hab => ?_⟩
      obtain ⟨a, b⟩ := ab
      have h3 : (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) := by
        simp only [chartMultiIndices, Finset.mem_filter] at hab
        omega
      dsimp only
      rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [if_pos rfl]
        exact ⟨Filter.EventuallyEq.rfl, by rw [Measure.restrict_univ]; exact hg i⟩
      · rw [if_neg (by decide), if_pos rfl]
        exact ⟨⟨_, Filter.EventuallyEq.rfl, hwd 0⟩, hwm 0⟩
      · rw [if_neg (by decide), if_neg (by decide)]
        exact ⟨⟨_, Filter.EventuallyEq.rfl, hwd 1⟩, hwm 1⟩
    exact sobolev_mono (Set.subset_univ _) hall
  -- the finite cover
  have hcov : closure V ⊆ ⋃ x : closure V, ball (x : PlaneCoord) (r x) := fun y hy =>
    mem_iUnion.2 ⟨⟨y, hy⟩, mem_ball_self (hr0 ⟨y, hy⟩)⟩
  obtain ⟨t, ht⟩ := hVU.1.elim_finite_subcover (fun x : closure V => ball (x : PlaneCoord) (r x))
    (fun x => isOpen_ball) hcov
  have hcov' : V ⊆ ⋃ x : t, ball ((x : closure V) : PlaneCoord) (r x) := by
    intro y hy
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (ht (subset_closure hy))
    exact mem_iUnion.2 ⟨⟨x, hx⟩, hyx⟩
  refine (finiteCover (↥t) V hV (fun x => ball ((x : closure V) : PlaneCoord) (r x))
    (fun _ => isOpen_ball) hcov' 1 2 ⟨by norm_num, by norm_num⟩ _ (fun x => hloc x.1)
    (fun y => u y i) fun x => ?_).1
  refine (ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun y hy => ?_)
  have h1 : (⟨r x.1, 2 * r x.1, hr0 x.1, by linarith [hr0 x.1]⟩ :
      ContDiffBump ((x : closure V) : PlaneCoord)) y = 1 :=
    ContDiffBump.one_of_mem_closedBall _ (ball_subset_closedBall hy)
  dsimp only
  rw [h1, one_mul]

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Base
end
