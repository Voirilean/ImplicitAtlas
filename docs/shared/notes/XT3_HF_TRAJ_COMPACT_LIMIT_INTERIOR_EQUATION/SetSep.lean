import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitInteriorEquation.Removable

/-!
# Separation, Change-of-Variables, AngleCircle, and Rectangle-Boundary Helpers

Shared geometry/measure-theory helpers used by `BubbleEnergy` and `MainEnergy`:
* `exists_disjoint_open_compact_nhds`: separates finitely many pairwise disjoint compact sets in `ℂ`
  inside open neighborhoods by open ball-unions with pairwise disjoint compact closures;
* `localEnergy_comp_hol_open`: conformal change of variables for `GW.localEnergy` between two
  holomorphic parametrizations `φ` and `lam` into `AN.RiemannSphere`;
* `dist_angleCircle_le_abs` and `exists_real_of_dist_angleCircle_lt`: elementary `AngleCircle`
  distance bounds;
* `volume_rect_boundary_zero`: Lebesgue measure zero of the boundary of a closed axis-aligned
  rectangle in `ℂ`.
-/

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 300000

noncomputable section

open scoped Classical Manifold Topology ContDiff ENNReal NNReal
open Set Filter MeasureTheory

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitInteriorEquation

open ImplicitAtlas.Full ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.Limit

section SeparationHelper

/-- For finitely many pairwise disjoint compact sets `F y ⊆ Ω y` (with `Ω y` open in `ℂ`),
construct open sets `U_F y` and compact sets `K_F y` with `F y ⊆ U_F y ⊆ K_F y ⊆ Ω y` and
pairwise disjoint `K_F y`. -/
theorem exists_disjoint_open_compact_nhds {ι : Type*} (t : Finset ι)
    (F Ω : ι → Set ℂ) (hFc : ∀ y ∈ t, IsCompact (F y)) (hΩo : ∀ y ∈ t, IsOpen (Ω y))
    (hFΩ : ∀ y ∈ t, F y ⊆ Ω y)
    (hdisj : ∀ y ∈ t, ∀ y' ∈ t, y ≠ y' → Disjoint (F y) (F y')) :
    ∃ (U_F K_F : ι → Set ℂ),
      (∀ y ∈ t, IsOpen (U_F y)) ∧
      (∀ y ∈ t, IsCompact (K_F y)) ∧
      (∀ y ∈ t, F y ⊆ U_F y) ∧
      (∀ y ∈ t, U_F y ⊆ K_F y) ∧
      (∀ y ∈ t, K_F y ⊆ Ω y) ∧
      (∀ y ∈ t, ∀ y' ∈ t, y ≠ y' → Disjoint (K_F y) (K_F y')) := by
  have h1 : ∀ y ∈ t, ∃ δ : ℝ, 0 < δ ∧ ∀ w ∈ F y, Metric.closedBall w δ ⊆ Ω y := by
    intro y hy
    have hcov : ∀ w ∈ F y, ∃ r : ℝ, 0 < r ∧ Metric.ball w (2 * r) ⊆ Ω y := by
      intro w hw
      obtain ⟨r, hr, hbr⟩ := Metric.isOpen_iff.1 (hΩo y hy) w (hFΩ y hy hw)
      exact ⟨r / 2, by positivity, by simpa [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using hbr⟩
    choose! r hr hbr using hcov
    obtain ⟨s, hsF, hscov⟩ := (hFc y hy).elim_nhds_subcover (fun w => Metric.ball w (r w))
      (fun w hw => Metric.ball_mem_nhds w (hr w hw))
    by_cases hne : s.Nonempty
    · obtain ⟨w₀, hw₀, hmin⟩ := s.exists_min_image r hne
      refine ⟨r w₀ / 2, half_pos (hr w₀ (hsF w₀ hw₀)), fun w hw => ?_⟩
      obtain ⟨w₁, hw₁, hww₁⟩ := mem_iUnion₂.1 (hscov hw)
      have hle : r w₀ ≤ r w₁ := hmin w₁ hw₁
      have hpos : 0 < r w₀ := hr w₀ (hsF w₀ hw₀)
      intro z hz
      apply hbr w₁ (hsF w₁ hw₁)
      rw [Metric.mem_ball] at hww₁ ⊢
      rw [Metric.mem_closedBall] at hz
      linarith [dist_triangle z w w₁]
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      refine ⟨1, one_pos, fun w hw => ?_⟩
      have := hscov hw
      simp [hne] at this
  have h2 : ∀ p : ι × ι, p ∈ t ×ˢ t → ∃ δ : ℝ, 0 < δ ∧
      (p.1 ≠ p.2 → ∀ w ∈ F p.1, ∀ w' ∈ F p.2, 3 * δ ≤ dist w w') := by
    intro p hp
    rw [Finset.mem_product] at hp
    by_cases heq : p.1 = p.2
    · exact ⟨1, one_pos, fun h => absurd heq h⟩
    · by_cases hne : (F p.1 ×ˢ F p.2).Nonempty
      · have hcomp : IsCompact (F p.1 ×ˢ F p.2) := (hFc p.1 hp.1).prod (hFc p.2 hp.2)
        obtain ⟨q₀, hq₀, hmin⟩ := hcomp.exists_isMinOn hne continuous_dist.continuousOn
        have hpos : 0 < dist q₀.1 q₀.2 := dist_pos.2 fun h =>
          Set.disjoint_left.1 (hdisj p.1 hp.1 p.2 hp.2 heq) hq₀.1 (h ▸ hq₀.2)
        refine ⟨dist q₀.1 q₀.2 / 4, by positivity, fun _ w hw w' hw' => ?_⟩
        have hge : dist q₀.1 q₀.2 ≤ dist w w' :=
          hmin (show (w, w') ∈ F p.1 ×ˢ F p.2 from ⟨hw, hw'⟩)
        linarith
      · refine ⟨1, one_pos, fun _ w hw w' hw' => (hne ⟨(w, w'), hw, hw'⟩).elim⟩
  choose! δ₁ hδ₁_pos hδ₁ using h1
  choose! δ₂ hδ₂_pos hδ₂ using h2
  let d1 : ℝ := if h : t.Nonempty then (t.image δ₁).min' (h.image _) else 1
  let d2 : ℝ := if h : (t ×ˢ t).Nonempty then ((t ×ˢ t).image δ₂).min' (h.image _) else 1
  let δ : ℝ := min d1 d2
  have hd1_pos : 0 < d1 := by
    dsimp only [d1]; split_ifs with h
    · obtain ⟨y, hy, heq⟩ := Finset.mem_image.1 (Finset.min'_mem _ (h.image δ₁))
      rw [← heq]; exact hδ₁_pos y hy
    · exact one_pos
  have hd2_pos : 0 < d2 := by
    dsimp only [d2]; split_ifs with h
    · obtain ⟨p, hp, heq⟩ := Finset.mem_image.1 (Finset.min'_mem _ (h.image δ₂))
      rw [← heq]; exact hδ₂_pos p hp
    · exact one_pos
  have hδ_pos : 0 < δ := lt_min hd1_pos hd2_pos
  have hδ_le1 : ∀ y ∈ t, δ ≤ δ₁ y := fun y hy => by
    have hne : t.Nonempty := ⟨y, hy⟩
    refine le_trans (min_le_left _ _) ?_
    dsimp only [d1]; rw [dif_pos hne]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hy)
  have hδ_le2 : ∀ y ∈ t, ∀ y' ∈ t, δ ≤ δ₂ (y, y') := fun y hy y' hy' => by
    have hp : (y, y') ∈ t ×ˢ t := Finset.mem_product.2 ⟨hy, hy'⟩
    have hne : (t ×ˢ t).Nonempty := ⟨(y, y'), hp⟩
    refine le_trans (min_le_right _ _) ?_
    dsimp only [d2]; rw [dif_pos hne]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hp)
  have hfin : ∀ y ∈ t, ∃ s : Finset ℂ, (∀ w ∈ s, w ∈ F y) ∧
      F y ⊆ ⋃ w ∈ s, Metric.ball w (δ / 2) := fun y hy =>
    (hFc y hy).elim_nhds_subcover (fun w => Metric.ball w (δ / 2))
      (fun w _ => Metric.ball_mem_nhds w (half_pos hδ_pos))
  choose! fin hfinF hfincov using hfin
  refine ⟨fun y => ⋃ w ∈ fin y, Metric.ball w δ, fun y => ⋃ w ∈ fin y, Metric.closedBall w δ,
    fun y _ => isOpen_biUnion fun _ _ => Metric.isOpen_ball,
    fun y _ => (fin y).isCompact_biUnion fun _ _ => isCompact_closedBall _ _,
    fun y hy => (hfincov y hy).trans (iUnion₂_mono fun _ _ => Metric.ball_subset_ball (by linarith)),
    fun y _ => iUnion₂_mono fun _ _ => Metric.ball_subset_closedBall,
    fun y hy => iUnion₂_subset fun w hw =>
      (Metric.closedBall_subset_closedBall (hδ_le1 y hy)).trans (hδ₁ y hy w (hfinF y hy w hw)),
    fun y hy y' hy' hne => ?_⟩
  rw [Set.disjoint_left]
  intro z hz1 hz2
  obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.1 hz1
  obtain ⟨w', hw', hzw'⟩ := mem_iUnion₂.1 hz2
  have hdist := hδ₂ (y, y') (Finset.mem_product.2 ⟨hy, hy'⟩) hne w (hfinF y hy w hw) w'
    (hfinF y' hy' w' hw')
  have hle := hδ_le2 y hy y' hy'
  rw [Metric.mem_closedBall] at hzw hzw'
  linarith [dist_triangle_left w w' z]

end SeparationHelper

section AngleAndMeasure

theorem dist_angleCircle_le_abs (a b : ℝ) :
    dist (a : AN.AngleCircle) (b : AN.AngleCircle) ≤ |a - b| := by
  rw [dist_eq_norm, ← QuotientAddGroup.mk_sub, QuotientAddGroup.norm_mk]
  refine (Metric.infDist_le_dist_of_mem (AddSubgroup.zero_mem _)).trans ?_
  simp [Real.dist_eq]

theorem exists_real_of_dist_angleCircle_lt {t : AN.AngleCircle} {t₀ r : ℝ}
    (h : dist t (t₀ : AN.AngleCircle) < r) :
    ∃ t' : ℝ, (t' : AN.AngleCircle) = t ∧ |t' - t₀| < r := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective t
  rw [dist_eq_norm, ← QuotientAddGroup.mk_sub, QuotientAddGroup.norm_mk] at h
  have hne : (AddSubgroup.zmultiples (2 * Real.pi) : Set ℝ).Nonempty := ⟨0, AddSubgroup.zero_mem _⟩
  obtain ⟨y, hy, hdist⟩ := (Metric.infDist_lt_iff hne).1 h
  refine ⟨a - y, ?_, ?_⟩
  · rw [QuotientAddGroup.eq]
    have hsub : -(a - y) + a = y := by ring
    rwa [hsub]
  · rw [Real.dist_eq] at hdist
    have heq : a - y - t₀ = a - t₀ - y := by ring
    rwa [heq]

private lemma sigmaFinite_volume_real : SigmaFinite (volume : Measure ℝ) :=
  ⟨⟨⟨fun n => Set.Icc (-(n : ℝ)) n,
    fun _ => Set.mem_univ _,
    fun n => by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top,
    Set.iUnion_eq_univ_iff.mpr fun x => ⟨Nat.ceil |x|, by
      have h1 : |x| ≤ Nat.ceil |x| := Nat.le_ceil |x|
      exact ⟨by linarith [neg_le_abs x], le_trans (le_abs_self x) h1⟩⟩⟩⟩⟩

private lemma sigmaFinite_volume_complex : SigmaFinite (volume : Measure ℂ) :=
  ⟨⟨⟨fun n => Metric.closedBall (0 : ℂ) n,
    fun _ => Set.mem_univ _,
    fun n => (isCompact_closedBall (0 : ℂ) n).measure_lt_top,
    Set.iUnion_eq_univ_iff.mpr fun z => ⟨Nat.ceil ‖z‖, by
      simp [Metric.mem_closedBall, dist_zero_right, Nat.le_ceil]⟩⟩⟩⟩

private lemma volume_preserving_equivRealProdCLM :
    MeasurePreserving Complex.equivRealProdCLM volume volume := by
  haveI : SigmaFinite (volume : Measure ℂ) := sigmaFinite_volume_complex
  haveI : SigmaFinite (volume : Measure ℝ) := sigmaFinite_volume_real
  have h1 := Complex.orthonormalBasisOneI.repr.measurePreserving
  have h2 := EuclideanSpace.volume_preserving_measurableEquiv (Fin 2)
  have h3 := MeasureTheory.volume_preserving_finTwoArrow ℝ
  have h4 := h3.comp (h2.comp h1)
  have heq : (⇑(MeasurableEquiv.finTwoArrow (α := ℝ)) ∘
      ⇑(EuclideanSpace.measurableEquiv (Fin 2)) ∘
      ⇑Complex.orthonormalBasisOneI.repr : ℂ → ℝ × ℝ) =
      Complex.equivRealProdCLM := by
    ext z <;> rfl
  rwa [heq] at h4

theorem volume_re_eq_zero (c : ℝ) : volume {w : ℂ | w.re = c} = 0 := by
  haveI : SigmaFinite (volume : Measure ℝ) := sigmaFinite_volume_real
  haveI : MeasurableSingletonClass ℝ := ⟨fun _ => isClosed_singleton.measurableSet⟩
  have hmp := volume_preserving_equivRealProdCLM
  have hpre : Complex.equivRealProdCLM ⁻¹' ({c} ×ˢ (univ : Set ℝ)) = {w : ℂ | w.re = c} := by
    ext w
    simp only [mem_preimage, mem_prod, mem_singleton_iff, mem_univ, and_true, mem_setOf_eq,
      Complex.equivRealProdCLM_apply]
  rw [← hpre, hmp.measure_preimage
    (MeasurableSet.prod (measurableSet_singleton c) MeasurableSet.univ).nullMeasurableSet]
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]

theorem volume_im_eq_zero (c : ℝ) : volume {w : ℂ | w.im = c} = 0 := by
  haveI : SigmaFinite (volume : Measure ℝ) := sigmaFinite_volume_real
  haveI : MeasurableSingletonClass ℝ := ⟨fun _ => isClosed_singleton.measurableSet⟩
  have hmp := volume_preserving_equivRealProdCLM
  have hpre : Complex.equivRealProdCLM ⁻¹' ((univ : Set ℝ) ×ˢ {c}) = {w : ℂ | w.im = c} := by
    ext w
    simp only [mem_preimage, mem_prod, mem_singleton_iff, mem_univ, true_and, mem_setOf_eq,
      Complex.equivRealProdCLM_apply]
  rw [← hpre, hmp.measure_preimage
    (MeasurableSet.prod MeasurableSet.univ (measurableSet_singleton c)).nullMeasurableSet]
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]

theorem volume_rect_boundary_zero (xL xR yL yR : ℝ) :
    volume ({w : ℂ | xL ≤ w.re ∧ w.re ≤ xR ∧ yL ≤ w.im ∧ w.im ≤ yR} \
      {w : ℂ | xL < w.re ∧ w.re < xR ∧ yL < w.im ∧ w.im < yR}) = 0 := by
  have hsub : {w : ℂ | xL ≤ w.re ∧ w.re ≤ xR ∧ yL ≤ w.im ∧ w.im ≤ yR} \
      {w : ℂ | xL < w.re ∧ w.re < xR ∧ yL < w.im ∧ w.im < yR} ⊆
      ({w : ℂ | w.re = xL} ∪ {w : ℂ | w.re = xR}) ∪
      ({w : ℂ | w.im = yL} ∪ {w : ℂ | w.im = yR}) := by
    intro w ⟨⟨h1, h2, h3, h4⟩, hno⟩
    by_contra hnone
    simp only [mem_union, mem_setOf_eq, not_or] at hnone
    exact hno ⟨lt_of_le_of_ne h1 (Ne.symm hnone.1.1), lt_of_le_of_ne h2 hnone.1.2,
      lt_of_le_of_ne h3 (Ne.symm hnone.2.1), lt_of_le_of_ne h4 hnone.2.2⟩
  refine measure_mono_null hsub ?_
  refine measure_union_null (measure_union_null (volume_re_eq_zero xL) (volume_re_eq_zero xR))
    (measure_union_null (volume_im_eq_zero yL) (volume_im_eq_zero yR))

/-- Change of variables for `GW.localEnergy` under a holomorphic injection `τ : ℂ → ℂ`. -/
theorem localEnergy_hol_pullback {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X} (J : GW.TameJ M)
    {F : ℂ → X} {U : Set ℂ} (hU : IsOpen U) (hF : GW.HolomorphicOn J F U)
    {τ : ℂ → ℂ} {V Q : Set ℂ} (hV : IsOpen V) (hQ : MeasurableSet Q) (hQV : Q ⊆ V)
    (hτ : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω τ V) (hinj : InjOn τ V) (hmaps : MapsTo τ V U) :
    GW.localEnergy J F (τ '' Q) = GW.localEnergy J (F ∘ τ) Q := by
  have hτd : ∀ w ∈ Q, HasDerivAt τ (deriv τ w) w := fun w hw =>
    ((contMDiffAt_iff_contDiffAt.mp (hτ.contMDiffAt (hV.mem_nhds (hQV hw)))).differentiableAt
      le_top).hasDerivAt
  let L : ℂ → ℂ →L[ℝ] ℂ := fun w =>
    (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv τ w)).restrictScalars ℝ
  have hfd : ∀ w ∈ Q, HasFDerivWithinAt τ (L w) Q w := fun w hw =>
    ((hτd w hw).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  have hdet : ∀ w, |(L w).det| = Complex.normSq (deriv τ w) := fun w => by
    have hd : (L w).det = Complex.normSq (deriv τ w) := by
      have e : ((L w : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = Algebra.lmul ℝ ℂ (deriv τ w) :=
        LinearMap.ext fun z => by show z • deriv τ w = deriv τ w * z; rw [smul_eq_mul, mul_comm]
      unfold ContinuousLinearMap.det
      rw [e, ← Algebra.norm_apply, Algebra.norm_complex_apply]
    rw [hd, abs_of_nonneg (Complex.normSq_nonneg _)]
  unfold GW.localEnergy
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hQ hfd (hinj.mono hQV)]
  refine setLIntegral_congr_fun hQ (ae_of_all _ fun w hw => ?_)
  have hwt := hmaps (hQV hw)
  have h1 := energyDensity_comp J (F := F) (hτd w hw)
    ((hF.1.contMDiffAt (hU.mem_nhds hwt)).mdifferentiableAt (by simp)) (hF.2 _ hwt)
  rw [hdet, ← ENNReal.ofReal_mul (Complex.normSq_nonneg _), ← h1]

end AngleAndMeasure

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitInteriorEquation
end
