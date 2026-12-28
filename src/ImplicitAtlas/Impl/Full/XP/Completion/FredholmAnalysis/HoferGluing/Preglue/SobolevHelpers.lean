import ImplicitAtlas.Specs.Full.EL.FloerSectionModels
import ImplicitAtlas.Impl.Full.EL.SobolevChartCalculus.MatrixMultiplier.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap.Basic

/-!
# Translation and smooth scalar multiplier helpers for Sobolev spaces and tails

Small self-contained helpers used by `Map.lean` and `SectionPreglue.lean`:
- translation invariance of `chartWeakDeriv`, `chartWeakDerivWord`, `IsChartSobolev`, and `IsFloerTail`;
- multiplication of a `W^{k,2}` vector function by a globally smooth scalar function via `matrixMultiplier`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue

open Filter Topology Set MeasureTheory Metric
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus (matrixMultiplier)
open scoped ContDiff ENNReal

section Translation

private theorem measurePreserving_add_restrict (U : Set PlaneCoord) (v : PlaneCoord) :
    MeasurePreserving (fun y : PlaneCoord => y + v) (volume.restrict U)
      (volume.restrict ((fun y : PlaneCoord => y + v) '' U)) := by
  have hmp : MeasurePreserving (fun y : PlaneCoord => y + v) volume volume :=
    measurePreserving_add_right volume v
  have hme : MeasurableEmbedding (fun y : PlaneCoord => y + v) :=
    (Homeomorph.addRight v).measurableEmbedding
  have hpre : (fun y : PlaneCoord => y + v) ⁻¹' ((fun y : PlaneCoord => y + v) '' U) = U :=
    Set.preimage_image_eq U (add_left_injective v)
  have hres := hmp.restrict_preimage_emb hme ((fun y : PlaneCoord => y + v) '' U)
  rwa [hpre] at hres

theorem chartWeakDeriv_comp_add_right {U : Set PlaneCoord} {v d : PlaneCoord}
    {f g : PlaneCoord → ℝ}
    (h : chartWeakDeriv ((fun y => y + v) '' U) d f g) :
    chartWeakDeriv U d (fun y => f (y + v)) (fun y => g (y + v)) := by
  have hmp : MeasurePreserving (fun y : PlaneCoord => y + v) volume volume :=
    measurePreserving_add_right volume v
  have hme : MeasurableEmbedding (fun y : PlaneCoord => y + v) :=
    (Homeomorph.addRight v).measurableEmbedding
  have hres := measurePreserving_add_restrict U v
  have hloc : ∀ {hfn : PlaneCoord → ℝ},
      LocallyIntegrableOn hfn ((fun y => y + v) '' U) volume →
      LocallyIntegrableOn (fun y => hfn (y + v)) U volume := by
    intro hfn hfn_loc x hx
    obtain ⟨s, hs, hsint⟩ := hfn_loc (x + v) (Set.mem_image_of_mem _ hx)
    refine ⟨(fun y => y + v) ⁻¹' s, ?_, ?_⟩
    · have hcont : ContinuousAt (fun y : PlaneCoord => y + v) x :=
        (continuous_id.add continuous_const).continuousAt
      have hmap : Filter.Tendsto (fun y => y + v) (𝓝[U] x) (𝓝[(fun y => y + v) '' U] (x + v)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (hcont.mono_left nhdsWithin_le_nhds)
          (eventually_nhdsWithin_of_forall fun y hy => Set.mem_image_of_mem _ hy)
      exact hmap hs
    · exact (hmp.integrableOn_comp_preimage hme).2 hsint
  refine ⟨hloc h.1, hloc h.2.1, fun φ hφ => ?_⟩
  let ψ : PlaneCoord → ℝ := fun x => φ (x - v)
  have hts : tsupport ψ ⊆ (fun y => y + v) '' tsupport φ := by
    have hsub : Function.support ψ ⊆ (fun y => y + v) '' Function.support φ := by
      intro x hx
      exact ⟨x - v, hx, sub_add_cancel x v⟩
    have hcl : IsClosed ((fun y => y + v) '' tsupport φ) :=
      (Homeomorph.addRight v).isClosedMap _ isClosed_closure
    exact closure_minimal (hsub.trans (Set.image_subset _ subset_closure)) hcl
  have hψ : IsChartTestFunction ((fun y => y + v) '' U) ψ :=
    ⟨fun m => (hφ.1 m).comp (contDiff_id.sub contDiff_const),
      (hφ.2.1.image (continuous_id.add continuous_const)).of_isClosed_subset isClosed_closure hts,
      hts.trans (Set.image_subset _ hφ.2.2)⟩
  have hderiv : ∀ x : PlaneCoord, fderiv ℝ ψ (x + v) d = fderiv ℝ φ x d := by
    intro x
    have h1 : HasFDerivAt (fun y : PlaneCoord => y - v) (ContinuousLinearMap.id ℝ PlaneCoord) (x + v) :=
      (hasFDerivAt_id (x + v)).sub_const v
    have h2 : HasFDerivAt φ (fderiv ℝ φ x) ((x + v) - v) := by
      rw [add_sub_cancel_right]
      exact ((hφ.1 1).differentiable le_rfl x).hasFDerivAt
    have hcomp := h2.comp (x + v) h1
    rw [ContinuousLinearMap.comp_id] at hcomp
    exact congrArg (fun L : PlaneCoord →L[ℝ] ℝ => L d) hcomp.fderiv
  have hlhs : ∫ y in U, f (y + v) * fderiv ℝ φ y d =
      ∫ x in (fun y => y + v) '' U, f x * fderiv ℝ ψ x d := by
    rw [← hres.integral_comp hme (fun x => f x * fderiv ℝ ψ x d)]
    refine setIntegral_congr_ae_of_eq (fun y => ?_)
    rw [hderiv y]
  have hrhs : ∫ y in U, g (y + v) * φ y =
      ∫ x in (fun y => y + v) '' U, g x * ψ x := by
    rw [← hres.integral_comp hme (fun x => g x * ψ x)]
    refine setIntegral_congr_ae_of_eq (fun y => ?_)
    simp only [ψ, add_sub_cancel_right]
  change (∫ y in U, f (y + v) * fderiv ℝ φ y d) = -(∫ y in U, g (y + v) * φ y)
  rw [hlhs, hrhs, h.2.2 ψ hψ]

where
  setIntegral_congr_ae_of_eq {S : Set PlaneCoord} {a b : PlaneCoord → ℝ} (hab : ∀ y, a y = b y) :
      ∫ y in S, a y = ∫ y in S, b y :=
    integral_congr_ae (Filter.Eventually.of_forall hab)

theorem chartWeakDerivWord_comp_add_right {U : Set PlaneCoord} {v : PlaneCoord}
    (w : List PlaneCoord) {f g : PlaneCoord → ℝ}
    (h : chartWeakDerivWord ((fun y => y + v) '' U) w f g) :
    chartWeakDerivWord U w (fun y => f (y + v)) (fun y => g (y + v)) := by
  induction w generalizing g with
  | nil =>
    exact (measurePreserving_add_restrict U v).quasiMeasurePreserving.ae_eq_comp h
  | cons d w ih =>
    obtain ⟨h0, hw, hd⟩ := h
    exact ⟨fun y => h0 (y + v), ih hw, chartWeakDeriv_comp_add_right hd⟩

theorem isChartSobolev_comp_add_right {U : Set PlaneCoord} {v : PlaneCoord} {k : ℕ}
    {f : PlaneCoord → ℝ} (hf : IsChartSobolev ((fun y => y + v) '' U) k 2 f) :
    IsChartSobolev U k 2 (fun y => f (y + v)) := by
  obtain ⟨G, hG⟩ := hf
  have hres := measurePreserving_add_restrict U v
  refine ⟨fun ab y => G ab (y + v), fun ab hab => ?_⟩
  exact ⟨chartWeakDerivWord_comp_add_right _ (hG ab hab).1,
    (hG ab hab).2.comp_measurePreserving hres⟩

/-- Shifting a weighted tail outward by `L ≥ 0` preserves `FloerTailBound _ _ _ _ ⊤`. -/
theorem floerTailBound_shift {n k : ℕ} {δ N M L : ℝ}
    (_hL : 0 ≤ L) (hNM : N + L ≤ M) {f : PlaneCoord → Fin n → ℝ}
    (hf : FloerTailBound k δ N f ⊤) :
    FloerTailBound k δ M (fun y => f (y + !₂[0, -L])) ⊤ := by
  obtain ⟨G, hG, hlt⟩ := hf
  let v : PlaneCoord := !₂[0, -L]
  have him : (fun y : PlaneCoord => y + v) '' endStrip M = endStrip (M - L) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hv1 : v 1 = -L := by simp [v]
      have h1 : (y + v) 1 = y 1 - L := by simp [hv1]; ring
      change M - L < (y + v) 1
      rw [h1]; linarith [show M < y 1 from hy]
    · intro hx
      refine ⟨x - v, ?_, sub_add_cancel x v⟩
      have hv1 : v 1 = -L := by simp [v]
      have h1 : (x - v) 1 = x 1 + L := by simp [hv1]
      change M < (x - v) 1
      rw [h1]; linarith [show M - L < x 1 from hx]
  have hsub_strip : endStrip (M - L) ⊆ endStrip N := fun x hx => by
    change N < x 1; linarith [show M - L < x 1 from hx]
  have hO_ML : IsOpen (endStrip (M - L)) :=
    isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous
  have hO_N : IsOpen (endStrip N) :=
    isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous
  have hmp : MeasurePreserving (fun y : PlaneCoord => y + v) volume volume :=
    measurePreserving_add_right volume v
  have hme : MeasurableEmbedding (fun y : PlaneCoord => y + v) :=
    (Homeomorph.addRight v).measurableEmbedding
  have hres_strip : MeasurePreserving (fun y : PlaneCoord => y + v) (volume.restrict (endStrip M))
      (volume.restrict (endStrip (M - L))) := by
    rw [← him]; exact measurePreserving_add_restrict (endStrip M) v
  refine ⟨fun i ab y => G i ab (y + v), fun i ab hab => ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · have hw_sub : chartWeakDerivMulti (endStrip (M - L)) ab (fun y => f y i) (G i ab) :=
        ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap.word_restrict
          hO_ML hO_N hsub_strip _ _ _ (hG i ab hab).1
      rw [← him] at hw_sub
      exact chartWeakDerivWord_comp_add_right _ hw_sub
    · intro y
      dsimp only
      have hcomm : y + planeDir 0 + v = (y + v) + planeDir 0 := by abel
      rw [hcomm]
      exact (hG i ab hab).2.1 (y + v)
    · exact ((hG i ab hab).2.2.mono_measure (Measure.restrict_mono hsub_strip le_rfl)).comp_quasiMeasurePreserving
        hres_strip.quasiMeasurePreserving
  · have hpre_per : (fun y : PlaneCoord => y + v) ⁻¹' endPeriod (M - L) = endPeriod M := by
      ext y
      have hv0 : v 0 = 0 := by simp [v]
      have hv1 : v 1 = -L := by simp [v]
      simp only [Set.mem_preimage, endPeriod, Set.mem_setOf_eq, PiLp.add_apply, hv0, hv1, add_zero]
      constructor
      · rintro ⟨h0, h1, h2⟩; exact ⟨h0, h1, by linarith⟩
      · rintro ⟨h0, h1, h2⟩; exact ⟨h0, h1, by linarith⟩
    have hres_per : MeasurePreserving (fun y : PlaneCoord => y + v) (volume.restrict (endPeriod M))
        (volume.restrict (endPeriod (M - L))) := by
      have := hmp.restrict_preimage_emb hme (endPeriod (M - L))
      rwa [hpre_per] at this
    have hsub_per : endPeriod (M - L) ⊆ endPeriod N := fun x hx =>
      ⟨hx.1, hx.2.1, by linarith [hx.2.2]⟩
    have hfin_each : ∀ i ab, ab ∈ chartMultiIndices k →
        (∫⁻ y in endPeriod N, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1))) < ⊤ := by
      intro i ab hab
      have h1 := Finset.single_le_sum
        (f := fun ab' => ∫⁻ y in endPeriod N, ENNReal.ofReal ((G i ab' y) ^ 2 * Real.exp (2 * δ * y 1)))
        (fun _ _ => zero_le _) hab
      have h2 := Finset.single_le_sum
        (f := fun i' => ∑ ab' ∈ chartMultiIndices k,
          ∫⁻ y in endPeriod N, ENNReal.ofReal ((G i' ab' y) ^ 2 * Real.exp (2 * δ * y 1)))
        (fun _ _ => zero_le _) (Finset.mem_univ i)
      exact lt_of_le_of_lt (h1.trans h2) hlt
    refine ENNReal.sum_lt_top.2 fun i _ => ENNReal.sum_lt_top.2 fun ab hab => ?_
    have hexp_eq : ∀ y : PlaneCoord,
        ENNReal.ofReal ((G i ab (y + v)) ^ 2 * Real.exp (2 * δ * y 1)) =
          ENNReal.ofReal (Real.exp (2 * δ * L)) *
            ENNReal.ofReal ((G i ab (y + v)) ^ 2 * Real.exp (2 * δ * (y + v) 1)) := by
      intro y
      have hv1 : (y + v) 1 = y 1 - L := by simp [v]; ring
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
      congr 1
      rw [hv1]
      have hadd : 2 * δ * L + 2 * δ * (y 1 - L) = 2 * δ * y 1 := by ring
      calc (G i ab (y + v)) ^ 2 * Real.exp (2 * δ * y 1)
          = (G i ab (y + v)) ^ 2 * (Real.exp (2 * δ * L) * Real.exp (2 * δ * (y 1 - L))) := by
            rw [← Real.exp_add, hadd]
        _ = Real.exp (2 * δ * L) * ((G i ab (y + v)) ^ 2 * Real.exp (2 * δ * (y 1 - L))) := by ring
    simp_rw [hexp_eq]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hch : (∫⁻ y in endPeriod M, ENNReal.ofReal ((G i ab (y + v)) ^ 2 * Real.exp (2 * δ * (y + v) 1))) =
        ∫⁻ x in endPeriod (M - L), ENNReal.ofReal ((G i ab x) ^ 2 * Real.exp (2 * δ * x 1)) :=
      hres_per.lintegral_comp_emb hme
        (fun x => ENNReal.ofReal ((G i ab x) ^ 2 * Real.exp (2 * δ * x 1)))
    rw [hch]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (lt_of_le_of_lt (lintegral_mono_set hsub_per) (hfin_each i ab hab))

theorem isFloerTail_shift {n k : ℕ} {δ N M L : ℝ}
    (hL : 0 ≤ L) (hNM : N + L ≤ M) {f : PlaneCoord → Fin n → ℝ}
    (hf : IsFloerTail k δ N f) :
    IsFloerTail k δ M (fun y => f (y + !₂[0, -L])) :=
  (isFloerTail_iff_bound k δ M _).2 (floerTailBound_shift hL hNM ((isFloerTail_iff_bound k δ N f).1 hf))

end Translation

section SmoothMultiplier

private theorem two_exp_sob : IsSobolevExponent (2 : ℝ≥0∞) := by
  exact ⟨by norm_num, by simp⟩

/-- Multiplying a `W^{k,2}` vector function on a bounded open set `U` by a globally `C^∞` scalar
function stays in `W^{k,2}(U)`. -/
theorem isChartSobolevVec_smul_smooth {n k : ℕ} {U : Set PlaneCoord} (hU : IsOpen U)
    (hUc : IsCompact (closure U)) {a : PlaneCoord → ℝ} (ha : ContDiff ℝ ∞ a)
    {f : PlaneCoord → Fin n → ℝ} (hf : IsChartSobolevVec U k 2 f) :
    IsChartSobolevVec U k 2 (fun y => a y • f y) := by
  obtain ⟨_, -, hmult⟩ := matrixMultiplier (Fin n) Set.univ isOpen_univ
    (fun y => a y • (1 : Matrix (Fin n) (Fin n) ℝ))
    (fun r => contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j => by
      by_cases hij : i = j
      · subst hij
        simpa using (ha.of_le (by exact_mod_cast le_top)).contDiffOn
      · simp [hij, contDiffOn_const])
    k 2 two_exp_sob U hU ⟨hUc, subset_univ _⟩
  have hres := (hmult f hf).1
  have heq : (fun y => (a y • (1 : Matrix (Fin n) (Fin n) ℝ)).mulVec (f y)) =
      fun y => a y • f y := by
    funext y; funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Pi.smul_apply]
  rwa [heq] at hres

end SmoothMultiplier

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue

end
