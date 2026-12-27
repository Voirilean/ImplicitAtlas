import ImplicitAtlas.Specs.Full.EL.FloerSectionModels
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Bound.Compact
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Seminorm.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels.Series

/-!
# Completeness of the weighted sections along a Floer cylinder

A series of periodic sections whose norms along the cylinder are summable, and which converges
almost everywhere, converges in the norm along the cylinder (Pardon, arXiv:1309.2370v6, C.4).
The patch terms use the norm control on arbitrary patches, so the limit is locally `W^{m,2}` in
every patch and not only in the patches of the chosen norm.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels

open MeasureTheory Set Filter ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open scoped ENNReal ContDiff Topology Manifold

variable (x : FloerOperatorDatum) (c : FloerNormChoice x.raw) (m : ℕ)

/-- The periodic sections of local class `W^{m,2}` with weighted tails beyond the cut of `c`. -/
def alongSet : Set (FloerAlong x.raw) :=
  {f | IsPeriodicAE f ∧ x.raw.IsLocalSobolev m f ∧
    ∀ b, IsFloerTail m x.raw.δ c.cut (x.raw.tubeExpr b (c.tube b) f)}

variable {x c m}

theorem alongNorm_nonneg (f : FloerAlong x.raw) : 0 ≤ c.alongNorm m x.raw.δ f :=
  add_nonneg
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
    (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)

theorem patch_le_alongNorm (j : Fin c.m) (f : FloerAlong x.raw) :
    chartSobolevNormVec (c.patch j).region m 2 ((c.patch j).expr f) ≤
      c.alongNorm m x.raw.δ f :=
  le_trans (Finset.single_le_sum
    (f := fun j => chartSobolevNormVec (c.patch j).region m 2 ((c.patch j).expr f))
    (fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ j))
    (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg))

theorem tail_le_alongNorm (b : Bool) (f : FloerAlong x.raw) :
    floerTailNorm m x.raw.δ c.cut (x.raw.tubeExpr b (c.tube b) f) ≤ c.alongNorm m x.raw.δ f :=
  le_trans (Finset.single_le_sum
    (f := fun b => floerTailNorm m x.raw.δ c.cut (x.raw.tubeExpr b (c.tube b) f))
    (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ b))
    (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg))

/-- The patch part of the sum of a series. -/
private theorem patch_series (h : ℕ → FloerAlong x.raw)
    (hh : ∀ n, x.raw.IsLocalSobolev m (h n))
    (a : ℕ → ℝ≥0∞) (ha : ∑' n, a n ≠ ⊤)
    (hs : ∀ᵐ y : PlaneCoord, Summable fun n => h n y)
    (P : FloerPatch x.raw) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ n, ENNReal.ofReal (chartSobolevNormVec P.region m 2 (P.expr (h n))) ≤
      ENNReal.ofReal C * a n) (i : Fin P.dim) :
    ∃ G : ℕ × ℕ → PlaneCoord → ℝ,
      HasChartWeakJet P.region m 2 (fun y => P.expr (fun z => ∑' n, h n z) y i) G ∧
      ∀ ab ∈ chartMultiIndices m,
        eLpNorm (G ab) 2 (volume.restrict P.region) ≤ ENNReal.ofReal C * ∑' n, a n := by
  haveI := x.raw.target.σ.finite
  haveI : CompleteSpace x.raw.target.E := FiniteDimensional.complete ℝ _
  choose J hJ using fun n => hh n P i
  have hfin : ENNReal.ofReal C * ∑' n, a n ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ha
  have hbd : ∀ n, ∀ ab ∈ chartMultiIndices m,
      eLpNorm (J n ab) 2 (volume.restrict P.region) ≤ ENNReal.ofReal C * a n := by
    intro n ab hab
    refine (eLpNorm_jet_le_enorm P.isOpen_region (fun cd hcd => (hJ n cd hcd).1) hab).trans ?_
    have hne : chartSobolevENorm P.region m 2 (fun y => P.expr (h n) y i) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (enorm_le_jet (hJ n))
      refine ENNReal.rpow_ne_top_of_nonneg (by norm_num) ?_
      rw [jetPow_eq]
      exact (ENNReal.sum_lt_top.2 fun cd hcd => sq_finite (hJ n cd hcd).2).ne
    refine le_trans ?_ (hb n)
    rw [← ENNReal.ofReal_toReal hne]
    exact ENNReal.ofReal_le_ofReal (Finset.single_le_sum
      (f := fun i => chartSobolevNorm P.region m 2 (fun y => P.expr (h n) y i))
      (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ i))
  have hsum : ∀ ab ∈ chartMultiIndices m,
      ∑' n, eLpNorm (J n ab) 2 (volume.restrict P.region) ≤ ENNReal.ofReal C * ∑' n, a n := by
    intro ab hab
    rw [← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum fun n => hbd n ab hab
  have hms : ∀ ab ∈ chartMultiIndices m, ∀ n,
      AEStronglyMeasurable (J n ab) (volume.restrict P.region) :=
    fun ab hab n => (hJ n ab hab).2.1
  have hcs : ∀ ab ∈ chartMultiIndices m, CompactSummable P.region (fun n => J n ab) := by
    intro ab hab
    refine compactSummable_of_L2 (hms ab hab) (a := fun n => ENNReal.ofReal C * a n)
      (by rwa [ENNReal.tsum_mul_left]) fun K _ hKU => ⟨1, ENNReal.one_ne_top, fun n => ?_⟩
    rw [one_mul]
    exact (eLpNorm_mono_measure _ (Measure.restrict_mono hKU le_rfl)).trans (hbd n ab hab)
  have hjets := weakJet_tsum P.isOpen_region (fun n ab hab => (hJ n ab hab).1) hcs
  have heq : (fun y => ∑' n, P.expr (h n) y i) =ᵐ[volume.restrict P.region]
      fun y => P.expr (fun z => ∑' n, h n z) y i := by
    filter_upwards [ae_restrict_of_ae hs] with y hy
    obtain ⟨L, hL⟩ : ∃ L : x.raw.target.E →L[ℝ] (Fin P.dim → ℝ),
        ∀ f : FloerAlong x.raw, P.expr f y = L (f y) :=
      ⟨(P.frame : x.raw.target.E →L[ℝ] (Fin P.dim → ℝ)).comp
        (mfderiv x.raw.target.I 𝓘(ℝ, x.raw.target.E)
          (extChartAt x.raw.target.I P.base) (x.raw.liftMap y)), fun _ => rfl⟩
    simp only [hL]
    rw [L.map_tsum hy]
    exact (tsum_apply (hy.map L L.continuous)).symm
  refine ⟨fun ab y => ∑' n, J n ab y, fun ab hab => ?_, fun ab hab => ?_⟩
  · refine ⟨word_congr_left heq _ _ (hjets ab hab),
      (locallyIntegrableOn_tsum P.isOpen_region (hcs ab hab)).aestronglyMeasurable, ?_⟩
    refine lt_of_le_of_lt ?_ hfin.lt_top
    exact (eLpNorm_tsum_le (hms ab hab) (ae_summable_of_L2 (hms ab hab)
      (ne_top_of_le_ne_top hfin (hsum ab hab)))).trans (hsum ab hab)
  · exact (eLpNorm_tsum_le (hms ab hab) (ae_summable_of_L2 (hms ab hab)
      (ne_top_of_le_ne_top hfin (hsum ab hab)))).trans (hsum ab hab)

private theorem norm_apply_le_norm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : EuclideanSpace ℝ ι) (i : ι) : ‖v i‖ ≤ ‖v‖ := by
  have h := norm_inner_le_norm (𝕜 := ℝ) (EuclideanSpace.basisFun ι ℝ i) v
  rwa [← OrthonormalBasis.repr_apply_apply, EuclideanSpace.basisFun_repr,
    (EuclideanSpace.basisFun ι ℝ).orthonormal.1 i, one_mul] at h

private theorem norm_apply_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : EuclideanSpace ℝ ι) : ‖v‖ ≤ ∑ i, ‖v i‖ := by
  conv_lhs => rw [← (EuclideanSpace.basisFun ι ℝ).sum_repr v]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul, (EuclideanSpace.basisFun ι ℝ).orthonormal.1 i, mul_one,
    EuclideanSpace.basisFun_repr]

/-- The tail part of the sum of a series. -/
private theorem tail_series (h : ℕ → FloerAlong x.raw)
    (b : Bool)
    (hh : ∀ n, IsFloerTail m x.raw.δ c.cut (x.raw.tubeExpr b (c.tube b) (h n)))
    (a : ℕ → ℝ≥0∞) (ha : ∑' n, a n ≠ ⊤)
    (hs : ∀ᵐ y : PlaneCoord, Summable fun n => h n y)
    (hb : ∀ n, ENNReal.ofReal
      (floerTailNorm m x.raw.δ c.cut (x.raw.tubeExpr b (c.tube b) (h n))) ≤ a n) :
    IsFloerTail m x.raw.δ c.cut (x.raw.tubeExpr b (c.tube b) (fun z => ∑' n, h n z)) ∧
    ENNReal.ofReal (floerTailNorm m x.raw.δ c.cut
        (x.raw.tubeExpr b (c.tube b) (fun z => ∑' n, h n z))) ≤
      (Fintype.card (Fin (c.tube b).n × {ab // ab ∈ chartMultiIndices m}) : ℝ≥0∞) *
        ∑' n, a n := by
  haveI := x.raw.target.σ.finite
  haveI : CompleteSpace x.raw.target.E := FiniteDimensional.complete ℝ _
  have hδ : 0 ≤ x.raw.δ := x.raw.small.2.1.le
  choose G hG hGfin using fun n => Seminorm.isFloerTail_iff_jetQ.1 (hh n)
  set w : PlaneCoord → ℝ := fun y => Real.exp (x.raw.δ * y 1) with hw
  have hwc : Continuous w := Real.continuous_exp.comp (continuous_const.mul cont1)
  have hle : volume.restrict (endPeriod c.cut) ≤ volume.restrict (endStrip c.cut) :=
    Seminorm.restrict_endPeriod_le c.cut
  have hms : ∀ i, ∀ ab ∈ chartMultiIndices m, ∀ n,
      AEStronglyMeasurable (G n i ab) (volume.restrict (endStrip c.cut)) :=
    fun i ab hab n => (hG n i ab hab).2.2
  have hwms : ∀ i, ∀ ab ∈ chartMultiIndices m, ∀ n,
      AEStronglyMeasurable (fun y => G n i ab y * w y) (volume.restrict (endPeriod c.cut)) :=
    fun i ab hab n => ((hms i ab hab n).mono_measure hle).mul hwc.aestronglyMeasurable
  have hcomp : ∀ i, ∀ ab ∈ chartMultiIndices m, ∀ n,
      eLpNorm (fun y => G n i ab y * w y) 2 (volume.restrict (endPeriod c.cut)) ≤ a n := by
    intro i ab hab n
    have h1 : eLpNorm (fun y => G n i ab y * w y) 2 (volume.restrict (endPeriod c.cut)) ≤
        Seminorm.jetQ m x.raw.δ c.cut (G n) := by
      refine eLpNorm_mono fun y => ?_
      exact norm_apply_le_norm (Seminorm.jetVec m x.raw.δ (G n) y) (i, ⟨ab, hab⟩)
    refine h1.trans (le_trans ?_ (hb n))
    rw [Seminorm.floerTailNorm_eq (hG n), ENNReal.ofReal_toReal (hGfin n).ne]
  have hunw : ∀ i, ∀ ab ∈ chartMultiIndices m, ∀ n,
      eLpNorm (G n i ab) 2 (volume.restrict (endPeriod c.cut)) ≤ a n := by
    intro i ab hab n
    refine le_trans (eLpNorm_mono_ae ?_) (hcomp i ab hab n)
    have hmeas : MeasurableSet (endPeriod c.cut) :=
      ((isClosed_le continuous_const cont0).measurableSet).inter
        ((measurableSet_lt cont0.measurable measurable_const).inter
          (isClosed_le continuous_const cont1).measurableSet)
    filter_upwards [ae_restrict_mem hmeas] with y hy
    rw [norm_mul]
    refine le_mul_of_one_le_right (norm_nonneg _) ?_
    rw [hw, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.one_le_exp (mul_nonneg hδ (c.zero_le_cut.trans hy.2.2))
  have hcs : ∀ i, ∀ ab ∈ chartMultiIndices m,
      CompactSummable (endStrip c.cut) (fun n => G n i ab) := by
    intro i ab hab
    refine compactSummable_of_L2 (hms i ab hab) ha fun K hK hKU => ?_
    obtain ⟨C, hC, hper⟩ := periodic_L2_bound hK hKU
    exact ⟨C, hC, fun n => (hper _ (hG n i ab hab).2.1).trans
      (mul_le_mul_left' (hunw i ab hab n) _)⟩
  have hjets := fun i => weakJet_tsum (Seminorm.isOpen_endStrip' c.cut)
    (fun n ab hab => (hG n i ab hab).1) (hcs i)
  set G' : Fin (c.tube b).n → ℕ × ℕ → PlaneCoord → ℝ := fun i ab y => ∑' n, G n i ab y with hG'
  have heq : ∀ i, (fun y => ∑' n, x.raw.tubeExpr b (c.tube b) (h n) y i)
      =ᵐ[volume.restrict (endStrip c.cut)]
      fun y => x.raw.tubeExpr b (c.tube b) (fun z => ∑' n, h n z) y i := by
    intro i
    filter_upwards [ae_restrict_of_ae (Seminorm.ae_reflect b hs)] with y hy
    obtain ⟨L, hL⟩ : ∃ L : x.raw.target.E →L[ℝ] (Fin (c.tube b).n → ℝ),
        ∀ f : FloerAlong x.raw, x.raw.tubeExpr b (c.tube b) f y = L (f (reflectAt b y)) :=
      ⟨mfderiv x.raw.target.I 𝓘(ℝ, Fin (c.tube b).n → ℝ) ((c.tube b).log (y 0 : FloerTime))
        (x.raw.map.outward b y), fun _ => rfl⟩
    simp only [hL]
    rw [L.map_tsum hy]
    exact (tsum_apply (hy.map L L.continuous)).symm
  have hjet : FloerTailJet m c.cut
      (x.raw.tubeExpr b (c.tube b) (fun z => ∑' n, h n z)) G' := by
    intro i ab hab
    refine ⟨word_congr_left (heq i) _ _ (hjets i ab hab), fun y => ?_,
      (locallyIntegrableOn_tsum (Seminorm.isOpen_endStrip' c.cut)
        (hcs i ab hab)).aestronglyMeasurable⟩
    exact tsum_congr fun n => (hG n i ab hab).2.1 y
  have hwsum : ∀ i, ∀ ab ∈ chartMultiIndices m,
      eLpNorm (fun y => G' i ab y * w y) 2 (volume.restrict (endPeriod c.cut)) ≤ ∑' n, a n := by
    intro i ab hab
    have h1 : ∑' n, eLpNorm (fun y => G n i ab y * w y) 2 (volume.restrict (endPeriod c.cut)) ≤
        ∑' n, a n := ENNReal.tsum_le_tsum fun n => hcomp i ab hab n
    have e : (fun y => G' i ab y * w y) = fun y => ∑' n, G n i ab y * w y := by
      funext y
      exact tsum_mul_right.symm
    rw [e]
    exact (eLpNorm_tsum_le (hwms i ab hab) (ae_summable_of_L2 (hwms i ab hab)
      (ne_top_of_le_ne_top ha h1))).trans h1
  have hQ : Seminorm.jetQ m x.raw.δ c.cut G' ≤
      (Fintype.card (Fin (c.tube b).n × {ab // ab ∈ chartMultiIndices m}) : ℝ≥0∞) *
        ∑' n, a n := by
    have hm' : ∀ idx : Fin (c.tube b).n × {ab // ab ∈ chartMultiIndices m},
        AEStronglyMeasurable (fun y => ‖G' idx.1 idx.2.1 y * w y‖)
          (volume.restrict (endPeriod c.cut)) := fun idx =>
      (((hjet idx.1 idx.2.1 idx.2.2).2.2.mono_measure hle).mul hwc.aestronglyMeasurable).norm
    have h1 : Seminorm.jetQ m x.raw.δ c.cut G' ≤
        eLpNorm (∑ idx : Fin (c.tube b).n × {ab // ab ∈ chartMultiIndices m},
          fun y => ‖G' idx.1 idx.2.1 y * w y‖) 2 (volume.restrict (endPeriod c.cut)) := by
      refine eLpNorm_mono_real fun y => ?_
      rw [Finset.sum_apply]
      exact norm_apply_sum (Seminorm.jetVec m x.raw.δ G' y)
    refine h1.trans ((eLpNorm_sum_le (fun idx _ => hm' idx) one_le_two).trans ?_)
    rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    refine Finset.sum_le_sum fun idx _ => ?_
    rw [eLpNorm_norm]
    exact hwsum idx.1 idx.2.1 idx.2.2
  have hQfin : Seminorm.jetQ m x.raw.δ c.cut G' < ⊤ :=
    lt_of_le_of_lt hQ (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ha).lt_top
  refine ⟨Seminorm.isFloerTail_iff_jetQ.2 ⟨G', hjet, hQfin⟩, ?_⟩
  rw [Seminorm.floerTailNorm_eq hjet]
  exact ENNReal.ofReal_toReal_le.trans hQ

variable (x c m) in
/-- The sum of a series with summable norms. -/
theorem along_series (hm : 4 ≤ m) (hmk : m ≤ x.raw.k) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ h : ℕ → FloerAlong x.raw, (∀ n, h n ∈ alongSet x c m) →
      ∀ a : ℕ → ℝ≥0∞, ∑' n, a n ≠ ⊤ →
      (∀ n, ENNReal.ofReal (c.alongNorm m x.raw.δ (h n)) ≤ a n) →
      (∀ᵐ y : PlaneCoord, Summable fun n => h n y) →
      (fun y => ∑' n, h n y) ∈ alongSet x c m ∧
      ENNReal.ofReal (c.alongNorm m x.raw.δ (fun y => ∑' n, h n y)) ≤ K * ∑' n, a n := by
  refine ⟨(∑ j, ∑ _i : Fin (c.patch j).dim, ((chartMultiIndices m).card : ℝ≥0∞)) +
      ∑ b : Bool, (Fintype.card (Fin (c.tube b).n × {ab // ab ∈ chartMultiIndices m}) : ℝ≥0∞),
    ?_, fun h hh a ha hb hs => ?_⟩
  · exact ENNReal.add_ne_top.2 ⟨(ENNReal.sum_lt_top.2 fun _ _ => ENNReal.sum_lt_top.2 fun _ _ =>
      (ENNReal.natCast_ne_top _).lt_top).ne,
      (ENNReal.sum_lt_top.2 fun _ _ => (ENNReal.natCast_ne_top _).lt_top).ne⟩
  have hper : IsPeriodicAE (fun y => ∑' n, h n y) := by
    filter_upwards [ae_all_iff.2 fun n => (hh n).1] with y hy
    exact tsum_congr hy
  have hloc : x.raw.IsLocalSobolev m (fun y => ∑' n, h n y) := by
    intro P i
    obtain ⟨C, hC, hP⟩ := Bound.patchBound x c m hm hmk P
    obtain ⟨G, hG, -⟩ := patch_series h (fun n => (hh n).2.1) a ha hs P C hC (fun n => by
      refine le_trans (ENNReal.ofReal_le_ofReal
        (hP (h n) (hh n).1 (hh n).2.1 (hh n).2.2)) ?_
      rw [ENNReal.ofReal_mul hC]
      exact mul_le_mul_left' (hb n) _) i
    exact ⟨G, hG⟩
  have htail := fun b => tail_series h b (fun n => (hh n).2.2 b) a ha hs (fun n =>
    le_trans (ENNReal.ofReal_le_ofReal (tail_le_alongNorm b (h n))) (hb n))
  refine ⟨⟨hper, hloc, fun b => (htail b).1⟩, ?_⟩
  have hpatch : ∀ j, ENNReal.ofReal (chartSobolevNormVec (c.patch j).region m 2
      ((c.patch j).expr (fun y => ∑' n, h n y))) ≤
      (∑ _i : Fin (c.patch j).dim, ((chartMultiIndices m).card : ℝ≥0∞)) * ∑' n, a n := by
    intro j
    unfold chartSobolevNormVec
    rw [ENNReal.ofReal_sum_of_nonneg
      (fun i _ => show 0 ≤ chartSobolevNorm (c.patch j).region m 2
        (fun y => (c.patch j).expr (fun z => ∑' n, h n z) y i) from ENNReal.toReal_nonneg),
      Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    obtain ⟨G, hG, hGb⟩ := patch_series h (fun n => (hh n).2.1) a ha hs (c.patch j) 1
      zero_le_one (fun n => by
        rw [ENNReal.ofReal_one, one_mul]
        exact le_trans (ENNReal.ofReal_le_ofReal (patch_le_alongNorm j (h n))) (hb n)) i
    refine ENNReal.ofReal_toReal_le.trans ((enorm_le_sum_eLpNorm hG).trans ?_)
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun ab hab => (hGb ab hab).trans ?_
    rw [ENNReal.ofReal_one, one_mul]
  have hP0 : ∀ j, 0 ≤ chartSobolevNormVec (c.patch j).region m 2
      ((c.patch j).expr (fun y => ∑' n, h n y)) := fun _ =>
    Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hT0 : ∀ b, 0 ≤ floerTailNorm m x.raw.δ c.cut
      (x.raw.tubeExpr b (c.tube b) (fun y => ∑' n, h n y)) := fun _ => ENNReal.toReal_nonneg
  unfold FloerNormChoice.alongNorm
  rw [ENNReal.ofReal_add (Finset.sum_nonneg fun j _ => hP0 j)
      (Finset.sum_nonneg fun b _ => hT0 b),
    ENNReal.ofReal_sum_of_nonneg (fun j _ => hP0 j),
    ENNReal.ofReal_sum_of_nonneg (fun b _ => hT0 b), add_mul, Finset.sum_mul, Finset.sum_mul]
  exact add_le_add (Finset.sum_le_sum fun j _ => hpatch j)
    (Finset.sum_le_sum fun b _ => (htail b).2)

/-- The set and the norm only depend on the section almost everywhere. -/
theorem alongSet_congr {u v : FloerAlong x.raw} (hu : u ∈ alongSet x c m)
    (h : ∀ᵐ y : PlaneCoord, v y = u y) :
    v ∈ alongSet x c m ∧ c.alongNorm m x.raw.δ v = c.alongNorm m x.raw.δ u := by
  obtain ⟨hzero, hadd, hsmul, -⟩ := Seminorm.alongSeminorm x c m
  have hd : ∀ᵐ y : PlaneCoord, (v - u) y = 0 := by
    filter_upwards [h] with y hy
    rw [Pi.sub_apply, hy, sub_self]
  obtain ⟨hdS, hd0⟩ := hzero (v - u) hd
  have hv := hadd u hu (v - u) hdS
  have e : u + (v - u) = v := by abel
  rw [e] at hv
  have hneg := hsmul (-1) (v - u) hdS
  have hu' := hadd v hv.1 _ hneg.1
  have e' : v + (-1 : ℝ) • (v - u) = u := by
    rw [neg_one_smul]
    abel
  rw [e', hneg.2, hd0, mul_zero, add_zero] at hu'
  rw [hd0, add_zero] at hv
  exact ⟨hv.1, le_antisymm hv.2 hu'.2⟩

/-- Geometrically convergent series of sections converge in the norm along the cylinder. -/
theorem along_complete (hm : 4 ≤ m) (hmk : m ≤ x.raw.k) (f : ℕ → FloerAlong x.raw)
    (hf : ∀ n, f n ∈ alongSet x c m)
    (hn : ∀ n, c.alongNorm m x.raw.δ (f n) ≤ (1 / 4 : ℝ) ^ n) :
    (∀ᵐ y : PlaneCoord, Summable fun n => f n y) ∧
      (fun y => ∑' n, f n y) ∈ alongSet x c m ∧
      Tendsto (fun N => c.alongNorm m x.raw.δ
        ((fun y => ∑' n, f n y) - ∑ i ∈ Finset.range N, f i)) atTop (𝓝 0) := by
  haveI := x.raw.target.σ.finite
  haveI : CompleteSpace x.raw.target.E := FiniteDimensional.complete ℝ _
  obtain ⟨-, -, hsmul, hconv⟩ := Seminorm.alongSeminorm x c m
  have hs : ∀ᵐ y : PlaneCoord, Summable fun n => f n y := by
    have h2 := hconv (fun n => (2 : ℝ) ^ n • f n) (fun n => (hsmul _ _ (hf n)).1) (fun n => by
      rw [(hsmul _ _ (hf n)).2, abs_of_nonneg (by positivity)]
      refine (mul_le_mul_of_nonneg_left (hn n) (by positivity)).trans_eq ?_
      rw [← mul_pow]
      norm_num)
    filter_upwards [h2] with y hy
    refine Summable.of_norm_bounded_eventually_nat (fun n => (1 / 2 : ℝ) ^ n)
      summable_geometric_two ?_
    have h3 := (tendsto_zero_iff_norm_tendsto_zero.1 hy).eventually_le_const zero_lt_one
    filter_upwards [h3] with n hn1
    rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (by positivity)] at hn1
    rw [one_div, inv_pow, inv_eq_one_div, le_div_iff₀ (by positivity), mul_comm]
    exact hn1
  obtain ⟨K, hK, hser⟩ := along_series x c m hm hmk
  set S : ℝ≥0∞ := ∑' n : ℕ, ENNReal.ofReal ((1 / 4 : ℝ) ^ n) with hS
  have hSfin : S ≠ ⊤ := by
    rw [hS, ← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))]
    exact ENNReal.ofReal_ne_top
  have hshift : ∀ N : ℕ, ∑' n, ENNReal.ofReal ((1 / 4 : ℝ) ^ (n + N)) =
      ENNReal.ofReal ((1 / 4 : ℝ) ^ N) * S := by
    intro N
    rw [hS, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun n => ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← pow_add, add_comm]
  have htailsum : ∀ N : ℕ, (fun y => ∑' n, f (n + N) y) ∈ alongSet x c m ∧
      ENNReal.ofReal (c.alongNorm m x.raw.δ (fun y => ∑' n, f (n + N) y)) ≤
        K * (ENNReal.ofReal ((1 / 4 : ℝ) ^ N) * S) := by
    intro N
    have h1 := hser (fun n => f (n + N)) (fun n => hf _)
      (fun n => ENNReal.ofReal ((1 / 4 : ℝ) ^ (n + N)))
      (by rw [hshift]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hSfin)
      (fun n => ENNReal.ofReal_le_ofReal (hn _))
      (hs.mono fun y hy => (summable_nat_add_iff N).2 hy)
    rw [hshift] at h1
    exact h1
  have hg : (fun y => ∑' n, f n y) ∈ alongSet x c m := by
    have h0 := (htailsum 0).1
    simpa only [add_zero] using h0
  refine ⟨hs, hg, ?_⟩
  have hbound : ∀ N : ℕ, c.alongNorm m x.raw.δ
      ((fun y => ∑' n, f n y) - ∑ i ∈ Finset.range N, f i) ≤
      (K.toReal * S.toReal) * (1 / 4 : ℝ) ^ N := by
    intro N
    have he : ∀ᵐ y : PlaneCoord, ((fun y => ∑' n, f n y) - ∑ i ∈ Finset.range N, f i) y =
        ∑' n, f (n + N) y := by
      filter_upwards [hs] with y hy
      rw [Pi.sub_apply, Finset.sum_apply, ← sum_add_tsum_nat_add N hy, add_sub_cancel_left]
    rw [(alongSet_congr (htailsum N).1 he).2]
    have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top hK
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hSfin)) (htailsum N).2
    rw [ENNReal.toReal_ofReal (alongNorm_nonneg _), ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)] at h1
    exact h1.trans_eq (by ring)
  have hz : Tendsto (fun N : ℕ => (K.toReal * S.toReal) * (1 / 4 : ℝ) ^ N) atTop (𝓝 0) := by
    have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num)
      (by norm_num)).const_mul (K.toReal * S.toReal)
    rwa [mul_zero] at h1
  exact squeeze_zero (fun N => alongNorm_nonneg _) hbound hz

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels

end
