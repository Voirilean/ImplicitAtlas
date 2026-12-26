import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.Quotient
import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.End
import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op.Glue

/-!
# Completeness of the weighted source and target

The weighted sections form sequentially complete seminormed spaces: the chart components converge
in the chart Sobolev spaces of the punctured cores and, along a subsequence, almost everywhere on
the punctured chart targets; the end components converge in the periodic Sobolev spaces; and the
overlap and collar relations pass to the almost everywhere limits.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded

open ImplicitAtlas.Full.EL MeasureTheory Filter Set Matrix
open ImplicitAtlas.Full.EL.PuncturedCoreRegression
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op (collar_punctured
  local_inverse ae_restrict_of_locally)
open scoped ENNReal Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {D : CylindricalEllipticData ι} {k : ℕ} {δb δm : ℝ} (hD : D.Admissible k δb δm)

/-! ### Core sections -/

theorem core_mem_zero (T : BundleCocycle D.S ι) (m : ℕ) :
    D.IsPuncturedSobolevSection T m 2 0 :=
  ⟨fun a b => Eventually.of_forall fun y => by
      show (0 : ι → ℝ) = _ *ᵥ (0 : ι → ℝ)
      rw [Matrix.mulVec_zero], fun _ => sobolevVec_zero⟩

include hD in
theorem core_mem_add (T : BundleCocycle D.S ι) (m : ℕ) {s t : SectionFamily D.A ι}
    (hs : D.IsPuncturedSobolevSection T m 2 s) (ht : D.IsPuncturedSobolevSection T m 2 t) :
    D.IsPuncturedSobolevSection T m 2 (s + t) := by
  refine ⟨fun a b => ?_, fun a => sobolevVec_add (hD.isOpen_puncturedCore a) (hs.2 a) (ht.2 a)⟩
  filter_upwards [hs.1 a b, ht.1 a b] with y h1 h2
  show s b _ + t b _ = _ *ᵥ (s a y + t a y)
  rw [h1, h2, Matrix.mulVec_add]

theorem core_mem_smul (T : BundleCocycle D.S ι) (m : ℕ) (c : ℝ) {s : SectionFamily D.A ι}
    (hs : D.IsPuncturedSobolevSection T m 2 s) : D.IsPuncturedSobolevSection T m 2 (c • s) := by
  refine ⟨fun a b => ?_, fun a => sobolevVec_smul c (hs.2 a)⟩
  filter_upwards [hs.1 a b] with y h1
  show c • s b _ = _ *ᵥ (c • s a y)
  rw [h1, Matrix.mulVec_smul]

theorem core_norm_nonneg (m : ℕ) (s : SectionFamily D.A ι) : 0 ≤ D.puncturedSobolevNorm m 2 s :=
  Finset.sum_nonneg fun _ _ => sobolevNormVec_nonneg _ _ _

include hD in
theorem core_norm_zero (m : ℕ) : D.puncturedSobolevNorm m 2 (0 : SectionFamily D.A ι) = 0 :=
  Finset.sum_eq_zero fun a _ => sobolevNormVec_zero (hD.isOpen_puncturedCore a)

include hD in
theorem core_norm_add (T : BundleCocycle D.S ι) (m : ℕ) {s t : SectionFamily D.A ι}
    (hs : D.IsPuncturedSobolevSection T m 2 s) (ht : D.IsPuncturedSobolevSection T m 2 t) :
    D.puncturedSobolevNorm m 2 (s + t) ≤
      D.puncturedSobolevNorm m 2 s + D.puncturedSobolevNorm m 2 t := by
  unfold CylindricalEllipticData.puncturedSobolevNorm
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ =>
    sobolevNormVec_add (hD.isOpen_puncturedCore a) (hs.2 a) (ht.2 a)

include hD in
theorem core_norm_smul (T : BundleCocycle D.S ι) (m : ℕ) (c : ℝ) {s : SectionFamily D.A ι}
    (hs : D.IsPuncturedSobolevSection T m 2 s) :
    D.puncturedSobolevNorm m 2 (c • s) = |c| * D.puncturedSobolevNorm m 2 s := by
  unfold CylindricalEllipticData.puncturedSobolevNorm
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ =>
    sobolevNormVec_smul (hD.isOpen_puncturedCore a) c (hs.2 a)

include hD in
/-- Null sets of a punctured chart target pull back to null sets of the punctured overlap. -/
theorem ae_pullback_change (a b : D.A) {Q : PlaneCoord → Prop}
    (h : ∀ᵐ z ∂volume.restrict (D.puncturedTarget b), Q z) :
    ∀ᵐ y ∂volume.restrict (D.puncturedOverlap a b), Q (D.S.change a b y) := by
  set N := {z | z ∈ D.puncturedTarget b ∩ D.puncturedOverlap b a ∧ ¬Q z} with hNd
  have hN : volume N = 0 := by
    have h1 := (ae_restrict_iff' (hD.isOpen_puncturedTarget b).measurableSet).1 h
    refine measure_mono_null ?_ (ae_iff.1 h1)
    intro z hz hh
    exact hz.2 (hh hz.1.1)
  have himg : volume (D.S.change b a '' N) = 0 := by
    refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume ?_ hN
    exact ((hD.smoothAtlas 1 b a).differentiableOn (by norm_num)).mono fun z hz => hz.1.2.1
  rw [ae_restrict_iff' (hD.isOpen_puncturedOverlap a b).measurableSet, ae_iff]
  refine measure_mono_null (fun y hy => ?_) himg
  rw [Set.mem_setOf_eq, Classical.not_imp] at hy
  obtain ⟨hy, hq⟩ := hy
  have hov : y ∈ (D.S.chart a).target ∧ (D.S.chart a).symm y ∈ (D.S.chart b).source := by
    have h := hy.1
    rw [ChartSystem.overlap, PartialEquiv.trans_source] at h
    exact h
  set x := (D.S.chart a).symm y with hx
  have hxa : x ∈ (D.S.chart a).source := (D.S.chart a).map_target hov.1
  have hz : D.S.change a b y = D.S.chart b x := rfl
  have hback : (D.S.chart b).symm (D.S.chart b x) = x := (D.S.chart b).left_inv hov.2
  have hax : D.S.chart a x = y := (D.S.chart a).right_inv hov.1
  have hchange : D.S.change b a (D.S.change a b y) = y := by
    show D.S.chart a ((D.S.chart b).symm (D.S.chart b x)) = y
    rw [hback, hax]
  refine ⟨D.S.change a b y, ⟨⟨?_, ?_⟩, hq⟩, hchange⟩
  · rw [hz]
    exact ⟨(D.S.chart b).map_source hov.2, by rw [hback]; exact hy.2⟩
  · rw [hz]
    refine ⟨?_, by rw [hback]; exact hy.2⟩
    rw [ChartSystem.overlap, PartialEquiv.trans_source]
    refine ⟨(D.S.chart b).map_source hov.2, ?_⟩
    rw [Set.mem_preimage, hback]
    exact hxa

include hD in
/-- A property holding after the chart changes from the punctured cores holds on the punctured
chart target. -/
theorem ae_puncturedTarget_of_core (a : D.A) {Q : PlaneCoord → Prop}
    (h : ∀ b, ∀ᵐ z ∂volume.restrict (D.puncturedCore b ∩ D.puncturedOverlap b a),
      Q (D.S.change b a z)) :
    ∀ᵐ y ∂volume.restrict (D.puncturedTarget a), Q y := by
  have hN : ∀ b, volume {z | z ∈ D.puncturedCore b ∩ D.puncturedOverlap b a ∧
      ¬Q (D.S.change b a z)} = 0 := by
    intro b
    have hW : MeasurableSet (D.puncturedCore b ∩ D.puncturedOverlap b a) :=
      ((hD.isOpen_puncturedCore b).inter (hD.isOpen_puncturedOverlap b a)).measurableSet
    have h1 := (ae_restrict_iff' hW).1 (h b)
    refine measure_mono_null ?_ (ae_iff.1 h1)
    intro z hz hh
    exact hz.2 (hh hz.1)
  have himg : ∀ b, volume (D.S.change b a '' {z | z ∈ D.puncturedCore b ∩ D.puncturedOverlap b a ∧
      ¬Q (D.S.change b a z)}) = 0 := by
    intro b
    refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume ?_ (hN b)
    exact ((hD.smoothAtlas 1 b a).differentiableOn (by norm_num)).mono fun z hz => hz.1.2.1
  rw [ae_restrict_iff' (hD.isOpen_puncturedTarget a).measurableSet, ae_iff]
  refine measure_mono_null (fun y hy => ?_) (measure_iUnion_null himg)
  rw [Set.mem_setOf_eq, Classical.not_imp] at hy
  obtain ⟨hy, hq⟩ := hy
  obtain ⟨b, hxb, hzb⟩ := D.puncturedCore_cover (x := (D.S.chart a).symm y) hy.2
  have hxa : (D.S.chart a).symm y ∈ (D.S.chart a).source := (D.S.chart a).map_target hy.1
  have hback : (D.S.chart b).symm (D.S.chart b ((D.S.chart a).symm y)) =
      (D.S.chart a).symm y := (D.S.chart b).left_inv hxb
  have hchange : D.S.change b a (D.S.chart b ((D.S.chart a).symm y)) = y := by
    change D.S.chart a ((D.S.chart b).symm (D.S.chart b ((D.S.chart a).symm y))) = y
    rw [hback, (D.S.chart a).right_inv hy.1]
  refine Set.mem_iUnion.2 ⟨b, D.S.chart b ((D.S.chart a).symm y), ⟨⟨hzb, ?_⟩, ?_⟩, hchange⟩
  · refine ⟨?_, hzb.2⟩
    rw [ChartSystem.overlap, PartialEquiv.trans_source]
    refine ⟨(D.S.chart b).map_source hxb, ?_⟩
    rw [Set.mem_preimage, hback]
    exact hxa
  · rw [hchange]
    exact hq

include hD in
/-- Null sets of a punctured chart target pull back to null sets of the collar of an end. -/
theorem ae_pullback_collar (e : D.E) {Q : PlaneCoord → Prop}
    (h : ∀ᵐ z ∂volume.restrict (D.puncturedTarget (D.endData e).chartIdx), Q z) :
    ∀ᵐ y ∂volume.restrict (D.endData e).collar, Q ((D.endData e).change y) := by
  obtain ⟨w, ε, hw, hε, -, hrest⟩ := (hD.ends e).collar_gluing
  obtain ⟨hcol, -, hsm, hbij, -⟩ := hrest
  have hsub : (D.endData e).collar ⊆ (D.endData e).region.extCollarStrip w ε := by
    rw [hcol]
    intro y hy
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  refine ae_restrict_of_locally (D.endData e).isOpen_collar fun y0 hy0 => ?_
  obtain ⟨W, W', σ, hW, -, hy0W, hWU, hσ, hmap, -, hleft, -⟩ :=
    local_inverse (f := (D.endData e).change) (D.endData e).isOpen_collar
      (fun m => (hsm m).mono hsub) (fun y hy => hbij y (hsub hy)) hy0
  refine ⟨W, hW, hy0W, ?_⟩
  set N := {z | z ∈ W' ∩ D.puncturedTarget (D.endData e).chartIdx ∧ ¬Q z} with hNd
  have hN : volume N = 0 := by
    have h1 := (ae_restrict_iff' (hD.isOpen_puncturedTarget _).measurableSet).1 h
    refine measure_mono_null ?_ (ae_iff.1 h1)
    intro z hz hh
    exact hz.2 (hh hz.1.2)
  have himg : volume (σ '' N) = 0 := by
    refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume ?_ hN
    exact ((hσ 1).differentiableOn (by norm_num)).mono fun z hz => hz.1.1
  rw [ae_restrict_iff' hW.measurableSet, ae_iff]
  refine measure_mono_null (fun y hy => ?_) himg
  rw [Set.mem_setOf_eq, Classical.not_imp] at hy
  obtain ⟨hy, hq⟩ := hy
  exact ⟨(D.endData e).change y,
    ⟨⟨hmap hy, collar_punctured hD e (hWU hy)⟩, hq⟩, hleft y hy⟩

include hD in
theorem core_complete (T : BundleCocycle D.S ι) {m : ℕ} (hm : 1 ≤ m)
    (u : ℕ → SectionFamily D.A ι) (hu : ∀ n, D.IsPuncturedSobolevSection T m 2 (u n))
    (hc : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ p q, N ≤ p → N ≤ q →
      D.puncturedSobolevNorm m 2 (u p - u q) < ε) :
    ∃ w : SectionFamily D.A ι, D.IsPuncturedSobolevSection T m 2 w ∧
      Tendsto (fun n => D.puncturedSobolevNorm m 2 (u n - w)) atTop (𝓝 0) ∧
      ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ a, ∀ᵐ y ∂volume.restrict (D.puncturedTarget a),
        Tendsto (fun j => u (ns j) a y) atTop (𝓝 (w a y)) := by
  have hcore : ∀ a, ∃ g : PlaneCoord → ι → ℝ, IsChartSobolevVec (D.puncturedCore a) m 2 g ∧
      ∀ i, Tendsto (fun n => chartSobolevNorm (D.puncturedCore a) m 2
        (fun y => u n a y i - g y i)) atTop (𝓝 0) := by
    intro a
    refine sobolevVec_complete (hD.isOpen_puncturedCore a) (fun n => u n a)
      (fun n => (hu n).2 a) fun ε hε => ?_
    obtain ⟨N, hN⟩ := hc ε hε
    refine ⟨N, fun p q hp hq => lt_of_le_of_lt ?_ (hN p q hp hq)⟩
    exact Finset.single_le_sum
      (f := fun a => chartSobolevNormVec (D.puncturedCore a) m 2 ((u p - u q) a))
      (fun _ _ => sobolevNormVec_nonneg _ _ _) (Finset.mem_univ a)
  choose g hg hlim using hcore
  obtain ⟨ns, hns, hae⟩ := exists_common_subseq (J := D.A × ι)
    (fun j ns => ∀ᵐ y ∂volume.restrict (D.puncturedCore j.1),
      Tendsto (fun n => u (ns n) j.1 y j.2) atTop (𝓝 (g j.1 y j.2)))
    (fun j ns hns => by
      obtain ⟨ms, hms, h⟩ := chart_exists_ae_subseq (hD.isOpen_puncturedCore j.1)
        (f := fun n y => u (ns n) j.1 y j.2) (g := fun y => g j.1 y j.2)
        (fun n => (hu (ns n)).2 j.1 j.2) (hg j.1 j.2)
        ((hlim j.1 j.2).comp hns.tendsto_atTop)
      exact ⟨ms, hms, h⟩)
    (fun j ns ms hms h => h.mono fun y hy => hy.comp hms.tendsto_atTop)
  have haev : ∀ a, ∀ᵐ y ∂volume.restrict (D.puncturedCore a),
      Tendsto (fun j => u (ns j) a y) atTop (𝓝 (g a y)) := by
    intro a
    filter_upwards [ae_all_iff.2 fun i => hae (a, i)] with y hy
    exact tendsto_pi_nhds.2 hy
  set w : SectionFamily D.A ι := fun a y => limUnder atTop (fun j => u (ns j) a y) with hw
  have hwg : ∀ a, w a =ᵐ[volume.restrict (D.puncturedCore a)] g a := by
    intro a
    filter_upwards [haev a] with y hy
    exact hy.limUnder_eq
  have htar : ∀ a, ∀ᵐ y ∂volume.restrict (D.puncturedTarget a),
      Tendsto (fun j => u (ns j) a y) atTop (𝓝 (w a y)) := by
    intro a
    have h : ∀ᵐ y ∂volume.restrict (D.puncturedTarget a),
        ∃ l, Tendsto (fun j => u (ns j) a y) atTop (𝓝 l) := by
      refine ae_puncturedTarget_of_core hD a fun b => ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset Set.inter_subset_left (haev b),
        ae_restrict_of_ae_restrict_of_subset Set.inter_subset_right
          (ae_all_iff.2 fun j => (hu (ns j)).1 b a)] with z h1 h2
      refine ⟨T.trans b a ((D.S.chart b).symm z) *ᵥ g b z, ?_⟩
      have hcont : Continuous fun v : ι → ℝ => T.trans b a ((D.S.chart b).symm z) *ᵥ v :=
        Continuous.matrix_mulVec continuous_const continuous_id
      exact ((hcont.tendsto _).comp h1).congr fun j => (h2 j).symm
    filter_upwards [h] with y hy
    exact tendsto_nhds_limUnder hy
  have hwS : ∀ a, IsChartSobolevVec (D.puncturedCore a) m 2 (w a) := by
    intro a i
    obtain ⟨G, hG⟩ := hg a i
    refine ⟨G, (hasChartWeakJet_congr ?_ G).1 hG⟩
    exact (hwg a).symm.mono fun y hy => congrFun hy i
  refine ⟨w, ⟨fun a b => ?_, hwS⟩, ?_, ns, hns, htar⟩
  · have hov : D.puncturedOverlap a b ⊆ D.puncturedTarget a := by
      intro y hy
      have h := hy.1
      rw [ChartSystem.overlap, PartialEquiv.trans_source] at h
      exact ⟨h.1, hy.2⟩
    filter_upwards [ae_all_iff.2 fun j => (hu (ns j)).1 a b,
      ae_restrict_of_ae_restrict_of_subset hov (htar a),
      ae_pullback_change hD a b (htar b)] with y h1 h2 h3
    have hcont : Continuous fun v : ι → ℝ => T.trans a b ((D.S.chart a).symm y) *ᵥ v :=
      Continuous.matrix_mulVec continuous_const continuous_id
    exact tendsto_nhds_unique h3 (((hcont.tendsto _).comp h2).congr fun j => (h1 j).symm)
  · have h : ∀ a, Tendsto (fun n => chartSobolevNormVec (D.puncturedCore a) m 2 ((u n - w) a))
        atTop (𝓝 0) := by
      intro a
      have e : ∀ n, chartSobolevNormVec (D.puncturedCore a) m 2 ((u n - w) a) =
          ∑ i, chartSobolevNorm (D.puncturedCore a) m 2 (fun y => u n a y i - g a y i) := by
        intro n
        refine Finset.sum_congr rfl fun i _ => chartSobolevNorm_congr_ae ?_
        exact (hwg a).mono fun y hy => by
          show u n a y i - w a y i = u n a y i - g a y i
          rw [hy]
      simp only [e]
      simpa only [Finset.sum_const_zero] using
        tendsto_finset_sum (Finset.univ : Finset ι) fun i _ => hlim a i
    simpa only [Finset.sum_const_zero] using
      tendsto_finset_sum (Finset.univ : Finset D.A) fun a _ => h a

/-! ### Vector valued periodic functions on the ends -/

section EndVec

variable {dir : EndDirection} {N : ℝ} {m : ℕ}

theorem endVec_zero : IsEndSobolevVec (dir.region N) m (0 : PlaneCoord → ι → ℝ) :=
  fun _ => endSobolev_zero

theorem endVec_add (hm : 1 ≤ m) {f g : PlaneCoord → ι → ℝ}
    (hf : IsEndSobolevVec (dir.region N) m f) (hg : IsEndSobolevVec (dir.region N) m g) :
    IsEndSobolevVec (dir.region N) m (f + g) := fun i => endSobolev_add hm (hf i) (hg i)

theorem endVec_smul (hm : 1 ≤ m) (c : ℝ) {f : PlaneCoord → ι → ℝ}
    (hf : IsEndSobolevVec (dir.region N) m f) : IsEndSobolevVec (dir.region N) m (c • f) :=
  fun i => endSobolev_smul hm c (hf i)

theorem endNormVec_nonneg (r : CylinderRegion) (m : ℕ) (f : PlaneCoord → ι → ℝ) :
    0 ≤ endSobolevNormVec r m f := Finset.sum_nonneg fun _ _ => endNorm_nonneg _ _ _

theorem endNormVec_zero (hm : 1 ≤ m) :
    endSobolevNormVec (dir.region N) m (0 : PlaneCoord → ι → ℝ) = 0 :=
  Finset.sum_eq_zero fun _ _ => endNorm_zero hm

theorem endNormVec_add (hm : 1 ≤ m) {f g : PlaneCoord → ι → ℝ}
    (hf : IsEndSobolevVec (dir.region N) m f) (hg : IsEndSobolevVec (dir.region N) m g) :
    endSobolevNormVec (dir.region N) m (f + g) ≤
      endSobolevNormVec (dir.region N) m f + endSobolevNormVec (dir.region N) m g := by
  unfold endSobolevNormVec
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => endNorm_add_le hm (hf i) (hg i)

theorem endNormVec_smul (hm : 1 ≤ m) (c : ℝ) {f : PlaneCoord → ι → ℝ}
    (hf : IsEndSobolevVec (dir.region N) m f) :
    endSobolevNormVec (dir.region N) m (c • f) = |c| * endSobolevNormVec (dir.region N) m f := by
  unfold endSobolevNormVec
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => endNorm_smul hm c (hf i)

theorem endVec_complete (hm : 1 ≤ m) (f : ℕ → PlaneCoord → ι → ℝ)
    (hf : ∀ n, IsEndSobolevVec (dir.region N) m (f n))
    (hc : ∀ ε : ℝ, 0 < ε → ∃ M, ∀ p q, M ≤ p → M ≤ q →
      endSobolevNormVec (dir.region N) m (f p - f q) < ε) :
    ∃ g : PlaneCoord → ι → ℝ, IsEndSobolevVec (dir.region N) m g ∧
      Tendsto (fun n => endSobolevNormVec (dir.region N) m (f n - g)) atTop (𝓝 0) ∧
      ∀ ns : ℕ → ℕ, StrictMono ns → ∃ ms : ℕ → ℕ, StrictMono ms ∧
        ∀ᵐ y ∂volume.restrict (dir.region N).strip,
          Tendsto (fun j => f (ns (ms j)) y) atTop (𝓝 (g y)) := by
  have h : ∀ i, ∃ g, IsEndSobolev (dir.region N) m g ∧
      Tendsto (fun n => endSobolevNorm (dir.region N) m (fun y => f n y i - g y)) atTop (𝓝 0) := by
    intro i
    refine end_complete hm (fun n y => f n y i) (fun n => hf n i) fun ε hε => ?_
    obtain ⟨M, hM⟩ := hc ε hε
    refine ⟨M, fun p q hp hq => lt_of_le_of_lt ?_ (hM p q hp hq)⟩
    exact Finset.single_le_sum
      (f := fun i => endSobolevNorm (dir.region N) m (fun y => (f p - f q) y i))
      (fun _ _ => endNorm_nonneg _ _ _) (Finset.mem_univ i)
  choose g hg hlim using h
  refine ⟨fun y i => g i y, hg, ?_, fun ns hns => ?_⟩
  · have h : ∀ i ∈ (Finset.univ : Finset ι),
        Tendsto (fun n => endSobolevNorm (dir.region N) m (fun y => f n y i - g i y))
          atTop (𝓝 0) := fun i _ => hlim i
    have h' := tendsto_finset_sum (Finset.univ : Finset ι) h
    rw [Finset.sum_const_zero] at h'
    exact h'
  · obtain ⟨ms, hms, hae⟩ := exists_common_subseq (J := ι)
      (fun i ms => ∀ᵐ y ∂volume.restrict (dir.region N).strip,
        Tendsto (fun j => f (ns (ms j)) y i) atTop (𝓝 (g i y)))
      (fun i ms hms => by
        obtain ⟨ms', hms', h⟩ := end_exists_ae_subseq hm
          (f := fun j y => f (ns (ms j)) y i) (g := g i) (fun j => hf _ i) (hg i)
          ((hlim i).comp (hns.comp hms).tendsto_atTop)
        exact ⟨ms', hms', h⟩)
      (fun i ms ms' hms' h => h.mono fun y hy => hy.comp hms'.tendsto_atTop)
    refine ⟨ms, hms, ?_⟩
    filter_upwards [ae_all_iff.2 hae] with y hy
    exact tendsto_pi_nhds.2 hy

end EndVec

/-! ### The weighted source -/

include hD in
theorem order_one_le : 1 ≤ k := by
  have h : 6 ≤ k := hD.order
  omega

include hD in
theorem order_pred_one_le : 1 ≤ k - 1 := by
  have h : 6 ≤ k := hD.order
  omega

theorem srcEndExpr_add (s t : SrcTuple D) (e : D.E) (y : PlaneCoord) :
    srcEndExpr D δb δm (s + t) e y = srcEndExpr D δb δm s e y + srcEndExpr D δb δm t e y := by
  show (s.2.1 e + t.2.1 e) + _ • (s.2.2 e y + t.2.2 e y) =
    (s.2.1 e + _ • s.2.2 e y) + (t.2.1 e + _ • t.2.2 e y)
  rw [smul_add]
  abel

theorem srcEndExpr_smul (c : ℝ) (s : SrcTuple D) (e : D.E) (y : PlaneCoord) :
    srcEndExpr D δb δm (c • s) e y = c • srcEndExpr D δb δm s e y := by
  show c • s.2.1 e + _ • (c • s.2.2 e y) = c • (s.2.1 e + _ • s.2.2 e y)
  rw [smul_add, smul_comm]

theorem srcEndExpr_zero (e : D.E) (y : PlaneCoord) :
    srcEndExpr D δb δm (0 : SrcTuple D) e y = 0 := by
  show (0 : ι → ℝ) + _ • (0 : ι → ℝ) = 0
  rw [smul_zero, add_zero]

set_option maxHeartbeats 2000000 in
/-- The weighted source as a complete seminormed space of representatives. -/
def srcData : SemiData (SrcTuple D) where
  carrier := srcSections D k δb δm
  nrm := srcNorm D k
  zero_mem := by
    refine ⟨core_mem_zero D.src k, fun _ _ => rfl, fun _ => endVec_zero, fun e => ?_⟩
    exact Eventually.of_forall fun y => by
      rw [srcEndExpr_zero, Matrix.mulVec_zero]
      rfl
  add_mem s t hs ht := by
    have hk := order_one_le hD
    refine ⟨core_mem_add hD D.src k hs.1 ht.1, fun e he => ?_,
      fun e => endVec_add hk (hs.2.2.1 e) (ht.2.2.1 e), fun e => ?_⟩
    · show s.2.1 e + t.2.1 e = 0
      rw [hs.2.1 e he, ht.2.1 e he, add_zero]
    · filter_upwards [hs.2.2.2 e, ht.2.2.2 e] with y h1 h2
      show s.1 _ _ + t.1 _ _ = _
      rw [h1, h2, srcEndExpr_add, Matrix.mulVec_add]
  smul_mem c s hs := by
    have hk := order_one_le hD
    refine ⟨core_mem_smul D.src k c hs.1, fun e he => ?_,
      fun e => endVec_smul hk c (hs.2.2.1 e), fun e => ?_⟩
    · show c • s.2.1 e = 0
      rw [hs.2.1 e he, smul_zero]
    · filter_upwards [hs.2.2.2 e] with y h1
      show c • s.1 _ _ = _
      rw [h1, srcEndExpr_smul, Matrix.mulVec_smul]
  nrm_zero := by
    have hk := order_one_le hD
    unfold srcNorm
    rw [show (0 : SrcTuple D).1 = 0 from rfl, core_norm_zero hD, zero_add]
    refine Finset.sum_eq_zero fun e _ => ?_
    rw [show (0 : SrcTuple D).2.2 e = 0 from rfl]
    have h : endSobolevNormVec (D.endData e).region k (0 : PlaneCoord → ι → ℝ) = 0 :=
      endNormVec_zero hk
    rw [h, add_zero]
    exact Finset.sum_eq_zero fun i _ => abs_zero
  nrm_add s t hs ht := by
    have hk := order_one_le hD
    unfold srcNorm
    have hc := core_norm_add hD D.src k hs.1 ht.1
    refine le_trans (add_le_add hc (Finset.sum_le_sum fun e _ => add_le_add
      (show (∑ i, |(s + t).2.1 e i|) ≤ (∑ i, |s.2.1 e i|) + ∑ i, |t.2.1 e i| by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun i _ => abs_add _ _)
      (show endSobolevNormVec (D.endData e).region k ((s + t).2.2 e) ≤
          endSobolevNormVec (D.endData e).region k (s.2.2 e) +
          endSobolevNormVec (D.endData e).region k (t.2.2 e) from
        endNormVec_add hk (hs.2.2.1 e) (ht.2.2.1 e)))) (le_of_eq ?_)
    simp only [Finset.sum_add_distrib]
    ring
  nrm_smul c s hs := by
    have hk := order_one_le hD
    unfold srcNorm
    rw [show (c • s).1 = c • s.1 from rfl, core_norm_smul hD D.src k c hs.1, mul_add,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    have h : endSobolevNormVec (D.endData e).region k ((c • s).2.2 e) =
        |c| * endSobolevNormVec (D.endData e).region k (s.2.2 e) :=
      endNormVec_smul hk c (hs.2.2.1 e)
    rw [h, mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => abs_mul c (s.2.1 e i)
  complete u hu hc := by
    have hk := order_one_le hD
    have hterm : ∀ (s : SrcTuple D) (e : D.E),
        (∑ i, |s.2.1 e i|) + endSobolevNormVec (D.endData e).region k (s.2.2 e) ≤
          srcNorm D k s := by
      intro s e
      refine le_trans ?_ (le_add_of_nonneg_left (core_norm_nonneg _ _))
      exact Finset.single_le_sum
        (f := fun e => (∑ i, |s.2.1 e i|) + endSobolevNormVec (D.endData e).region k (s.2.2 e))
        (fun _ _ => add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
          (endNormVec_nonneg _ _ _)) (Finset.mem_univ e)
    obtain ⟨w, hw, hwlim, ns, hns, hwae⟩ := core_complete hD D.src hk (fun n => (u n).1)
      (fun n => (hu n).1) (fun ε hε => by
        obtain ⟨M, hM⟩ := hc ε hε
        refine ⟨M, fun p q hp hq => lt_of_le_of_lt ?_ (hM p q hp hq)⟩
        exact le_add_of_nonneg_right (Finset.sum_nonneg fun e _ => add_nonneg
          (Finset.sum_nonneg fun _ _ => abs_nonneg _) (endNormVec_nonneg _ _ _)))
    have hcst : ∀ e i, ∃ c : ℝ, Tendsto (fun n => (u n).2.1 e i) atTop (𝓝 c) := by
      intro e i
      refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε => ?_)
      obtain ⟨M, hM⟩ := hc ε hε
      refine ⟨M, fun p hp q hq => lt_of_le_of_lt ?_ (hM p q hp hq)⟩
      rw [Real.dist_eq]
      refine le_trans ?_ (le_trans (le_add_of_nonneg_right (endNormVec_nonneg _ _ _))
        (hterm (u p - u q) e))
      exact Finset.single_le_sum (f := fun i => |(u p - u q).2.1 e i|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ i)
    choose c hclim using hcst
    have hend : ∀ e : D.E, ∃ g : PlaneCoord → ι → ℝ,
        IsEndSobolevVec (D.endData e).region k g ∧
        Tendsto (fun n => endSobolevNormVec (D.endData e).region k ((u n).2.2 e - g))
          atTop (𝓝 0) ∧
        ∀ ns : ℕ → ℕ, StrictMono ns → ∃ ms : ℕ → ℕ, StrictMono ms ∧
          ∀ᵐ y ∂volume.restrict (D.endData e).region.strip,
            Tendsto (fun j => (u (ns (ms j))).2.2 e y) atTop (𝓝 (g y)) := by
      intro e
      refine endVec_complete (dir := (D.endData e).direction) (N := (D.endData e).start) hk
        (fun n => (u n).2.2 e) (fun n => (hu n).2.2.1 e) fun ε hε => ?_
      obtain ⟨M, hM⟩ := hc ε hε
      refine ⟨M, fun p q hp hq => lt_of_le_of_lt ?_ (hM p q hp hq)⟩
      exact le_trans (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => abs_nonneg _))
        (hterm (u p - u q) e)
    choose g hg hglim hgae using hend
    refine ⟨(w, c, g), ⟨hw, fun e he => ?_, hg, fun e => ?_⟩, ?_⟩
    · funext i
      refine tendsto_nhds_unique (hclim e i) ?_
      have h : (fun n => (u n).2.1 e i) = fun _ => (0 : ℝ) := funext fun n => by
        rw [(hu n).2.1 e he]
        rfl
      rw [h]
      exact tendsto_const_nhds
    · obtain ⟨ms, hms, hae⟩ := hgae e ns hns
      have hcol : (D.endData e).collar ⊆ (D.endData e).region.strip := (D.endData e).collar_sub
      filter_upwards [ae_all_iff.2 fun n => (hu n).2.2.2 e,
        ae_restrict_of_ae_restrict_of_subset hcol hae,
        ae_pullback_collar hD e (hwae (D.endData e).chartIdx)] with y h1 h2 h3
      set M := (D.endData e).srcFrame y with hM
      set a := Real.exp (-(D.endWeight δb δm e) * (D.endData e).region.distance y) with ha
      have hcont : Continuous fun p : (ι → ℝ) × (ι → ℝ) => M *ᵥ (p.1 + a • p.2) :=
        Continuous.matrix_mulVec continuous_const
          (continuous_fst.add (continuous_snd.const_smul a))
      have hcv : Tendsto (fun j => (u (ns (ms j))).2.1 e) atTop (𝓝 (c e)) :=
        tendsto_pi_nhds.2 fun i => (hclim e i).comp (hns.comp hms).tendsto_atTop
      have hR : Tendsto (fun j => M *ᵥ ((u (ns (ms j))).2.1 e + a • (u (ns (ms j))).2.2 e y))
          atTop (𝓝 (M *ᵥ (c e + a • g e y))) :=
        (hcont.tendsto (c e, g e y)).comp (hcv.prod_mk_nhds h2)
      exact tendsto_nhds_unique (h3.comp hms.tendsto_atTop) (hR.congr fun j => (h1 _).symm)
    · have hcsum : ∀ e : D.E, Tendsto (fun n => (∑ i, |(u n).2.1 e i - c e i|) +
          endSobolevNormVec (D.endData e).region k ((u n).2.2 e - g e)) atTop (𝓝 0) := by
        intro e
        have h : ∀ i ∈ (Finset.univ : Finset ι),
            Tendsto (fun n => |(u n).2.1 e i - c e i|) atTop (𝓝 0) := by
          intro i _
          have h := ((hclim e i).sub_const (c e i)).abs
          rwa [sub_self, abs_zero] at h
        have h' := (tendsto_finset_sum (Finset.univ : Finset ι) h).add (hglim e)
        rwa [Finset.sum_const_zero, add_zero] at h'
      have h' := hwlim.add (tendsto_finset_sum (Finset.univ : Finset D.E) fun e _ => hcsum e)
      rw [Finset.sum_const_zero, add_zero] at h'
      exact h'

/-! ### The weighted target -/

theorem tgtWeighted_add (s t : TgtTuple D) (e : D.E) :
    tgtWeighted D δb δm (s + t) e = tgtWeighted D δb δm s e + tgtWeighted D δb δm t e := by
  funext y
  simp only [tgtWeighted, Pi.add_apply, Prod.snd_add, smul_add]

theorem tgtWeighted_smul (c : ℝ) (s : TgtTuple D) (e : D.E) :
    tgtWeighted D δb δm (c • s) e = c • tgtWeighted D δb δm s e := by
  funext y
  simp only [tgtWeighted, Pi.smul_apply, Prod.smul_snd]
  rw [smul_comm]

theorem tgtWeighted_zero (e : D.E) : tgtWeighted D δb δm (0 : TgtTuple D) e = 0 := by
  funext y
  simp only [tgtWeighted, Pi.zero_apply, Prod.snd_zero, smul_zero]

theorem tgtWeighted_sub (s t : TgtTuple D) (e : D.E) :
    tgtWeighted D δb δm (s - t) e = tgtWeighted D δb δm s e - tgtWeighted D δb δm t e := by
  funext y
  simp only [tgtWeighted, Pi.sub_apply, Prod.snd_sub, smul_sub]

set_option maxHeartbeats 2000000 in
/-- The weighted target as a complete seminormed space of representatives. -/
def tgtData : SemiData (TgtTuple D) where
  carrier := tgtSections D k δb δm
  nrm := tgtNorm D k δb δm
  zero_mem := by
    refine ⟨core_mem_zero D.tgt (k - 1), fun e => ?_, fun e => ?_⟩
    · rw [tgtWeighted_zero]
      exact endVec_zero
    · exact Eventually.of_forall fun y => by
        rw [show (0 : TgtTuple D).2 e y = 0 from rfl, Matrix.mulVec_zero]
        rfl
  add_mem s t hs ht := by
    have hk := order_pred_one_le hD
    refine ⟨core_mem_add hD D.tgt (k - 1) hs.1 ht.1, fun e => ?_, fun e => ?_⟩
    · rw [tgtWeighted_add]
      exact endVec_add hk (hs.2.1 e) (ht.2.1 e)
    · filter_upwards [hs.2.2 e, ht.2.2 e] with y h1 h2
      show s.1 _ _ + t.1 _ _ = _ *ᵥ (s.2 e y + t.2 e y)
      rw [h1, h2, Matrix.mulVec_add]
  smul_mem c s hs := by
    have hk := order_pred_one_le hD
    refine ⟨core_mem_smul D.tgt (k - 1) c hs.1, fun e => ?_, fun e => ?_⟩
    · rw [tgtWeighted_smul]
      exact endVec_smul hk c (hs.2.1 e)
    · filter_upwards [hs.2.2 e] with y h1
      show c • s.1 _ _ = _ *ᵥ (c • s.2 e y)
      rw [h1, Matrix.mulVec_smul]
  nrm_zero := by
    have hk := order_pred_one_le hD
    unfold tgtNorm
    rw [show (0 : TgtTuple D).1 = 0 from rfl, core_norm_zero hD, zero_add]
    refine Finset.sum_eq_zero fun e _ => ?_
    rw [tgtWeighted_zero]
    exact endNormVec_zero hk
  nrm_add s t hs ht := by
    have hk := order_pred_one_le hD
    unfold tgtNorm
    have hc := core_norm_add hD D.tgt (k - 1) hs.1 ht.1
    refine le_trans (add_le_add hc (Finset.sum_le_sum fun e _ =>
      (show endSobolevNormVec (D.endData e).region (k - 1) (tgtWeighted D δb δm (s + t) e) ≤
          endSobolevNormVec (D.endData e).region (k - 1) (tgtWeighted D δb δm s e) +
          endSobolevNormVec (D.endData e).region (k - 1) (tgtWeighted D δb δm t e) by
        rw [tgtWeighted_add]
        exact endNormVec_add hk (hs.2.1 e) (ht.2.1 e)))) (le_of_eq ?_)
    simp only [Finset.sum_add_distrib]
    ring
  nrm_smul c s hs := by
    have hk := order_pred_one_le hD
    unfold tgtNorm
    rw [show (c • s).1 = c • s.1 from rfl, core_norm_smul hD D.tgt (k - 1) c hs.1, mul_add,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [tgtWeighted_smul]
    exact endNormVec_smul hk c (hs.2.1 e)
  complete u hu hc := by
    have hk := order_pred_one_le hD
    obtain ⟨w, hw, hwlim, ns, hns, hwae⟩ := core_complete hD D.tgt hk (fun n => (u n).1)
      (fun n => (hu n).1) (fun ε hε => by
        obtain ⟨M, hM⟩ := hc ε hε
        refine ⟨M, fun p q hp hq => lt_of_le_of_lt ?_ (hM p q hp hq)⟩
        exact le_add_of_nonneg_right (Finset.sum_nonneg fun e _ => endNormVec_nonneg _ _ _))
    have hend : ∀ e : D.E, ∃ g : PlaneCoord → ι → ℝ,
        IsEndSobolevVec (D.endData e).region (k - 1) g ∧
        Tendsto (fun n => endSobolevNormVec (D.endData e).region (k - 1)
          (tgtWeighted D δb δm (u n) e - g)) atTop (𝓝 0) ∧
        ∀ ns : ℕ → ℕ, StrictMono ns → ∃ ms : ℕ → ℕ, StrictMono ms ∧
          ∀ᵐ y ∂volume.restrict (D.endData e).region.strip,
            Tendsto (fun j => tgtWeighted D δb δm (u (ns (ms j))) e y) atTop (𝓝 (g y)) := by
      intro e
      refine endVec_complete (dir := (D.endData e).direction) (N := (D.endData e).start) hk
        (fun n => tgtWeighted D δb δm (u n) e) (fun n => (hu n).2.1 e) fun ε hε => ?_
      obtain ⟨M, hM⟩ := hc ε hε
      refine ⟨M, fun p q hp hq => lt_of_le_of_lt ?_ (hM p q hp hq)⟩
      rw [← tgtWeighted_sub]
      refine le_trans ?_ (le_add_of_nonneg_left (core_norm_nonneg _ _))
      exact Finset.single_le_sum
        (f := fun e => endSobolevNormVec (D.endData e).region (k - 1)
          (tgtWeighted D δb δm (u p - u q) e))
        (fun _ _ => endNormVec_nonneg _ _ _) (Finset.mem_univ e)
    choose g hg hglim hgae using hend
    set z : D.E → PlaneCoord → ι → ℝ := fun e y =>
      Real.exp (-(D.endWeight δb δm e * (D.endData e).region.distance y)) • g e y with hz
    have hzw : ∀ e, tgtWeighted D δb δm (w, z) e = g e := by
      intro e
      funext y
      show Real.exp (D.endWeight δb δm e * (D.endData e).region.distance y) • z e y = g e y
      rw [hz]
      simp only
      rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
    refine ⟨(w, z), ⟨hw, fun e => ?_, fun e => ?_⟩, ?_⟩
    · rw [hzw]
      exact hg e
    · obtain ⟨ms, hms, hae⟩ := hgae e ns hns
      have hcol : (D.endData e).collar ⊆ (D.endData e).region.strip := (D.endData e).collar_sub
      filter_upwards [ae_all_iff.2 fun n => (hu n).2.2 e,
        ae_restrict_of_ae_restrict_of_subset hcol hae,
        ae_pullback_collar hD e (hwae (D.endData e).chartIdx)] with y h1 h2 h3
      set M := (D.endData e).tgtFrame y with hM
      set a := Real.exp (-(D.endWeight δb δm e * (D.endData e).region.distance y)) with ha
      have hcont : Continuous fun p : ι → ℝ => M *ᵥ (a • p) :=
        Continuous.matrix_mulVec continuous_const (continuous_id.const_smul a)
      have hR : Tendsto (fun j => M *ᵥ (a • tgtWeighted D δb δm (u (ns (ms j))) e y))
          atTop (𝓝 (M *ᵥ (a • g e y))) := (hcont.tendsto (g e y)).comp h2
      refine tendsto_nhds_unique (h3.comp hms.tendsto_atTop) (hR.congr fun j => ?_)
      have e1 : a • tgtWeighted D δb δm (u (ns (ms j))) e y = (u (ns (ms j))).2 e y := by
        show a • (Real.exp (D.endWeight δb δm e * (D.endData e).region.distance y) •
          (u (ns (ms j))).2 e y) = _
        rw [ha, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
      rw [e1]
      exact (h1 _).symm
    · have h : ∀ e ∈ (Finset.univ : Finset D.E),
          Tendsto (fun n => endSobolevNormVec (D.endData e).region (k - 1)
            (tgtWeighted D δb δm (u n - (w, z)) e)) atTop (𝓝 0) := by
        intro e _
        refine (hglim e).congr fun n => ?_
        rw [tgtWeighted_sub, hzw]
      have h' := hwlim.add (tendsto_finset_sum (Finset.univ : Finset D.E) h)
      rw [Finset.sum_const_zero, add_zero] at h'
      exact h'

end ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded
end
