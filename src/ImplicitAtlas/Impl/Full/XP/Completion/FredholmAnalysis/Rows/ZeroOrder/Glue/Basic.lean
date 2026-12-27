import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.ZeroOrder.Glue.Abstract

/-!
# Compactness of `W^{k} → W^{k-1}` on a punctured surface with cylindrical ends

Core sections and end functions which agree on the collars and are uniformly bounded in `W^{k,2}`
have a subsequence which is Cauchy in `W^{k-1,2}` of every punctured core and of every finite piece
of every end (Pardon, arXiv:1309.2370v6, §B.5 and §C.5).  Near the excised discs the core sections
are read off from the ends, near the starts of the ends the end functions are read off from the
core.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.ZeroOrder.Glue

open ImplicitAtlas.Full.EL MeasureTheory Set Filter Metric Matrix
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
  (HasSmoothChartInverse map_restrict_le hasSmoothChartInverse_id)
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Cokernel
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op
  (IsWordJet IsWordJet.periodic jet_aesm endNorm_jet null_line local_inverse collar_punctured
    exponent_two)
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.KernelRange (word_restrict jet_sub)
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded
  (redPeriod exists_setLIntegral_le ae_eq_redPeriod endJet_word endJet_memLp)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Regularity
  (chart_inverse change_mem)
open ImplicitAtlas.Full.EL.Impl.SobolevChartBanach (lintegral_nnnorm_rpow_eq)
open scoped ENNReal Topology ContDiff Manifold

variable {ι : Type} [Fintype ι]

/-! ### Chart inverses and pull back of null sets -/

theorem inv_of_pair {f σ : PlaneCoord → PlaneCoord} {W W' V : Set PlaneCoord} (hW' : IsOpen W')
    (hσ : ∀ r : ℕ, ContDiffOn ℝ r σ W') (hm : MapsTo f W W') (hσf : ∀ y ∈ W, σ (f y) = y)
    (hfσ : ∀ z ∈ W', f (σ z) = z) (hV : IsOpen V) (hVW : V ⊆ W) : HasSmoothChartInverse V f := by
  have e : f '' V = W' ∩ σ ⁻¹' V := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨hm (hVW hy), ?_⟩
      rw [mem_preimage, hσf y (hVW hy)]
      exact hy
    · rintro ⟨hz, hzV⟩
      exact ⟨σ z, hzV, hfσ z hz⟩
  refine ⟨?_, σ, fun r => ?_, fun y hy => hσf y (hVW hy)⟩
  · rw [e]
    exact (hσ 0).continuousOn.isOpen_inter_preimage hW' hV
  · rw [e]
    exact (hσ r).mono inter_subset_left

theorem inv_comp {Φ₁ Φ₂ : PlaneCoord → PlaneCoord} {V V₂ : Set PlaneCoord}
    (h₁ : HasSmoothChartInverse V Φ₁) (h₂ : HasSmoothChartInverse V₂ Φ₂) (hm : MapsTo Φ₁ V V₂) :
    HasSmoothChartInverse V (Φ₂ ∘ Φ₁) := by
  obtain ⟨ho1, Ψ₁, hΨ₁, hl1⟩ := h₁
  obtain ⟨ho2, Ψ₂, hΨ₂, hl2⟩ := h₂
  have e : (Φ₂ ∘ Φ₁) '' V = Φ₂ '' V₂ ∩ Ψ₂ ⁻¹' (Φ₁ '' V) := by
    rw [image_comp]
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hyV : y ∈ V₂ := by
        obtain ⟨x, hx, rfl⟩ := hy
        exact hm hx
      refine ⟨mem_image_of_mem _ hyV, ?_⟩
      rw [mem_preimage, hl2 hyV]
      exact hy
    · rintro ⟨⟨y, hy, rfl⟩, hz⟩
      rw [mem_preimage, hl2 hy] at hz
      exact mem_image_of_mem _ hz
  refine ⟨?_, Ψ₁ ∘ Ψ₂, fun r => ?_, fun y hy => ?_⟩
  · rw [e]
    exact (hΨ₂ 0).continuousOn.isOpen_inter_preimage ho2 ho1
  · rw [e]
    exact (hΨ₁ r).comp ((hΨ₂ r).mono inter_subset_left) fun z hz => hz.2
  · show Ψ₁ (Ψ₂ (Φ₂ (Φ₁ y))) = y
    rw [hl2 (hm hy), hl1 hy]

theorem ae_comp {U W V' : Set PlaneCoord} {Φ : PlaneCoord → PlaneCoord} (hU : IsOpen U)
    (hΦ : ∀ r : ℕ, ContDiffOn ℝ r Φ U) (hinv : HasSmoothChartInverse U Φ) (hW : IsOpen W)
    (hWU : IsChartRelCompact W U) (hV' : IsOpen V') (hm : MapsTo Φ (closure W) V')
    {p : PlaneCoord → Prop} (h : ∀ᵐ x ∂volume.restrict V', p x) :
    ∀ᵐ y ∂volume.restrict W, p (Φ y) := by
  obtain ⟨M, -, hle⟩ := map_restrict_le U hU Φ hΦ hinv W hW hWU V' hV' hm
  refine ae_of_ae_map (((hΦ 0).continuousOn.mono (subset_closure.trans hWU.2)).aemeasurable
    hW.measurableSet) (h.filter_mono ?_)
  exact ((Measure.absolutelyContinuous_of_le hle).trans Measure.smul_absolutelyContinuous).ae_le

/-! ### Smoothness of matrix families -/

theorem contDiffOn_matrix_mul {A B : PlaneCoord → Matrix ι ι ℝ} {V : Set PlaneCoord} {r : ℕ}
    (hA : ContDiffOn ℝ r (fun y i j => A y i j) V)
    (hB : ContDiffOn ℝ r (fun y i j => B y i j) V) :
    ContDiffOn ℝ r (fun y i j => (A y * B y) i j) V := by
  refine contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun j => ?_
  simp only [Matrix.mul_apply]
  exact ContDiffOn.sum fun l _ =>
    (contDiffOn_pi.1 (contDiffOn_pi.1 hA i) l).mul (contDiffOn_pi.1 (contDiffOn_pi.1 hB l) j)

theorem contDiffOn_det [DecidableEq ι] {B : PlaneCoord → Matrix ι ι ℝ} {V : Set PlaneCoord}
    {r : ℕ} (hB : ∀ i j, ContDiffOn ℝ r (fun y => B y i j) V) :
    ContDiffOn ℝ r (fun y => (B y).det) V := by
  simp only [Matrix.det_apply']
  exact ContDiffOn.sum fun σ _ =>
    contDiffOn_const.mul (contDiffOn_prod fun i _ => hB _ _)

theorem contDiffOn_matrix_inv [DecidableEq ι] {A : PlaneCoord → Matrix ι ι ℝ}
    {V : Set PlaneCoord} {r : ℕ} (hA : ContDiffOn ℝ r (fun y i j => A y i j) V)
    (hu : ∀ y ∈ V, IsUnit (A y)) : ContDiffOn ℝ r (fun y i j => (A y)⁻¹ i j) V := by
  have hA' : ∀ i j, ContDiffOn ℝ r (fun y => A y i j) V := fun i j =>
    contDiffOn_pi.1 (contDiffOn_pi.1 hA i) j
  have hd0 : ∀ y ∈ V, (A y).det ≠ 0 := fun y hy =>
    ((Matrix.isUnit_iff_isUnit_det _).1 (hu y hy)).ne_zero
  refine contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun j => ?_
  have e : ∀ y ∈ V, (A y)⁻¹ i j = (A y).det⁻¹ * ((A y).updateRow j (Pi.single i 1)).det := by
    intro y _
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul,
      Matrix.adjugate_apply]
  refine ContDiffOn.congr (((contDiffOn_det hA').inv hd0).mul (contDiffOn_det fun a b => ?_)) e
  simp only [Matrix.updateRow_apply]
  by_cases h : a = j
  · simp only [h, if_true]
    exact contDiffOn_const
  · simp only [h, if_false]
    exact hA' a b

/-! ### Ends -/

/-- The sign of the longitudinal direction of an end. -/
def sig : EndDirection → ℝ
  | .positive => 1
  | .negative => -1

theorem sig_cases (d : EndDirection) : sig d = 1 ∨ sig d = -1 := by cases d <;> simp [sig]

theorem dist_sig (d : EndDirection) (N : ℝ) (y : PlaneCoord) :
    (d.region N).distance y = sig d * (y 1 - N) := by
  cases d <;> simp [sig, EndDirection.region, CylinderRegion.distance]

theorem strip_sig (d : EndDirection) (N : ℝ) :
    (d.region N).strip = {y | 0 < sig d * (y 1 - N)} := by
  ext y
  cases d <;> simp [sig, EndDirection.region, CylinderRegion.strip]

/-- The period window of length `M + 1` at the start of an end. -/
abbrev endWindow {Surf A : Type} {S : ChartSystem Surf A} [DecidableEq ι]
    (e : CylindricalEnd ι S) (M : ℕ) : Set PlaneCoord :=
  window (sig e.direction) e.start M

/-- A period window of an end meets at most three fundamental domains. -/
theorem window_lintegral_le (dir : EndDirection) (N : ℝ) (M : ℕ) (h : PlaneCoord → ℝ≥0∞) :
    ∫⁻ y in window (sig dir) N M, h (redPeriod y) ≤
      3 * ∫⁻ y in (dir.region N).period, h y := by
  have h0 : Continuous fun y : PlaneCoord => y 0 :=
    (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
  set I := Finset.Icc (-1 : ℤ) 1 with hI
  set A : I → Set PlaneCoord := fun n => window (sig dir) N M ∩ {y | ⌊y 0⌋ = (n : ℤ)} with hA
  have hAm : ∀ n, MeasurableSet (A n) := fun n =>
    (isOpen_window _ _ _).measurableSet.inter
      ((Int.measurable_floor.comp h0.measurable) (measurableSet_singleton (n : ℤ)))
  have hcov : window (sig dir) N M ⊆ ⋃ n, A n := by
    intro y hy
    have h1 : (-1 : ℤ) ≤ ⌊y 0⌋ := Int.le_floor.2 (by exact_mod_cast hy.1.1.le)
    have h2 : ⌊y 0⌋ ≤ 1 := by
      have : ⌊y 0⌋ < 2 := Int.floor_lt.2 (by exact_mod_cast hy.1.2)
      omega
    exact mem_iUnion.2 ⟨⟨⌊y 0⌋, Finset.mem_Icc.2 ⟨h1, h2⟩⟩, hy, rfl⟩
  have hn : ∀ n, ∫⁻ y in A n, h (redPeriod y) ≤ ∫⁻ y in (dir.region N).period, h y := by
    intro n
    set c : PlaneCoord := (-((n : ℤ) : ℝ)) • planeDir 0 with hc
    have e : ∀ y ∈ A n, redPeriod y = y + c := by
      intro y hy
      have hy2 : ⌊y 0⌋ = (n : ℤ) := hy.2
      rw [ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.redPeriod_eq_add, hc, hy2]
    have hsub : A n ⊆ (fun y => y + c) ⁻¹' (dir.region N).period := fun y hy => by
      show y + c ∈ (dir.region N).period
      rw [← e y hy]
      refine ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.redPeriod_mem_period ?_
      rw [strip_sig]
      exact hy.1.2.1
    calc ∫⁻ y in A n, h (redPeriod y) = ∫⁻ y in A n, h (y + c) :=
          setLIntegral_congr_fun (hAm n)
            (Eventually.of_forall fun y hy => by rw [e y hy])
      _ ≤ ∫⁻ y in (fun y => y + c) ⁻¹' (dir.region N).period, h (y + c) := lintegral_mono_set hsub
      _ = ∫⁻ y in (dir.region N).period, h y :=
          (measurePreserving_add_right volume c).setLIntegral_comp_preimage_emb
            (MeasurableEquiv.addRight c).measurableEmbedding h _
  calc ∫⁻ y in window (sig dir) N M, h (redPeriod y) ≤ ∫⁻ y in ⋃ n, A n, h (redPeriod y) :=
        lintegral_mono_set hcov
    _ ≤ ∫⁻ y, h (redPeriod y) ∂Measure.sum (fun n => volume.restrict (A n)) :=
        lintegral_mono' Measure.restrict_iUnion_le le_rfl
    _ = ∑' n, ∫⁻ y in A n, h (redPeriod y) := lintegral_sum_measure _ _
    _ = ∑ n, ∫⁻ y in A n, h (redPeriod y) := tsum_fintype _
    _ ≤ ∑ _n : I, ∫⁻ y in (dir.region N).period, h y := Finset.sum_le_sum fun n _ => hn n
    _ = 3 * ∫⁻ y in (dir.region N).period, h y := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, hI]
        rfl

section Data

variable [DecidableEq ι] {D : CylindricalEllipticData ι} {k : ℕ} {δb δm : ℝ}
  (hD : D.Admissible k δb δm) {s : ℕ → SectionFamily D.A ι}
  {f : ℕ → D.E → PlaneCoord → ι → ℝ} {C : ℝ}
  (hs : ∀ n, D.IsPuncturedSobolevSection D.src k 2 (s n))
  (hf : ∀ n e, IsEndSobolevVec (D.endData e).region k (f n e))
  (hcomp : ∀ n e, ∀ᵐ y ∂(volume.restrict (D.endData e).collar),
    s n (D.endData e).chartIdx ((D.endData e).change y) =
      ((D.endData e).srcFrame y).mulVec (f n e y))
  (hsb : ∀ n, D.puncturedSobolevNorm k 2 (s n) ≤ C)
  (hfb : ∀ n e, endSobolevNormVec (D.endData e).region k (f n e) ≤ C)

include hsb in
theorem core_le (n : ℕ) (a : D.A) :
    chartSobolevNormVec (D.puncturedCore a) k 2 (s n a) ≤ C :=
  le_trans (Finset.single_le_sum
    (f := fun a => chartSobolevNormVec (D.puncturedCore a) k 2 (s n a))
    (fun _ _ => cnorm_nonneg _ _ _) (Finset.mem_univ a)) (hsb n)

include hf hfb in
theorem end_le_of (hk : 1 ≤ k) (e : D.E) {V : Set PlaneCoord} (hVo : IsOpen V)
    (hVsub : V ⊆ (D.endData e).region.strip) (M : ℕ)
    (hM : ∀ h : PlaneCoord → ℝ≥0∞, ∫⁻ y in V, h (redPeriod y) ≤
      M * ∫⁻ y in (D.endData e).region.period, h y) :
    ∃ B : ℝ, ∀ n, IsChartSobolevVec V k 2 (f n e) ∧ chartSobolevNormVec V k 2 (f n e) ≤ B := by
  set R : ℝ≥0∞ := (M : ℝ≥0∞) ^ (1 / 2 : ℝ) with hR
  have hRt : R ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.natCast_ne_top M)
  refine ⟨∑ _i : ι, ∑ _ab ∈ chartMultiIndices k, R.toReal * C, fun n => ?_⟩
  have key : ∀ i : ι, IsChartSobolev V k 2 (fun y => f n e y i) ∧
      chartSobolevNorm V k 2 (fun y => f n e y i) ≤
        ∑ _ab ∈ chartMultiIndices k, R.toReal * C := by
    intro i
    obtain ⟨hper, G, hG⟩ := hf n e i
    have hSo : IsOpen (D.endData e).region.strip := (D.endData e).region.isOpen_strip
    have hw : IsWordJet (D.endData e).region.strip k (fun y => f n e y i) G :=
      fun ab hab => (hG ab hab).1
    have hb : ∀ ab ∈ chartMultiIndices k, Memℒp (G ab) 2 (volume.restrict V) ∧
        (eLpNorm (G ab) 2 (volume.restrict V)).toReal ≤ R.toReal * C := by
      intro ab hab
      have hm := jet_aesm hSo hw hk hab
      have hmP := endJet_memLp (dir := (D.endData e).direction) (N := (D.endData e).start) hk hG hab
      have hGper : ∀ᵐ y ∂volume.restrict (D.endData e).region.strip,
          G ab (redPeriod y) = G ab y := by
        refine ae_eq_redPeriod (dir := (D.endData e).direction) (N := (D.endData e).start)
          (f := G ab) ?_
        refine IsWordJet.periodic hSo hw (planeDir 0) (fun x => ?_) hper hab
        have h := ImplicitAtlas.Impl.Full.EL.PuncturedTargetRegression.strip_add_dir_zero
          (D.endData e).region x 1
        rwa [one_smul] at h
      have h1 : ∫⁻ y in V, (‖G ab y‖₊ : ℝ≥0∞) ^ (2 : ℝ) ≤
          M * ∫⁻ y in (D.endData e).region.period, (‖G ab y‖₊ : ℝ≥0∞) ^ (2 : ℝ) := by
        have e1 : ∫⁻ y in V, (‖G ab y‖₊ : ℝ≥0∞) ^ (2 : ℝ) =
            ∫⁻ y in V, (‖G ab (redPeriod y)‖₊ : ℝ≥0∞) ^ (2 : ℝ) := by
          refine lintegral_congr_ae ?_
          filter_upwards [ae_restrict_of_ae_restrict_of_subset hVsub hGper] with y hy
          rw [hy]
        rw [e1]
        exact hM fun y => (‖G ab y‖₊ : ℝ≥0∞) ^ (2 : ℝ)
      have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
      have e3 := lintegral_nnnorm_rpow_eq (volume.restrict V) exponent_two (G ab)
      have e4 := lintegral_nnnorm_rpow_eq (volume.restrict (D.endData e).region.period)
        exponent_two (G ab)
      rw [h2] at e3 e4
      rw [e3, e4] at h1
      have h3 : eLpNorm (G ab) 2 (volume.restrict V) ≤
          R * eLpNorm (G ab) 2 (volume.restrict (D.endData e).region.period) := by
        have h := ENNReal.rpow_le_rpow h1 (by norm_num : (0:ℝ) ≤ 1 / 2)
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1 / 2), ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul] at h
        norm_num at h
        simpa [hR] using h
      have htop : R * eLpNorm (G ab) 2 (volume.restrict (D.endData e).region.period) ≠ ⊤ :=
        ENNReal.mul_ne_top hRt hmP.eLpNorm_ne_top
      refine ⟨⟨hm.mono_measure (Measure.restrict_mono hVsub le_rfl),
        lt_of_le_of_lt h3 htop.lt_top⟩, ?_⟩
      refine (ENNReal.toReal_mono htop h3).trans ?_
      rw [ENNReal.toReal_mul]
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      have h4 := (endNorm_jet (dir := (D.endData e).direction) (N := (D.endData e).start) hG
        fun ab hab => (endJet_memLp hk hG hab).1).1 ab hab
      refine h4.trans (le_trans ?_ (hfb n e))
      exact Finset.single_le_sum (f := fun i => endSobolevNorm (D.endData e).region k
        fun y => f n e y i) (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ i)
    have hJ : HasChartWeakJet V k 2 (fun y => f n e y i) G := fun ab hab =>
      ⟨word_restrict hSo hVo hVsub _ _ _ (hw ab hab), (hb ab hab).1⟩
    exact ⟨⟨G, hJ⟩, (cnorm_le_sum hVo hJ).trans
      (Finset.sum_le_sum fun ab hab => (hb ab hab).2)⟩
  exact ⟨fun i => (key i).1, Finset.sum_le_sum fun i _ => (key i).2⟩

include hf hfb in
theorem end_le (hk : 1 ≤ k) (e : D.E) {V : Set PlaneCoord} (hVo : IsOpen V)
    (hVc : IsCompact (closure V)) (hVs : closure V ⊆ (D.endData e).region.strip) :
    ∃ B : ℝ, ∀ n, IsChartSobolevVec V k 2 (f n e) ∧ chartSobolevNormVec V k 2 (f n e) ≤ B := by
  obtain ⟨M, hM⟩ := exists_setLIntegral_le (dir := (D.endData e).direction)
    (N := (D.endData e).start) hVc hVs
  exact end_le_of hf hfb hk e hVo (subset_closure.trans hVs) M fun h =>
    (lintegral_mono_set subset_closure).trans (hM h)

include hf hfb in
theorem end_le_window (hk : 1 ≤ k) (e : D.E) (M : ℕ) :
    ∃ B : ℝ, ∀ n, IsChartSobolevVec (endWindow (D.endData e) M) k 2 (f n e) ∧
      chartSobolevNormVec (endWindow (D.endData e) M) k 2 (f n e) ≤ B := by
  refine end_le_of hf hfb hk e (isOpen_window _ _ _) (fun y hy => ?_) 3 fun h => ?_
  · show y ∈ ((D.endData e).direction.region (D.endData e).start).strip
    rw [strip_sig]
    exact hy.2.1
  · exact_mod_cast window_lintegral_le _ _ M h

include hD hs hf hcomp hsb hfb in
theorem core_source (a : D.A) (z : PlaneCoord) (hz : z ∈ closure (D.puncturedCore a)) :
    LocalSource k (D.puncturedCore a) (fun n => s n a) z := by
  have hk : 1 ≤ k := le_trans (by norm_num) hD.order
  have zt : z ∈ (D.S.chart a).target :=
    (D.S.relCompact_core a).2 (closure_mono (fun y hy => hy.1) hz)
  have hTo : IsOpen (D.puncturedCore a) := hD.isOpen_puncturedCore a
  by_cases hx : (D.S.chart a).symm z ∈ D.excisedSurf
  swap
  · obtain ⟨b, hxb, hcore⟩ := D.puncturedCore_cover (x := (D.S.chart a).symm z) hx
    set Ω : Set PlaneCoord := D.S.overlap a b ∩ D.S.change a b ⁻¹' D.puncturedCore b with hΩ
    have hΩo : IsOpen Ω := (hD.smoothAtlas 0 a b).continuousOn.isOpen_inter_preimage
      (hD.openOverlaps a b) (hD.isOpen_puncturedCore b)
    have hzΩ : z ∈ Ω := by
      refine ⟨?_, hcore⟩
      unfold ChartSystem.overlap
      rw [PartialEquiv.trans_source]
      exact ⟨zt, hxb⟩
    refine ⟨D.puncturedCore b, fun n => s n b, C, Ω, D.S.change a b,
      fun y => D.src.trans b a ((D.S.chart a).symm y), hD.isOpen_puncturedCore b,
      fun n => (hs n).2 b, fun n => core_le hsb n b, hΩo, hzΩ,
      fun r => (hD.smoothAtlas r a b).mono inter_subset_left,
      chart_inverse D.S hD.openOverlaps hD.smoothAtlas a b hΩo inter_subset_left,
      fun y hy => hy.2, fun r => ?_, fun n => ?_⟩
    · refine ((hD.smoothSrc r b a).comp ((hD.smoothAtlas r a b).mono
        (inter_subset_left : Ω ⊆ D.S.overlap a b))
        fun y hy => (change_mem D.S a b hy.1).1).congr fun y hy => ?_
      have hy1 := hy.1
      unfold ChartSystem.overlap at hy1
      rw [PartialEquiv.trans_source] at hy1
      have e : (D.S.chart b).symm (D.S.change a b y) = (D.S.chart a).symm y :=
        (D.S.chart b).left_inv hy1.2
      funext i j
      show _ = D.src.trans b a ((D.S.chart b).symm (D.S.change a b y)) i j
      rw [e]
    · have hsub : Ω ∩ D.puncturedCore a ⊆ D.puncturedOverlap a b := fun y hy =>
        ⟨hy.1.1, hy.2.2⟩
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub ((hs n).1 a b),
        ae_restrict_mem (hΩo.inter hTo).measurableSet] with y h1 hy
      have hy1 := hy.1.1
      unfold ChartSystem.overlap at hy1
      rw [PartialEquiv.trans_source] at hy1
      have hsa : (D.S.chart a).symm y ∈ (D.S.chart a).source := (D.S.chart a).map_target hy1.1
      change s n a y = D.src.trans b a ((D.S.chart a).symm y) *ᵥ
        s n b (D.S.chart b ((D.S.chart a).symm y))
      rw [h1, mulVec_mulVec, D.src.trans_comp a b a _ hsa hy1.2 hsa, D.src.trans_self a _ hsa,
        one_mulVec]
  · obtain ⟨e, z', hz', hzx⟩ := mem_iUnion.1 hx
    set E := D.endData e with hE
    set ch := E.chartIdx with hch
    have hz't : z' ∈ (D.S.chart ch).target := E.excised_sub hz'
    have hxch : (D.S.chart a).symm z ∈ (D.S.chart ch).source :=
      hzx ▸ (D.S.chart ch).map_target hz't
    have hov : ∀ y, y ∈ D.S.overlap a ch ↔
        y ∈ (D.S.chart a).target ∧ (D.S.chart a).symm y ∈ (D.S.chart ch).source := by
      intro y
      unfold ChartSystem.overlap
      rw [PartialEquiv.trans_source]
      rfl
    have hzov : z ∈ D.S.overlap a ch := (hov z).2 ⟨zt, hxch⟩
    have hzz' : D.S.change a ch z = z' := by
      show D.S.chart ch ((D.S.chart a).symm z) = z'
      rw [← hzx, (D.S.chart ch).right_inv hz't]
    have hint : z' ∉ interior E.excised := by
      intro hi
      have hNo : IsOpen (D.S.overlap a ch ∩ D.S.change a ch ⁻¹' interior E.excised) :=
        (hD.smoothAtlas 0 a ch).continuousOn.isOpen_inter_preimage (hD.openOverlaps a ch)
          isOpen_interior
      obtain ⟨y, hyN, hyT⟩ := mem_closure_iff.1 hz _ hNo ⟨hzov, by rw [mem_preimage, hzz']; exact hi⟩
      refine hyT.2 (mem_iUnion.2 ⟨e, ⟨D.S.change a ch y, interior_subset hyN.2, ?_⟩⟩)
      exact (D.S.chart ch).left_inv ((hov y).1 hyN.1).2
    obtain ⟨w, ε, hw, hε, -, hrest⟩ := (hD.ends e).collar_gluing
    obtain ⟨hcol, -, hsm, hbij, -, hsf, -, -, -, -, -, hexc, hfr⟩ := hrest
    have hfr' : z' ∈ frontier E.excised := by
      rw [E.isCompact_excised.isClosed.frontier_eq]
      exact ⟨hz', hint⟩
    obtain ⟨y0, hy0l, hy0⟩ := hfr hfr'
    have hy0d : E.region.distance y0 = w := hy0l
    set X := E.region.extCollarStrip w ε with hX
    have hXo : IsOpen X := E.region.isOpen_extCollarStrip w ε
    have hy0X : y0 ∈ X := ⟨by rw [hy0d]; linarith, by rw [hy0d]; linarith⟩
    obtain ⟨W, W', σ, hWo, hW'o, hy0W, hWX, hσ, hmW, hmσ, hσf, hfσ⟩ :=
      local_inverse hXo hsm hbij hy0X
    have hstrip : ∀ y, y ∈ E.region.strip ↔ 0 < E.region.distance y := by
      intro y
      show y ∈ (E.direction.region E.start).strip ↔ 0 < (E.direction.region E.start).distance y
      rw [strip_sig, dist_sig]
      rfl
    obtain ⟨r, hr, hrs⟩ := nhds_basis_closedBall.mem_iff.1
      (E.region.isOpen_strip.mem_nhds ((hstrip y0).2 (by rw [hy0d]; exact hw)))
    set V0 : Set PlaneCoord := W ∩ {y | w / 2 < E.region.distance y} ∩ ball y0 r with hV0
    have hV0o : IsOpen V0 := (hWo.inter (isOpen_lt continuous_const
      E.region.continuous_distance)).inter isOpen_ball
    set O : Set PlaneCoord := W' ∩ σ ⁻¹' V0 with hO
    have hOo : IsOpen O := (hσ 0).continuousOn.isOpen_inter_preimage hW'o hV0o
    set Ω : Set PlaneCoord := D.S.overlap a ch ∩ D.S.change a ch ⁻¹' O with hΩ
    have hΩo : IsOpen Ω := (hD.smoothAtlas 0 a ch).continuousOn.isOpen_inter_preimage
      (hD.openOverlaps a ch) hOo
    have hzΩ : z ∈ Ω := by
      refine ⟨hzov, ?_⟩
      rw [mem_preimage, hzz', ← hy0]
      refine ⟨hmW hy0W, ?_⟩
      rw [mem_preimage, hσf y0 hy0W]
      refine ⟨⟨hy0W, ?_⟩, mem_ball_self hr⟩
      show w / 2 < E.region.distance y0
      rw [hy0d]
      linarith
    obtain ⟨ρ, hρ, hρs⟩ := nhds_basis_closedBall.mem_iff.1 (hΩo.mem_nhds hzΩ)
    set Φ : PlaneCoord → PlaneCoord := σ ∘ D.S.change a ch with hΦ
    have hΦm : MapsTo Φ Ω V0 := fun y hy => hy.2.2
    have hΦs : ∀ r : ℕ, ContDiffOn ℝ r Φ Ω := fun r =>
      (hσ r).comp ((hD.smoothAtlas r a ch).mono (inter_subset_left : Ω ⊆ D.S.overlap a ch))
        fun y hy => hy.2.1
    have hσinv : HasSmoothChartInverse O σ :=
      inv_of_pair (W := W') (W' := W) hWo (fun r => (hsm r).mono hWX) hmσ hfσ hσf hOo
        inter_subset_left
    have hΦi : ∀ V : Set PlaneCoord, IsOpen V → V ⊆ Ω → HasSmoothChartInverse V Φ := fun V hV hVΩ =>
      inv_comp (chart_inverse D.S hD.openOverlaps hD.smoothAtlas a ch hV
        (hVΩ.trans inter_subset_left)) hσinv fun y hy => (hVΩ hy).2
    have hUs : closure (ball y0 r) ⊆ E.region.strip := closure_ball_subset_closedBall.trans hrs
    obtain ⟨B, hB⟩ := end_le hf hfb hk e isOpen_ball
      ((isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
        closure_ball_subset_closedBall) hUs
    have hBΩ : ball z ρ ⊆ Ω := ball_subset_closedBall.trans hρs
    refine ⟨ball y0 r, fun n => f n e, B, ball z ρ, Φ,
      fun y => D.src.trans ch a ((D.S.chart a).symm y) * E.srcFrame (Φ y), isOpen_ball,
      fun n => (hB n).1, fun n => (hB n).2, isOpen_ball, mem_ball_self hρ,
      fun r => (hΦs r).mono hBΩ, hΦi _ isOpen_ball hBΩ, fun y hy => (hΦm (hBΩ hy)).2,
      fun m => ?_, fun n => ?_⟩
    · refine contDiffOn_matrix_mul ?_ ?_
      · refine ((hD.smoothSrc m ch a).comp ((hD.smoothAtlas m a ch).mono
          (hBΩ.trans inter_subset_left))
          fun y hy => (change_mem D.S a ch (hBΩ hy).1).1).congr fun y hy => ?_
        have e1 : (D.S.chart ch).symm (D.S.change a ch y) = (D.S.chart a).symm y :=
          (D.S.chart ch).left_inv ((hov y).1 (hBΩ hy).1).2
        funext i j
        show _ = D.src.trans ch a ((D.S.chart ch).symm (D.S.change a ch y)) i j
        rw [e1]
      · exact (hsf m).comp ((hΦs m).mono hBΩ) fun y hy => hWX (hΦm (hBΩ hy)).1.1
    · have hTW : IsOpen (ball z ρ ∩ D.puncturedCore a) := isOpen_ball.inter hTo
      have hcl : closure (ball z ρ ∩ D.puncturedCore a) ⊆ closedBall z ρ :=
        (closure_mono inter_subset_left).trans closure_ball_subset_closedBall
      have hβ0 : ∀ᵐ x ∂volume.restrict V0, x ∈ E.collar →
          s n ch (E.change x) = E.srcFrame x *ᵥ f n e x :=
        ae_restrict_of_ae ((ae_restrict_iff' E.isOpen_collar.measurableSet).1 (hcomp n e))
      have hβ := ae_comp (U := Ω) (W := ball z ρ ∩ D.puncturedCore a) (V' := V0) (Φ := Φ) hΩo hΦs
        (hΦi Ω hΩo Subset.rfl) hTW ⟨(isCompact_closedBall _ _).of_isClosed_subset
          isClosed_closure hcl, hcl.trans hρs⟩ hV0o (fun y hy => hΦm (hρs (hcl hy))) hβ0
      have hsub : ball z ρ ∩ D.puncturedCore a ⊆ D.puncturedOverlap a ch := fun y hy =>
        ⟨(hBΩ hy.1).1, hy.2.2⟩
      filter_upwards [hβ, ae_restrict_of_ae_restrict_of_subset hsub ((hs n).1 a ch),
        ae_restrict_mem hTW.measurableSet] with y h1 h2 hy
      have hyΩ := hBΩ hy.1
      have hyov := (hov y).1 hyΩ.1
      have hΦy := hΦm hyΩ
      have hch : E.change (Φ y) = D.S.change a ch y := hfσ _ hyΩ.2.1
      have hsa : (D.S.chart a).symm y ∈ (D.S.chart a).source :=
        (D.S.chart a).map_target hyov.1
      have hnex : E.change (Φ y) ∉ E.excised := by
        intro h
        rw [hch] at h
        exact hy.2.2 (mem_iUnion.2 ⟨e, ⟨_, h, (D.S.chart ch).left_inv hyov.2⟩⟩)
      have hdlt : E.region.distance (Φ y) < w := by
        have h := hexc (Φ y) (hWX hΦy.1.1)
        exact lt_of_not_le fun hle => hnex (h.2 hle)
      have hΦcol : Φ y ∈ E.collar := by
        rw [hcol]
        exact ⟨lt_trans (half_pos hw) hΦy.1.2, hdlt⟩
      have h3 := h1 hΦcol
      rw [hch] at h3
      change s n a y = (D.src.trans ch a ((D.S.chart a).symm y) * E.srcFrame (Φ y)) *ᵥ f n e (Φ y)
      rw [← mulVec_mulVec, ← h3]
      change s n a y = D.src.trans ch a ((D.S.chart a).symm y) *ᵥ
        s n ch (D.S.chart ch ((D.S.chart a).symm y))
      rw [h2, mulVec_mulVec, D.src.trans_comp a ch a _ hsa hyov.2 hsa, D.src.trans_self a _ hsa,
        one_mulVec]

include hD in
theorem filled_nhds (e : D.E) {z : PlaneCoord} (hz : z ∈ (D.endData e).excised) :
    (D.endData e).filledDisc ∈ 𝓝 z := by
  set E := D.endData e with hE
  by_cases hi : z ∈ interior E.excised
  · exact mem_of_superset (isOpen_interior.mem_nhds hi)
      (interior_subset.trans fun y hy => Or.inl hy)
  obtain ⟨w, ε, hw, hε, -, hrest⟩ := (hD.ends e).collar_gluing
  obtain ⟨hcol, -, hsm, hbij, -, -, -, -, -, -, -, hexc, hfr⟩ := hrest
  have hfr' : z ∈ frontier E.excised := by
    rw [E.isCompact_excised.isClosed.frontier_eq]
    exact ⟨hz, hi⟩
  obtain ⟨y0, hy0l, hy0⟩ := hfr hfr'
  have hy0d : E.region.distance y0 = w := hy0l
  have hy0X : y0 ∈ E.region.extCollarStrip w ε :=
    ⟨by rw [hy0d]; linarith, by rw [hy0d]; linarith⟩
  obtain ⟨W, W', σ, hWo, hW'o, hy0W, hWX, hσ, hmW, hmσ, hσf, hfσ⟩ :=
    local_inverse (E.region.isOpen_extCollarStrip w ε) hsm hbij hy0X
  set V1 : Set PlaneCoord := W ∩ {y | 0 < E.region.distance y} with hV1
  have hV1o : IsOpen V1 := hWo.inter (isOpen_lt continuous_const E.region.continuous_distance)
  have hOo : IsOpen (W' ∩ σ ⁻¹' V1) := (hσ 0).continuousOn.isOpen_inter_preimage hW'o hV1o
  have hzO : z ∈ W' ∩ σ ⁻¹' V1 := by
    rw [← hy0]
    refine ⟨hmW hy0W, ?_⟩
    rw [mem_preimage, hσf y0 hy0W]
    refine ⟨hy0W, ?_⟩
    show 0 < E.region.distance y0
    rw [hy0d]
    exact hw
  refine mem_of_superset (hOo.mem_nhds hzO) fun x hx => ?_
  have hy := hx.2
  have e1 : E.change (σ x) = x := hfσ x hx.1
  by_cases hd : w ≤ E.region.distance (σ x)
  · exact Or.inl (e1 ▸ (hexc _ (hWX hy.1)).2 hd)
  · refine Or.inr ⟨σ x, ?_, e1⟩
    rw [hcol]
    exact ⟨hy.2, lt_of_not_le hd⟩

include hD hs hf hcomp hsb hfb in
theorem end_source (e : D.E) (M : ℕ) (z : PlaneCoord)
    (hz : z ∈ closure (endWindow (D.endData e) M)) :
    LocalSource k (endWindow (D.endData e) M) (fun n => f n e) z := by
  have hk : 1 ≤ k := le_trans (by norm_num) hD.order
  set E := D.endData e with hE
  have hdist : ∀ y, E.region.distance y = sig E.direction * (y 1 - E.start) := fun y =>
    dist_sig _ _ y
  have hstrip : ∀ y, y ∈ E.region.strip ↔ 0 < E.region.distance y := by
    intro y
    show y ∈ (E.direction.region E.start).strip ↔ 0 < (E.direction.region E.start).distance y
    rw [strip_sig, dist_sig]
    rfl
  have hTo : IsOpen (endWindow E M) := isOpen_window _ _ _
  have hTd : ∀ y ∈ endWindow E M, 0 < E.region.distance y := fun y hy => by
    rw [hdist]
    exact hy.2.1
  have hz0 : 0 ≤ E.region.distance z :=
    closure_minimal (t := {y | 0 ≤ E.region.distance y}) (fun y hy => (hTd y hy).le)
      (isClosed_le continuous_const E.region.continuous_distance) hz
  obtain ⟨w, ε, hw, hε, -, hrest⟩ := (hD.ends e).collar_gluing
  obtain ⟨hcol, htgt, hsm, hbij, -, hsf, -, hus, -, -, -, hexc, -⟩ := hrest
  by_cases hzw : w / 2 < E.region.distance z
  · obtain ⟨r, hr, hrs⟩ := nhds_basis_closedBall.mem_iff.1
      (E.region.isOpen_strip.mem_nhds ((hstrip z).2 (lt_trans (half_pos hw) hzw)))
    obtain ⟨B, hB⟩ := end_le hf hfb hk e isOpen_ball
      ((isCompact_closedBall z r).of_isClosed_subset isClosed_closure
        closure_ball_subset_closedBall) (closure_ball_subset_closedBall.trans hrs)
    refine ⟨ball z r, fun n => f n e, B, ball z r, id, fun _ => 1, isOpen_ball,
      fun n => (hB n).1, fun n => (hB n).2, isOpen_ball, mem_ball_self hr,
      fun _ => contDiffOn_id, hasSmoothChartInverse_id _ isOpen_ball, fun _ hy => hy,
      fun _ => contDiffOn_const, fun n => Eventually.of_forall fun y => ?_⟩
    simp
  set X := E.region.extCollarStrip w ε with hX
  have hXo : IsOpen X := E.region.isOpen_extCollarStrip w ε
  have hzX : z ∈ X := ⟨by linarith, by linarith [not_lt.1 hzw]⟩
  obtain ⟨W, W', σ, hWo, hW'o, hzW, hWX, hσ, hmW, hmσ, hσf, hfσ⟩ :=
    local_inverse hXo hsm hbij hzX
  set ch := E.chartIdx with hch
  have hzt : E.change z ∈ (D.S.chart ch).target := htgt z hzX
  set x := (D.S.chart ch).symm (E.change z) with hx
  have hxch : x ∈ (D.S.chart ch).source := (D.S.chart ch).map_target hzt
  have hxex : x ∉ D.excisedSurf := by
    intro h
    obtain ⟨e', z'', hz'', hzx⟩ := mem_iUnion.1 h
    by_cases hee : e' = e
    · subst hee
      have e1 : z'' = E.change z := by
        have h' := congrArg (D.S.chart ch) hzx
        rwa [(D.S.chart ch).right_inv (E.excised_sub hz''), hx,
          (D.S.chart ch).right_inv hzt] at h'
      have h1 := (hexc z hzX).1 (e1 ▸ hz'')
      have h2 := not_lt.1 hzw
      linarith
    · set E' := D.endData e' with hE'
      set ch' := E'.chartIdx with hch'
      have hz''t : z'' ∈ (D.S.chart ch').target := E'.excised_sub hz''
      have hxch' : x ∈ (D.S.chart ch').source := hzx ▸ (D.S.chart ch').map_target hz''t
      have hov : ∀ y, y ∈ D.S.overlap ch ch' ↔
          y ∈ (D.S.chart ch).target ∧ (D.S.chart ch).symm y ∈ (D.S.chart ch').source := by
        intro y
        unfold ChartSystem.overlap
        rw [PartialEquiv.trans_source]
        rfl
      have hfil : z'' ∈ interior E'.filledDisc :=
        mem_interior_iff_mem_nhds.2 (filled_nhds hD e' hz'')
      set N := D.S.overlap ch ch' ∩ D.S.change ch ch' ⁻¹' interior E'.filledDisc with hN
      have hNo : IsOpen N := (hD.smoothAtlas 0 ch ch').continuousOn.isOpen_inter_preimage
        (hD.openOverlaps ch ch') isOpen_interior
      have hzN : E.change z ∈ N := by
        refine ⟨(hov _).2 ⟨hzt, hxch'⟩, ?_⟩
        have e1 : D.S.change ch ch' (E.change z) = z'' := by
          show D.S.chart ch' x = z''
          rw [← hzx, (D.S.chart ch').right_inv hz''t]
        rw [mem_preimage, e1]
        exact hfil
      have hNz : IsOpen (W ∩ E.change ⁻¹' N ∩ {y | E.region.distance y < w}) :=
        ((((hsm 0).continuousOn.mono hWX)).isOpen_inter_preimage hWo hNo).inter
          (isOpen_lt E.region.continuous_distance continuous_const)
      obtain ⟨y, ⟨⟨hyW, hyN⟩, hyw⟩, hyT⟩ := mem_closure_iff.1 hz _ hNz
        ⟨⟨hzW, hzN⟩, show E.region.distance z < w by linarith [not_lt.1 hzw]⟩
      have hycol : y ∈ E.collar := by
        rw [hcol]
        exact ⟨hTd y hyT, hyw⟩
      have h1 : (D.S.chart ch).symm (E.change y) ∈ E.filledDiscSurf :=
        ⟨_, Or.inr ⟨y, hycol, rfl⟩, rfl⟩
      have h2 : (D.S.chart ch).symm (E.change y) ∈ E'.filledDiscSurf :=
        ⟨D.S.change ch ch' (E.change y), interior_subset hyN.2,
          (D.S.chart ch').left_inv ((hov _).1 hyN.1).2⟩
      exact Set.disjoint_left.1 (hD.ends_disjoint (Ne.symm hee)) h1 h2
  obtain ⟨b, hxb, hcore⟩ := D.puncturedCore_cover (x := x) hxex
  have hov : ∀ y, y ∈ D.S.overlap ch b ↔
      y ∈ (D.S.chart ch).target ∧ (D.S.chart ch).symm y ∈ (D.S.chart b).source := by
    intro y
    unfold ChartSystem.overlap
    rw [PartialEquiv.trans_source]
    rfl
  set N := D.S.overlap ch b ∩ D.S.change ch b ⁻¹' D.puncturedCore b with hN
  have hNo : IsOpen N := (hD.smoothAtlas 0 ch b).continuousOn.isOpen_inter_preimage
    (hD.openOverlaps ch b) (hD.isOpen_puncturedCore b)
  have hzN : E.change z ∈ N := ⟨(hov _).2 ⟨hzt, hxb⟩, hcore⟩
  set Ω := W ∩ E.change ⁻¹' N ∩ {y | E.region.distance y < 3 * w / 4} with hΩ
  have hΩo : IsOpen Ω := ((((hsm 0).continuousOn.mono hWX)).isOpen_inter_preimage hWo hNo).inter
    (isOpen_lt E.region.continuous_distance continuous_const)
  have hzΩ : z ∈ Ω := ⟨⟨hzW, hzN⟩, show E.region.distance z < 3 * w / 4 by
    linarith [not_lt.1 hzw]⟩
  obtain ⟨ρ, hρ, hρs⟩ := nhds_basis_closedBall.mem_iff.1 (hΩo.mem_nhds hzΩ)
  set Φ : PlaneCoord → PlaneCoord := D.S.change ch b ∘ E.change with hΦ
  have hΦm : MapsTo Φ Ω (D.puncturedCore b) := fun y hy => hy.1.2.2
  have hcs : ∀ r : ℕ, ContDiffOn ℝ r E.change Ω := fun r =>
    (hsm r).mono fun y hy => hWX hy.1.1
  have hΦs : ∀ r : ℕ, ContDiffOn ℝ r Φ Ω := fun r =>
    ((hD.smoothAtlas r ch b).mono (inter_subset_left : N ⊆ D.S.overlap ch b)).comp (hcs r)
      fun y hy => hy.1.2
  have hci : ∀ V : Set PlaneCoord, IsOpen V → V ⊆ Ω → HasSmoothChartInverse V E.change :=
    fun V hV hVΩ => inv_of_pair hW'o hσ hmW hσf hfσ hV fun y hy => (hVΩ hy).1.1
  have hΦi : ∀ V : Set PlaneCoord, IsOpen V → V ⊆ Ω → HasSmoothChartInverse V Φ :=
    fun V hV hVΩ => inv_comp (hci V hV hVΩ)
      (chart_inverse D.S hD.openOverlaps hD.smoothAtlas ch b hNo inter_subset_left)
      fun y hy => (hVΩ hy).1.2
  have hBΩ : ball z ρ ⊆ Ω := ball_subset_closedBall.trans hρs
  have hΦov : ∀ y ∈ Ω, Φ y ∈ D.S.overlap b ch := fun y hy =>
    (change_mem D.S ch b hy.1.2.1).1
  refine ⟨D.puncturedCore b, fun n => s n b, C, ball z ρ, Φ,
    fun y => (E.srcFrame y)⁻¹ * D.src.trans b ch ((D.S.chart b).symm (Φ y)),
    hD.isOpen_puncturedCore b, fun n => (hs n).2 b, fun n => core_le hsb n b, isOpen_ball,
    mem_ball_self hρ, fun r => (hΦs r).mono hBΩ, hΦi _ isOpen_ball hBΩ,
    fun y hy => hΦm (hBΩ hy), fun m => ?_, fun n => ?_⟩
  · refine contDiffOn_matrix_mul (contDiffOn_matrix_inv ((hsf m).mono fun y hy =>
      hWX (hBΩ hy).1.1) fun y hy => hus y (hWX (hBΩ hy).1.1)) ?_
    exact (hD.smoothSrc m b ch).comp ((hΦs m).mono hBΩ) fun y hy => hΦov y (hBΩ hy)
  · have hTW : IsOpen (ball z ρ ∩ endWindow E M) := isOpen_ball.inter hTo
    have hcl : closure (ball z ρ ∩ endWindow E M) ⊆ closedBall z ρ :=
      (closure_mono inter_subset_left).trans closure_ball_subset_closedBall
    have hcolW : ∀ y ∈ ball z ρ ∩ endWindow E M, y ∈ E.collar := by
      intro y hy
      rw [hcol]
      have h2 : E.region.distance y < 3 * w / 4 := (hBΩ hy.1).2
      exact ⟨hTd y hy.2, by linarith⟩
    have hβ : ∀ᵐ y ∂volume.restrict (ball z ρ ∩ endWindow E M),
        s n ch (E.change y) = E.srcFrame y *ᵥ f n e y := by
      have h := ae_restrict_of_ae (s := ball z ρ ∩ endWindow E M)
        ((ae_restrict_iff' E.isOpen_collar.measurableSet).1 (hcomp n e))
      filter_upwards [h, ae_restrict_mem hTW.measurableSet] with y h1 hy
      exact h1 (hcolW y hy)
    have hα0 : ∀ᵐ x1 ∂volume.restrict N, x1 ∈ D.puncturedOverlap ch b →
        s n b (D.S.chart b ((D.S.chart ch).symm x1)) =
          D.src.trans ch b ((D.S.chart ch).symm x1) *ᵥ s n ch x1 :=
      ae_restrict_of_ae ((ae_restrict_iff'
        (ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op.isOpen_puncturedOverlap
          hD ch b).measurableSet).1 ((hs n).1 ch b))
    have hα := ae_comp (U := Ω) (W := ball z ρ ∩ endWindow E M) (V' := N) (Φ := E.change) hΩo hcs
      (hci Ω hΩo Subset.rfl) hTW ⟨(isCompact_closedBall _ _).of_isClosed_subset
        isClosed_closure hcl, hcl.trans hρs⟩ hNo (fun y hy => (hρs (hcl hy)).1.2) hα0
    filter_upwards [hβ, hα, ae_restrict_mem hTW.measurableSet] with y h1 h2 hy
    have hyΩ := hBΩ hy.1
    have hycol := hcolW y hy
    have hyov := (hov _).1 hyΩ.1.2.1
    set p := (D.S.chart ch).symm (E.change y) with hp
    have hpch : p ∈ (D.S.chart ch).source := (D.S.chart ch).map_target hyov.1
    have h3 := h2 ⟨hyΩ.1.2.1, (collar_punctured hD e hycol).2⟩
    have e1 : (D.S.chart b).symm (Φ y) = p := (D.S.chart b).left_inv hyov.2
    have hu : IsUnit (E.srcFrame y).det :=
      (Matrix.isUnit_iff_isUnit_det _).1 (hus y (hWX hyΩ.1.1))
    change f n e y = ((E.srcFrame y)⁻¹ * D.src.trans b ch ((D.S.chart b).symm (Φ y))) *ᵥ
      s n b (D.S.chart b p)
    rw [e1, h3, h1, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc (E.srcFrame y)⁻¹,
      D.src.trans_comp ch b ch _ hpch hyov.2 hpch, D.src.trans_self ch _ hpch, Matrix.mul_one,
      Matrix.nonsing_inv_mul _ hu, one_mulVec]

end Data

/-- The norm on a finite piece of an end is controlled by the chart norm on a period window. -/
theorem finite_le (dir : EndDirection) (N a b : ℝ)
    (hsub : (CylinderRegion.finite a b).strip ⊆ (dir.region N).strip) (M m : ℕ)
    (hM : |a - N| + |b - N| ≤ M) {h : PlaneCoord → ℝ} {G : ℕ × ℕ → PlaneCoord → ℝ}
    (hG : IsWordJet (dir.region N).strip m h G)
    (hW : IsChartSobolev (window (sig dir) N M) m 2 h) :
    endSobolevNorm (CylinderRegion.finite a b) m h ≤
      (chartMultiIndices m).card * chartSobolevNorm (window (sig dir) N M) m 2 h := by
  set V := window (sig dir) N M with hV
  have hVo : IsOpen V := isOpen_window _ _ _
  have hSo : IsOpen (dir.region N).strip := (dir.region N).isOpen_strip
  have hVs : V ⊆ (dir.region N).strip := by
    intro y hy
    rw [strip_sig]
    exact hy.2.1
  have hFo : IsOpen (CylinderRegion.finite a b).strip := CylinderRegion.isOpen_strip _
  set c := chartSobolevNorm V m 2 h with hc
  have c0 : 0 ≤ c := ENNReal.toReal_nonneg
  have hle : volume.restrict (CylinderRegion.finite a b).period ≤ volume.restrict V := by
    refine Measure.restrict_mono_ae ?_
    have h1 : ∀ᵐ y ∂(volume : Measure PlaneCoord), y 1 ≠ a := by
      rw [ae_iff]
      simpa using null_line a
    have h2 : ∀ᵐ y ∂(volume : Measure PlaneCoord), y 1 ≠ b := by
      rw [ae_iff]
      simpa using null_line b
    filter_upwards [h1, h2] with y ha hb hy
    obtain ⟨y00, y01, hya, hyb⟩ := hy
    have hya' : a < y 1 := lt_of_le_of_ne hya (Ne.symm ha)
    have hyb' : y 1 < b := lt_of_le_of_ne hyb hb
    have hyF : y ∈ (CylinderRegion.finite a b).strip := ⟨hya', hyb'⟩
    have hyS := hsub hyF
    rw [strip_sig] at hyS
    refine ⟨⟨by linarith, by linarith⟩, hyS, ?_⟩
    have h3 : |y 1 - N| ≤ |a - N| + |b - N| := by
      rw [abs_le]
      have := neg_abs_le (a - N)
      have := le_abs_self (b - N)
      have := abs_nonneg (a - N)
      have := abs_nonneg (b - N)
      constructor <;> linarith
    have h4 : sig dir * (y 1 - N) ≤ |y 1 - N| := by
      rcases sig_cases dir with h | h <;> rw [h]
      · rw [one_mul]
        exact le_abs_self _
      · rw [neg_one_mul]
        exact neg_le_abs _
    linarith
  have hb : ∀ ab ∈ chartMultiIndices m,
      ∫⁻ y in (CylinderRegion.finite a b).period, (‖G ab y‖₊ : ℝ≥0∞) ^ (2 : ℝ) ≤
        ENNReal.ofReal (c ^ 2) := by
    intro ab hab
    have h1 := le_cnorm hVo hW (fun ab hab => word_restrict hSo hVo hVs _ _ _ (hG ab hab)) hab
    refine (lintegral_mono' hle le_rfl).trans ?_
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    have e := lintegral_nnnorm_rpow_eq (volume.restrict V) exponent_two (G ab)
    rw [h2] at e
    rw [e, ← ENNReal.ofReal_toReal h1.1.eLpNorm_ne_top,
      ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.rpow_two]
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg h1.2 2
  have hJ : HasEndWeakJet (CylinderRegion.finite a b) m h G := fun ab hab =>
    ⟨word_restrict hSo hFo hsub _ _ _ (hG ab hab), lt_of_le_of_lt (hb ab hab) ENNReal.ofReal_lt_top⟩
  set n := (chartMultiIndices m).card with hn
  have hsum : endJetNormPow (CylinderRegion.finite a b) m G ≤ ENNReal.ofReal ((n * c) ^ 2) := by
    refine (Finset.sum_le_sum hb).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← hn]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero n
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  have h1 : (⨅ (G' : ℕ × ℕ → PlaneCoord → ℝ) (_ : HasEndWeakJet (CylinderRegion.finite a b) m h G'),
      endJetNormPow (CylinderRegion.finite a b) m G') ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (n * c) := by
    refine (ENNReal.rpow_le_rpow ((iInf₂_le G hJ).trans hsum) (by norm_num)).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num), ← Real.sqrt_eq_rpow,
      Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg _) c0)]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h1).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) c0))

theorem proved :
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (D : CylindricalEllipticData ι) (k : ℕ) (δb δm : ℝ),
      D.Admissible k δb δm →
      ∀ (s : ℕ → SectionFamily D.A ι) (f : ℕ → D.E → PlaneCoord → ι → ℝ) (C : ℝ),
        (∀ n, D.IsPuncturedSobolevSection D.src k 2 (s n)) →
        (∀ n e, IsEndSobolevVec (D.endData e).region k (f n e)) →
        (∀ n e, ∀ᵐ y ∂(volume.restrict (D.endData e).collar),
          s n (D.endData e).chartIdx ((D.endData e).change y) =
            ((D.endData e).srcFrame y).mulVec (f n e y)) →
        (∀ n, D.puncturedSobolevNorm k 2 (s n) ≤ C) →
        (∀ n e, endSobolevNormVec (D.endData e).region k (f n e) ≤ C) →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧
          (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ i j, N ≤ i → N ≤ j →
            D.puncturedSobolevNorm (k - 1) 2 (s (φ i) - s (φ j)) < ε) ∧
          (∀ (e : D.E) (a b : ℝ),
            (CylinderRegion.finite a b).strip ⊆ (D.endData e).region.strip →
            ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ i j, N ≤ i → N ≤ j →
              endSobolevNormVec (CylinderRegion.finite a b) (k - 1) (f (φ i) e - f (φ j) e) < ε) := by
  intro ι _ _ D k δb δm hD s f C hs hf hcomp hsb hfb
  have hk : 1 ≤ k := le_trans (by norm_num) hD.order
  let T : ℕ → D.A ⊕ D.E → Set PlaneCoord := fun M =>
    Sum.elim (fun a => D.puncturedCore a) (fun e => endWindow (D.endData e) M)
  let g : D.A ⊕ D.E → ℕ → PlaneCoord → ι → ℝ :=
    Sum.elim (fun a n => s n a) (fun e n => f n e)
  set Q : ℕ → (ℕ → ℕ) → Prop := fun M ns => ∀ t : D.A ⊕ D.E, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
    ∀ i j, N ≤ i → N ≤ j →
      chartSobolevNormVec (T M t) (k - 1) 2 (g t (ns i) - g t (ns j)) < ε with hQ
  obtain ⟨φ, hφ, hall⟩ := exists_diagonal Q
    (fun M ns _ => by
      have hTo : ∀ t, IsOpen (T M t) := by
        rintro (a | e)
        · exact hD.isOpen_puncturedCore a
        · exact isOpen_window _ _ _
      have hTc : ∀ t, IsCompact (closure (T M t)) := by
        rintro (a | e)
        · exact (D.S.relCompact_core a).1.of_isClosed_subset isClosed_closure
            (closure_mono fun y hy => hy.1)
        · exact isCompact_closure_window _ _ _ (sig_cases _)
      have hloc : ∀ t, ∀ z ∈ closure (T M t), LocalSource k (T M t) (fun n => g t (ns n)) z := by
        rintro (a | e) z hz
        · exact core_source hD (s := fun n => s (ns n)) (f := fun n => f (ns n)) (fun n => hs _)
            (fun n e => hf _ e) (fun n e => hcomp _ e) (fun n => hsb _) (fun n e => hfb _ e) a z hz
        · exact end_source hD (s := fun n => s (ns n)) (f := fun n => f (ns n)) (fun n => hs _)
            (fun n e => hf _ e) (fun n e => hcomp _ e) (fun n => hsb _) (fun n e => hfb _ e) e M
            z hz
      exact exists_cauchy_subseq hk (T M) hTo hTc (fun t n => g t (ns n)) hloc)
    (fun M ns d θ N0 h hθ t ε hε => by
      obtain ⟨N, hN⟩ := h t ε hε
      refine ⟨max N N0, fun i j hi hj => ?_⟩
      have h1 := hθ i ((le_max_right _ _).trans hi)
      have h2 := hθ j ((le_max_right _ _).trans hj)
      rw [h1.2, h2.2]
      exact hN _ _ (((le_max_left _ _).trans hi).trans h1.1)
        (((le_max_left _ _).trans hj).trans h2.1))
  refine ⟨φ, hφ, fun ε hε => ?_, fun e a b hsub ε hε => ?_⟩
  · set n : ℝ := (Fintype.card D.A : ℝ) with hn
    have n0 : 0 ≤ n := Nat.cast_nonneg _
    have hδ : 0 < ε / (n + 1) := div_pos hε (by linarith)
    have hev : ∀ a : D.A, ∀ᶠ N : ℕ in atTop, ∀ i j, N ≤ i → N ≤ j →
        chartSobolevNormVec (D.puncturedCore a) (k - 1) 2 (s (φ i) a - s (φ j) a) <
          ε / (n + 1) := by
      intro a
      obtain ⟨N, hN⟩ := hall 0 (Sum.inl a) _ hδ
      exact eventually_atTop.2 ⟨N, fun N' hN' i j hi hj => hN i j (hN'.trans hi) (hN'.trans hj)⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_all.2 hev)
    refine ⟨N, fun i j hi hj => ?_⟩
    have h1 : D.puncturedSobolevNorm (k - 1) 2 (s (φ i) - s (φ j)) ≤ n * (ε / (n + 1)) := by
      refine (Finset.sum_le_sum fun a _ => (hN N le_rfl a i j hi hj).le).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    refine lt_of_le_of_lt h1 ?_
    rw [mul_div_assoc', div_lt_iff₀ (by linarith : (0:ℝ) < n + 1)]
    nlinarith
  · set E := D.endData e with hE
    set M : ℕ := ⌈|a - E.start| + |b - E.start|⌉₊ with hMdef
    have hM : |a - E.start| + |b - E.start| ≤ M := Nat.le_ceil _
    set n : ℝ := ((chartMultiIndices (k - 1)).card : ℝ) with hn
    have n0 : 0 ≤ n := Nat.cast_nonneg _
    have hδ : 0 < ε / (n + 1) := div_pos hε (by linarith)
    obtain ⟨N, hN⟩ := hall M (Sum.inr e) _ hδ
    refine ⟨N, fun i j hi hj => ?_⟩
    have hV : IsOpen (endWindow E M) := isOpen_window _ _ _
    obtain ⟨B, hB⟩ := end_le_window hf hfb hk e M
    have h1 : endSobolevNormVec (CylinderRegion.finite a b) (k - 1) (f (φ i) e - f (φ j) e) ≤
        n * chartSobolevNormVec (endWindow E M) (k - 1) 2 (f (φ i) e - f (φ j) e) := by
      unfold endSobolevNormVec chartSobolevNormVec
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun c _ => ?_
      obtain ⟨-, F, hF⟩ := hf (φ i) e c
      obtain ⟨-, G, hG⟩ := hf (φ j) e c
      obtain ⟨HF, hHF⟩ := (hB (φ i)).1 c
      obtain ⟨HG, hHG⟩ := (hB (φ j)).1 c
      have hSo : IsOpen E.region.strip := E.region.isOpen_strip
      have hJ := (jet_sub hSo (n := k) (f := fun y => f (φ i) e y c)
        (g := fun y => f (φ j) e y c) (F := F) (G := G) (fun ab hab => (hF ab hab).1)
        (fun ab hab => (hG ab hab).1)).mono (Nat.sub_le k 1)
      have hW : IsChartSobolev (endWindow E M) (k - 1) 2
          (fun y => f (φ i) e y c - f (φ j) e y c) := by
        refine ⟨fun ab x => HF ab x - HG ab x, fun ab hab => ?_⟩
        have hab' : ab ∈ chartMultiIndices k := by
          rw [ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization.extMem_idx]
            at hab ⊢
          omega
        exact ⟨(jet_sub hV (n := k) (fun ab hab => (hHF ab hab).1)
          (fun ab hab => (hHG ab hab).1)).mono (Nat.sub_le k 1) ab hab,
          (hHF ab hab').2.sub (hHG ab hab').2⟩
      exact finite_le E.direction E.start a b hsub M (k - 1) hM
        (h := fun y => f (φ i) e y c - f (φ j) e y c) hJ hW
    refine lt_of_le_of_lt h1 (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hN i j hi hj).le n0) ?_)
    rw [mul_div_assoc', div_lt_iff₀ (by linarith : (0:ℝ) < n + 1)]
    nlinarith

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.ZeroOrder.Glue
