import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.KernelRange.End
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.Rellich.CompactLp
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.Rellich.Order
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Regularity.Glue

/-!
# Finitely many compact quantities

A *probe* is a nonnegative quantity of the weighted source which is bounded by the source norm,
subadditive, and compact: every bounded sequence has a subsequence whose differences have
arbitrarily small probe value.  The absolute values of the free constants and the `L²` norms of
chart or end components on relatively compact balls are probes.
-/

noncomputable section
namespace ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.KernelRange
open ImplicitAtlas.Full.EL MeasureTheory Filter Set Matrix Metric
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op (IsWordJet jet_aesm endNorm_eq)
open ImplicitAtlas.Impl.Full.EL.PuncturedTargetRegression (strip_add_dir_zero)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.Rellich
  (lp_compact_cutoff chartSobolevNorm_mono_order)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Regularity
  (norm_eq_jet)
open scoped ENNReal Topology ContDiff

variable {ι : Type} [Fintype ι] [DecidableEq ι] {D : CylindricalEllipticData ι} {k : ℕ}
  {δb δm : ℝ}

/-- A nonnegative, bounded, subadditive and compact quantity of the weighted source. -/
structure IsProbe (D : CylindricalEllipticData ι) (k : ℕ) (δb δm : ℝ)
    (q : SrcTuple D → ℝ) : Prop where
  nonneg : ∀ s, 0 ≤ q s
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ srcSections D k δb δm, q s ≤ C * srcNorm D k s
  sub : ∀ s ∈ srcSections D k δb δm, ∀ t ∈ srcSections D k δb δm, q s ≤ q t + q (s - t)
  compact : ∀ s : ℕ → SrcTuple D, (∀ n, s n ∈ srcSections D k δb δm) →
    (∃ R, ∀ n, srcNorm D k (s n) ≤ R) → ∃ v : ℕ → ℕ, StrictMono v ∧
      ∀ δ > 0, ∃ N : ℕ, ∀ i j, N ≤ i → N ≤ j → q (s (v i) - s (v j)) < δ

theorem isProbe_zero : IsProbe D k δb δm (fun _ => 0) where
  nonneg _ := le_rfl
  bound := ⟨0, le_rfl, fun s _ => by simp⟩
  sub _ _ _ _ := by simp
  compact _ _ _ := ⟨id, strictMono_id, fun δ hδ => ⟨0, fun _ _ _ _ => hδ⟩⟩

theorem IsProbe.add {q r : SrcTuple D → ℝ} (hq : IsProbe D k δb δm q)
    (hr : IsProbe D k δb δm r) : IsProbe D k δb δm (fun s => q s + r s) where
  nonneg s := add_nonneg (hq.nonneg s) (hr.nonneg s)
  bound := by
    obtain ⟨C, hC, h⟩ := hq.bound
    obtain ⟨C', hC', h'⟩ := hr.bound
    refine ⟨C + C', add_nonneg hC hC', fun s hs => ?_⟩
    rw [add_mul]
    exact add_le_add (h s hs) (h' s hs)
  sub s hs t ht := by
    have h1 := hq.sub s hs t ht
    have h2 := hr.sub s hs t ht
    linarith
  compact s hs hb := by
    obtain ⟨v, hv, h⟩ := hq.compact s hs hb
    obtain ⟨R, hR⟩ := hb
    obtain ⟨w, hw, h'⟩ := hr.compact (s ∘ v) (fun n => hs _) ⟨R, fun n => hR _⟩
    refine ⟨v ∘ w, hv.comp hw, fun δ hδ => ?_⟩
    obtain ⟨N, hN⟩ := h (δ / 2) (by positivity)
    obtain ⟨N', hN'⟩ := h' (δ / 2) (by positivity)
    refine ⟨max N N', fun i j hi hj => ?_⟩
    have hw' : ∀ n, n ≤ w n := fun n => hw.id_le n
    have a := hN (w i) (w j) (le_trans (le_trans (le_max_left _ _) hi) (hw' i))
      (le_trans (le_trans (le_max_left _ _) hj) (hw' j))
    have b := hN' i j (le_trans (le_max_right _ _) hi) (le_trans (le_max_right _ _) hj)
    show q (s (v (w i)) - s (v (w j))) + r (s (v (w i)) - s (v (w j))) < δ
    have b' : r (s (v (w i)) - s (v (w j))) < δ / 2 := b
    linarith

theorem isProbe_sum {α : Type*} (t : Finset α) {q : α → SrcTuple D → ℝ}
    (h : ∀ j ∈ t, IsProbe D k δb δm (q j)) :
    IsProbe D k δb δm (fun s => ∑ j ∈ t, q j s) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using isProbe_zero
  | @insert a t ha ih =>
    have e : (fun s => ∑ j ∈ insert a t, q j s) = fun s => q a s + ∑ j ∈ t, q j s := by
      funext s
      rw [Finset.sum_insert ha]
    rw [e]
    exact (h a (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-! ### The components of the source norm -/

theorem punctured_nonneg (s : SectionFamily D.A ι) : 0 ≤ D.puncturedSobolevNorm k 2 s :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg

theorem endVec_nonneg (r : CylinderRegion) (m : ℕ) (f : PlaneCoord → ι → ℝ) :
    0 ≤ endSobolevNormVec r m f :=
  Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg

theorem endPart_nonneg (s : SrcTuple D) (e : D.E) :
    0 ≤ (∑ i, |s.2.1 e i|) + endSobolevNormVec (D.endData e).region k (s.2.2 e) :=
  add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (endVec_nonneg _ _ _)

theorem srcNorm_nonneg (s : SrcTuple D) : 0 ≤ srcNorm D k s :=
  add_nonneg (punctured_nonneg _) (Finset.sum_nonneg fun e _ => endPart_nonneg s e)

theorem core_le_srcNorm (s : SrcTuple D) (b : D.A) (i : ι) :
    chartSobolevNorm (D.puncturedCore b) k 2 (fun y => s.1 b y i) ≤ srcNorm D k s := by
  have h1 : chartSobolevNorm (D.puncturedCore b) k 2 (fun y => s.1 b y i) ≤
      chartSobolevNormVec (D.puncturedCore b) k 2 (s.1 b) :=
    Finset.single_le_sum (f := fun i => chartSobolevNorm (D.puncturedCore b) k 2
      (fun y => s.1 b y i)) (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ i)
  have h2 : chartSobolevNormVec (D.puncturedCore b) k 2 (s.1 b) ≤
      D.puncturedSobolevNorm k 2 s.1 :=
    Finset.single_le_sum (f := fun a => chartSobolevNormVec (D.puncturedCore a) k 2 (s.1 a))
      (fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ b)
  have h3 : 0 ≤ ∑ e, ((∑ i, |s.2.1 e i|) +
      endSobolevNormVec (D.endData e).region k (s.2.2 e)) :=
    Finset.sum_nonneg fun e _ => endPart_nonneg s e
  unfold srcNorm
  linarith

theorem endPart_le_srcNorm (s : SrcTuple D) (e : D.E) :
    (∑ i, |s.2.1 e i|) + endSobolevNormVec (D.endData e).region k (s.2.2 e) ≤ srcNorm D k s := by
  have h1 : (∑ i, |s.2.1 e i|) + endSobolevNormVec (D.endData e).region k (s.2.2 e) ≤
      ∑ e, ((∑ i, |s.2.1 e i|) + endSobolevNormVec (D.endData e).region k (s.2.2 e)) :=
    Finset.single_le_sum (f := fun e => (∑ i, |s.2.1 e i|) +
      endSobolevNormVec (D.endData e).region k (s.2.2 e)) (fun e _ => endPart_nonneg s e)
      (Finset.mem_univ e)
  have h2 := punctured_nonneg (D := D) (k := k) s.1
  unfold srcNorm
  linarith

theorem const_le_srcNorm (s : SrcTuple D) (e : D.E) (i : ι) : |s.2.1 e i| ≤ srcNorm D k s := by
  have h1 : |s.2.1 e i| ≤ ∑ i, |s.2.1 e i| :=
    Finset.single_le_sum (f := fun i => |s.2.1 e i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)
  have h2 := endPart_le_srcNorm (k := k) s e
  have h3 := endVec_nonneg (D.endData e).region k (s.2.2 e)
  linarith

theorem end_le_srcNorm (s : SrcTuple D) (e : D.E) (i : ι) :
    endSobolevNorm (D.endData e).region k (fun y => s.2.2 e y i) ≤ srcNorm D k s := by
  have h1 : endSobolevNorm (D.endData e).region k (fun y => s.2.2 e y i) ≤
      endSobolevNormVec (D.endData e).region k (s.2.2 e) :=
    Finset.single_le_sum (f := fun i => endSobolevNorm (D.endData e).region k
      (fun y => s.2.2 e y i)) (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ i)
  have h2 := endPart_le_srcNorm (k := k) s e
  have h3 : 0 ≤ ∑ i, |s.2.1 e i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  linarith

/-! ### End norms on relatively compact pieces of the strip -/

theorem end_local (dir : EndDirection) (N : ℝ) {m : ℕ} (hm : 1 ≤ m) {K W : Set PlaneCoord}
    (hK : IsCompact K) (hKs : K ⊆ (dir.region N).strip) (hW : IsOpen W) (hWK : W ⊆ K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ f : PlaneCoord → ℝ, IsEndSobolev (dir.region N) m f →
      IsChartSobolev W m 2 f ∧
        chartSobolevNorm W m 2 f ≤ M * endSobolevNorm (dir.region N) m f := by
  obtain ⟨Mn, hMn⟩ := exists_setLIntegral_le (dir := dir) (N := N) hK hKs
  refine ⟨((Mn : ℝ≥0∞) ^ (1 / 2 : ℝ)).toReal, ENNReal.toReal_nonneg, fun f ⟨hper, G, hG⟩ => ?_⟩
  have hSo := (dir.region N).isOpen_strip
  have hWs : W ⊆ (dir.region N).strip := hWK.trans hKs
  have hword : IsWordJet (dir.region N).strip m f G := fun ab hab => (hG ab hab).1
  have hGper : ∀ ab ∈ chartMultiIndices m, IsEndPeriodic (dir.region N) (G ab) := fun ab hab =>
    ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op.IsWordJet.periodic hSo hword
      (planeDir 0) (fun x => by
        have h := strip_add_dir_zero (dir.region N) x 1
        rwa [one_smul] at h) hper hab
  have hint : ∀ ab ∈ chartMultiIndices m, ∫⁻ y in W, (‖G ab y‖₊ : ℝ≥0∞) ^ (2 : ℝ) ≤
      Mn * ∫⁻ y in (dir.region N).period, (‖G ab y‖₊ : ℝ≥0∞) ^ (2 : ℝ) := by
    intro ab hab
    have e := ae_eq_redPeriod (hGper ab hab)
    calc ∫⁻ y in W, (‖G ab y‖₊ : ℝ≥0∞) ^ (2 : ℝ)
        = ∫⁻ y in W, (‖G ab (redPeriod y)‖₊ : ℝ≥0∞) ^ (2 : ℝ) :=
          lintegral_congr_ae ((ae_restrict_of_ae_restrict_of_subset hWs e).mono
            fun y hy => by simp only [hy])
      _ ≤ ∫⁻ y in K, (‖G ab (redPeriod y)‖₊ : ℝ≥0∞) ^ (2 : ℝ) := lintegral_mono_set hWK
      _ ≤ _ := hMn fun y => (‖G ab y‖₊ : ℝ≥0∞) ^ (2 : ℝ)
  have hjet : HasChartWeakJet W m 2 f G := fun ab hab => by
    refine ⟨word_restrict hSo hW hWs _ _ _ (hG ab hab).1,
      (jet_aesm hSo hword hm hab).mono_measure (Measure.restrict_mono hWs le_rfl), ?_⟩
    rw [eLpNorm_lt_top_iff_lintegral_rpow_nnnorm_lt_top (by norm_num) (by norm_num),
      show (2 : ℝ≥0∞).toReal = 2 from rfl]
    exact lt_of_le_of_lt (hint ab hab)
      (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (hG ab hab).2)
  refine ⟨⟨G, hjet⟩, ?_⟩
  have hfin : endJetNormPow (dir.region N) m G ≠ ⊤ :=
    (ENNReal.sum_lt_top.2 fun ab hab => (hG ab hab).2).ne
  have h1 : chartJetNormPow W m 2 G ≤ Mn * endJetNormPow (dir.region N) m G := by
    unfold chartJetNormPow endJetNormPow
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hint
  rw [norm_eq_jet hW hjet, endNorm_eq hG, ← ENNReal.toReal_mul,
    ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
    show (2 : ℝ≥0∞).toReal = 2 from rfl]
  refine ENNReal.toReal_mono ?_ (ENNReal.rpow_le_rpow h1 (by norm_num))
  exact ENNReal.rpow_ne_top_of_nonneg (by norm_num)
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hfin)

/-! ### Order zero -/

theorem norm_zero_eq {W : Set PlaneCoord} (hW : IsOpen W) {f : PlaneCoord → ℝ}
    (hf : Memℒp f 2 (volume.restrict W)) :
    IsChartSobolev W 0 2 f ∧
      chartSobolevNorm W 0 2 f = (eLpNorm f 2 (volume.restrict W)).toReal := by
  have h0 : chartMultiIndices 0 = {(0, 0)} := rfl
  have hjet : HasChartWeakJet W 0 2 f (fun _ => f) := fun ab hab => by
    rw [h0, Finset.mem_singleton] at hab
    subst hab
    exact ⟨show f =ᵐ[volume.restrict W] f from EventuallyEq.rfl, hf⟩
  refine ⟨⟨_, hjet⟩, ?_⟩
  rw [norm_eq_jet hW hjet, eLpNorm_eq_lintegral_rpow_nnnorm (by norm_num) (by norm_num)]
  unfold chartJetNormPow
  rw [h0, Finset.sum_singleton]
  rfl

/-! ### The probes -/

theorem isProbe_const (e : D.E) (i : ι) : IsProbe D k δb δm (fun s => |s.2.1 e i|) where
  nonneg _ := abs_nonneg _
  bound := ⟨1, zero_le_one, fun s _ => by rw [one_mul]; exact const_le_srcNorm s e i⟩
  sub s _ t _ := by
    show |s.2.1 e i| ≤ |t.2.1 e i| + |s.2.1 e i - t.2.1 e i|
    have h := abs_add (t.2.1 e i) (s.2.1 e i - t.2.1 e i)
    rwa [add_sub_cancel] at h
  compact s _ hb := by
    obtain ⟨R, hR⟩ := hb
    have hmem : ∀ n, (s n).2.1 e i ∈ Metric.closedBall (0 : ℝ) R := fun n => by
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
      exact (const_le_srcNorm _ e i).trans (hR n)
    obtain ⟨a, -, v, hv, ht⟩ :=
      tendsto_subseq_of_bounded (Metric.isBounded_closedBall) hmem
    refine ⟨v, hv, fun δ hδ => ?_⟩
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 ht.cauchySeq δ hδ
    exact ⟨N, fun i' j hi hj => hN i' hi j hj⟩

theorem isProbe_l2 (F : SrcTuple D → PlaneCoord → ℝ)
    (hF : ∀ s t : SrcTuple D, F (s - t) = fun y => F s y - F t y)
    {U : Set PlaneCoord} (hU : IsOpen U) {x : PlaneCoord} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hRU : closedBall x R ⊆ U)
    (hb : ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ srcSections D k δb δm,
      IsChartSobolev U 1 2 (F s) ∧ chartSobolevNorm U 1 2 (F s) ≤ C * srcNorm D k s) :
    IsProbe D k δb δm (fun s => (eLpNorm (F s) 2 (volume.restrict (ball x r))).toReal) := by
  obtain ⟨C, hC, hb⟩ := hb
  have hsub : ball x r ⊆ U :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall hrR.le)).trans hRU
  have hmem : ∀ s ∈ srcSections D k δb δm, Memℒp (F s) 2 (volume.restrict (ball x r)) := by
    intro s hs
    obtain ⟨G, hG⟩ := (hb s hs).1
    have h00 := zero_mem_multiIndices 1
    have h0 : F s =ᵐ[volume.restrict U] G (0, 0) := (hG _ h00).1
    exact ((hG _ h00).2.ae_eq h0.symm).mono_measure (Measure.restrict_mono hsub le_rfl)
  have hle : ∀ s ∈ srcSections D k δb δm,
      (eLpNorm (F s) 2 (volume.restrict (ball x r))).toReal ≤ C * srcNorm D k s := by
    intro s hs
    have h1 : eLpNorm (F s) 2 (volume.restrict (ball x r)) ≤
        ENNReal.ofReal (chartSobolevNorm U 1 2 (F s)) :=
      (eLpNorm_mono_measure _ (Measure.restrict_mono hsub le_rfl)).trans
        (eLpNorm_le_sobolevNorm hU (hb s hs).1)
    have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    rw [ENNReal.toReal_ofReal (show 0 ≤ chartSobolevNorm U 1 2 (F s) from
      ENNReal.toReal_nonneg)] at h2
    exact h2.trans (hb s hs).2
  refine ⟨fun _ => ENNReal.toReal_nonneg, ⟨C, hC, hle⟩, fun s hs t ht => ?_, fun s hs hbd => ?_⟩
  · have a := hmem s hs
    have b := hmem t ht
    have e : F s = F t + F (s - t) := by
      rw [hF]
      funext y
      simp
    have hd : Memℒp (F (s - t)) 2 (volume.restrict (ball x r)) := by
      rw [hF]
      exact a.sub b
    have h := eLpNorm_add_le (p := 2) b.aestronglyMeasurable hd.aestronglyMeasurable
      (by norm_num)
    rw [← e] at h
    have h' := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨b.eLpNorm_ne_top, hd.eLpNorm_ne_top⟩) h
    rwa [ENNReal.toReal_add b.eLpNorm_ne_top hd.eLpNorm_ne_top] at h'
  · obtain ⟨B, hB⟩ := hbd
    let ψ : ContDiffBump x := ⟨r, R, hr, hrR⟩
    have hψ : IsChartTestFunction U ψ := by
      refine ⟨fun m => ψ.contDiff, ψ.hasCompactSupport, ?_⟩
      rw [ψ.tsupport_eq]
      exact hRU
    have hbound : ∃ B' : ℝ, ∀ n,
        chartSobolevNorm U 1 2 (fun y => ψ y * F (s n) y) ≤ B' := by
      obtain ⟨C', hC'⟩ :=
        ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.Rellich.chartSobolevNorm_cutoff_le_core
          U hU ψ hψ.1 hψ.2.1 hψ.2.2 (k := 1) (k' := 1) le_rfl (p := 2) exponentTwo
      refine ⟨max C' 0 * (C * B), fun n => ?_⟩
      refine (hC' _ (hb _ (hs n)).1).2.trans ?_
      refine le_trans (mul_le_mul_of_nonneg_right (le_max_left C' 0) ENNReal.toReal_nonneg) ?_
      exact mul_le_mul_of_nonneg_left ((hb _ (hs n)).2.trans
        (mul_le_mul_of_nonneg_left (hB n) hC)) (le_max_right _ _)
    obtain ⟨v, hv, h⟩ := lp_compact_cutoff hU ψ hψ exponentTwo (fun n => F (s n))
      (fun n => (hb _ (hs n)).1) hbound
    refine ⟨v, hv, fun δ hδ => ?_⟩
    obtain ⟨N, hN⟩ := h δ hδ
    refine ⟨N, fun i j hi hj => ?_⟩
    have h1 : eLpNorm (F (s (v i) - s (v j))) 2 (volume.restrict (ball x r)) <
        ENNReal.ofReal δ := by
      refine lt_of_le_of_lt ?_ (hN i j hi hj)
      have e : F (s (v i) - s (v j)) =ᵐ[volume.restrict (ball x r)]
          fun y => ψ y * (F (s (v i)) y - F (s (v j)) y) := by
        filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
        rw [hF]
        have h1 : ψ y = 1 := ψ.one_of_mem_closedBall (ball_subset_closedBall hy)
        simp only [h1, one_mul]
      rw [eLpNorm_congr_ae e]
      exact eLpNorm_mono_measure _ (Measure.restrict_mono hsub le_rfl)
    have h2 := (ENNReal.toReal_lt_toReal h1.ne_top ENNReal.ofReal_ne_top).2 h1
    rwa [ENNReal.toReal_ofReal hδ.le] at h2

end ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.KernelRange
end
