import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionAtlas.ReframeBound.Basic

/-!
# Gluing chart Sobolev estimates with constants chosen before the functions

The finite-cover and local-piece estimates of
`SectionAtlas.ReframeBound` are private there; they are restated here (same arguments) so that the
compact elliptic estimate can use them.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Regularity

open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
open ImplicitAtlas.Full.EL.Impl.SobolevSectionsBanach.Algebra
open ImplicitAtlas.Full.EL.Impl.SobolevChartBanach
open MeasureTheory Set
open scoped ENNReal

theorem deriv_restrict {U V : Set PlaneCoord} (hV : IsOpen V) (hU : IsOpen U)
    (h : V ⊆ U) {v : PlaneCoord} {f g : PlaneCoord → ℝ} (hd : chartWeakDeriv U v f g) :
    chartWeakDeriv V v f g := by
  obtain ⟨hf, hg, hid⟩ := hd
  refine ⟨hf.mono_set h, hg.mono_set h, fun φ hφ => ?_⟩
  have hφU : IsChartTestFunction U φ := ⟨hφ.1, hφ.2.1, hφ.2.2.trans h⟩
  have e1 : (∫ x in U, f x * (fderiv ℝ φ x) v) = ∫ x in V, f x * (fderiv ℝ φ x) v := by
    refine setIntegral_eq_of_subset_of_forall_diff_eq_zero hU.measurableSet h fun x hx => ?_
    have : fderiv ℝ φ x = 0 := by
      by_contra hh
      exact hx.2 (hφ.2.2 (support_fderiv_subset ℝ hh))
    simp [this]
  have e2 : (∫ x in U, g x * φ x) = ∫ x in V, g x * φ x := by
    refine setIntegral_eq_of_subset_of_forall_diff_eq_zero hU.measurableSet h fun x hx => ?_
    have : φ x = 0 := image_eq_zero_of_nmem_tsupport fun hh => hx.2 (hφ.2.2 hh)
    simp [this]
  rw [← e1, ← e2]
  exact hid φ hφU

theorem word_restrict {U V : Set PlaneCoord} (hV : IsOpen V) (hU : IsOpen U) (h : V ⊆ U) :
    ∀ (w : List PlaneCoord) (f g : PlaneCoord → ℝ), chartWeakDerivWord U w f g →
      chartWeakDerivWord V w f g
  | [], f, g, hw => show f =ᵐ[volume.restrict V] g from ae_restrict_of_ae_restrict_of_subset h hw
  | _ :: w, f, _, ⟨k, hk, hd⟩ =>
    ⟨k, word_restrict hV hU h w f k hk, deriv_restrict hV hU h hd⟩

theorem jet_restrict {U V : Set PlaneCoord} (hV : IsOpen V) (hU : IsOpen U) (h : V ⊆ U)
    {k : ℕ} {p : ℝ≥0∞} {f : PlaneCoord → ℝ} {G : ℕ × ℕ → PlaneCoord → ℝ}
    (hG : HasChartWeakJet U k p f G) : HasChartWeakJet V k p f G := fun ab hab =>
  ⟨word_restrict hV hU h _ _ _ (hG ab hab).1,
    (hG ab hab).2.mono_measure (Measure.restrict_mono h le_rfl)⟩

theorem norm_eq_jet {U : Set PlaneCoord} (hU : IsOpen U) {k : ℕ} {p : ℝ≥0∞}
    {f : PlaneCoord → ℝ} {G : ℕ × ℕ → PlaneCoord → ℝ} (hG : HasChartWeakJet U k p f G) :
    chartSobolevNorm U k p f = (chartJetNormPow U k p G ^ (1 / p.toReal)).toReal := by
  unfold chartSobolevNorm chartSobolevENorm
  rw [weakJetNormAgreement_ae U hU k p f G hG]

/-- The `Lᵖ` norm on a set is at most the sum of the norms on the members of a finite cover by
subsets. -/
theorem eLpNorm_le_sum_cover {κ : Type} [Fintype κ] {p : ℝ≥0∞} (hp : 1 ≤ p)
    {U : Set PlaneCoord} (hU : MeasurableSet U) (V : κ → Set PlaneCoord)
    (hV : ∀ i, MeasurableSet (V i)) (hVU : ∀ i, V i ⊆ U) (hcov : U ⊆ ⋃ i, V i)
    (h : PlaneCoord → ℝ) (hm : AEStronglyMeasurable h (volume.restrict U)) :
    eLpNorm h p (volume.restrict U) ≤ ∑ i, eLpNorm h p (volume.restrict (V i)) := by
  have hle : eLpNorm h p (volume.restrict U) ≤
      eLpNorm (∑ i, (V i).indicator (fun x => ‖h x‖)) p (volume.restrict U) := by
    refine eLpNorm_mono_ae ?_
    filter_upwards [ae_restrict_mem hU] with x hx
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov hx)
    have h0 : ∀ i, 0 ≤ (V i).indicator (fun x => ‖h x‖) x := fun i =>
      indicator_nonneg (fun _ _ => norm_nonneg _) x
    rw [Finset.sum_apply, Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => h0 i)]
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun i _ => h0 i) (Finset.mem_univ j))
    rw [indicator_of_mem hj]
  refine hle.trans ((eLpNorm_sum_le (fun i _ => hm.norm.indicator (hV i)) hp).trans
    (Finset.sum_le_sum fun i _ => le_of_eq ?_))
  rw [eLpNorm_indicator_eq_eLpNorm_restrict (hV i), eLpNorm_norm,
    Measure.restrict_restrict (hV i), inter_eq_self_of_subset_left (hVU i)]

/-- Gluing over a finite open cover, with the constant chosen before the functions. -/
theorem glue_uniform (κ : Type) [Fintype κ] (U : Set PlaneCoord) (hU : IsOpen U)
    (W : κ → Set PlaneCoord) (hW : ∀ i, IsOpen (W i)) (hcov : U ⊆ ⋃ i, W i) (k : ℕ)
    (p : ℝ≥0∞) (hp : IsSobolevExponent p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : PlaneCoord → ℝ) (g : κ → PlaneCoord → ℝ),
      (∀ i, IsChartSobolev (W i) k p (g i)) → (∀ i, f =ᵐ[volume.restrict (W i)] g i) →
      chartSobolevNorm U k p f ≤ C * ∑ i, chartSobolevNorm (W i) k p (g i) := by
  set N : ℝ := ((chartMultiIndices k).card : ℝ) with hN
  refine ⟨N + 1, by positivity, fun f g hg hf => ?_⟩
  obtain ⟨H, hH⟩ : IsChartSobolev U k p f :=
    (chartCalculus.2.2.2 κ U hU W hW hcov k p hp g hg f hf).1
  have hVo : ∀ i, IsOpen (W i ∩ U) := fun i => (hW i).inter hU
  have hVU : ∀ i, W i ∩ U ⊆ U := fun i => inter_subset_right
  have hVW : ∀ i, W i ∩ U ⊆ W i := fun i => inter_subset_left
  have hnorm : ∀ i, chartSobolevNorm (W i ∩ U) k p f ≤ chartSobolevNorm (W i) k p (g i) := by
    intro i
    obtain ⟨G, hG⟩ := hg i
    have hgV : IsChartSobolev (W i ∩ U) k p (g i) :=
      ⟨G, jet_restrict (hVo i) (hW i) (hVW i) hG⟩
    have hfg : g i =ᵐ[volume.restrict (W i ∩ U)] f :=
      ae_restrict_of_ae_restrict_of_subset (hVW i) (hf i).symm
    obtain ⟨-, -, hn⟩ := chartCalculus.1 (W i ∩ U) (hVo i) k p hp (g i) f hfg hgV
    rw [← hn]
    exact chartSobolevNorm_restrict (hVW i) (hg i)
  have hcomp : ∀ i, ∀ ab ∈ chartMultiIndices k,
      (eLpNorm (H ab) p (volume.restrict (W i ∩ U))).toReal ≤
        chartSobolevNorm (W i) k p (g i) := by
    intro i ab hab
    have hHV : HasChartWeakJet (W i ∩ U) k p f H := jet_restrict (hVo i) hU (hVU i) hH
    refine ((jetNormBounds (W i ∩ U) (hVo i) k p hp H (fun ab hab => (hHV ab hab).2)).1 ab
      hab).trans ?_
    rw [← norm_eq_jet (hVo i) hHV]
    exact hnorm i
  have hcovU : U ⊆ ⋃ i, W i ∩ U := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov hx)
    exact mem_iUnion.2 ⟨i, hi, hx⟩
  have hbound : ∀ ab ∈ chartMultiIndices k, (eLpNorm (H ab) p (volume.restrict U)).toReal ≤
      ∑ i, chartSobolevNorm (W i) k p (g i) := by
    intro ab hab
    have hfin : ∀ i ∈ Finset.univ, eLpNorm (H ab) p (volume.restrict (W i ∩ U)) ≠ ∞ :=
      fun i _ => ((hH ab hab).2.mono_measure (Measure.restrict_mono (hVU i) le_rfl)).eLpNorm_ne_top
    calc (eLpNorm (H ab) p (volume.restrict U)).toReal
        ≤ (∑ i, eLpNorm (H ab) p (volume.restrict (W i ∩ U))).toReal :=
          ENNReal.toReal_mono (ENNReal.sum_lt_top.2 fun i hi => (hfin i hi).lt_top).ne
            (eLpNorm_le_sum_cover hp.1.le hU.measurableSet (fun i => W i ∩ U)
              (fun i => (hVo i).measurableSet) hVU hcovU (H ab) (hH ab hab).2.1)
      _ = ∑ i, (eLpNorm (H ab) p (volume.restrict (W i ∩ U))).toReal := ENNReal.toReal_sum hfin
      _ ≤ ∑ i, chartSobolevNorm (W i) k p (g i) :=
          Finset.sum_le_sum fun i _ => hcomp i ab hab
  have hnonneg : 0 ≤ ∑ i, chartSobolevNorm (W i) k p (g i) :=
    Finset.sum_nonneg fun i _ => ENNReal.toReal_nonneg
  calc chartSobolevNorm U k p f
      = (chartJetNormPow U k p H ^ (1 / p.toReal)).toReal := norm_eq_jet hU hH
    _ ≤ ∑ ab ∈ chartMultiIndices k, (eLpNorm (H ab) p (volume.restrict U)).toReal :=
        (jetNormBounds U hU k p hp H (fun ab hab => (hH ab hab).2)).2
    _ ≤ ∑ _ab ∈ chartMultiIndices k, ∑ i, chartSobolevNorm (W i) k p (g i) :=
        Finset.sum_le_sum hbound
    _ = N * ∑ i, chartSobolevNorm (W i) k p (g i) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (N + 1) * ∑ i, chartSobolevNorm (W i) k p (g i) :=
        mul_le_mul_of_nonneg_right (by linarith) hnonneg

/-- `LocalTargets.localPieces` with the constant chosen before the functions. -/
theorem localPieces_uniform {κ ι : Type} [Fintype κ] [Fintype ι] (k : ℕ) (p : ℝ≥0∞)
    (hp : IsSobolevExponent p)
    (U : Set PlaneCoord) (hU : IsOpen U) (Ω : κ → Set PlaneCoord) (hΩ : ∀ j, IsOpen (Ω j))
    (Φ : κ → PlaneCoord → PlaneCoord) (hΦ : ∀ j (r : ℕ), ContDiffOn ℝ r (Φ j) (Ω j))
    (hinv : ∀ j, HasSmoothChartInverse (Ω j) (Φ j)) (V' : κ → Set PlaneCoord)
    (hV' : ∀ j, IsOpen (V' j)) (hm : ∀ j, Set.MapsTo (Φ j) (Ω j) (V' j))
    (Bv : κ → Set PlaneCoord) (hB : ∀ j, IsOpen (Bv j) ∧ IsChartRelCompact (Bv j) (Ω j))
    (M : κ → PlaneCoord → Matrix ι ι ℝ)
    (hM : ∀ j (r : ℕ), ContDiffOn ℝ r (fun z i i' => M j z i i') (Ω j))
    (hcov : U ⊆ ⋃ j, Bv j) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : κ → PlaneCoord → ι → ℝ),
      (∀ j, IsChartSobolevVec (V' j) k p (f j)) → ∀ g : PlaneCoord → ι → ℝ,
      (∀ (j : κ) (i : ι), (fun z => g z i) =ᵐ[volume.restrict (Bv j)]
        (fun z => (M j z).mulVec (f j (Φ j z)) i)) →
      chartSobolevNormVec U k p g ≤ C * ∑ j, chartSobolevNormVec (V' j) k p (f j) := by
  have hpiece : ∀ j, ∃ D : ℝ, 0 < D ∧ ∀ f : PlaneCoord → ι → ℝ,
      IsChartSobolevVec (V' j) k p f →
      IsChartSobolevVec (Bv j) k p (fun z => (M j z).mulVec (f (Φ j z))) ∧
      chartSobolevNormVec (Bv j) k p (fun z => (M j z).mulVec (f (Φ j z))) ≤
        D * chartSobolevNormVec (V' j) k p f := by
    intro j
    obtain ⟨C₂, hC₂, V'', hV'', hrel, -, h2⟩ := chartCalculus.2.1 ι (Ω j) (V' j) (hΩ j) (hV' j)
      (Φ j) (hΦ j) (hm j) (hinv j) k p hp (Bv j) (hB j).1 (hB j).2
    obtain ⟨C₃, hC₃, h3⟩ := chartCalculus.2.2.1 ι (Ω j) (hΩ j) (M j) (hM j) k p hp (Bv j)
      (hB j).1 (hB j).2
    refine ⟨C₃ * C₂, mul_pos hC₃ hC₂, fun f hf => ?_⟩
    have hsub : V'' ⊆ V' j := subset_closure.trans hrel.2
    have hfV : IsChartSobolevVec V'' k p f :=
      isChartSobolevVec_restrict (V' j) V'' hV'' hsub k p hf
    obtain ⟨hcomp, hcompn⟩ := h2 f hfV
    obtain ⟨hmul, hmuln⟩ := h3 _ hcomp
    refine ⟨hmul, hmuln.trans ?_⟩
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (hcompn.trans ?_) hC₃.le
    exact mul_le_mul_of_nonneg_left
      (chartSobolevNormVec_restrict (V' j) V'' hV'' hsub k p hf) hC₂.le
  choose D hD hDp using hpiece
  obtain ⟨C₀, hC₀, hglue⟩ := glue_uniform κ U hU Bv (fun j => (hB j).1) hcov k p hp
  have hDsum : 0 ≤ ∑ j, D j := Finset.sum_nonneg fun j _ => (hD j).le
  refine ⟨1 + (Fintype.card ι : ℝ) * (C₀ * ∑ j, D j),
    add_pos_of_pos_of_nonneg one_pos
      (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hC₀.le hDsum)), fun f hf g hag => ?_⟩
  have hN : ∀ j, 0 ≤ chartSobolevNormVec (V' j) k p (f j) := fun j =>
    Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hNsum : 0 ≤ ∑ j, chartSobolevNormVec (V' j) k p (f j) :=
    Finset.sum_nonneg fun j _ => hN j
  have hcomp : ∀ i, chartSobolevNorm U k p (fun z => g z i) ≤
      C₀ * ((∑ j, D j) * ∑ j, chartSobolevNormVec (V' j) k p (f j)) := by
    intro i
    refine (hglue (fun z => g z i) (fun j z => (M j z).mulVec (f j (Φ j z)) i)
      (fun j => (hDp j (f j) (hf j)).1 i) (fun j => hag j i)).trans
      (mul_le_mul_of_nonneg_left ?_ hC₀.le)
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    have h1 : chartSobolevNorm (Bv j) k p (fun z => (M j z).mulVec (f j (Φ j z)) i) ≤
        chartSobolevNormVec (Bv j) k p (fun z => (M j z).mulVec (f j (Φ j z))) := by
      unfold chartSobolevNormVec
      exact Finset.single_le_sum (f := fun i =>
        chartSobolevNorm (Bv j) k p fun z => (M j z).mulVec (f j (Φ j z)) i)
        (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ i)
    refine h1.trans ((hDp j (f j) (hf j)).2.trans (mul_le_mul_of_nonneg_left ?_ (hD j).le))
    exact Finset.single_le_sum (f := fun j => chartSobolevNormVec (V' j) k p (f j))
      (fun j _ => hN j) (Finset.mem_univ j)
  calc chartSobolevNormVec U k p g
      ≤ ∑ _i : ι, C₀ * ((∑ j, D j) * ∑ j, chartSobolevNormVec (V' j) k p (f j)) :=
        Finset.sum_le_sum fun i _ => hcomp i
    _ = (Fintype.card ι : ℝ) * (C₀ * ∑ j, D j) *
          ∑ j, chartSobolevNormVec (V' j) k p (f j) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
        ring
    _ ≤ (1 + (Fintype.card ι : ℝ) * (C₀ * ∑ j, D j)) *
          ∑ j, chartSobolevNormVec (V' j) k p (f j) :=
        mul_le_mul_of_nonneg_right (by linarith) hNsum


end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Regularity
end
