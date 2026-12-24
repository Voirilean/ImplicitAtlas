import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionAtlas.ReframeLocal.Basic

/-!
# The re-expression of a Sobolev section in another atlas is bounded

Pardon, arXiv:1309.2370v6, §B.4 and Remark C.4.2: the Sobolev norms are fixed only up to
commensurability.  This file proves one direction of it: the chart norms of `reframe R M q s` are
bounded by a constant times the chart norms of `s`, with a constant which depends on neither the
selector `q` nor the section `s`.

The constants in `chartCalculus` (finite covers) and in `LocalTargets.localPieces` are quantified
after the functions, so both estimates are redone here with the constant chosen first.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionAtlas.ReframeBound

open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.SectionAtlas
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
open ImplicitAtlas.Full.EL.Impl.SobolevSectionsBanach.Algebra
open ImplicitAtlas.Full.EL.Impl.SobolevChartBanach
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionAtlas.ChartGeometry
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionAtlas.JointlySmoothFacts
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionAtlas.ReframeLocal
open MeasureTheory Set
open scoped ENNReal

private theorem deriv_restrict {U V : Set PlaneCoord} (hV : IsOpen V) (hU : IsOpen U)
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

private theorem word_restrict {U V : Set PlaneCoord} (hV : IsOpen V) (hU : IsOpen U) (h : V ⊆ U) :
    ∀ (w : List PlaneCoord) (f g : PlaneCoord → ℝ), chartWeakDerivWord U w f g →
      chartWeakDerivWord V w f g
  | [], f, g, hw => show f =ᵐ[volume.restrict V] g from ae_restrict_of_ae_restrict_of_subset h hw
  | _ :: w, f, _, ⟨k, hk, hd⟩ =>
    ⟨k, word_restrict hV hU h w f k hk, deriv_restrict hV hU h hd⟩

private theorem jet_restrict {U V : Set PlaneCoord} (hV : IsOpen V) (hU : IsOpen U) (h : V ⊆ U)
    {k : ℕ} {p : ℝ≥0∞} {f : PlaneCoord → ℝ} {G : ℕ × ℕ → PlaneCoord → ℝ}
    (hG : HasChartWeakJet U k p f G) : HasChartWeakJet V k p f G := fun ab hab =>
  ⟨word_restrict hV hU h _ _ _ (hG ab hab).1,
    (hG ab hab).2.mono_measure (Measure.restrict_mono h le_rfl)⟩

private theorem norm_eq_jet {U : Set PlaneCoord} (hU : IsOpen U) {k : ℕ} {p : ℝ≥0∞}
    {f : PlaneCoord → ℝ} {G : ℕ × ℕ → PlaneCoord → ℝ} (hG : HasChartWeakJet U k p f G) :
    chartSobolevNorm U k p f = (chartJetNormPow U k p G ^ (1 / p.toReal)).toReal := by
  unfold chartSobolevNorm chartSobolevENorm
  rw [weakJetNormAgreement_ae U hU k p f G hG]

/-- The `Lᵖ` norm on a set is at most the sum of the norms on the members of a finite cover by
subsets. -/
private theorem eLpNorm_le_sum_cover {κ : Type} [Fintype κ] {p : ℝ≥0∞} (hp : 1 ≤ p)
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
private theorem glue_uniform (κ : Type) [Fintype κ] (U : Set PlaneCoord) (hU : IsOpen U)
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
private theorem localPieces_uniform {κ ι : Type} [Fintype κ] [Fintype ι] (k : ℕ) (p : ℝ≥0∞)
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

variable {Surf A B ι : Type} [TopologicalSpace Surf] [Fintype A] [Fintype B] [Fintype ι]
  [DecidableEq ι]

/-- The estimate on one core of the target atlas. -/
private theorem core_bound (S : ChartSystem Surf A) (R : ChartSystem Surf B)
    (T : BundleCocycle S ι) (U : BundleCocycle R ι) (hS : SmoothNormalizedAtlas S T)
    (hR : SmoothNormalizedAtlas R U) (M : ChangeMatrix Surf A B ι)
    (N : ChangeMatrix Surf B A ι) (h : JointlySmooth T U M N) (k : ℕ) (p : ℝ≥0∞)
    (hp : IsSobolevExponent p) (b : B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : Selector S) (s : SectionFamily A ι), s ∈ sobolevSections S T k p →
      chartSobolevNormVec (R.core b) k p (reframe R M q s b) ≤ C * sobolevNorm S k p s := by
  have hcore := R.relCompact_core b
  obtain ⟨n, Bv, a, hBv, hcov⟩ := exists_ball_refinement (R.chart b).target (R.isOpen_target b)
    (fun a => coreChangeSet S R a b) (fun a => isOpen_coreChangeSet S T hS R U hR a b)
    (closure (R.core b)) hcore.1 hcore.2
    (hcore.2.trans (target_subset_iUnion_coreChangeSet S R b))
  have hΩsub : ∀ j, coreChangeSet S R (a j) b ⊆
      ((R.chart b).symm.trans (S.chart (a j))).source := by
    intro j y hy
    rw [PartialEquiv.trans_source, PartialEquiv.symm_source]
    exact ⟨hy.1, hy.2.1⟩
  have hsm := fun j => isSmoothChange_of_jointlySmooth S R T U M N h (a j) b
  obtain ⟨C₀, hC₀, hbound⟩ := localPieces_uniform (ι := ι) (κ := Fin n) k p hp (R.core b)
    (R.isOpen_core b)
    (fun j => coreChangeSet S R (a j) b)
    (fun j => isOpen_coreChangeSet S T hS R U hR (a j) b)
    (fun j z => S.chart (a j) ((R.chart b).symm z))
    (fun j r => ((hsm j).inv_smooth r).mono (hΩsub j))
    (fun j => change_hasSmoothChartInverse R U hR S T hS (isSmoothChange_swap (hsm j)) _
      (isOpen_coreChangeSet S T hS R U hR (a j) b) (hΩsub j))
    (fun j => S.core (a j)) (fun j => S.isOpen_core (a j)) (fun j z hz => hz.2.2)
    Bv (fun j => ⟨(hBv j).1, (hBv j).2.1, (hBv j).2.2.trans inter_subset_right⟩)
    (fun j z => M (a j) b ((R.chart b).symm z))
    (fun j r => (smooth_matrix_change S R (hsm j) M
      (fun r => jointlySmooth_matrix S R T U M N h r (a j) b) r).mono (hΩsub j))
    (subset_closure.trans hcov)
  refine ⟨C₀ * n + 1, by positivity, fun q s hs => ?_⟩
  have hnn : ∀ a', 0 ≤ chartSobolevNormVec (S.core a') k p (s a') := fun a' =>
    Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hsN : 0 ≤ sobolevNorm S k p s := Finset.sum_nonneg fun a' _ => hnn a'
  have h1 : chartSobolevNormVec (R.core b) k p (reframe R M q s b) ≤
      C₀ * ∑ j, chartSobolevNormVec (S.core (a j)) k p (s (a j)) := by
    refine hbound (fun j => s (a j)) (fun j => hs.2 (a j)) (reframe R M q s b) (fun j i => ?_)
    have hsub : Bv j ⊆ ((R.chart b).symm.trans (S.chart (a j))).source :=
      subset_closure.trans (((hBv j).2.2.trans inter_subset_right).trans (hΩsub j))
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub
      (reframe_ae S R T U hS hR M N h q hs.1 (a j) b)] with z hz
    exact congrFun hz i
  have h2 : ∑ j, chartSobolevNormVec (S.core (a j)) k p (s (a j)) ≤
      (n : ℝ) * sobolevNorm S k p s := by
    refine (Finset.sum_le_sum (g := fun _ : Fin n => sobolevNorm S k p s) fun j _ => ?_).trans
      (le_of_eq ?_)
    · exact Finset.single_le_sum (f := fun a' => chartSobolevNormVec (S.core a') k p (s a'))
        (fun a' _ => hnn a') (Finset.mem_univ (a j))
    · rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
  calc chartSobolevNormVec (R.core b) k p (reframe R M q s b)
      ≤ C₀ * ((n : ℝ) * sobolevNorm S k p s) :=
        h1.trans (mul_le_mul_of_nonneg_left h2 hC₀.le)
    _ = C₀ * n * sobolevNorm S k p s := by ring
    _ ≤ (C₀ * n + 1) * sobolevNorm S k p s := mul_le_mul_of_nonneg_right (by linarith) hsN

/-- The re-expression of Sobolev sections in another smooth normalized atlas is bounded,
uniformly in the selector. -/
theorem reframe_bound (S : ChartSystem Surf A) (R : ChartSystem Surf B) (T : BundleCocycle S ι)
    (U : BundleCocycle R ι) (hS : SmoothNormalizedAtlas S T) (hR : SmoothNormalizedAtlas R U)
    (M : ChangeMatrix Surf A B ι) (N : ChangeMatrix Surf B A ι) (h : JointlySmooth T U M N)
    (k : ℕ) (p : ℝ≥0∞) (hp : IsSobolevExponent p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : Selector S) (s : SectionFamily A ι), s ∈ sobolevSections S T k p →
      sobolevNorm R k p (reframe R M q s) ≤ C * sobolevNorm S k p s := by
  choose C hC hCb using fun b => core_bound S R T U hS hR M N h k p hp b
  have hCsum : 0 ≤ ∑ b, C b := Finset.sum_nonneg fun b _ => (hC b).le
  refine ⟨1 + ∑ b, C b, add_pos_of_pos_of_nonneg one_pos hCsum, fun q s hs => ?_⟩
  have hsN : 0 ≤ sobolevNorm S k p s :=
    Finset.sum_nonneg fun a' _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  calc sobolevNorm R k p (reframe R M q s)
      ≤ ∑ b, C b * sobolevNorm S k p s := Finset.sum_le_sum fun b _ => hCb b q s hs
    _ = (∑ b, C b) * sobolevNorm S k p s := (Finset.sum_mul _ _ _).symm
    _ ≤ (1 + ∑ b, C b) * sobolevNorm S k p s :=
        mul_le_mul_of_nonneg_right (by linarith) hsN

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionAtlas.ReframeBound
