import ImplicitAtlas.Specs.Full.EL.FloerGluingAssocSplit
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue.Inner
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear.OrthoProjCont

/-!
# Uniform `3 / 4` `L²` lower bound on triple-preglued stabilized kernel elements

For fixed `D : SmoothTripleData T p q r s k δ`, constructs a threshold `M₁ : ℕ` depending only on
`D` such that for every triple-gluing family `F` with neck gaps `≥ M₁ + 2`, every `τ : Interval`,
and every `x : D.K`,
`(3 / 4 : ℝ) * tripleL2Norm D x ≤ gluedL2Norm (F.inner τ) (F.G τ x)`.
-/

noncomputable section

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear

open MeasureTheory Filter Topology Set
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.FamilyDet
open ImplicitAtlas.Full.EL.FloerGluingAssoc
open ImplicitAtlas.Full.AN (FloerTime)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue
open scoped unitInterval

section TripleBoxLower

private def boxM (M : ℕ) : Set PlaneCoord :=
  {y : PlaneCoord | 0 ≤ y 0 ∧ y 0 < 1 ∧ -(M : ℝ) ≤ y 1 ∧ y 1 ≤ (M : ℝ)}

private def shiftedBox (c : ℝ) (M : ℕ) : Set PlaneCoord :=
  {y : PlaneCoord | y - !₂[0, c] ∈ boxM M}

private theorem measurable_coord (i : Fin 2) : Measurable (fun y : PlaneCoord => y i) :=
  (EuclideanSpace.proj i).continuous.measurable

private theorem measurableSet_boxM (M : ℕ) : MeasurableSet (boxM M) :=
  (measurableSet_le measurable_const (measurable_coord 0)).inter
    ((measurableSet_lt (measurable_coord 0) measurable_const).inter
      ((measurableSet_le measurable_const (measurable_coord 1)).inter
        (measurableSet_le (measurable_coord 1) measurable_const)))

private theorem measurableSet_shiftedBox (c : ℝ) (M : ℕ) : MeasurableSet (shiftedBox c M) :=
  (measurableSet_boxM M).preimage (measurable_id.sub_const (!₂[0, c] : PlaneCoord))

private theorem sub_shift_zero (y : PlaneCoord) (c : ℝ) : (y - !₂[0, c]) 0 = y 0 := by
  change y 0 - 0 = y 0; ring

private theorem sub_shift_one (y : PlaneCoord) (c : ℝ) : (y - !₂[0, c]) 1 = y 1 - c :=
  rfl

private theorem shiftedBox_subset_fundStrip (c : ℝ) (M : ℕ) : shiftedBox c M ⊆ fundStrip := by
  intro y hy
  change 0 ≤ (y - !₂[0, c]) 0 ∧ (y - !₂[0, c]) 0 < 1 ∧ _ at hy
  rw [sub_shift_zero] at hy
  exact ⟨hy.1, hy.2.1⟩

private theorem floerCut_one_of_two_le' {x : ℝ} (hx : 2 ≤ x) : floerCut x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private theorem floerCut_zero_of_le_one' {x : ℝ} (hx : x ≤ 1) : floerCut x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private theorem metricPair_nonneg {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m : FloerModelledDatum T p q k δ) (ξ : PlaneCoord → T.E) (y : PlaneCoord) :
    0 ≤ m.stage.includeData.1.raw.floerMetric (y 1) (floerPoint m.stage.map y) (ξ y) (ξ y) := by
  by_cases h0 : ξ y = 0
  · simp [h0, FloerCylinderInput.floerMetric]
  · exact (m.stage.includeData.1.raw.floerMetric_pos _ _ _ h0).le

/-- Integral of an integrable function over `boxM M` tends to its integral over `fundStrip`. -/
private theorem tendsto_integral_boxM {f : PlaneCoord → ℝ}
    (hf : IntegrableOn f fundStrip volume) :
    Tendsto (fun M : ℕ => ∫ y in boxM M, f y) atTop (𝓝 (∫ y in fundStrip, f y)) := by
  have hconv : ∀ M : ℕ, (∫ y in boxM M, f y) =
      ∫ y in fundStrip, (boxM M).indicator f y := by
    intro M
    have hsub : boxM M ⊆ fundStrip := fun y hy => ⟨hy.1, hy.2.1⟩
    rw [MeasureTheory.integral_indicator (measurableSet_boxM M),
      Measure.restrict_restrict (measurableSet_boxM M), Set.inter_eq_left.mpr hsub]
  simp_rw [hconv]
  refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun y => ‖f y‖) ?_ hf.norm ?_ ?_
  · intro M
    exact hf.aestronglyMeasurable.indicator (measurableSet_boxM M)
  · intro M
    filter_upwards with y
    by_cases hy : y ∈ boxM M
    · simp only [Set.indicator_of_mem hy, le_refl]
    · simp only [Set.indicator_of_not_mem hy, norm_zero, norm_nonneg]
  · filter_upwards [ae_restrict_mem measurableSet_fundStrip] with y hy
    refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil |y 1|) fun M hM => ?_
    have habs : |y 1| ≤ (M : ℝ) := (Nat.le_ceil |y 1|).trans (Nat.cast_le.mpr hM)
    have hyM : y ∈ boxM M := ⟨hy.1, hy.2, (abs_le.mp habs).1, (abs_le.mp habs).2⟩
    exact Set.indicator_of_mem hyM f

/-- Auxiliary `ℓ²` norm squared of `tripleAuxJoin` equals the sum of the three squared norms. -/
private theorem stdAuxInner_tripleAuxJoin {n₁ n₂ n₃ : ℕ}
    (a₁ : Aux n₁) (a₂ : Aux n₂) (a₃ : Aux n₃) :
    (stdAuxInnerProduct (n₁ + (n₂ + n₃))).inner
      (tripleAuxJoin n₁ n₂ n₃ (a₁, (a₂, a₃))) (tripleAuxJoin n₁ n₂ n₃ (a₁, (a₂, a₃))) =
      (∑ i : Fin n₁, (a₁ i) ^ 2) + (∑ i : Fin n₂, (a₂ i) ^ 2) + (∑ i : Fin n₃, (a₃ i) ^ 2) := by
  change (∑ i : Fin (n₁ + (n₂ + n₃)),
      tripleAuxJoin n₁ n₂ n₃ (a₁, (a₂, a₃)) i *
        tripleAuxJoin n₁ n₂ n₃ (a₁, (a₂, a₃)) i) = _
  rw [Fin.sum_univ_add]
  simp only [tripleAuxJoin, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    Fin.addCases_left, Fin.addCases_right]
  rw [Fin.sum_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right, ← sq]
  ring

/-- Helper: `floerMetric` for `F.family.stage τ` matches `D.m₁, D.m₂, D.m₃` on the three shifted boxes
when `g₁₂, g₂₃ ≥ M + 2`. -/
private theorem tripleGluedInner_G_ge_box_sum
    {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}
    {D : SmoothTripleData T p q r s k δ} {L₁ L₂ L'₂ L'₁ : ℝ}
    {gL : LeftIteratedGluing D L₁ L₂} {gR : RightIteratedGluing D L'₂ L'₁}
    (F : TripleGluingFamily D L₁ L₂ L'₂ L'₁ gL gR)
    (τ : Interval) (M : ℕ)
    (hgap₁₂ : 2 * ((M : ℝ) + 2) ≤ (F.c τ).1 - (F.c τ).2.1)
    (hgap₂₃ : 2 * ((M : ℝ) + 2) ≤ (F.c τ).2.1 - (F.c τ).2.2)
    (x : D.K) (ξ₁ ξ₂ ξ₃ : PlaneCoord → T.E)
    (hξ₁ : D.m₁.src.rel x.1.1.2 ξ₁)
    (hξ₂ : D.m₂.src.rel x.2.1.1.2 ξ₂)
    (hξ₃ : D.m₃.src.rel x.2.2.1.2 ξ₃) :
    (∑ i : Fin D.C₁.n, (x.1.1.1 i) ^ 2) +
      (∫ z in boxM M, D.m₁.stage.includeData.1.raw.floerMetric (z 1)
        (floerPoint D.m₁.stage.map z) (ξ₁ z) (ξ₁ z)) +
    (∑ i : Fin D.C₂.n, (x.2.1.1.1 i) ^ 2) +
      (∫ z in boxM M, D.m₂.stage.includeData.1.raw.floerMetric (z 1)
        (floerPoint D.m₂.stage.map z) (ξ₂ z) (ξ₂ z)) +
    (∑ i : Fin D.C₃.n, (x.2.2.1.1 i) ^ 2) +
      (∫ z in boxM M, D.m₃.stage.includeData.1.raw.floerMetric (z 1)
        (floerPoint D.m₃.stage.map z) (ξ₃ z) (ξ₃ z)) ≤
    tripleGluedInner F τ (F.G τ x) (F.G τ x) := by
  set c := F.c τ with hc_def
  set mid₁₂ : ℝ := (c.1 + c.2.1) / 2
  set mid₂₃ : ℝ := (c.2.1 + c.2.2) / 2
  letI := F.family.normedWs τ
  letI := F.family.spaceWs τ
  obtain ⟨ξ, hξ_rel, hξ_ae⟩ := F.G_rep τ x ξ₁ ξ₂ ξ₃ hξ₁ hξ₂ hξ₃
  obtain ⟨hInt, hInnerEq⟩ := F.inner_l2 τ (F.G τ x).2 (F.G τ x).2 ξ ξ hξ_rel hξ_rel
  have htrip := F.stage_triple τ
  dsimp only [IsTripleGluedPair] at htrip
  let B₁ := shiftedBox c.1 M
  let B₂ := shiftedBox c.2.1 M
  let B₃ := shiftedBox c.2.2 M
  have hB₁_ge : ∀ y ∈ B₁, mid₁₂ + 2 ≤ y 1 := fun y hy => by
    have h := hy.2.2.1; rw [sub_shift_one] at h; dsimp only [mid₁₂]; linarith
  have hB₂_le : ∀ y ∈ B₂, y 1 ≤ mid₁₂ - 2 := fun y hy => by
    have h := hy.2.2.2; rw [sub_shift_one] at h; dsimp only [mid₁₂]; linarith
  have hB₂_ge : ∀ y ∈ B₂, mid₂₃ + 2 ≤ y 1 := fun y hy => by
    have h := hy.2.2.1; rw [sub_shift_one] at h; dsimp only [mid₂₃]; linarith
  have hB₃_le : ∀ y ∈ B₃, y 1 ≤ mid₂₃ - 2 := fun y hy => by
    have h := hy.2.2.2; rw [sub_shift_one] at h; dsimp only [mid₂₃]; linarith
  have hdisj₁₂ : Disjoint B₁ B₂ := Set.disjoint_left.mpr fun y hy1 hy2 => by
    linarith [hB₁_ge y hy1, hB₂_le y hy2]
  have hdisj₂₃ : Disjoint B₂ B₃ := Set.disjoint_left.mpr fun y hy2 hy3 => by
    linarith [hB₂_ge y hy2, hB₃_le y hy3]
  have hdisj₁₃ : Disjoint B₁ B₃ := Set.disjoint_left.mpr fun y hy1 hy3 => by
    have h1 := hB₁_ge y hy1
    have h3 := hB₃_le y hy3
    dsimp only [mid₁₂, mid₂₃] at h1 h3
    linarith
  let gτ : PlaneCoord → ℝ := fun y =>
    (F.family.stage τ).includeData.1.raw.floerMetric (y 1)
      (floerPoint (F.family.stage τ).map y) (ξ y) (ξ y)
  have hgτ_nn : ∀ y, 0 ≤ gτ y := fun y => by
    by_cases h0 : ξ y = 0
    · simp [gτ, h0, FloerCylinderInput.floerMetric]
    · exact ((F.family.stage τ).includeData.1.raw.floerMetric_pos _ _ _ h0).le
  have hIntB₁ : IntegrableOn gτ B₁ volume := hInt.mono_set (shiftedBox_subset_fundStrip c.1 M)
  have hIntB₂ : IntegrableOn gτ B₂ volume := hInt.mono_set (shiftedBox_subset_fundStrip c.2.1 M)
  have hIntB₃ : IntegrableOn gτ B₃ volume := hInt.mono_set (shiftedBox_subset_fundStrip c.2.2 M)
  have hsubU : (B₁ ∪ B₂) ∪ B₃ ⊆ fundStrip :=
    Set.union_subset (Set.union_subset (shiftedBox_subset_fundStrip c.1 M)
      (shiftedBox_subset_fundStrip c.2.1 M)) (shiftedBox_subset_fundStrip c.2.2 M)
  have hsum_le : (∫ y in B₁, gτ y) + (∫ y in B₂, gτ y) + (∫ y in B₃, gτ y) ≤
      ∫ y in fundStrip, gτ y := by
    have hu1 : (∫ y in B₁ ∪ B₂, gτ y) = (∫ y in B₁, gτ y) + (∫ y in B₂, gτ y) :=
      setIntegral_union hdisj₁₂ (measurableSet_shiftedBox c.2.1 M) hIntB₁ hIntB₂
    have hu2 : (∫ y in (B₁ ∪ B₂) ∪ B₃, gτ y) =
        (∫ y in B₁ ∪ B₂, gτ y) + (∫ y in B₃, gτ y) :=
      setIntegral_union (Disjoint.union_left hdisj₁₃ hdisj₂₃)
        (measurableSet_shiftedBox c.2.2 M) (hIntB₁.union hIntB₂) hIntB₃
    rw [← hu1, ← hu2]
    exact setIntegral_mono_set hInt (Eventually.of_forall hgτ_nn) (Eventually.of_forall hsubU)
  -- Helper for change of variables on each shifted box
  have hchg : ∀ (c₀ : ℝ) (f : PlaneCoord → ℝ),
      (∫ y in shiftedBox c₀ M, f (y - !₂[0, c₀])) = ∫ z in boxM M, f z := by
    intro c₀ f
    have hmp : MeasurePreserving (fun y : PlaneCoord => y + (-!₂[0, c₀])) volume volume :=
      measurePreserving_add_right volume (-!₂[0, c₀])
    have hme : MeasurableEmbedding (fun y : PlaneCoord => y + (-!₂[0, c₀])) :=
      measurableEmbedding_addRight (-!₂[0, c₀])
    have hpre : (fun y : PlaneCoord => y + (-!₂[0, c₀])) ⁻¹' (boxM M) = shiftedBox c₀ M := by
      ext y; simp [shiftedBox, sub_eq_add_neg]
    have h := hmp.setIntegral_preimage_emb hme f (boxM M)
    rw [hpre] at h
    simpa only [sub_eq_add_neg] using h
  -- Match `gτ` on `B₁`, `B₂`, `B₃`
  have hEq₁ : (∫ y in B₁, gτ y) =
      ∫ z in boxM M, D.m₁.stage.includeData.1.raw.floerMetric (z 1)
        (floerPoint D.m₁.stage.map z) (ξ₁ z) (ξ₁ z) := by
    rw [← hchg c.1]
    refine setIntegral_congr_ae (measurableSet_shiftedBox c.1 M) ?_
    filter_upwards [hξ_ae] with y hy hyB
    have h1 := hB₁_ge y hyB
    have hcut1 : floerCut (y 1 - mid₁₂) = 1 := floerCut_one_of_two_le' (by linarith)
    have hcut2 : floerCut (mid₁₂ - y 1) = 0 := floerCut_zero_of_le_one' (by linarith)
    have hcut3 : floerCut (mid₂₃ - y 1) = 0 := floerCut_zero_of_le_one' (by
      dsimp only [mid₁₂, mid₂₃] at h1 ⊢; linarith)
    have hξy : ξ y = ξ₁ (y - !₂[0, c.1]) := by
      rw [hy]
      dsimp only [triplePreglueRep]
      rw [← hc_def]
      change floerCut (y 1 - mid₁₂) • ξ₁ (y - !₂[0, c.1]) +
        (floerCut (mid₁₂ - y 1) * floerCut (y 1 - mid₂₃)) • ξ₂ (y - !₂[0, c.2.1]) +
        floerCut (mid₂₃ - y 1) • ξ₃ (y - !₂[0, c.2.2]) = ξ₁ (y - !₂[0, c.1])
      simp only [hcut1, hcut2, hcut3, one_smul, zero_mul, zero_smul, add_zero]
    have hJ : (F.family.stage τ).path.J (y 1) = D.m₁.stage.path.J ((y - !₂[0, c.1]) 1) := by
      rw [sub_shift_one]
      have hmid : ((F.c τ).1 + (F.c τ).2.1) / 2 ≤ y 1 := by
        rw [← hc_def]; dsimp only [mid₁₂] at h1; linarith
      exact (htrip.1 (y 1) hmid).2
    have hu : floerPoint (F.family.stage τ).map y = floerPoint D.m₁.stage.map (y - !₂[0, c.1]) := by
      change (F.family.stage τ).map.u ((y 0 : FloerTime), y 1) =
        D.m₁.stage.map.u (((y - !₂[0, c.1]) 0 : FloerTime), (y - !₂[0, c.1]) 1)
      rw [sub_shift_zero, sub_shift_one]
      have hmid : ((F.c τ).1 + (F.c τ).2.1) / 2 ≤ y 1 := by
        rw [← hc_def]; dsimp only [mid₁₂] at h1; linarith
      exact htrip.2.2.2.1 (y 0 : FloerTime) (y 1) hmid
    simp only [gτ, FloerCylinderInput.floerMetric, FloerStage.includeData, hξy, hJ]
    rw [hu]
  have hEq₂ : (∫ y in B₂, gτ y) =
      ∫ z in boxM M, D.m₂.stage.includeData.1.raw.floerMetric (z 1)
        (floerPoint D.m₂.stage.map z) (ξ₂ z) (ξ₂ z) := by
    rw [← hchg c.2.1]
    refine setIntegral_congr_ae (measurableSet_shiftedBox c.2.1 M) ?_
    filter_upwards [hξ_ae] with y hy hyB
    have h2u := hB₂_le y hyB
    have h2l := hB₂_ge y hyB
    have hcut1 : floerCut (y 1 - mid₁₂) = 0 := floerCut_zero_of_le_one' (by linarith)
    have hcut2a : floerCut (mid₁₂ - y 1) = 1 := floerCut_one_of_two_le' (by linarith)
    have hcut2b : floerCut (y 1 - mid₂₃) = 1 := floerCut_one_of_two_le' (by linarith)
    have hcut3 : floerCut (mid₂₃ - y 1) = 0 := floerCut_zero_of_le_one' (by linarith)
    have hξy : ξ y = ξ₂ (y - !₂[0, c.2.1]) := by
      rw [hy]
      dsimp only [triplePreglueRep]
      rw [← hc_def]
      change floerCut (y 1 - mid₁₂) • ξ₁ (y - !₂[0, c.1]) +
        (floerCut (mid₁₂ - y 1) * floerCut (y 1 - mid₂₃)) • ξ₂ (y - !₂[0, c.2.1]) +
        floerCut (mid₂₃ - y 1) • ξ₃ (y - !₂[0, c.2.2]) = ξ₂ (y - !₂[0, c.2.1])
      simp only [hcut1, hcut2a, hcut2b, hcut3, mul_one, one_smul, zero_smul, zero_add, add_zero]
    have hmid_l : ((F.c τ).2.1 + (F.c τ).2.2) / 2 ≤ y 1 := by
      rw [← hc_def]; dsimp only [mid₂₃] at h2l; linarith
    have hmid_u : y 1 ≤ ((F.c τ).1 + (F.c τ).2.1) / 2 := by
      rw [← hc_def]; dsimp only [mid₁₂] at h2u; linarith
    have hJ : (F.family.stage τ).path.J (y 1) = D.m₂.stage.path.J ((y - !₂[0, c.2.1]) 1) := by
      rw [sub_shift_one]
      exact (htrip.2.1 (y 1) hmid_l hmid_u).2
    have hu : floerPoint (F.family.stage τ).map y =
        floerPoint D.m₂.stage.map (y - !₂[0, c.2.1]) := by
      change (F.family.stage τ).map.u ((y 0 : FloerTime), y 1) =
        D.m₂.stage.map.u (((y - !₂[0, c.2.1]) 0 : FloerTime), (y - !₂[0, c.2.1]) 1)
      rw [sub_shift_zero, sub_shift_one]
      exact htrip.2.2.2.2.1 (y 0 : FloerTime) (y 1) hmid_l hmid_u
    simp only [gτ, FloerCylinderInput.floerMetric, FloerStage.includeData, hξy, hJ]
    rw [hu]
  have hEq₃ : (∫ y in B₃, gτ y) =
      ∫ z in boxM M, D.m₃.stage.includeData.1.raw.floerMetric (z 1)
        (floerPoint D.m₃.stage.map z) (ξ₃ z) (ξ₃ z) := by
    rw [← hchg c.2.2]
    refine setIntegral_congr_ae (measurableSet_shiftedBox c.2.2 M) ?_
    filter_upwards [hξ_ae] with y hy hyB
    have h3 := hB₃_le y hyB
    have hcut1 : floerCut (y 1 - mid₁₂) = 0 := floerCut_zero_of_le_one' (by
      dsimp only [mid₁₂, mid₂₃] at h3 ⊢; linarith)
    have hcut2b : floerCut (y 1 - mid₂₃) = 0 := floerCut_zero_of_le_one' (by linarith)
    have hcut3 : floerCut (mid₂₃ - y 1) = 1 := floerCut_one_of_two_le' (by linarith)
    have hξy : ξ y = ξ₃ (y - !₂[0, c.2.2]) := by
      rw [hy]
      dsimp only [triplePreglueRep]
      rw [← hc_def]
      change floerCut (y 1 - mid₁₂) • ξ₁ (y - !₂[0, c.1]) +
        (floerCut (mid₁₂ - y 1) * floerCut (y 1 - mid₂₃)) • ξ₂ (y - !₂[0, c.2.1]) +
        floerCut (mid₂₃ - y 1) • ξ₃ (y - !₂[0, c.2.2]) = ξ₃ (y - !₂[0, c.2.2])
      simp only [hcut1, hcut2b, hcut3, mul_zero, one_smul, zero_smul, zero_add]
    have hmid : y 1 ≤ ((F.c τ).2.1 + (F.c τ).2.2) / 2 := by
      rw [← hc_def]; dsimp only [mid₂₃] at h3; linarith
    have hJ : (F.family.stage τ).path.J (y 1) = D.m₃.stage.path.J ((y - !₂[0, c.2.2]) 1) := by
      rw [sub_shift_one]
      exact (htrip.2.2.1 (y 1) hmid).2
    have hu : floerPoint (F.family.stage τ).map y =
        floerPoint D.m₃.stage.map (y - !₂[0, c.2.2]) := by
      change (F.family.stage τ).map.u ((y 0 : FloerTime), y 1) =
        D.m₃.stage.map.u (((y - !₂[0, c.2.2]) 0 : FloerTime), (y - !₂[0, c.2.2]) 1)
      rw [sub_shift_zero, sub_shift_one]
      exact htrip.2.2.2.2.2 (y 0 : FloerTime) (y 1) hmid
    simp only [gτ, FloerCylinderInput.floerMetric, FloerStage.includeData, hξy, hJ]
    rw [hu]
  have haux : (stdAuxInnerProduct D.n).inner (F.G τ x).1 (F.G τ x).1 =
      (∑ i : Fin D.C₁.n, (x.1.1.1 i) ^ 2) +
      (∑ i : Fin D.C₂.n, (x.2.1.1.1 i) ^ 2) +
      (∑ i : Fin D.C₃.n, (x.2.2.1.1 i) ^ 2) := by
    rw [F.G_aux τ x]
    exact stdAuxInner_tripleAuxJoin x.1.1.1 x.2.1.1.1 x.2.2.1.1
  unfold tripleGluedInner
  rw [haux, hInnerEq]
  rw [hEq₁, hEq₂, hEq₃] at hsum_le
  unfold fundStrip at hsum_le
  linarith

private theorem stdAuxInner_self_eq_sum_sq {n : ℕ} (a : Aux n) :
    (stdAuxInnerProduct n).inner a a = ∑ i : Fin n, (a i) ^ 2 := by
  change (∑ i : Fin n, a i * a i) = ∑ i : Fin n, (a i) ^ 2
  exact Finset.sum_congr rfl fun i _ => (sq (a i)).symm

private theorem aux_quad_expand {d n : ℕ} (c : Fin d → ℝ) (a : Aux n) (ab : Fin d → Aux n)
    (ha : a = ∑ i : Fin d, c i • ab i) :
    (∑ k : Fin n, (a k) ^ 2) =
      ∑ i : Fin d, ∑ j : Fin d, c i * c j * (stdAuxInnerProduct n).inner (ab i) (ab j) := by
  rw [← stdAuxInner_self_eq_sum_sq a]
  trans (stdAuxInnerProduct n).inner (∑ i : Fin d, c i • ab i) (∑ j : Fin d, c j • ab j)
  · rw [ha]
  · rw [map_sum (stdAuxInnerProduct n).inner, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [_root_.map_smul, LinearMap.smul_apply, smul_eq_mul, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [_root_.map_smul, smul_eq_mul]; ring

private theorem int_quad_expand {T : FloerTarget} {p' q' : FloerEnd T} {k : ℕ} {δ : ℝ}
    {d : ℕ} (c : Fin d → ℝ) (M₀ : ℕ)
    (m : FloerModelledDatum T p' q' k δ)
    (ws : Fin d → m.W) (ξs : Fin d → PlaneCoord → T.E)
    (hws : ∀ i, m.src.rel (ws i) (ξs i)) :
    (∫ z in boxM M₀, m.stage.includeData.1.raw.floerMetric (z 1)
      (floerPoint m.stage.map z) (∑ i : Fin d, c i • ξs i z) (∑ j : Fin d, c j • ξs j z)) =
    ∑ i : Fin d, ∑ j : Fin d, c i * c j *
      (∫ z in boxM M₀, m.stage.includeData.1.raw.floerMetric (z 1)
        (floerPoint m.stage.map z) (ξs i z) (ξs j z)) := by
  have hsub : boxM M₀ ⊆ fundStrip := fun y hy => ⟨hy.1, hy.2.1⟩
  have hpt : ∀ z, m.stage.includeData.1.raw.floerMetric (z 1) (floerPoint m.stage.map z)
      (∑ i : Fin d, c i • ξs i z) (∑ j : Fin d, c j • ξs j z) =
      ∑ i : Fin d, ∑ j : Fin d, c i * c j *
        m.stage.includeData.1.raw.floerMetric (z 1) (floerPoint m.stage.map z)
          (ξs i z) (ξs j z) := by
    intro z
    unfold FloerCylinderInput.floerMetric
    rw [map_sum (m.stage.includeData.1.raw.target.σ.omega (floerPoint m.stage.map z)),
      LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [_root_.map_smul, LinearMap.smul_apply, smul_eq_mul, map_sum, map_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [_root_.map_smul, _root_.map_smul, smul_eq_mul]; ring
  simp_rw [hpt]
  rw [integral_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ =>
    ((floerMetric_integrableOn m (ws i) (ws j) (ξs i) (ξs j) (hws i) (hws j)).mono_set
      hsub).const_mul _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finset_sum _ fun j _ =>
    ((floerMetric_integrableOn m (ws i) (ws j) (ξs i) (ξs j) (hws i) (hws j)).mono_set
      hsub).const_mul _]
  refine Finset.sum_congr rfl fun j _ => integral_mul_left _ _

/-- Main theorem of this module: existence of a threshold `M₁` depending only on `D` giving the
uniform `(3 / 4)` `L²` lower bound on `F.G τ x`. -/
theorem exists_tripleL2Lower_bound
    {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}
    (D : SmoothTripleData T p q r s k δ) :
    ∃ M₁ : ℝ, (D.R₀ : ℝ) + 4 ≤ M₁ ∧
      ∀ (L₁ L₂ L'₂ L'₁ : ℝ)
        (gL : LeftIteratedGluing D L₁ L₂) (gR : RightIteratedGluing D L'₂ L'₁)
        (F : TripleGluingFamily D L₁ L₂ L'₂ L'₁ gL gR),
        M₁ ≤ L₁ → M₁ + L₁ ≤ L₂ → M₁ ≤ L'₂ → M₁ + L'₂ ≤ L'₁ →
        ∀ (τ : Interval) (x : D.K),
          (3 / 4 : ℝ) * tripleL2Norm D x ≤ gluedL2Norm (F.inner τ) (F.G τ x) := by
  haveI : FiniteDimensional ℝ (stabilizedKernel D.m₁.op D.C₁.L) :=
    stabilized_finite D.m₁.op D.C₁.L D.m₁.fredholm
  haveI : FiniteDimensional ℝ (stabilizedKernel D.m₂.op D.C₂.L) :=
    stabilized_finite D.m₂.op D.C₂.L D.m₂.fredholm
  haveI : FiniteDimensional ℝ (stabilizedKernel D.m₃.op D.C₃.L) :=
    stabilized_finite D.m₃.op D.C₃.L D.m₃.fredholm
  haveI : FiniteDimensional ℝ D.K := inferInstance
  -- Define the positive-definite inner product on `D.K` whose norm is `tripleL2Norm D`
  let innerK : D.K → D.K → ℝ := fun x y =>
    (stdAuxInnerProduct D.C₁.n).inner x.1.1.1 y.1.1.1 +
      l2Inner D.m₁ ⟨x.1.1.2, Submodule.mem_top⟩ ⟨y.1.1.2, Submodule.mem_top⟩ +
    (stdAuxInnerProduct D.C₂.n).inner x.2.1.1.1 y.2.1.1.1 +
      l2Inner D.m₂ ⟨x.2.1.1.2, Submodule.mem_top⟩ ⟨y.2.1.1.2, Submodule.mem_top⟩ +
    (stdAuxInnerProduct D.C₃.n).inner x.2.2.1.1 y.2.2.1.1 +
      l2Inner D.m₃ ⟨x.2.2.1.2, Submodule.mem_top⟩ ⟨y.2.2.1.2, Submodule.mem_top⟩
  have hinnerK_self : ∀ x : D.K, innerK x x = (tripleL2Norm D x) ^ 2 := by
    intro x
    have hnn1 : 0 ≤ stabilizedL2NormSq D.m₁ D.C₁.n x.1.1 :=
      add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (l2Inner_nonneg D.m₁ ⟨x.1.1.2, Submodule.mem_top⟩)
    have hnn2 : 0 ≤ stabilizedL2NormSq D.m₂ D.C₂.n x.2.1.1 :=
      add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (l2Inner_nonneg D.m₂ ⟨x.2.1.1.2, Submodule.mem_top⟩)
    have hnn3 : 0 ≤ stabilizedL2NormSq D.m₃ D.C₃.n x.2.2.1 :=
      add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (l2Inner_nonneg D.m₃ ⟨x.2.2.1.2, Submodule.mem_top⟩)
    unfold tripleL2Norm
    rw [Real.sq_sqrt (by linarith)]
    unfold stabilizedL2NormSq floerL2NormSq innerK
    rw [stdAuxInner_self_eq_sum_sq, stdAuxInner_self_eq_sum_sq, stdAuxInner_self_eq_sum_sq]
    dsimp only [l2Inner, LinearMap.mk₂_apply, l2InnerVal]
    unfold fundStrip
    ring
  -- Build an orthonormal basis of `D.K` for `innerK`
  let coreK : InnerProductSpace.Core ℝ (KerWrap D.K) :=
    { inner := fun x y => innerK x.val y.val
      conj_symm := fun x y => by
        simp only [starRingEnd_apply, star_trivial, innerK]
        rw [(stdAuxInnerProduct D.C₁.n).symm y.val.1.1.1 x.val.1.1.1,
          (stdAuxInnerProduct D.C₂.n).symm y.val.2.1.1.1 x.val.2.1.1.1,
          (stdAuxInnerProduct D.C₃.n).symm y.val.2.2.1.1 x.val.2.2.1.1,
          l2Inner_symm D.m₁, l2Inner_symm D.m₂, l2Inner_symm D.m₃]
      nonneg_re := fun x => by
        simp only [RCLike.re_to_real, hinnerK_self]
        exact sq_nonneg _
      definite := fun x hx => by
        change innerK x.val x.val = 0 at hx
        rw [hinnerK_self] at hx
        have h0 : x.val = 0 := (tripleL2Norm_eq_zero_iff (D := D) x.val).mp (sq_eq_zero_iff.mp hx)
        cases x
        exact congrArg KerWrap.mk h0
      add_left := fun x y z => by
        simp only [innerK]
        change (stdAuxInnerProduct D.C₁.n).inner (x.val.1.1.1 + y.val.1.1.1) z.val.1.1.1 +
          l2Inner D.m₁ (⟨x.val.1.1.2, Submodule.mem_top⟩ + ⟨y.val.1.1.2, Submodule.mem_top⟩)
            ⟨z.val.1.1.2, Submodule.mem_top⟩ +
          (stdAuxInnerProduct D.C₂.n).inner (x.val.2.1.1.1 + y.val.2.1.1.1) z.val.2.1.1.1 +
          l2Inner D.m₂ (⟨x.val.2.1.1.2, Submodule.mem_top⟩ + ⟨y.val.2.1.1.2, Submodule.mem_top⟩)
            ⟨z.val.2.1.1.2, Submodule.mem_top⟩ +
          (stdAuxInnerProduct D.C₃.n).inner (x.val.2.2.1.1 + y.val.2.2.1.1) z.val.2.2.1.1 +
          l2Inner D.m₃ (⟨x.val.2.2.1.2, Submodule.mem_top⟩ + ⟨y.val.2.2.1.2, Submodule.mem_top⟩)
            ⟨z.val.2.2.1.2, Submodule.mem_top⟩ = _
        simp only [map_add, LinearMap.add_apply]
        ring
      smul_left := fun x y r => by
        simp only [starRingEnd_apply, star_trivial, innerK]
        change (stdAuxInnerProduct D.C₁.n).inner (r • x.val.1.1.1) y.val.1.1.1 +
          l2Inner D.m₁ (r • ⟨x.val.1.1.2, Submodule.mem_top⟩) ⟨y.val.1.1.2, Submodule.mem_top⟩ +
          (stdAuxInnerProduct D.C₂.n).inner (r • x.val.2.1.1.1) y.val.2.1.1.1 +
          l2Inner D.m₂ (r • ⟨x.val.2.1.1.2, Submodule.mem_top⟩) ⟨y.val.2.1.1.2, Submodule.mem_top⟩ +
          (stdAuxInnerProduct D.C₃.n).inner (r • x.val.2.2.1.1) y.val.2.2.1.1 +
          l2Inner D.m₃ (r • ⟨x.val.2.2.1.2, Submodule.mem_top⟩) ⟨y.val.2.2.1.2, Submodule.mem_top⟩ = _
        simp only [_root_.map_smul, LinearMap.smul_apply, smul_eq_mul]
        ring }
  letI : NormedAddCommGroup (KerWrap D.K) := coreK.toNormedAddCommGroup
  letI : InnerProductSpace ℝ (KerWrap D.K) := InnerProductSpace.ofCore coreK
  haveI : FiniteDimensional ℝ (KerWrap D.K) := (kerWrapEquiv D.K).symm.finiteDimensional
  let b := stdOrthonormalBasis ℝ (KerWrap D.K)
  let d : ℕ := Module.finrank ℝ (KerWrap D.K)
  -- Pick representatives for each orthonormal basis element
  choose ξ₁b hξ₁b using fun j : Fin d => D.m₁.src.isRealization.exists_rep (b j).val.1.1.2
  choose ξ₂b hξ₂b using fun j : Fin d => D.m₂.src.isRealization.exists_rep (b j).val.2.1.1.2
  choose ξ₃b hξ₃b using fun j : Fin d => D.m₃.src.isRealization.exists_rep (b j).val.2.2.1.2
  -- Define the finite-box bilinear form entries on the basis
  let entryDiff : ℕ → Fin d → Fin d → ℝ := fun M i j =>
    ((stdAuxInnerProduct D.C₁.n).inner (b i).val.1.1.1 (b j).val.1.1.1 +
      (∫ z in boxM M, D.m₁.stage.includeData.1.raw.floerMetric (z 1)
        (floerPoint D.m₁.stage.map z) (ξ₁b i z) (ξ₁b j z)) +
    (stdAuxInnerProduct D.C₂.n).inner (b i).val.2.1.1.1 (b j).val.2.1.1.1 +
      (∫ z in boxM M, D.m₂.stage.includeData.1.raw.floerMetric (z 1)
        (floerPoint D.m₂.stage.map z) (ξ₂b i z) (ξ₂b j z)) +
    (stdAuxInnerProduct D.C₃.n).inner (b i).val.2.2.1.1 (b j).val.2.2.1.1 +
      (∫ z in boxM M, D.m₃.stage.includeData.1.raw.floerMetric (z 1)
        (floerPoint D.m₃.stage.map z) (ξ₃b i z) (ξ₃b j z))) -
    innerK (b i).val (b j).val
  have hentry_tendsto : ∀ i j : Fin d, Tendsto (fun M : ℕ => entryDiff M i j) atTop (𝓝 0) := by
    intro i j
    have ht1 := tendsto_integral_boxM
      (floerMetric_integrableOn D.m₁ _ _ (ξ₁b i) (ξ₁b j) (hξ₁b i) (hξ₁b j))
    have ht2 := tendsto_integral_boxM
      (floerMetric_integrableOn D.m₂ _ _ (ξ₂b i) (ξ₂b j) (hξ₂b i) (hξ₂b j))
    have ht3 := tendsto_integral_boxM
      (floerMetric_integrableOn D.m₃ _ _ (ξ₃b i) (ξ₃b j) (hξ₃b i) (hξ₃b j))
    have hl1 := l2InnerVal_eq D.m₁ (b i).val.1.1.2 (b j).val.1.1.2 (ξ₁b i) (ξ₁b j) (hξ₁b i) (hξ₁b j)
    have hl2 := l2InnerVal_eq D.m₂ (b i).val.2.1.1.2 (b j).val.2.1.1.2 (ξ₂b i) (ξ₂b j) (hξ₂b i) (hξ₂b j)
    have hl3 := l2InnerVal_eq D.m₃ (b i).val.2.2.1.2 (b j).val.2.2.1.2 (ξ₃b i) (ξ₃b j) (hξ₃b i) (hξ₃b j)
    have hsum : Tendsto (fun M : ℕ => entryDiff M i j) atTop (𝓝 (
        ((stdAuxInnerProduct D.C₁.n).inner (b i).val.1.1.1 (b j).val.1.1.1 +
          (∫ z in fundStrip, D.m₁.stage.includeData.1.raw.floerMetric (z 1)
            (floerPoint D.m₁.stage.map z) (ξ₁b i z) (ξ₁b j z)) +
        (stdAuxInnerProduct D.C₂.n).inner (b i).val.2.1.1.1 (b j).val.2.1.1.1 +
          (∫ z in fundStrip, D.m₂.stage.includeData.1.raw.floerMetric (z 1)
            (floerPoint D.m₂.stage.map z) (ξ₂b i z) (ξ₂b j z)) +
        (stdAuxInnerProduct D.C₃.n).inner (b i).val.2.2.1.1 (b j).val.2.2.1.1 +
          (∫ z in fundStrip, D.m₃.stage.includeData.1.raw.floerMetric (z 1)
            (floerPoint D.m₃.stage.map z) (ξ₃b i z) (ξ₃b j z))) -
        innerK (b i).val (b j).val)) :=
      (((((tendsto_const_nhds.add ht1).add tendsto_const_nhds).add ht2).add
        tendsto_const_nhds).add ht3).sub tendsto_const_nhds
    have hzero :
        (stdAuxInnerProduct D.C₁.n).inner (b i).val.1.1.1 (b j).val.1.1.1 +
          (∫ z in fundStrip, D.m₁.stage.includeData.1.raw.floerMetric (z 1)
            (floerPoint D.m₁.stage.map z) (ξ₁b i z) (ξ₁b j z)) +
        (stdAuxInnerProduct D.C₂.n).inner (b i).val.2.1.1.1 (b j).val.2.1.1.1 +
          (∫ z in fundStrip, D.m₂.stage.includeData.1.raw.floerMetric (z 1)
            (floerPoint D.m₂.stage.map z) (ξ₂b i z) (ξ₂b j z)) +
        (stdAuxInnerProduct D.C₃.n).inner (b i).val.2.2.1.1 (b j).val.2.2.1.1 +
          (∫ z in fundStrip, D.m₃.stage.includeData.1.raw.floerMetric (z 1)
            (floerPoint D.m₃.stage.map z) (ξ₃b i z) (ξ₃b j z)) -
        innerK (b i).val (b j).val = 0 := by
      dsimp only [innerK, l2Inner, LinearMap.mk₂_apply]
      rw [hl1, hl2, hl3]
      ring
    rwa [hzero] at hsum
  have hsum_tendsto : Tendsto (fun M : ℕ => ∑ i : Fin d, ∑ j : Fin d, |entryDiff M i j|)
      atTop (𝓝 0) := by
    have h := tendsto_finset_sum (Finset.univ : Finset (Fin d)) fun i _ =>
      tendsto_finset_sum (Finset.univ : Finset (Fin d)) fun j _ =>
        (hentry_tendsto i j).abs
    simpa only [abs_zero, Finset.sum_const_zero] using h
  obtain ⟨M₀, hM₀⟩ := (Metric.tendsto_atTop.mp hsum_tendsto) (7 / 16 : ℝ) (by norm_num)
  have hbound : ∑ i : Fin d, ∑ j : Fin d, |entryDiff M₀ i j| ≤ 7 / 16 := by
    have h := hM₀ M₀ le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _)] at h
    exact h.le
  refine ⟨max ((D.R₀ : ℝ) + 4) ((M₀ : ℝ) + 2), le_max_left _ _, ?_⟩
  intro L₁ L₂ L'₂ L'₁ gL gR F hL₁ hL₂ hL'₂ hL'₁ τ x
  have hM₀_le : (M₀ : ℝ) + 2 ≤ L₁ ∧ (M₀ : ℝ) + 2 ≤ L₂ - L₁ ∧
      (M₀ : ℝ) + 2 ≤ L'₂ ∧ (M₀ : ℝ) + 2 ≤ L'₁ - L'₂ := by
    have hm : (M₀ : ℝ) + 2 ≤ max ((D.R₀ : ℝ) + 4) ((M₀ : ℝ) + 2) := le_max_right _ _
    exact ⟨hm.trans hL₁, by linarith, hm.trans hL'₂, by linarith⟩
  have hgaps := F.c_gaps τ
  have hgap₁₂ : 2 * ((M₀ : ℝ) + 2) ≤ (F.c τ).1 - (F.c τ).2.1 :=
    (le_min (by linarith [hM₀_le.1]) (by linarith [hM₀_le.2.2.1, hM₀_le.2.2.2])).trans hgaps.1
  have hgap₂₃ : 2 * ((M₀ : ℝ) + 2) ≤ (F.c τ).2.1 - (F.c τ).2.2 :=
    (le_min (by linarith [hM₀_le.1, hM₀_le.2.1]) (by linarith [hM₀_le.2.2.1])).trans hgaps.2
  -- Expand `x` in the orthonormal basis `b`
  let c : Fin d → ℝ := fun i => b.repr ⟨x⟩ i
  have hrepr : (⟨x⟩ : KerWrap D.K) = ∑ i : Fin d, c i • b i := (b.sum_repr ⟨x⟩).symm
  have hx_eq : x = ∑ i : Fin d, c i • (b i).val := by
    simpa only [kerWrapEquiv, LinearEquiv.coe_mk, map_sum, _root_.map_smul] using
      congrArg (kerWrapEquiv D.K) hrepr
  have hnorm_sq : (tripleL2Norm D x) ^ 2 = ∑ i : Fin d, (c i) ^ 2 := by
    rw [← hinnerK_self x]
    change @inner ℝ (KerWrap D.K) _ ⟨x⟩ ⟨x⟩ = _
    rw [real_inner_self_eq_norm_sq, ← b.repr.norm_map ⟨x⟩, EuclideanSpace.norm_eq,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Real.norm_eq_abs, sq_abs, c]
  -- Representatives of `x` as linear combinations of basis representatives
  let ξ₁ : PlaneCoord → T.E := fun z => ∑ i : Fin d, c i • ξ₁b i z
  let ξ₂ : PlaneCoord → T.E := fun z => ∑ i : Fin d, c i • ξ₂b i z
  let ξ₃ : PlaneCoord → T.E := fun z => ∑ i : Fin d, c i • ξ₃b i z
  have hrel_sum : ∀ {p' q' : FloerEnd T} (m : FloerModelledDatum T p' q' k δ)
      (ws : Fin d → m.W) (ξs : Fin d → PlaneCoord → T.E),
      (∀ i, m.src.rel (ws i) (ξs i)) →
      m.src.rel (∑ i : Fin d, c i • ws i) (fun z => ∑ i : Fin d, c i • ξs i z) := by
    intro p' q' m ws ξs hws
    suffices ∀ s : Finset (Fin d),
        m.src.rel (∑ i ∈ s, c i • ws i) (fun z => ∑ i ∈ s, c i • ξs i z) from this Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      have h0 := m.src.isRealization.rel_smul 0 (0 : m.W) _
        (Classical.choose_spec (m.src.isRealization.exists_rep 0))
      simpa only [zero_smul] using h0
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact m.src.isRealization.rel_add _ _ _ _
        (m.src.isRealization.rel_smul (c a) (ws a) (ξs a) (hws a)) ih
  have hξ₁ : D.m₁.src.rel x.1.1.2 ξ₁ := by
    have h1 : x.1.1.2 = ∑ i : Fin d, c i • (b i).val.1.1.2 := by
      conv_lhs => rw [hx_eq]
      simp only [Prod.fst_sum, AddSubmonoidClass.coe_finset_sum, Prod.snd_sum,
        Prod.smul_fst, SetLike.val_smul, Prod.smul_snd]
    rw [h1]
    exact hrel_sum D.m₁ (fun i => (b i).val.1.1.2) ξ₁b hξ₁b
  have hξ₂ : D.m₂.src.rel x.2.1.1.2 ξ₂ := by
    have h2 : x.2.1.1.2 = ∑ i : Fin d, c i • (b i).val.2.1.1.2 := by
      conv_lhs => rw [hx_eq]
      simp only [Prod.snd_sum, Prod.fst_sum, AddSubmonoidClass.coe_finset_sum,
        Prod.smul_snd, Prod.smul_fst, SetLike.val_smul]
    rw [h2]
    exact hrel_sum D.m₂ (fun i => (b i).val.2.1.1.2) ξ₂b hξ₂b
  have hξ₃ : D.m₃.src.rel x.2.2.1.2 ξ₃ := by
    have h3 : x.2.2.1.2 = ∑ i : Fin d, c i • (b i).val.2.2.1.2 := by
      conv_lhs => rw [hx_eq]
      simp only [Prod.snd_sum, AddSubmonoidClass.coe_finset_sum,
        Prod.smul_snd, SetLike.val_smul]
    rw [h3]
    exact hrel_sum D.m₃ (fun i => (b i).val.2.2.1.2) ξ₃b hξ₃b
  -- Expand the box quadratic form in the orthonormal basis `b`
  have hbox_expand :
      (∑ i : Fin D.C₁.n, (x.1.1.1 i) ^ 2) +
        (∫ z in boxM M₀, D.m₁.stage.includeData.1.raw.floerMetric (z 1)
          (floerPoint D.m₁.stage.map z) (ξ₁ z) (ξ₁ z)) +
      (∑ i : Fin D.C₂.n, (x.2.1.1.1 i) ^ 2) +
        (∫ z in boxM M₀, D.m₂.stage.includeData.1.raw.floerMetric (z 1)
          (floerPoint D.m₂.stage.map z) (ξ₂ z) (ξ₂ z)) +
      (∑ i : Fin D.C₃.n, (x.2.2.1.1 i) ^ 2) +
        (∫ z in boxM M₀, D.m₃.stage.includeData.1.raw.floerMetric (z 1)
          (floerPoint D.m₃.stage.map z) (ξ₃ z) (ξ₃ z)) =
      (tripleL2Norm D x) ^ 2 + ∑ i : Fin d, ∑ j : Fin d, c i * c j * entryDiff M₀ i j := by
    have ha1 := aux_quad_expand c x.1.1.1 (fun i => (b i).val.1.1.1) (by
      conv_lhs => rw [hx_eq]
      simp only [Prod.fst_sum, AddSubmonoidClass.coe_finset_sum, Prod.smul_fst, SetLike.val_smul])
    have ha2 := aux_quad_expand c x.2.1.1.1 (fun i => (b i).val.2.1.1.1) (by
      conv_lhs => rw [hx_eq]
      simp only [Prod.snd_sum, Prod.fst_sum, AddSubmonoidClass.coe_finset_sum, Prod.smul_snd,
        Prod.smul_fst, SetLike.val_smul])
    have ha3 := aux_quad_expand c x.2.2.1.1 (fun i => (b i).val.2.2.1.1) (by
      conv_lhs => rw [hx_eq]
      simp only [Prod.snd_sum, Prod.fst_sum, AddSubmonoidClass.coe_finset_sum, Prod.smul_snd,
        Prod.smul_fst, SetLike.val_smul])
    have hi1 := int_quad_expand c M₀ D.m₁ (fun i => (b i).val.1.1.2) ξ₁b hξ₁b
    have hi2 := int_quad_expand c M₀ D.m₂ (fun i => (b i).val.2.1.1.2) ξ₂b hξ₂b
    have hi3 := int_quad_expand c M₀ D.m₃ (fun i => (b i).val.2.2.1.2) ξ₃b hξ₃b
    have hK_exp : (tripleL2Norm D x) ^ 2 =
        ∑ i : Fin d, ∑ j : Fin d, c i * c j * innerK (b i).val (b j).val := by
      rw [hnorm_sq]
      refine Finset.sum_congr rfl fun i _ => ?_
      have horth : ∀ j : Fin d, innerK (b i).val (b j).val = if i = j then 1 else 0 := fun j => by
        change @inner ℝ (KerWrap D.K) _ (b i) (b j) = if i = j then 1 else 0
        exact (orthonormal_iff_ite.mp b.orthonormal) i j
      simp only [horth, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        sq]
    rw [ha1, ha2, ha3, hi1, hi2, hi3, hK_exp]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    dsimp only [entryDiff]
    ring
  -- Bound the error sum by `(7 / 16) * (tripleL2Norm D x) ^ 2`
  have herr_le : |∑ i : Fin d, ∑ j : Fin d, c i * c j * entryDiff M₀ i j| ≤
      (7 / 16 : ℝ) * (tripleL2Norm D x) ^ 2 := by
    have hci : ∀ i : Fin d, |c i| ≤ tripleL2Norm D x := fun i => by
      have hsq : (c i) ^ 2 ≤ (tripleL2Norm D x) ^ 2 := by
        rw [hnorm_sq]
        exact Finset.single_le_sum (fun j _ => sq_nonneg (c j)) (Finset.mem_univ i)
      exact (abs_le_of_sq_le_sq' (by nlinarith [Real.sqrt_nonneg (stabilizedL2NormSq D.m₁ D.C₁.n x.1.1 +
        stabilizedL2NormSq D.m₂ D.C₂.n x.2.1.1 + stabilizedL2NormSq D.m₃ D.C₃.n x.2.2.1)])
        (Real.sqrt_nonneg _)).2.trans le_rfl |> fun _ => by
          have hnn : 0 ≤ tripleL2Norm D x := Real.sqrt_nonneg _
          nlinarith [sq_abs (c i), abs_nonneg (c i)]
    calc |∑ i : Fin d, ∑ j : Fin d, c i * c j * entryDiff M₀ i j|
        ≤ ∑ i : Fin d, |∑ j : Fin d, c i * c j * entryDiff M₀ i j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin d, ∑ j : Fin d, |c i * c j * entryDiff M₀ i j| :=
          Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin d, ∑ j : Fin d, (tripleL2Norm D x) ^ 2 * |entryDiff M₀ i j| := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul, abs_mul]
          have hmul : |c i| * |c j| ≤ (tripleL2Norm D x) ^ 2 := by
            rw [sq]
            exact mul_le_mul (hci i) (hci j) (abs_nonneg _) (Real.sqrt_nonneg _)
          exact mul_le_mul_of_nonneg_right hmul (abs_nonneg _)
      _ = (tripleL2Norm D x) ^ 2 * ∑ i : Fin d, ∑ j : Fin d, |entryDiff M₀ i j| := by
          simp_rw [← Finset.mul_sum]
      _ ≤ (tripleL2Norm D x) ^ 2 * (7 / 16 : ℝ) :=
          mul_le_mul_of_nonneg_left hbound (sq_nonneg _)
      _ = (7 / 16 : ℝ) * (tripleL2Norm D x) ^ 2 := mul_comm _ _
  have hge := tripleGluedInner_G_ge_box_sum F τ M₀ hgap₁₂ hgap₂₃ x ξ₁ ξ₂ ξ₃ hξ₁ hξ₂ hξ₃
  rw [hbox_expand] at hge
  set A : ℝ := tripleL2Norm D x
  set B : ℝ := gluedL2Norm (F.inner τ) (F.G τ x)
  have hsq_bound : ((3 / 4 : ℝ) * A) ^ 2 ≤ B ^ 2 := by
    have hBsq : tripleGluedInner F τ (F.G τ x) (F.G τ x) = B ^ 2 :=
      tripleGluedInner_self_eq_sq F τ (F.G τ x)
    rw [hBsq] at hge
    have h1 := neg_abs_le (∑ i : Fin d, ∑ j : Fin d, c i * c j * entryDiff M₀ i j)
    nlinarith
  have hnn1 : 0 ≤ (3 / 4 : ℝ) * A := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have hnn2 : 0 ≤ B := Real.sqrt_nonneg _
  nlinarith [sq_nonneg (B - (3 / 4 : ℝ) * A)]

end TripleBoxLower

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear

end
