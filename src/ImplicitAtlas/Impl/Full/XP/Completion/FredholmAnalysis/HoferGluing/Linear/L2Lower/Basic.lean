import ImplicitAtlas.Specs.Full.EL.FloerGluingLinearSplit

/-!
# Uniform `L²` lower bound on preglued stabilized kernel elements ([FH93, Prop. 9])

We prove `FloerGluingLinearL2Lower`: for fixed matching Floer data `(m₁, m₂)`, tube `A`,
compactly supported stabilizations `(C₁, C₂)`, and positive-definite auxiliary inner product `I`,
there exist `c > 0` and `L₀` such that for every `L ≥ L₀`, every pregluing diagram `d` with
`d.IsPregluing A L` and `d.L2Sub = ⊤`, and every canonical auxiliary identification `e`,
`c * ‖x‖ ^ 2 ≤ gluedL2NormSq d hL2 I (d.preglueKernel e C₁.L C₂.L x)` for all
`x ∈ stabilizedKernel m₁.op C₁.L × stabilizedKernel m₂.op C₂.L`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.L2Lower

open MeasureTheory Filter Topology
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.FamilyDet
open ImplicitAtlas.Full.AN (FloerTime)

/-! ### 1. Abstract finite-dimensional quadratic lower bound -/

section QuadraticLowerBound

variable {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]

private theorem bilin_continuous (B : K →ₗ[ℝ] K →ₗ[ℝ] ℝ) :
    Continuous (fun x : K => B x x) := by
  let rdim := Module.finrank ℝ K
  let b : Basis (Fin rdim) ℝ K := Module.finBasis ℝ K
  have hformula : (fun x : K => B x x) = fun x : K =>
      ∑ i : Fin rdim, ∑ j : Fin rdim,
        ((b.repr x i) * (b.repr x j)) * B (b i) (b j) := by
    ext x
    conv_lhs => rw [← b.sum_repr x]
    rw [map_sum B, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [_root_.map_smul B, LinearMap.smul_apply, _root_.map_smul, smul_eq_mul, smul_eq_mul]
    ring
  rw [hformula]
  refine continuous_finset_sum Finset.univ fun i _ =>
    continuous_finset_sum Finset.univ fun j _ => ?_
  have hci : Continuous (fun x : K => b.repr x i) :=
    ((Finsupp.lapply i).comp b.repr.toLinearMap).continuous_of_finiteDimensional
  have hcj : Continuous (fun x : K => b.repr x j) :=
    ((Finsupp.lapply j).comp b.repr.toLinearMap).continuous_of_finiteDimensional
  exact (hci.mul hcj).mul continuous_const

private def bilinNullSubmodule (B : K →ₗ[ℝ] K →ₗ[ℝ] ℝ)
    (hSymm : ∀ x y, B x y = B y x) (hNonneg : ∀ x, 0 ≤ B x x) : Submodule ℝ K where
  carrier := {x : K | B x x = 0}
  zero_mem' := by simp only [Set.mem_setOf_eq, map_zero, LinearMap.zero_apply]
  add_mem' := fun {x y} hx hy => by
    change B x x = 0 at hx
    change B y y = 0 at hy
    change B (x + y) (x + y) = 0
    have hpara : B (x + y) (x + y) + B (x - y) (x - y) = 2 * B x x + 2 * B y y := by
      rw [map_add B, LinearMap.add_apply, map_add, map_add,
        map_sub B, LinearMap.sub_apply, map_sub, map_sub, hSymm y x]
      ring
    have h1 := hNonneg (x + y)
    have h2 := hNonneg (x - y)
    linarith
  smul_mem' := fun a {x} hx => by
    change B x x = 0 at hx
    change B (a • x) (a • x) = 0
    rw [_root_.map_smul B, LinearMap.smul_apply, _root_.map_smul, smul_eq_mul, smul_eq_mul, hx]
    ring

private theorem exists_uniform_lower_bound_of_mono_bilin
    (B : ℕ → K →ₗ[ℝ] K →ₗ[ℝ] ℝ)
    (hSymm : ∀ M x y, B M x y = B M y x)
    (hNonneg : ∀ M x, 0 ≤ B M x x)
    (hMono : ∀ {M₁ M₂ : ℕ}, M₁ ≤ M₂ → ∀ x, B M₁ x x ≤ B M₂ x x)
    (hTriv : ∀ x : K, (∀ M : ℕ, B M x x = 0) → x = 0) :
    ∃ (c : ℝ) (M₀ : ℕ), 0 < c ∧ ∀ x : K, c * ‖x‖ ^ 2 ≤ B M₀ x x := by
  haveI : ProperSpace K := FiniteDimensional.proper ℝ K
  let Z : ℕ → Submodule ℝ K := fun M => bilinNullSubmodule (B M) (hSymm M) (hNonneg M)
  have hZ_anti : ∀ {M₁ M₂ : ℕ}, M₁ ≤ M₂ → Z M₂ ≤ Z M₁ := by
    intro M₁ M₂ hle x hx
    change B M₁ x x = 0
    change B M₂ x x = 0 at hx
    have h1 := hNonneg M₁ x
    have h2 := hMono hle x
    linarith
  have hRangeNe : (Set.range (fun M : ℕ => Module.finrank ℝ (Z M))).Nonempty :=
    ⟨Module.finrank ℝ (Z 0), 0, rfl⟩
  obtain ⟨M₀, hM₀_eq⟩ := Nat.sInf_mem hRangeNe
  dsimp only at hM₀_eq
  have hM₀_min : ∀ M : ℕ, Module.finrank ℝ (Z M₀) ≤ Module.finrank ℝ (Z M) := fun M => by
    rw [hM₀_eq]
    exact Nat.sInf_le ⟨M, rfl⟩
  have hPos : ∀ x : K, x ≠ 0 → 0 < B M₀ x x := by
    intro x hxne
    rcases lt_or_eq_of_le (hNonneg M₀ x) with hpos | hzero
    · exact hpos
    · exfalso
      have hxM₀ : x ∈ Z M₀ := hzero.symm
      apply hxne
      refine hTriv x fun M => ?_
      rcases le_total M M₀ with hle | hle
      · exact hZ_anti hle hxM₀
      · have hsub : Z M ≤ Z M₀ := hZ_anti hle
        have heq : Z M = Z M₀ :=
          Submodule.eq_of_le_of_finrank_eq hsub
            (le_antisymm (Submodule.finrank_mono hsub) (hM₀_min M))
        rw [← heq] at hxM₀
        exact hxM₀
  have hQ_smul : ∀ (a : ℝ) (x : K), B M₀ (a • x) (a • x) = a ^ 2 * B M₀ x x := by
    intro a x
    rw [_root_.map_smul (B M₀), LinearMap.smul_apply, _root_.map_smul, smul_eq_mul, smul_eq_mul]
    ring
  by_cases hne : (Metric.sphere (0 : K) 1).Nonempty
  · obtain ⟨x₀, hx₀_mem, hx₀_min⟩ :=
      (isCompact_sphere (0 : K) 1).exists_isMinOn hne (bilin_continuous (B M₀)).continuousOn
    have hx₀_norm : ‖x₀‖ = 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using hx₀_mem
    have hx₀_ne : x₀ ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hx₀_norm
      exact zero_ne_one hx₀_norm
    refine ⟨B M₀ x₀ x₀, M₀, hPos x₀ hx₀_ne, fun x => ?_⟩
    by_cases hx : x = 0
    · rw [hx, norm_zero, zero_pow (by norm_num), mul_zero]
      exact hNonneg M₀ 0
    · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let u : K := (‖x‖⁻¹ : ℝ) • x
      have hu_mem : u ∈ Metric.sphere (0 : K) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hnx.le), inv_mul_cancel₀ hnx.ne']
      have hle : B M₀ x₀ x₀ ≤ B M₀ u u := hx₀_min hu_mem
      rw [hQ_smul] at hle
      have hsq : 0 < ‖x‖ ^ 2 := sq_pos_of_pos hnx
      have hmul := mul_le_mul_of_nonneg_right hle hsq.le
      have hcancel : (‖x‖⁻¹) ^ 2 * B M₀ x x * ‖x‖ ^ 2 = B M₀ x x := by
        field_simp [hnx.ne']
      linarith
  · refine ⟨1, M₀, zero_lt_one, fun x => ?_⟩
    have hx : x = 0 := by
      by_contra hxne
      have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hxne
      apply hne
      refine ⟨(‖x‖⁻¹ : ℝ) • x, ?_⟩
      rw [Metric.mem_sphere, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hnx.le), inv_mul_cancel₀ hnx.ne']
    rw [hx, norm_zero, zero_pow (by norm_num), mul_zero]
    exact hNonneg M₀ 0

end QuadraticLowerBound

/-! ### 2. Cutoff, coordinate shifts, and periodic a.e. vanishing -/

private theorem floerCut_eq_one_of_two_le {x : ℝ} (hx : 2 ≤ x) : floerCut x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private theorem floerCut_eq_zero_of_le_one {x : ℝ} (hx : x ≤ 1) : floerCut x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private def strip : Set PlaneCoord :=
  {y : PlaneCoord | 0 ≤ y 0 ∧ y 0 < 1}

private def box (M : ℕ) : Set PlaneCoord :=
  {y : PlaneCoord | 0 ≤ y 0 ∧ y 0 < 1 ∧ -(M : ℝ) ≤ y 1 ∧ y 1 ≤ (M : ℝ)}

private def shiftVec (L : ℝ) : PlaneCoord := !₂[0, -L]

private def shiftedBoxPos (L : ℝ) (M : ℕ) : Set PlaneCoord :=
  {y : PlaneCoord | y + shiftVec L ∈ box M}

private def shiftedBoxNeg (L : ℝ) (M : ℕ) : Set PlaneCoord :=
  {y : PlaneCoord | y + (-shiftVec L) ∈ box M}

private theorem shiftVec_zero (L : ℝ) : (shiftVec L) 0 = 0 := by
  change (![0, -L] : Fin 2 → ℝ) 0 = 0
  rfl

private theorem shiftVec_one (L : ℝ) : (shiftVec L) 1 = -L := by
  change (![0, -L] : Fin 2 → ℝ) 1 = -L
  rfl

private theorem add_shiftVec_zero (y : PlaneCoord) (L : ℝ) : (y + shiftVec L) 0 = y 0 := by
  rw [PiLp.add_apply, shiftVec_zero, add_zero]

private theorem add_shiftVec_one (y : PlaneCoord) (L : ℝ) : (y + shiftVec L) 1 = y 1 - L := by
  rw [PiLp.add_apply, shiftVec_one, sub_eq_add_neg]

private theorem add_neg_shiftVec_zero (y : PlaneCoord) (L : ℝ) : (y + -shiftVec L) 0 = y 0 := by
  rw [PiLp.add_apply, PiLp.neg_apply, shiftVec_zero, neg_zero, add_zero]

private theorem add_neg_shiftVec_one (y : PlaneCoord) (L : ℝ) : (y + -shiftVec L) 1 = y 1 + L := by
  rw [PiLp.add_apply, PiLp.neg_apply, shiftVec_one, neg_neg]

private theorem sub_shiftVec_eq (y : PlaneCoord) (L : ℝ) : y - shiftVec L = y + -shiftVec L :=
  sub_eq_add_neg y (shiftVec L)

private theorem planeDir_zero_apply_zero : (planeDir 0) 0 = 1 := by
  simp only [planeDir, EuclideanSpace.single_apply, ite_true]

private theorem measurable_coord (i : Fin 2) : Measurable (fun y : PlaneCoord => y i) :=
  (EuclideanSpace.proj i).continuous.measurable

private theorem measurableSet_strip : MeasurableSet strip :=
  (measurableSet_le measurable_const (measurable_coord 0)).inter
    (measurableSet_lt (measurable_coord 0) measurable_const)

private theorem measurableSet_box (M : ℕ) : MeasurableSet (box M) :=
  (measurableSet_le measurable_const (measurable_coord 0)).inter
    ((measurableSet_lt (measurable_coord 0) measurable_const).inter
      ((measurableSet_le measurable_const (measurable_coord 1)).inter
        (measurableSet_le (measurable_coord 1) measurable_const)))

private theorem measurableSet_shiftedBoxPos (L : ℝ) (M : ℕ) :
    MeasurableSet (shiftedBoxPos L M) :=
  (measurableSet_box M).preimage (measurable_id.add_const (shiftVec L))

private theorem measurableSet_shiftedBoxNeg (L : ℝ) (M : ℕ) :
    MeasurableSet (shiftedBoxNeg L M) :=
  (measurableSet_box M).preimage (measurable_id.add_const (-shiftVec L))

private theorem shiftedBoxPos_subset_strip (L : ℝ) (M : ℕ) : shiftedBoxPos L M ⊆ strip := by
  intro y hy
  change 0 ≤ (y + shiftVec L) 0 ∧ (y + shiftVec L) 0 < 1 ∧
    -(M : ℝ) ≤ (y + shiftVec L) 1 ∧ (y + shiftVec L) 1 ≤ (M : ℝ) at hy
  rw [add_shiftVec_zero] at hy
  exact ⟨hy.1, hy.2.1⟩

private theorem shiftedBoxNeg_subset_strip (L : ℝ) (M : ℕ) : shiftedBoxNeg L M ⊆ strip := by
  intro y hy
  change 0 ≤ (y + -shiftVec L) 0 ∧ (y + -shiftVec L) 0 < 1 ∧
    -(M : ℝ) ≤ (y + -shiftVec L) 1 ∧ (y + -shiftVec L) 1 ≤ (M : ℝ) at hy
  rw [add_neg_shiftVec_zero] at hy
  exact ⟨hy.1, hy.2.1⟩

private theorem two_le_of_mem_shiftedBoxPos {L : ℝ} {M : ℕ} (hML : (M : ℝ) + 2 ≤ L)
    {y : PlaneCoord} (hy : y ∈ shiftedBoxPos L M) : 2 ≤ y 1 := by
  change 0 ≤ (y + shiftVec L) 0 ∧ (y + shiftVec L) 0 < 1 ∧
    -(M : ℝ) ≤ (y + shiftVec L) 1 ∧ (y + shiftVec L) 1 ≤ (M : ℝ) at hy
  have h := hy.2.2.1
  rw [add_shiftVec_one] at h
  linarith

private theorem le_neg_two_of_mem_shiftedBoxNeg {L : ℝ} {M : ℕ} (hML : (M : ℝ) + 2 ≤ L)
    {y : PlaneCoord} (hy : y ∈ shiftedBoxNeg L M) : y 1 ≤ -2 := by
  change 0 ≤ (y + -shiftVec L) 0 ∧ (y + -shiftVec L) 0 < 1 ∧
    -(M : ℝ) ≤ (y + -shiftVec L) 1 ∧ (y + -shiftVec L) 1 ≤ (M : ℝ) at hy
  have h := hy.2.2.2
  rw [add_neg_shiftVec_one] at h
  linarith

private theorem disjoint_shiftedBox {L : ℝ} {M : ℕ} (hML : (M : ℝ) + 2 ≤ L) :
    Disjoint (shiftedBoxPos L M) (shiftedBoxNeg L M) := by
  rw [Set.disjoint_left]
  intro y hy1 hy2
  have h1 := two_le_of_mem_shiftedBoxPos hML hy1
  have h2 := le_neg_two_of_mem_shiftedBoxNeg hML hy2
  linarith

private theorem box_mono {M₁ M₂ : ℕ} (h : M₁ ≤ M₂) : box M₁ ⊆ box M₂ := by
  intro y hy
  have hM : (M₁ : ℝ) ≤ (M₂ : ℝ) := Nat.cast_le.mpr h
  exact ⟨hy.1, hy.2.1, by linarith [hy.2.2.1], by linarith [hy.2.2.2]⟩

private theorem iUnion_box : (⋃ M : ℕ, box M) = strip := by
  ext y
  simp only [Set.mem_iUnion, box, strip, Set.mem_setOf_eq]
  constructor
  · rintro ⟨M, h0, h1, _, _⟩
    exact ⟨h0, h1⟩
  · rintro ⟨h0, h1⟩
    obtain ⟨M, hM⟩ := exists_nat_ge |y 1|
    refine ⟨M, h0, h1, ?_, ?_⟩
    · linarith [(abs_le.mp hM).1]
    · linarith [(abs_le.mp hM).2]

private theorem ae_zero_on_strip_of_box {α : Type*} [Zero α] {f : PlaneCoord → α}
    (h : ∀ M : ℕ, ∀ᵐ y ∂(volume.restrict (box M)), f y = 0) :
    ∀ᵐ y ∂(volume.restrict strip), f y = 0 := by
  rw [← iUnion_box, ae_restrict_iUnion_iff]
  exact h

private theorem isPeriodicAE_shift_nat {α : Type*} {f : PlaneCoord → α}
    (hf : IsPeriodicAE f) : ∀ n : ℕ, ∀ᵐ y : PlaneCoord, f (y + (n : ℝ) • planeDir 0) = f y
  | 0 => Filter.Eventually.of_forall fun y => by simp only [Nat.cast_zero, zero_smul, add_zero]
  | n + 1 => by
      have ih := isPeriodicAE_shift_nat hf n
      have hmp : MeasurePreserving (fun y : PlaneCoord => y + (n : ℝ) • planeDir 0) volume volume :=
        measurePreserving_add_right volume ((n : ℝ) • planeDir 0)
      have h1 : ∀ᵐ y : PlaneCoord,
          f ((y + (n : ℝ) • planeDir 0) + planeDir 0) = f (y + (n : ℝ) • planeDir 0) :=
        hmp.quasiMeasurePreserving.ae hf
      filter_upwards [ih, h1] with y hy1 hy2
      have hvec : y + ((n + 1 : ℕ) : ℝ) • planeDir 0 = (y + (n : ℝ) • planeDir 0) + planeDir 0 := by
        rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul, add_assoc]
      rw [hvec, hy2, hy1]

private theorem isPeriodicAE_shift_int {α : Type*} {f : PlaneCoord → α}
    (hf : IsPeriodicAE f) (k : ℤ) :
    ∀ᵐ y : PlaneCoord, f (y + (k : ℝ) • planeDir 0) = f y := by
  cases k with
  | ofNat n =>
      simpa only [Int.ofNat_eq_coe, Int.cast_natCast] using isPeriodicAE_shift_nat hf n
  | negSucc n =>
      have hn := isPeriodicAE_shift_nat hf (n + 1)
      have hmp : MeasurePreserving
          (fun y : PlaneCoord => y + (Int.negSucc n : ℝ) • planeDir 0) volume volume :=
        measurePreserving_add_right volume ((Int.negSucc n : ℝ) • planeDir 0)
      have h1 := hmp.quasiMeasurePreserving.ae hn
      filter_upwards [h1] with y hy
      have hvec : (y + (Int.negSucc n : ℝ) • planeDir 0) + ((n + 1 : ℕ) : ℝ) • planeDir 0 = y := by
        rw [add_assoc, ← add_smul, Int.cast_negSucc, neg_add_cancel, zero_smul, add_zero]
      rw [hvec] at hy
      exact hy.symm

private theorem ae_eq_zero_of_isPeriodicAE_of_strip {α : Type*} [Zero α] {f : PlaneCoord → α}
    (hper : IsPeriodicAE f) (hstrip : ∀ᵐ y ∂(volume.restrict strip), f y = 0) :
    AEEqOnPlane f 0 := by
  have hstrip_null : volume ({z : PlaneCoord | f z ≠ 0} ∩ strip) = 0 := by
    have h := ae_iff.mp hstrip
    rwa [Measure.restrict_apply' measurableSet_strip] at h
  let S : ℤ → Set PlaneCoord := fun k => {y : PlaneCoord | (k : ℝ) ≤ y 0 ∧ y 0 < (k : ℝ) + 1}
  have hS_null : ∀ k : ℤ, volume ({y : PlaneCoord | f y ≠ 0} ∩ S k) = 0 := by
    intro k
    let v : PlaneCoord := ((-k : ℤ) : ℝ) • planeDir 0
    have hmp : MeasurePreserving (fun y : PlaneCoord => y + v) volume volume :=
      measurePreserving_add_right volume v
    have hshift_null : volume ({y : PlaneCoord | f (y + v) ≠ 0} ∩ S k) = 0 := by
      refine measure_mono_null ?_ (hmp.quasiMeasurePreserving.preimage_null hstrip_null)
      intro y hy
      have h0 : (y + v) 0 = y 0 - (k : ℝ) := by
        simp only [v, PiLp.add_apply, PiLp.smul_apply, planeDir_zero_apply_zero, smul_eq_mul,
          mul_one, Int.cast_neg]
        ring
      exact ⟨hy.1, by linarith [hy.2.1], by linarith [hy.2.2]⟩
    have hper_null : volume {y : PlaneCoord | f (y + v) ≠ f y} = 0 :=
      ae_iff.mp (isPeriodicAE_shift_int hper (-k))
    refine measure_mono_null ?_ (measure_union_null hshift_null hper_null)
    intro y hy
    by_cases heq : f (y + v) = f y
    · left
      refine ⟨?_, hy.2⟩
      show f (y + v) ≠ 0
      rw [heq]
      exact hy.1
    · right
      exact heq
  change ∀ᵐ y : PlaneCoord, f y = 0
  rw [ae_iff]
  refine measure_mono_null ?_ (measure_iUnion_null hS_null)
  intro y hy
  exact Set.mem_iUnion.mpr ⟨⌊y 0⌋, hy, Int.floor_le (y 0), Int.lt_floor_add_one (y 0)⟩

/-! ### 3. Realization and `floerMetric` algebraic lemmas -/

private theorem source_rel_zero {x : FloerOperatorDatum} {W : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] (ms : FloerSourceModel x W) :
    ms.rel 0 0 := by
  obtain ⟨ξ, hξ⟩ := ms.isRealization.exists_rep 0
  have h := ms.isRealization.rel_smul 0 0 ξ hξ
  simpa only [zero_smul] using h

private theorem source_zero_mem_carrier {x : FloerOperatorDatum} {W : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] (ms : FloerSourceModel x W) :
    (0 : FloerAlong x.raw) ∈ ms.choice.sourceCarrier :=
  ms.isRealization.rep_mem 0 0 (source_rel_zero ms)

private theorem source_rel_finset_sum {x : FloerOperatorDatum} {W : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] (ms : FloerSourceModel x W)
    {ι : Type*} (s : Finset ι) (w : ι → W) (ξ : ι → FloerAlong x.raw)
    (h : ∀ i ∈ s, ms.rel (w i) (ξ i)) :
    ms.rel (∑ i ∈ s, w i) (∑ i ∈ s, ξ i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact source_rel_zero ms
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact ms.isRealization.rel_add _ _ _ _
        (h a (Finset.mem_insert_self a s))
        (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

private theorem source_eq_zero_of_ae_zero {x : FloerOperatorDatum} {W : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] (ms : FloerSourceModel x W)
    {w : W} {ξ : FloerAlong x.raw} (h : ms.rel w ξ) (h0 : AEEqOnPlane ξ 0) :
    w = 0 :=
  ms.rel_injective (ms.ae_rep w ξ 0 h h0 (source_zero_mem_carrier ms)) (source_rel_zero ms)

private theorem floerMetric_nonneg (F : FloerCylinderInput) (s : ℝ) (x : F.target.M)
    (v : F.target.E) : 0 ≤ F.floerMetric s x v v := by
  by_cases hv : v = 0
  · subst hv
    simp only [FloerCylinderInput.floerMetric, map_zero, LinearMap.zero_apply, le_refl]
  · exact (F.floerMetric_pos s x v hv).le

private theorem floerMetric_eq_zero_iff (F : FloerCylinderInput) (s : ℝ) (x : F.target.M)
    (v : F.target.E) : F.floerMetric s x v v = 0 ↔ v = 0 := by
  constructor
  · intro h
    by_contra hv
    exact (ne_of_gt (F.floerMetric_pos s x v hv)) h
  · rintro rfl
    simp only [FloerCylinderInput.floerMetric, map_zero, LinearMap.zero_apply]

private theorem floerMetric_add_left (F : FloerCylinderInput) (s : ℝ) (x : F.target.M)
    (u v w : F.target.E) :
    F.floerMetric s x (u + v) w = F.floerMetric s x u w + F.floerMetric s x v w := by
  simp only [FloerCylinderInput.floerMetric, map_add, LinearMap.add_apply]

private theorem floerMetric_smul_left (F : FloerCylinderInput) (s : ℝ) (x : F.target.M)
    (a : ℝ) (v w : F.target.E) :
    F.floerMetric s x (a • v) w = a * F.floerMetric s x v w := by
  simp only [FloerCylinderInput.floerMetric, _root_.map_smul, LinearMap.smul_apply, smul_eq_mul]

private theorem floerMetric_add_right (F : FloerCylinderInput) (s : ℝ) (x : F.target.M)
    (u v w : F.target.E) :
    F.floerMetric s x u (v + w) = F.floerMetric s x u v + F.floerMetric s x u w := by
  simp only [FloerCylinderInput.floerMetric, map_add]

private theorem floerMetric_smul_right (F : FloerCylinderInput) (s : ℝ) (x : F.target.M)
    (a : ℝ) (v w : F.target.E) :
    F.floerMetric s x v (a • w) = a * F.floerMetric s x v w := by
  simp only [FloerCylinderInput.floerMetric, _root_.map_smul, smul_eq_mul]

/-! ### 4. Translating `d.inner` onto `box M` for pregluing diagrams -/

section GluingBoxes

variable {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
variable {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}

private def metricPair₁ (m₁ : FloerModelledDatum T p q k δ)
    (ξ ξ' : PlaneCoord → T.E) (z : PlaneCoord) : ℝ :=
  m₁.stage.includeData.1.raw.floerMetric (z 1) (floerPoint m₁.stage.map z) (ξ z) (ξ' z)

private def metricPair₂ (m₂ : FloerModelledDatum T q r k δ)
    (ξ ξ' : PlaneCoord → T.E) (z : PlaneCoord) : ℝ :=
  m₂.stage.includeData.1.raw.floerMetric (z 1) (floerPoint m₂.stage.map z) (ξ z) (ξ' z)

private def metricPairG (d : FloerGluingDiagram m₁ m₂)
    (ζ ζ' : PlaneCoord → T.E) (y : PlaneCoord) : ℝ :=
  d.glued.stage.includeData.1.raw.floerMetric (y 1) (floerPoint d.glued.stage.map y) (ζ y) (ζ' y)

private theorem preglue_pos_eq_and_integrable
    {A : FloerTube q} {L : ℝ} {M : ℕ}
    (d : FloerGluingDiagram m₁ m₂) (hd : d.IsPregluing A L) (hL2 : d.L2Sub = ⊤)
    (hML : (M : ℝ) + 2 ≤ L)
    {w₁ w₁' : m₁.W} {w₂ w₂' : m₂.W}
    {ξ₁ ξ₁' : PlaneCoord → T.E} {ξ₂ ξ₂' : PlaneCoord → T.E}
    {ζ ζ' : PlaneCoord → T.E}
    (hζ : d.glued.src.rel (d.preglue (w₁, w₂)) ζ)
    (hζ_ae : AEEqOnPlane ζ (fun y =>
      floerCut (y 1) • ξ₁ (y + d.shift) + floerCut (-(y 1)) • ξ₂ (y - d.shift)))
    (hζ' : d.glued.src.rel (d.preglue (w₁', w₂')) ζ')
    (hζ'_ae : AEEqOnPlane ζ' (fun y =>
      floerCut (y 1) • ξ₁' (y + d.shift) + floerCut (-(y 1)) • ξ₂' (y - d.shift))) :
    IntegrableOn (metricPair₁ m₁ ξ₁ ξ₁') (box M) volume ∧
    (∫ y in shiftedBoxPos L M, metricPairG d ζ ζ' y) =
      ∫ z in box M, metricPair₁ m₁ ξ₁ ξ₁' z := by
  have hIntStrip : IntegrableOn (metricPairG d ζ ζ') strip volume :=
    (d.inner_l2 _ _ ζ ζ' (hL2.symm ▸ Submodule.mem_top) (hL2.symm ▸ Submodule.mem_top) hζ hζ').1
  have hIntPos : IntegrableOn (metricPairG d ζ ζ') (shiftedBoxPos L M) volume :=
    hIntStrip.mono_set (shiftedBoxPos_subset_strip L M)
  have hshift : d.shift = shiftVec L := hd.1
  have hae : ∀ᵐ y ∂(volume.restrict (shiftedBoxPos L M)),
      metricPairG d ζ ζ' y = metricPair₁ m₁ ξ₁ ξ₁' (y + shiftVec L) := by
    have h1 := ae_restrict_of_ae (s := shiftedBoxPos L M) hζ_ae
    have h2 := ae_restrict_of_ae (s := shiftedBoxPos L M) hζ'_ae
    have hmem : ∀ᵐ y ∂(volume.restrict (shiftedBoxPos L M)), y ∈ shiftedBoxPos L M :=
      ae_restrict_mem (measurableSet_shiftedBoxPos L M)
    filter_upwards [h1, h2, hmem] with y hy1 hy2 hymem
    have hy2le : 2 ≤ y 1 := two_le_of_mem_shiftedBoxPos hML hymem
    have hc1 : floerCut (y 1) = 1 := floerCut_eq_one_of_two_le hy2le
    have hc2 : floerCut (-(y 1)) = 0 := floerCut_eq_zero_of_le_one (by linarith)
    have hζy : ζ y = ξ₁ (y + shiftVec L) := by
      rw [hy1, hshift, hc1, hc2, one_smul, zero_smul, add_zero]
    have hζ'y : ζ' y = ξ₁' (y + shiftVec L) := by
      rw [hy2, hshift, hc1, hc2, one_smul, zero_smul, add_zero]
    have hJ : d.glued.stage.path.J (y 1) = m₁.stage.path.J (y 1 - L) :=
      (hd.2.2.2.1 (y 1) (by linarith)).2
    have hpt : floerPoint d.glued.stage.map y = floerPoint m₁.stage.map (y + shiftVec L) := by
      unfold floerPoint
      rw [add_shiftVec_zero, add_shiftVec_one]
      exact hd.2.2.2.2.2.1 (y 0 : FloerTime) (y 1) (by linarith)
    unfold metricPairG metricPair₁ FloerCylinderInput.floerMetric
    change T.σ.omega (floerPoint d.glued.stage.map y) (ζ y)
        ((d.glued.stage.path.J (y 1)).endo (floerPoint d.glued.stage.map y) (ζ' y)) =
      T.σ.omega (floerPoint m₁.stage.map (y + shiftVec L)) (ξ₁ (y + shiftVec L))
        ((m₁.stage.path.J ((y + shiftVec L) 1)).endo (floerPoint m₁.stage.map (y + shiftVec L))
          (ξ₁' (y + shiftVec L)))
    rw [hζy, hζ'y, hpt, hJ, add_shiftVec_one]
  let e : PlaneCoord ≃ᵐ PlaneCoord := MeasurableEquiv.addRight (shiftVec L)
  have hmp : MeasurePreserving e volume volume := measurePreserving_add_right volume (shiftVec L)
  have hIntComp : IntegrableOn (fun y => metricPair₁ m₁ ξ₁ ξ₁' (e y)) (e ⁻¹' box M) volume :=
    hIntPos.congr_fun_ae hae
  have hIntBox : IntegrableOn (metricPair₁ m₁ ξ₁ ξ₁') (box M) volume :=
    (hmp.integrableOn_comp_preimage e.measurableEmbedding).mp hIntComp
  have hEq : (∫ y in shiftedBoxPos L M, metricPairG d ζ ζ' y) =
      ∫ z in box M, metricPair₁ m₁ ξ₁ ξ₁' z := by
    rw [setIntegral_congr_ae (measurableSet_shiftedBoxPos L M)
      ((ae_restrict_iff' (measurableSet_shiftedBoxPos L M)).mp hae)]
    exact hmp.setIntegral_preimage_emb e.measurableEmbedding (metricPair₁ m₁ ξ₁ ξ₁') (box M)
  exact ⟨hIntBox, hEq⟩

private theorem preglue_neg_eq_and_integrable
    {A : FloerTube q} {L : ℝ} {M : ℕ}
    (d : FloerGluingDiagram m₁ m₂) (hd : d.IsPregluing A L) (hL2 : d.L2Sub = ⊤)
    (hML : (M : ℝ) + 2 ≤ L)
    {w₁ w₁' : m₁.W} {w₂ w₂' : m₂.W}
    {ξ₁ ξ₁' : PlaneCoord → T.E} {ξ₂ ξ₂' : PlaneCoord → T.E}
    {ζ ζ' : PlaneCoord → T.E}
    (hζ : d.glued.src.rel (d.preglue (w₁, w₂)) ζ)
    (hζ_ae : AEEqOnPlane ζ (fun y =>
      floerCut (y 1) • ξ₁ (y + d.shift) + floerCut (-(y 1)) • ξ₂ (y - d.shift)))
    (hζ' : d.glued.src.rel (d.preglue (w₁', w₂')) ζ')
    (hζ'_ae : AEEqOnPlane ζ' (fun y =>
      floerCut (y 1) • ξ₁' (y + d.shift) + floerCut (-(y 1)) • ξ₂' (y - d.shift))) :
    IntegrableOn (metricPair₂ m₂ ξ₂ ξ₂') (box M) volume ∧
    (∫ y in shiftedBoxNeg L M, metricPairG d ζ ζ' y) =
      ∫ z in box M, metricPair₂ m₂ ξ₂ ξ₂' z := by
  have hIntStrip : IntegrableOn (metricPairG d ζ ζ') strip volume :=
    (d.inner_l2 _ _ ζ ζ' (hL2.symm ▸ Submodule.mem_top) (hL2.symm ▸ Submodule.mem_top) hζ hζ').1
  have hIntNeg : IntegrableOn (metricPairG d ζ ζ') (shiftedBoxNeg L M) volume :=
    hIntStrip.mono_set (shiftedBoxNeg_subset_strip L M)
  have hshift : d.shift = shiftVec L := hd.1
  have hae : ∀ᵐ y ∂(volume.restrict (shiftedBoxNeg L M)),
      metricPairG d ζ ζ' y = metricPair₂ m₂ ξ₂ ξ₂' (y + -shiftVec L) := by
    have h1 := ae_restrict_of_ae (s := shiftedBoxNeg L M) hζ_ae
    have h2 := ae_restrict_of_ae (s := shiftedBoxNeg L M) hζ'_ae
    have hmem : ∀ᵐ y ∂(volume.restrict (shiftedBoxNeg L M)), y ∈ shiftedBoxNeg L M :=
      ae_restrict_mem (measurableSet_shiftedBoxNeg L M)
    filter_upwards [h1, h2, hmem] with y hy1 hy2 hymem
    have hyle : y 1 ≤ -2 := le_neg_two_of_mem_shiftedBoxNeg hML hymem
    have hc1 : floerCut (y 1) = 0 := floerCut_eq_zero_of_le_one (by linarith)
    have hc2 : floerCut (-(y 1)) = 1 := floerCut_eq_one_of_two_le (by linarith)
    have hζy : ζ y = ξ₂ (y + -shiftVec L) := by
      rw [hy1, hshift, sub_shiftVec_eq, hc1, hc2, zero_smul, one_smul, zero_add]
    have hζ'y : ζ' y = ξ₂' (y + -shiftVec L) := by
      rw [hy2, hshift, sub_shiftVec_eq, hc1, hc2, zero_smul, one_smul, zero_add]
    have hJ : d.glued.stage.path.J (y 1) = m₂.stage.path.J (y 1 + L) :=
      (hd.2.2.2.2.1 (y 1) (by linarith)).2
    have hpt : floerPoint d.glued.stage.map y = floerPoint m₂.stage.map (y + -shiftVec L) := by
      unfold floerPoint
      rw [add_neg_shiftVec_zero, add_neg_shiftVec_one]
      exact hd.2.2.2.2.2.2.1 (y 0 : FloerTime) (y 1) (by linarith)
    unfold metricPairG metricPair₂ FloerCylinderInput.floerMetric
    change T.σ.omega (floerPoint d.glued.stage.map y) (ζ y)
        ((d.glued.stage.path.J (y 1)).endo (floerPoint d.glued.stage.map y) (ζ' y)) =
      T.σ.omega (floerPoint m₂.stage.map (y + -shiftVec L)) (ξ₂ (y + -shiftVec L))
        ((m₂.stage.path.J ((y + -shiftVec L) 1)).endo
          (floerPoint m₂.stage.map (y + -shiftVec L)) (ξ₂' (y + -shiftVec L)))
    rw [hζy, hζ'y, hpt, hJ, add_neg_shiftVec_one]
  let e : PlaneCoord ≃ᵐ PlaneCoord := MeasurableEquiv.addRight (-shiftVec L)
  have hmp : MeasurePreserving e volume volume := measurePreserving_add_right volume (-shiftVec L)
  have hIntComp : IntegrableOn (fun y => metricPair₂ m₂ ξ₂ ξ₂' (e y)) (e ⁻¹' box M) volume :=
    hIntNeg.congr_fun_ae hae
  have hIntBox : IntegrableOn (metricPair₂ m₂ ξ₂ ξ₂') (box M) volume :=
    (hmp.integrableOn_comp_preimage e.measurableEmbedding).mp hIntComp
  have hEq : (∫ y in shiftedBoxNeg L M, metricPairG d ζ ζ' y) =
      ∫ z in box M, metricPair₂ m₂ ξ₂ ξ₂' z := by
    rw [setIntegral_congr_ae (measurableSet_shiftedBoxNeg L M)
      ((ae_restrict_iff' (measurableSet_shiftedBoxNeg L M)).mp hae)]
    exact hmp.setIntegral_preimage_emb e.measurableEmbedding (metricPair₂ m₂ ξ₂ ξ₂') (box M)
  exact ⟨hIntBox, hEq⟩

private theorem d_inner_ge_box_sum
    {A : FloerTube q} {L : ℝ} {M : ℕ}
    (d : FloerGluingDiagram m₁ m₂) (hd : d.IsPregluing A L) (hL2 : d.L2Sub = ⊤)
    (hML : (M : ℝ) + 2 ≤ L)
    {w₁ : m₁.W} {w₂ : m₂.W} {ξ₁ ξ₂ : PlaneCoord → T.E}
    (hξ₁ : m₁.src.rel w₁ ξ₁) (hξ₂ : m₂.src.rel w₂ ξ₂) :
    (∫ z in box M, metricPair₁ m₁ ξ₁ ξ₁ z) + (∫ z in box M, metricPair₂ m₂ ξ₂ ξ₂ z) ≤
      d.inner ⟨d.preglue (w₁, w₂), hL2.symm ▸ Submodule.mem_top⟩
        ⟨d.preglue (w₁, w₂), hL2.symm ▸ Submodule.mem_top⟩ := by
  obtain ⟨ζ, hζ, hζ_ae⟩ := d.preglue_rep w₁ w₂ ξ₁ ξ₂ hξ₁ hξ₂
  have hl2 := d.inner_l2 _ _ ζ ζ (hL2.symm ▸ Submodule.mem_top)
    (hL2.symm ▸ Submodule.mem_top) hζ hζ
  have hIntStrip : IntegrableOn (metricPairG d ζ ζ) strip volume := hl2.1
  have hpos := preglue_pos_eq_and_integrable d hd hL2 hML hζ hζ_ae hζ hζ_ae
  have hneg := preglue_neg_eq_and_integrable d hd hL2 hML hζ hζ_ae hζ hζ_ae
  have hIntPos : IntegrableOn (metricPairG d ζ ζ) (shiftedBoxPos L M) volume :=
    hIntStrip.mono_set (shiftedBoxPos_subset_strip L M)
  have hIntNeg : IntegrableOn (metricPairG d ζ ζ) (shiftedBoxNeg L M) volume :=
    hIntStrip.mono_set (shiftedBoxNeg_subset_strip L M)
  have hUnionEq :
      (∫ y in shiftedBoxPos L M ∪ shiftedBoxNeg L M, metricPairG d ζ ζ y) =
        (∫ y in shiftedBoxPos L M, metricPairG d ζ ζ y) +
          (∫ y in shiftedBoxNeg L M, metricPairG d ζ ζ y) :=
    setIntegral_union (disjoint_shiftedBox hML) (measurableSet_shiftedBoxNeg L M) hIntPos hIntNeg
  have hSub : shiftedBoxPos L M ∪ shiftedBoxNeg L M ⊆ strip :=
    Set.union_subset (shiftedBoxPos_subset_strip L M) (shiftedBoxNeg_subset_strip L M)
  have hNonneg : ∀ y, 0 ≤ metricPairG d ζ ζ y :=
    fun y => floerMetric_nonneg _ _ _ _
  have hMono :
      (∫ y in shiftedBoxPos L M ∪ shiftedBoxNeg L M, metricPairG d ζ ζ y) ≤
        ∫ y in strip, metricPairG d ζ ζ y :=
    setIntegral_mono_set hIntStrip (Filter.Eventually.of_forall hNonneg)
      (Filter.Eventually.of_forall hSub)
  rw [hl2.2]
  change (∫ z in box M, metricPair₁ m₁ ξ₁ ξ₁ z) + (∫ z in box M, metricPair₂ m₂ ξ₂ ξ₂ z) ≤
    ∫ y in strip, metricPairG d ζ ζ y
  rw [← hpos.2, ← hneg.2, ← hUnionEq]
  exact hMono

end GluingBoxes

/-! ### 5. Main proof of `FloerGluingLinearL2Lower` -/

private def auxAddCases {n₁ n₂ : ℕ} : (Aux n₁ × Aux n₂) →ₗ[ℝ] Aux (n₁ + n₂) where
  toFun p i := Fin.addCases p.1 p.2 i
  map_add' p q := by
    ext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.addCases_left, Pi.add_apply, Prod.fst_add]
    · simp only [Fin.addCases_right, Pi.add_apply, Prod.snd_add]
  map_smul' c p := by
    ext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.addCases_left, Pi.smul_apply, Prod.smul_fst, RingHom.id_apply]
    · simp only [Fin.addCases_right, Pi.smul_apply, Prod.smul_snd, RingHom.id_apply]

private theorem auxAddCases_injective {n₁ n₂ : ℕ} :
    Function.Injective (auxAddCases (n₁ := n₁) (n₂ := n₂)) := by
  rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ h
  ext i
  · have hi := congrFun h (Fin.castAdd n₂ i)
    simpa only [auxAddCases, LinearMap.coe_mk, AddHom.coe_mk, Fin.addCases_left] using hi
  · have hi := congrFun h (Fin.natAdd n₁ i)
    simpa only [auxAddCases, LinearMap.coe_mk, AddHom.coe_mk, Fin.addCases_right] using hi

theorem proved : FloerGluingLinearL2Lower := by
  intro T p q r k δ m₁ m₂ _hm A C₁ C₂ I
  by_cases hLarge : ∀ M : ℕ, ∃ (L : ℝ) (d : FloerGluingDiagram m₁ m₂),
      d.IsPregluing A L ∧ d.L2Sub = ⊤ ∧ (M : ℝ) + 2 ≤ L
  · let K := stabilizedKernel m₁.op C₁.L × stabilizedKernel m₂.op C₂.L
    haveI : FiniteDimensional ℝ (stabilizedKernel m₁.op C₁.L) :=
      stabilized_finite m₁.op C₁.L m₁.fredholm
    haveI : FiniteDimensional ℝ (stabilizedKernel m₂.op C₂.L) :=
      stabilized_finite m₂.op C₂.L m₂.fredholm
    haveI : FiniteDimensional ℝ K := inferInstance
    let rdim := Module.finrank ℝ K
    let b : Basis (Fin rdim) ℝ K := Module.finBasis ℝ K
    let projW₁ : K →ₗ[ℝ] m₁.W :=
      (LinearMap.snd ℝ (Aux C₁.n) m₁.W).comp
        ((LinearMap.ker (stabilizedValue m₁.op C₁.L)).subtype.comp (LinearMap.fst ℝ _ _))
    let projW₂ : K →ₗ[ℝ] m₂.W :=
      (LinearMap.snd ℝ (Aux C₂.n) m₂.W).comp
        ((LinearMap.ker (stabilizedValue m₂.op C₂.L)).subtype.comp (LinearMap.snd ℝ _ _))
    have hrep₁_b : ∀ j : Fin rdim, ∃ ξ : PlaneCoord → T.E, m₁.src.rel (projW₁ (b j)) ξ :=
      fun j => m₁.src.isRealization.exists_rep (projW₁ (b j))
    have hrep₂_b : ∀ j : Fin rdim, ∃ ξ : PlaneCoord → T.E, m₂.src.rel (projW₂ (b j)) ξ :=
      fun j => m₂.src.isRealization.exists_rep (projW₂ (b j))
    let ξ₁b : Fin rdim → PlaneCoord → T.E := fun j => Classical.choose (hrep₁_b j)
    let ξ₂b : Fin rdim → PlaneCoord → T.E := fun j => Classical.choose (hrep₂_b j)
    have hξ₁b : ∀ j, m₁.src.rel (projW₁ (b j)) (ξ₁b j) :=
      fun j => Classical.choose_spec (hrep₁_b j)
    have hξ₂b : ∀ j, m₂.src.rel (projW₂ (b j)) (ξ₂b j) :=
      fun j => Classical.choose_spec (hrep₂_b j)
    let rep₁ : K → PlaneCoord → T.E := fun x z => ∑ j : Fin rdim, (b.repr x j) • ξ₁b j z
    let rep₂ : K → PlaneCoord → T.E := fun x z => ∑ j : Fin rdim, (b.repr x j) • ξ₂b j z
    have hrep₁_rel : ∀ x : K, m₁.src.rel x.1.val.2 (rep₁ x) := by
      intro x
      have hw : x.1.val.2 = ∑ j : Fin rdim, (b.repr x j) • projW₁ (b j) := by
        change projW₁ x = _
        conv_lhs => rw [← b.sum_repr x]
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => _root_.map_smul projW₁ _ _
      have hsum : (∑ j : Fin rdim, (b.repr x j) • ξ₁b j) = rep₁ x := by
        ext z
        simp only [rep₁, Finset.sum_apply, Pi.smul_apply]
      rw [hw, ← hsum]
      exact source_rel_finset_sum m₁.src Finset.univ _ _ fun j _ =>
        m₁.src.isRealization.rel_smul (b.repr x j) _ _ (hξ₁b j)
    have hrep₂_rel : ∀ x : K, m₂.src.rel x.2.val.2 (rep₂ x) := by
      intro x
      have hw : x.2.val.2 = ∑ j : Fin rdim, (b.repr x j) • projW₂ (b j) := by
        change projW₂ x = _
        conv_lhs => rw [← b.sum_repr x]
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => _root_.map_smul projW₂ _ _
      have hsum : (∑ j : Fin rdim, (b.repr x j) • ξ₂b j) = rep₂ x := by
        ext z
        simp only [rep₂, Finset.sum_apply, Pi.smul_apply]
      rw [hw, ← hsum]
      exact source_rel_finset_sum m₂.src Finset.univ _ _ fun j _ =>
        m₂.src.isRealization.rel_smul (b.repr x j) _ _ (hξ₂b j)
    have hrep₁_add : ∀ x y z, rep₁ (x + y) z = rep₁ x z + rep₁ y z := by
      intro x y z
      simp only [rep₁, map_add, Finsupp.coe_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
    have hrep₁_smul : ∀ (a : ℝ) (x : K) (z : PlaneCoord), rep₁ (a • x) z = a • rep₁ x z := by
      intro a x z
      simp only [rep₁, _root_.map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_smul,
        Finset.smul_sum]
    have hrep₂_add : ∀ x y z, rep₂ (x + y) z = rep₂ x z + rep₂ y z := by
      intro x y z
      simp only [rep₂, map_add, Finsupp.coe_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
    have hrep₂_smul : ∀ (a : ℝ) (x : K) (z : PlaneCoord), rep₂ (a • x) z = a • rep₂ x z := by
      intro a x z
      simp only [rep₂, _root_.map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_smul,
        Finset.smul_sum]
    have hInt₁ : ∀ (M : ℕ) (x y : K),
        IntegrableOn (metricPair₁ m₁ (rep₁ x) (rep₁ y)) (box M) volume := by
      intro M x y
      obtain ⟨L, d, hd, hL2, hML⟩ := hLarge M
      obtain ⟨ζ, hζ, hζ_ae⟩ := d.preglue_rep _ _ _ _ (hrep₁_rel x) (hrep₂_rel x)
      obtain ⟨ζ', hζ', hζ'_ae⟩ := d.preglue_rep _ _ _ _ (hrep₁_rel y) (hrep₂_rel y)
      exact (preglue_pos_eq_and_integrable d hd hL2 hML hζ hζ_ae hζ' hζ'_ae).1
    have hInt₂ : ∀ (M : ℕ) (x y : K),
        IntegrableOn (metricPair₂ m₂ (rep₂ x) (rep₂ y)) (box M) volume := by
      intro M x y
      obtain ⟨L, d, hd, hL2, hML⟩ := hLarge M
      obtain ⟨ζ, hζ, hζ_ae⟩ := d.preglue_rep _ _ _ _ (hrep₁_rel x) (hrep₂_rel x)
      obtain ⟨ζ', hζ', hζ'_ae⟩ := d.preglue_rep _ _ _ _ (hrep₁_rel y) (hrep₂_rel y)
      exact (preglue_neg_eq_and_integrable d hd hL2 hML hζ hζ_ae hζ' hζ'_ae).1
    let auxMap : K →ₗ[ℝ] Aux (C₁.n + C₂.n) :=
      { toFun := fun x => auxAddCases (x.1.val.1, x.2.val.1)
        map_add' := fun x y => by
          change auxAddCases ((x.1.val.1, x.2.val.1) + (y.1.val.1, y.2.val.1)) = _
          rw [map_add]
        map_smul' := fun a x => by
          change auxAddCases (a • (x.1.val.1, x.2.val.1)) = _
          rw [_root_.map_smul]; rfl }
    let Bval : ℕ → K → K → ℝ := fun M x y =>
      I.inner (auxMap x) (auxMap y) +
        (∫ z in box M, metricPair₁ m₁ (rep₁ x) (rep₁ y) z) +
        (∫ z in box M, metricPair₂ m₂ (rep₂ x) (rep₂ y) z)
    have hB_symm : ∀ M x y, Bval M x y = Bval M y x := by
      intro M x y
      have h1 : (∫ z in box M, metricPair₁ m₁ (rep₁ x) (rep₁ y) z) =
          ∫ z in box M, metricPair₁ m₁ (rep₁ y) (rep₁ x) z :=
        setIntegral_congr_fun (measurableSet_box M) fun z _ =>
          m₁.stage.includeData.1.raw.floerMetric_symm _ _ _ _
      have h2 : (∫ z in box M, metricPair₂ m₂ (rep₂ x) (rep₂ y) z) =
          ∫ z in box M, metricPair₂ m₂ (rep₂ y) (rep₂ x) z :=
        setIntegral_congr_fun (measurableSet_box M) fun z _ =>
          m₂.stage.includeData.1.raw.floerMetric_symm _ _ _ _
      simp only [Bval, I.symm (auxMap x) (auxMap y), h1, h2]
    have hB_add_left : ∀ M x₁ x₂ y, Bval M (x₁ + x₂) y = Bval M x₁ y + Bval M x₂ y := by
      intro M x₁ x₂ y
      have h1 : (∫ z in box M, metricPair₁ m₁ (rep₁ (x₁ + x₂)) (rep₁ y) z) =
          (∫ z in box M, metricPair₁ m₁ (rep₁ x₁) (rep₁ y) z) +
          (∫ z in box M, metricPair₁ m₁ (rep₁ x₂) (rep₁ y) z) := by
        rw [← integral_add (hInt₁ M x₁ y) (hInt₁ M x₂ y)]
        exact setIntegral_congr_fun (measurableSet_box M) fun z _ => by
          unfold metricPair₁
          rw [hrep₁_add, floerMetric_add_left]
      have h2 : (∫ z in box M, metricPair₂ m₂ (rep₂ (x₁ + x₂)) (rep₂ y) z) =
          (∫ z in box M, metricPair₂ m₂ (rep₂ x₁) (rep₂ y) z) +
          (∫ z in box M, metricPair₂ m₂ (rep₂ x₂) (rep₂ y) z) := by
        rw [← integral_add (hInt₂ M x₁ y) (hInt₂ M x₂ y)]
        exact setIntegral_congr_fun (measurableSet_box M) fun z _ => by
          unfold metricPair₂
          rw [hrep₂_add, floerMetric_add_left]
      simp only [Bval, map_add, LinearMap.add_apply, h1, h2]
      ring
    have hB_smul_left : ∀ M (a : ℝ) (x y : K), Bval M (a • x) y = a * Bval M x y := by
      intro M a x y
      have h1 : (∫ z in box M, metricPair₁ m₁ (rep₁ (a • x)) (rep₁ y) z) =
          a * ∫ z in box M, metricPair₁ m₁ (rep₁ x) (rep₁ y) z := by
        rw [← integral_mul_left]
        exact setIntegral_congr_fun (measurableSet_box M) fun z _ => by
          unfold metricPair₁
          rw [hrep₁_smul, floerMetric_smul_left]
      have h2 : (∫ z in box M, metricPair₂ m₂ (rep₂ (a • x)) (rep₂ y) z) =
          a * ∫ z in box M, metricPair₂ m₂ (rep₂ x) (rep₂ y) z := by
        rw [← integral_mul_left]
        exact setIntegral_congr_fun (measurableSet_box M) fun z _ => by
          unfold metricPair₂
          rw [hrep₂_smul, floerMetric_smul_left]
      simp only [Bval, _root_.map_smul, LinearMap.smul_apply, smul_eq_mul, h1, h2]
      ring
    let B : ℕ → K →ₗ[ℝ] K →ₗ[ℝ] ℝ := fun M =>
      LinearMap.mk₂ ℝ (Bval M) (hB_add_left M)
        (fun a x y => by rw [hB_smul_left, smul_eq_mul])
        (fun x y₁ y₂ => by rw [hB_symm, hB_add_left, hB_symm M y₁ x, hB_symm M y₂ x])
        (fun a x y => by rw [hB_symm, hB_smul_left, hB_symm M y x, smul_eq_mul])
    have hB_nonneg : ∀ M x, 0 ≤ B M x x := by
      intro M x
      have h0 : 0 ≤ I.inner (auxMap x) (auxMap x) := I.nonneg (auxMap x)
      have h1 : 0 ≤ ∫ z in box M, metricPair₁ m₁ (rep₁ x) (rep₁ x) z :=
        setIntegral_nonneg (measurableSet_box M) fun z _ => floerMetric_nonneg _ _ _ _
      have h2 : 0 ≤ ∫ z in box M, metricPair₂ m₂ (rep₂ x) (rep₂ x) z :=
        setIntegral_nonneg (measurableSet_box M) fun z _ => floerMetric_nonneg _ _ _ _
      change 0 ≤ Bval M x x
      dsimp only [Bval]
      linarith
    have hB_mono : ∀ {M₁ M₂ : ℕ}, M₁ ≤ M₂ → ∀ x : K, B M₁ x x ≤ B M₂ x x := by
      intro M₁ M₂ hle x
      have h1 : (∫ z in box M₁, metricPair₁ m₁ (rep₁ x) (rep₁ x) z) ≤
          ∫ z in box M₂, metricPair₁ m₁ (rep₁ x) (rep₁ x) z :=
        setIntegral_mono_set (hInt₁ M₂ x x)
          (Filter.Eventually.of_forall fun z => floerMetric_nonneg _ _ _ _)
          (Filter.Eventually.of_forall (box_mono hle))
      have h2 : (∫ z in box M₁, metricPair₂ m₂ (rep₂ x) (rep₂ x) z) ≤
          ∫ z in box M₂, metricPair₂ m₂ (rep₂ x) (rep₂ x) z :=
        setIntegral_mono_set (hInt₂ M₂ x x)
          (Filter.Eventually.of_forall fun z => floerMetric_nonneg _ _ _ _)
          (Filter.Eventually.of_forall (box_mono hle))
      change Bval M₁ x x ≤ Bval M₂ x x
      dsimp only [Bval]
      linarith
    have hB_triv : ∀ x : K, (∀ M : ℕ, B M x x = 0) → x = 0 := by
      intro x hxAll
      have hI0 : I.inner (auxMap x) (auxMap x) = 0 := by
        have h0 : Bval 0 x x = 0 := hxAll 0
        dsimp only [Bval] at h0
        have ha := I.nonneg (auxMap x)
        have hb : 0 ≤ ∫ z in box 0, metricPair₁ m₁ (rep₁ x) (rep₁ x) z :=
          setIntegral_nonneg (measurableSet_box 0) fun z _ => floerMetric_nonneg _ _ _ _
        have hc : 0 ≤ ∫ z in box 0, metricPair₂ m₂ (rep₂ x) (rep₂ x) z :=
          setIntegral_nonneg (measurableSet_box 0) fun z _ => floerMetric_nonneg _ _ _ _
        linarith
      have haux0 : auxMap x = 0 := (I.pos (auxMap x)).mp hI0
      have hp0 : (x.1.val.1, x.2.val.1) = (0, 0) :=
        auxAddCases_injective (by
          change auxAddCases (x.1.val.1, x.2.val.1) = auxAddCases 0
          rw [map_zero]
          exact haux0)
      have ha₁ : x.1.val.1 = 0 := congrArg Prod.fst hp0
      have ha₂ : x.2.val.1 = 0 := congrArg Prod.snd hp0
      have hbox₁ : ∀ M : ℕ, ∀ᵐ z ∂(volume.restrict (box M)), rep₁ x z = 0 := by
        intro M
        have hM : Bval M x x = 0 := hxAll M
        dsimp only [Bval] at hM
        have ha := I.nonneg (auxMap x)
        have hb : 0 ≤ ∫ z in box M, metricPair₁ m₁ (rep₁ x) (rep₁ x) z :=
          setIntegral_nonneg (measurableSet_box M) fun z _ => floerMetric_nonneg _ _ _ _
        have hc : 0 ≤ ∫ z in box M, metricPair₂ m₂ (rep₂ x) (rep₂ x) z :=
          setIntegral_nonneg (measurableSet_box M) fun z _ => floerMetric_nonneg _ _ _ _
        have hint0 : (∫ z in box M, metricPair₁ m₁ (rep₁ x) (rep₁ x) z) = 0 := by linarith
        have hae0 : metricPair₁ m₁ (rep₁ x) (rep₁ x) =ᵐ[volume.restrict (box M)] 0 :=
          (integral_eq_zero_iff_of_nonneg (fun z => floerMetric_nonneg _ _ _ _)
            (hInt₁ M x x)).mp hint0
        filter_upwards [hae0] with z hz
        exact (floerMetric_eq_zero_iff _ _ _ _).mp hz
      have hper₁ : IsPeriodicAE (rep₁ x) :=
        (m₁.src.isRealization.rep_mem _ _ (hrep₁_rel x)).1
      have hw₁ : x.1.val.2 = 0 :=
        source_eq_zero_of_ae_zero m₁.src (hrep₁_rel x)
          (ae_eq_zero_of_isPeriodicAE_of_strip hper₁ (ae_zero_on_strip_of_box hbox₁))
      have hbox₂ : ∀ M : ℕ, ∀ᵐ z ∂(volume.restrict (box M)), rep₂ x z = 0 := by
        intro M
        have hM : Bval M x x = 0 := hxAll M
        dsimp only [Bval] at hM
        have ha := I.nonneg (auxMap x)
        have hb : 0 ≤ ∫ z in box M, metricPair₁ m₁ (rep₁ x) (rep₁ x) z :=
          setIntegral_nonneg (measurableSet_box M) fun z _ => floerMetric_nonneg _ _ _ _
        have hc : 0 ≤ ∫ z in box M, metricPair₂ m₂ (rep₂ x) (rep₂ x) z :=
          setIntegral_nonneg (measurableSet_box M) fun z _ => floerMetric_nonneg _ _ _ _
        have hint0 : (∫ z in box M, metricPair₂ m₂ (rep₂ x) (rep₂ x) z) = 0 := by linarith
        have hae0 : metricPair₂ m₂ (rep₂ x) (rep₂ x) =ᵐ[volume.restrict (box M)] 0 :=
          (integral_eq_zero_iff_of_nonneg (fun z => floerMetric_nonneg _ _ _ _)
            (hInt₂ M x x)).mp hint0
        filter_upwards [hae0] with z hz
        exact (floerMetric_eq_zero_iff _ _ _ _).mp hz
      have hper₂ : IsPeriodicAE (rep₂ x) :=
        (m₂.src.isRealization.rep_mem _ _ (hrep₂_rel x)).1
      have hw₂ : x.2.val.2 = 0 :=
        source_eq_zero_of_ae_zero m₂.src (hrep₂_rel x)
          (ae_eq_zero_of_isPeriodicAE_of_strip hper₂ (ae_zero_on_strip_of_box hbox₂))
      exact Prod.ext (Subtype.ext (Prod.ext ha₁ hw₁)) (Subtype.ext (Prod.ext ha₂ hw₂))
    obtain ⟨c, M₀, hc_pos, hc_le⟩ :=
      exists_uniform_lower_bound_of_mono_bilin B hB_symm hB_nonneg hB_mono hB_triv
    refine ⟨c, (M₀ : ℝ) + 2, hc_pos, ?_⟩
    intro L d hd hL2 hL e he x
    have he_eq : e.toLinearMap (x.1.val.1, x.2.val.1) = auxMap x := by
      ext i
      exact he x.1.val.1 x.2.val.1 i
    have hinner := d_inner_ge_box_sum d hd hL2 hL (hrep₁_rel x) (hrep₂_rel x)
    have hQle : B M₀ x x ≤ gluedL2NormSq d hL2 I (d.preglueKernel e C₁.L C₂.L x) := by
      change Bval M₀ x x ≤ _
      dsimp only [gluedL2NormSq, gluedL2Inner, FloerGluingDiagram.preglueKernel, Bval]
      rw [he_eq]
      linarith
    exact (hc_le x).trans hQle
  · push_neg at hLarge
    obtain ⟨M, hM⟩ := hLarge
    refine ⟨1, (M : ℝ) + 2, zero_lt_one, ?_⟩
    intro L d hd hL2 hL
    exact absurd hL (not_le_of_gt (hM L d hd hL2))

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.L2Lower

end
