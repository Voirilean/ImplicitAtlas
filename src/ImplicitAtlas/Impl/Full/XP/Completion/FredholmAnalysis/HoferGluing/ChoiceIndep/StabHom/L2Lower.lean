import ImplicitAtlas.Specs.Full.EL.FloerGluingLinearSplit
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.Path

/-!
# Uniform-in-`τ ∈ [0, 1]` `L²` lower bound on affine-homotopy preglued kernel elements

Proves that along the affine stabilization homotopy `L(τ) = (1 - τ) L₀ + τ L₁` (`τ ∈ [0, 1]`),
the preglued kernel elements
`d.preglueKernel e (dat₁.L τ) (dat₂.L τ) (dat₁.ψ τ x.1, dat₂.ψ τ x.2)`
satisfy a uniform `L²` lower bound `c * ‖x‖ ^ 2 ≤ gluedL2NormSq d hL2 I (...)` for all
`τ ∈ [0, 1]`, all `x ∈ K₁₀ × K₂₀`, and all sufficiently long necks `L ≥ L₀`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.L2Lower

open MeasureTheory Filter Topology
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.FamilyDet
open ImplicitAtlas.Full.AN (FloerTime)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.Path

/-! ### 1. Abstract compact-family quadratic lower bound -/
section CompactQuadraticLowerBound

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

private theorem exists_uniform_lower_bound_of_mono_quad_family
    (Q : ℕ → ℝ → K → ℝ)
    (hCont : ∀ M : ℕ, Continuous (fun p : ℝ × K => Q M p.1 p.2))
    (hNonneg : ∀ M τ x, 0 ≤ Q M τ x)
    (hMono : ∀ {M₁ M₂ : ℕ}, M₁ ≤ M₂ → ∀ τ x, Q M₁ τ x ≤ Q M₂ τ x)
    (hSmul : ∀ M τ (a : ℝ) (x : K), Q M τ (a • x) = a ^ 2 * Q M τ x)
    (hTriv : ∀ τ, 0 ≤ τ → τ ≤ 1 → ∀ x : K, (∀ M : ℕ, Q M τ x = 0) → x = 0) :
    ∃ (c : ℝ) (M₀ : ℕ), 0 < c ∧ ∀ τ, 0 ≤ τ → τ ≤ 1 → ∀ x : K, c * ‖x‖ ^ 2 ≤ Q M₀ τ x := by
  haveI : ProperSpace K := FiniteDimensional.proper ℝ K
  let S : Set (ℝ × K) := Set.Icc (0 : ℝ) 1 ×ˢ Metric.sphere (0 : K) 1
  have hS_comp : IsCompact S := isCompact_Icc.prod (isCompact_sphere (0 : K) 1)
  have hPos : ∀ p ∈ S, ∃ M : ℕ, 0 < Q M p.1 p.2 := by
    rintro ⟨τ, x⟩ ⟨⟨hτ0, hτ1⟩, hx_sph⟩
    have hx_norm : ‖x‖ = 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using hx_sph
    have hx_ne : x ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hx_norm; exact zero_ne_one hx_norm
    by_contra hnone
    push_neg at hnone
    apply hx_ne
    refine hTriv τ hτ0 hτ1 x fun M => le_antisymm (hnone M) (hNonneg M τ x)
  let U : ℕ → Set (ℝ × K) := fun M => {p : ℝ × K | 0 < Q M p.1 p.2}
  have hU_open : ∀ M : ℕ, IsOpen (U M) := fun M => isOpen_lt continuous_const (hCont M)
  obtain ⟨s, hs⟩ := hS_comp.elim_finite_subcover U hU_open fun p hp =>
    Set.mem_iUnion.mpr (hPos p hp)
  let M₀ : ℕ := s.sup id
  have hM₀_pos : ∀ p ∈ S, 0 < Q M₀ p.1 p.2 := by
    intro p hp
    have hmem := hs hp
    simp only [Set.mem_iUnion] at hmem
    obtain ⟨M, hMs, hMp⟩ := hmem
    have hle : M ≤ M₀ := Finset.le_sup (f := id) hMs
    exact lt_of_lt_of_le hMp (hMono hle p.1 p.2)
  by_cases hne : S.Nonempty
  · obtain ⟨p₀, hp₀_mem, hp₀_min⟩ :=
      hS_comp.exists_isMinOn hne (hCont M₀).continuousOn
    refine ⟨Q M₀ p₀.1 p₀.2, M₀, hM₀_pos p₀ hp₀_mem, fun τ hτ0 hτ1 x => ?_⟩
    by_cases hx : x = 0
    · rw [hx, norm_zero, zero_pow (by norm_num), mul_zero]
      exact hNonneg M₀ τ 0
    · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let u : K := (‖x‖⁻¹ : ℝ) • x
      have hu_mem : (τ, u) ∈ S := by
        refine ⟨⟨hτ0, hτ1⟩, ?_⟩
        rw [Metric.mem_sphere, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hnx.le), inv_mul_cancel₀ hnx.ne']
      have hle : Q M₀ p₀.1 p₀.2 ≤ Q M₀ τ u := hp₀_min hu_mem
      rw [hSmul] at hle
      have hsq : 0 < ‖x‖ ^ 2 := sq_pos_of_pos hnx
      have hmul := mul_le_mul_of_nonneg_right hle hsq.le
      have hcancel : (‖x‖⁻¹) ^ 2 * Q M₀ τ x * ‖x‖ ^ 2 = Q M₀ τ x := by
        field_simp [hnx.ne']
      linarith
  · refine ⟨1, 0, zero_lt_one, fun τ hτ0 hτ1 x => ?_⟩
    have hx : x = 0 := by
      by_contra hxne
      have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hxne
      apply hne
      refine ⟨(τ, (‖x‖⁻¹ : ℝ) • x), ⟨hτ0, hτ1⟩, ?_⟩
      rw [Metric.mem_sphere, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hnx.le), inv_mul_cancel₀ hnx.ne']
    rw [hx, norm_zero, zero_pow (by norm_num), mul_zero]
    exact hNonneg 0 τ 0

end CompactQuadraticLowerBound

/-! ### 2. Cutoff, boxes, periodic a.e. vanishing, and realization helpers -/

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
  change (![0, -L] : Fin 2 → ℝ) 0 = 0; rfl

private theorem shiftVec_one (L : ℝ) : (shiftVec L) 1 = -L := by
  change (![0, -L] : Fin 2 → ℝ) 1 = -L; rfl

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
  · rintro ⟨M, h0, h1, _, _⟩; exact ⟨h0, h1⟩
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
      show f (y + v) ≠ 0; rw [heq]; exact hy.1
    · right; exact heq
  change ∀ᵐ y : PlaneCoord, f y = 0
  rw [ae_iff]
  refine measure_mono_null ?_ (measure_iUnion_null hS_null)
  intro y hy
  exact Set.mem_iUnion.mpr ⟨⌊y 0⌋, hy, Int.floor_le (y 0), Int.lt_floor_add_one (y 0)⟩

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
  | empty => simp only [Finset.sum_empty]; exact source_rel_zero ms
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
  · subst hv; simp only [FloerCylinderInput.floerMetric, map_zero, LinearMap.zero_apply, le_refl]
  · exact (F.floerMetric_pos s x v hv).le

private theorem floerMetric_eq_zero_iff (F : FloerCylinderInput) (s : ℝ) (x : F.target.M)
    (v : F.target.E) : F.floerMetric s x v v = 0 ↔ v = 0 := by
  constructor
  · intro h; by_contra hv; exact (ne_of_gt (F.floerMetric_pos s x v hv)) h
  · rintro rfl; simp only [FloerCylinderInput.floerMetric, map_zero, LinearMap.zero_apply]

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

/-! ### 3. Translating `d.inner` onto `box M` for pregluing diagrams -/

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

/-! ### 4. Main uniform-in-`τ ∈ [0, 1]` `L²` lower bound -/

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

set_option maxHeartbeats 4000000 in
/-- Uniform-in-`τ ∈ [0, 1]` `L²` lower bound on preglued kernel elements along the affine
stabilization homotopy `(C₁ ⊕ τ C₁', C₂ ⊕ τ C₂')`. -/
theorem uniform_l2_lower
    {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m₁ : FloerModelledDatum T p q k δ) (m₂ : FloerModelledDatum T q r k δ)
    (A : FloerTube q)
    (C₁ C₁' : FloerCompactStabilization m₁) (C₂ C₂' : FloerCompactStabilization m₂)
    (I : AuxInnerProduct ((C₁.n + C₁'.n) + (C₂.n + C₂'.n)))
    (dat₁ : AffineStabData m₁.op m₁.fredholm (C₁.addZero C₁'.n).L (C₁.append C₁').L
      (C₁.addZero C₁'.n).surj)
    (dat₂ : AffineStabData m₂.op m₂.fredholm (C₂.addZero C₂'.n).L (C₂.append C₂').L
      (C₂.addZero C₂'.n).surj) :
    ∃ (c : ℝ) (L₀ : ℝ), 0 < c ∧
      ∀ (L : ℝ) (d : FloerGluingDiagram m₁ m₂),
        d.IsPregluing A L → (hL2 : d.L2Sub = ⊤) → L₀ ≤ L →
        ∀ (e : (Aux (C₁.n + C₁'.n) × Aux (C₂.n + C₂'.n)) ≃ₗ[ℝ]
            Aux ((C₁.n + C₁'.n) + (C₂.n + C₂'.n))),
          (∀ a₁ a₂ i, e.toLinearMap (a₁, a₂) i = Fin.addCases a₁ a₂ i) →
          ∀ (τ : ℝ), 0 ≤ τ → τ ≤ 1 →
            ∀ x : stabilizedKernel m₁.op (C₁.addZero C₁'.n).L ×
                  stabilizedKernel m₂.op (C₂.addZero C₂'.n).L,
              c * ‖x‖ ^ 2 ≤
                gluedL2NormSq d hL2 I
                  (d.preglueKernel e (dat₁.L τ) (dat₂.L τ) (dat₁.ψ τ x.1, dat₂.ψ τ x.2)) := by
  by_cases hLarge : ∀ M : ℕ, ∃ (L : ℝ) (d : FloerGluingDiagram m₁ m₂),
      d.IsPregluing A L ∧ d.L2Sub = ⊤ ∧ (M : ℝ) + 2 ≤ L
  · let K₀ := stabilizedKernel m₁.op (C₁.addZero C₁'.n).L ×
        stabilizedKernel m₂.op (C₂.addZero C₂'.n).L
    haveI : FiniteDimensional ℝ (stabilizedKernel m₁.op (C₁.addZero C₁'.n).L) :=
      stabilized_finite m₁.op (C₁.addZero C₁'.n).L m₁.fredholm
    haveI : FiniteDimensional ℝ (stabilizedKernel m₂.op (C₂.addZero C₂'.n).L) :=
      stabilized_finite m₂.op (C₂.addZero C₂'.n).L m₂.fredholm
    haveI : FiniteDimensional ℝ K₀ := inferInstance
    let rdim := Module.finrank ℝ K₀
    let b : Basis (Fin rdim) ℝ K₀ := Module.finBasis ℝ K₀
    let projW₁₀ : K₀ →ₗ[ℝ] m₁.W :=
      { toFun := fun x => x.1.1.2
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let projW₁₁ : K₀ →ₗ[ℝ] m₁.W :=
      { toFun := fun x => dat₁.Wlift x.1.1.1
        map_add' := fun _ _ => map_add dat₁.Wlift _ _
        map_smul' := fun _ _ => _root_.map_smul dat₁.Wlift _ _ }
    let projW₂₀ : K₀ →ₗ[ℝ] m₂.W :=
      { toFun := fun x => x.2.1.2
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let projW₂₁ : K₀ →ₗ[ℝ] m₂.W :=
      { toFun := fun x => dat₂.Wlift x.2.1.1
        map_add' := fun _ _ => map_add dat₂.Wlift _ _
        map_smul' := fun _ _ => _root_.map_smul dat₂.Wlift _ _ }
    have hrep₁₀_b : ∀ j : Fin rdim, ∃ ξ : PlaneCoord → T.E, m₁.src.rel (projW₁₀ (b j)) ξ :=
      fun j => m₁.src.isRealization.exists_rep (projW₁₀ (b j))
    have hrep₁₁_b : ∀ j : Fin rdim, ∃ ξ : PlaneCoord → T.E, m₁.src.rel (projW₁₁ (b j)) ξ :=
      fun j => m₁.src.isRealization.exists_rep (projW₁₁ (b j))
    have hrep₂₀_b : ∀ j : Fin rdim, ∃ ξ : PlaneCoord → T.E, m₂.src.rel (projW₂₀ (b j)) ξ :=
      fun j => m₂.src.isRealization.exists_rep (projW₂₀ (b j))
    have hrep₂₁_b : ∀ j : Fin rdim, ∃ ξ : PlaneCoord → T.E, m₂.src.rel (projW₂₁ (b j)) ξ :=
      fun j => m₂.src.isRealization.exists_rep (projW₂₁ (b j))
    let ξ₁₀b : Fin rdim → PlaneCoord → T.E := fun j => Classical.choose (hrep₁₀_b j)
    let ξ₁₁b : Fin rdim → PlaneCoord → T.E := fun j => Classical.choose (hrep₁₁_b j)
    let ξ₂₀b : Fin rdim → PlaneCoord → T.E := fun j => Classical.choose (hrep₂₀_b j)
    let ξ₂₁b : Fin rdim → PlaneCoord → T.E := fun j => Classical.choose (hrep₂₁_b j)
    have hξ₁₀b : ∀ j, m₁.src.rel (projW₁₀ (b j)) (ξ₁₀b j) :=
      fun j => Classical.choose_spec (hrep₁₀_b j)
    have hξ₁₁b : ∀ j, m₁.src.rel (projW₁₁ (b j)) (ξ₁₁b j) :=
      fun j => Classical.choose_spec (hrep₁₁_b j)
    have hξ₂₀b : ∀ j, m₂.src.rel (projW₂₀ (b j)) (ξ₂₀b j) :=
      fun j => Classical.choose_spec (hrep₂₀_b j)
    have hξ₂₁b : ∀ j, m₂.src.rel (projW₂₁ (b j)) (ξ₂₁b j) :=
      fun j => Classical.choose_spec (hrep₂₁_b j)
    let rep₁₀ : K₀ → PlaneCoord → T.E := fun x z => ∑ j : Fin rdim, (b.repr x j) • ξ₁₀b j z
    let rep₁₁ : K₀ → PlaneCoord → T.E := fun x z => ∑ j : Fin rdim, (b.repr x j) • ξ₁₁b j z
    let rep₂₀ : K₀ → PlaneCoord → T.E := fun x z => ∑ j : Fin rdim, (b.repr x j) • ξ₂₀b j z
    let rep₂₁ : K₀ → PlaneCoord → T.E := fun x z => ∑ j : Fin rdim, (b.repr x j) • ξ₂₁b j z
    have hrep₁₀_rel : ∀ x : K₀, m₁.src.rel (projW₁₀ x) (rep₁₀ x) := by
      intro x
      have hw : projW₁₀ x = ∑ j : Fin rdim, (b.repr x j) • projW₁₀ (b j) := by
        conv_lhs => rw [← b.sum_repr x]
        rw [map_sum]; refine Finset.sum_congr rfl fun j _ => _root_.map_smul projW₁₀ _ _
      have hsum : (∑ j : Fin rdim, (b.repr x j) • ξ₁₀b j) = rep₁₀ x := by
        ext z; simp only [rep₁₀, Finset.sum_apply, Pi.smul_apply]
      rw [hw, ← hsum]
      exact source_rel_finset_sum m₁.src Finset.univ _ _ fun j _ =>
        m₁.src.isRealization.rel_smul (b.repr x j) _ _ (hξ₁₀b j)
    have hrep₁₁_rel : ∀ x : K₀, m₁.src.rel (projW₁₁ x) (rep₁₁ x) := by
      intro x
      have hw : projW₁₁ x = ∑ j : Fin rdim, (b.repr x j) • projW₁₁ (b j) := by
        conv_lhs => rw [← b.sum_repr x]
        rw [map_sum]; refine Finset.sum_congr rfl fun j _ => _root_.map_smul projW₁₁ _ _
      have hsum : (∑ j : Fin rdim, (b.repr x j) • ξ₁₁b j) = rep₁₁ x := by
        ext z; simp only [rep₁₁, Finset.sum_apply, Pi.smul_apply]
      rw [hw, ← hsum]
      exact source_rel_finset_sum m₁.src Finset.univ _ _ fun j _ =>
        m₁.src.isRealization.rel_smul (b.repr x j) _ _ (hξ₁₁b j)
    have hrep₂₀_rel : ∀ x : K₀, m₂.src.rel (projW₂₀ x) (rep₂₀ x) := by
      intro x
      have hw : projW₂₀ x = ∑ j : Fin rdim, (b.repr x j) • projW₂₀ (b j) := by
        conv_lhs => rw [← b.sum_repr x]
        rw [map_sum]; refine Finset.sum_congr rfl fun j _ => _root_.map_smul projW₂₀ _ _
      have hsum : (∑ j : Fin rdim, (b.repr x j) • ξ₂₀b j) = rep₂₀ x := by
        ext z; simp only [rep₂₀, Finset.sum_apply, Pi.smul_apply]
      rw [hw, ← hsum]
      exact source_rel_finset_sum m₂.src Finset.univ _ _ fun j _ =>
        m₂.src.isRealization.rel_smul (b.repr x j) _ _ (hξ₂₀b j)
    have hrep₂₁_rel : ∀ x : K₀, m₂.src.rel (projW₂₁ x) (rep₂₁ x) := by
      intro x
      have hw : projW₂₁ x = ∑ j : Fin rdim, (b.repr x j) • projW₂₁ (b j) := by
        conv_lhs => rw [← b.sum_repr x]
        rw [map_sum]; refine Finset.sum_congr rfl fun j _ => _root_.map_smul projW₂₁ _ _
      have hsum : (∑ j : Fin rdim, (b.repr x j) • ξ₂₁b j) = rep₂₁ x := by
        ext z; simp only [rep₂₁, Finset.sum_apply, Pi.smul_apply]
      rw [hw, ← hsum]
      exact source_rel_finset_sum m₂.src Finset.univ _ _ fun j _ =>
        m₂.src.isRealization.rel_smul (b.repr x j) _ _ (hξ₂₁b j)
    let rep₁ : ℝ → K₀ → PlaneCoord → T.E := fun τ x z => rep₁₀ x z + τ • rep₁₁ x z
    let rep₂ : ℝ → K₀ → PlaneCoord → T.E := fun τ x z => rep₂₀ x z + τ • rep₂₁ x z
    have hrep₁_rel : ∀ τ (x : K₀), m₁.src.rel (dat₁.ψ τ x.1).1.2 (rep₁ τ x) := by
      intro τ x
      exact m₁.src.isRealization.rel_add _ _ _ _ (hrep₁₀_rel x)
        (m₁.src.isRealization.rel_smul τ _ _ (hrep₁₁_rel x))
    have hrep₂_rel : ∀ τ (x : K₀), m₂.src.rel (dat₂.ψ τ x.2).1.2 (rep₂ τ x) := by
      intro τ x
      exact m₂.src.isRealization.rel_add _ _ _ _ (hrep₂₀_rel x)
        (m₂.src.isRealization.rel_smul τ _ _ (hrep₂₁_rel x))
    have hInt₁ : ∀ (M : ℕ) (w₁ w₁' : m₁.W) (ξ₁ ξ₁' : PlaneCoord → T.E),
        m₁.src.rel w₁ ξ₁ → m₁.src.rel w₁' ξ₁' →
        IntegrableOn (metricPair₁ m₁ ξ₁ ξ₁') (box M) volume := by
      intro M w₁ w₁' ξ₁ ξ₁' h₁ h₁'
      obtain ⟨L, d, hd, hL2, hML⟩ := hLarge M
      obtain ⟨ζ, hζ, hζ_ae⟩ := d.preglue_rep w₁ 0 ξ₁ 0 h₁ (source_rel_zero m₂.src)
      obtain ⟨ζ', hζ', hζ'_ae⟩ := d.preglue_rep w₁' 0 ξ₁' 0 h₁' (source_rel_zero m₂.src)
      exact (preglue_pos_eq_and_integrable d hd hL2 hML hζ hζ_ae hζ' hζ'_ae).1
    have hInt₂ : ∀ (M : ℕ) (w₂ w₂' : m₂.W) (ξ₂ ξ₂' : PlaneCoord → T.E),
        m₂.src.rel w₂ ξ₂ → m₂.src.rel w₂' ξ₂' →
        IntegrableOn (metricPair₂ m₂ ξ₂ ξ₂') (box M) volume := by
      intro M w₂ w₂' ξ₂ ξ₂' h₂ h₂'
      obtain ⟨L, d, hd, hL2, hML⟩ := hLarge M
      obtain ⟨ζ, hζ, hζ_ae⟩ := d.preglue_rep 0 w₂ 0 ξ₂ (source_rel_zero m₁.src) h₂
      obtain ⟨ζ', hζ', hζ'_ae⟩ := d.preglue_rep 0 w₂' 0 ξ₂' (source_rel_zero m₁.src) h₂'
      exact (preglue_neg_eq_and_integrable d hd hL2 hML hζ hζ_ae hζ' hζ'_ae).1
    let auxMap₀ : K₀ →ₗ[ℝ] Aux ((C₁.n + C₁'.n) + (C₂.n + C₂'.n)) :=
      { toFun := fun x => auxAddCases (x.1.1.1, x.2.1.1)
        map_add' := fun x y => by
          change auxAddCases ((x.1.1.1, x.2.1.1) + (y.1.1.1, y.2.1.1)) = _
          rw [map_add]; rfl
        map_smul' := fun a x => by
          change auxAddCases (a • (x.1.1.1, x.2.1.1)) = _
          rw [_root_.map_smul]; rfl }
    let auxMap₁ : K₀ →ₗ[ℝ] Aux ((C₁.n + C₁'.n) + (C₂.n + C₂'.n)) :=
      { toFun := fun x => auxAddCases (dat₁.B x.1.1.1, dat₂.B x.2.1.1)
        map_add' := fun x y => by
          have h : (dat₁.B (x.1.1.1 + y.1.1.1), dat₂.B (x.2.1.1 + y.2.1.1)) =
              (dat₁.B x.1.1.1, dat₂.B x.2.1.1) + (dat₁.B y.1.1.1, dat₂.B y.2.1.1) := by
            ext <;> simp [map_add]
          change auxAddCases (dat₁.B (x.1.1.1 + y.1.1.1), dat₂.B (x.2.1.1 + y.2.1.1)) = _
          rw [h, map_add]; rfl
        map_smul' := fun a x => by
          have h : (dat₁.B (a • x.1.1.1), dat₂.B (a • x.2.1.1)) =
              a • (dat₁.B x.1.1.1, dat₂.B x.2.1.1) := by
            ext <;> simp [_root_.map_smul]
          change auxAddCases (dat₁.B (a • x.1.1.1), dat₂.B (a • x.2.1.1)) = _
          rw [h, _root_.map_smul]; rfl }
    -- Helper to build bilinear forms on K₀ from linear maps into representatives
    let mkBilin : (M : ℕ) →
        (fA gA : K₀ →ₗ[ℝ] Aux ((C₁.n + C₁'.n) + (C₂.n + C₂'.n))) →
        (f₁ g₁ : K₀ → PlaneCoord → T.E) → (f₂ g₂ : K₀ → PlaneCoord → T.E) →
        (∀ x y z, f₁ (x + y) z = f₁ x z + f₁ y z) →
        (∀ a x z, f₁ (a • x) z = a • f₁ x z) →
        (∀ x y z, g₁ (x + y) z = g₁ x z + g₁ y z) →
        (∀ a x z, g₁ (a • x) z = a • g₁ x z) →
        (∀ x y z, f₂ (x + y) z = f₂ x z + f₂ y z) →
        (∀ a x z, f₂ (a • x) z = a • f₂ x z) →
        (∀ x y z, g₂ (x + y) z = g₂ x z + g₂ y z) →
        (∀ a x z, g₂ (a • x) z = a • g₂ x z) →
        (∀ x y, IntegrableOn (metricPair₁ m₁ (f₁ x) (g₁ y)) (box M) volume) →
        (∀ x y, IntegrableOn (metricPair₂ m₂ (f₂ x) (g₂ y)) (box M) volume) →
        K₀ →ₗ[ℝ] K₀ →ₗ[ℝ] ℝ :=
      fun M fA gA f₁ g₁ f₂ g₂ hf₁a hf₁s hg₁a hg₁s hf₂a hf₂s hg₂a hg₂s hI₁ hI₂ =>
        LinearMap.mk₂ ℝ
          (fun x y => I.inner (fA x) (gA y) +
            (∫ z in box M, metricPair₁ m₁ (f₁ x) (g₁ y) z) +
            (∫ z in box M, metricPair₂ m₂ (f₂ x) (g₂ y) z))
          (fun x₁ x₂ y => by
            have h1 : (∫ z in box M, metricPair₁ m₁ (f₁ (x₁ + x₂)) (g₁ y) z) =
                (∫ z in box M, metricPair₁ m₁ (f₁ x₁) (g₁ y) z) +
                (∫ z in box M, metricPair₁ m₁ (f₁ x₂) (g₁ y) z) := by
              rw [← integral_add (hI₁ x₁ y) (hI₁ x₂ y)]
              exact setIntegral_congr_fun (measurableSet_box M) fun z _ => by
                unfold metricPair₁; rw [hf₁a, floerMetric_add_left]
            have h2 : (∫ z in box M, metricPair₂ m₂ (f₂ (x₁ + x₂)) (g₂ y) z) =
                (∫ z in box M, metricPair₂ m₂ (f₂ x₁) (g₂ y) z) +
                (∫ z in box M, metricPair₂ m₂ (f₂ x₂) (g₂ y) z) := by
              rw [← integral_add (hI₂ x₁ y) (hI₂ x₂ y)]
              exact setIntegral_congr_fun (measurableSet_box M) fun z _ => by
                unfold metricPair₂; rw [hf₂a, floerMetric_add_left]
            simp only [map_add, LinearMap.add_apply, h1, h2]; ring)
          (fun a x y => by
            have h1 : (∫ z in box M, metricPair₁ m₁ (f₁ (a • x)) (g₁ y) z) =
                a * ∫ z in box M, metricPair₁ m₁ (f₁ x) (g₁ y) z := by
              rw [← integral_mul_left]
              exact setIntegral_congr_fun (measurableSet_box M) fun z _ => by
                unfold metricPair₁; rw [hf₁s, floerMetric_smul_left]
            have h2 : (∫ z in box M, metricPair₂ m₂ (f₂ (a • x)) (g₂ y) z) =
                a * ∫ z in box M, metricPair₂ m₂ (f₂ x) (g₂ y) z := by
              rw [← integral_mul_left]
              exact setIntegral_congr_fun (measurableSet_box M) fun z _ => by
                unfold metricPair₂; rw [hf₂s, floerMetric_smul_left]
            simp only [_root_.map_smul, LinearMap.smul_apply, smul_eq_mul, h1, h2]; ring)
          (fun x y₁ y₂ => by
            have h1 : (∫ z in box M, metricPair₁ m₁ (f₁ x) (g₁ (y₁ + y₂)) z) =
                (∫ z in box M, metricPair₁ m₁ (f₁ x) (g₁ y₁) z) +
                (∫ z in box M, metricPair₁ m₁ (f₁ x) (g₁ y₂) z) := by
              rw [← integral_add (hI₁ x y₁) (hI₁ x y₂)]
              exact setIntegral_congr_fun (measurableSet_box M) fun z _ => by
                unfold metricPair₁; rw [hg₁a, floerMetric_add_right]
            have h2 : (∫ z in box M, metricPair₂ m₂ (f₂ x) (g₂ (y₁ + y₂)) z) =
                (∫ z in box M, metricPair₂ m₂ (f₂ x) (g₂ y₁) z) +
                (∫ z in box M, metricPair₂ m₂ (f₂ x) (g₂ y₂) z) := by
              rw [← integral_add (hI₂ x y₁) (hI₂ x y₂)]
              exact setIntegral_congr_fun (measurableSet_box M) fun z _ => by
                unfold metricPair₂; rw [hg₂a, floerMetric_add_right]
            simp only [map_add, h1, h2]; ring)
          (fun a x y => by
            have h1 : (∫ z in box M, metricPair₁ m₁ (f₁ x) (g₁ (a • y)) z) =
                a * ∫ z in box M, metricPair₁ m₁ (f₁ x) (g₁ y) z := by
              rw [← integral_mul_left]
              exact setIntegral_congr_fun (measurableSet_box M) fun z _ => by
                unfold metricPair₁; rw [hg₁s, floerMetric_smul_right]
            have h2 : (∫ z in box M, metricPair₂ m₂ (f₂ x) (g₂ (a • y)) z) =
                a * ∫ z in box M, metricPair₂ m₂ (f₂ x) (g₂ y) z := by
              rw [← integral_mul_left]
              exact setIntegral_congr_fun (measurableSet_box M) fun z _ => by
                unfold metricPair₂; rw [hg₂s, floerMetric_smul_right]
            simp only [_root_.map_smul, smul_eq_mul, h1, h2]; ring)
    have hrep₁₀_a : ∀ x y z, rep₁₀ (x + y) z = rep₁₀ x z + rep₁₀ y z := fun x y z => by
      simp only [rep₁₀, map_add, Finsupp.coe_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
    have hrep₁₀_s : ∀ (a : ℝ) x z, rep₁₀ (a • x) z = a • rep₁₀ x z := fun a x z => by
      simp only [rep₁₀, _root_.map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_smul,
        Finset.smul_sum]
    have hrep₁₁_a : ∀ x y z, rep₁₁ (x + y) z = rep₁₁ x z + rep₁₁ y z := fun x y z => by
      simp only [rep₁₁, map_add, Finsupp.coe_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
    have hrep₁₁_s : ∀ (a : ℝ) x z, rep₁₁ (a • x) z = a • rep₁₁ x z := fun a x z => by
      simp only [rep₁₁, _root_.map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_smul,
        Finset.smul_sum]
    have hrep₂₀_a : ∀ x y z, rep₂₀ (x + y) z = rep₂₀ x z + rep₂₀ y z := fun x y z => by
      simp only [rep₂₀, map_add, Finsupp.coe_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
    have hrep₂₀_s : ∀ (a : ℝ) x z, rep₂₀ (a • x) z = a • rep₂₀ x z := fun a x z => by
      simp only [rep₂₀, _root_.map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_smul,
        Finset.smul_sum]
    have hrep₂₁_a : ∀ x y z, rep₂₁ (x + y) z = rep₂₁ x z + rep₂₁ y z := fun x y z => by
      simp only [rep₂₁, map_add, Finsupp.coe_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
    have hrep₂₁_s : ∀ (a : ℝ) x z, rep₂₁ (a • x) z = a • rep₂₁ x z := fun a x z => by
      simp only [rep₂₁, _root_.map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_smul,
        Finset.smul_sum]
    let Q : ℕ → ℝ → K₀ → ℝ := fun M τ x =>
      I.inner (auxMap₀ x + τ • auxMap₁ x) (auxMap₀ x + τ • auxMap₁ x) +
        (∫ z in box M, metricPair₁ m₁ (rep₁ τ x) (rep₁ τ x) z) +
        (∫ z in box M, metricPair₂ m₂ (rep₂ τ x) (rep₂ τ x) z)
    have hQ_cont : ∀ M : ℕ, Continuous (fun p : ℝ × K₀ => Q M p.1 p.2) := by
      intro M
      let B00 := mkBilin M auxMap₀ auxMap₀ rep₁₀ rep₁₀ rep₂₀ rep₂₀
        hrep₁₀_a hrep₁₀_s hrep₁₀_a hrep₁₀_s hrep₂₀_a hrep₂₀_s hrep₂₀_a hrep₂₀_s
        (fun x y => hInt₁ M _ _ _ _ (hrep₁₀_rel x) (hrep₁₀_rel y))
        (fun x y => hInt₂ M _ _ _ _ (hrep₂₀_rel x) (hrep₂₀_rel y))
      let B01 := mkBilin M auxMap₀ auxMap₁ rep₁₀ rep₁₁ rep₂₀ rep₂₁
        hrep₁₀_a hrep₁₀_s hrep₁₁_a hrep₁₁_s hrep₂₀_a hrep₂₀_s hrep₂₁_a hrep₂₁_s
        (fun x y => hInt₁ M _ _ _ _ (hrep₁₀_rel x) (hrep₁₁_rel y))
        (fun x y => hInt₂ M _ _ _ _ (hrep₂₀_rel x) (hrep₂₁_rel y))
      let B10 := mkBilin M auxMap₁ auxMap₀ rep₁₁ rep₁₀ rep₂₁ rep₂₀
        hrep₁₁_a hrep₁₁_s hrep₁₀_a hrep₁₀_s hrep₂₁_a hrep₂₁_s hrep₂₀_a hrep₂₀_s
        (fun x y => hInt₁ M _ _ _ _ (hrep₁₁_rel x) (hrep₁₀_rel y))
        (fun x y => hInt₂ M _ _ _ _ (hrep₂₁_rel x) (hrep₂₀_rel y))
      let B11 := mkBilin M auxMap₁ auxMap₁ rep₁₁ rep₁₁ rep₂₁ rep₂₁
        hrep₁₁_a hrep₁₁_s hrep₁₁_a hrep₁₁_s hrep₂₁_a hrep₂₁_s hrep₂₁_a hrep₂₁_s
        (fun x y => hInt₁ M _ _ _ _ (hrep₁₁_rel x) (hrep₁₁_rel y))
        (fun x y => hInt₂ M _ _ _ _ (hrep₂₁_rel x) (hrep₂₁_rel y))
      have hQ_eq : (fun p : ℝ × K₀ => Q M p.1 p.2) = fun p =>
          B00 p.2 p.2 + p.1 * (B01 p.2 p.2 + B10 p.2 p.2) + (p.1 * p.1) * B11 p.2 p.2 := by
        ext ⟨τ, x⟩
        have hI1_00 := hInt₁ M _ _ _ _ (hrep₁₀_rel x) (hrep₁₀_rel x)
        have hI1_01 := hInt₁ M _ _ _ _ (hrep₁₀_rel x) (hrep₁₁_rel x)
        have hI1_10 := hInt₁ M _ _ _ _ (hrep₁₁_rel x) (hrep₁₀_rel x)
        have hI1_11 := hInt₁ M _ _ _ _ (hrep₁₁_rel x) (hrep₁₁_rel x)
        have hI2_00 := hInt₂ M _ _ _ _ (hrep₂₀_rel x) (hrep₂₀_rel x)
        have hI2_01 := hInt₂ M _ _ _ _ (hrep₂₀_rel x) (hrep₂₁_rel x)
        have hI2_10 := hInt₂ M _ _ _ _ (hrep₂₁_rel x) (hrep₂₀_rel x)
        have hI2_11 := hInt₂ M _ _ _ _ (hrep₂₁_rel x) (hrep₂₁_rel x)
        have hint1 : (∫ z in box M, metricPair₁ m₁ (rep₁ τ x) (rep₁ τ x) z) =
            (∫ z in box M, metricPair₁ m₁ (rep₁₀ x) (rep₁₀ x) z) +
            τ * ((∫ z in box M, metricPair₁ m₁ (rep₁₀ x) (rep₁₁ x) z) +
                 (∫ z in box M, metricPair₁ m₁ (rep₁₁ x) (rep₁₀ x) z)) +
            (τ * τ) * (∫ z in box M, metricPair₁ m₁ (rep₁₁ x) (rep₁₁ x) z) := by
          have hpw : ∀ z ∈ box M, metricPair₁ m₁ (rep₁ τ x) (rep₁ τ x) z =
              metricPair₁ m₁ (rep₁₀ x) (rep₁₀ x) z +
              τ * (metricPair₁ m₁ (rep₁₀ x) (rep₁₁ x) z +
                   metricPair₁ m₁ (rep₁₁ x) (rep₁₀ x) z) +
              (τ * τ) * metricPair₁ m₁ (rep₁₁ x) (rep₁₁ x) z := by
            intro z _
            unfold metricPair₁ rep₁
            rw [floerMetric_add_left, floerMetric_add_right, floerMetric_add_right,
              floerMetric_smul_left, floerMetric_smul_right, floerMetric_smul_left,
              floerMetric_smul_right]
            ring
          rw [setIntegral_congr_fun (measurableSet_box M) hpw]
          have h1a : IntegrableOn (fun z => metricPair₁ m₁ (rep₁₀ x) (rep₁₀ x) z +
              τ * (metricPair₁ m₁ (rep₁₀ x) (rep₁₁ x) z + metricPair₁ m₁ (rep₁₁ x) (rep₁₀ x) z))
              (box M) volume := hI1_00.add ((hI1_01.add hI1_10).const_mul τ)
          have h1b : IntegrableOn (fun z => τ * τ * metricPair₁ m₁ (rep₁₁ x) (rep₁₁ x) z)
              (box M) volume := hI1_11.const_mul (τ * τ)
          have h1c : IntegrableOn (fun z => τ * (metricPair₁ m₁ (rep₁₀ x) (rep₁₁ x) z +
              metricPair₁ m₁ (rep₁₁ x) (rep₁₀ x) z))
              (box M) volume := (hI1_01.add hI1_10).const_mul τ
          rw [integral_add h1a h1b, integral_add hI1_00 h1c,
            integral_mul_left, integral_mul_left, integral_add hI1_01 hI1_10]
        have hint2 : (∫ z in box M, metricPair₂ m₂ (rep₂ τ x) (rep₂ τ x) z) =
            (∫ z in box M, metricPair₂ m₂ (rep₂₀ x) (rep₂₀ x) z) +
            τ * ((∫ z in box M, metricPair₂ m₂ (rep₂₀ x) (rep₂₁ x) z) +
                 (∫ z in box M, metricPair₂ m₂ (rep₂₁ x) (rep₂₀ x) z)) +
            (τ * τ) * (∫ z in box M, metricPair₂ m₂ (rep₂₁ x) (rep₂₁ x) z) := by
          have hpw : ∀ z ∈ box M, metricPair₂ m₂ (rep₂ τ x) (rep₂ τ x) z =
              metricPair₂ m₂ (rep₂₀ x) (rep₂₀ x) z +
              τ * (metricPair₂ m₂ (rep₂₀ x) (rep₂₁ x) z +
                   metricPair₂ m₂ (rep₂₁ x) (rep₂₀ x) z) +
              (τ * τ) * metricPair₂ m₂ (rep₂₁ x) (rep₂₁ x) z := by
            intro z _
            unfold metricPair₂ rep₂
            rw [floerMetric_add_left, floerMetric_add_right, floerMetric_add_right,
              floerMetric_smul_left, floerMetric_smul_right, floerMetric_smul_left,
              floerMetric_smul_right]
            ring
          rw [setIntegral_congr_fun (measurableSet_box M) hpw]
          have h2a : IntegrableOn (fun z => metricPair₂ m₂ (rep₂₀ x) (rep₂₀ x) z +
              τ * (metricPair₂ m₂ (rep₂₀ x) (rep₂₁ x) z + metricPair₂ m₂ (rep₂₁ x) (rep₂₀ x) z))
              (box M) volume := hI2_00.add ((hI2_01.add hI2_10).const_mul τ)
          have h2b : IntegrableOn (fun z => τ * τ * metricPair₂ m₂ (rep₂₁ x) (rep₂₁ x) z)
              (box M) volume := hI2_11.const_mul (τ * τ)
          have h2c : IntegrableOn (fun z => τ * (metricPair₂ m₂ (rep₂₀ x) (rep₂₁ x) z +
              metricPair₂ m₂ (rep₂₁ x) (rep₂₀ x) z))
              (box M) volume := (hI2_01.add hI2_10).const_mul τ
          rw [integral_add h2a h2b, integral_add hI2_00 h2c,
            integral_mul_left, integral_mul_left, integral_add hI2_01 hI2_10]
        dsimp only [Q, B00, B01, B10, B11, mkBilin, LinearMap.mk₂_apply]
        rw [hint1, hint2]
        simp only [map_add, LinearMap.add_apply, _root_.map_smul, LinearMap.smul_apply, smul_eq_mul]
        ring
      rw [hQ_eq]
      exact (((bilin_continuous B00).comp continuous_snd).add
        (continuous_fst.mul (((bilin_continuous B01).comp continuous_snd).add
          ((bilin_continuous B10).comp continuous_snd)))).add
        ((continuous_fst.mul continuous_fst).mul ((bilin_continuous B11).comp continuous_snd))
    have hQ_nonneg : ∀ M τ x, 0 ≤ Q M τ x := by
      intro M τ x
      have h0 := I.nonneg (auxMap₀ x + τ • auxMap₁ x)
      have h1 : 0 ≤ ∫ z in box M, metricPair₁ m₁ (rep₁ τ x) (rep₁ τ x) z :=
        setIntegral_nonneg (measurableSet_box M) fun z _ => floerMetric_nonneg _ _ _ _
      have h2 : 0 ≤ ∫ z in box M, metricPair₂ m₂ (rep₂ τ x) (rep₂ τ x) z :=
        setIntegral_nonneg (measurableSet_box M) fun z _ => floerMetric_nonneg _ _ _ _
      dsimp only [Q]; linarith
    have hQ_mono : ∀ {M₁ M₂ : ℕ}, M₁ ≤ M₂ → ∀ τ x, Q M₁ τ x ≤ Q M₂ τ x := by
      intro M₁ M₂ hle τ x
      have h1 : (∫ z in box M₁, metricPair₁ m₁ (rep₁ τ x) (rep₁ τ x) z) ≤
          ∫ z in box M₂, metricPair₁ m₁ (rep₁ τ x) (rep₁ τ x) z :=
        setIntegral_mono_set (hInt₁ M₂ _ _ _ _ (hrep₁_rel τ x) (hrep₁_rel τ x))
          (Filter.Eventually.of_forall fun z => floerMetric_nonneg _ _ _ _)
          (Filter.Eventually.of_forall (box_mono hle))
      have h2 : (∫ z in box M₁, metricPair₂ m₂ (rep₂ τ x) (rep₂ τ x) z) ≤
          ∫ z in box M₂, metricPair₂ m₂ (rep₂ τ x) (rep₂ τ x) z :=
        setIntegral_mono_set (hInt₂ M₂ _ _ _ _ (hrep₂_rel τ x) (hrep₂_rel τ x))
          (Filter.Eventually.of_forall fun z => floerMetric_nonneg _ _ _ _)
          (Filter.Eventually.of_forall (box_mono hle))
      dsimp only [Q]; linarith
    have hQ_smul : ∀ M τ (a : ℝ) (x : K₀), Q M τ (a • x) = a ^ 2 * Q M τ x := by
      intro M τ a x
      have haux : auxMap₀ (a • x) + τ • auxMap₁ (a • x) = a • (auxMap₀ x + τ • auxMap₁ x) := by
        rw [_root_.map_smul, _root_.map_smul, smul_add, smul_comm]
      have h1 : (∫ z in box M, metricPair₁ m₁ (rep₁ τ (a • x)) (rep₁ τ (a • x)) z) =
          a ^ 2 * ∫ z in box M, metricPair₁ m₁ (rep₁ τ x) (rep₁ τ x) z := by
        rw [← integral_mul_left]
        exact setIntegral_congr_fun (measurableSet_box M) fun z _ => by
          have hr : rep₁ τ (a • x) z = a • rep₁ τ x z := by
            dsimp only [rep₁]
            rw [hrep₁₀_s, hrep₁₁_s, smul_add, smul_comm τ a]
          unfold metricPair₁
          rw [hr, floerMetric_smul_left, floerMetric_smul_right]; ring
      have h2 : (∫ z in box M, metricPair₂ m₂ (rep₂ τ (a • x)) (rep₂ τ (a • x)) z) =
          a ^ 2 * ∫ z in box M, metricPair₂ m₂ (rep₂ τ x) (rep₂ τ x) z := by
        rw [← integral_mul_left]
        exact setIntegral_congr_fun (measurableSet_box M) fun z _ => by
          have hr : rep₂ τ (a • x) z = a • rep₂ τ x z := by
            dsimp only [rep₂]
            rw [hrep₂₀_s, hrep₂₁_s, smul_add, smul_comm τ a]
          unfold metricPair₂
          rw [hr, floerMetric_smul_left, floerMetric_smul_right]; ring
      dsimp only [Q]
      rw [haux, h1, h2, _root_.map_smul, _root_.map_smul, LinearMap.smul_apply, smul_eq_mul,
        smul_eq_mul]
      ring
    have hQ_triv : ∀ τ, 0 ≤ τ → τ ≤ 1 → ∀ x : K₀, (∀ M : ℕ, Q M τ x = 0) → x = 0 := by
      intro τ _ _ x hxAll
      have hI0 : I.inner (auxMap₀ x + τ • auxMap₁ x) (auxMap₀ x + τ • auxMap₁ x) = 0 := by
        have h0 := hxAll 0
        dsimp only [Q] at h0
        have ha := I.nonneg (auxMap₀ x + τ • auxMap₁ x)
        have hb : 0 ≤ ∫ z in box 0, metricPair₁ m₁ (rep₁ τ x) (rep₁ τ x) z :=
          setIntegral_nonneg (measurableSet_box 0) fun z _ => floerMetric_nonneg _ _ _ _
        have hc : 0 ≤ ∫ z in box 0, metricPair₂ m₂ (rep₂ τ x) (rep₂ τ x) z :=
          setIntegral_nonneg (measurableSet_box 0) fun z _ => floerMetric_nonneg _ _ _ _
        linarith
      have haux0 : auxMap₀ x + τ • auxMap₁ x = 0 := (I.pos _).mp hI0
      have haux_eq : auxMap₀ x + τ • auxMap₁ x =
          auxAddCases ((dat₁.ψ τ x.1).1.1, (dat₂.ψ τ x.2).1.1) := by
        change auxAddCases (x.1.1.1, x.2.1.1) + τ • auxAddCases (dat₁.B x.1.1.1, dat₂.B x.2.1.1) = _
        rw [← _root_.map_smul, ← map_add]
        rfl
      have hp0 : ((dat₁.ψ τ x.1).1.1, (dat₂.ψ τ x.2).1.1) = (0, 0) :=
        auxAddCases_injective (by rw [← haux_eq, haux0]; exact (map_zero auxAddCases).symm)
      have ha₁ : (dat₁.ψ τ x.1).1.1 = 0 := congrArg Prod.fst hp0
      have ha₂ : (dat₂.ψ τ x.2).1.1 = 0 := congrArg Prod.snd hp0
      have hbox₁ : ∀ M : ℕ, ∀ᵐ z ∂(volume.restrict (box M)), rep₁ τ x z = 0 := by
        intro M
        have hM := hxAll M
        dsimp only [Q] at hM
        have ha := I.nonneg (auxMap₀ x + τ • auxMap₁ x)
        have hb : 0 ≤ ∫ z in box M, metricPair₁ m₁ (rep₁ τ x) (rep₁ τ x) z :=
          setIntegral_nonneg (measurableSet_box M) fun z _ => floerMetric_nonneg _ _ _ _
        have hc : 0 ≤ ∫ z in box M, metricPair₂ m₂ (rep₂ τ x) (rep₂ τ x) z :=
          setIntegral_nonneg (measurableSet_box M) fun z _ => floerMetric_nonneg _ _ _ _
        have hint0 : (∫ z in box M, metricPair₁ m₁ (rep₁ τ x) (rep₁ τ x) z) = 0 := by linarith
        have hae0 : metricPair₁ m₁ (rep₁ τ x) (rep₁ τ x) =ᵐ[volume.restrict (box M)] 0 :=
          (integral_eq_zero_iff_of_nonneg (fun z => floerMetric_nonneg _ _ _ _)
            (hInt₁ M _ _ _ _ (hrep₁_rel τ x) (hrep₁_rel τ x))).mp hint0
        filter_upwards [hae0] with z hz
        exact (floerMetric_eq_zero_iff _ _ _ _).mp hz
      have hper₁ : IsPeriodicAE (rep₁ τ x) :=
        (m₁.src.isRealization.rep_mem _ _ (hrep₁_rel τ x)).1
      have hw₁ : (dat₁.ψ τ x.1).1.2 = 0 :=
        source_eq_zero_of_ae_zero m₁.src (hrep₁_rel τ x)
          (ae_eq_zero_of_isPeriodicAE_of_strip hper₁ (ae_zero_on_strip_of_box hbox₁))
      have hbox₂ : ∀ M : ℕ, ∀ᵐ z ∂(volume.restrict (box M)), rep₂ τ x z = 0 := by
        intro M
        have hM := hxAll M
        dsimp only [Q] at hM
        have ha := I.nonneg (auxMap₀ x + τ • auxMap₁ x)
        have hb : 0 ≤ ∫ z in box M, metricPair₁ m₁ (rep₁ τ x) (rep₁ τ x) z :=
          setIntegral_nonneg (measurableSet_box M) fun z _ => floerMetric_nonneg _ _ _ _
        have hc : 0 ≤ ∫ z in box M, metricPair₂ m₂ (rep₂ τ x) (rep₂ τ x) z :=
          setIntegral_nonneg (measurableSet_box M) fun z _ => floerMetric_nonneg _ _ _ _
        have hint0 : (∫ z in box M, metricPair₂ m₂ (rep₂ τ x) (rep₂ τ x) z) = 0 := by linarith
        have hae0 : metricPair₂ m₂ (rep₂ τ x) (rep₂ τ x) =ᵐ[volume.restrict (box M)] 0 :=
          (integral_eq_zero_iff_of_nonneg (fun z => floerMetric_nonneg _ _ _ _)
            (hInt₂ M _ _ _ _ (hrep₂_rel τ x) (hrep₂_rel τ x))).mp hint0
        filter_upwards [hae0] with z hz
        exact (floerMetric_eq_zero_iff _ _ _ _).mp hz
      have hper₂ : IsPeriodicAE (rep₂ τ x) :=
        (m₂.src.isRealization.rep_mem _ _ (hrep₂_rel τ x)).1
      have hw₂ : (dat₂.ψ τ x.2).1.2 = 0 :=
        source_eq_zero_of_ae_zero m₂.src (hrep₂_rel τ x)
          (ae_eq_zero_of_isPeriodicAE_of_strip hper₂ (ae_zero_on_strip_of_box hbox₂))
      have hψ₁0 : dat₁.ψ τ x.1 = 0 := Subtype.ext (Prod.ext ha₁ hw₁)
      have hψ₂0 : dat₂.ψ τ x.2 = 0 := Subtype.ext (Prod.ext ha₂ hw₂)
      exact Prod.ext ((dat₁.ψ τ).injective (hψ₁0.trans (map_zero _).symm))
        ((dat₂.ψ τ).injective (hψ₂0.trans (map_zero _).symm))
    obtain ⟨c, M₀, hc_pos, hc_le⟩ :=
      exists_uniform_lower_bound_of_mono_quad_family Q hQ_cont hQ_nonneg hQ_mono hQ_smul hQ_triv
    refine ⟨c, (M₀ : ℝ) + 2, hc_pos, ?_⟩
    intro L d hd hL2 hL e he τ hτ0 hτ1 x
    have he_eq : e.toLinearMap ((dat₁.ψ τ x.1).1.1, (dat₂.ψ τ x.2).1.1) =
        auxMap₀ x + τ • auxMap₁ x := by
      have h1 : auxMap₀ x + τ • auxMap₁ x =
          auxAddCases ((dat₁.ψ τ x.1).1.1, (dat₂.ψ τ x.2).1.1) := by
        change auxAddCases (x.1.1.1, x.2.1.1) + τ • auxAddCases (dat₁.B x.1.1.1, dat₂.B x.2.1.1) = _
        rw [← _root_.map_smul, ← map_add]
        rfl
      rw [h1]
      ext i
      exact he (dat₁.ψ τ x.1).1.1 (dat₂.ψ τ x.2).1.1 i
    have hinner := d_inner_ge_box_sum d hd hL2 hL (hrep₁_rel τ x) (hrep₂_rel τ x)
    have hQle : Q M₀ τ x ≤
        gluedL2NormSq d hL2 I
          (d.preglueKernel e (dat₁.L τ) (dat₂.L τ) (dat₁.ψ τ x.1, dat₂.ψ τ x.2)) := by
      dsimp only [gluedL2NormSq, gluedL2Inner, FloerGluingDiagram.preglueKernel, Q]
      rw [he_eq]
      linarith
    exact (hc_le τ hτ0 hτ1 x).trans hQle
  · rcases not_forall.mp hLarge with ⟨M, hM⟩
    refine ⟨1, (M : ℝ) + 2, zero_lt_one, ?_⟩
    intro L d hd hL2 hL
    exact absurd ⟨L, d, hd, hL2, hL⟩ hM

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.L2Lower

end
