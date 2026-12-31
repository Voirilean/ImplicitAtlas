import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Limits.Jets
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Limits.WeakCalc

/-!
The jet energy of an arbitrary weak jet, the operations on jets used by the transport of neck
fields (translation, reflection, constants, cutoffs), and the integral estimates for the weights.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Limits

open MeasureTheory Filter Metric Set
open scoped Topology ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN

variable {ι : Type*} [Fintype ι]

/-- Pointwise energy of a jet up to order `k`. -/
def jE (k : ℕ) (H : List (Fin 2) → PlaneCoord → ι → ℝ) (y : PlaneCoord) : ℝ :=
  ∑ w : Word k, frameNormSq (H w.1 y)

theorem jE_nonneg (k : ℕ) (H : List (Fin 2) → PlaneCoord → ι → ℝ) (y : PlaneCoord) :
    0 ≤ jE k H y :=
  Finset.sum_nonneg fun _ _ => frameNormSq_nonneg' _

theorem frameNormSq_add_le (a b : ι → ℝ) :
    frameNormSq (a + b) ≤ 2 * (frameNormSq a + frameNormSq b) := by
  unfold frameNormSq
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Pi.add_apply]
  nlinarith [sq_nonneg (a i - b i)]

theorem jE_add_le (k : ℕ) (H K : List (Fin 2) → PlaneCoord → ι → ℝ) (y : PlaneCoord) :
    jE k (fun w y i => H w y i + K w y i) y ≤ 2 * (jE k H y + jE k K y) := by
  unfold jE
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_le_sum fun w _ => frameNormSq_add_le _ _

/-! ### Operations on jets -/

def shiftJ (τ : PlaneCoord) (H : List (Fin 2) → PlaneCoord → ι → ℝ) :
    List (Fin 2) → PlaneCoord → ι → ℝ := fun w y => H w (y + τ)

def reflJ (c : PlaneCoord) (H : List (Fin 2) → PlaneCoord → ι → ℝ) :
    List (Fin 2) → PlaneCoord → ι → ℝ := fun w y i => (-1 : ℝ) ^ w.length * H w (c - y) i

def constJ (c : ι → ℝ) : List (Fin 2) → PlaneCoord → ι → ℝ :=
  fun w _ => if w = [] then c else 0

def leibJ (χ : PlaneCoord → ℝ) (H : List (Fin 2) → PlaneCoord → ι → ℝ) :
    List (Fin 2) → PlaneCoord → ι → ℝ := fun w => leibR w.reverse χ H

theorem hasCovJet_add {U : Set PlaneCoord} (hU : IsOpen U) {k : ℕ}
    {f g : PlaneCoord → ι → ℝ} {F G : List (Fin 2) → PlaneCoord → ι → ℝ}
    (hF : HasCovJet U 0 k f F) (hG : HasCovJet U 0 k g G) :
    HasCovJet U 0 k (fun y i => f y i + g y i) (fun w y i => F w y i + G w y i) :=
  fun w hw => word_add hU w (hF w hw) (hG w hw)

theorem hasCovJet_const {U : Set PlaneCoord} (hU : IsOpen U) (c : ι → ℝ) (k : ℕ) :
    HasCovJet U 0 k (fun _ => c) (constJ c) :=
  fun w _ => word_const hU c w

theorem hasCovJet_shift {U : Set PlaneCoord} (hU : IsOpen U) (τ : PlaneCoord) {k : ℕ}
    {f : PlaneCoord → ι → ℝ} {H : List (Fin 2) → PlaneCoord → ι → ℝ}
    (hH : HasCovJet U 0 k f H) :
    HasCovJet ((fun y => y + τ) ⁻¹' U) 0 k (fun y => f (y + τ)) (shiftJ τ H) :=
  fun w hw => word_shift hU τ w (hH w hw)

theorem hasCovJet_refl {U : Set PlaneCoord} (hU : IsOpen U) (c : PlaneCoord) {k : ℕ}
    {f : PlaneCoord → ι → ℝ} {H : List (Fin 2) → PlaneCoord → ι → ℝ}
    (hH : HasCovJet U 0 k f H) :
    HasCovJet ((fun y => c - y) ⁻¹' U) 0 k (fun y => f (c - y)) (reflJ c H) :=
  fun w hw => word_reflect hU c w (hH w hw)

theorem hasCovJet_leibJ {U V : Set PlaneCoord} (hU : IsOpen U) (hV : IsOpen V) {k : ℕ}
    {χ : PlaneCoord → ℝ} (hχ : ContDiff ℝ ∞ χ) (hs : tsupport χ ∩ V ⊆ U)
    {f : PlaneCoord → ι → ℝ} {H : List (Fin 2) → PlaneCoord → ι → ℝ}
    (hH : HasCovJet U 0 k f H) :
    HasCovJet V 0 k (fun y i => χ y * f y i) (leibJ χ H) := by
  intro w hw
  have := leib_jet hU hV w.reverse χ f H hχ hs
    (fun w' hw' => hH w' (le_trans hw' (by simpa using hw)))
  rwa [List.reverse_reverse] at this

theorem jE_shiftJ (k : ℕ) (τ : PlaneCoord) (H : List (Fin 2) → PlaneCoord → ι → ℝ)
    (y : PlaneCoord) : jE k (shiftJ τ H) y = jE k H (y + τ) := rfl

theorem jE_reflJ (k : ℕ) (c : PlaneCoord) (H : List (Fin 2) → PlaneCoord → ι → ℝ)
    (y : PlaneCoord) : jE k (reflJ c H) y = jE k H (c - y) := by
  unfold jE frameNormSq reflJ
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun i _ => ?_
  rw [mul_pow, ← pow_mul, mul_comm w.1.length, pow_mul, neg_one_sq, one_pow, one_mul]

theorem jE_constJ (k : ℕ) (c : ι → ℝ) (y : PlaneCoord) :
    jE k (constJ c) y = frameNormSq c := by
  unfold jE
  rw [Finset.sum_eq_single (⟨[], Nat.zero_le _⟩ : Word k)]
  · simp [constJ]
  · intro w _ hw
    have h : w.1 ≠ [] := fun h => hw (Subtype.ext h)
    simp [constJ, h, frameNormSq]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The constant in the energy estimate for a cutoff. -/
def leibC (k : ℕ) (M : ℝ) : ℝ := (Fintype.card (Word k) : ℝ) * (4 ^ k * M ^ 2)

theorem leibC_nonneg (k : ℕ) (M : ℝ) : 0 ≤ leibC k M := by
  unfold leibC; positivity

theorem jE_leibJ_le {k : ℕ} {χ : PlaneCoord → ℝ} {M : ℝ} (hM : DB k χ M)
    (H : List (Fin 2) → PlaneCoord → ι → ℝ) (y : PlaneCoord) :
    jE k (leibJ χ H) y ≤ leibC k M * jE k H y := by
  have hB : ∀ i, 0 ≤ ∑ v : Word k, (H v.1 y i) ^ 2 :=
    fun i => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have e : jE k H y = ∑ i, ∑ v : Word k, (H v.1 y i) ^ 2 := by
    unfold jE frameNormSq
    rw [Finset.sum_comm]
  have key : ∀ w : Word k, frameNormSq (leibJ χ H w.1 y) ≤ (4 ^ k * M ^ 2) * jE k H y := by
    intro w
    have hlen : w.1.reverse.length ≤ k := by simpa using w.2
    rw [e, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 := leibR_bound w.1.reverse χ H y i M (Real.sqrt (∑ v : Word k, (H v.1 y i) ^ 2))
      (fun r hr z => hM r (le_trans hr hlen) z) (Real.sqrt_nonneg _)
      (fun v hv => by
        refine Real.abs_le_sqrt ?_
        exact Finset.single_le_sum (f := fun u : Word k => (H u.1 y i) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ ⟨v, le_trans hv hlen⟩))
    have hM0 : 0 ≤ M := hM.nonneg
    have h2 : |leibR w.1.reverse χ H y i| ≤
        2 ^ k * M * Real.sqrt (∑ v : Word k, (H v.1 y i) ^ 2) := by
      refine h1.trans ?_
      have h3 : (2 : ℝ) ^ w.1.reverse.length ≤ 2 ^ k := pow_le_pow_right₀ one_le_two hlen
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 hM0) (Real.sqrt_nonneg _)
    have h4 : (0 : ℝ) ≤ 2 ^ k * M * Real.sqrt (∑ v : Word k, (H v.1 y i) ^ 2) :=
      (abs_nonneg _).trans h2
    have h5 := pow_le_pow_left₀ (abs_nonneg _) h2 2
    rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt (hB i)] at h5
    have h6 : ((2 : ℝ) ^ k) ^ 2 = 4 ^ k := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [h6] at h5
    exact h5
  calc jE k (leibJ χ H) y = ∑ w : Word k, frameNormSq (leibJ χ H w.1 y) := rfl
    _ ≤ ∑ _w : Word k, (4 ^ k * M ^ 2) * jE k H y := Finset.sum_le_sum fun w _ => key w
    _ = leibC k M * jE k H y := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, leibC]
      ring

theorem jE_leibJ_zero {k : ℕ} {χ : PlaneCoord → ℝ} (H : List (Fin 2) → PlaneCoord → ι → ℝ)
    {y : PlaneCoord} (hy : y ∉ tsupport χ) : jE k (leibJ χ H) y = 0 := by
  refine Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun i _ => ?_
  rw [leibJ, leibR_zero w.1.reverse χ H y i hy]
  exact zero_pow two_ne_zero

theorem jE_aesm {U : Set PlaneCoord} {k : ℕ} {f : PlaneCoord → ι → ℝ}
    {H : List (Fin 2) → PlaneCoord → ι → ℝ}
    (hf : ∀ i, AEStronglyMeasurable (fun y => f y i) (volume.restrict U))
    (h : HasCovJet U 0 k f H) : AEStronglyMeasurable (jE k H) (volume.restrict U) := by
  show AEStronglyMeasurable (fun y => ∑ w : Word k, ∑ i, (H w.1 y i) ^ 2) (volume.restrict U)
  refine Finset.aestronglyMeasurable_sum _ fun w _ => ?_
  refine Finset.aestronglyMeasurable_sum _ fun i _ => ?_
  exact (word_aesm w.1 (h w.1 w.2) hf i).pow 2

/-- The energy of a jet of a periodic field is periodic almost everywhere. -/
theorem jE_periodic_ae {U : Set PlaneCoord} (hU : IsOpen U)
    (hT : (fun y : PlaneCoord => y + planeDir 0) ⁻¹' U = U) {k : ℕ}
    {g : PlaneCoord → ι → ℝ} {H : List (Fin 2) → PlaneCoord → ι → ℝ}
    (h : HasCovJet U 0 k g H) (hg : ∀ y ∈ U, g (y + planeDir 0) = g y) :
    ∀ᵐ y ∂volume.restrict U, jE k H (y + planeDir 0) = jE k H y := by
  have key : ∀ w : Word k, ∀ᵐ y ∂volume.restrict U, H w.1 (y + planeDir 0) = H w.1 y := by
    intro w
    have h1 := word_shift hU (planeDir 0) w.1 (h w.1 w.2)
    rw [hT] at h1
    have h2 : (fun y => g (y + planeDir 0)) =ᵐ[volume.restrict U] g := by
      filter_upwards [ae_restrict_mem hU.measurableSet] with y hy using hg y hy
    exact word_unique hU w.1 (word_congr w.1 h1 h2 EventuallyEq.rfl) (h w.1 w.2)
  filter_upwards [ae_all_iff.2 key] with y hy
  exact Finset.sum_congr rfl fun w _ => by rw [hy w]

/-! ### The piece norm in terms of a jet of `f - c` -/

theorem sum_pieceJets_eq_jE (k : ℕ) (c : ι → ℝ) (f : PlaneCoord → ι → ℝ)
    (G H : List (Fin 2) → PlaneCoord → ι → ℝ) (y : PlaneCoord) (h0 : H [] y = f y - c)
    (hw : ∀ w : List (Fin 2), w ≠ [] → w.length ≤ k → H w y = G w y) :
    ∑ j ∈ Finset.range (k + 1), (pieceJets c f G y j) ^ 2 = jE k H y := by
  rw [jE, ← sum_words k (fun w => frameNormSq (H w y))]
  refine Finset.sum_congr rfl fun j hj => ?_
  cases j with
  | zero =>
    simp only [pieceJets]
    rw [Real.sq_sqrt (frameNormSq_nonneg' _), Fintype.sum_unique]
    rw [List.ofFn_zero, h0]
  | succ j =>
    simp only [pieceJets]
    have hn : 0 ≤ covTensorNormSq G (j + 1) y :=
      Finset.sum_nonneg fun _ _ => frameNormSq_nonneg' _
    rw [Real.sq_sqrt hn]
    refine Finset.sum_congr rfl fun v _ => ?_
    have h1 : List.ofFn v ≠ [] := by
      rw [List.ofFn_succ]
      exact List.cons_ne_nil _ _
    have h2 : (List.ofFn v).length ≤ k := by
      rw [List.length_ofFn]
      exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    rw [hw _ h1 h2]

theorem piece_elim {r : CylinderRegion} {k : ℕ} {δ : ℝ} {c : ι → ℝ} {f : PlaneCoord → ι → ℝ}
    {s : ℝ} (h : HasPieceNormSq r 0 k δ c f s) :
    ∃ H, HasCovJet r.strip 0 k (fun y => f y - c) H ∧
      IntegrableOn (fun y => jE k H y * Real.exp (2 * δ * r.distance y)) r.period volume ∧
      s = frameNormSq c + ∫ y in r.period, jE k H y * Real.exp (2 * δ * r.distance y) := by
  obtain ⟨G, hG, hfin, hv⟩ := h
  refine ⟨fun w y i => G w y i + constJ (-c) w y i, ?_⟩
  have hH : HasCovJet r.strip 0 k (fun y => f y - c)
      (fun w y i => G w y i + constJ (-c) w y i) := by
    have := hasCovJet_add r.isOpen_strip hG (hasCovJet_const r.isOpen_strip (-c) k)
    have e : (fun (y : PlaneCoord) (i : ι) => f y i + (-c) i) = fun y => f y - c := by
      funext y i
      simp [sub_eq_add_neg]
    rwa [e] at this
  have hae : (fun y => (∑ j ∈ Finset.range (k + 1), (pieceJets c f G y j) ^ 2) *
      Real.exp (2 * δ * r.distance y)) =ᵐ[volume.restrict r.period]
      fun y => jE k (fun w y i => G w y i + constJ (-c) w y i) y *
        Real.exp (2 * δ * r.distance y) := by
    have h0 := ae_period_of_ae_strip (hH [] (Nat.zero_le _))
    filter_upwards [h0] with y hy
    rw [sum_pieceJets_eq_jE k c f G (fun w y i => G w y i + constJ (-c) w y i) y hy.symm
      (fun w hw _ => ?_)]
    funext i
    simp [constJ, hw]
  refine ⟨hH, ?_, ?_⟩
  · exact Integrable.congr hfin hae
  · rw [hv]
    congr 1
    exact integral_congr_ae hae

theorem piece_intro {r : CylinderRegion} {k : ℕ} {δ : ℝ} {c : ι → ℝ} {f : PlaneCoord → ι → ℝ}
    {H : List (Fin 2) → PlaneCoord → ι → ℝ}
    (hH : HasCovJet r.strip 0 k (fun y => f y - c) H)
    (hint : IntegrableOn (fun y => jE k H y * Real.exp (2 * δ * r.distance y)) r.period volume) :
    HasPieceNormSq r 0 k δ c f
      (frameNormSq c + ∫ y in r.period, jE k H y * Real.exp (2 * δ * r.distance y)) := by
  have hG : HasCovJet r.strip 0 k f (fun w y i => H w y i + constJ c w y i) := by
    have := hasCovJet_add r.isOpen_strip hH (hasCovJet_const r.isOpen_strip c k)
    have e : (fun (y : PlaneCoord) (i : ι) => (f y - c) i + c i) = f := by
      funext y i
      simp
    rwa [e] at this
  have hae : (fun y => (∑ j ∈ Finset.range (k + 1),
        (pieceJets c f (fun w y i => H w y i + constJ c w y i) y j) ^ 2) *
      Real.exp (2 * δ * r.distance y)) =ᵐ[volume.restrict r.period]
      fun y => jE k H y * Real.exp (2 * δ * r.distance y) := by
    have h0 := ae_period_of_ae_strip (hH [] (Nat.zero_le _))
    filter_upwards [h0] with y hy
    rw [sum_pieceJets_eq_jE k c f _ H y hy.symm (fun w hw _ => ?_)]
    funext i
    simp [constJ, hw]
  refine ⟨_, hG, Integrable.congr hint hae.symm, ?_⟩
  congr 1
  exact (integral_congr_ae hae).symm

/-! ### Periodic functions on a box -/

theorem ae_shift_strip {S : ℝ} {P : PlaneCoord → Prop} (t : ℝ)
    (h : ∀ᵐ y ∂volume.restrict (CylinderRegion.finite 0 S).strip, P y) :
    ∀ᵐ y ∂volume.restrict (CylinderRegion.finite 0 S).strip, P (y + t • planeDir 0) := by
  have hm : MeasurableSet (CylinderRegion.finite 0 S).strip :=
    (CylinderRegion.isOpen_strip _).measurableSet
  have he : (fun y : PlaneCoord => y + t • planeDir 0) ⁻¹' (CylinderRegion.finite 0 S).strip =
      (CylinderRegion.finite 0 S).strip := by
    ext y
    have h1 : (y + t • planeDir 0) 1 = y 1 := by simp [planeDir]
    simp only [CylinderRegion.strip, mem_preimage, mem_setOf_eq, h1]
  have hmp := (measurePreserving_add_right volume (t • planeDir 0)).restrict_preimage hm
  rw [he] at hmp
  exact hmp.quasiMeasurePreserving.ae h

/-- A nonnegative function which is periodic has at most four times the integral over one period
on a box of length four. -/
theorem box_le {S : ℝ} {F : PlaneCoord → ℝ} (hF0 : ∀ y, 0 ≤ F y)
    (hper : ∀ᵐ y ∂volume.restrict (CylinderRegion.finite 0 S).strip,
      F (y + planeDir 0) = F y)
    (hint : IntegrableOn F (CylinderRegion.finite 0 S).period volume)
    {B : Set PlaneCoord} (hB : MeasurableSet B)
    (hsub : ∀ y ∈ B, -2 ≤ y 0 ∧ y 0 < 2 ∧ 0 ≤ y 1 ∧ y 1 ≤ S) :
    IntegrableOn F B volume ∧
      ∫ y in B, F y ≤ 4 * ∫ y in (CylinderRegion.finite 0 S).period, F y := by
  set P := (CylinderRegion.finite 0 S).period with hP
  have hPm : MeasurableSet P := by
    have h0 : Continuous fun y : PlaneCoord => y 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
    have h1 : Continuous fun y : PlaneCoord => y 1 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
    show MeasurableSet {y : PlaneCoord | 0 ≤ y 0 ∧ y 0 < 1 ∧ (0 ≤ y 1 ∧ y 1 ≤ S)}
    exact ((isClosed_le continuous_const h0).measurableSet).inter
      (((isOpen_lt h0 continuous_const).measurableSet).inter
        ((isClosed_le continuous_const h1).measurableSet.inter
          (isClosed_le h1 continuous_const).measurableSet))
  -- periodicity for the four shifts
  have p1 : ∀ᵐ y ∂volume.restrict (CylinderRegion.finite 0 S).strip,
      F (y + (1 : ℝ) • planeDir 0) = F y := by simpa only [one_smul] using hper
  have m1 : ∀ᵐ y ∂volume.restrict (CylinderRegion.finite 0 S).strip,
      F (y + (-1 : ℝ) • planeDir 0) = F y := by
    filter_upwards [ae_shift_strip (-1) p1] with y hy
    have e : y + (-1 : ℝ) • planeDir 0 + (1 : ℝ) • planeDir 0 = y := by
      rw [add_assoc, ← add_smul]
      norm_num
    rw [e] at hy
    exact hy.symm
  have m2 : ∀ᵐ y ∂volume.restrict (CylinderRegion.finite 0 S).strip,
      F (y + (-2 : ℝ) • planeDir 0) = F y := by
    filter_upwards [ae_shift_strip (-1) m1, m1] with y hy hy'
    have e : y + (-1 : ℝ) • planeDir 0 + (-1 : ℝ) • planeDir 0 = y + (-2 : ℝ) • planeDir 0 := by
      rw [add_assoc, ← add_smul]
      norm_num
    rw [e] at hy
    rw [hy, hy']
  have m0 : ∀ᵐ y ∂volume.restrict (CylinderRegion.finite 0 S).strip,
      F (y + (0 : ℝ) • planeDir 0) = F y :=
    Eventually.of_forall fun y => by rw [zero_smul, add_zero]
  let s : Finset ℝ := {-2, -1, 0, 1}
  have hs : ∀ t ∈ s, ∀ᵐ y ∂volume.restrict (CylinderRegion.finite 0 S).strip,
      F (y + t • planeDir 0) = F y := by
    intro t ht
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    exacts [m2, m1, m0, p1]
  let T : ℝ → PlaneCoord → PlaneCoord := fun t y => y + -(t • planeDir 0)
  have hT : ∀ t, MeasurePreserving (T t) volume volume := fun t =>
    measurePreserving_add_right volume (-(t • planeDir 0))
  have hTe : ∀ t, MeasurableEmbedding (T t) := fun t =>
    (Homeomorph.addRight (-(t • planeDir 0))).measurableEmbedding
  set A : ℝ → Set PlaneCoord := fun t => T t ⁻¹' P with hA
  have hAm : ∀ t, MeasurableSet (A t) := fun t => hPm.preimage (hT t).measurable
  have hcancel : ∀ t (y : PlaneCoord), T t y + t • planeDir 0 = y := fun t y =>
    neg_add_cancel_right y (t • planeDir 0)
  have haeP : ∀ t ∈ s, (fun z => F (z + t • planeDir 0)) =ᵐ[volume.restrict P] F := by
    intro t ht
    exact ae_period_of_ae_strip (hs t ht)
  have hIA : ∀ t ∈ s, IntegrableOn F (A t) volume ∧ ∫ y in A t, F y = ∫ y in P, F y := by
    intro t ht
    have hg : IntegrableOn (fun z => F (z + t • planeDir 0)) P volume :=
      Integrable.congr hint (haeP t ht).symm
    have e : (fun z => F (z + t • planeDir 0)) ∘ T t = F := by
      funext y
      rw [Function.comp_apply, hcancel]
    have h1 := ((hT t).integrableOn_comp_preimage (hTe t)).2 hg
    rw [e] at h1
    have h2 := (hT t).setIntegral_preimage_emb (hTe t) (fun z => F (z + t • planeDir 0)) P
    simp only [hcancel] at h2
    exact ⟨h1, h2.trans (integral_congr_ae (haeP t ht))⟩
  have hcover : ∀ y, B.indicator F y ≤ ∑ t ∈ s, (A t).indicator F y := by
    intro y
    have h0 : ∀ t ∈ s, 0 ≤ (A t).indicator F y :=
      fun t _ => indicator_nonneg (fun z _ => hF0 z) y
    by_cases hy : y ∈ B
    · rw [indicator_of_mem hy]
      obtain ⟨h1, h2, h3, h4⟩ := hsub y hy
      have hfl : ((⌊y 0⌋ : ℤ) : ℝ) ∈ s := by
        have a1 : (-2 : ℤ) ≤ ⌊y 0⌋ := Int.le_floor.2 (by exact_mod_cast h1)
        have a2 : ⌊y 0⌋ < 2 := Int.floor_lt.2 (by exact_mod_cast h2)
        have a3 : ⌊y 0⌋ = -2 ∨ ⌊y 0⌋ = -1 ∨ ⌊y 0⌋ = 0 ∨ ⌊y 0⌋ = 1 := by omega
        rcases a3 with h | h | h | h <;> rw [h] <;> simp [s]
      have hmem : y ∈ A (⌊y 0⌋ : ℤ) := by
        have e0 : (T (⌊y 0⌋ : ℤ) y) 0 = y 0 - ⌊y 0⌋ := by
          simp [T, planeDir, sub_eq_add_neg]
        have e1 : (T (⌊y 0⌋ : ℤ) y) 1 = y 1 := by
          simp [T, planeDir]
        show 0 ≤ (T (⌊y 0⌋ : ℤ) y) 0 ∧ (T (⌊y 0⌋ : ℤ) y) 0 < 1 ∧
          (0 ≤ (T (⌊y 0⌋ : ℤ) y) 1 ∧ (T (⌊y 0⌋ : ℤ) y) 1 ≤ S)
        rw [e0, e1]
        refine ⟨?_, ?_, h3, h4⟩
        · have := Int.floor_le (y 0); linarith
        · have := Int.lt_floor_add_one (y 0); linarith
      calc F y = (A (⌊y 0⌋ : ℤ)).indicator F y := (indicator_of_mem hmem F).symm
        _ ≤ ∑ t ∈ s, (A t).indicator F y :=
          Finset.single_le_sum (f := fun t => (A t).indicator F y) h0 hfl
    · rw [indicator_of_not_mem hy]
      exact Finset.sum_nonneg h0
  have hsumint : Integrable (fun y => ∑ t ∈ s, (A t).indicator F y) volume :=
    integrable_finset_sum s fun t ht => (hIA t ht).1.integrable_indicator (hAm t)
  have hBint : IntegrableOn F B volume := by
    have hU : IntegrableOn F (⋃ t ∈ s, A t) volume :=
      integrableOn_finset_iUnion.2 fun t ht => (hIA t ht).1
    refine hU.mono_set fun y hy => ?_
    by_contra hc
    have h0 : ∑ t ∈ s, (A t).indicator F y = 0 :=
      Finset.sum_eq_zero fun t ht =>
        indicator_of_not_mem (fun hh => hc (mem_iUnion₂.2 ⟨t, ht, hh⟩)) F
    obtain ⟨h1, h2, h3, h4⟩ := hsub y hy
    have hfl : ∃ t ∈ s, y ∈ A t := by
      have a1 : (-2 : ℤ) ≤ ⌊y 0⌋ := Int.le_floor.2 (by exact_mod_cast h1)
      have a2 : ⌊y 0⌋ < 2 := Int.floor_lt.2 (by exact_mod_cast h2)
      have a3 : ⌊y 0⌋ = -2 ∨ ⌊y 0⌋ = -1 ∨ ⌊y 0⌋ = 0 ∨ ⌊y 0⌋ = 1 := by omega
      refine ⟨(⌊y 0⌋ : ℤ), ?_, ?_⟩
      · rcases a3 with h | h | h | h <;> rw [h] <;> simp [s]
      · have e0 : (T (⌊y 0⌋ : ℤ) y) 0 = y 0 - ⌊y 0⌋ := by
          simp [T, planeDir, sub_eq_add_neg]
        have e1 : (T (⌊y 0⌋ : ℤ) y) 1 = y 1 := by
          simp [T, planeDir]
        show 0 ≤ (T (⌊y 0⌋ : ℤ) y) 0 ∧ (T (⌊y 0⌋ : ℤ) y) 0 < 1 ∧
          (0 ≤ (T (⌊y 0⌋ : ℤ) y) 1 ∧ (T (⌊y 0⌋ : ℤ) y) 1 ≤ S)
        rw [e0, e1]
        refine ⟨?_, ?_, h3, h4⟩
        · have := Int.floor_le (y 0); linarith
        · have := Int.lt_floor_add_one (y 0); linarith
    obtain ⟨t, ht, hm⟩ := hfl
    exact hc (mem_iUnion₂.2 ⟨t, ht, hm⟩)
  refine ⟨hBint, ?_⟩
  calc ∫ y in B, F y = ∫ y, B.indicator F y := (integral_indicator hB).symm
    _ ≤ ∫ y, ∑ t ∈ s, (A t).indicator F y :=
      integral_mono (hBint.integrable_indicator hB) hsumint hcover
    _ = ∑ t ∈ s, ∫ y in A t, F y := by
      rw [integral_finset_sum s fun t ht => (hIA t ht).1.integrable_indicator (hAm t)]
      exact Finset.sum_congr rfl fun t _ => integral_indicator (hAm t)
    _ = ∑ _t ∈ s, ∫ y in P, F y := Finset.sum_congr rfl fun t ht => (hIA t ht).2
    _ = 4 * ∫ y in P, F y := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have : s.card = 4 := by
        have e1 : (-2 : ℝ) ∉ ({-1, 0, 1} : Finset ℝ) := by norm_num
        have e2 : (-1 : ℝ) ∉ ({0, 1} : Finset ℝ) := by norm_num
        have e3 : (0 : ℝ) ∉ ({1} : Finset ℝ) := by norm_num
        simp only [s]
        rw [Finset.card_insert_of_not_mem e1, Finset.card_insert_of_not_mem e2,
          Finset.card_insert_of_not_mem e3, Finset.card_singleton]
      rw [this]
      norm_num

/-! ### The weight integrals -/

theorem integral_exp_half {δ S : ℝ} (hδ : 0 < δ) :
    ∫ s in (0 : ℝ)..(S / 2), Real.exp (2 * δ * s) = (Real.exp (δ * S) - 1) / (2 * δ) := by
  have h2 : (2 * δ) ≠ 0 := by positivity
  rw [intervalIntegral.integral_comp_mul_left Real.exp h2, integral_exp, mul_zero, Real.exp_zero,
    smul_eq_mul]
  have e : 2 * δ * (S / 2) = δ * S := by ring
  rw [e, inv_mul_eq_div]

theorem integral_neck_weight_line {δ S : ℝ} (hδ : 0 < δ) (hS : 0 ≤ S) :
    ∫ s in Icc 0 S, Real.exp (2 * δ * min (s - 0) (S - s)) ≤ Real.exp (δ * S) / δ := by
  have hc : Continuous fun s : ℝ => Real.exp (2 * δ * min (s - 0) (S - s)) := by fun_prop
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hS,
    ← intervalIntegral.integral_add_adjacent_intervals (b := S / 2)
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have h1 : ∫ s in (0 : ℝ)..(S / 2), Real.exp (2 * δ * min (s - 0) (S - s)) ≤
      (Real.exp (δ * S) - 1) / (2 * δ) := by
    rw [← integral_exp_half hδ]
    refine intervalIntegral.integral_mono_on (by linarith) (hc.intervalIntegrable _ _)
      ((by fun_prop : Continuous fun s : ℝ => Real.exp (2 * δ * s)).intervalIntegrable _ _)
      (fun s _ => Real.exp_le_exp.2 ?_)
    exact mul_le_mul_of_nonneg_left (le_trans (min_le_left _ _) (by rw [sub_zero]))
      (by positivity)
  have h2 : ∫ s in (S / 2)..S, Real.exp (2 * δ * min (s - 0) (S - s)) ≤
      (Real.exp (δ * S) - 1) / (2 * δ) := by
    have e : ∫ s in (S / 2)..S, Real.exp (2 * δ * (S - s)) =
        ∫ s in (0 : ℝ)..(S / 2), Real.exp (2 * δ * s) := by
      rw [intervalIntegral.integral_comp_sub_left (fun u => Real.exp (2 * δ * u)) S]
      congr 1 <;> ring
    rw [← integral_exp_half hδ, ← e]
    refine intervalIntegral.integral_mono_on (by linarith) (hc.intervalIntegrable _ _)
      ((by fun_prop : Continuous fun s : ℝ =>
        Real.exp (2 * δ * (S - s))).intervalIntegrable _ _)
      (fun s _ => Real.exp_le_exp.2 ?_)
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
  have h3 : (Real.exp (δ * S) - 1) / (2 * δ) + (Real.exp (δ * S) - 1) / (2 * δ) ≤
      Real.exp (δ * S) / δ := by
    have e : (Real.exp (δ * S) - 1) / (2 * δ) + (Real.exp (δ * S) - 1) / (2 * δ) =
        (Real.exp (δ * S) - 1) / δ := by
      field_simp
      ring
    rw [e]
    exact div_le_div_of_nonneg_right (by linarith) hδ.le
  linarith

theorem integral_neck_weight {δ S : ℝ} (hδ : 0 < δ) (hS : 0 ≤ S) :
    IntegrableOn (fun y => Real.exp (2 * δ * (CylinderRegion.finite 0 S).distance y))
      (CylinderRegion.finite 0 S).period volume ∧
    ∫ y in (CylinderRegion.finite 0 S).period,
      Real.exp (2 * δ * (CylinderRegion.finite 0 S).distance y) ≤ Real.exp (δ * S) / δ := by
  let e : PlaneCoord ≃ᵐ ℝ × ℝ :=
    (EuclideanSpace.measurableEquiv (Fin 2)).trans MeasurableEquiv.finTwoArrow
  have he : MeasurePreserving e volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp (EuclideanSpace.volume_preserving_measurableEquiv (Fin 2))
  have hP : (CylinderRegion.finite 0 S).period = e ⁻¹' (Ico 0 1 ×ˢ Icc 0 S) := by
    ext y
    show (0 ≤ y 0 ∧ y 0 < 1 ∧ (0 ≤ y 1 ∧ y 1 ≤ S)) ↔
      ((0 ≤ y 0 ∧ y 0 < 1) ∧ (0 ≤ y 1 ∧ y 1 ≤ S))
    exact and_assoc.symm
  have hfun : (fun y => Real.exp (2 * δ * (CylinderRegion.finite 0 S).distance y)) =
      (fun p : ℝ × ℝ => Real.exp (2 * δ * min (p.2 - 0) (S - p.2))) ∘ e := rfl
  have hc : Continuous fun p : ℝ × ℝ => Real.exp (2 * δ * min (p.2 - 0) (S - p.2)) := by
    fun_prop
  have hint : IntegrableOn (fun p : ℝ × ℝ => Real.exp (2 * δ * min (p.2 - 0) (S - p.2)))
      (Ico 0 1 ×ˢ Icc 0 S) volume :=
    (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono (Ico_subset_Icc_self (a := (0 : ℝ)) (b := 1)) (Subset.refl _))
  refine ⟨?_, ?_⟩
  · rw [hP, hfun]
    exact (he.integrableOn_comp_preimage e.measurableEmbedding).2 hint
  · have h1 := he.setIntegral_preimage_emb e.measurableEmbedding
      (fun p : ℝ × ℝ => Real.exp (2 * δ * min (p.2 - 0) (S - p.2))) (Ico 0 1 ×ˢ Icc 0 S)
    rw [hP]
    refine le_of_eq_of_le (Eq.trans rfl h1) ?_
    have h2 := setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
      (fun _ : ℝ => (1 : ℝ)) (fun s : ℝ => Real.exp (2 * δ * min (s - 0) (S - s)))
      (Ico 0 1) (Icc 0 S)
    simp only [one_mul] at h2
    rw [Measure.volume_eq_prod, h2, setIntegral_const, Real.volume_Ico]
    simp only [sub_zero, ENNReal.ofReal_one, ENNReal.one_toReal, one_smul, one_mul]
    have h3 := integral_neck_weight_line hδ hS
    simpa only [sub_zero] using h3

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Limits
