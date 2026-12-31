import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Sobolev.Translate

/-!
# Integer Horizontal Shifts and Local Ball Integral Bounds on Cylinders

Proves horizontal shift invariance of `CylinderRegion.strip`, `CylinderRegion.distance`,
and `pieceJets` energy, and bounds the unweighted `H^k` ball integral on `Metric.ball y (1/16)`
by the weighted period integral from `HasPieceNormSq`.
-/

set_option maxHeartbeats 800000

noncomputable section
open scoped Manifold ContDiff BigOperators
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyFibres
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert
open MeasureTheory Set Topology Filter AN EL DM

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Sobolev

/-! ### 1. Integer horizontal shifts on `CylinderRegion` -/

def intShift (n : ℤ) : PlaneCoord := (n : ℝ) • planeDir 0
lemma intShift_apply_zero (n : ℤ) : intShift n 0 = (n : ℝ) := by simp [intShift, planeDir]
lemma intShift_apply_one (n : ℤ) : intShift n 1 = 0 := by simp [intShift, planeDir]
lemma intShift_zero : intShift 0 = 0 := by simp [intShift]
lemma intShift_add (m n : ℤ) : intShift (m + n) = intShift m + intShift n := by
  simp [intShift, add_smul]
lemma intShift_one : intShift 1 = planeDir 0 := by simp [intShift]

lemma mem_strip_add_intShift (reg : CylinderRegion) (n : ℤ) (x : PlaneCoord) :
    x + intShift n ∈ reg.strip ↔ x ∈ reg.strip := by
  have h1 : (x + intShift n) 1 = x 1 := by
    rw [PiLp.add_apply, intShift_apply_one, add_zero]
  cases reg <;> simp [CylinderRegion.strip, h1]

lemma mem_strip_intShift_add (reg : CylinderRegion) (n : ℤ) (x : PlaneCoord) :
    intShift n + x ∈ reg.strip ↔ x ∈ reg.strip := by
  rw [add_comm]; exact mem_strip_add_intShift reg n x

lemma distance_add_intShift (reg : CylinderRegion) (n : ℤ) (x : PlaneCoord) :
    reg.distance (x + intShift n) = reg.distance x := by
  have h1 : (x + intShift n) 1 = x 1 := by
    rw [PiLp.add_apply, intShift_apply_one, add_zero]
  cases reg <;> simp [CylinderRegion.distance, h1]

lemma distance_intShift_add (reg : CylinderRegion) (n : ℤ) (x : PlaneCoord) :
    reg.distance (intShift n + x) = reg.distance x := by
  rw [add_comm]; exact distance_add_intShift reg n x

private lemma coord_abs_le_norm (x : PlaneCoord) (i : Fin 2) : |x i| ≤ ‖x‖ := by
  rw [EuclideanSpace.norm_eq]
  refine Real.le_sqrt_of_sq_le ?_
  rw [sq_abs]
  have h := Finset.single_le_sum (f := fun j : Fin 2 => ‖x j‖ ^ 2)
    (fun j _ => sq_nonneg ‖x j‖) (Finset.mem_univ i)
  simpa [Real.norm_eq_abs, sq_abs] using h

lemma distance_sub_le (reg : CylinderRegion) (x y : PlaneCoord) :
    |reg.distance x - reg.distance y| ≤ ‖x - y‖ := by
  have h1 : |x 1 - y 1| ≤ ‖x - y‖ := by simpa using coord_abs_le_norm (x - y) (1 : Fin 2)
  cases reg with
  | positive a => simpa [CylinderRegion.distance] using h1
  | negative b =>
    simp only [CylinderRegion.distance]
    rw [show (b - x 1) - (b - y 1) = -(x 1 - y 1) by ring, abs_neg]; exact h1
  | finite a b =>
    simp only [CylinderRegion.distance]
    have hlo : -|x 1 - y 1| ≤ x 1 - y 1 := neg_abs_le (x 1 - y 1)
    have hhi : x 1 - y 1 ≤ |x 1 - y 1| := le_abs_self (x 1 - y 1)
    have hmin : |min (x 1 - a) (b - x 1) - min (y 1 - a) (b - y 1)| ≤ |x 1 - y 1| := by
      rcases le_total (x 1 - a) (b - x 1) with hx | hx <;>
      rcases le_total (y 1 - a) (b - y 1) with hy | hy
      · rw [min_eq_left hx, min_eq_left hy, abs_le]; constructor <;> linarith
      · rw [min_eq_left hx, min_eq_right hy, abs_le]; constructor <;> linarith
      · rw [min_eq_right hx, min_eq_left hy, abs_le]; constructor <;> linarith
      · rw [min_eq_right hx, min_eq_right hy, abs_le]; constructor <;> linarith
    exact hmin.trans h1

/-! ### 2. Periodicity of `f` and its weak covariant jet `G` -/

private lemma ae_shift_right {α : Type*} {reg : CylinderRegion} (n : ℤ)
    {p q : PlaneCoord → α} (h : p =ᵐ[volume.restrict reg.strip] q) :
    (fun x => p (x + intShift n)) =ᵐ[volume.restrict reg.strip] (fun x => q (x + intShift n)) := by
  have hmp : MeasurePreserving (fun x : PlaneCoord => x + intShift n) volume volume :=
    measurePreserving_add_right volume (intShift n)
  have h1 : ∀ᵐ z ∂volume, z ∈ reg.strip → p z = q z :=
    (ae_restrict_iff' reg.isOpen_strip.measurableSet).mp h
  exact (ae_restrict_iff' reg.isOpen_strip.measurableSet).mpr
    ((hmp.quasiMeasurePreserving.ae h1).mono fun x hx hxS =>
      hx ((mem_strip_add_intShift reg n x).mpr hxS))

lemma isPeriodicIn_intShift {ι : Type*} {reg : CylinderRegion} {f : PlaneCoord → ι → ℝ}
    (hper : IsPeriodicIn reg f) (n : ℤ) :
    (fun x => f (intShift n + x)) =ᵐ[volume.restrict reg.strip] f := by
  have hnat : ∀ k : ℕ, (fun x => f (x + intShift (k : ℤ))) =ᵐ[volume.restrict reg.strip] f := by
    intro k; induction k with
    | zero => filter_upwards with x; simp [intShift_zero]
    | succ k ih =>
      have h1 : (fun x => f (x + intShift ((k : ℤ) + 1))) =ᵐ[volume.restrict reg.strip]
          (fun x => f (x + intShift (k : ℤ))) := by
        filter_upwards [ae_shift_right (reg := reg) (k : ℤ) hper] with x hx
        have heq : x + intShift ((k : ℤ) + 1) = x + intShift (k : ℤ) + planeDir 0 := by
          rw [intShift_add, intShift_one, add_assoc]
        rwa [heq]
      simpa [Nat.cast_succ] using h1.trans ih
  have hneg : ∀ k : ℕ, (fun x => f (x + intShift (-(k : ℤ)))) =ᵐ[volume.restrict reg.strip] f := by
    intro k; induction k with
    | zero => filter_upwards with x; simp [intShift_zero]
    | succ k ih =>
      have h1 := ae_shift_right (reg := reg) (-((k : ℤ) + 1)) hper
      have h2 : (fun x => f (x + intShift (-((k : ℤ) + 1)))) =ᵐ[volume.restrict reg.strip]
          (fun x => f (x + intShift (-(k : ℤ)))) := by
        filter_upwards [h1.symm] with x hx
        have heq : x + intShift (-((k : ℤ) + 1)) + planeDir 0 = x + intShift (-(k : ℤ)) := by
          rw [← intShift_one, add_assoc, ← intShift_add, show -((k : ℤ) + 1) + 1 = -(k : ℤ) by omega]
        rwa [heq] at hx
      simpa [Nat.cast_succ] using h2.trans ih
  have hadd : (fun x => f (x + intShift n)) =ᵐ[volume.restrict reg.strip] f := by
    cases n with
    | ofNat k => exact hnat k
    | negSucc k => exact hneg (k + 1)
  filter_upwards [hadd] with x hx; rwa [add_comm]

lemma pieceJets_sub_const_eq {ι : Type*} [Fintype ι] (c : ι → ℝ)
    (f : PlaneCoord → ι → ℝ) (G : List (Fin 2) → PlaneCoord → ι → ℝ) (x : PlaneCoord) (j : ℕ) :
    pieceJets 0 (fun z => f z - c) (fun w z => if w = [] then f z - c else G w z) x j =
      pieceJets c f G x j := by
  cases j with
  | zero => simp [pieceJets]
  | succ m =>
    simp only [pieceJets, covTensorNormSq]
    congr 1
    refine Finset.sum_congr rfl fun w _ => ?_
    have hne : List.ofFn w ≠ [] := by
      intro h; have := congrArg List.length h; simp at this
    simp [hne]

lemma pieceJets_energy_intShift_ae {ι : Type*} [Fintype ι]
    {reg : CylinderRegion} {k : ℕ} {f : PlaneCoord → ι → ℝ}
    {G : List (Fin 2) → PlaneCoord → ι → ℝ}
    (hper : IsPeriodicIn reg f) (hG : HasCovJet reg.strip 0 k f G) (c : ι → ℝ) (n : ℤ) :
    (fun x => ∑ j ∈ Finset.range (k + 1), (pieceJets c f G (intShift n + x) j) ^ 2)
      =ᵐ[volume.restrict reg.strip]
    (fun x => ∑ j ∈ Finset.range (k + 1), (pieceJets c f G x j) ^ 2) := by
  have hf_shift : (fun x => f (intShift n + x)) =ᵐ[volume.restrict reg.strip] f :=
    isPeriodicIn_intShift hper n
  have hG_shift : HasCovJet reg.strip 0 k (fun x => f (intShift n + x))
      (fun w x => G w (intShift n + x)) :=
    hasCovJet_comp_add_left reg.isOpen_strip reg.isOpen_strip (intShift n)
      (fun x hx => (mem_strip_intShift_add reg n x).mpr hx) hG
  have hGw : ∀ (j : Fin k) (w : Fin (j.1 + 1) → Fin 2),
      (fun x => G (List.ofFn w) (intShift n + x)) =ᵐ[volume.restrict reg.strip]
        G (List.ofFn w) := by
    intro j w
    have hlen : (List.ofFn w).length ≤ k := by simp; omega
    exact chartWeakCovWord_zero_ae_unique reg.isOpen_strip (List.ofFn w) hf_shift
      (hG_shift (List.ofFn w) hlen) (hG (List.ofFn w) hlen)
  have hall : ∀ᵐ x ∂(volume.restrict reg.strip),
      f (intShift n + x) = f x ∧
      ∀ (j : Fin k) (w : Fin (j.1 + 1) → Fin 2),
        G (List.ofFn w) (intShift n + x) = G (List.ofFn w) x :=
    hf_shift.and (ae_all_iff.mpr fun j => ae_all_iff.mpr fun w => hGw j w)
  filter_upwards [hall] with x ⟨hfx, hGx⟩
  refine Finset.sum_congr rfl fun j hj => ?_
  cases j with
  | zero => simp [pieceJets, hfx]
  | succ m =>
    have hm : m < k := Nat.lt_of_succ_lt_succ (Finset.mem_range.mp hj)
    simp only [pieceJets, covTensorNormSq]
    congr 2
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [hGx ⟨m, hm⟩ w]

/-! ### 3. Local unweighted integral bound on a ball inside `reg.strip` -/

private lemma ball_subset_three_strips (y : PlaneCoord) :
    Metric.ball y (1 / 16 : ℝ) ⊆
      (Metric.ball y (1 / 16 : ℝ) ∩ {z : PlaneCoord | ((⌊y 0⌋ - 1 : ℤ) : ℝ) ≤ z 0 ∧ z 0 < ((⌊y 0⌋ - 1 : ℤ) : ℝ) + 1}) ∪
      ((Metric.ball y (1 / 16 : ℝ) ∩ {z : PlaneCoord | (⌊y 0⌋ : ℝ) ≤ z 0 ∧ z 0 < (⌊y 0⌋ : ℝ) + 1}) ∪
       (Metric.ball y (1 / 16 : ℝ) ∩ {z : PlaneCoord | ((⌊y 0⌋ + 1 : ℤ) : ℝ) ≤ z 0 ∧ z 0 < ((⌊y 0⌋ + 1 : ℤ) : ℝ) + 1})) := by
  intro z hz
  have hdist : |z 0 - y 0| < 1 / 16 := by
    have h1 : |z 0 - y 0| ≤ ‖z - y‖ := by
      simpa using coord_abs_le_norm (z - y) (0 : Fin 2)
    exact h1.trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hz)
  have hlo : (⌊y 0⌋ : ℝ) ≤ y 0 := Int.floor_le (y 0)
  have hhi : y 0 < (⌊y 0⌋ : ℝ) + 1 := Int.lt_floor_add_one (y 0)
  have h1 : ((⌊y 0⌋ - 1 : ℤ) : ℝ) ≤ z 0 := by
    push_cast; linarith [(abs_lt.mp hdist).1]
  have h2 : z 0 < ((⌊y 0⌋ + 2 : ℤ) : ℝ) := by
    push_cast; linarith [(abs_lt.mp hdist).2]
  have hm_lo : ⌊y 0⌋ - 1 ≤ ⌊z 0⌋ := Int.le_floor.mpr h1
  have hm_hi : ⌊z 0⌋ < ⌊y 0⌋ + 2 := Int.floor_lt.mpr h2
  have hz_lo : (⌊z 0⌋ : ℝ) ≤ z 0 := Int.floor_le (z 0)
  have hz_hi : z 0 < (⌊z 0⌋ : ℝ) + 1 := Int.lt_floor_add_one (z 0)
  have hcases : ⌊z 0⌋ = ⌊y 0⌋ - 1 ∨ ⌊z 0⌋ = ⌊y 0⌋ ∨ ⌊z 0⌋ = ⌊y 0⌋ + 1 := by omega
  rcases hcases with h | h | h
  · left; exact ⟨hz, by rw [← h]; exact hz_lo, by rw [← h]; exact hz_hi⟩
  · right; left; exact ⟨hz, by rw [← h]; exact hz_lo, by rw [← h]; exact hz_hi⟩
  · right; right; exact ⟨hz, by rw [← h]; exact hz_lo, by rw [← h]; exact hz_hi⟩

lemma strip_ball_integral_bound {ι : Type*} [Fintype ι]
    {reg : CylinderRegion} {k : ℕ} {δ : ℝ} (hδ0 : 0 < δ)
    {f : PlaneCoord → ι → ℝ} {G : List (Fin 2) → PlaneCoord → ι → ℝ}
    {c : ι → ℝ} {s : ℝ}
    (hper : IsPeriodicIn reg f) (hG : HasCovJet reg.strip 0 k f G)
    (hwf : weightedFinite (volume.restrict reg.period) k δ reg.distance (pieceJets c f G))
    (hs : s = frameNormSq c +
      weightedIntegral (volume.restrict reg.period) k δ reg.distance (pieceJets c f G))
    (y : PlaneCoord) (hball : Metric.ball y (1 / 16 : ℝ) ⊆ reg.strip) :
    let E := fun z => ∑ j ∈ Finset.range (k + 1), (pieceJets c f G z j) ^ 2
    IntegrableOn E (Metric.ball y (1 / 16 : ℝ)) volume ∧
    (∫ z in Metric.ball y (1 / 16 : ℝ), E z) ≤
      3 * Real.exp (δ / 8) * Real.exp (-2 * δ * reg.distance y) * s := by
  intro E
  have hE_nn : ∀ z, 0 ≤ E z := fun z => Finset.sum_nonneg fun _ _ => sq_nonneg _
  let I₀ := weightedIntegral (volume.restrict reg.period) k δ reg.distance (pieceJets c f G)
  have hI₀_nn : 0 ≤ I₀ := integral_nonneg fun z => mul_nonneg (hE_nn z) (Real.exp_pos _).le
  have hI₀_le : I₀ ≤ s := by
    rw [hs]; linarith [show 0 ≤ frameNormSq c from Finset.sum_nonneg fun _ _ => sq_nonneg _]
  let S : ℤ → Set PlaneCoord := fun m =>
    Metric.ball y (1 / 16 : ℝ) ∩ {z : PlaneCoord | (m : ℝ) ≤ z 0 ∧ z 0 < (m : ℝ) + 1}
  have hS_meas : ∀ m : ℤ, MeasurableSet (S m) := fun m =>
    Metric.isOpen_ball.measurableSet.inter
      ((measurableSet_le measurable_const (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable).inter
       (measurableSet_lt (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable measurable_const))
  have hS_disj : ∀ m₁ m₂ : ℤ, m₁ ≠ m₂ → Disjoint (S m₁) (S m₂) := by
    intro m₁ m₂ hne
    rw [Set.disjoint_left]
    intro z h1 h2
    have hlt : m₁ < m₂ ∨ m₂ < m₁ := lt_or_gt_of_ne hne
    rcases hlt with hlt | hlt
    · have : (m₁ : ℝ) + 1 ≤ (m₂ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
      linarith [h1.2.2, h2.2.1]
    · have : (m₂ : ℝ) + 1 ≤ (m₁ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
      linarith [h2.2.2, h1.2.1]
  have hS_piece : ∀ m : ℤ, IntegrableOn E (S m) volume ∧
      (∫ z in S m, E z) ≤ Real.exp (δ / 8) * Real.exp (-2 * δ * reg.distance y) * I₀ := by
    intro m
    let T : Set PlaneCoord := (fun x => intShift m + x) ⁻¹' S m
    have hT_meas : MeasurableSet T :=
      (hS_meas m).preimage (continuous_const.add continuous_id).measurable
    have hT_sub_strip : T ⊆ reg.strip := fun x hx =>
      (mem_strip_intShift_add reg m x).mp (hball hx.1)
    have hT_sub_period : T ⊆ reg.period := by
      intro x hx
      have hstrip := hT_sub_strip hx
      have h0 : 0 ≤ x 0 ∧ x 0 < 1 := by
        have hmx := hx.2
        simp only [Set.mem_setOf_eq, PiLp.add_apply, intShift_apply_zero] at hmx
        constructor <;> linarith
      refine ⟨h0.1, h0.2, ?_⟩
      cases reg with
      | positive a => exact le_of_lt hstrip
      | negative b => exact le_of_lt hstrip
      | finite a b => exact ⟨le_of_lt hstrip.1, le_of_lt hstrip.2⟩
    have hmp : MeasurePreserving (fun x : PlaneCoord => intShift m + x) volume volume :=
      measurePreserving_add_left volume (intShift m)
    have h_ae : (fun x => E (intShift m + x)) =ᵐ[volume.restrict T] E :=
      ae_restrict_of_ae_restrict_of_subset hT_sub_strip (pieceJets_energy_intShift_ae hper hG c m)
    have h_dom : ∀ x ∈ T, E x ≤ Real.exp (δ / 8) * Real.exp (-2 * δ * reg.distance y) *
        (E x * Real.exp (2 * δ * reg.distance x)) := by
      intro x hx
      have hbx : intShift m + x ∈ Metric.ball y (1 / 16 : ℝ) := hx.1
      have hdist : |reg.distance x - reg.distance y| < 1 / 16 := by
        rw [← distance_intShift_add reg m x]
        exact (distance_sub_le reg (intShift m + x) y).trans_lt
          (by simpa [Metric.mem_ball, dist_eq_norm] using hbx)
      have hexp : 1 ≤ Real.exp (δ / 8) * Real.exp (-2 * δ * reg.distance y) *
          Real.exp (2 * δ * reg.distance x) := by
        rw [← Real.exp_add, ← Real.exp_add, Real.one_le_exp_iff]
        have := (abs_lt.mp hdist).1
        nlinarith
      calc E x = 1 * E x := (one_mul _).symm
        _ ≤ (Real.exp (δ / 8) * Real.exp (-2 * δ * reg.distance y) *
              Real.exp (2 * δ * reg.distance x)) * E x :=
            mul_le_mul_of_nonneg_right hexp (hE_nn x)
        _ = Real.exp (δ / 8) * Real.exp (-2 * δ * reg.distance y) *
              (E x * Real.exp (2 * δ * reg.distance x)) := by ring
    have hwf_T : IntegrableOn (fun x => E x * Real.exp (2 * δ * reg.distance x)) T volume :=
      IntegrableOn.mono_set hwf hT_sub_period
    have hint_T : IntegrableOn E T volume := by
      refine (hwf_T.const_mul (Real.exp (δ / 8) * Real.exp (-2 * δ * reg.distance y))).mono' ?_ ?_
      · have hexp_cont : Continuous (fun x => Real.exp (-(2 * δ * reg.distance x))) :=
          Real.continuous_exp.comp (continuous_const.mul reg.continuous_distance).neg
        refine (hwf_T.aestronglyMeasurable.mul hexp_cont.aestronglyMeasurable).congr ?_
        filter_upwards with x
        change (E x * Real.exp (2 * δ * reg.distance x)) * Real.exp (-(2 * δ * reg.distance x)) = E x
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      · exact (ae_restrict_iff' hT_meas).mpr (Filter.Eventually.of_forall fun x hx => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hE_nn x)]
          exact h_dom x hx)
    have hint_shift : IntegrableOn (fun x => E (intShift m + x)) T volume :=
      hint_T.congr_fun_ae h_ae.symm
    have hint_S : IntegrableOn E (S m) volume :=
      (hmp.integrableOn_comp_preimage (Homeomorph.addLeft (intShift m)).measurableEmbedding).mp
        hint_shift
    have hval : (∫ z in S m, E z) = ∫ x in T, E x := by
      rw [← hmp.setIntegral_preimage_emb (Homeomorph.addLeft (intShift m)).measurableEmbedding E (S m)]
      exact integral_congr_ae h_ae
    refine ⟨hint_S, ?_⟩
    rw [hval]
    calc ∫ x in T, E x
        ≤ ∫ x in T, (Real.exp (δ / 8) * Real.exp (-2 * δ * reg.distance y)) *
            (E x * Real.exp (2 * δ * reg.distance x)) :=
          setIntegral_mono_on hint_T (hwf_T.const_mul _) hT_meas h_dom
      _ = Real.exp (δ / 8) * Real.exp (-2 * δ * reg.distance y) *
            ∫ x in T, E x * Real.exp (2 * δ * reg.distance x) := integral_mul_left _ _
      _ ≤ Real.exp (δ / 8) * Real.exp (-2 * δ * reg.distance y) * I₀ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact setIntegral_mono_set hwf
            (Filter.Eventually.of_forall fun x => mul_nonneg (hE_nn x) (Real.exp_pos _).le)
            (Filter.Eventually.of_forall fun x hx => hT_sub_period hx)
  let m₁ := ⌊y 0⌋ - 1
  let m₂ := ⌊y 0⌋
  let m₃ := ⌊y 0⌋ + 1
  have hU_int : IntegrableOn E (S m₁ ∪ (S m₂ ∪ S m₃)) volume :=
    (hS_piece m₁).1.union ((hS_piece m₂).1.union (hS_piece m₃).1)
  have hint_ball : IntegrableOn E (Metric.ball y (1 / 16 : ℝ)) volume :=
    hU_int.mono_set (ball_subset_three_strips y)
  have hd23 : Disjoint (S m₂) (S m₃) := hS_disj m₂ m₃ (by omega)
  have hd123 : Disjoint (S m₁) (S m₂ ∪ S m₃) :=
    Set.disjoint_union_right.mpr ⟨hS_disj m₁ m₂ (by omega), hS_disj m₁ m₃ (by omega)⟩
  refine ⟨hint_ball, ?_⟩
  calc ∫ z in Metric.ball y (1 / 16 : ℝ), E z
      ≤ ∫ z in S m₁ ∪ (S m₂ ∪ S m₃), E z :=
        setIntegral_mono_set hU_int (Filter.Eventually.of_forall hE_nn)
          (Filter.Eventually.of_forall fun _ hz => ball_subset_three_strips y hz)
    _ = (∫ z in S m₁, E z) + ∫ z in S m₂ ∪ S m₃, E z :=
        setIntegral_union hd123 ((hS_meas m₂).union (hS_meas m₃))
          (hS_piece m₁).1 ((hS_piece m₂).1.union (hS_piece m₃).1)
    _ = (∫ z in S m₁, E z) + ((∫ z in S m₂, E z) + ∫ z in S m₃, E z) := by
        rw [setIntegral_union hd23 (hS_meas m₃) (hS_piece m₂).1 (hS_piece m₃).1]
    _ ≤ 3 * Real.exp (δ / 8) * Real.exp (-2 * δ * reg.distance y) * I₀ := by
        linarith [(hS_piece m₁).2, (hS_piece m₂).2, (hS_piece m₃).2]
    _ ≤ 3 * Real.exp (δ / 8) * Real.exp (-2 * δ * reg.distance y) * s :=
        mul_le_mul_of_nonneg_left hI₀_le (by positivity)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Sobolev
