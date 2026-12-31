import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Cylinders.ScalarJets

/-!
# Scalar Weighted Sobolev Algebra (`GoodReg`, `GoodDecay`, Multiplication)

For `6 ≤ k` and `n ≤ k - 1`, defines `GoodReg` and `GoodDecay` on `r.strip` and proves closure
under `+`, `•`, `finset_sum`, `congr`, and pointwise multiplication (`GoodReg.mul` and
`GoodReg.mul_decay`).
-/

noncomputable section

open scoped ContDiff Topology
open Set Filter MeasureTheory
open ImplicitAtlas.Full ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Return
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Cylinders

set_option maxHeartbeats 2000000

/-- Scalar weighted Sobolev regularity of order `n ≤ k - 1` on `r.strip` (`6 ≤ k`), without
requiring `L²` integrability of the 0-th order term. -/
def GoodReg (r : CylinderRegion) (k : ℕ) (δ : ℝ) (n : ℕ) (f : PlaneCoord → ℝ) (M L : ℝ) : Prop :=
  0 ≤ M ∧ 0 ≤ L ∧
  ContDiffOn ℝ ((min n (k - 3) : ℕ) : WithTop ℕ∞) f r.strip ∧
  (∀ w : List (Fin 2), w.length ≤ min n (k - 3) → ∀ y ∈ r.strip, |partialWord w f y| ≤ M) ∧
  ∃ J : List (Fin 2) → PlaneCoord → ℝ,
    HasScalarJet r.strip n f J ∧
    (∀ w : List (Fin 2), w.length ≤ min n (k - 3) →
      J w =ᵐ[volume.restrict r.strip] partialWord w f) ∧
    (∀ w : List (Fin 2), 1 ≤ w.length → w.length ≤ n → WeightedL2 r δ (J w) L)

/-- `GoodReg` together with weighted `L²` bound on `f` itself. -/
def GoodDecay (r : CylinderRegion) (k : ℕ) (δ : ℝ) (n : ℕ) (f : PlaneCoord → ℝ) (M L : ℝ) : Prop :=
  GoodReg r k δ n f M L ∧ WeightedL2 r δ f L

lemma GoodReg.mono_bound {r : CylinderRegion} {k n : ℕ} {δ M₁ M₂ L₁ L₂ : ℝ}
    {f : PlaneCoord → ℝ} (h : GoodReg r k δ n f M₁ L₁) (hM : M₁ ≤ M₂) (hL : L₁ ≤ L₂) :
    GoodReg r k δ n f M₂ L₂ := by
  obtain ⟨hM1, hL1, hcd, hbd, J, hJ, hae, hL2⟩ := h
  exact ⟨hM1.trans hM, hL1.trans hL, hcd, fun w hw y hy => (hbd w hw y hy).trans hM,
    J, hJ, hae, fun w hw1 hwn => (hL2 w hw1 hwn).mono hL⟩

lemma GoodDecay.mono_bound {r : CylinderRegion} {k n : ℕ} {δ M₁ M₂ L₁ L₂ : ℝ}
    {f : PlaneCoord → ℝ} (h : GoodDecay r k δ n f M₁ L₁) (hM : M₁ ≤ M₂) (hL : L₁ ≤ L₂) :
    GoodDecay r k δ n f M₂ L₂ :=
  ⟨h.1.mono_bound hM hL, h.2.mono hL⟩

lemma GoodReg.mono_order {r : CylinderRegion} {k n₁ n₂ : ℕ} (hle : n₁ ≤ n₂) {δ M L : ℝ}
    {f : PlaneCoord → ℝ} (h : GoodReg r k δ n₂ f M L) :
    GoodReg r k δ n₁ f M L := by
  obtain ⟨hM, hL, hcd, hbd, J, hJ, hae, hL2⟩ := h
  have hmin : min n₁ (k - 3) ≤ min n₂ (k - 3) := min_le_min_right (k - 3) hle
  refine ⟨hM, hL, hcd.of_le (by exact_mod_cast hmin),
    fun w hw => hbd w (hw.trans hmin), J, hasScalarJet_mono hle hJ,
    fun w hw => hae w (hw.trans hmin), fun w hw1 hwn => hL2 w hw1 (hwn.trans hle)⟩

lemma GoodDecay.mono_order {r : CylinderRegion} {k n₁ n₂ : ℕ} (hle : n₁ ≤ n₂) {δ M L : ℝ}
    {f : PlaneCoord → ℝ} (h : GoodDecay r k δ n₂ f M L) :
    GoodDecay r k δ n₁ f M L :=
  ⟨h.1.mono_order hle, h.2⟩

lemma GoodReg.congr {r : CylinderRegion} {k n : ℕ} {δ M L : ℝ} {f g : PlaneCoord → ℝ}
    (h : GoodReg r k δ n f M L) (hfg : EqOn f g r.strip) :
    GoodReg r k δ n g M L := by
  obtain ⟨hM, hL, hcd, hbd, J, hJ, hae, hL2⟩ := h
  refine ⟨hM, hL, hcd.congr (fun y hy => (hfg hy).symm),
    fun w hw y hy => by rw [← partialWord_congr_open r.isOpen_strip hfg w hy]; exact hbd w hw y hy,
    J, hasScalarJet_congr_fun r.isOpen_strip hfg hJ, fun w hw => ?_, hL2⟩
  exact (hae w hw).trans
    ((ae_restrict_mem r.isOpen_strip.measurableSet).mono fun y hy =>
      partialWord_congr_open r.isOpen_strip hfg w hy)

lemma GoodDecay.congr {r : CylinderRegion} {k n : ℕ} {δ M L : ℝ} {f g : PlaneCoord → ℝ}
    (h : GoodDecay r k δ n f M L) (hfg : EqOn f g r.strip) :
    GoodDecay r k δ n g M L :=
  ⟨h.1.congr hfg, h.2.congr_ae ((period_ae_mem_strip r).mono fun _ hy => hfg hy)⟩

lemma GoodReg.add {r : CylinderRegion} {k n : ℕ} {δ M₁ M₂ L₁ L₂ : ℝ} {f₁ f₂ : PlaneCoord → ℝ}
    (h₁ : GoodReg r k δ n f₁ M₁ L₁) (h₂ : GoodReg r k δ n f₂ M₂ L₂) :
    GoodReg r k δ n (fun y => f₁ y + f₂ y) (M₁ + M₂) (Real.sqrt 2 * (L₁ + L₂)) := by
  obtain ⟨hM1, hL1, hcd1, hbd1, J1, hJ1, hae1, hL21⟩ := h₁
  obtain ⟨hM2, hL2, hcd2, hbd2, J2, hJ2, hae2, hL22⟩ := h₂
  refine ⟨add_nonneg hM1 hM2, mul_nonneg (Real.sqrt_nonneg 2) (add_nonneg hL1 hL2),
    hcd1.add hcd2, fun w hw y hy => ?_, fun w y => J1 w y + J2 w y, ?_, ?_, ?_⟩
  · rw [partialWord_add_nat r.isOpen_strip hcd1 hcd2 w hw hy]
    exact (abs_add_le _ _).trans (add_le_add (hbd1 w hw y hy) (hbd2 w hw y hy))
  · refine hasScalarJet_of_step ?_ (fun d w hw =>
      chartWeakDeriv_add (hasScalarJet_step r.isOpen_strip hJ1 hw)
        (hasScalarJet_step r.isOpen_strip hJ2 hw))
    filter_upwards [hasScalarJet_nil hJ1, hasScalarJet_nil hJ2] with y hy1 hy2
    simp [hy1, hy2]
  · intro w hw
    filter_upwards [hae1 w hw, hae2 w hw, ae_restrict_mem r.isOpen_strip.measurableSet] with y hy1 hy2 hy
    simp [hy1, hy2, partialWord_add_nat r.isOpen_strip hcd1 hcd2 w hw hy]
  · intro w hw1 hwn
    exact (hL21 w hw1 hwn).add (hL22 w hw1 hwn)

lemma GoodDecay.add {r : CylinderRegion} {k n : ℕ} {δ M₁ M₂ L₁ L₂ : ℝ} {f₁ f₂ : PlaneCoord → ℝ}
    (h₁ : GoodDecay r k δ n f₁ M₁ L₁) (h₂ : GoodDecay r k δ n f₂ M₂ L₂) :
    GoodDecay r k δ n (fun y => f₁ y + f₂ y) (M₁ + M₂) (Real.sqrt 2 * (L₁ + L₂)) :=
  ⟨h₁.1.add h₂.1, h₁.2.add h₂.2⟩

lemma GoodReg.const_mul {r : CylinderRegion} {k n : ℕ} {δ M L : ℝ} (c : ℝ) {f : PlaneCoord → ℝ}
    (h : GoodReg r k δ n f M L) :
    GoodReg r k δ n (fun y => c * f y) (|c| * M) (|c| * L) := by
  obtain ⟨hM, hL, hcd, hbd, J, hJ, hae, hL2⟩ := h
  refine ⟨mul_nonneg (abs_nonneg c) hM, mul_nonneg (abs_nonneg c) hL,
    contDiffOn_const.mul hcd, fun w hw y hy => ?_, fun w y => c * J w y, ?_, ?_, ?_⟩
  · rw [partialWord_const_mul_nat r.isOpen_strip c hcd w hw hy, abs_mul]
    exact mul_le_mul_of_nonneg_left (hbd w hw y hy) (abs_nonneg c)
  · refine hasScalarJet_of_step ((hasScalarJet_nil hJ).mono fun y hy => by simp [hy]) fun d w hw => ?_
    have hsm := Return.chartWeakDeriv_mul_smooth r.isOpen_strip (d := d) (contDiffOn_const (c := c))
      (hasScalarJet_step r.isOpen_strip hJ hw)
    refine chartWeakDeriv_congr EventuallyEq.rfl (Eventually.of_forall fun y => ?_) hsm
    simp [fderiv_const]
  · intro w hw
    filter_upwards [hae w hw, ae_restrict_mem r.isOpen_strip.measurableSet] with y hy1 hy
    simp [hy1, partialWord_const_mul_nat r.isOpen_strip c hcd w hw hy]
  · intro w hw1 hwn
    exact (hL2 w hw1 hwn).const_mul c

lemma GoodDecay.const_mul {r : CylinderRegion} {k n : ℕ} {δ M L : ℝ} (c : ℝ) {f : PlaneCoord → ℝ}
    (h : GoodDecay r k δ n f M L) :
    GoodDecay r k δ n (fun y => c * f y) (|c| * M) (|c| * L) :=
  ⟨h.1.const_mul c, h.2.const_mul c⟩

lemma GoodReg.zero (r : CylinderRegion) (k : ℕ) (δ : ℝ) (n : ℕ) :
    GoodReg r k δ n (fun _ => 0) 0 0 := by
  have hpw : ∀ w : List (Fin 2), partialWord w (fun _ : PlaneCoord => (0 : ℝ)) = fun _ => 0 := by
    intro w; induction w with
    | nil => rfl
    | cons d w ih => ext y; simp [partialWord, ih, fderiv_const]
  refine ⟨le_rfl, le_rfl, contDiffOn_const, fun w _ y _ => by simp [hpw w],
    fun _ _ => 0, hasScalarJet_of_step EventuallyEq.rfl fun d _ _ => chartWeakDeriv_zero (planeDir d),
    fun w _ => Eventually.of_forall fun y => by simp [hpw w], fun _ _ _ => WeightedL2.zero r δ⟩

lemma GoodDecay.zero (r : CylinderRegion) (k : ℕ) (δ : ℝ) (n : ℕ) :
    GoodDecay r k δ n (fun _ => 0) 0 0 :=
  ⟨GoodReg.zero r k δ n, WeightedL2.zero r δ⟩

lemma GoodDecay.finset_sum {ι : Type*} [Fintype ι] {r : CylinderRegion} {k n : ℕ} {δ : ℝ}
    {f : ι → PlaneCoord → ℝ} {M L : ι → ℝ}
    (h : ∀ i, GoodDecay r k δ n (f i) (M i) (L i)) :
    ∃ M' L' : ℝ, M' = ∑ i, M i ∧
      L' = (Real.sqrt 2) ^ Fintype.card ι * ∑ i, L i ∧
      GoodDecay r k δ n (fun y => ∑ i, f i y) M' L' := by
  classical
  suffices hs : ∀ s : Finset ι,
      GoodDecay r k δ n (fun y => ∑ i ∈ s, f i y) (∑ i ∈ s, M i)
        ((Real.sqrt 2) ^ s.card * ∑ i ∈ s, L i) by
    exact ⟨_, _, rfl, rfl, hs Finset.univ⟩
  intro s
  induction s using Finset.induction with
  | empty => simpa using GoodDecay.zero r k δ n
  | @insert a s ha ih =>
    have hadd := (h a).add ih
    have hfeq : EqOn (fun y => f a y + ∑ i ∈ s, f i y)
        (fun y => ∑ i ∈ insert a s, f i y) r.strip := fun y _ =>
      (Finset.sum_insert (f := fun i => f i y) ha).symm
    have hM_eq : M a + ∑ i ∈ s, M i = ∑ i ∈ insert a s, M i := (Finset.sum_insert ha).symm
    have hsq2 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    have hL_le : Real.sqrt 2 * (L a + (Real.sqrt 2) ^ s.card * ∑ i ∈ s, L i) ≤
        (Real.sqrt 2) ^ (insert a s).card * ∑ i ∈ insert a s, L i := by
      rw [Finset.card_insert_of_not_mem ha, pow_succ', Finset.sum_insert ha]
      have h1 : (1 : ℝ) ≤ (Real.sqrt 2) ^ s.card := one_le_pow₀ hsq2
      have hLa : 0 ≤ L a := (h a).1.2.1
      have h2 : L a ≤ (Real.sqrt 2) ^ s.card * L a := by nlinarith
      calc Real.sqrt 2 * (L a + (Real.sqrt 2) ^ s.card * ∑ i ∈ s, L i)
          ≤ Real.sqrt 2 * ((Real.sqrt 2) ^ s.card * L a + (Real.sqrt 2) ^ s.card * ∑ i ∈ s, L i) :=
            mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg 2)
        _ = Real.sqrt 2 * (Real.sqrt 2) ^ s.card * (L a + ∑ i ∈ s, L i) := by ring
    exact (hadd.congr hfeq).mono_bound hM_eq.le hL_le

/-- Pointwise multiplication closes `GoodReg` for `6 ≤ k` and `n ≤ k - 1`. -/
theorem GoodReg.mul {r : CylinderRegion} {k n : ℕ} (hk : 6 ≤ k) (hn : n ≤ k - 1)
    {δ M₁ M₂ L₁ L₂ : ℝ} {f₁ f₂ : PlaneCoord → ℝ}
    (h₁ : GoodReg r k δ n f₁ M₁ L₁) (h₂ : GoodReg r k δ n f₂ M₂ L₂) :
    GoodReg r k δ n (fun y => f₁ y * f₂ y)
      ((2 : ℝ) ^ k * (M₁ * M₂)) ((4 : ℝ) ^ k * (M₁ * L₂ + M₂ * L₁)) := by
  obtain ⟨hM1, hL1, hcd1, hbd1, J1, hJ1, hae1, hL21⟩ := h₁
  obtain ⟨hM2, hL2, hcd2, hbd2, J2, hJ2, hae2, hL22⟩ := h₂
  let J : List (Fin 2) → PlaneCoord → ℝ := fun w y =>
    ((leibnizTerms w).map (fun p => J1 p.1 y * J2 p.2 y)).sum
  refine ⟨by positivity, by positivity, hcd1.mul hcd2, ?_, J, ?_, ?_, ?_⟩
  · intro w hw y hy
    rw [partialWord_mul_nat r.isOpen_strip hcd1 hcd2 w hw hy]
    have hL : ∀ L : List (List (Fin 2) × List (Fin 2)),
        (∀ p ∈ L, p.1.length ≤ min n (k - 3) ∧ p.2.length ≤ min n (k - 3)) →
        |(L.map (fun p => partialWord p.1 f₁ y * partialWord p.2 f₂ y)).sum| ≤
          (L.length : ℝ) * (M₁ * M₂) := by
      intro L hL
      induction L with
      | nil => simp
      | cons p l ihl =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        have hp := hL p (by simp)
        have h1 : |partialWord p.1 f₁ y * partialWord p.2 f₂ y| ≤ M₁ * M₂ := by
          rw [abs_mul]
          exact mul_le_mul (hbd1 p.1 hp.1 y hy) (hbd2 p.2 hp.2 y hy) (abs_nonneg _) hM1
        have h2 := ihl fun q hq => hL q (by simp [hq])
        linarith [abs_add_le (partialWord p.1 f₁ y * partialWord p.2 f₂ y)
          ((l.map (fun q => partialWord q.1 f₁ y * partialWord q.2 f₂ y)).sum)]
    have hbd := hL (leibnizTerms w) fun p hp => by
      have := leibnizTerms_mem_length hp; omega
    rw [leibnizTerms_length] at hbd
    have hpow : ((2 ^ w.length : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by
      push_cast; exact pow_le_pow_right₀ (by norm_num) (by omega)
    exact hbd.trans (mul_le_mul_of_nonneg_right hpow (mul_nonneg hM1 hM2))
  · refine hasScalarJet_of_step ?_ ?_
    · filter_upwards [hasScalarJet_nil hJ1, hasScalarJet_nil hJ2] with y hy1 hy2
      simp [J, leibnizTerms, hy1, hy2]
    · intro d w hw
      have hterm : ∀ p ∈ leibnizTerms w,
          chartWeakDeriv r.strip (planeDir d) (fun y => J1 p.1 y * J2 p.2 y)
            (fun y => J1 (d :: p.1) y * J2 p.2 y + J1 p.1 y * J2 (d :: p.2) y) := by
        intro p hp
        have hlen := leibnizTerms_mem_length hp
        have hcase : p.1.length + 1 ≤ min n (k - 3) ∨ p.2.length + 1 ≤ min n (k - 3) := by omega
        rcases hcase with hc1 | hc2
        · have hα1 : ContDiffOn ℝ 1 (partialWord p.1 f₁) r.strip := by
            have hcd := partialWord_contDiffOn_nat r.isOpen_strip hcd1 p.1 (by omega)
            have hge : (1 : WithTop ℕ∞) ≤ ((min n (k - 3) - p.1.length : ℕ) : WithTop ℕ∞) := by
              have : 1 ≤ min n (k - 3) - p.1.length := by omega
              exact_mod_cast this
            exact hcd.of_le hge
          have hstep2 := hasScalarJet_step r.isOpen_strip hJ2 (d := d) (w := p.2) (by omega)
          have hprod := chartWeakDeriv_mul_c1 r.isOpen_strip hα1 hstep2
          refine chartWeakDeriv_congr ?_ ?_ hprod
          · filter_upwards [hae1 p.1 (by omega)] with y hy
            simp [hy]
          · filter_upwards [hae1 p.1 (by omega), hae1 (d :: p.1) (by simpa using hc1)] with y hy1 hy2
            simp [partialWord, hy1, hy2]
        · have hα2 : ContDiffOn ℝ 1 (partialWord p.2 f₂) r.strip := by
            have hcd := partialWord_contDiffOn_nat r.isOpen_strip hcd2 p.2 (by omega)
            have hge : (1 : WithTop ℕ∞) ≤ ((min n (k - 3) - p.2.length : ℕ) : WithTop ℕ∞) := by
              have : 1 ≤ min n (k - 3) - p.2.length := by omega
              exact_mod_cast this
            exact hcd.of_le hge
          have hstep1 := hasScalarJet_step r.isOpen_strip hJ1 (d := d) (w := p.1) (by omega)
          have hprod := chartWeakDeriv_mul_c1 r.isOpen_strip hα2 hstep1
          refine chartWeakDeriv_congr ?_ ?_ hprod
          · filter_upwards [hae2 p.2 (by omega)] with y hy
            simp [hy, mul_comm]
          · filter_upwards [hae2 p.2 (by omega), hae2 (d :: p.2) (by simpa using hc2)] with y hy1 hy2
            simp [partialWord, hy1, hy2]; ring
      have hsum := chartWeakDeriv_list_sum (leibnizTerms w)
        (fun p y => J1 p.1 y * J2 p.2 y)
        (fun p y => J1 (d :: p.1) y * J2 p.2 y + J1 p.1 y * J2 (d :: p.2) y) hterm
      refine chartWeakDeriv_congr EventuallyEq.rfl (Eventually.of_forall fun y => ?_) hsum
      simp only [J, leibnizTerms, List.map_append, List.sum_append, List.map_map]
      clear hterm hsum hw
      induction (leibnizTerms w) with
      | nil => simp
      | cons a l ihl =>
        simp only [List.map_cons, List.sum_cons, Function.comp_apply] at ihl ⊢
        linarith
  · intro w hw
    have hL : ∀ L : List (List (Fin 2) × List (Fin 2)),
        (∀ p ∈ L, p.1.length ≤ min n (k - 3) ∧ p.2.length ≤ min n (k - 3)) →
        (fun y => (L.map (fun p => J1 p.1 y * J2 p.2 y)).sum) =ᵐ[volume.restrict r.strip]
        (fun y => (L.map (fun p => partialWord p.1 f₁ y * partialWord p.2 f₂ y)).sum) := by
      intro L hL
      induction L with
      | nil => exact EventuallyEq.rfl
      | cons p l ihl =>
        have hp := hL p (by simp)
        filter_upwards [hae1 p.1 hp.1, hae2 p.2 hp.2, ihl fun q hq => hL q (by simp [hq])] with
          y hy1 hy2 hrest
        simp [hy1, hy2, hrest]
    have hae_sum := hL (leibnizTerms w) fun p hp => by
      have := leibnizTerms_mem_length hp; omega
    filter_upwards [hae_sum, ae_restrict_mem r.isOpen_strip.measurableSet] with y hy1 hy
    dsimp only [J]
    rw [hy1, partialWord_mul_nat r.isOpen_strip hcd1 hcd2 w hw hy]
  · intro w hw1 hwn
    have hterm : ∀ p ∈ leibnizTerms w,
        WeightedL2 r δ (fun y => J1 p.1 y * J2 p.2 y) (M₁ * L₂ + M₂ * L₁) := by
      intro p hp
      have hlen := leibnizTerms_mem_length hp
      have hcase : (p.1.length ≤ min n (k - 3) ∧ 1 ≤ p.2.length) ∨
          (p.2.length ≤ min n (k - 3) ∧ 1 ≤ p.1.length) := by omega
      rcases hcase with ⟨hc1, hp2⟩ | ⟨hc2, hp1⟩
      · have hpw_meas : AEStronglyMeasurable (partialWord p.1 f₁) (volume.restrict r.period) := by
          have hcont := (partialWord_contDiffOn_nat r.isOpen_strip hcd1 p.1 hc1).continuousOn
          exact (hcont.aestronglyMeasurable r.isOpen_strip.measurableSet).mono_measure
            (restrict_period_le_strip r)
        have hpw_bd : ∀ᵐ y ∂(volume.restrict r.period), |partialWord p.1 f₁ y| ≤ M₁ :=
          (period_ae_mem_strip r).mono fun y hy => hbd1 p.1 hc1 y hy
        have hmul := (hL22 p.2 hp2 (by omega)).mul_bound hM1 hpw_meas hpw_bd
        refine (hmul.congr_ae ?_).mono (by linarith [mul_nonneg hM2 hL1])
        filter_upwards [ae_period_of_ae_strip (hae1 p.1 hc1)] with y hy
        simp [hy]
      · have hpw_meas : AEStronglyMeasurable (partialWord p.2 f₂) (volume.restrict r.period) := by
          have hcont := (partialWord_contDiffOn_nat r.isOpen_strip hcd2 p.2 hc2).continuousOn
          exact (hcont.aestronglyMeasurable r.isOpen_strip.measurableSet).mono_measure
            (restrict_period_le_strip r)
        have hpw_bd : ∀ᵐ y ∂(volume.restrict r.period), |partialWord p.2 f₂ y| ≤ M₂ :=
          (period_ae_mem_strip r).mono fun y hy => hbd2 p.2 hc2 y hy
        have hmul := (hL21 p.1 hp1 (by omega)).mul_bound hM2 hpw_meas hpw_bd
        refine (hmul.congr_ae ?_).mono (by linarith [mul_nonneg hM1 hL2])
        filter_upwards [ae_period_of_ae_strip (hae2 p.2 hc2)] with y hy
        simp [hy, mul_comm]
    have hsum := WeightedL2.list_sum (leibnizTerms w) (fun p y => J1 p.1 y * J2 p.2 y)
      (fun _ => M₁ * L₂ + M₂ * L₁) hterm
    refine hsum.mono ?_
    have hsum_const : ((leibnizTerms w).map (fun _ => M₁ * L₂ + M₂ * L₁)).sum =
        ((leibnizTerms w).length : ℝ) * (M₁ * L₂ + M₂ * L₁) := by
      simp [List.sum_replicate]; ring
    rw [hsum_const, leibnizTerms_length]
    have hsq_le : Real.sqrt (((2 ^ w.length : ℕ) : ℝ)) ≤ (2 : ℝ) ^ w.length := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ w.length := one_le_pow₀ (by norm_num)
      push_cast
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith
    have h4 : (2 : ℝ) ^ w.length * (2 : ℝ) ^ w.length ≤ (4 : ℝ) ^ k := by
      rw [← mul_pow]; norm_num; exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hnn : 0 ≤ M₁ * L₂ + M₂ * L₁ := by positivity
    push_cast
    calc Real.sqrt ((2 : ℝ) ^ w.length) * ((2 : ℝ) ^ w.length * (M₁ * L₂ + M₂ * L₁))
        ≤ (2 : ℝ) ^ w.length * ((2 : ℝ) ^ w.length * (M₁ * L₂ + M₂ * L₁)) :=
          mul_le_mul_of_nonneg_right (by simpa using hsq_le) (by positivity)
      _ = ((2 : ℝ) ^ w.length * (2 : ℝ) ^ w.length) * (M₁ * L₂ + M₂ * L₁) := by ring
      _ ≤ (4 : ℝ) ^ k * (M₁ * L₂ + M₂ * L₁) := mul_le_mul_of_nonneg_right h4 hnn

/-- `GoodDecay` is a module over `GoodReg` for `6 ≤ k` and `n ≤ k - 1`. -/
theorem GoodReg.mul_decay {r : CylinderRegion} {k n : ℕ} (hk : 6 ≤ k) (hn : n ≤ k - 1)
    {δ M₁ M₂ L₁ L₂ : ℝ} {f₁ f₂ : PlaneCoord → ℝ}
    (h₁ : GoodReg r k δ n f₁ M₁ L₁) (h₂ : GoodDecay r k δ n f₂ M₂ L₂) :
    GoodDecay r k δ n (fun y => f₁ y * f₂ y)
      ((2 : ℝ) ^ k * (M₁ * M₂)) ((4 : ℝ) ^ k * (M₁ * L₂ + M₂ * L₁)) := by
  refine ⟨h₁.mul hk hn h₂.1, ?_⟩
  have h1_meas : AEStronglyMeasurable f₁ (volume.restrict r.period) :=
    (h₁.2.2.1.continuousOn.aestronglyMeasurable r.isOpen_strip.measurableSet).mono_measure
      (restrict_period_le_strip r)
  have h1_bd : ∀ᵐ y ∂(volume.restrict r.period), |f₁ y| ≤ M₁ :=
    (period_ae_mem_strip r).mono fun y hy => by
      simpa [partialWord] using h₁.2.2.2.1 [] (Nat.zero_le _) y hy
  have hmul := h₂.2.mul_bound h₁.1 h1_meas h1_bd
  refine hmul.mono ?_
  have h1 : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have hnn1 : 0 ≤ M₁ * L₂ := mul_nonneg h₁.1 h₂.1.2.1
  have hnn2 : 0 ≤ M₂ * L₁ := mul_nonneg h₂.1.1 h₁.2.1
  nlinarith

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Cylinders
