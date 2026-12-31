import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces.Extract
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces.Recover
import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.End

noncomputable section
open scoped Manifold ContDiff ENNReal
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyFibresSpaces ImplicitAtlas.Full.GW.AtlasFamilyFibresPieces
open Set Topology Filter MeasureTheory AN EL DM

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces
set_option maxHeartbeats 1600000
set_option maxRecDepth 3000

variable {ι : Type} [Fintype ι] {U V : Set PlaneCoord} {k : ℕ} {f : Raw ι} {J : Jets ι}

open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op (word_translate)
open ImplicitAtlas.Impl.Full.EL.PuncturedTargetRegression (strip_add_dir_zero ae_periodic_int)

variable {r : CylinderRegion} {δ : ℝ}

lemma distanceCont (r : CylinderRegion) : Continuous r.distance := by
  have ht : Continuous fun x : PlaneCoord => x 1 :=
    (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
  cases r with
  | positive a => exact ht.sub continuous_const
  | negative b => exact continuous_const.sub ht
  | finite a b => exact (ht.sub continuous_const).min (continuous_const.sub ht)

lemma periodMeas (r : CylinderRegion) : MeasurableSet r.period := by
  have h : ∀ i : Fin 2, Measurable fun x : PlaneCoord => x i :=
    fun i => (EuclideanSpace.proj i : PlaneCoord →L[ℝ] ℝ).continuous.measurable
  cases r with
  | positive a =>
    exact (measurableSet_le measurable_const (h 0)).inter
      ((measurableSet_lt (h 0) measurable_const).inter (measurableSet_le measurable_const (h 1)))
  | negative b =>
    exact (measurableSet_le measurable_const (h 0)).inter
      ((measurableSet_lt (h 0) measurable_const).inter (measurableSet_le (h 1) measurable_const))
  | finite a b =>
    exact (measurableSet_le measurable_const (h 0)).inter
      ((measurableSet_lt (h 0) measurable_const).inter
        ((measurableSet_le measurable_const (h 1)).inter (measurableSet_le (h 1) measurable_const)))

lemma periodNonneg {x : PlaneCoord} (hx : x ∈ r.period) : 0 ≤ r.distance x := by
  cases r with
  | positive _ => exact sub_nonneg.mpr hx.2.2
  | negative _ => exact sub_nonneg.mpr hx.2.2
  | finite _ _ => exact le_min (sub_nonneg.mpr hx.2.2.1) (sub_nonneg.mpr hx.2.2.2)

lemma redStrip {x : PlaneCoord} (hx : x ∈ r.strip) : redPeriod x ∈ r.strip := by
  rw [redPeriod_eq_add,strip_add_dir_zero]
  exact hx

lemma redPeriodMem {x : PlaneCoord} (hx : x ∈ r.strip) : redPeriod x ∈ r.period := by
  have h0 : 0 ≤ redPeriod x 0 := by rw [redPeriod_zero]; exact Int.fract_nonneg _
  have h1 : redPeriod x 0 < 1 := by rw [redPeriod_zero]; exact Int.fract_lt_one _
  have hs := redStrip hx
  cases r with
  | positive _ => exact ⟨h0,h1,le_of_lt hs⟩
  | negative _ => exact ⟨h0,h1,le_of_lt hs⟩
  | finite _ _ => exact ⟨h0,h1,hs.1.le,hs.2.le⟩

lemma redFix {x : PlaneCoord} (hx : x ∈ r.period) : redPeriod x = x := by
  cases r <;> exact redPeriod_of_mem hx.1 hx.2.1

-- Integer decomposition of the period as in EL/CylindricalFredholm/Bounded/End.
-- Keep the constant independent of the longitudinal position.
lemma lift_period_ae {Q : PlaneCoord → Prop}
    (h : ∀ᵐ z ∂volume.restrict r.period, Q z) :
    ∀ᵐ y ∂volume.restrict r.strip, Q (redPeriod y) := by
  have hh := ae_imp_of_ae_restrict h
  have ht : ∀ᵐ y ∂volume, ∀ n : ℤ, y + (-(n : ℝ)) • planeDir 0 ∈ r.period →
      Q (y + (-(n : ℝ)) • planeDir 0) :=
    ae_all_iff.mpr fun n =>
      (measurePreserving_add_right volume ((-(n : ℝ)) • planeDir 0)).quasiMeasurePreserving.ae hh
  rw [ae_restrict_iff' r.isOpen_strip.measurableSet]
  filter_upwards [ht] with y hy hs
  have hmem := redPeriodMem hs
  rw [redPeriod_eq_add] at hmem ⊢
  exact hy _ hmem

lemma redBound (r : CylinderRegion) (R : ℝ) :
    ∃ M : ℕ, ∀ K : Set PlaneCoord, MeasurableSet K → K ⊆ r.strip →
      (∀ y ∈ K, |y 0| ≤ R) → ∀ h : PlaneCoord → ℝ≥0∞,
      ∫⁻ y in K, h (redPeriod y) ≤ M * ∫⁻ y in r.period, h y := by
  have h0 : Continuous fun y : PlaneCoord => y 0 :=
    (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
  set I := Finset.Icc (-(⌈R⌉ + 1)) (⌈R⌉ + 1) with hI
  refine ⟨I.card, fun K hK hKs hR h => ?_⟩
  set A : I → Set PlaneCoord := fun n => K ∩ {y | ⌊y 0⌋ = (n : ℤ)} with hA
  have hAm : ∀ n, MeasurableSet (A n) := fun n =>
    hK.inter
      ((Int.measurable_floor.comp h0.measurable) (measurableSet_singleton (n : ℤ)))
  have hcov : K ⊆ ⋃ n, A n := by
    intro y hy
    have hb : |y 0| ≤ R := hR y hy
    have hb' := abs_le.1 hb
    have hRc := Int.le_ceil R
    have h1 : -(⌈R⌉ + 1) ≤ ⌊y 0⌋ := by
      refine Int.le_floor.2 ?_
      push_cast
      linarith [hb'.1]
    have h2 : ⌊y 0⌋ ≤ ⌈R⌉ + 1 := by
      have : (⌊y 0⌋ : ℝ) ≤ (⌈R⌉ : ℝ) + 1 := (Int.floor_le _).trans (by linarith [hb'.2])
      exact_mod_cast this
    exact Set.mem_iUnion.2 ⟨⟨⌊y 0⌋, Finset.mem_Icc.2 ⟨h1, h2⟩⟩, hy, rfl⟩
  have hn : ∀ n, ∫⁻ y in A n, h (redPeriod y) ≤ ∫⁻ y in r.period, h y := by
    intro n
    set c : PlaneCoord := (-((n : ℤ) : ℝ)) • planeDir 0 with hc
    have e : ∀ y ∈ A n, redPeriod y = y + c := by
      intro y hy
      have hy2 : ⌊y 0⌋ = (n : ℤ) := hy.2
      rw [redPeriod_eq_add, hc, hy2]
    have hsub : A n ⊆ (fun y => y + c) ⁻¹' r.period := fun y hy => by
      show y + c ∈ r.period
      rw [← e y hy]
      exact redPeriodMem (hKs hy.1)
    calc ∫⁻ y in A n, h (redPeriod y) = ∫⁻ y in A n, h (y + c) :=
          setLIntegral_congr_fun (hAm n)
            (Eventually.of_forall fun y hy => by rw [e y hy])
      _ ≤ ∫⁻ y in (fun y => y + c) ⁻¹' r.period, h (y + c) := lintegral_mono_set hsub
      _ = ∫⁻ y in r.period, h y :=
          (measurePreserving_add_right volume c).setLIntegral_comp_preimage_emb
            (MeasurableEquiv.addRight c).measurableEmbedding h _
  calc ∫⁻ y in K, h (redPeriod y) ≤ ∫⁻ y in ⋃ n, A n, h (redPeriod y) := lintegral_mono_set hcov
    _ ≤ ∫⁻ y, h (redPeriod y) ∂Measure.sum (fun n => volume.restrict (A n)) :=
        lintegral_mono' Measure.restrict_iUnion_le le_rfl
    _ = ∑' n, ∫⁻ y in A n, h (redPeriod y) := lintegral_sum_measure _ _
    _ = ∑ n, ∫⁻ y in A n, h (redPeriod y) := tsum_fintype _
    _ ≤ ∑ _n : I, ∫⁻ y in r.period, h y := Finset.sum_le_sum fun n _ => hn n
    _ = I.card * ∫⁻ y in r.period, h y := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]

lemma wordRed (hp : IsPeriodicIn r f) (hJ : HasCovJet r.strip 0 k f J)
    {w : List (Fin 2)} (hw : w.length ≤ k) (i : ι) :
    ∀ᵐ x ∂volume.restrict r.strip, J w (redPeriod x) i = J w x i := by
  have h : IsEndPeriodic r (fun x => J w x i) := by
    have hinv : ∀ x : PlaneCoord, x + planeDir 0 ∈ r.strip ↔ x ∈ r.strip := by
      intro x
      simpa using strip_add_dir_zero r x 1
    have hh := component (hJ w hw) i
    have hh' := word_translate r.isOpen_strip (planeDir 0) hinv _ hh
    exact weakWordUnique_ae r.strip r.isOpen_strip _ _ _ _ _
      (hp.mono fun x hx => congrFun hx i) hh' hh
  filter_upwards [ae_all_iff.mpr fun n : ℤ => ae_periodic_int h n] with x hx
  have he : redPeriod x = x + ((-⌊x 0⌋ : ℤ) : ℝ) • planeDir 0 := by
    rw [redPeriod_eq_add, Int.cast_neg]
  rw [he]
  exact hx _

abbrev PeriodH (ι : Type) [Fintype ι] (k : ℕ) (r : CylinderRegion) :=
  Hilbert ι k (volume.restrict r.period)

def unweight (r : CylinderRegion) (δ : ℝ) (v : PeriodH ι k r) : Jets ι :=
  fun w x i => Real.exp (-(δ * r.distance x)) * rawJet v w x i

def lifted (r : CylinderRegion) (δ : ℝ) (v : PeriodH ι k r) : Jets ι :=
  fun w x => unweight r δ v w (redPeriod x)

lemma unweightSm (v : PeriodH ι k r) (w : List (Fin 2)) (i : ι) :
    StronglyMeasurable (fun x => unweight r δ v w x i) :=
  (Real.continuous_exp.comp ((continuous_const.mul (distanceCont r)).neg)).stronglyMeasurable.mul
    ((readCLM k w i).continuous.comp_stronglyMeasurable (Lp.stronglyMeasurable v))

lemma unweightBound (hδ : 0 < δ) (v : PeriodH ι k r) (w : List (Fin 2)) (i : ι)
    {x : PlaneCoord} (hx : x ∈ r.period) : ‖unweight r δ v w x i‖ ≤ ‖v x‖ := by
  rw [unweight, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hδ.le (periodNonneg hx))))).trans
    (readBound _ _ _)

lemma unweightAE {v : PeriodH ι k r}
    (he : (⇑v) =ᵐ[volume.restrict r.period] bundle k δ r.distance J)
    {w : List (Fin 2)} (hw : w.length ≤ k) :
    unweight r δ v w =ᵐ[volume.restrict r.period] J w := by
  filter_upwards [he] with x hx
  funext i
  rw [unweight,rawJet,hx,readWord,dif_pos hw]
  change Real.exp (-(δ * r.distance x)) *
    (Real.exp (δ * r.distance x) * J (List.ofFn w.get) x i) = _
  rw [List.ofFn_get, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero,one_mul]

lemma liftedAE (hp : IsPeriodicIn r f) (hJ : HasCovJet r.strip 0 k f J)
    {v : PeriodH ι k r} (he : (⇑v) =ᵐ[volume.restrict r.period] bundle k δ r.distance J)
    {w : List (Fin 2)} (hw : w.length ≤ k) :
    lifted r δ v w =ᵐ[volume.restrict r.strip] J w := by
  filter_upwards [lift_period_ae (unweightAE he hw),
    ae_all_iff.mpr (wordRed hp hJ hw)] with x hx hi
  exact hx.trans (funext hi)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces
