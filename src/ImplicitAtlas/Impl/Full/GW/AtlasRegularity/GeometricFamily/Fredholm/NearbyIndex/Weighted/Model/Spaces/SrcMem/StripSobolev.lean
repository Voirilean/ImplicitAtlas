import Mathlib
import ImplicitAtlas.Specs.Full.EL.CylindricalElliptic
import ImplicitAtlas.Specs.Full.AN.WeightedSobolev
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Sobolev.JetBridge
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Sobolev.Translate

/-!
# Rectangle Sobolev Regularity on Cylindrical Strips

From `ContinuousOn f r.strip`, `IsPeriodicIn r f`, and `HasPieceNormSq r 0 k δ c f s` (with
`0 ≤ δ`), derives `IsChartSobolevVec R k 2 f` on any bounded open rectangle
`R = {y | a < y 0 ∧ y 0 < b ∧ s₁ < y 1 ∧ y 1 < s₂} ⊆ r.strip` with `-1 ≤ a` and `b ≤ 1`.
-/

noncomputable section
open scoped BigOperators ENNReal ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Sobolev
open MeasureTheory Set Filter

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.SrcMem

set_option maxHeartbeats 1600000

lemma frameNormSq_le_two_sub_add_const {ι : Type*} [Fintype ι] (v c : ι → ℝ) :
    frameNormSq v ≤ 2 * frameNormSq (v - c) + 2 * frameNormSq c := by
  unfold frameNormSq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [Pi.sub_apply]
  nlinarith [sq_nonneg (v i - 2 * c i)]

lemma covJet_periodic_ae {ι : Type*} [Fintype ι] {r : CylinderRegion} {k : ℕ}
    {f : PlaneCoord → ι → ℝ} {G : List (Fin 2) → PlaneCoord → ι → ℝ}
    (hper : IsPeriodicIn r f) (hG : HasCovJet r.strip 0 k f G) :
    ∀ w : List (Fin 2), w.length ≤ k →
      (fun y => G w (y + planeDir 0)) =ᵐ[volume.restrict r.strip] G w := by
  have hmap : ∀ u ∈ r.strip, planeDir 0 + u ∈ r.strip := by
    intro u hu
    have h1 : (planeDir 0 + u) 1 = u 1 := by simp [planeDir, EuclideanSpace.single_apply]
    cases r with
    | positive a => simpa [CylinderRegion.strip, h1] using hu
    | negative b => simpa [CylinderRegion.strip, h1] using hu
    | finite a b => simpa [CylinderRegion.strip, h1] using hu
  have hshift : HasCovJet r.strip 0 k (fun u => f (planeDir 0 + u))
      (fun w u => G w (planeDir 0 + u)) :=
    hasCovJet_comp_add_left r.isOpen_strip r.isOpen_strip (planeDir 0) hmap hG
  have hfeq : (fun u => f (planeDir 0 + u)) =ᵐ[volume.restrict r.strip] f := by
    filter_upwards [hper] with u hu
    rw [add_comm]; exact hu
  intro w hw
  have hu := HasCovJet.ae_unique r.isOpen_strip hfeq hshift hG w hw
  filter_upwards [hu] with y hy
  rwa [add_comm] at hy

lemma isOpen_rect (a b s₁ s₂ : ℝ) :
    IsOpen {y : PlaneCoord | a < y 0 ∧ y 0 < b ∧ s₁ < y 1 ∧ y 1 < s₂} := by
  have h0 : Continuous fun y : PlaneCoord => y 0 := (EuclideanSpace.proj (0 : Fin 2)).continuous
  have h1 : Continuous fun y : PlaneCoord => y 1 := (EuclideanSpace.proj (1 : Fin 2)).continuous
  exact (isOpen_lt continuous_const h0).inter
    ((isOpen_lt h0 continuous_const).inter
      ((isOpen_lt continuous_const h1).inter (isOpen_lt h1 continuous_const)))

lemma volume_rect_lt_top (a b s₁ s₂ : ℝ) :
    volume {y : PlaneCoord | a < y 0 ∧ y 0 < b ∧ s₁ < y 1 ∧ y 1 < s₂} < ⊤ := by
  let M : ℝ := max (max |a| |b|) (max |s₁| |s₂|) + 1
  have hsub : {y : PlaneCoord | a < y 0 ∧ y 0 < b ∧ s₁ < y 1 ∧ y 1 < s₂} ⊆
      Metric.ball (0 : PlaneCoord) (2 * M) := by
    intro y ⟨ha, hb, hs1, hs2⟩
    simp only [Metric.mem_ball, dist_zero_right]
    have hMdef : M = max (max |a| |b|) (max |s₁| |s₂|) + 1 := rfl
    have h0 : |y 0| ≤ M := by
      rw [abs_le]
      have ha' : -|a| ≤ a := neg_abs_le a
      have hb' : b ≤ |b| := le_abs_self b
      have hM1 : |a| ≤ max (max |a| |b|) (max |s₁| |s₂|) := le_trans (le_max_left _ _) (le_max_left _ _)
      have hM2 : |b| ≤ max (max |a| |b|) (max |s₁| |s₂|) := le_trans (le_max_right _ _) (le_max_left _ _)
      constructor <;> linarith
    have h1 : |y 1| ≤ M := by
      rw [abs_le]
      have hs1' : -|s₁| ≤ s₁ := neg_abs_le s₁
      have hs2' : s₂ ≤ |s₂| := le_abs_self s₂
      have hM1 : |s₁| ≤ max (max |a| |b|) (max |s₁| |s₂|) := le_trans (le_max_left _ _) (le_max_right _ _)
      have hM2 : |s₂| ≤ max (max |a| |b|) (max |s₁| |s₂|) := le_trans (le_max_right _ _) (le_max_right _ _)
      constructor <;> linarith
    have hMpos : 0 < M := by positivity
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ i : Fin 2, ‖y i‖ ^ 2 ≤ 2 * M ^ 2 := by
      rw [Fin.sum_univ_two]
      simp only [Real.norm_eq_abs]
      nlinarith [abs_nonneg (y 0), abs_nonneg (y 1)]
    have hlt : Real.sqrt (∑ i : Fin 2, ‖y i‖ ^ 2) ≤ Real.sqrt (2 * M ^ 2) :=
      Real.sqrt_le_sqrt hsum
    have h2 : Real.sqrt (2 * M ^ 2) < 2 * M := by
      rw [Real.sqrt_lt' (by positivity)]
      nlinarith
    exact lt_of_le_of_lt hlt h2
  exact lt_of_le_of_lt (measure_mono hsub) measure_ball_lt_top

/-- Any bounded open rectangle `R ⊆ r.strip` with `a ≥ -1` and `b ≤ 1` carries `IsChartSobolevVec`
from `HasPieceNormSq` + periodicity. -/
theorem isChartSobolevVec_rect_of_hasPieceNormSq {ι : Type} [Fintype ι]
    {r : CylinderRegion} {k : ℕ} {δ s : ℝ} {c : ι → ℝ} {f : PlaneCoord → ι → ℝ}
    (hδ : 0 ≤ δ) (hdist_nn : ∀ y ∈ r.period, 0 ≤ r.distance y)
    (hstrip_per : ∀ y ∈ r.strip, 0 ≤ y 0 → y 0 < 1 → y ∈ r.period)
    (hcont : ContinuousOn f r.strip) (hper : IsPeriodicIn r f)
    (hpiece : HasPieceNormSq r 0 k δ c f s)
    {a b s₁ s₂ : ℝ} (ha : -1 ≤ a) (hb : b ≤ 1)
    (hR_sub : {y : PlaneCoord | a < y 0 ∧ y 0 < b ∧ s₁ < y 1 ∧ y 1 < s₂} ⊆ r.strip) :
    IsChartSobolevVec {y : PlaneCoord | a < y 0 ∧ y 0 < b ∧ s₁ < y 1 ∧ y 1 < s₂} k 2 f := by
  let R : Set PlaneCoord := {y : PlaneCoord | a < y 0 ∧ y 0 < b ∧ s₁ < y 1 ∧ y 1 < s₂}
  have hR_open : IsOpen R := isOpen_rect a b s₁ s₂
  rcases hpiece with ⟨G, hG, hW⟩
  let Ec : PlaneCoord → ℝ := fun y => ∑ j ∈ Finset.range (k + 1), (pieceJets c f G y j) ^ 2
  let E₀ : PlaneCoord → ℝ := fun y => ∑ j ∈ Finset.range (k + 1), (pieceJets 0 f G y j) ^ 2
  have hEc_nn : ∀ y, 0 ≤ Ec y := fun y => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hE₀_nn : ∀ y, 0 ≤ E₀ y := fun y => Finset.sum_nonneg fun _ _ => sq_nonneg _
  -- Step 1: `Ec` is integrable on `r.period` since `exp (2 * δ * r.distance y) ≥ 1` on `r.period`.
  have hEc_per : IntegrableOn Ec r.period volume := by
    have hmeas_per : AEStronglyMeasurable Ec (volume.restrict r.period) := by
      have hexp_meas : Continuous fun y : PlaneCoord => Real.exp (-(2 * δ * r.distance y)) :=
        Real.continuous_exp.comp (continuous_const.mul r.continuous_distance).neg
      have hmul := hW.1.aestronglyMeasurable.mul hexp_meas.aestronglyMeasurable
      refine hmul.congr (ae_of_all _ fun y => ?_)
      dsimp only [Ec, Pi.mul_apply]
      rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    have hper_meas : MeasurableSet r.period := by
      have h0 : Measurable fun y : PlaneCoord => y 0 := (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable
      have h1 : Measurable fun y : PlaneCoord => y 1 := (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable
      cases r with
      | positive x =>
        exact (measurableSet_le measurable_const h0).inter
          ((measurableSet_lt h0 measurable_const).inter (measurableSet_le measurable_const h1))
      | negative x =>
        exact (measurableSet_le measurable_const h0).inter
          ((measurableSet_lt h0 measurable_const).inter (measurableSet_le h1 measurable_const))
      | finite x y =>
        exact (measurableSet_le measurable_const h0).inter
          ((measurableSet_lt h0 measurable_const).inter
            ((measurableSet_le measurable_const h1).inter (measurableSet_le h1 measurable_const)))
    refine hW.1.mono' hmeas_per ?_
    filter_upwards [ae_restrict_mem hper_meas] with y hy
    rw [Real.norm_of_nonneg (hEc_nn y)]
    have hexp : 1 ≤ Real.exp (2 * δ * r.distance y) :=
      Real.one_le_exp (mul_nonneg (mul_nonneg (by norm_num) hδ) (hdist_nn y hy))
    nlinarith [hEc_nn y]
  -- Step 2: `Ec (y + planeDir 0) = Ec y` a.e. on `r.strip`.
  have hEc_per_ae : (fun y => Ec (y + planeDir 0)) =ᵐ[volume.restrict r.strip] Ec := by
    have hG_per : ∀ (j : Fin (k + 1)) (u : Fin j.1 → Fin 2),
        (fun y => G (List.ofFn u) (y + planeDir 0)) =ᵐ[volume.restrict r.strip] G (List.ofFn u) := by
      intro j u
      exact covJet_periodic_ae hper hG (List.ofFn u) (by rw [List.length_ofFn]; omega)
    have hG_all : ∀ᵐ y ∂(volume.restrict r.strip),
        ∀ (j : Fin (k + 1)) (u : Fin j.1 → Fin 2), G (List.ofFn u) (y + planeDir 0) = G (List.ofFn u) y := by
      rw [ae_all_iff]; intro j; rw [ae_all_iff]; exact hG_per j
    filter_upwards [hper, hG_all] with y hfy hGy
    dsimp only [Ec]
    refine Finset.sum_congr rfl fun j hj => ?_
    cases j with
    | zero => simp [pieceJets, hfy]
    | succ j' =>
      have hjlt : j' + 1 < k + 1 := Finset.mem_range.mp hj
      simp only [pieceJets, covTensorNormSq]
      congr 2
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [hGy ⟨j' + 1, hjlt⟩ u]
  -- Step 3: Split `R = R₁ ∪ R₂` with `R₁ = R ∩ {y | y 0 < 0}`, `R₂ = R ∩ {y | 0 ≤ y 0}`.
  let R₁ : Set PlaneCoord := R ∩ {y | y 0 < 0}
  let R₂ : Set PlaneCoord := R ∩ {y | 0 ≤ y 0}
  have hR_eq : R = R₁ ∪ R₂ := by
    ext y; simp only [R₁, R₂, mem_union, mem_inter_iff, mem_setOf_eq]
    constructor
    · intro hy; rcases lt_or_ge (y 0) 0 with h | h; exact Or.inl ⟨hy, h⟩; exact Or.inr ⟨hy, h⟩
    · rintro (⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy
  have hR₂_sub : R₂ ⊆ r.period := fun y ⟨hyR, hy0⟩ =>
    hstrip_per y (hR_sub hyR) hy0 (lt_of_lt_of_le hyR.2.1 hb)
  have hEc_R₂ : IntegrableOn Ec R₂ volume := hEc_per.mono_set hR₂_sub
  have hR₁_shift : (fun y => y + planeDir 0) '' R₁ ⊆ r.period := by
    rintro _ ⟨y, ⟨hyR, hy0⟩, rfl⟩
    have hy_strip : y + planeDir 0 ∈ r.strip := by
      have h1 : (y + planeDir 0) 1 = y 1 := by simp [planeDir, EuclideanSpace.single_apply]
      have hys := hR_sub hyR
      cases r with
      | positive x => simpa [CylinderRegion.strip, h1] using hys
      | negative x => simpa [CylinderRegion.strip, h1] using hys
      | finite x z => simpa [CylinderRegion.strip, h1] using hys
    have h0_ge : 0 ≤ (y + planeDir 0) 0 := by
      simp only [PiLp.add_apply, planeDir, EuclideanSpace.single_apply, ↓reduceIte]
      linarith [hyR.1, ha]
    have h0_lt : (y + planeDir 0) 0 < 1 := by
      simp only [PiLp.add_apply, planeDir, EuclideanSpace.single_apply, ↓reduceIte]
      linarith [show y 0 < 0 from hy0]
    exact hstrip_per _ hy_strip h0_ge h0_lt
  have hEc_R₁_shift : IntegrableOn (fun y => Ec (y + planeDir 0)) R₁ volume := by
    have hmp : MeasurePreserving (fun y : PlaneCoord => y + planeDir 0) volume volume :=
      measurePreserving_add_right volume (planeDir 0)
    have h_img : IntegrableOn Ec ((fun y => y + planeDir 0) '' R₁) volume :=
      hEc_per.mono_set hR₁_shift
    have h_pre : (fun y : PlaneCoord => y + planeDir 0) ⁻¹' ((fun y => y + planeDir 0) '' R₁) = R₁ := by
      ext y; simp
    have h_int := (hmp.integrableOn_comp_preimage
      (Homeomorph.addRight (planeDir 0)).measurableEmbedding).mpr h_img
    rw [h_pre] at h_int
    exact h_int
  have hEc_R₁ : IntegrableOn Ec R₁ volume := by
    have hae : (fun y => Ec (y + planeDir 0)) =ᵐ[volume.restrict R₁] Ec :=
      ae_restrict_of_ae_restrict_of_subset (inter_subset_left.trans hR_sub) hEc_per_ae
    exact hEc_R₁_shift.congr_fun_ae hae
  have hEc_R : IntegrableOn Ec R volume := by
    rw [hR_eq]; exact hEc_R₁.union hEc_R₂
  -- Step 4: Bound `E₀` by `2 * Ec + 2 * frameNormSq c` and deduce `IntegrableOn E₀ R volume`.
  have hE₀_eq : ∀ y, E₀ y = Ec y - frameNormSq (f y - c) + frameNormSq (f y) := by
    intro y
    dsimp only [E₀, Ec]
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have hrest : ∑ x ∈ Finset.range k, (pieceJets 0 f G y (x + 1)) ^ 2 =
        ∑ x ∈ Finset.range k, (pieceJets c f G y (x + 1)) ^ 2 := by
      refine Finset.sum_congr rfl fun x _ => rfl
    rw [hrest]
    simp only [pieceJets, sub_zero]
    rw [Real.sq_sqrt (show 0 ≤ frameNormSq (f y) from Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Real.sq_sqrt (show 0 ≤ frameNormSq (f y - c) from Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    ring
  have hE₀_meas : AEStronglyMeasurable E₀ (volume.restrict R) := by
    have hcont_R : ContinuousOn f R := hcont.mono hR_sub
    have hfn1 : ContinuousOn (fun y => frameNormSq (f y - c)) R := by
      refine continuousOn_finset_sum _ fun i _ => ?_
      exact (((continuous_apply i).comp_continuousOn hcont_R).sub continuousOn_const).pow 2
    have hfn2 : ContinuousOn (fun y => frameNormSq (f y)) R := by
      refine continuousOn_finset_sum _ fun i _ => ?_
      exact ((continuous_apply i).comp_continuousOn hcont_R).pow 2
    have hm : AEStronglyMeasurable (fun y => Ec y - frameNormSq (f y - c) + frameNormSq (f y))
        (volume.restrict R) :=
      (hEc_R.aestronglyMeasurable.sub (hfn1.aestronglyMeasurable hR_open.measurableSet)).add
        (hfn2.aestronglyMeasurable hR_open.measurableSet)
    exact hm.congr (ae_of_all _ fun y => (hE₀_eq y).symm)
  have hE₀_bound : ∀ y, E₀ y ≤ 2 * Ec y + 2 * frameNormSq c := by
    intro y
    rw [hE₀_eq y]
    have hle := frameNormSq_le_two_sub_add_const (f y) c
    have h0le : frameNormSq (f y - c) ≤ Ec y := by
      have hnn : 0 ≤ frameNormSq (f y - c) := Finset.sum_nonneg fun _ _ => sq_nonneg _
      calc frameNormSq (f y - c)
          = (pieceJets c f G y 0) ^ 2 := by rw [pieceJets, Real.sq_sqrt hnn]
        _ ≤ Ec y := Finset.single_le_sum (f := fun j => (pieceJets c f G y j) ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_range.mpr (Nat.succ_pos k))
    linarith
  have hE₀_R : IntegrableOn E₀ R volume := by
    have hdom : IntegrableOn (fun y => 2 * Ec y + 2 * frameNormSq c) R volume :=
      (hEc_R.const_mul 2).add (integrableOn_const.mpr (Or.inr (volume_rect_lt_top a b s₁ s₂)))
    refine hdom.mono' hE₀_meas (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (hE₀_nn y)]
    exact hE₀_bound y
  -- Step 5: Apply `isChartSobolev_of_hasCovJet`.
  have hG_R : HasCovJet R 0 k f G := hasCovJet_mono hR_sub hR_open.measurableSet hG
  intro m
  exact (isChartSobolev_of_hasCovJet hR_open (hcont.mono hR_sub) hG_R hE₀_R m).1

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.SrcMem
