import Mathlib
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small.WeightedSplit

/-!
# Uniform Weighted `L²_δ` Bounds on Bubble Necks (`WeightedBound`)

Provides:
1. `weighted_leibniz_half_bound`: uniform-in-`S` integrability and `L²_δ` integral bound for
   `h = A f₀ + B`, `J = leibnizJet A G + partialWord B` on `[0, 1) × [0, 3S]`.
2. `bubbleNeck_weighted_bound`: splits the bubble-neck weighted integral over `[0, 1) × [0, 6S]`
   into left (`[0, 3S]`) and reflected right (`[3S, 6S]`) halves.
-/

noncomputable section

open ImplicitAtlas.Full ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW.AtlasFamily
open MeasureTheory Set Topology Filter
open scoped ContDiff

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small

lemma leibnizTerms_length : ∀ w : List (Fin 2), (leibnizTerms w).length = 2 ^ w.length
  | [] => by simp [leibnizTerms]
  | _ :: w => by
    simp [leibnizTerms, leibnizTerms_length w, pow_succ]; ring

/-- Uniform-in-`S` integrability and integral bound for `h = A f₀ + B`,
`J = leibnizJet A G + partialWord B` over `(CylinderRegion.finite 0 (3 * S)).period`. -/
lemma weighted_leibniz_half_bound {ι : Type} [Fintype ι] {k : ℕ} {δ S M K : ℝ}
    (hδ1 : δ < 1) (hS : 0 < S) (hM : 0 ≤ M) (hK : 0 ≤ K)
    {A : PlaneCoord → ι → ι → ℝ} {f₀ B h : PlaneCoord → ι → ℝ}
    {G J : List (Fin 2) → PlaneCoord → ι → ℝ}
    (hG_fin : weightedFinite (volume.restrict (CylinderRegion.positive 0).period) k δ
      (CylinderRegion.positive 0).distance (pieceJets 0 f₀ G))
    (hG_meas : ∀ w : List (Fin 2), w.length ≤ k →
      AEStronglyMeasurable (G w) (volume.restrict (CylinderRegion.finite 0 (3 * S)).period))
    (hG0_ae : f₀ =ᵐ[volume.restrict (CylinderRegion.finite 0 (3 * S)).period] G [])
    (hA_meas : ∀ i l (w : List (Fin 2)), w.length ≤ k →
      AEStronglyMeasurable (partialWord w (fun z => A z i l))
        (volume.restrict (CylinderRegion.finite 0 (3 * S)).period))
    (hB_meas : ∀ (w : List (Fin 2)), w.length ≤ k →
      AEStronglyMeasurable (partialWord w B)
        (volume.restrict (CylinderRegion.finite 0 (3 * S)).period))
    (hA_bdd : ∀ i l (w : List (Fin 2)), w.length ≤ k →
      ∀ y ∈ (CylinderRegion.finite 0 (3 * S)).period, |partialWord w (fun z => A z i l) y| ≤ M)
    (hB_bdd : ∀ (w : List (Fin 2)), w.length ≤ k →
      ∀ y ∈ (CylinderRegion.finite 0 (3 * S)).period, ∀ i, |partialWord w B y i| ≤ K * Real.exp (-y 1))
    (hh_eq : ∀ y ∈ (CylinderRegion.finite 0 (3 * S)).period,
      h y = (fun i => ∑ l, A y i l * f₀ y l) + B y)
    (hJ_eq : ∀ (w : List (Fin 2)), w.length ≤ k →
      ∀ y ∈ (CylinderRegion.finite 0 (3 * S)).period, J w y = leibnizJet A G w y + partialWord w B y) :
    IntegrableOn (weightedIntegrand k δ (CylinderRegion.positive 0).distance (pieceJets 0 h J))
      (CylinderRegion.finite 0 (3 * S)).period volume ∧
    (∫ y in (CylinderRegion.finite 0 (3 * S)).period,
        weightedIntegrand k δ (CylinderRegion.positive 0).distance (pieceJets 0 h J) y) ≤
      ((k + 1 : ℝ) * (2 : ℝ) ^ k * (2 * (Fintype.card ι : ℝ) ^ 2 * (4 : ℝ) ^ k * M ^ 2)) *
        weightedIntegral (volume.restrict (CylinderRegion.positive 0).period) k δ
          (CylinderRegion.positive 0).distance (pieceJets 0 f₀ G) +
      ((k + 1 : ℝ) * (2 : ℝ) ^ k * (2 * (Fintype.card ι : ℝ) * K ^ 2)) *
        (∫ y in (CylinderRegion.positive 0).period, Real.exp (-2 * (1 - δ) * y 1)) := by
  let P0 := (CylinderRegion.positive 0).period
  let PL := (CylinderRegion.finite 0 (3 * S)).period
  have hPL_sub : PL ⊆ P0 := fun y hy => ⟨hy.1, hy.2.1, hy.2.2.1⟩
  let CA : ℝ := (k + 1 : ℝ) * (2 : ℝ) ^ k * (2 * (Fintype.card ι : ℝ) ^ 2 * (4 : ℝ) ^ k * M ^ 2)
  let CB : ℝ := (k + 1 : ℝ) * (2 : ℝ) ^ k * (2 * (Fintype.card ι : ℝ) * K ^ 2)
  have hCA_nn : 0 ≤ CA := by positivity
  have hCB_nn : 0 ≤ CB := by positivity
  let maj : PlaneCoord → ℝ := fun y =>
    CA * weightedIntegrand k δ (CylinderRegion.positive 0).distance (pieceJets 0 f₀ G) y +
    CB * Real.exp (-2 * (1 - δ) * y 1)
  have hG_int_P0 : IntegrableOn
      (weightedIntegrand k δ (CylinderRegion.positive 0).distance (pieceJets 0 f₀ G)) P0 volume :=
    hG_fin
  have hexp_int_P0 : IntegrableOn (fun y : PlaneCoord => Real.exp (-2 * (1 - δ) * y 1)) P0 volume :=
    integrableOn_exp_period hδ1
  have hmaj_int_P0 : IntegrableOn maj P0 volume :=
    (hG_int_P0.const_mul CA).add (hexp_int_P0.const_mul CB)
  have hmaj_int_PL : IntegrableOn maj PL volume := hmaj_int_P0.mono_set hPL_sub
  have hpw : ∀ᵐ y ∂(volume.restrict PL),
      ‖weightedIntegrand k δ (CylinderRegion.positive 0).distance (pieceJets 0 h J) y‖ ≤ maj y := by
    filter_upwards [ae_restrict_mem (measurableSet_period_finite 0 (3 * S)), hG0_ae] with y hy hf0y
    have hnn : 0 ≤ weightedIntegrand k δ (CylinderRegion.positive 0).distance (pieceJets 0 h J) y :=
      mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Real.exp_nonneg _)
    rw [Real.norm_of_nonneg hnn]
    have hword : ∀ w : List (Fin 2), w.length ≤ k →
        frameNormSq (leibnizJet A G w y + partialWord w B y) ≤
          (2 * (Fintype.card ι : ℝ) ^ 2 * (4 : ℝ) ^ k * M ^ 2) *
            (∑ j ∈ Finset.range (k + 1), (pieceJets 0 f₀ G y j) ^ 2) +
          2 * (Fintype.card ι : ℝ) * K ^ 2 * Real.exp (-2 * y 1) := by
      intro w hw
      have h1 := frameNormSq_leibniz_add_le hM hK hf0y
        (fun i l u hu => hA_bdd i l u hu y hy) (fun u hu i => hB_bdd u hu y hy i) hw
      refine h1.trans (add_le_add_right ?_ _)
      have hlen_le : ((leibnizTerms w).length : ℝ) ^ 2 ≤ (4 : ℝ) ^ k := by
        rw [leibnizTerms_length]
        have hpow : ((2 : ℝ) ^ w.length) ^ 2 = (4 : ℝ) ^ w.length := by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        rw [Nat.cast_pow, Nat.cast_ofNat, hpow]
        exact pow_le_pow_right₀ (by norm_num) hw
      have hcoef : 2 * (Fintype.card ι : ℝ) ^ 2 * ((leibnizTerms w).length : ℝ) ^ 2 * M ^ 2 ≤
          2 * (Fintype.card ι : ℝ) ^ 2 * (4 : ℝ) ^ k * M ^ 2 := by
        have hnn1 : 0 ≤ 2 * (Fintype.card ι : ℝ) ^ 2 := by positivity
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlen_le hnn1) (sq_nonneg M)
      exact mul_le_mul_of_nonneg_right hcoef (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hj_le : ∀ j ∈ Finset.range (k + 1),
        (pieceJets 0 h J y j) ^ 2 ≤
          (2 : ℝ) ^ k * ((2 * (Fintype.card ι : ℝ) ^ 2 * (4 : ℝ) ^ k * M ^ 2) *
            (∑ m ∈ Finset.range (k + 1), (pieceJets 0 f₀ G y m) ^ 2) +
          2 * (Fintype.card ι : ℝ) * K ^ 2 * Real.exp (-2 * y 1)) := by
      intro j hj
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      cases j with
      | zero =>
        change √(frameNormSq (h y - 0)) ^ 2 ≤ _
        rw [sub_zero]
        have hsq0 : √(frameNormSq (h y)) ^ 2 = frameNormSq (h y) :=
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        rw [hsq0]
        have hh0 : h y = leibnizJet A G [] y + partialWord [] B y := by
          rw [hh_eq y hy]; funext i
          simp [leibnizJet, leibnizTerms, partialWord, hf0y]
        rw [hh0]
        have hbase := hword [] (Nat.zero_le k)
        have h1le : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        have hRnn : 0 ≤ (2 * (Fintype.card ι : ℝ) ^ 2 * (4 : ℝ) ^ k * M ^ 2) *
            (∑ m ∈ Finset.range (k + 1), (pieceJets 0 f₀ G y m) ^ 2) +
            2 * (Fintype.card ι : ℝ) * K ^ 2 * Real.exp (-2 * y 1) := by
          exact add_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
            (by positivity)
        calc frameNormSq (leibnizJet A G [] y + partialWord [] B y)
            ≤ 1 * _ := by simpa using hbase
          _ ≤ (2 : ℝ) ^ k * _ := mul_le_mul_of_nonneg_right h1le hRnn
      | succ m =>
        simp only [pieceJets]
        have hsqm : √(covTensorNormSq J (m + 1) y) ^ 2 = covTensorNormSq J (m + 1) y :=
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        rw [hsqm]
        calc covTensorNormSq J (m + 1) y
            = ∑ v : Fin (m + 1) → Fin 2, frameNormSq (J (List.ofFn v) y) := rfl
          _ ≤ ∑ _v : Fin (m + 1) → Fin 2, ((2 * (Fintype.card ι : ℝ) ^ 2 * (4 : ℝ) ^ k * M ^ 2) *
                (∑ r ∈ Finset.range (k + 1), (pieceJets 0 f₀ G y r) ^ 2) +
              2 * (Fintype.card ι : ℝ) * K ^ 2 * Real.exp (-2 * y 1)) := by
              refine Finset.sum_le_sum fun v _ => ?_
              have hlen : (List.ofFn v).length ≤ k := by simp; exact hjk
              rw [hJ_eq (List.ofFn v) hlen y hy]
              exact hword (List.ofFn v) hlen
          _ = ((2 : ℝ) ^ (m + 1)) * _ := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
                Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
          _ ≤ ((2 : ℝ) ^ k) * _ := by
              refine mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hjk) ?_
              exact add_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
                (by positivity)
    have hsum_le : ∑ j ∈ Finset.range (k + 1), (pieceJets 0 h J y j) ^ 2 ≤
        CA * (∑ m ∈ Finset.range (k + 1), (pieceJets 0 f₀ G y m) ^ 2) +
        CB * Real.exp (-2 * y 1) := by
      calc ∑ j ∈ Finset.range (k + 1), (pieceJets 0 h J y j) ^ 2
          ≤ ∑ _j ∈ Finset.range (k + 1), ((2 : ℝ) ^ k *
              ((2 * (Fintype.card ι : ℝ) ^ 2 * (4 : ℝ) ^ k * M ^ 2) *
                (∑ m ∈ Finset.range (k + 1), (pieceJets 0 f₀ G y m) ^ 2) +
              2 * (Fintype.card ι : ℝ) * K ^ 2 * Real.exp (-2 * y 1))) :=
            Finset.sum_le_sum hj_le
        _ = (k + 1 : ℝ) * ((2 : ℝ) ^ k *
              ((2 * (Fintype.card ι : ℝ) ^ 2 * (4 : ℝ) ^ k * M ^ 2) *
                (∑ m ∈ Finset.range (k + 1), (pieceJets 0 f₀ G y m) ^ 2) +
              2 * (Fintype.card ι : ℝ) * K ^ 2 * Real.exp (-2 * y 1))) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        _ = CA * (∑ m ∈ Finset.range (k + 1), (pieceJets 0 f₀ G y m) ^ 2) +
            CB * Real.exp (-2 * y 1) := by dsimp only [CA, CB]; ring
    have hexp_eq : Real.exp (-2 * y 1) * Real.exp (2 * δ * (CylinderRegion.positive 0).distance y) =
        Real.exp (-2 * (1 - δ) * y 1) := by
      rw [← Real.exp_add]; congr 1
      simp only [CylinderRegion.distance, sub_zero]; ring
    calc weightedIntegrand k δ (CylinderRegion.positive 0).distance (pieceJets 0 h J) y
        = (∑ j ∈ Finset.range (k + 1), (pieceJets 0 h J y j) ^ 2) *
            Real.exp (2 * δ * (CylinderRegion.positive 0).distance y) := rfl
      _ ≤ (CA * (∑ m ∈ Finset.range (k + 1), (pieceJets 0 f₀ G y m) ^ 2) +
            CB * Real.exp (-2 * y 1)) *
            Real.exp (2 * δ * (CylinderRegion.positive 0).distance y) :=
          mul_le_mul_of_nonneg_right hsum_le (Real.exp_nonneg _)
      _ = maj y := by
          dsimp only [maj, weightedIntegrand]
          rw [add_mul, mul_assoc CB, hexp_eq]; ring
  have hmeas_J : ∀ w : List (Fin 2), w.length ≤ k →
      AEStronglyMeasurable (J w) (volume.restrict PL) := by
    intro w hw
    have hleib : AEStronglyMeasurable (fun y => leibnizJet A G w y + partialWord w B y)
        (volume.restrict PL) := by
      refine AEStronglyMeasurable.add ?_ (hB_meas w hw)
      have hcoord : ∀ i : ι, AEStronglyMeasurable (fun y => leibnizJet A G w y i) (volume.restrict PL) := by
        intro i
        have hlist : ∀ L : List (List (Fin 2) × List (Fin 2)),
            (∀ p ∈ L, p.1.length ≤ k ∧ p.2.length ≤ k) →
            AEStronglyMeasurable (fun y => (L.map fun p =>
              ∑ l : ι, partialWord p.1 (fun z => A z i l) y * G p.2 y l).sum) (volume.restrict PL) := by
          intro L hL; induction L with
          | nil => simp [aestronglyMeasurable_const]
          | cons p ps ih =>
            simp only [List.map_cons, List.sum_cons]
            refine AEStronglyMeasurable.add ?_ (ih fun q hq => hL q (by simp [hq]))
            refine Finset.aestronglyMeasurable_sum Finset.univ fun l _ => ?_
            have hp := hL p (by simp)
            exact (hA_meas i l p.1 hp.1).mul
              ((continuous_apply l).comp_aestronglyMeasurable (hG_meas p.2 hp.2))
        exact hlist (leibnizTerms w) fun p hp => by
          have := leibnizTerms_lengths w p hp; omega
      classical
      have hpi : leibnizJet A G w =
          fun y => ∑ i : ι, leibnizJet A G w y i • (Pi.single i (1 : ℝ) : ι → ℝ) := by
        funext y; ext i; simp [Finset.sum_apply, Pi.single_apply]
      rw [hpi]
      exact Finset.aestronglyMeasurable_sum Finset.univ fun i _ =>
        (hcoord i).smul aestronglyMeasurable_const
    exact hleib.congr (by
      filter_upwards [ae_restrict_mem (measurableSet_period_finite 0 (3 * S))] with y hy
      exact (hJ_eq w hw y hy).symm)
  have hmeas_h : AEStronglyMeasurable h (volume.restrict PL) := by
    refine (hmeas_J [] (Nat.zero_le k)).congr ?_
    filter_upwards [ae_restrict_mem (measurableSet_period_finite 0 (3 * S)), hG0_ae] with y hy hf0y
    rw [hJ_eq [] (Nat.zero_le k) y hy, hh_eq y hy]
    funext i; simp [leibnizJet, leibnizTerms, partialWord, hf0y]
  have hmeas_int : AEStronglyMeasurable
      (weightedIntegrand k δ (CylinderRegion.positive 0).distance (pieceJets 0 h J))
      (volume.restrict PL) := by
    refine AEStronglyMeasurable.mul ?_
      ((Real.continuous_exp.comp (continuous_const.mul (CylinderRegion.positive 0).continuous_distance)).aestronglyMeasurable)
    refine Finset.aestronglyMeasurable_sum _ fun j hj => ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    refine (AEStronglyMeasurable.pow ?_ 2)
    cases j with
    | zero =>
      simp only [pieceJets, sub_zero]
      refine Real.continuous_sqrt.comp_aestronglyMeasurable ?_
      exact Finset.aestronglyMeasurable_sum _ fun i _ =>
        ((continuous_apply i).comp_aestronglyMeasurable hmeas_h).pow 2
    | succ m =>
      simp only [pieceJets]
      refine Real.continuous_sqrt.comp_aestronglyMeasurable ?_
      refine Finset.aestronglyMeasurable_sum _ fun v _ =>
        Finset.aestronglyMeasurable_sum _ fun i _ => ?_
      exact ((continuous_apply i).comp_aestronglyMeasurable
        (hmeas_J (List.ofFn v) (by simp; exact hjk))).pow 2
  have hint : IntegrableOn
      (weightedIntegrand k δ (CylinderRegion.positive 0).distance (pieceJets 0 h J)) PL volume :=
    hmaj_int_PL.mono' hmeas_int hpw
  refine ⟨hint, ?_⟩
  have h1 : (∫ y in PL, weightedIntegrand k δ (CylinderRegion.positive 0).distance (pieceJets 0 h J) y) ≤
      ∫ y in PL, maj y := by
    refine integral_mono_ae hint hmaj_int_PL ?_
    filter_upwards [hpw] with y hy
    exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hy)
  have h2 : (∫ y in PL, maj y) ≤ ∫ y in P0, maj y := by
    refine setIntegral_mono_set hmaj_int_P0 ?_ hPL_sub.eventuallyLE
    exact Eventually.of_forall fun y => add_nonneg
      (mul_nonneg hCA_nn (mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Real.exp_nonneg _)))
      (mul_nonneg hCB_nn (Real.exp_nonneg _))
  have h3 : (∫ y in P0, maj y) =
      CA * weightedIntegral (volume.restrict P0) k δ (CylinderRegion.positive 0).distance (pieceJets 0 f₀ G) +
      CB * ∫ y in P0, Real.exp (-2 * (1 - δ) * y 1) := by
    dsimp only [maj]
    rw [integral_add (hG_int_P0.const_mul CA) (hexp_int_P0.const_mul CB),
      integral_mul_left, integral_mul_left]
    rfl
  exact (h1.trans h2).trans_eq h3

/-- Split a bubble-neck weighted integral over `[0, 1) × [0, 6S]` into left (`[0, 3S]`) and
reflected right (`[3S, 6S]`) halves. -/
lemma bubbleNeck_weighted_bound {ι : Type} [Fintype ι] {k : ℕ} {δ S θ : ℝ} (hS : 0 < S)
    {hL hR0 h : PlaneCoord → ι → ℝ} {v_n : ι → ℝ}
    {JL JR0 J : List (Fin 2) → PlaneCoord → ι → ℝ}
    (hR0_per : ∀ y : PlaneCoord,
      weightedIntegrand k δ (CylinderRegion.positive 0).distance (pieceJets 0 hR0 JR0) (y + planeDir 0) =
      weightedIntegrand k δ (CylinderRegion.positive 0).distance (pieceJets 0 hR0 JR0) y)
    (hL_int : IntegrableOn (weightedIntegrand k δ (CylinderRegion.positive 0).distance (pieceJets 0 hL JL))
      (CylinderRegion.finite 0 (3 * S)).period volume)
    (hR0_int : IntegrableOn (weightedIntegrand k δ (CylinderRegion.positive 0).distance (pieceJets 0 hR0 JR0))
      (CylinderRegion.finite 0 (3 * S)).period volume)
    (h_left : ∀ y : PlaneCoord, 0 ≤ y 1 → y 1 < 3 * S →
      h y - v_n = hL y ∧ ∀ w : List (Fin 2), w.length ≤ k → J w y = JL w y)
    (h_right : ∀ y : PlaneCoord, 3 * S < y 1 → y 1 ≤ 6 * S →
      h y - v_n = hR0 (plane (6 * S) θ - y) ∧
      ∀ w : List (Fin 2), w.length ≤ k → J w y = ((-1 : ℝ) ^ w.length) • JR0 w (plane (6 * S) θ - y)) :
    weightedFinite (volume.restrict (CylinderRegion.finite 0 (6 * S)).period) k δ
      (CylinderRegion.finite 0 (6 * S)).distance (pieceJets v_n h J) ∧
    weightedIntegral (volume.restrict (CylinderRegion.finite 0 (6 * S)).period) k δ
      (CylinderRegion.finite 0 (6 * S)).distance (pieceJets v_n h J) =
      (∫ y in (CylinderRegion.finite 0 (3 * S)).period,
        weightedIntegrand k δ (CylinderRegion.positive 0).distance (pieceJets 0 hL JL) y) +
      (∫ y in (CylinderRegion.finite 0 (3 * S)).period,
        weightedIntegrand k δ (CylinderRegion.positive 0).distance (pieceJets 0 hR0 JR0) y) := by
  let P := (CylinderRegion.finite 0 (6 * S)).period
  let PL := (CylinderRegion.finite 0 (3 * S)).period
  let PR := (CylinderRegion.finite (3 * S) (6 * S)).period
  let F := weightedIntegrand k δ (CylinderRegion.finite 0 (6 * S)).distance (pieceJets v_n h J)
  let FL := weightedIntegrand k δ (CylinderRegion.positive 0).distance (pieceJets 0 hL JL)
  let FR := weightedIntegrand k δ (CylinderRegion.positive 0).distance (pieceJets 0 hR0 JR0)
  have hP_eq : P = PL ∪ PR := by
    ext y; simp only [P, PL, PR, CylinderRegion.period, mem_union, mem_setOf_eq]
    constructor
    · rintro ⟨h0, h1, h2, h3⟩
      rcases le_total (y 1) (3 * S) with hle | hge
      · exact Or.inl ⟨h0, h1, h2, hle⟩
      · exact Or.inr ⟨h0, h1, hge, h3⟩
    · rintro (⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩) <;> exact ⟨h0, h1, by linarith, by linarith⟩
  have hae_ne : ∀ᵐ y : PlaneCoord, y 1 ≠ 3 * S := by
    rw [ae_iff]; simpa using volume_coord1_eq (3 * S)
  have hF_PL : F =ᵐ[volume.restrict PL] FL := by
    filter_upwards [ae_restrict_mem (measurableSet_period_finite 0 (3 * S)),
      ae_restrict_of_ae hae_ne] with y hy hne
    have hlt : y 1 < 3 * S := lt_of_le_of_ne hy.2.2.2 hne
    have ⟨hh, hJ⟩ := h_left y hy.2.2.1 hlt
    have hdist : (CylinderRegion.finite 0 (6 * S)).distance y =
        (CylinderRegion.positive 0).distance y := by
      simp only [CylinderRegion.distance, sub_zero, min_eq_left (by linarith : y 1 ≤ 6 * S - y 1)]
    dsimp only [F, FL, weightedIntegrand]
    rw [hdist]; congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    cases j with
    | zero => simp [pieceJets, hh]
    | succ m =>
      simp only [pieceJets, covTensorNormSq]
      congr 2; refine Finset.sum_congr rfl fun v _ => ?_
      rw [hJ (List.ofFn v) (by simp; exact hjk)]
  have hF_PR : F =ᵐ[volume.restrict PR] (fun y => FR (plane (6 * S) θ - y)) := by
    filter_upwards [ae_restrict_mem (measurableSet_period_finite (3 * S) (6 * S)),
      ae_restrict_of_ae hae_ne] with y hy hne
    have hgt : 3 * S < y 1 := lt_of_le_of_ne hy.2.2.1 (Ne.symm hne)
    have ⟨hh, hJ⟩ := h_right y hgt hy.2.2.2
    have hdist : (CylinderRegion.finite 0 (6 * S)).distance y =
        (CylinderRegion.positive 0).distance (plane (6 * S) θ - y) := by
      simp only [CylinderRegion.distance, sub_zero, PiLp.sub_apply, plane_apply_one,
        min_eq_right (by linarith : 6 * S - y 1 ≤ y 1)]
    dsimp only [F, FR, weightedIntegrand]
    rw [hdist]; congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    cases j with
    | zero => simp [pieceJets, hh]
    | succ m =>
      simp only [pieceJets, covTensorNormSq]
      congr 2; refine Finset.sum_congr rfl fun v _ => ?_
      rw [hJ (List.ofFn v) (by simp; exact hjk)]
      simp only [frameNormSq, Pi.smul_apply, smul_eq_mul, mul_pow]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hsq : ((-1 : ℝ) ^ (List.ofFn v).length) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [hsq, one_mul]
  obtain ⟨hPR_ref_int, hPR_ref_eq⟩ := integrableOn_and_integral_reflect hR0_per hR0_int
  have hF_PL_int : IntegrableOn F PL volume := hL_int.congr hF_PL.symm
  have hF_PR_int : IntegrableOn F PR volume := hPR_ref_int.congr hF_PR.symm
  have hF_P_int : IntegrableOn F P volume := by rw [hP_eq]; exact hF_PL_int.union hF_PR_int
  have hdisj_ae : AEDisjoint volume PL PR := by
    have hsub : PL ∩ PR ⊆ {y : PlaneCoord | y 1 = 3 * S} := fun y ⟨h1, h2⟩ =>
      le_antisymm h1.2.2.2 h2.2.2.1
    exact measure_mono_null hsub (volume_coord1_eq (3 * S))
  refine ⟨hF_P_int, ?_⟩
  change (∫ y in P, F y) = (∫ y in PL, FL y) + (∫ y in PL, FR y)
  rw [hP_eq, integral_union_ae hdisj_ae (measurableSet_period_finite (3 * S) (6 * S)).nullMeasurableSet
    hF_PL_int hF_PR_int, integral_congr_ae hF_PL, integral_congr_ae hF_PR, hPR_ref_eq]

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small
