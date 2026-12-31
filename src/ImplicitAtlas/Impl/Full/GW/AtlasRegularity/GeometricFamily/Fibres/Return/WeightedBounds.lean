import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Return.WeakLeibniz
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Nodes.Annuli

/-! Weighted Sobolev norm bounds under smooth matrix multiplication. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory
open ImplicitAtlas.Full ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.GW.AtlasFamily

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Return

set_option maxHeartbeats 1200000

section MatrixMul

variable {ι : Type*} [Fintype ι] {U : Set PlaneCoord}

private def matJetTerm (M : PlaneCoord → ι → ι → ℝ)
    (J : List (Fin 2) → PlaneCoord → ι → ℝ)
    (w : List (Fin 2)) (a b : ι) (x : PlaneCoord) : ℝ :=
  ((leibnizTerms w).map (fun p => iterDir p.1 (fun y => M y a b) x * J p.2 x b)).sum

/-- Matrix-multiplied Leibniz jet for `x ↦ (a ↦ ∑ b, M x a b * f x b)`. -/
def matJet (M : PlaneCoord → ι → ι → ℝ) (J : List (Fin 2) → PlaneCoord → ι → ℝ)
    (w : List (Fin 2)) (x : PlaneCoord) (a : ι) : ℝ :=
  ∑ b : ι, ((leibnizTerms w).map (fun p => iterDir p.1 (fun y => M y a b) x * J p.2 x b)).sum

private lemma matJet_eq_sum (M : PlaneCoord → ι → ι → ℝ)
    (J : List (Fin 2) → PlaneCoord → ι → ℝ)
    (w : List (Fin 2)) (x : PlaneCoord) (a : ι) :
    matJet M J w x a = ∑ b : ι, matJetTerm M J w a b x := rfl

private lemma chartWeakDeriv_finset_sum {α : Type*} [DecidableEq α] (s : Finset α)
    {U : Set PlaneCoord} {v : PlaneCoord}
    (f g : α → PlaneCoord → ℝ)
    (h : ∀ a ∈ s, chartWeakDeriv U v (f a) (g a)) :
    chartWeakDeriv U v (fun x => ∑ a ∈ s, f a x) (fun x => ∑ a ∈ s, g a x) := by
  induction s using Finset.induction with
  | empty => simpa using chartWeakDeriv_zero (U := U) v
  | @insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun b hb => h b (Finset.mem_insert_of_mem hb)
    have hadd := chartWeakDeriv_add h1 h2
    refine chartWeakDeriv_congr
      (Filter.Eventually.of_forall fun x => by simp [Finset.sum_insert ha])
      (Filter.Eventually.of_forall fun x => by simp [Finset.sum_insert ha]) hadd

lemma hasCovJet_mat_mul [DecidableEq ι] (hU : IsOpen U) {k : ℕ} {M : PlaneCoord → ι → ι → ℝ}
    (hM : ∀ a b, ContDiffOn ℝ ∞ (fun y => M y a b) U)
    {f : PlaneCoord → ι → ℝ} {J : List (Fin 2) → PlaneCoord → ι → ℝ}
    (hJ : HasCovJet U 0 k f J) :
    HasCovJet U 0 k (fun x a => ∑ b : ι, M x a b * f x b) (matJet M J) := by
  intro w hw
  induction w with
  | nil =>
    have h0 := hJ [] (Nat.zero_le k)
    exact h0.mono fun x hx => funext fun a => by
      simp [matJet, leibnizTerms, iterDir, congrFun hx]
  | cons d w ih =>
    refine ⟨matJet M J w, ih (by simp at hw; omega), ?_⟩
    rw [chartWeakCovDeriv_zero_iff]
    intro a
    have hterm : ∀ b : ι, chartWeakDeriv U (planeDir d)
        (matJetTerm M J w a b) (matJetTerm M J (d :: w) a b) := by
      intro b
      have hsub : ∀ p ∈ leibnizTerms w,
          chartWeakDeriv U (planeDir d)
            (fun x => iterDir p.1 (fun y => M y a b) x * J p.2 x b)
            (fun x => iterDir (d :: p.1) (fun y => M y a b) x * J p.2 x b +
              iterDir p.1 (fun y => M y a b) x * J (d :: p.2) x b) := by
        intro p hp
        have hlen := leibnizTerms_mem_length hp
        have hstep := hasCovJet_step hU hJ (d := d) (w := p.2) (by simp at hw; omega) b
        exact chartWeakDeriv_mul_smooth hU (iterDir_contDiffOn hU (hM a b) p.1) hstep
      have hsum := chartWeakDeriv_list_sum (leibnizTerms w)
        (fun p x => iterDir p.1 (fun y => M y a b) x * J p.2 x b)
        (fun p x => iterDir (d :: p.1) (fun y => M y a b) x * J p.2 x b +
          iterDir p.1 (fun y => M y a b) x * J (d :: p.2) x b) hsub
      refine chartWeakDeriv_congr EventuallyEq.rfl (Filter.Eventually.of_forall fun x => ?_) hsum
      simp only [matJetTerm, leibnizTerms, List.map_append, List.sum_append, List.map_map]
      clear hsub hsum ih hw
      induction (leibnizTerms w) with
      | nil => simp
      | cons t l ihl =>
        simp only [List.map_cons, List.sum_cons, Function.comp_apply] at ihl ⊢
        linarith
    simp_rw [matJet_eq_sum]
    exact chartWeakDeriv_finset_sum (Finset.univ : Finset ι)
      (fun b => matJetTerm M J w a b) (fun b => matJetTerm M J (d :: w) a b)
      (fun b _ => hterm b)

private lemma list_sum_sq_le {α : Type*} (L : List α) (g : α → ℝ) :
    ((L.map g).sum) ^ 2 ≤ (L.length : ℝ) * (L.map (fun a => (g a) ^ 2)).sum := by
  induction L with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    rcases l with _ | ⟨b, l'⟩
    · simp
    · set m : ℝ := ((b :: l').length : ℝ)
      set S : ℝ := ((b :: l').map g).sum
      have hm : 0 < m := by simp [m]; positivity
      have hcs : 2 * g a * S ≤ m * (g a) ^ 2 + (1 / m) * S ^ 2 := by
        have hsq : 0 ≤ (m * g a - S) ^ 2 / m := div_nonneg (sq_nonneg _) hm.le
        have heq : (m * g a - S) ^ 2 / m = m * (g a) ^ 2 + (1 / m) * S ^ 2 - 2 * g a * S := by
          field_simp; ring
        linarith
      have h1 : (g a + S) ^ 2 ≤ (1 + m) * (g a) ^ 2 + (1 + 1 / m) * S ^ 2 := by nlinarith
      have h2 : (1 + 1 / m) * S ^ 2 ≤ (m + 1) * ((b :: l').map (fun x => (g x) ^ 2)).sum := by
        calc (1 + 1 / m) * S ^ 2
            ≤ (1 + 1 / m) * (m * ((b :: l').map (fun x => (g x) ^ 2)).sum) :=
              mul_le_mul_of_nonneg_left ih (by positivity)
          _ = (m + 1) * ((b :: l').map (fun x => (g x) ^ 2)).sum := by field_simp; ring
      linarith

private lemma frameNormSq_le_sum_pieceJets {k : ℕ} {f : PlaneCoord → ι → ℝ}
    {J : List (Fin 2) → PlaneCoord → ι → ℝ} (x : PlaneCoord) (h0 : J [] x = f x)
    (v : List (Fin 2)) (hv : v.length ≤ k) :
    frameNormSq (J v x) ≤ ∑ m ∈ Finset.range (k + 1), (pieceJets 0 f J x m) ^ 2 := by
  cases hlen : v.length with
  | zero =>
    have hv0 : v = [] := List.eq_nil_of_length_eq_zero hlen
    subst hv0
    have hmem : 0 ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.succ_pos k)
    calc frameNormSq (J [] x) = frameNormSq (f x - 0) := by simp [h0]
      _ = (pieceJets 0 f J x 0) ^ 2 := (pieceJets_zero_sq 0 f J x).symm
      _ ≤ ∑ m ∈ Finset.range (k + 1), (pieceJets 0 f J x m) ^ 2 :=
        Finset.single_le_sum (f := fun m => (pieceJets 0 f J x m) ^ 2)
          (fun _ _ => sq_nonneg _) hmem
  | succ m =>
    have hmem : m + 1 ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
    let w : Fin (m + 1) → Fin 2 := fun i => v[i.1]'(by omega)
    have hvw : List.ofFn w = v := by
      apply List.ext_getElem (by simp [hlen])
      intro i hi1 hi2
      rw [List.getElem_ofFn]
    calc frameNormSq (J v x) = frameNormSq (J (List.ofFn w) x) := by rw [hvw]
      _ ≤ covTensorNormSq J (m + 1) x :=
        Finset.single_le_sum (f := fun u : Fin (m + 1) → Fin 2 => frameNormSq (J (List.ofFn u) x))
          (fun _ _ => frameNormSq_nonneg _) (Finset.mem_univ w)
      _ = (pieceJets 0 f J x (m + 1)) ^ 2 := (pieceJets_succ_sq 0 f J x m).symm
      _ ≤ ∑ j ∈ Finset.range (k + 1), (pieceJets 0 f J x j) ^ 2 :=
        Finset.single_le_sum (f := fun j => (pieceJets 0 f J x j) ^ 2)
          (fun _ _ => sq_nonneg _) hmem

/-- Constant factor for matrix multiplication on `k`-jets bounded by `B`. -/
def matMulConst (n k : ℕ) (B : ℝ) : ℝ :=
  (k + 1 : ℝ) * (n : ℝ) ^ 2 * (8 : ℝ) ^ k * B ^ 2

lemma matMulConst_nonneg (n k : ℕ) (B : ℝ) : 0 ≤ matMulConst n k B := by
  unfold matMulConst; positivity

lemma hasWeightedNormSq_mat_mul [DecidableEq ι] (hU : IsOpen U) {k : ℕ} {M : PlaneCoord → ι → ι → ℝ}
    (hM : ∀ a b, ContDiffOn ℝ ∞ (fun y => M y a b) U)
    {f : PlaneCoord → ι → ℝ} (hf : ContinuousOn f U)
    {J : List (Fin 2) → PlaneCoord → ι → ℝ} (hJ : HasCovJet U 0 k f J)
    {S : Set PlaneCoord} (hSU : S ⊆ U) (hSm : MeasurableSet S)
    {B : ℝ} (hB : 0 ≤ B)
    (hMB : ∀ a b (w : List (Fin 2)), w.length ≤ k → ∀ x ∈ S,
      |iterDir w (fun y => M y a b) x| ≤ B)
    {δ : ℝ} {dist : PlaneCoord → ℝ} (hdist : Continuous dist) {r : ℝ}
    (hnorm : HasWeightedNormSq (volume.restrict S) k δ dist 0 (pieceJets 0 f J) r) :
    ∃ r', HasWeightedNormSq (volume.restrict S) k δ dist 0
      (pieceJets 0 (fun x a => ∑ b : ι, M x a b * f x b) (matJet M J)) r' ∧
      r' ≤ matMulConst (Fintype.card ι) k B * r := by
  set Mf : PlaneCoord → ι → ℝ := fun x a => ∑ b : ι, M x a b * f x b
  set J' := matJet M J
  have h0ae : J [] =ᵐ[volume.restrict S] f :=
    ae_mono (Measure.restrict_mono hSU le_rfl) (hJ [] (Nat.zero_le k)).symm
  have hSae : ∀ᵐ x ∂(volume.restrict S), x ∈ S := ae_restrict_mem hSm
  have hmeas_J : ∀ w : List (Fin 2), w.length ≤ k → ∀ i : ι,
      AEStronglyMeasurable (fun x => J w x i) (volume.restrict S) := by
    intro w hw i
    cases w with
    | nil =>
      exact ((continuous_apply i).comp_aestronglyMeasurable
        ((hf.mono hSU).aestronglyMeasurable hSm)).congr (h0ae.symm.mono fun x hx => congrFun hx i)
    | cons d w' =>
      obtain ⟨_, _, hd⟩ := hJ (d :: w') hw
      rw [chartWeakCovDeriv_zero_iff] at hd
      exact ((hd i).2.1.mono_set hSU).aestronglyMeasurable
  have hmeas_J' : ∀ w : List (Fin 2), w.length ≤ k → ∀ a : ι,
      AEStronglyMeasurable (fun x => J' w x a) (volume.restrict S) := by
    intro w hw a
    refine Finset.aestronglyMeasurable_sum Finset.univ fun b _ => ?_
    have hL : ∀ L : List (List (Fin 2) × List (Fin 2)),
        (∀ p ∈ L, p.2.length ≤ k) →
        AEStronglyMeasurable (fun x => (L.map (fun p =>
          iterDir p.1 (fun y => M y a b) x * J p.2 x b)).sum) (volume.restrict S) := by
      intro L hL
      induction L with
      | nil => simp; exact aestronglyMeasurable_const
      | cons p L ihl =>
        simp only [List.map_cons, List.sum_cons]
        have hp1 : AEStronglyMeasurable (iterDir p.1 (fun y => M y a b)) (volume.restrict S) :=
          ((iterDir_contDiffOn hU (hM a b) p.1).continuousOn.mono hSU).aestronglyMeasurable hSm
        have hp2 : AEStronglyMeasurable (fun x => J p.2 x b) (volume.restrict S) :=
          hmeas_J p.2 (hL p (by simp)) b
        exact (hp1.mul hp2).add (ihl fun q hq => hL q (by simp [hq]))
    exact hL (leibnizTerms w) fun p hp => by
      have := leibnizTerms_mem_length hp; omega
  have hmeas_int : AEStronglyMeasurable
      (weightedIntegrand k δ dist (pieceJets 0 Mf J')) (volume.restrict S) := by
    have h1 : AEStronglyMeasurable (fun x => ∑ j ∈ Finset.range (k + 1),
        (pieceJets 0 Mf J' x j) ^ 2) (volume.restrict S) := by
      refine Finset.aestronglyMeasurable_sum _ fun j hj => ?_
      cases j with
      | zero =>
        simp_rw [pieceJets_zero_sq, sub_zero, frameNormSq]
        refine Finset.aestronglyMeasurable_sum _ fun a _ => ?_
        have hMf : AEStronglyMeasurable (fun x => Mf x a) (volume.restrict S) :=
          Finset.aestronglyMeasurable_sum _ fun b _ =>
            (((hM a b).continuousOn.mono hSU).aestronglyMeasurable hSm).mul
              ((continuous_apply b).comp_aestronglyMeasurable
                ((hf.mono hSU).aestronglyMeasurable hSm))
        exact hMf.pow 2
      | succ m =>
        simp_rw [pieceJets_succ_sq, covTensorNormSq, frameNormSq]
        refine Finset.aestronglyMeasurable_sum _ fun w _ =>
          Finset.aestronglyMeasurable_sum _ fun a _ => ?_
        have hm : (List.ofFn w).length ≤ k := by
          rw [List.length_ofFn]; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        exact (hmeas_J' _ hm a).pow 2
    exact h1.mul (Real.continuous_exp.comp (continuous_const.mul hdist)).aestronglyMeasurable
  have hpt : ∀ᵐ x ∂(volume.restrict S),
      weightedIntegrand k δ dist (pieceJets 0 Mf J') x ≤
        matMulConst (Fintype.card ι) k B * weightedIntegrand k δ dist (pieceJets 0 f J) x := by
    filter_upwards [h0ae, hSae] with x hx0 hxS
    have hs0 : 0 ≤ ∑ m ∈ Finset.range (k + 1), (pieceJets 0 f J x m) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hbase : ∀ w : List (Fin 2), w.length ≤ k →
        frameNormSq (J' w x) ≤
          (Fintype.card ι : ℝ) ^ 2 * (4 : ℝ) ^ w.length * B ^ 2 *
            (∑ m ∈ Finset.range (k + 1), (pieceJets 0 f J x m) ^ 2) := by
      intro w hw
      have hcomp : ∀ a : ι, (J' w x a) ^ 2 ≤
          (Fintype.card ι : ℝ) * (4 : ℝ) ^ w.length * B ^ 2 *
            (∑ m ∈ Finset.range (k + 1), (pieceJets 0 f J x m) ^ 2) := by
        intro a
        have h1 : (J' w x a) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ b : ι,
            (((leibnizTerms w).map (fun p => iterDir p.1 (fun y => M y a b) x * J p.2 x b)).sum) ^ 2 := by
          simpa [J', matJet] using sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset ι))
            (f := fun b => ((leibnizTerms w).map (fun p => iterDir p.1 (fun y => M y a b) x * J p.2 x b)).sum)
        have h2 : ∀ b : ι,
            (((leibnizTerms w).map (fun p => iterDir p.1 (fun y => M y a b) x * J p.2 x b)).sum) ^ 2 ≤
              (2 : ℝ) ^ w.length * B ^ 2 *
                ((leibnizTerms w).map (fun p => (J p.2 x b) ^ 2)).sum := by
          intro b
          calc (((leibnizTerms w).map (fun p => iterDir p.1 (fun y => M y a b) x * J p.2 x b)).sum) ^ 2
              ≤ ((leibnizTerms w).length : ℝ) *
                  ((leibnizTerms w).map (fun p => (iterDir p.1 (fun y => M y a b) x * J p.2 x b) ^ 2)).sum :=
                list_sum_sq_le _ _
            _ = (2 : ℝ) ^ w.length *
                  ((leibnizTerms w).map (fun p => (iterDir p.1 (fun y => M y a b) x * J p.2 x b) ^ 2)).sum := by
                rw [leibnizTerms_length]; push_cast; rfl
            _ ≤ (2 : ℝ) ^ w.length *
                  (B ^ 2 * ((leibnizTerms w).map (fun p => (J p.2 x b) ^ 2)).sum) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                have hL : ∀ L : List (List (Fin 2) × List (Fin 2)),
                    (∀ p ∈ L, p.1.length ≤ k) →
                    (L.map (fun p => (iterDir p.1 (fun y => M y a b) x * J p.2 x b) ^ 2)).sum ≤
                      B ^ 2 * (L.map (fun p => (J p.2 x b) ^ 2)).sum := by
                  intro L hL
                  induction L with
                  | nil => simp
                  | cons p L ihl =>
                    simp only [List.map_cons, List.sum_cons, mul_add]
                    have hpB : (iterDir p.1 (fun y => M y a b) x) ^ 2 ≤ B ^ 2 := by
                      have hle := hMB a b p.1 (hL p (by simp)) x hxS
                      nlinarith [sq_abs (iterDir p.1 (fun y => M y a b) x),
                        abs_nonneg (iterDir p.1 (fun y => M y a b) x)]
                    have hhead : (iterDir p.1 (fun y => M y a b) x * J p.2 x b) ^ 2 ≤
                        B ^ 2 * (J p.2 x b) ^ 2 := by
                      rw [mul_pow]; exact mul_le_mul_of_nonneg_right hpB (sq_nonneg _)
                    linarith [ihl fun q hq => hL q (by simp [hq])]
                exact hL (leibnizTerms w) fun p hp => by
                  have := leibnizTerms_mem_length hp; omega
            _ = (2 : ℝ) ^ w.length * B ^ 2 *
                  ((leibnizTerms w).map (fun p => (J p.2 x b) ^ 2)).sum := by ring
        have hsum_b : ∑ b : ι, ((leibnizTerms w).map (fun p => (J p.2 x b) ^ 2)).sum ≤
            (2 : ℝ) ^ w.length * (∑ m ∈ Finset.range (k + 1), (pieceJets 0 f J x m) ^ 2) := by
          have hswap : ∑ b : ι, ((leibnizTerms w).map (fun p => (J p.2 x b) ^ 2)).sum =
              ((leibnizTerms w).map (fun p => frameNormSq (J p.2 x))).sum := by
            clear h1 h2
            induction (leibnizTerms w) with
            | nil => simp
            | cons p L ihl =>
              simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ihl, frameNormSq]
          rw [hswap]
          have hL : ∀ L : List (List (Fin 2) × List (Fin 2)),
              (∀ p ∈ L, p.2.length ≤ k) →
              (L.map (fun p => frameNormSq (J p.2 x))).sum ≤
                (L.length : ℝ) * (∑ m ∈ Finset.range (k + 1), (pieceJets 0 f J x m) ^ 2) := by
            intro L hL
            induction L with
            | nil => simp
            | cons p L ihl =>
              simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
              linarith [frameNormSq_le_sum_pieceJets x hx0 p.2 (hL p (by simp)),
                ihl fun q hq => hL q (by simp [hq])]
          simpa [leibnizTerms_length] using hL (leibnizTerms w) fun p hp => by
            have := leibnizTerms_mem_length hp; omega
        calc (J' w x a) ^ 2
            ≤ (Fintype.card ι : ℝ) * ∑ b : ι,
                ((2 : ℝ) ^ w.length * B ^ 2 * ((leibnizTerms w).map (fun p => (J p.2 x b) ^ 2)).sum) :=
              h1.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ => h2 b) (Nat.cast_nonneg _))
          _ = (Fintype.card ι : ℝ) * ((2 : ℝ) ^ w.length * B ^ 2) *
                ∑ b : ι, ((leibnizTerms w).map (fun p => (J p.2 x b) ^ 2)).sum := by
              rw [← Finset.mul_sum]; ring
          _ ≤ (Fintype.card ι : ℝ) * ((2 : ℝ) ^ w.length * B ^ 2) *
                ((2 : ℝ) ^ w.length * (∑ m ∈ Finset.range (k + 1), (pieceJets 0 f J x m) ^ 2)) :=
              mul_le_mul_of_nonneg_left hsum_b (by positivity)
          _ = (Fintype.card ι : ℝ) * (4 : ℝ) ^ w.length * B ^ 2 *
                (∑ m ∈ Finset.range (k + 1), (pieceJets 0 f J x m) ^ 2) := by
              have h4 : (2 : ℝ) ^ w.length * (2 : ℝ) ^ w.length = (4 : ℝ) ^ w.length := by
                rw [← mul_pow]; norm_num
              rw [← h4]; ring
      calc frameNormSq (J' w x)
          ≤ ∑ _a : ι, ((Fintype.card ι : ℝ) * (4 : ℝ) ^ w.length * B ^ 2 *
              (∑ m ∈ Finset.range (k + 1), (pieceJets 0 f J x m) ^ 2)) :=
            Finset.sum_le_sum fun a _ => hcomp a
        _ = (Fintype.card ι : ℝ) ^ 2 * (4 : ℝ) ^ w.length * B ^ 2 *
              (∑ m ∈ Finset.range (k + 1), (pieceJets 0 f J x m) ^ 2) := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    have hsum_j : ∑ j ∈ Finset.range (k + 1), (pieceJets 0 Mf J' x j) ^ 2 ≤
        matMulConst (Fintype.card ι) k B * ∑ m ∈ Finset.range (k + 1), (pieceJets 0 f J x m) ^ 2 := by
      have hterm_j : ∀ j ∈ Finset.range (k + 1),
          (pieceJets 0 Mf J' x j) ^ 2 ≤
            (Fintype.card ι : ℝ) ^ 2 * (8 : ℝ) ^ k * B ^ 2 *
              (∑ m ∈ Finset.range (k + 1), (pieceJets 0 f J x m) ^ 2) := by
        intro j hj
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        cases j with
        | zero =>
          rw [pieceJets_zero_sq, sub_zero]
          have hMf_eq : Mf x = J' [] x := by
            ext a; simp [Mf, J', matJet, leibnizTerms, iterDir, hx0]
          rw [hMf_eq]
          have h18 : (1 : ℝ) ≤ (8 : ℝ) ^ k := one_le_pow₀ (by norm_num)
          calc frameNormSq (J' [] x)
              ≤ (Fintype.card ι : ℝ) ^ 2 * (4 : ℝ) ^ 0 * B ^ 2 *
                  (∑ m ∈ Finset.range (k + 1), (pieceJets 0 f J x m) ^ 2) :=
                hbase [] (Nat.zero_le k)
            _ = (Fintype.card ι : ℝ) ^ 2 * B ^ 2 *
                  (∑ m ∈ Finset.range (k + 1), (pieceJets 0 f J x m) ^ 2) * 1 := by ring
            _ ≤ (Fintype.card ι : ℝ) ^ 2 * B ^ 2 *
                  (∑ m ∈ Finset.range (k + 1), (pieceJets 0 f J x m) ^ 2) * (8 : ℝ) ^ k :=
                mul_le_mul_of_nonneg_left h18 (by positivity)
            _ = (Fintype.card ι : ℝ) ^ 2 * (8 : ℝ) ^ k * B ^ 2 *
                  (∑ m ∈ Finset.range (k + 1), (pieceJets 0 f J x m) ^ 2) := by ring
        | succ m =>
          rw [pieceJets_succ_sq, covTensorNormSq]
          have h1 : ∑ w : Fin (m + 1) → Fin 2, frameNormSq (J' (List.ofFn w) x) ≤
              ∑ _w : Fin (m + 1) → Fin 2,
                ((Fintype.card ι : ℝ) ^ 2 * (4 : ℝ) ^ (m + 1) * B ^ 2 *
                  (∑ l ∈ Finset.range (k + 1), (pieceJets 0 f J x l) ^ 2)) :=
            Finset.sum_le_sum fun w _ => by
              simpa [List.length_ofFn] using hbase (List.ofFn w) (by rw [List.length_ofFn]; exact hjk)
          have hcard : (Fintype.card (Fin (m + 1) → Fin 2) : ℝ) = (2 : ℝ) ^ (m + 1) := by simp
          have h8 : (2 : ℝ) ^ (m + 1) * (4 : ℝ) ^ (m + 1) ≤ (8 : ℝ) ^ k := by
            rw [← mul_pow]; norm_num; exact pow_le_pow_right₀ (by norm_num) hjk
          calc ∑ w : Fin (m + 1) → Fin 2, frameNormSq (J' (List.ofFn w) x)
              ≤ (2 : ℝ) ^ (m + 1) * ((Fintype.card ι : ℝ) ^ 2 * (4 : ℝ) ^ (m + 1) * B ^ 2 *
                  (∑ l ∈ Finset.range (k + 1), (pieceJets 0 f J x l) ^ 2)) := by
                simpa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard] using h1
            _ = (Fintype.card ι : ℝ) ^ 2 * B ^ 2 *
                  (∑ l ∈ Finset.range (k + 1), (pieceJets 0 f J x l) ^ 2) *
                  ((2 : ℝ) ^ (m + 1) * (4 : ℝ) ^ (m + 1)) := by ring
            _ ≤ (Fintype.card ι : ℝ) ^ 2 * B ^ 2 *
                  (∑ l ∈ Finset.range (k + 1), (pieceJets 0 f J x l) ^ 2) * (8 : ℝ) ^ k :=
                mul_le_mul_of_nonneg_left h8 (by positivity)
            _ = (Fintype.card ι : ℝ) ^ 2 * (8 : ℝ) ^ k * B ^ 2 *
                  (∑ l ∈ Finset.range (k + 1), (pieceJets 0 f J x l) ^ 2) := by ring
      calc ∑ j ∈ Finset.range (k + 1), (pieceJets 0 Mf J' x j) ^ 2
          ≤ ∑ _j ∈ Finset.range (k + 1),
              ((Fintype.card ι : ℝ) ^ 2 * (8 : ℝ) ^ k * B ^ 2 *
                (∑ m ∈ Finset.range (k + 1), (pieceJets 0 f J x m) ^ 2)) :=
            Finset.sum_le_sum hterm_j
        _ = matMulConst (Fintype.card ι) k B *
              ∑ m ∈ Finset.range (k + 1), (pieceJets 0 f J x m) ^ 2 := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, matMulConst]
            push_cast; ring
    unfold weightedIntegrand
    calc (∑ j ∈ Finset.range (k + 1), (pieceJets 0 Mf J' x j) ^ 2) * Real.exp (2 * δ * dist x)
        ≤ (matMulConst (Fintype.card ι) k B *
            ∑ m ∈ Finset.range (k + 1), (pieceJets 0 f J x m) ^ 2) * Real.exp (2 * δ * dist x) :=
          mul_le_mul_of_nonneg_right hsum_j (Real.exp_pos _).le
      _ = matMulConst (Fintype.card ι) k B *
            ((∑ m ∈ Finset.range (k + 1), (pieceJets 0 f J x m) ^ 2) * Real.exp (2 * δ * dist x)) := by
          ring
  have hfin : weightedFinite (volume.restrict S) k δ dist (pieceJets 0 Mf J') := by
    refine Integrable.mono' (hnorm.1.const_mul (matMulConst (Fintype.card ι) k B)) hmeas_int ?_
    filter_upwards [hpt] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg]
    · exact hx
    · exact mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Real.exp_pos _).le
  refine ⟨weightedIntegral (volume.restrict S) k δ dist (pieceJets 0 Mf J'),
    ⟨hfin, (zero_add _).symm⟩, ?_⟩
  have hmono : weightedIntegral (volume.restrict S) k δ dist (pieceJets 0 Mf J') ≤
      matMulConst (Fintype.card ι) k B * weightedIntegral (volume.restrict S) k δ dist (pieceJets 0 f J) := by
    have hmul : ∫ x in S, matMulConst (Fintype.card ι) k B *
          weightedIntegrand k δ dist (pieceJets 0 f J) x =
        matMulConst (Fintype.card ι) k B *
          weightedIntegral (volume.restrict S) k δ dist (pieceJets 0 f J) := by
      simpa [weightedIntegral, weightedIntegrand, smul_eq_mul] using
        integral_smul (μ := volume.restrict S) (matMulConst (Fintype.card ι) k B)
          (weightedIntegrand k δ dist (pieceJets 0 f J))
    exact (integral_mono_ae hfin (hnorm.1.const_mul _) hpt).trans_eq hmul
  rw [hnorm.2, zero_add]
  exact hmono

end MatrixMul

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Return
