import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.Back.CoreBound
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.Back.NeckAlgebra

/-! # Uniform Neck/End `CylSq` Bound for `w.back` (Pardon B.7.3) -/

noncomputable section
open scoped Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert
open Set Topology Filter MeasureTheory AN EL DM

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.Back

section NeckBound

variable {I : Context} (g : G I)

set_option maxHeartbeats 800000 in
/-- Single-side (`b : Bool`) weighted-integral bound for a smoothed node with `S₀ ≤ length (p.1 j)`. -/
private theorem neck_side_bound (hg : g.Good) (w : W g) (j : Fin g.D.N) (b : Bool) :
    ∃ S₀ C : ℝ, 4 < S₀ ∧ 1 ≤ C ∧
      ∀ p ∈ g.D.Ω, p.1 j ≠ 0 → S₀ ≤ length (p.1 j) →
        ∀ h : (w.f p).H, w.Return p h →
          ∀ r_tot : ℝ, g.TargetSq p (w.form p h) r_tot →
          ∀ s₀ bₚ : ℝ,
            HasPieceNormSq PieceKind.bubbleEnd.region 0 (g.D.k - 1) g.D.δ 0
              (g.neckForm 0 (w.form 0 (w.back p h)) j b) s₀ →
            IsPeriodicIn (PieceKind.bubbleNeck (length (p.1 j))).region
              (g.neckForm p (w.form p h) j true) →
            HasPieceNormSq (PieceKind.bubbleNeck (length (p.1 j))).region 0 (g.D.k - 1) g.D.δ 0
              (g.neckForm p (w.form p h) j true) bₚ →
            s₀ ≤ C * bₚ := by
  let ι := Fin 2 × G.UnitFrame (I := I)
  set k := g.D.k - 1; set δ := g.D.δ
  have hδ0 : 0 < δ := hg.1.2.2.2.2.2.2.2.2.2.1
  obtain ⟨S₀, B, hS₀_gt4, hB1, hunif⟩ := exists_neck_uniform_bound g hg j b
  set C_mat : ℝ := (k + 1 : ℝ) * (2 ^ k : ℝ) ^ 3 * (Fintype.card ι : ℝ) ^ 2 * B ^ 2
  set C : ℝ := 1 + Real.exp (4 * δ) * C_mat
  have hC1 : 1 ≤ C := by
    dsimp only [C]
    have : 0 ≤ Real.exp (4 * δ) * C_mat := by positivity
    linarith
  refine ⟨S₀, C, hS₀_gt4, hC1, fun p hp ha hS h hret r_tot htgt s₀ bₚ h₀ hper hₚ => ?_⟩
  set a := p.1 j
  set S := length a
  have hS4 : 4 < S := lt_of_lt_of_le hS₀_gt4 hS
  obtain ⟨hM_cd, hM_bd⟩ := hunif p hp ha hS
  rcases h₀ with ⟨J₀, hJ₀, hfin₀, hs₀⟩
  rcases hₚ with ⟨Jₚ, hJₚ, hfinₚ, hbₚ⟩
  set R_end := PieceKind.bubbleEnd.region
  set R_neck := (PieceKind.bubbleNeck S).region
  set f₀ := g.neckForm 0 (w.form 0 (w.back p h)) j b
  set fₚ := g.neckForm p (w.form p h) j true
  set U_left : Set PlaneCoord := {y : PlaneCoord | 0 < y 1 ∧ y 1 < 3 * S + 2}
  set U_right : Set PlaneCoord := {y : PlaneCoord | 3 * S + 1 < y 1}
  have hU_left : IsOpen U_left :=
    (isOpen_lt continuous_const (EuclideanSpace.proj 1).continuous).inter
      (isOpen_lt (EuclideanSpace.proj 1).continuous continuous_const)
  have hU_right : IsOpen U_right := isOpen_lt continuous_const (EuclideanSpace.proj 1).continuous
  have hU_left_end : U_left ⊆ R_end.strip := fun _ hy => hy.1
  have hU_left_neck : U_left ⊆ R_neck.strip := fun _ ⟨h1, h2⟩ => ⟨h1, by linarith⟩
  have hU_left_4S : U_left ⊆ {y : PlaneCoord | 0 < y 1 ∧ y 1 < 4 * S} := fun _ ⟨h1, h2⟩ => ⟨h1, by linarith⟩
  have hU_right_end : U_right ⊆ R_end.strip := fun y hy => show 0 < y 1 by
    have : 3 * S + 1 < y 1 := hy; linarith
  let words : Finset (List (Fin 2)) :=
    (Finset.range (k + 1)).biUnion fun l => Finset.univ.image (fun u : Fin l → Fin 2 => List.ofFn u)
  have hmem_words : ∀ u : List (Fin 2), u.length ≤ k → u ∈ words := fun u hu => by
    simp only [words, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨u.length, Nat.lt_succ_of_le hu, fun m => u.get m, List.ofFn_get u⟩
  have hlen_words : ∀ u ∈ words, u.length ≤ k := fun u hu => by
    simp only [words, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image] at hu
    rcases hu with ⟨l, hl, _, _, rfl⟩; simp only [List.length_ofFn]; omega
  -- 1. Vanishing of `J₀` on `U_right`
  have hJ₀_right : ∀ᵐ y ∂(volume.restrict U_right), ∀ u ∈ words, J₀ u y = 0 := by
    have h0_ae : f₀ =ᵐ[volume.restrict U_right] (fun _ => 0) := by
      filter_upwards [ae_restrict_mem hU_right.measurableSet] with y hy
      have hy' : 3 * S + 1 < y 1 := hy
      exact neckForm_back_eq_zero_of_gt g hret j ha b (by linarith) (le_of_lt hy')
    have hJ₀_r := hasCovJet_mono hU_right_end hU_right.measurableSet hJ₀
    have hJc := hasCovJet_const (ι := ι) (k := k) hU_right 0
    refine (ae_ball_iff (Finset.countable_toSet words)).mpr fun u hu => ?_
    have hlen := hlen_words u (Finset.mem_coe.mp hu)
    filter_upwards [chartWeakCovWord_zero_ae_unique hU_right u h0_ae (hJ₀_r u hlen) (hJc u hlen)] with y hy
    rw [hy]; split_ifs <;> rfl
  -- 2. Split `R_end.period` into `P_lo` and `P_hi`
  set P_lo : Set PlaneCoord := R_end.period ∩ {y : PlaneCoord | y 1 ≤ 3 * S + 1}
  set P_hi : Set PlaneCoord := R_end.period ∩ {y : PlaneCoord | 3 * S + 1 < y 1}
  have hP_end_meas : MeasurableSet R_end.period := by
    change MeasurableSet {x : PlaneCoord | 0 ≤ x 0 ∧ x 0 < 1 ∧ 0 ≤ x 1}
    exact ((isClosed_le continuous_const (EuclideanSpace.proj 0).continuous).measurableSet).inter
      (((isOpen_lt (EuclideanSpace.proj 0).continuous continuous_const).measurableSet).inter
        (isClosed_le continuous_const (EuclideanSpace.proj 1).continuous).measurableSet)
  have hP_lo_meas : MeasurableSet P_lo :=
    hP_end_meas.inter (isClosed_le (EuclideanSpace.proj 1).continuous continuous_const).measurableSet
  have hP_hi_meas : MeasurableSet P_hi := hP_end_meas.inter hU_right.measurableSet
  have hP_union : R_end.period = P_lo ∪ P_hi := by
    ext y; simp only [P_lo, P_hi, mem_union, mem_inter_iff, mem_setOf_eq]
    exact ⟨fun hy => (le_or_gt (y 1) (3 * S + 1)).imp (⟨hy, ·⟩) (⟨hy, ·⟩), fun h => h.elim And.left And.left⟩
  have hP_disj : Disjoint P_lo P_hi :=
    Set.disjoint_left.mpr fun y ⟨_, (h1 : y 1 ≤ 3 * S + 1)⟩ ⟨_, (h2 : 3 * S + 1 < y 1)⟩ => not_lt_of_ge h1 h2
  have hP_lo_neck : P_lo ⊆ R_neck.period := fun y ⟨hy, (hle : y 1 ≤ 3 * S + 1)⟩ => ⟨hy.1, hy.2.1, hy.2.2, by linarith⟩
  have hP_hi_right : P_hi ⊆ U_right := fun _ h => h.2
  let I₀ : PlaneCoord → ℝ := fun y =>
    (∑ l ∈ Finset.range (k + 1), (pieceJets 0 f₀ J₀ y l) ^ 2) * Real.exp (2 * δ * R_end.distance y)
  let Iₚ : PlaneCoord → ℝ := fun y =>
    (∑ l ∈ Finset.range (k + 1), (pieceJets 0 fₚ Jₚ y l) ^ 2) * Real.exp (2 * δ * R_neck.distance y)
  have hfin₀_on : IntegrableOn I₀ R_end.period volume := hfin₀
  have hfinₚ_on : IntegrableOn Iₚ R_neck.period volume := hfinₚ
  have hI₀_hi : ∫ y in P_hi, I₀ y = 0 := by
    have hzero : ∀ᵐ y ∂(volume.restrict P_hi), I₀ y = 0 := by
      filter_upwards [ae_restrict_mem hP_hi_meas,
        ae_restrict_of_ae_restrict_of_subset hP_hi_right hJ₀_right] with y hy hJy
      have hf0 : f₀ y = 0 := neckForm_back_eq_zero_of_gt g hret j ha b hy.1.2.2 (le_of_lt hy.2)
      have hsum0 : ∑ l ∈ Finset.range (k + 1), (pieceJets 0 f₀ J₀ y l) ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun l hl => ?_
        cases l with
        | zero => simp [pieceJets_zero_sq, hf0, frameNormSq]
        | succ l' =>
          rw [pieceJets_succ_sq]
          refine Finset.sum_eq_zero fun u _ => ?_
          rw [hJy _ (hmem_words _ (by simp [Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)]))]; simp [frameNormSq]
      simp [I₀, hsum0]
    rw [integral_congr_ae hzero, integral_zero]
  have hI₀_split : ∫ y in R_end.period, I₀ y = ∫ y in P_lo, I₀ y := by
    rw [hP_union, setIntegral_union hP_disj hP_hi_meas (hfin₀_on.mono_set (by rw [hP_union]; exact subset_union_left))
      (hfin₀_on.mono_set (by rw [hP_union]; exact subset_union_right)), hI₀_hi, add_zero]
  have hP_lo_null : volume (P_lo \ U_left) = 0 := by
    refine measure_mono_null ?_ (volume_period_diff_strip R_end)
    intro y ⟨⟨hyP, (hle : y 1 ≤ 3 * S + 1)⟩, hnU⟩
    refine ⟨hyP, fun hst => hnU ⟨hst, by linarith⟩⟩
  have hres_lo : ∀ {P : PlaneCoord → Prop}, (∀ᵐ y ∂(volume.restrict U_left), P y) →
      ∀ᵐ y ∂(volume.restrict P_lo), P y := by
    intro P hP
    let Q : Set PlaneCoord := P_lo ∩ U_left
    have h1 : ∀ᵐ y ∂(volume.restrict Q), P y :=
      ae_restrict_of_ae_restrict_of_subset Set.inter_subset_right hP
    have hset : P_lo =ᵐ[volume] Q :=
      ae_eq_set.mpr ⟨by simpa [Q, Set.diff_inter_self_eq_diff] using hP_lo_null,
        by simp [Q, Set.diff_eq_empty.mpr Set.inter_subset_left]⟩
    rwa [Measure.restrict_congr_set hset]
  have hwt : ∀ y ∈ P_lo, Real.exp (2 * δ * R_end.distance y) ≤
      Real.exp (4 * δ) * Real.exp (2 * δ * R_neck.distance y) := by
    intro y ⟨_, (hle : y 1 ≤ 3 * S + 1)⟩
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hdist : R_end.distance y ≤ 2 + R_neck.distance y := by
      simp only [R_end, R_neck, PieceKind.region, CylinderRegion.distance, sub_zero]
      rcases le_total (y 1) (6 * S - y 1) with h1 | h1
      · rw [min_eq_left h1]; linarith
      · rw [min_eq_right h1]; linarith
    nlinarith
  have hM_cd' : ∀ r c, ContDiffOn ℝ ∞ (fun y => backNeckMat g p j b y r c) U_left :=
    fun r c => (hM_cd r c).mono hU_left_4S
  -- 3. Case split on `b : Bool`
  have hI₀_le : ∫ y in P_lo, I₀ y ≤ C * ∫ y in R_neck.period, Iₚ y := by
    cases b with
    | true =>
      have hJₚ_l := hasCovJet_mono hU_left_neck hU_left.measurableSet hJₚ
      have hJ_mat := hasCovJet_matrix_smooth hU_left hM_cd' hJₚ_l
      have hae_l : f₀ =ᵐ[volume.restrict U_left]
          (fun y r => ∑ c : ι, backNeckMat g p j true y r c * fₚ y c) := by
        filter_upwards [ae_restrict_mem hU_left.measurableSet] with y hy
        ext r; exact neckForm_back_eq_mul g hg hp hret j ha true hy.1.le (by linarith [hy.2]) r
      have hJ₀_l := hasCovJet_mono hU_left_end hU_left.measurableSet hJ₀
      have hJeq_l : ∀ᵐ y ∂(volume.restrict U_left),
          ∀ u ∈ words, J₀ u y = matrixJet (backNeckMat g p j true) Jₚ u y :=
        (ae_ball_iff (Finset.countable_toSet words)).mpr fun u hu =>
          chartWeakCovWord_zero_ae_unique hU_left u hae_l
            (hJ₀_l u (hlen_words u (Finset.mem_coe.mp hu)))
            (hJ_mat u (hlen_words u (Finset.mem_coe.mp hu)))
      have hpw : ∀ᵐ y ∂(volume.restrict P_lo), I₀ y ≤ C * Iₚ y := by
        filter_upwards [ae_restrict_mem hP_lo_meas, hres_lo (ae_restrict_mem hU_left.measurableSet),
          hres_lo hJeq_l, hres_lo (hJₚ_l [] (Nat.zero_le k)).symm] with y hyP hyU hJy hJp0
        have hf₀_eq : f₀ y = matrixJet (backNeckMat g p j true) Jₚ [] y := by
          ext r
          simp only [matrixJet, wordSplits, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, add_zero, dirDerivWord, hJp0]
          exact neckForm_back_eq_mul g hg hp hret j ha true hyU.1.le (by linarith [hyU.2]) r
        have hsum := sum_pieceJets_matrixJet_le (by linarith : (0 : ℝ) ≤ B) hf₀_eq hJp0
          (fun u hu => hJy u (hmem_words u hu)) (fun u hu => hM_bd u hu y hyU.1 hyU.2)
        have hnn : 0 ≤ ∑ l ∈ Finset.range (k + 1), (pieceJets 0 fₚ Jₚ y l) ^ 2 :=
          Finset.sum_nonneg fun _ _ => sq_nonneg _
        have h1 := mul_le_mul hsum (hwt y hyP) (Real.exp_pos _).le (by positivity)
        have hC_ge : Real.exp (4 * δ) * C_mat ≤ C := by dsimp only [C]; linarith
        calc I₀ y ≤ (C_mat * ∑ l ∈ Finset.range (k + 1), (pieceJets 0 fₚ Jₚ y l) ^ 2) *
              (Real.exp (4 * δ) * Real.exp (2 * δ * R_neck.distance y)) := h1
          _ = (Real.exp (4 * δ) * C_mat) * Iₚ y := by dsimp only [Iₚ]; ring
          _ ≤ C * Iₚ y := mul_le_mul_of_nonneg_right hC_ge (mul_nonneg hnn (Real.exp_pos _).le)
      have h1 := integral_mono_ae (hfin₀_on.mono_set (by rw [hP_union]; exact subset_union_left))
        ((hfinₚ_on.mono_set hP_lo_neck).const_mul C) hpw
      rw [integral_mul_left] at h1
      have h2 : ∫ y in P_lo, Iₚ y ≤ ∫ y in R_neck.period, Iₚ y :=
        setIntegral_mono_set hfinₚ
          (Eventually.of_forall fun y => mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Real.exp_pos _).le)
          (Eventually.of_forall hP_lo_neck)
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (by linarith))
    | false =>
      let Jₚs : List (Fin 2) → PlaneCoord → ι → ℝ :=
        fun u y => (-1 : ℝ) ^ (u.length + 1) • Jₚ u (seam a y)
      have hJₚ_seam : HasCovJet R_neck.strip 0 k (fun y => -(fₚ (seam a y))) Jₚs :=
        hasCovJet_neg_comp_seam a hJₚ
      have hJₚs_l := hasCovJet_mono hU_left_neck hU_left.measurableSet hJₚ_seam
      have hJ_mat := hasCovJet_matrix_smooth hU_left hM_cd' hJₚs_l
      have hae_l : f₀ =ᵐ[volume.restrict U_left]
          (fun y r => ∑ c : ι, backNeckMat g p j false y r c * (-(fₚ (seam a y)) c)) := by
        filter_upwards [ae_restrict_mem hU_left.measurableSet] with y hy
        have hyw : y ∈ wide a := ⟨by linarith [hy.1], Or.inr (by linarith [hy.2])⟩
        ext r; dsimp only [f₀, fₚ]
        rw [neckForm_back_eq_mul g hg hp hret j ha false hy.1.le (by linarith [hy.2]) r]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [neckForm_false_eq_neg_true_seam g hg hp htgt j ha hyw]; rfl
      have hJ₀_l := hasCovJet_mono hU_left_end hU_left.measurableSet hJ₀
      have hJeq_l : ∀ᵐ y ∂(volume.restrict U_left),
          ∀ u ∈ words, J₀ u y = matrixJet (backNeckMat g p j false) Jₚs u y :=
        (ae_ball_iff (Finset.countable_toSet words)).mpr fun u hu =>
          chartWeakCovWord_zero_ae_unique hU_left u hae_l
            (hJ₀_l u (hlen_words u (Finset.mem_coe.mp hu)))
            (hJ_mat u (hlen_words u (Finset.mem_coe.mp hu)))
      have hIₚ_per : ∀ᵐ y ∂(volume.restrict R_neck.strip), Iₚ (y + planeDir 0) = Iₚ y := by
        have hall : ∀ᵐ y ∂(volume.restrict R_neck.strip), ∀ u ∈ words, Jₚ u (y + planeDir 0) = Jₚ u y :=
          (ae_ball_iff (Finset.countable_toSet words)).mpr fun u hu =>
            hasCovJet_bubbleNeck_periodic_ae hper hJₚ u (hlen_words u (Finset.mem_coe.mp hu))
        filter_upwards [hall, hper] with y hJy hfy
        have h1 : (y + planeDir 0) 1 = y 1 := by rw [PiLp.add_apply, planeDir_zero_apply]; norm_num
        have hdist : R_neck.distance (y + planeDir 0) = R_neck.distance y := by
          simp only [R_neck, PieceKind.region, CylinderRegion.distance, h1]
        dsimp only [Iₚ]; rw [hdist]; congr 1
        refine Finset.sum_congr rfl fun l hl => ?_
        cases l with
        | zero => rw [pieceJets_zero_sq, pieceJets_zero_sq, hfy]
        | succ l' =>
          rw [pieceJets_succ_sq, pieceJets_succ_sq]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [hJy _ (hmem_words _ (by simp [Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)]))]
      obtain ⟨hseam_int, hseam_eq⟩ := integrableOn_comp_seam_of_periodic (by linarith : 0 < length a) hIₚ_per hfinₚ
      have hpw : ∀ᵐ y ∂(volume.restrict P_lo), I₀ y ≤ C * Iₚ (seam a y) := by
        filter_upwards [ae_restrict_mem hP_lo_meas, hres_lo (ae_restrict_mem hU_left.measurableSet),
          hres_lo hJeq_l, hres_lo (hJₚs_l [] (Nat.zero_le k)).symm] with y hyP hyU hJy hJps0
        have hyw : y ∈ wide a := ⟨by linarith [hyU.1], Or.inr (by linarith [hyU.2])⟩
        have hf₀_eq : f₀ y = matrixJet (backNeckMat g p j false) Jₚs [] y := by
          ext r
          simp only [matrixJet, wordSplits, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, add_zero, dirDerivWord, hJps0]
          dsimp only [f₀, fₚ]
          rw [neckForm_back_eq_mul g hg hp hret j ha false hyU.1.le (by linarith [hyU.2]) r]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [neckForm_false_eq_neg_true_seam g hg hp htgt j ha hyw]
        let fₚs : PlaneCoord → ι → ℝ := fun z => -(fₚ (seam a z))
        have hsum := sum_pieceJets_matrixJet_le (fₚ := fₚs) (by linarith : (0 : ℝ) ≤ B) hf₀_eq hJps0
          (fun u hu => hJy u (hmem_words u hu)) (fun u hu => hM_bd u hu y hyU.1 hyU.2)
        have hjet_eq : ∑ l ∈ Finset.range (k + 1), (pieceJets 0 fₚs Jₚs y l) ^ 2 =
            ∑ l ∈ Finset.range (k + 1), (pieceJets 0 fₚ Jₚ (seam a y) l) ^ 2 := by
          refine Finset.sum_congr rfl fun l _ => ?_
          cases l with
          | zero => simp only [fₚs, pieceJets_zero_sq, sub_zero, frameNormSq, Pi.neg_apply, neg_sq]; rfl
          | succ l' =>
            rw [pieceJets_succ_sq, pieceJets_succ_sq]
            refine Finset.sum_congr rfl fun u _ => ?_
            simp only [Jₚs, frameNormSq, Pi.smul_apply, smul_eq_mul, mul_pow]
            have hpow : ((-1 : ℝ) ^ ((List.ofFn u).length + 1)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
            simp only [hpow, one_mul]; rfl
        have hdist_seam : R_neck.distance (seam a y) = R_neck.distance y := by
          simp only [R_neck, PieceKind.region, CylinderRegion.distance, seam_apply_one, sub_zero, S]
          rw [show 6 * length a - (6 * length a - y 1) = y 1 by ring, min_comm]
        rw [hjet_eq] at hsum
        have hnn : 0 ≤ ∑ l ∈ Finset.range (k + 1), (pieceJets 0 fₚ Jₚ (seam a y) l) ^ 2 :=
          Finset.sum_nonneg fun _ _ => sq_nonneg _
        have h1 := mul_le_mul hsum (hwt y hyP) (Real.exp_pos _).le
          (mul_nonneg (by positivity : (0 : ℝ) ≤ (k + 1 : ℝ) * (2 ^ k : ℝ) ^ 3 * (Fintype.card ι : ℝ) ^ 2 * B ^ 2) hnn)
        have hC_ge : Real.exp (4 * δ) * C_mat ≤ C := by dsimp only [C]; linarith
        calc I₀ y ≤ (C_mat * ∑ l ∈ Finset.range (k + 1), (pieceJets 0 fₚ Jₚ (seam a y) l) ^ 2) *
              (Real.exp (4 * δ) * Real.exp (2 * δ * R_neck.distance y)) := h1
          _ = (Real.exp (4 * δ) * C_mat) * Iₚ (seam a y) := by dsimp only [Iₚ]; rw [hdist_seam]; ring
          _ ≤ C * Iₚ (seam a y) := mul_le_mul_of_nonneg_right hC_ge (mul_nonneg hnn (Real.exp_pos _).le)
      have h1 := integral_mono_ae (hfin₀_on.mono_set (by rw [hP_union]; exact subset_union_left))
        ((hseam_int.mono_set hP_lo_neck).const_mul C) hpw
      rw [integral_mul_left] at h1
      have h2 : ∫ y in P_lo, Iₚ (seam a y) ≤ ∫ y in R_neck.period, Iₚ (seam a y) :=
        setIntegral_mono_set hseam_int
          (Eventually.of_forall fun y => mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Real.exp_pos _).le)
          (Eventually.of_forall hP_lo_neck)
      rw [hseam_eq] at h2
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (by linarith))
  rw [hs₀, hbₚ]
  simp only [frameNormSq, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero, zero_add]
  change ∫ y in R_end.period, I₀ y ≤ C * ∫ y in R_neck.period, Iₚ y
  rw [hI₀_split]
  exact hI₀_le

/-- Uniform `CylSq` bound on a node `j : Fin g.D.N` for `p` in a neighborhood of `0`. -/
theorem neck_back_bound (hg : g.Good) (w : W g) (j : Fin g.D.N) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ p in 𝓝 (0 : g.D.P), ∀ h : (w.f p).H, w.Return p h →
      ∀ b₀ bₚ r_tot : ℝ, g.TargetSq p (w.form p h) r_tot →
      CylSq false (g.D.k - 1) g.D.δ ((0 : g.D.P).1 j) (g.neckForm 0 (w.form 0 (w.back p h)) j) 0 b₀ →
      CylSq false (g.D.k - 1) g.D.δ (p.1 j) (g.neckForm p (w.form p h) j) 0 bₚ →
      b₀ ≤ C * bₚ := by
  obtain ⟨S₁, C₁, hS₁, hC₁, hbd₁⟩ := neck_side_bound g hg w j true
  obtain ⟨S₂, C₂, hS₂, hC₂, hbd₂⟩ := neck_side_bound g hg w j false
  set S₀ : ℝ := max S₁ S₂
  set C : ℝ := C₁ + C₂
  have hC_pos : 0 < C := by dsimp only [C]; linarith
  have hΩ_nhds : g.D.Ω ∈ 𝓝 (0 : g.D.P) :=
    hg.1.2.2.2.2.2.2.2.2.2.2.2.2.1.mem_nhds hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hsmall_nhds : {p : g.D.P | ‖p.1 j‖ < Real.exp (-6 * S₀)} ∈ 𝓝 (0 : g.D.P) := by
    have hcont : Continuous (fun p : g.D.P => ‖p.1 j‖) :=
      ((continuous_apply j).comp continuous_fst).norm
    exact (isOpen_lt hcont continuous_const).mem_nhds (by simpa using Real.exp_pos (-6 * S₀))
  refine ⟨C, hC_pos, ?_⟩
  filter_upwards [hΩ_nhds, hsmall_nhds] with p hp hsmall h hret b₀ bₚ r_tot htgt hc₀ hcₚ
  have hc0_eq : (0 : g.D.P).1 j = 0 := rfl
  simp only [CylSq, hc0_eq, ↓reduceIte, Bool.false_eq_true] at hc₀
  rcases hc₀ with ⟨x₀, y₀, ⟨_, _, _, hx₀⟩, ⟨_, _, _, hy₀⟩, rfl⟩
  by_cases ha : p.1 j = 0
  · simp only [CylSq, ha, ↓reduceIte, Bool.false_eq_true] at hcₚ
    rcases hcₚ with ⟨xₚ, yₚ, ⟨_, _, _, hxₚ⟩, ⟨_, _, _, hyₚ⟩, rfl⟩
    have hx_eq : x₀ = xₚ :=
      hasPieceNormSq_bubbleEnd_eq_of_eqOn
        (fun y hy => neckForm_back_eq_retained g hg hp hret j ha true hy) hx₀ hxₚ
    have hy_eq : y₀ = yₚ :=
      hasPieceNormSq_bubbleEnd_eq_of_eqOn
        (fun y hy => neckForm_back_eq_retained g hg hp hret j ha false hy) hy₀ hyₚ
    have hxp_nn : 0 ≤ xₚ := by
      rcases hxₚ with ⟨_, _, _, rfl⟩
      exact add_nonneg (frameNormSq_nonneg _)
        (integral_nonneg fun _ => mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Real.exp_pos _).le)
    have hyp_nn : 0 ≤ yₚ := by
      rcases hyₚ with ⟨_, _, _, rfl⟩
      exact add_nonneg (frameNormSq_nonneg _)
        (integral_nonneg fun _ => mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Real.exp_pos _).le)
    rw [hx_eq, hy_eq]
    dsimp only [C]
    nlinarith
  · simp only [CylSq, ha, ↓reduceIte, Bool.false_eq_true] at hcₚ
    rcases hcₚ with ⟨c, _, hper, rfl, hₚ⟩
    have hS : S₀ ≤ length (p.1 j) := by
      unfold length
      have hpos : 0 < ‖p.1 j‖ := norm_pos_iff.mpr ha
      have hlog : Real.log ‖p.1 j‖ < -6 * S₀ := by
        rw [← Real.log_exp (-6 * S₀)]
        exact Real.log_lt_log hpos hsmall
      linarith
    have h1 := hbd₁ p hp ha ((le_max_left S₁ S₂).trans hS) h hret r_tot htgt x₀ bₚ hx₀ hper hₚ
    have h2 := hbd₂ p hp ha ((le_max_right S₁ S₂).trans hS) h hret r_tot htgt y₀ bₚ hy₀ hper hₚ
    dsimp only [C]; linarith

end NeckBound

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.Back
