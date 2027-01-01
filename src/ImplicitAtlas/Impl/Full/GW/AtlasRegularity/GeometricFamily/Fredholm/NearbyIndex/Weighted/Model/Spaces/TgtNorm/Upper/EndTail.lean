import Mathlib
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.TgtNorm.Upper.EndLeibniz

/-!
# Target Norm Upper Bound: Cylindrical Bubble Ends

Bounds `endSobolevNormVec` of `tgtWeighted` on each bubble end `e : NodeEnd g p` by `C * ‖η‖`.
-/

noncomputable section
open scoped Manifold ContDiff Topology ENNReal
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted.Model
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces
open Set MeasureTheory Filter

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.TgtNorm.Upper

set_option maxHeartbeats 2000000
set_option maxRecDepth 3000

lemma endTail_norm_bound {I : Context} {g : G I} (w : W g) (hg : g.Good) {p : g.D.P}
    (hp : p ∈ g.D.Ω) (hsp : w.SpacesAt p) (e : NodeEnd g p) :
    ∃ C : ℝ, 0 < C ∧ ∀ η : (w.f p).H,
      endSobolevNormVec ((Atlas.Basic.modelWeightedAtlasData hg hp).dummyData.endData e).region
        (g.D.k - 1)
        (tgtWeighted (Atlas.Basic.modelWeightedAtlasData hg hp).dummyData g.D.δ (1 / 2)
          ((Atlas.Basic.modelWeightedAtlasData hg hp).tgtMap w η) e) ≤
        C * ‖η‖ := by
  let A := Atlas.Basic.modelWeightedAtlasData hg hp
  let k' := g.D.k - 1
  have hδ : 0 < g.D.δ := hg.1.2.2.2.2.2.2.2.2.2.1
  let coeff (ab : ℕ × ℕ) : ℝ :=
    ((ab.2 + 1 : ℕ) : ℝ) *
      ∑ m ∈ Finset.range (ab.2 + 1), ((Nat.choose ab.2 m : ℝ) * g.D.δ ^ (ab.2 - m)) ^ 2
  have hcoeff_nn : ∀ ab, 0 ≤ coeff ab := fun ab =>
    mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  let K : ℝ := ∑ ab ∈ chartMultiIndices k', coeff ab
  have hK_nn : 0 ≤ K := Finset.sum_nonneg fun ab _ => hcoeff_nn ab
  refine ⟨(Fintype.card (G.UnitFrame (I := I)) : ℝ) * Real.sqrt K + 1, by positivity, fun η => ?_⟩
  obtain ⟨_, a, b, ha, hb, hr⟩ := hsp.2.2.2.1 η
  have hbj_le : b e.1.1 ≤ ‖η‖ ^ 2 := by
    have hsum_a : 0 ≤ ∑ i', a i' := Finset.sum_nonneg fun i' _ => compactSq_nonneg (ha i')
    have h1 : b e.1.1 ≤ ∑ j, b j :=
      Finset.single_le_sum (fun j _ => cylSq_nonneg (hb j)) (Finset.mem_univ e.1.1)
    linarith
  have hcyl := hb e.1.1
  unfold CylSq at hcyl
  rw [if_pos e.2] at hcyl
  obtain ⟨xT, xF, hT, hF, hbeq⟩ := hcyl
  have hx_piece : ∃ x : ℝ, 0 ≤ x ∧ x ≤ ‖η‖ ^ 2 ∧
      HasPieceNormSq (CylinderRegion.positive 0) 0 k' g.D.δ 0
        (g.neckForm p (w.form p η) e.1.1 e.1.2) x := by
    cases hside : e.1.2
    · exact ⟨xF, hasPieceNormSq_nonneg hF.2.2.2,
        by linarith [hasPieceNormSq_nonneg hT.2.2.2], hF.2.2.2⟩
    · exact ⟨xT, hasPieceNormSq_nonneg hT.2.2.2,
        by linarith [hasPieceNormSq_nonneg hF.2.2.2], hT.2.2.2⟩
  obtain ⟨x, hx_nn, hx_le, Gjet, hG, hwf, hweq⟩ := hx_piece
  have hstrip_sub : (CylinderRegion.positive 1).strip ⊆ (CylinderRegion.positive 0).strip := by
    intro y hy
    change (0 : ℝ) < y 1
    change (1 : ℝ) < y 1 at hy
    linarith
  have hper_sub : (CylinderRegion.positive 1).period ⊆ (CylinderRegion.positive 0).period := by
    intro y hy; exact ⟨hy.1, hy.2.1, le_trans zero_le_one hy.2.2⟩
  have hG1 : HasCovJet (CylinderRegion.positive 1).strip 0 k'
      (g.neckForm p (w.form p η) e.1.1 e.1.2) Gjet :=
    fun wd hwd => restrictWord (CylinderRegion.positive 0).isOpen_strip
      (CylinderRegion.positive 1).isOpen_strip hstrip_sub (hG wd hwd)
  have hcomp : ∀ l : G.UnitFrame (I := I),
      endSobolevNorm (CylinderRegion.positive 1) k'
        (fun y => tgtWeighted A.dummyData g.D.δ (1 / 2) (A.tgtMap w η) e y l) ≤
        Real.sqrt K * ‖η‖ := by
    intro l
    have hfun_eq : (fun y => tgtWeighted A.dummyData g.D.δ (1 / 2) (A.tgtMap w η) e y l) =
        fun y => expWt g.D.δ y * g.neckForm p (w.form p η) e.1.1 e.1.2 y (1, l) := rfl
    rw [hfun_eq]
    let H := expLeibnizJet g.D.δ Gjet (1, l)
    have hH_int : ∀ ab ∈ chartMultiIndices k',
        ∫⁻ y in (CylinderRegion.positive 1).period, (‖H ab y‖₊ : ℝ≥0∞) ^ (2 : ℝ) ≤
          ENNReal.ofReal (coeff ab * x) := by
      intro ab hab
      have hterm_ae : ∀ m ∈ Finset.range (ab.2 + 1),
          ∀ᵐ y ∂volume.restrict (CylinderRegion.positive 1).period,
            (expWt g.D.δ y * Gjet (canonicalWord (ab.1, m)) y (1, l)) ^ 2 ≤
              weightedIntegrand k' g.D.δ (CylinderRegion.positive 0).distance
                (pieceJets 0 (g.neckForm p (w.form p η) e.1.1 e.1.2) Gjet) y := by
        intro m hm
        have hlen : (canonicalWord (ab.1, m)).length ≤ k' := by
          have := (Finset.mem_filter.mp hab).2
          have := Finset.mem_range.mp hm
          simp [canonicalWord]; omega
        have h1 := jet_sq_le_weightedIntegrand (δ := g.D.δ)
          (dist := (CylinderRegion.positive 0).distance) hG hlen (1, l)
        have hper_strip : (CylinderRegion.positive 1).period ⊆ (CylinderRegion.positive 0).strip := by
          intro y hy
          change (0 : ℝ) < y 1
          change 0 ≤ y 0 ∧ y 0 < 1 ∧ 1 ≤ y 1 at hy
          linarith
        have h2 : volume.restrict (CylinderRegion.positive 1).period ≤
            volume.restrict (CylinderRegion.positive 0).strip :=
          Measure.restrict_mono hper_strip le_rfl
        filter_upwards [ae_mono h2 h1] with y hy
        have hexp_le : Real.exp (2 * g.D.δ * (y 1 - 1)) ≤ Real.exp (2 * g.D.δ * y 1) :=
          Real.exp_le_exp.mpr (by nlinarith)
        calc (expWt g.D.δ y * Gjet (canonicalWord (ab.1, m)) y (1, l)) ^ 2
            = (Gjet (canonicalWord (ab.1, m)) y (1, l)) ^ 2 * Real.exp (2 * g.D.δ * (y 1 - 1)) := by
              rw [mul_pow, mul_comm, expWt, ← Real.exp_nat_mul]
              congr 1; congr 1; ring
          _ ≤ (Gjet (canonicalWord (ab.1, m)) y (1, l)) ^ 2 * Real.exp (2 * g.D.δ * y 1) :=
              mul_le_mul_of_nonneg_left hexp_le (sq_nonneg _)
          _ ≤ weightedIntegrand k' g.D.δ (CylinderRegion.positive 0).distance
                (pieceJets 0 (g.neckForm p (w.form p η) e.1.1 e.1.2) Gjet) y := by
              simpa [CylinderRegion.distance] using hy
      have hpt : ∀ᵐ y ∂volume.restrict (CylinderRegion.positive 1).period,
          (‖H ab y‖₊ : ℝ≥0∞) ^ (2 : ℝ) ≤
            ENNReal.ofReal (coeff ab * weightedIntegrand k' g.D.δ (CylinderRegion.positive 0).distance
              (pieceJets 0 (g.neckForm p (w.form p η) e.1.1 e.1.2) Gjet) y) := by
        filter_upwards [(ae_ball_iff (Finset.countable_toSet _)).mpr hterm_ae] with y hy
        rw [← ENNReal.ofReal_coe_nnreal, coe_nnnorm,
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)]
        have hsq : ‖H ab y‖ ^ (2 : ℝ) = (H ab y) ^ 2 := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.norm_eq_abs, sq_abs]
        rw [hsq]
        refine ENNReal.ofReal_le_ofReal ?_
        have hcs : (H ab y) ^ 2 ≤ ((ab.2 + 1 : ℕ) : ℝ) *
            ∑ m ∈ Finset.range (ab.2 + 1),
              ((Nat.choose ab.2 m : ℝ) * g.D.δ ^ (ab.2 - m) *
                (expWt g.D.δ y * Gjet (canonicalWord (ab.1, m)) y (1, l))) ^ 2 := by
          simpa [H, expLeibnizJet, Finset.card_range] using
            sq_sum_le_card_mul_sum_sq (s := Finset.range (ab.2 + 1))
              (f := fun m => (Nat.choose ab.2 m : ℝ) * g.D.δ ^ (ab.2 - m) *
                (expWt g.D.δ y * Gjet (canonicalWord (ab.1, m)) y (1, l)))
        refine hcs.trans ?_
        rw [show coeff ab * weightedIntegrand k' g.D.δ (CylinderRegion.positive 0).distance
            (pieceJets 0 (g.neckForm p (w.form p η) e.1.1 e.1.2) Gjet) y =
          ((ab.2 + 1 : ℕ) : ℝ) * ∑ m ∈ Finset.range (ab.2 + 1),
            ((Nat.choose ab.2 m : ℝ) * g.D.δ ^ (ab.2 - m)) ^ 2 *
              weightedIntegrand k' g.D.δ (CylinderRegion.positive 0).distance
                (pieceJets 0 (g.neckForm p (w.form p η) e.1.1 e.1.2) Gjet) y by
          simp [coeff, Finset.sum_mul, mul_assoc]]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m hm => ?_) (Nat.cast_nonneg _)
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (hy m hm) (sq_nonneg _)
      calc ∫⁻ y in (CylinderRegion.positive 1).period, (‖H ab y‖₊ : ℝ≥0∞) ^ (2 : ℝ)
          ≤ ∫⁻ y in (CylinderRegion.positive 1).period,
              ENNReal.ofReal (coeff ab * weightedIntegrand k' g.D.δ (CylinderRegion.positive 0).distance
                (pieceJets 0 (g.neckForm p (w.form p η) e.1.1 e.1.2) Gjet) y) := lintegral_mono_ae hpt
        _ ≤ ∫⁻ y in (CylinderRegion.positive 0).period,
              ENNReal.ofReal (coeff ab * weightedIntegrand k' g.D.δ (CylinderRegion.positive 0).distance
                (pieceJets 0 (g.neckForm p (w.form p η) e.1.1 e.1.2) Gjet) y) :=
            lintegral_mono_set hper_sub
        _ = ENNReal.ofReal (coeff ab * x) := by
            unfold weightedIntegrand
            rw [← ofReal_integral_eq_lintegral_ofReal (hwf.const_mul (coeff ab))
              (ae_of_all _ fun y => mul_nonneg (hcoeff_nn ab)
                (mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Real.exp_pos _).le)),
              integral_mul_left]
            congr 2
            have h0 : frameNormSq (0 : Fin 2 × G.UnitFrame (I := I) → ℝ) = 0 := by
              simp [frameNormSq]
            rw [h0, zero_add] at hweq
            exact hweq.symm
    have hjet : HasEndWeakJet (CylinderRegion.positive 1) k'
        (fun y => expWt g.D.δ y * g.neckForm p (w.form p η) e.1.1 e.1.2 y (1, l)) H :=
      fun ab hab => ⟨expLeibnizJet_weakDerivMulti (CylinderRegion.positive 1).isOpen_strip
        g.D.δ hG1 (1, l) ab hab, (hH_int ab hab).trans_lt ENNReal.ofReal_lt_top⟩
    have hpow : endJetNormPow (CylinderRegion.positive 1) k' H ≤ ENNReal.ofReal (K * x) := by
      unfold endJetNormPow
      calc ∑ ab ∈ chartMultiIndices k',
              ∫⁻ y in (CylinderRegion.positive 1).period, (‖H ab y‖₊ : ℝ≥0∞) ^ (2 : ℝ)
          ≤ ∑ ab ∈ chartMultiIndices k', ENNReal.ofReal (coeff ab * x) :=
            Finset.sum_le_sum hH_int
        _ = ENNReal.ofReal (∑ ab ∈ chartMultiIndices k', coeff ab * x) :=
            (ENNReal.ofReal_sum_of_nonneg fun ab _ => mul_nonneg (hcoeff_nn ab) hx_nn).symm
        _ = ENNReal.ofReal (K * x) := by rw [← Finset.sum_mul]
    have hinf : (⨅ (G' : ℕ × ℕ → PlaneCoord → ℝ)
          (_ : HasEndWeakJet (CylinderRegion.positive 1) k'
            (fun y => expWt g.D.δ y * g.neckForm p (w.form p η) e.1.1 e.1.2 y (1, l)) G'),
          endJetNormPow (CylinderRegion.positive 1) k' G') ≤ ENNReal.ofReal (K * x) :=
      (iInf₂_le H hjet).trans hpow
    unfold endSobolevNorm
    have hle_enn : (⨅ (G' : ℕ × ℕ → PlaneCoord → ℝ)
          (_ : HasEndWeakJet (CylinderRegion.positive 1) k'
            (fun y => expWt g.D.δ y * g.neckForm p (w.form p η) e.1.1 e.1.2 y (1, l)) G'),
          endJetNormPow (CylinderRegion.positive 1) k' G') ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal (K * x) ^ (1 / 2 : ℝ) :=
      ENNReal.rpow_le_rpow hinf (by norm_num)
    have hto := ENNReal.toReal_mono (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top) hle_enn
    have hrhs : (ENNReal.ofReal (K * x) ^ (1 / 2 : ℝ)).toReal = Real.sqrt K * Real.sqrt x := by
      rw [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (mul_nonneg hK_nn hx_nn),
        ← Real.sqrt_eq_rpow, Real.sqrt_mul hK_nn]
    rw [hrhs] at hto
    refine hto.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg K))
    exact Real.sqrt_le_iff.mpr ⟨norm_nonneg η, hx_le⟩
  change ∑ l : G.UnitFrame (I := I),
      endSobolevNorm (CylinderRegion.positive 1) k'
        (fun y => tgtWeighted A.dummyData g.D.δ (1 / 2) (A.tgtMap w η) e y l) ≤ _
  calc ∑ l : G.UnitFrame (I := I),
          endSobolevNorm (CylinderRegion.positive 1) k'
            (fun y => tgtWeighted A.dummyData g.D.δ (1 / 2) (A.tgtMap w η) e y l)
      ≤ ∑ _l : G.UnitFrame (I := I), Real.sqrt K * ‖η‖ := Finset.sum_le_sum fun l _ => hcomp l
    _ = (Fintype.card (G.UnitFrame (I := I)) : ℝ) * Real.sqrt K * ‖η‖ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
    _ ≤ ((Fintype.card (G.UnitFrame (I := I)) : ℝ) * Real.sqrt K + 1) * ‖η‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg η)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.TgtNorm.Upper
