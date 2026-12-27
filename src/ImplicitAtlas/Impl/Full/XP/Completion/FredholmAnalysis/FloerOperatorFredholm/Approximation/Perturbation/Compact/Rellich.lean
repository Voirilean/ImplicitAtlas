import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Compact.Setup
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.ZeroOrder.Glue.Abstract

/-!
Pardon, arXiv:1309.2370v6, B.5: the subsequences used in the assembly.  A sequence bounded in
`W^{k,2}` on finitely many discs, or with bounded weighted tail jets on the windows of an end,
has a subsequence which is Cauchy in `W^{k-1,2}` on the smaller discs, respectively on every
window.
-/

noncomputable section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Compact

open MeasureTheory Set Filter Metric Matrix ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
  (WeightedL2 isOpen_endStrip)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube
  (box isOpen_box box_relCompact pt add_pt_zero add_pt_one)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.ZeroOrder.Glue
  (LocalSource exists_cauchy_subseq exists_diagonal)
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
  (HasSmoothChartInverse hasSmoothChartInverse_id)
open scoped ContDiff Topology ENNReal

theorem tendsto_of_pairs {u : ℕ → ℕ → ℝ} (h0 : ∀ i i', 0 ≤ u i i')
    (h : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ i i', N ≤ i → N ≤ i' → u i i' < ε) :
    Tendsto (fun p : ℕ × ℕ => u p.1 p.2) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  refine ⟨(N, N), fun p hp => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (h0 _ _)]
  exact hN _ _ hp.1 hp.2

theorem tendsto_pairs_comp {u : ℕ → ℕ → ℝ}
    (h : Tendsto (fun p : ℕ × ℕ => u p.1 p.2) atTop (𝓝 0)) {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    Tendsto (fun p : ℕ × ℕ => u (ψ p.1) (ψ p.2)) atTop (𝓝 0) := by
  have h' : Tendsto (Prod.map ψ ψ) (atTop : Filter (ℕ × ℕ)) atTop := by
    rw [← prod_atTop_atTop_eq]
    exact hψ.tendsto_atTop.prod_map hψ.tendsto_atTop
  exact h.comp h'

theorem normVec_nonneg {ι : Type} [Fintype ι] (U : Set PlaneCoord) (k : ℕ)
    (f : PlaneCoord → ι → ℝ) : 0 ≤ chartSobolevNormVec U k 2 f :=
  Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg

theorem abs_coord_le (v : PlaneCoord) (i : Fin 2) : |v i| ≤ ‖v‖ := by
  have h := Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i)
  rw [EuclideanSpace.norm_eq]
  refine Real.le_sqrt_of_sq_le ?_
  simpa only [Real.norm_eq_abs] using h

/-- Rellich on finitely many sets on which the sequences themselves are bounded. -/
theorem region_rellich {τ : Type} [Finite τ] {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (hk : 1 ≤ k) (T U : τ → Set PlaneCoord) (hT : ∀ t, IsOpen (T t))
    (hTc : ∀ t, IsCompact (closure (T t))) (hU : ∀ t, IsOpen (U t))
    (hTU : ∀ t, closure (T t) ⊆ U t) (g : τ → ℕ → PlaneCoord → ι → ℝ) (C : ℝ)
    (hg : ∀ t l, IsChartSobolevVec (U t) k 2 (g t l))
    (hC : ∀ t l, chartSobolevNormVec (U t) k 2 (g t l) ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ t,
      Tendsto (fun p : ℕ × ℕ => chartSobolevNormVec (T t) (k - 1) 2 (g t (φ p.1) - g t (φ p.2)))
        atTop (𝓝 0) := by
  have hloc : ∀ t, ∀ z ∈ closure (T t), LocalSource k (T t) (g t) z := by
    intro t z hz
    refine ⟨U t, g t, C, U t, id, fun _ => 1, hU t, hg t, hC t, hU t, hTU t hz,
      fun _ => contDiffOn_id, hasSmoothChartInverse_id _ (hU t), fun _ hy => hy,
      fun _ => contDiffOn_const, fun n => Eventually.of_forall fun y => ?_⟩
    simp
  obtain ⟨φ, hφ, h⟩ := exists_cauchy_subseq hk T hT hTc g hloc
  exact ⟨φ, hφ, fun t => tendsto_of_pairs
    (u := fun i i' => chartSobolevNormVec (T t) (k - 1) 2 (g t (φ i) - g t (φ i')))
    (fun _ _ => normVec_nonneg _ _ _) (h t)⟩

/-- Rellich on one window of an end. -/
theorem window_rellich {n k : ℕ} (hk : 1 ≤ k) {δ M c : ℝ} (hδ : 0 ≤ δ) (hM : 0 ≤ M)
    (hc : M + 1 / 4 ≤ c) (χ : ℕ → PlaneCoord → Fin n → ℝ) (hper : ∀ l, IsPeriodicAE (χ l))
    (F : ℕ → Fin n → ℕ × ℕ → PlaneCoord → ℝ)
    (hF : ∀ l i, ∀ ab ∈ chartMultiIndices k,
      chartWeakDerivMulti (endStrip M) ab (fun y => χ l y i) (F l i ab) ∧
        WeightedL2 δ M (F l i ab))
    (B : ℝ≥0∞) (hB : B ≠ ⊤) (hFB : ∀ l, floerTailJetPow k δ M (F l) ≤ B) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun p : ℕ × ℕ => chartSobolevNormVec winU (k - 1) 2
        ((fun y => χ (φ p.1) (y + pt 0 c)) - (fun y => χ (φ p.2) (y + pt 0 c))))
        atTop (𝓝 0) := by
  have hTc : IsCompact (closure winU) :=
    (show IsChartRelCompact winU (box (-2) 3 (-1) 4) from
      box_relCompact (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  have hcl : ∀ z ∈ closure winU, z 0 ∈ Icc (-1 : ℝ) 2 ∧ z 1 ∈ Icc (0 : ℝ) 3 := by
    have h0 : Continuous fun y : PlaneCoord => y 0 :=
      (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
    have h1 : Continuous fun y : PlaneCoord => y 1 :=
      (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
    intro z hz
    refine closure_minimal (s := winU)
      (t := {z : PlaneCoord | z 0 ∈ Icc (-1 : ℝ) 2 ∧ z 1 ∈ Icc (0 : ℝ) 3}) ?_
      ((isClosed_Icc.preimage h0).inter (isClosed_Icc.preimage h1)) hz
    intro y hy
    exact ⟨Ioo_subset_Icc_self hy.1, Ioo_subset_Icc_self hy.2⟩
  have hloc : ∀ t : Unit, ∀ z ∈ closure winU,
      LocalSource k winU (fun l y => χ l (y + pt 0 c)) z := by
    intro _ z hz
    obtain ⟨hz0, hz1⟩ := hcl z hz
    obtain ⟨q, hq, hqz⟩ : ∃ q : ℝ, (q = -(1 / 8) ∨ q = 1 / 8) ∧
        (z 1 - q ∈ Icc (1 / 8 : ℝ) (23 / 8)) := by
      by_cases h : z 1 ≤ 3 / 2
      · exact ⟨-(1 / 8), Or.inl rfl, by constructor <;> [linarith [hz1.1]; linarith]⟩
      · exact ⟨1 / 8, Or.inr rfl, by constructor <;> [linarith [not_le.1 h]; linarith [hz1.2]]⟩
    obtain ⟨p, hp, hpz⟩ : ∃ p : ℝ, (p = -1 ∨ p = 0 ∨ p = 1) ∧ (z 0 - p ∈ Icc (0 : ℝ) 1) := by
      by_cases h : z 0 ≤ 0
      · exact ⟨-1, Or.inl rfl, by constructor <;> [linarith [hz0.1]; linarith]⟩
      by_cases h' : 1 ≤ z 0
      · exact ⟨1, Or.inr (Or.inr rfl), by constructor <;> [linarith; linarith [hz0.2]]⟩
      · exact ⟨0, Or.inr (Or.inl rfl), by
          constructor <;> [linarith [not_le.1 h]; linarith [not_le.1 h']]⟩
    have hcq : M ≤ c + q := by rcases hq with h | h <;> subst h <;> linarith
    have hsub0 : ∀ y : PlaneCoord, (y - pt p q) 0 = y 0 - p := fun y => by
      have h := add_pt_zero (y - pt p q) p q
      rw [sub_add_cancel] at h
      linarith
    have hsub1 : ∀ y : PlaneCoord, (y - pt p q) 1 = y 1 - q := fun y => by
      have h := add_pt_one (y - pt p q) p q
      rw [sub_add_cancel] at h
      linarith
    have hw : ∀ l i, IsChartSobolev winU k 2 (fun y => χ l (y + pt 0 (c + q)) i) ∧
        chartSobolevENorm winU k 2 (fun y => χ l (y + pt 0 (c + q)) i) ≤
          ENNReal.ofReal (Real.exp (-(δ * (c + q))) * Real.sqrt (3 * B.toReal)) :=
      fun l i => window_enorm hδ hcq (hF l) hB (hFB l) i
    have hbound : ∀ l i, chartSobolevNorm winU k 2 (fun y => χ l (y + pt 0 (c + q)) i) ≤
        Real.sqrt (3 * B.toReal) := by
      intro l i
      have h1 : Real.exp (-(δ * (c + q))) ≤ 1 := by
        rw [Real.exp_le_one_iff, neg_nonpos]
        exact mul_nonneg hδ (hM.trans hcq)
      have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hw l i).2
      rw [ENNReal.toReal_ofReal (mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _))] at h2
      exact h2.trans (mul_le_of_le_one_left (Real.sqrt_nonneg _) h1)
    have hmaps : MapsTo (fun y => y - pt p q) (ball z (1 / 16)) winU := by
      intro y hy
      rw [mem_ball, dist_eq_norm] at hy
      have h0 := (abs_coord_le (y - z) 0).trans_lt hy
      have h1 := (abs_coord_le (y - z) 1).trans_lt hy
      rw [PiLp.sub_apply, abs_lt] at h0 h1
      refine ⟨?_, ?_⟩
      · show (y - pt p q) 0 ∈ Ioo (-1 : ℝ) 2
        rw [hsub0]
        exact ⟨by linarith [hpz.1, h0.1], by linarith [hpz.2, h0.2]⟩
      · show (y - pt p q) 1 ∈ Ioo (0 : ℝ) 3
        rw [hsub1]
        exact ⟨by linarith [hqz.1, h1.1], by linarith [hqz.2, h1.2]⟩
    have hinv : HasSmoothChartInverse (ball z (1 / 16)) (fun y => y - pt p q) := by
      refine ⟨?_, fun w => w + pt p q, fun r => (contDiff_id.add contDiff_const).contDiffOn,
        fun y _ => sub_add_cancel _ _⟩
      have e : (fun y : PlaneCoord => y - pt p q) '' ball z (1 / 16) =
          (fun w => w + pt p q) ⁻¹' ball z (1 / 16) := by
        ext w
        constructor
        · rintro ⟨y, hy, rfl⟩
          show y - pt p q + pt p q ∈ ball z (1 / 16)
          rwa [sub_add_cancel]
        · intro hw
          exact ⟨_, hw, add_sub_cancel_right _ _⟩
      rw [e]
      exact isOpen_ball.preimage (continuous_id.add continuous_const)
    have hperz : ∀ l, ∀ᵐ w : PlaneCoord, χ l (w - p • planeDir 0) = χ l w := by
      intro l
      rcases hp with h | h | h <;> subst h
      · filter_upwards [hper l] with w hw
        rw [neg_one_smul, sub_neg_eq_add]
        exact hw
      · filter_upwards with w
        rw [zero_smul, sub_zero]
      · have h := (measurePreserving_sub_right volume
          (planeDir 0)).quasiMeasurePreserving.ae (hper l)
        filter_upwards [h] with w hw
        rw [sub_add_cancel] at hw
        rw [one_smul]
        exact hw.symm
    have hae : ∀ l, ∀ᵐ y : PlaneCoord,
        χ l (y + pt 0 c) = χ l (y - pt p q + pt 0 (c + q)) := by
      intro l
      have h := (measurePreserving_add_right volume (pt 0 c)).quasiMeasurePreserving.ae
        (hperz l)
      filter_upwards [h] with y hy
      have e00 : (planeDir 0 : PlaneCoord) 0 = 1 := by simp [planeDir]
      have e01 : (planeDir 0 : PlaneCoord) 1 = 0 := by simp [planeDir]
      have e : y - pt p q + pt 0 (c + q) = y + pt 0 c - p • planeDir 0 := by
        ext i
        fin_cases i
        · show (y - pt p q + pt 0 (c + q)) 0 = (y + pt 0 c - p • planeDir 0 : PlaneCoord) 0
          rw [add_pt_zero, hsub0, PiLp.sub_apply, PiLp.smul_apply, add_pt_zero, e00,
            smul_eq_mul, mul_one, add_zero, add_zero]
        · show (y - pt p q + pt 0 (c + q)) 1 = (y + pt 0 c - p • planeDir 0 : PlaneCoord) 1
          rw [add_pt_one, hsub1, PiLp.sub_apply, PiLp.smul_apply, add_pt_one, e01, smul_zero,
            sub_zero]
          ring
      rw [e, hy]
    refine ⟨winU, fun l y => χ l (y + pt 0 (c + q)), (n : ℝ) * Real.sqrt (3 * B.toReal),
      ball z (1 / 16), fun y => y - pt p q, fun _ => 1, isOpen_winU, fun l i => (hw l i).1,
      fun l => ?_, isOpen_ball, mem_ball_self (by norm_num),
      fun r => (contDiff_id.sub contDiff_const).contDiffOn, hinv, hmaps,
      fun _ => contDiffOn_const, fun l => ?_⟩
    · refine (Finset.sum_le_sum fun i _ => hbound l i).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    · filter_upwards [ae_restrict_of_ae (hae l)] with y hy
      rw [Matrix.one_mulVec]
      exact hy
  obtain ⟨φ, hφ, h⟩ := exists_cauchy_subseq hk (fun _ : Unit => winU) (fun _ => isOpen_winU)
    (fun _ => hTc) (fun _ l y => χ l (y + pt 0 c)) hloc
  exact ⟨φ, hφ, tendsto_of_pairs
    (u := fun i i' => chartSobolevNormVec winU (k - 1) 2
      ((fun y => χ (φ i) (y + pt 0 c)) - (fun y => χ (φ i') (y + pt 0 c))))
    (fun _ _ => normVec_nonneg _ _ _) (h ())⟩

/-- One subsequence for all the windows of an end. -/
theorem windows_rellich {n k : ℕ} (hk : 1 ≤ k) {δ M : ℝ} (hδ : 0 ≤ δ) (hM : 0 ≤ M)
    (χ : ℕ → PlaneCoord → Fin n → ℝ) (hper : ∀ l, IsPeriodicAE (χ l))
    (F : ℕ → Fin n → ℕ × ℕ → PlaneCoord → ℝ)
    (hF : ∀ l i, ∀ ab ∈ chartMultiIndices k,
      chartWeakDerivMulti (endStrip M) ab (fun y => χ l y i) (F l i ab) ∧
        WeightedL2 δ M (F l i ab))
    (B : ℝ≥0∞) (hB : B ≠ ⊤) (hFB : ∀ l, floerTailJetPow k δ M (F l) ≤ B) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ j : ℕ,
      Tendsto (fun p : ℕ × ℕ => chartSobolevNormVec winU (k - 1) 2
        ((fun y => χ (φ p.1) (y + pt 0 (M + 1 / 4 + j))) -
          (fun y => χ (φ p.2) (y + pt 0 (M + 1 / 4 + j))))) atTop (𝓝 0) := by
  refine exists_diagonal (fun j ns => Tendsto (fun p : ℕ × ℕ => chartSobolevNormVec winU (k - 1) 2
    ((fun y => χ (ns p.1) (y + pt 0 (M + 1 / 4 + j))) -
      (fun y => χ (ns p.2) (y + pt 0 (M + 1 / 4 + j))))) atTop (𝓝 0)) (fun j ns _ => ?_)
    (fun j ns d θ N h hθ => ?_)
  · have hc : M + 1 / 4 ≤ M + 1 / 4 + (j : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg _)
    exact window_rellich hk hδ hM hc (fun l => χ (ns l)) (fun l => hper _) (fun l => F (ns l))
      (fun l => hF _) B hB (fun l => hFB _)
  · have hθt : Tendsto θ atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_ tendsto_id
      exact eventually_atTop.2 ⟨N, fun l hl => (hθ l hl).1⟩
    have h' : Tendsto (Prod.map θ θ) (atTop : Filter (ℕ × ℕ)) atTop := by
      rw [← prod_atTop_atTop_eq]
      exact hθt.prod_map hθt
    refine (h.comp h').congr' ?_
    refine eventually_atTop.2 ⟨(N, N), fun p hp => ?_⟩
    simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd]
    rw [(hθ _ hp.1).2, (hθ _ hp.2).2]

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Compact
