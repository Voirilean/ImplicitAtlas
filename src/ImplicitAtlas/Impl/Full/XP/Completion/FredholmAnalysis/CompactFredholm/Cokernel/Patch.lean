import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Cokernel.Local
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Cokernel.Glue

/-!
# Solving `∇^{0,1}` in one patch

A patch is a small disc inside a core on which the frame `P = ½(1 - J J(c))` is invertible.  For a
datum on the core the frame and the Cauchy kernel give an approximate solution supported in the
disc; the error is a term of order zero in the solution of the constant coefficient equation.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Cokernel

open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
open ImplicitAtlas.Full.EL.Impl.SobolevChartBanach
open ImplicitAtlas.Full.EL.Impl.SobolevSectionsBanach.Algebra
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Regularity
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.SemiFredholm
  (norm_zero_le)
open MeasureTheory Set Metric Filter Matrix
open scoped ENNReal Topology Classical

variable {Surf A ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
  (B : CompactNormalizedBundle Surf A ι)

/-- The frame `½(1 - J(y) J(c))`, which intertwines `J(c)` with `J(y)`. -/
def frameP (a : A) (c y : PlaneCoord) : Matrix ι ι ℝ :=
  (1 / 2 : ℝ) • (1 - B.J.J a y * B.J.J a c)

theorem frameP_J (a : A) {c y : PlaneCoord} (hc : c ∈ (B.S.chart a).target)
    (hy : y ∈ (B.S.chart a).target) :
    B.J.J a y * frameP B a c y = frameP B a c y * B.J.J a c := by
  have h1 := B.J.sq a y hy
  have h2 := B.J.sq a c hc
  unfold frameP
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
    Matrix.one_mul, ← Matrix.mul_assoc, h1, Matrix.mul_assoc, h2, Matrix.neg_mul,
    Matrix.one_mul, Matrix.mul_neg, Matrix.mul_one, sub_neg_eq_add, sub_neg_eq_add, add_comm]

theorem frameP_self (a : A) {c : PlaneCoord} (hc : c ∈ (B.S.chart a).target) :
    frameP B a c c = 1 := by
  unfold frameP
  rw [B.J.sq a c hc, sub_neg_eq_add, ← two_smul ℝ (1 : Matrix ι ι ℝ), smul_smul]
  norm_num

theorem smooth_J (a : A) (m : ℕ) (i j : ι) :
    ContDiffOn ℝ m (fun y => B.J.J a y i j) (B.S.chart a).target :=
  contDiffOn_pi.1 (contDiffOn_pi.1 (B.J.smooth m a) i) j

theorem smooth_frameP (a : A) (c : PlaneCoord) (m : ℕ) (i j : ι) :
    ContDiffOn ℝ m (fun y => frameP B a c y i j) (B.S.chart a).target := by
  have e : (fun y => frameP B a c y i j) =
      fun y => (1 / 2 : ℝ) * ((1 : Matrix ι ι ℝ) i j - ∑ l, B.J.J a y i l * B.J.J a c l j) := rfl
  rw [e]
  exact contDiffOn_const.mul (contDiffOn_const.sub
    (ContDiffOn.sum fun l _ => (smooth_J B a m i l).mul contDiffOn_const))

theorem smooth_det {U : Set PlaneCoord} {m : ℕ} (M : PlaneCoord → Matrix ι ι ℝ)
    (h : ∀ i j, ContDiffOn ℝ m (fun y => M y i j) U) :
    ContDiffOn ℝ m (fun y => (M y).det) U := by
  simp only [Matrix.det_apply']
  exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun i _ => h _ _)

theorem smooth_inv {U : Set PlaneCoord} {m : ℕ} (M : PlaneCoord → Matrix ι ι ℝ)
    (h : ∀ i j, ContDiffOn ℝ m (fun y => M y i j) U) (hd : ∀ y ∈ U, (M y).det ≠ 0) (i j : ι) :
    ContDiffOn ℝ m (fun y => (M y)⁻¹ i j) U := by
  have e : (fun y => (M y)⁻¹ i j) =
      fun y => ((M y).det)⁻¹ * ((M y).updateRow j (Pi.single i 1)).det := by
    funext y
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, Matrix.adjugate_apply,
      smul_eq_mul]
  rw [e]
  refine ((smooth_det M h).inv hd).mul (smooth_det _ fun a b => ?_)
  by_cases hab : a = j
  · have e2 : (fun y => ((M y).updateRow j (Pi.single i 1)) a b) =
        fun _ => (Pi.single i 1 : ι → ℝ) b := by
      funext y
      rw [hab, Matrix.updateRow_self]
    rw [e2]
    exact contDiffOn_const
  · have e2 : (fun y => ((M y).updateRow j (Pi.single i 1)) a b) = fun y => M y a b := by
      funext y
      rw [Matrix.updateRow_ne hab]
    rw [e2]
    exact h a b

/-- Around every point of a core there is a patch. -/
theorem exists_patch (a : A) {c : PlaneCoord} (hc : c ∈ B.S.core a) :
    ∃ r : ℝ, 0 < r ∧ closedBall c (4 * r) ⊆ B.S.core a ∧
      ∀ y ∈ ball c (4 * r), (frameP B a c y).det ≠ 0 := by
  have hct := extCore_sub B a hc
  have hcont : ContinuousAt (fun y => (frameP B a c y).det) c :=
    ((smooth_det (m := 0) _ fun i j => smooth_frameP B a c 0 i j).continuousOn).continuousAt
      ((B.S.isOpen_target a).mem_nhds hct)
  have hne : ∀ᶠ y in 𝓝 c, (frameP B a c y).det ≠ 0 := by
    refine hcont.eventually_ne ?_
    rw [frameP_self B a hct, Matrix.det_one]
    exact one_ne_zero
  obtain ⟨ε, hε, h⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (inter_mem hne ((B.S.isOpen_core a).mem_nhds hc))
  refine ⟨ε / 4, by positivity, ?_, fun y hy => ?_⟩
  · rw [mul_div_cancel₀ ε (by norm_num : (4 : ℝ) ≠ 0)]
    exact fun y hy => (h hy).2
  · rw [mul_div_cancel₀ ε (by norm_num : (4 : ℝ) ≠ 0)] at hy
    exact (h (ball_subset_closedBall hy)).1

/-- The datum read in the frame, on the disc of radius `3r`. -/
def gfun (a : A) (c : PlaneCoord) (r : ℝ) (s : PlaneCoord → ι → ℝ) : PlaneCoord → ι → ℝ :=
  fun y => if y ∈ ball c (3 * r) then (frameP B a c y)⁻¹ *ᵥ s y else 0

theorem gfun_add (a : A) (c : PlaneCoord) (r : ℝ) (s s' : PlaneCoord → ι → ℝ) (y : PlaneCoord) :
    gfun B a c r (s + s') y = gfun B a c r s y + gfun B a c r s' y := by
  unfold gfun
  split_ifs
  · exact Matrix.mulVec_add _ _ _
  · rw [add_zero]

theorem gfun_smul (a : A) (c : PlaneCoord) (r t : ℝ) (s : PlaneCoord → ι → ℝ) (y : PlaneCoord) :
    gfun B a c r (t • s) y = t • gfun B a c r s y := by
  unfold gfun
  split_ifs
  · exact Matrix.mulVec_smul _ t _
  · exact (smul_zero t).symm

/-- The constant coefficient equation solved for the datum, with its classical representative. -/
theorem patch_solve (a : A) (c : PlaneCoord) (r : ℝ) (hr : 0 < r)
    (hsub : closedBall c (4 * r) ⊆ B.S.core a)
    (hdet : ∀ y ∈ ball c (4 * r), (frameP B a c y).det ≠ 0) (k : ℕ) (hk : 6 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : PlaneCoord → ι → ℝ, IsChartSobolevVec (B.S.core a) (k - 1) 2 s →
      (∀ i, Integrable fun y => gfun B a c r s y i) ∧
      ∃ vh : PlaneCoord → ι → ℝ, ContDiffOn ℝ 1 vh (ball c (5 * r / 2)) ∧
        IsChartSobolevVec (ball c (5 * r / 2)) k 2 vh ∧
        chartSobolevNormVec (ball c (5 * r / 2)) k 2 vh ≤
          C * chartSobolevNormVec (B.S.core a) (k - 1) 2 s ∧
        solve (B.J.J a c) (gfun B a c r s) =ᵐ[volume.restrict (ball c (5 * r / 2))] vh ∧
        ∀ᵐ y ∂volume.restrict (ball c (5 * r / 2)), (1 / 2 : ℝ) •
          (fderiv ℝ vh y (planeDir 0) + B.J.J a c *ᵥ fderiv ℝ vh y (planeDir 1)) =
            gfun B a c r s y := by
  have hp := sobolev_two
  have hcb : c ∈ closedBall c (4 * r) := mem_closedBall_self (by positivity)
  have hct : c ∈ (B.S.chart a).target := extCore_sub B a (hsub hcb)
  have hJ := B.J.sq a c hct
  have hU4 : ball c (4 * r) ⊆ B.S.core a := ball_subset_closedBall.trans hsub
  have h34 : ball c (3 * r) ⊆ ball c (4 * r) := ball_subset_ball (by linarith)
  have h23 : ball c (5 * r / 2) ⊆ ball c (3 * r) := ball_subset_ball (by linarith)
  have hW : ball c (3 * r) ⊆ B.S.core a := h34.trans hU4
  have hM : ∀ m : ℕ, ContDiffOn ℝ m (fun z i i' => (frameP B a c z)⁻¹ i i') (ball c (4 * r)) :=
    fun m => contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun j =>
      smooth_inv _ (fun i j => (smooth_frameP B a c m i j).mono
        (hU4.trans (extCore_sub B a))) hdet i j
  obtain ⟨C3, hC3, h3⟩ := chartCalculus.2.2.1 ι (ball c (4 * r)) isOpen_ball _ hM (k - 1) 2 hp
    (ball c (3 * r)) isOpen_ball (relCompact_ball c (by linarith))
  obtain ⟨C4, hC4, h4⟩ := solT_bound 0 c (3 * r) (3 * r)
  obtain ⟨C5, hC5, h5⟩ := solT_bound 1 c (3 * r) (3 * r)
  obtain ⟨Ce, hCe, hest⟩ :=
    ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.localEllipticAnalysis.2.1
      (model (B.J.J a c)) (ball c (4 * r)) isOpen_ball (model_smoothElliptic _ hJ _) k (by omega)
      (ball c (5 * r / 2)) (ball c (3 * r)) isOpen_ball isOpen_ball
      (relCompact_ball c (by linarith)) (relCompact_ball c (by linarith))
  set Cv : ℝ := ∑ i : ι, Real.pi⁻¹ * (C4.toReal + ∑ j, |B.J.J a c i j| * C5.toReal) with hCv
  have hCv0 : 0 ≤ Cv := Finset.sum_nonneg fun i _ => mul_nonneg (by positivity)
    (add_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun j _ =>
      mul_nonneg (abs_nonneg _) ENNReal.toReal_nonneg))
  set C : ℝ := Ce * ((Fintype.card ι : ℝ) * (Cv * C3) + C3) with hCdef
  have hC0 : 0 < C := mul_pos hCe (add_pos_of_nonneg_of_pos
    (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hCv0 hC3.le)) hC3)
  refine ⟨C, hC0, fun s hs => ?_⟩
  set g := gfun B a c r s with hg
  set N := chartSobolevNormVec (B.S.core a) (k - 1) 2 s with hN
  have hN0 : 0 ≤ N := chartSobolevNormVec_nonneg _ _ _
  have hsW : IsChartSobolevVec (ball c (3 * r)) (k - 1) 2 s :=
    isChartSobolevVec_restrict (B.S.core a) _ isOpen_ball hW (k - 1) 2 hs
  obtain ⟨hMs, hMsn⟩ := h3 s hsW
  have hgM : ∀ i, (fun y => ((frameP B a c y)⁻¹ *ᵥ s y) i)
      =ᵐ[volume.restrict (ball c (3 * r))] fun y => g y i := fun i => by
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    simp only [hg, gfun, if_pos hy]
  have hgs : IsChartSobolevVec (ball c (3 * r)) (k - 1) 2 g := fun i =>
    isChartSobolev_congr (hgM i) (hMs i)
  have hgn : chartSobolevNormVec (ball c (3 * r)) (k - 1) 2 g ≤ C3 * N := by
    have e : chartSobolevNormVec (ball c (3 * r)) (k - 1) 2 g =
        chartSobolevNormVec (ball c (3 * r)) (k - 1) 2
          (fun y => (frameP B a c y)⁻¹ *ᵥ s y) :=
      Finset.sum_congr rfl fun i _ => (chartSobolevNorm_congr_ae (hgM i)).symm
    rw [e]
    exact hMsn.trans (mul_le_mul_of_nonneg_left
      (chartSobolevNormVec_restrict (B.S.core a) _ isOpen_ball hW (k - 1) 2 hs) hC3.le)
  have hg0 : ∀ z ∉ ball c (3 * r), g z = 0 := fun z hz => by simp only [hg, gfun, if_neg hz]
  haveI : IsFiniteMeasure (volume.restrict (ball c (3 * r))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  haveI : IsFiniteMeasure (volume.restrict (closedBall c (3 * r))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  have hgL : ∀ i, Memℒp (fun y => g y i) 2 (volume.restrict (ball c (3 * r))) ∧
      (eLpNorm (fun y => g y i) 2 (volume.restrict (ball c (3 * r)))).toReal ≤
        chartSobolevNorm (ball c (3 * r)) (k - 1) 2 (fun y => g y i) := by
    intro i
    obtain ⟨G, hG⟩ := hgs i
    have h00 : (0, 0) ∈ chartMultiIndices (k - 1) := by simp [chartMultiIndices]
    have hae : (fun y => g y i) =ᵐ[volume.restrict (ball c (3 * r))] G (0, 0) := (hG _ h00).1
    refine ⟨(hG _ h00).2.ae_eq hae.symm, ?_⟩
    rw [eLpNorm_congr_ae hae, norm_eq_jet isOpen_ball hG]
    exact (jetNormBounds _ isOpen_ball (k - 1) 2 hp G fun ab hab => (hG ab hab).2).1 _ h00
  have hgi : ∀ i, Integrable fun y => g y i := fun i => by
    have h : IntegrableOn (fun y => g y i) (ball c (3 * r)) volume :=
      (hgL i).1.integrable one_le_two
    exact h.integrable_of_forall_not_mem_eq_zero fun x hx => by rw [hg0 x hx]; rfl
  have hge : ∀ i, eLpNorm (fun y => g y i) 2 volume =
      eLpNorm (fun y => g y i) 2 (volume.restrict (ball c (3 * r))) := fun i => by
    have e : (fun y => g y i) = (ball c (3 * r)).indicator (fun y => g y i) := by
      funext y
      by_cases hy : y ∈ ball c (3 * r)
      · rw [indicator_of_mem hy]
      · rw [indicator_of_not_mem hy, hg0 y hy]; rfl
    conv_lhs => rw [e]
    exact eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball
  have hgtop : ∀ i, eLpNorm (fun y => g y i) 2 volume ≠ ⊤ := fun i => by
    rw [hge]; exact (hgL i).1.eLpNorm_ne_top
  set Rg : ℝ := ∑ j, (eLpNorm (fun y => g y j) 2 volume).toReal with hRg
  have hRg0 : 0 ≤ Rg := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hRgN : Rg ≤ C3 * N := by
    refine le_trans (Finset.sum_le_sum fun j _ => ?_) hgn
    rw [hge]
    exact (hgL j).2
  have hgj : ∀ j, (eLpNorm (fun y => g y j) 2 volume).toReal ≤ Rg := fun j =>
    Finset.single_le_sum (f := fun j => (eLpNorm (fun y => g y j) 2 volume).toReal)
      (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ j)
  have hg0' : ∀ j, ∀ z ∉ closedBall c (3 * r), g z j = 0 := fun j z hz => by
    rw [hg0 z fun h => hz (ball_subset_closedBall h)]; rfl
  set v := solve (B.J.J a c) g with hv
  set μ := volume.restrict (closedBall c (3 * r)) with hμ
  have hT : ∀ (C' : ℝ≥0∞), C' ≠ ⊤ → ∀ (t : Fin 2) (j : ι),
      (AEStronglyMeasurable (solT t fun y => g y j) μ ∧
        eLpNorm (solT t fun y => g y j) 2 μ ≤ C' * eLpNorm (fun y => g y j) 2 volume) →
      Memℒp (solT t fun y => g y j) 2 μ ∧
        (eLpNorm (solT t fun y => g y j) 2 μ).toReal ≤ C'.toReal * Rg := by
    intro C' hC' t j h
    have htop : C' * eLpNorm (fun y => g y j) 2 volume < ⊤ :=
      ENNReal.mul_lt_top hC'.lt_top (hgtop j).lt_top
    refine ⟨⟨h.1, h.2.trans_lt htop⟩, ?_⟩
    refine (ENNReal.toReal_mono htop.ne h.2).trans ?_
    rw [ENNReal.toReal_mul]
    exact mul_le_mul_of_nonneg_left (hgj j) ENNReal.toReal_nonneg
  have h40 := fun j => hT C4 hC4 0 j (h4 _ (hg0' j) (hgi j).aestronglyMeasurable)
  have h51 := fun j => hT C5 hC5 1 j (h5 _ (hg0' j) (hgi j).aestronglyMeasurable)
  have hvL : ∀ i, Memℒp (fun y => v y i) 2 μ ∧ (eLpNorm (fun y => v y i) 2 μ).toReal ≤ Cv * Rg := by
    intro i
    set F0 : Lp ℝ 2 μ := (h40 i).1.toLp _ with hF0
    set F1 : ι → Lp ℝ 2 μ := fun j => (h51 j).1.toLp _ with hF1
    set F : Lp ℝ 2 μ := Real.pi⁻¹ • (F0 - ∑ j, B.J.J a c i j • F1 j) with hF
    have hcoe : (F : PlaneCoord → ℝ) =ᵐ[μ] fun y => v y i := by
      have h1 : ((∑ j, B.J.J a c i j • F1 j : Lp ℝ 2 μ) : PlaneCoord → ℝ) =ᵐ[μ]
          fun y => ∑ j, B.J.J a c i j * solT 1 (fun z => g z j) y := by
        have : ∀ t : Finset ι, ((∑ j ∈ t, B.J.J a c i j • F1 j : Lp ℝ 2 μ) : PlaneCoord → ℝ)
            =ᵐ[μ] fun y => ∑ j ∈ t, B.J.J a c i j * solT 1 (fun z => g z j) y := by
          intro t
          induction t using Finset.induction_on with
          | empty =>
              simp only [Finset.sum_empty]
              exact Lp.coeFn_zero ℝ 2 μ
          | @insert b t hb ih =>
              simp only [Finset.sum_insert hb]
              refine (Lp.coeFn_add _ _).trans ?_
              filter_upwards [Lp.coeFn_smul (B.J.J a c i b) (F1 b), (h51 b).1.coeFn_toLp, ih]
                with y e1 e2 e3
              rw [Pi.add_apply, e1, Pi.smul_apply, e2, e3, smul_eq_mul]
        exact this Finset.univ
      filter_upwards [Lp.coeFn_smul Real.pi⁻¹ (F0 - ∑ j, B.J.J a c i j • F1 j),
        Lp.coeFn_sub F0 (∑ j, B.J.J a c i j • F1 j), (h40 i).1.coeFn_toLp, h1] with y e1 e2 e3 e4
      rw [hF, e1, Pi.smul_apply, e2, Pi.sub_apply, e3, e4, smul_eq_mul]
      rfl
    refine ⟨(Lp.memℒp F).ae_eq hcoe, ?_⟩
    have hn : (eLpNorm (fun y => v y i) 2 μ).toReal = ‖F‖ := by
      rw [Lp.norm_def, eLpNorm_congr_ae hcoe]
    rw [hn, hF, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 Real.pi_pos.le)]
    have hbound : ‖F0 - ∑ j, B.J.J a c i j • F1 j‖ ≤
        C4.toReal * Rg + ∑ j, |B.J.J a c i j| * (C5.toReal * Rg) := by
      refine (norm_sub_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans
        (Finset.sum_le_sum fun j _ => ?_)))
      · rw [hF0, Lp.norm_toLp]
        exact (h40 i).2
      · rw [norm_smul, Real.norm_eq_abs, hF1]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [Lp.norm_toLp]
        exact (h51 j).2
    refine (mul_le_mul_of_nonneg_left hbound (inv_nonneg.2 Real.pi_pos.le)).trans ?_
    have e : Real.pi⁻¹ * (C4.toReal * Rg + ∑ j, |B.J.J a c i j| * (C5.toReal * Rg)) =
        (Real.pi⁻¹ * (C4.toReal + ∑ j, |B.J.J a c i j| * C5.toReal)) * Rg := by
      have es : (∑ j, |B.J.J a c i j| * (C5.toReal * Rg)) =
          (∑ j, |B.J.J a c i j| * C5.toReal) * Rg := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm
      rw [es, ← add_mul, ← mul_assoc]
    rw [e]
    refine mul_le_mul_of_nonneg_right ?_ hRg0
    rw [hCv]
    exact Finset.single_le_sum
      (f := fun i => Real.pi⁻¹ * (C4.toReal + ∑ j, |B.J.J a c i j| * C5.toReal))
      (fun i _ => mul_nonneg (by positivity) (add_nonneg ENNReal.toReal_nonneg
        (Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) ENNReal.toReal_nonneg)))
      (Finset.mem_univ i)
  have hle : volume.restrict (ball c (3 * r)) ≤ μ :=
    Measure.restrict_mono ball_subset_closedBall le_rfl
  have hv0 : IsChartSobolevVec (ball c (3 * r)) 0 2 v := by
    intro i
    refine ⟨fun _ y => v y i, fun ab hab => ?_⟩
    have h0 : ab = (0, 0) := by
      have h : chartMultiIndices 0 = {(0, 0)} := by decide
      rw [h] at hab
      exact Finset.mem_singleton.1 hab
    subst h0
    exact ⟨EventuallyEq.refl _ _, (hvL i).1.mono_measure hle⟩
  have hv0n : chartSobolevNormVec (ball c (3 * r)) 0 2 v ≤
      (Fintype.card ι : ℝ) * (Cv * (C3 * N)) := by
    have h : ∀ i, chartSobolevNorm (ball c (3 * r)) 0 2 (fun y => v y i) ≤ Cv * (C3 * N) := by
      intro i
      refine (norm_zero_le isOpen_ball (hv0 i)).trans ?_
      refine le_trans (ENNReal.toReal_mono (hvL i).1.eLpNorm_ne_top
        (eLpNorm_mono_measure _ hle)) ((hvL i).2.trans ?_)
      exact mul_le_mul_of_nonneg_left hRgN hCv0
    refine (Finset.sum_le_sum fun i _ => h i).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  have hvsol : ∀ i, IntegrableOn (fun y => v y i) (ball c (3 * r)) volume := fun i =>
    ((hvL i).1.mono_measure hle).integrable one_le_two
  have hweak : (model (B.J.J a c)).WeakEquation (ball c (3 * r)) v g :=
    solve_weak _ hJ hgi (c := c) (ρ := 3 * r)
      (fun z hz => hg0 z fun h => hz (ball_subset_closedBall h)) hvsol
  obtain ⟨hvk, hvkn⟩ := hest v g hweak hv0 hgs
  have hk' : ChartSobolevPointwiseCondition k 1 2 := by
    unfold ChartSobolevPointwiseCondition
    have h6 : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    simp only [Nat.cast_one, ENNReal.toReal_ofNat]
    linarith
  have hF : ∀ i, ∃ F : PlaneCoord → ℝ, ContDiffOn ℝ 1 F (ball c (5 * r / 2)) ∧
      (fun y => v y i) =ᵐ[volume.restrict (ball c (5 * r / 2))] F := fun i =>
    ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Representative.representativeEmbedding
      (ball c (5 * r / 2)) isOpen_ball k 1 2 hp hk' _ (hvk i)
  choose F hF1 hF2 using hF
  set vh : PlaneCoord → ι → ℝ := fun y i => F i y with hvh
  have hae : v =ᵐ[volume.restrict (ball c (5 * r / 2))] vh := by
    have h : ∀ᵐ y ∂volume.restrict (ball c (5 * r / 2)), ∀ i, v y i = F i y := ae_all_iff.2 hF2
    filter_upwards [h] with y hy
    exact funext hy
  have hvhC : ContDiffOn ℝ 1 vh (ball c (5 * r / 2)) := contDiffOn_pi.2 hF1
  refine ⟨hgi, vh, hvhC, fun i => isChartSobolev_congr (hF2 i) (hvk i), ?_, hae,
    model_classical _ isOpen_ball (weakEquation_restrict _ isOpen_ball h23 hweak) hvhC hae⟩
  have e : chartSobolevNormVec (ball c (5 * r / 2)) k 2 vh =
      chartSobolevNormVec (ball c (5 * r / 2)) k 2 v :=
    Finset.sum_congr rfl fun i _ => (chartSobolevNorm_congr_ae (hF2 i)).symm
  rw [e, hCdef]
  refine hvkn.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((add_le_add hv0n hgn).trans_eq ?_) hCe.le
  ring

/-! ### Back to the frame of the chart -/

/-- The approximate solution in the chart. -/
def wfun (a : A) (c : PlaneCoord) (r : ℝ) (χ : PlaneCoord → ℝ) (vh : PlaneCoord → ι → ℝ) :
    PlaneCoord → ι → ℝ :=
  fun y => if y ∈ ball c (5 * r / 2) then χ y • (frameP B a c y *ᵥ vh y) else 0

/-- The derivative of the frame. -/
def dframe (a : A) (c y e : PlaneCoord) : Matrix ι ι ℝ :=
  Matrix.of fun i j => fderiv ℝ (fun z => frameP B a c z i j) y e

/-- The matrix of the error term. -/
def Mfun (a : A) (c : PlaneCoord) (χ : PlaneCoord → ℝ) (y : PlaneCoord) : Matrix ι ι ℝ :=
  χ y • ((1 / 2 : ℝ) • (dframe B a c y (planeDir 0) +
      B.J.J a y * dframe B a c y (planeDir 1)) +
    (B.localOperator a).B y * frameP B a c y) +
  (1 / 2 : ℝ) • ((fderiv ℝ χ y (planeDir 0)) • frameP B a c y +
    (fderiv ℝ χ y (planeDir 1)) • (B.J.J a y * frameP B a c y))

/-- The error term. -/
def hfun (a : A) (c : PlaneCoord) (r : ℝ) (χ : PlaneCoord → ℝ) (vh : PlaneCoord → ι → ℝ) :
    PlaneCoord → ι → ℝ :=
  fun y => if y ∈ ball c (5 * r / 2) then Mfun B a c χ y *ᵥ vh y else 0

/-- The cut off datum. -/
def sfun (c : PlaneCoord) (r : ℝ) (χ : PlaneCoord → ℝ) (s : PlaneCoord → ι → ℝ) :
    PlaneCoord → ι → ℝ :=
  fun y => if y ∈ ball c (5 * r / 2) then χ y • s y else 0

theorem product_algebra (t d0 d1 : ℝ) (P J J0 Bm dP0 dP1 : Matrix ι ι ℝ) (v dv0 dv1 s : ι → ℝ)
    (h1 : J * P = P * J0) (h2 : P *ᵥ ((1 / 2 : ℝ) • (dv0 + J0 *ᵥ dv1)) = s) :
    ((1 / 2 : ℝ) • (1 : Matrix ι ι ℝ)) *ᵥ (d0 • (P *ᵥ v) + t • (dP0 *ᵥ v + P *ᵥ dv0)) +
      ((1 / 2 : ℝ) • J) *ᵥ (d1 • (P *ᵥ v) + t • (dP1 *ᵥ v + P *ᵥ dv1)) +
      Bm *ᵥ (t • (P *ᵥ v)) =
    t • s + (t • ((1 / 2 : ℝ) • (dP0 + J * dP1) + Bm * P) +
      (1 / 2 : ℝ) • (d0 • P + d1 • (J * P))) *ᵥ v := by
  have e : J *ᵥ (P *ᵥ dv1) = P *ᵥ (J0 *ᵥ dv1) := by
    rw [Matrix.mulVec_mulVec, h1, ← Matrix.mulVec_mulVec]
  rw [← h2]
  simp only [Matrix.smul_mulVec_assoc, Matrix.one_mulVec, Matrix.add_mulVec, Matrix.mulVec_add,
    Matrix.mulVec_smul, ← Matrix.mulVec_mulVec, e]
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

section Cut

variable (a : A) (c : PlaneCoord) (r : ℝ) (χ : PlaneCoord → ℝ)

theorem chi_nhds_zero (hχ0 : ∀ y ∈ ball c (4 * r), y ∉ closedBall c (2 * r) → χ y = 0)
    (hr : 0 < r) {y : PlaneCoord} (hy : y ∈ ball c (4 * r)) (h : y ∉ closedBall c (2 * r)) :
    χ =ᶠ[𝓝 y] 0 := by
  have ho : IsOpen (ball c (4 * r) \ closedBall c (2 * r)) := isOpen_ball.sdiff isClosed_ball
  filter_upwards [ho.mem_nhds ⟨hy, h⟩] with z hz
  exact hχ0 z hz.1 hz.2

theorem wfun_zero (hr : 0 < r)
    (hχ0 : ∀ y ∈ ball c (4 * r), y ∉ closedBall c (2 * r) → χ y = 0)
    (vh : PlaneCoord → ι → ℝ) (y : PlaneCoord) (hy : y ∉ closedBall c (2 * r)) :
    wfun B a c r χ vh y = 0 := by
  unfold wfun
  split_ifs with h
  · rw [hχ0 y (ball_subset_ball (by linarith) h) hy, zero_smul]
  · rfl

theorem sfun_zero (hr : 0 < r)
    (hχ0 : ∀ y ∈ ball c (4 * r), y ∉ closedBall c (2 * r) → χ y = 0)
    (s : PlaneCoord → ι → ℝ) (y : PlaneCoord) (hy : y ∉ closedBall c (2 * r)) :
    sfun c r χ s y = 0 := by
  unfold sfun
  split_ifs with h
  · rw [hχ0 y (ball_subset_ball (by linarith) h) hy, zero_smul]
  · rfl

theorem Mfun_zero (hr : 0 < r)
    (hχ0 : ∀ y ∈ ball c (4 * r), y ∉ closedBall c (2 * r) → χ y = 0)
    {y : PlaneCoord} (hy : y ∈ ball c (4 * r)) (h : y ∉ closedBall c (2 * r)) :
    Mfun B a c χ y = 0 := by
  have h0 := chi_nhds_zero c r χ hχ0 hr hy h
  have hd : fderiv ℝ χ y = 0 := by
    rw [h0.fderiv_eq]
    exact fderiv_const_apply 0
  unfold Mfun
  rw [hχ0 y hy h, hd]
  simp

theorem hfun_zero (hr : 0 < r)
    (hχ0 : ∀ y ∈ ball c (4 * r), y ∉ closedBall c (2 * r) → χ y = 0)
    (vh : PlaneCoord → ι → ℝ) (y : PlaneCoord) (hy : y ∉ closedBall c (2 * r)) :
    hfun B a c r χ vh y = 0 := by
  unfold hfun
  split_ifs with h
  · rw [Mfun_zero B a c r χ hr hχ0 (ball_subset_ball (by linarith) h) hy, Matrix.zero_mulVec]
  · rfl

variable (hr : 0 < r) (hsub : closedBall c (4 * r) ⊆ B.S.core a)
  (hχs : ∀ m : ℕ, ContDiffOn ℝ m χ (ball c (4 * r)))
  (hχ0 : ∀ y ∈ ball c (4 * r), y ∉ closedBall c (2 * r) → χ y = 0)

include hr hsub

theorem ball_target : ball c (4 * r) ⊆ (B.S.chart a).target :=
  ball_subset_closedBall.trans (hsub.trans (extCore_sub B a))

include hχs

theorem smooth_wfun_on (vh : PlaneCoord → ι → ℝ) (hvh : ContDiffOn ℝ 1 vh (ball c (5 * r / 2))) :
    ContDiffOn ℝ 1 (fun y => χ y • (frameP B a c y *ᵥ vh y)) (ball c (5 * r / 2)) := by
  have h4 : ball c (5 * r / 2) ⊆ ball c (4 * r) := ball_subset_ball (by linarith)
  have ht := h4.trans (ball_target B a c r hr hsub)
  refine ((hχs 1).mono h4).smul (contDiffOn_pi.2 fun i => ?_)
  show ContDiffOn ℝ 1 (fun y => ∑ j, frameP B a c y i j * vh y j) (ball c (5 * r / 2))
  exact ContDiffOn.sum fun j _ => ((smooth_frameP B a c 1 i j).mono ht).mul
    (contDiffOn_pi.1 hvh j)

include hχ0

theorem smooth_wfun (vh : PlaneCoord → ι → ℝ) (hvh : ContDiffOn ℝ 1 vh (ball c (5 * r / 2))) :
    ContDiffOn ℝ 1 (wfun B a c r χ vh) (B.S.chart a).target := by
  intro y _
  refine ContDiffAt.contDiffWithinAt ?_
  by_cases h : y ∈ closedBall c (2 * r)
  · have hy : y ∈ ball c (5 * r / 2) := closedBall_subset_ball (by linarith) h
    refine ((smooth_wfun_on B a c r χ hr hsub hχs vh hvh).contDiffAt
      (isOpen_ball.mem_nhds hy)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hy] with z hz
    exact if_pos hz
  · refine (contDiffAt_const (c := (0 : ι → ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [isClosed_ball.isOpen_compl.mem_nhds h] with z hz
    exact wfun_zero B a c r χ hr hχ0 vh z hz

omit hχ0 in
theorem smooth_Mfun (m : ℕ) (i j : ι) :
    ContDiffOn ℝ m (fun y => Mfun B a c χ y i j) (ball c (5 * r / 2)) := by
  have h4 : ball c (5 * r / 2) ⊆ ball c (4 * r) := ball_subset_ball (by linarith)
  have ht := h4.trans (ball_target B a c r hr hsub)
  have hcore : ball c (5 * r / 2) ⊆ B.S.core a :=
    (h4.trans ball_subset_closedBall).trans hsub
  have hχ : ContDiffOn ℝ m χ (ball c (5 * r / 2)) := (hχs m).mono h4
  have hdχ : ∀ e : PlaneCoord, ContDiffOn ℝ m (fun y => fderiv ℝ χ y e) (ball c (5 * r / 2)) :=
    fun e => (((hχs (m + 1)).mono h4).fderiv_of_isOpen isOpen_ball (by norm_cast)).clm_apply
      contDiffOn_const
  have hP : ∀ i j, ContDiffOn ℝ m (fun y => frameP B a c y i j) (ball c (5 * r / 2)) :=
    fun i j => (smooth_frameP B a c m i j).mono ht
  have hdP : ∀ (e : PlaneCoord) i j,
      ContDiffOn ℝ m (fun y => dframe B a c y e i j) (ball c (5 * r / 2)) := fun e i j =>
    ((((smooth_frameP B a c (m + 1) i j).mono ht).fderiv_of_isOpen isOpen_ball
      (by norm_cast)).clm_apply contDiffOn_const)
  have hJ : ∀ i j, ContDiffOn ℝ m (fun y => B.J.J a y i j) (ball c (5 * r / 2)) :=
    fun i j => (smooth_J B a m i j).mono ht
  have hBm : ∀ i j, ContDiffOn ℝ m (fun y => (B.localOperator a).B y i j) (ball c (5 * r / 2)) :=
    fun i j => (extSmooth_B B a i j m).mono ht
  have e : (fun y => Mfun B a c χ y i j) = fun y =>
      χ y * ((1 / 2 : ℝ) * (dframe B a c y (planeDir 0) i j +
          ∑ l, B.J.J a y i l * dframe B a c y (planeDir 1) l j) +
        ∑ l, (B.localOperator a).B y i l * frameP B a c y l j) +
      (1 / 2 : ℝ) * (fderiv ℝ χ y (planeDir 0) * frameP B a c y i j +
        fderiv ℝ χ y (planeDir 1) * ∑ l, B.J.J a y i l * frameP B a c y l j) := rfl
  rw [e]
  refine (hχ.mul ((contDiffOn_const.mul ((hdP _ i j).add
    (ContDiffOn.sum fun l _ => (hJ i l).mul (hdP _ l j)))).add
    (ContDiffOn.sum fun l _ => (hBm i l).mul (hP l j)))).add
    (contDiffOn_const.mul (((hdχ _).mul (hP i j)).add
      ((hdχ _).mul (ContDiffOn.sum fun l _ => (hJ i l).mul (hP l j)))))

omit hχ0 in
/-- Multiplier bounds for the three expressions, with constants fixed before the data. -/
theorem patch_multipliers (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      (∀ vh : PlaneCoord → ι → ℝ, IsChartSobolevVec (ball c (5 * r / 2)) k 2 vh →
        IsChartSobolevVec (ball c (9 * r / 4)) k 2 (wfun B a c r χ vh)) ∧
      (∀ vh : PlaneCoord → ι → ℝ, IsChartSobolevVec (ball c (9 * r / 4)) (k - 1) 2 vh →
        IsChartSobolevVec (ball c (9 * r / 4)) (k - 1) 2 (hfun B a c r χ vh) ∧
        chartSobolevNormVec (ball c (9 * r / 4)) (k - 1) 2 (hfun B a c r χ vh) ≤
          C * chartSobolevNormVec (ball c (9 * r / 4)) (k - 1) 2 vh) ∧
      (∀ s : PlaneCoord → ι → ℝ, IsChartSobolevVec (B.S.core a) (k - 1) 2 s →
        IsChartSobolevVec (ball c (9 * r / 4)) (k - 1) 2 (sfun c r χ s)) := by
  have hp := sobolev_two
  have h4 : ball c (5 * r / 2) ⊆ ball c (4 * r) := ball_subset_ball (by linarith)
  have ht := h4.trans (ball_target B a c r hr hsub)
  have h9 : ball c (9 * r / 4) ⊆ ball c (5 * r / 2) := ball_subset_ball (by linarith)
  have hrc : IsChartRelCompact (ball c (9 * r / 4)) (ball c (5 * r / 2)) :=
    relCompact_ball c (by linarith)
  have mult := fun (M : PlaneCoord → Matrix ι ι ℝ)
    (hM : ∀ m : ℕ, ContDiffOn ℝ m (fun z i i' => M z i i') (ball c (5 * r / 2))) (m : ℕ) =>
    chartCalculus.2.2.1 ι (ball c (5 * r / 2)) isOpen_ball M hM m 2 hp (ball c (9 * r / 4))
      isOpen_ball hrc
  obtain ⟨Cw, _, hw⟩ := mult (fun z => χ z • frameP B a c z) (fun m =>
    contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun j =>
      ((hχs m).mono h4).mul ((smooth_frameP B a c m i j).mono ht)) k
  obtain ⟨Ch, hCh, hh⟩ := mult (Mfun B a c χ) (fun m =>
    contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun j =>
      smooth_Mfun B a c r χ hr hsub hχs m i j) (k - 1)
  obtain ⟨Cs, _, hs'⟩ := mult (fun z => χ z • (1 : Matrix ι ι ℝ)) (fun m =>
    contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun j =>
      ((hχs m).mono h4).mul contDiffOn_const) (k - 1)
  refine ⟨Ch, hCh, fun vh hvh => ?_, fun vh hvh => ?_, fun s hs => ?_⟩
  · have h := (hw vh (isChartSobolevVec_restrict _ _ isOpen_ball h9 k 2 hvh)).1
    intro i
    refine isChartSobolev_congr ?_ (h i)
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    simp only [wfun, if_pos (h9 hy), Matrix.smul_mulVec_assoc]
  · have h := hh vh hvh
    have e : ∀ i, (fun y => (Mfun B a c χ y *ᵥ vh y) i)
        =ᵐ[volume.restrict (ball c (9 * r / 4))] fun y => hfun B a c r χ vh y i := fun i => by
      filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
      simp only [hfun, if_pos (h9 hy)]
    refine ⟨fun i => isChartSobolev_congr (e i) (h.1 i), ?_⟩
    refine le_trans (le_of_eq ?_) h.2
    exact Finset.sum_congr rfl fun i _ => (chartSobolevNorm_congr_ae (e i)).symm
  · have hW : ball c (9 * r / 4) ⊆ B.S.core a :=
      (h9.trans (h4.trans ball_subset_closedBall)).trans hsub
    have h := (hs' s (isChartSobolevVec_restrict (B.S.core a) _ isOpen_ball hW (k - 1) 2 hs)).1
    intro i
    refine isChartSobolev_congr ?_ (h i)
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    simp only [sfun, if_pos (h9 hy), Matrix.smul_mulVec_assoc, Matrix.one_mulVec]

/-- **The product rule.**  Applying `∇^{0,1}` to the approximate solution gives back the cut off
datum plus the error term. -/
theorem patch_apply (hdet : ∀ y ∈ ball c (4 * r), (frameP B a c y).det ≠ 0)
    (s vh : PlaneCoord → ι → ℝ) (hvh : ContDiffOn ℝ 1 vh (ball c (5 * r / 2)))
    (heq : ∀ᵐ y ∂volume.restrict (ball c (5 * r / 2)), (1 / 2 : ℝ) •
      (fderiv ℝ vh y (planeDir 0) + B.J.J a c *ᵥ fderiv ℝ vh y (planeDir 1)) =
        gfun B a c r s y) :
    ∀ᵐ y ∂volume.restrict (B.S.core a),
      (B.localOperator a).applySmooth (wfun B a c r χ vh) y =
        sfun c r χ s y + hfun B a c r χ vh y := by
  have h4 : ball c (5 * r / 2) ⊆ ball c (4 * r) := ball_subset_ball (by linarith)
  have ht := h4.trans (ball_target B a c r hr hsub)
  have hct : c ∈ (B.S.chart a).target :=
    ball_target B a c r hr hsub (mem_ball_self (by positivity))
  refine (ae_restrict_iff' (B.S.isOpen_core a).measurableSet).2 ?_
  filter_upwards [(ae_restrict_iff' measurableSet_ball).1 heq] with y hy _
  by_cases h : y ∈ closedBall c (2 * r)
  swap
  · have hw : wfun B a c r χ vh =ᶠ[𝓝 y] 0 := by
      filter_upwards [isClosed_ball.isOpen_compl.mem_nhds h] with z hz
      exact wfun_zero B a c r χ hr hχ0 vh z hz
    have hd : fderiv ℝ (wfun B a c r χ vh) y = 0 := by
      rw [hw.fderiv_eq]
      exact fderiv_const_apply 0
    rw [sfun_zero c r χ hr hχ0 s y h, hfun_zero B a c r χ hr hχ0 vh y h, add_zero]
    unfold ChartFirstOrder.applySmooth ChartFirstOrder.onJet
    rw [hd, hw.self_of_nhds]
    simp
  have hyV : y ∈ ball c (5 * r / 2) := closedBall_subset_ball (by linarith) h
  have hy3 : y ∈ ball c (3 * r) := ball_subset_ball (by linarith) hyV
  have hyt := ht hyV
  have hw : wfun B a c r χ vh =ᶠ[𝓝 y] fun z => χ z • (frameP B a c z *ᵥ vh z) := by
    filter_upwards [isOpen_ball.mem_nhds hyV] with z hz
    exact if_pos hz
  have hχd : DifferentiableAt ℝ χ y :=
    ((hχs 1).contDiffAt (isOpen_ball.mem_nhds (h4 hyV))).differentiableAt le_rfl
  have hPd : ∀ i j, DifferentiableAt ℝ (fun z => frameP B a c z i j) y := fun i j =>
    ((smooth_frameP B a c 1 i j).contDiffAt
      ((B.S.isOpen_target a).mem_nhds hyt)).differentiableAt le_rfl
  have hvd : DifferentiableAt ℝ vh y :=
    (hvh.contDiffAt (isOpen_ball.mem_nhds hyV)).differentiableAt le_rfl
  have hvi : ∀ j, DifferentiableAt ℝ (fun z => vh z j) y := fun j => differentiableAt_pi.1 hvd j
  have hwd : DifferentiableAt ℝ (fun z => χ z • (frameP B a c z *ᵥ vh z)) y :=
    ((smooth_wfun_on B a c r χ hr hsub hχs vh hvh).contDiffAt
      (isOpen_ball.mem_nhds hyV)).differentiableAt le_rfl
  have hder : ∀ e : PlaneCoord, fderiv ℝ (wfun B a c r χ vh) y e =
      (fderiv ℝ χ y e) • (frameP B a c y *ᵥ vh y) +
        χ y • (dframe B a c y e *ᵥ vh y + frameP B a c y *ᵥ fderiv ℝ vh y e) := by
    intro e
    rw [hw.fderiv_eq]
    funext i
    rw [extFderiv_apply hwd]
    have hsum : HasFDerivAt (fun z => ∑ j, frameP B a c z i j * vh z j)
        (∑ j, (frameP B a c y i j • fderiv ℝ (fun z => vh z j) y +
          vh y j • fderiv ℝ (fun z => frameP B a c z i j) y)) y :=
      HasFDerivAt.sum fun j _ => (hPd i j).hasFDerivAt.mul (hvi j).hasFDerivAt
    have hprod : HasFDerivAt (fun z => (χ z • (frameP B a c z *ᵥ vh z)) i)
        (χ y • (∑ j, (frameP B a c y i j • fderiv ℝ (fun z => vh z j) y +
          vh y j • fderiv ℝ (fun z => frameP B a c z i j) y)) +
          (∑ j, frameP B a c y i j * vh y j) • fderiv ℝ χ y) y :=
      hχd.hasFDerivAt.mul hsum
    rw [hprod.fderiv]
    have ev : ∀ j, fderiv ℝ (fun z => vh z j) y e = fderiv ℝ vh y e j := fun j =>
      (extFderiv_apply hvd e j).symm
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.sum_apply, smul_eq_mul, Pi.add_apply, Pi.smul_apply, ev]
    simp only [Matrix.mulVec, dotProduct, dframe, Matrix.of_apply]
    rw [Finset.sum_add_distrib, mul_add, mul_add, mul_comm (fderiv ℝ χ y e)]
    have c1 : (∑ x, vh y x * fderiv ℝ (fun z => frameP B a c z i x) y e) =
        ∑ x, fderiv ℝ (fun z => frameP B a c z i x) y e * vh y x :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [c1]
    ring
  have hg : frameP B a c y *ᵥ ((1 / 2 : ℝ) • (fderiv ℝ vh y (planeDir 0) +
      B.J.J a c *ᵥ fderiv ℝ vh y (planeDir 1))) = s y := by
    rw [hy hyV]
    unfold gfun
    rw [if_pos hy3, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
      (isUnit_iff_ne_zero.2 (hdet y (h4 hyV))), Matrix.one_mulVec]
  have key := product_algebra (χ y) (fderiv ℝ χ y (planeDir 0)) (fderiv ℝ χ y (planeDir 1))
    (frameP B a c y) (B.J.J a y) (B.J.J a c) ((B.localOperator a).B y)
    (dframe B a c y (planeDir 0)) (dframe B a c y (planeDir 1)) (vh y)
    (fderiv ℝ vh y (planeDir 0)) (fderiv ℝ vh y (planeDir 1)) (s y)
    (frameP_J B a hct hyt) hg
  have hs : sfun c r χ s y = χ y • s y := if_pos hyV
  have hh : hfun B a c r χ vh y = Mfun B a c χ y *ᵥ vh y := if_pos hyV
  have hwy : wfun B a c r χ vh y = χ y • (frameP B a c y *ᵥ vh y) := if_pos hyV
  rw [hs, hh]
  unfold ChartFirstOrder.applySmooth ChartFirstOrder.onJet
  rw [Fin.sum_univ_two]
  dsimp only
  rw [hder, hder, hwy]
  exact key

end Cut

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Cokernel

end
