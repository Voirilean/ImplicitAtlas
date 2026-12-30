import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.SurjRightInvReg.GluingResidual
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Regularity.Glue
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection.LeviCivita.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization.Extension.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorBound.RegularityTail.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleGeom.TranslateCont

/-!
# Glued approximate right inverse (`exists_gluingApproxRightInv`)

Assembles `GluingCut`, `GluingSource`, `GluingError`, `GluingJet`, `GluingBoxEst`, and
`GluingResidual` to construct `GluingApproxRightInv d hL2 A L I L₃ P₁ P₂ C_Q` for all sufficiently
large neck lengths `L ≥ L₀` with `‖eY ∘ (D₃ + L₃) ∘ Q - id‖ ≤ 1 / 2` and an `L`-uniform `L²` bound
`gluedL2NormSq d hL2 I (Q z) ≤ C_Q * ‖z‖ ^ 2`.
-/

noncomputable section

set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 200000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.SurjRightInvReg

open MeasureTheory Set Filter Topology Metric
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
  (four_le_order four_le_pred_order)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear
  (refShift refShift_zero refShift_one refShift_invol refShiftIso refShift_measurePreserving
    refShift_measurableEmbedding)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection
  (leviCivita_exists_unique)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization
  (extClassical_weak)
open scoped Manifold ContDiff ENNReal

/-! ### 1. `floerStep` higher-derivative bounds and `logAt` 1-jet `IsFloerTail` -/

section StepAndLogJet

private theorem contDiff_infty_iteratedDeriv_ap {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ∀ r : ℕ, ContDiff ℝ ∞ (iteratedDeriv r f)
  | 0 => by simpa [iteratedDeriv_zero] using hf
  | r + 1 => by
    rw [iteratedDeriv_succ]
    exact (contDiff_infty_iff_deriv.mp (contDiff_infty_iteratedDeriv_ap hf r)).2

private theorem iteratedDeriv_const_succ_ap (c : ℝ) :
    ∀ (r : ℕ) (x : ℝ), iteratedDeriv (r + 1) (fun _ => c) x = 0
  | 0, x => by simp [iteratedDeriv_succ]
  | r + 1, x => by
    have hfun : iteratedDeriv (r + 1) (fun _ : ℝ => c) = fun _ => 0 :=
      funext (iteratedDeriv_const_succ_ap c r)
    rw [iteratedDeriv_succ, hfun, deriv_const]

private theorem iteratedDeriv_shift_ap {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (c : ℝ) :
    ∀ (r : ℕ) (s : ℝ), iteratedDeriv r (fun x => f (x + c)) s = iteratedDeriv r f (s + c)
  | 0, s => by simp
  | r + 1, s => by
    have hfn : iteratedDeriv r (fun x => f (x + c)) = fun x => iteratedDeriv r f (x + c) :=
      funext (iteratedDeriv_shift_ap hf c r)
    rw [iteratedDeriv_succ, hfn]
    have h1 : HasDerivAt (fun x : ℝ => x + c) 1 s := (hasDerivAt_id s).add_const c
    have h2 : HasDerivAt (iteratedDeriv r f) (deriv (iteratedDeriv r f) (s + c)) (s + c) :=
      ((contDiff_infty_iteratedDeriv_ap hf r).differentiable (by simp) _).hasDerivAt
    have h3 := h2.comp s h1
    rw [mul_one] at h3
    change deriv (iteratedDeriv r f ∘ fun x => x + c) s = _
    rw [h3.deriv, ← iteratedDeriv_succ]

private theorem iteratedDeriv_one_sub_ap {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ∀ (r : ℕ) (s : ℝ), iteratedDeriv (r + 1) (fun x => 1 - f x) s = -(iteratedDeriv (r + 1) f s)
  | 0, s => by
    rw [Nat.zero_add, iteratedDeriv_one, iteratedDeriv_one]
    exact deriv_const_sub (1 : ℝ)
  | r + 1, s => by
    have hfn : iteratedDeriv (r + 1) (fun x => 1 - f x) =
        fun x => -(iteratedDeriv (r + 1) f x) :=
      funext (iteratedDeriv_one_sub_ap hf r)
    rw [iteratedDeriv_succ, hfn]
    have hd : DifferentiableAt ℝ (iteratedDeriv (r + 1) f) s :=
      (contDiff_infty_iteratedDeriv_ap hf (r + 1)).differentiable (by simp) s
    rw [hd.hasDerivAt.neg.deriv, ← iteratedDeriv_succ]

private theorem floerStep_nonneg (s : ℝ) : 0 ≤ floerStep s :=
  Real.smoothTransition.nonneg _

private theorem floerStep_le_one (s : ℝ) : floerStep s ≤ 1 :=
  Real.smoothTransition.le_one _

private theorem floerStep_zero_of_le {s : ℝ} (hs : s ≤ -1) : floerStep s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private theorem floerStep_one_of_le {s : ℝ} (hs : 1 ≤ s) : floerStep s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private theorem exists_floerStep_iteratedDeriv_bound (m : ℕ) :
    ∃ B_st : ℝ, 0 < B_st ∧ ∀ (c : ℝ), ∀ r ≤ m, ∀ s : ℝ,
      |iteratedDeriv r (fun x => floerStep (x + c)) s| ≤ B_st ∧
      |iteratedDeriv r (fun x => 1 - floerStep (x + c)) s| ≤ B_st ∧
      |iteratedDeriv r (fun x => deriv floerStep (x + c)) s| ≤ B_st := by
  have hst_cd : ContDiff ℝ ∞ floerStep := by
    unfold floerStep
    exact Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const 2)
  have hbd_r : ∀ r : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |iteratedDeriv r floerStep x| ≤ M := by
    intro r
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      (contDiff_infty_iteratedDeriv_ap hst_cd r).continuous.continuousOn
    refine ⟨max M 1, le_trans zero_le_one (le_max_right M 1), fun x => ?_⟩
    cases r with
    | zero =>
      rw [iteratedDeriv_zero]
      exact (abs_le.mpr ⟨by linarith [floerStep_nonneg x], floerStep_le_one x⟩).trans (le_max_right M 1)
    | succ r =>
      by_cases h0 : x < -1
      · have hev : floerStep =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
          Filter.eventually_of_mem (isOpen_Iio.mem_nhds h0) fun y hy => floerStep_zero_of_le hy.le
        rw [hev.iteratedDeriv_eq (r + 1), iteratedDeriv_const_succ_ap 0 r x, abs_zero]
        exact le_trans zero_le_one (le_max_right M 1)
      · by_cases h1 : 1 < x
        · have hev : floerStep =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
            Filter.eventually_of_mem (isOpen_Ioi.mem_nhds h1) fun y hy => floerStep_one_of_le hy.le
          rw [hev.iteratedDeriv_eq (r + 1), iteratedDeriv_const_succ_ap 1 r x, abs_zero]
          exact le_trans zero_le_one (le_max_right M 1)
        · exact (hM x ⟨not_lt.1 h0, not_lt.1 h1⟩).trans (le_max_left M 1)
  choose Mr hMr_nn hMr using hbd_r
  let B_st : ℝ := (∑ r ∈ Finset.range (m + 2), Mr r) + 2
  have hB_pos : 0 < B_st := by
    have : 0 ≤ ∑ r ∈ Finset.range (m + 2), Mr r := Finset.sum_nonneg fun r _ => hMr_nn r
    dsimp only [B_st]; linarith
  have hMr_le : ∀ r ≤ m + 1, ∀ x : ℝ, |iteratedDeriv r floerStep x| ≤ B_st := fun r hr x =>
    (hMr r x).trans ((Finset.single_le_sum (s := Finset.range (m + 2)) (f := Mr)
      (fun j _ => hMr_nn j) (Finset.mem_range.mpr (by omega))).trans (by dsimp only [B_st]; linarith))
  refine ⟨B_st, hB_pos, fun c r hr s => ?_⟩
  have h1 : |iteratedDeriv r (fun x => floerStep (x + c)) s| ≤ B_st := by
    rw [iteratedDeriv_shift_ap hst_cd c r s]; exact hMr_le r (by omega) _
  have h2 : |iteratedDeriv r (fun x => 1 - floerStep (x + c)) s| ≤ B_st := by
    cases r with
    | zero =>
      rw [iteratedDeriv_zero]
      have hB1 : 1 ≤ B_st := by
        have : 0 ≤ ∑ r ∈ Finset.range (m + 2), Mr r := Finset.sum_nonneg fun r _ => hMr_nn r
        dsimp only [B_st]; linarith
      exact (abs_le.mpr ⟨by linarith [floerStep_le_one (s + c)],
        by linarith [floerStep_nonneg (s + c)]⟩).trans hB1
    | succ r =>
      have hcd_sh : ContDiff ℝ ∞ (fun x => floerStep (x + c)) :=
        hst_cd.comp (contDiff_id.add contDiff_const)
      rw [iteratedDeriv_one_sub_ap hcd_sh r s, abs_neg, iteratedDeriv_shift_ap hst_cd c (r + 1) s]
      exact hMr_le (r + 1) (by omega) _
  have h3 : |iteratedDeriv r (fun x => deriv floerStep (x + c)) s| ≤ B_st := by
    have hd_cd : ContDiff ℝ ∞ (deriv floerStep) := (contDiff_infty_iff_deriv.mp hst_cd).2
    rw [iteratedDeriv_shift_ap hd_cd c r s, ← iteratedDeriv_succ']
    exact hMr_le (r + 1) (by omega) _
  exact ⟨h1, h2, h3⟩

/-- For any `FloerOperatorDatum`, `FloerNormChoice`, and end `b`, the classical 1-jet of
`logAt b (c.tube b)` is continuous on `endStrip c.cut` and belongs to
`IsFloerTail (x.raw.k - 1) x.raw.δ c.cut`. -/
private theorem logAt_oneJet_isFloerTail
    (x : FloerOperatorDatum) (c : FloerNormChoice x.raw) (b : Bool) :
    let w : PlaneCoord → Fin (c.tube b).n → ℝ := x.raw.map.logAt b (c.tube b)
    let Jw : PlaneCoord → Fin ((c.tube b).n + ((c.tube b).n + (c.tube b).n)) → ℝ := fun y =>
      Fin.append (w y)
        (Fin.append (fderiv ℝ w y (planeDir 0)) (fderiv ℝ w y (planeDir 1)))
    ContDiffOn ℝ 2 w (endStrip c.cut) ∧
    ContinuousOn Jw (endStrip c.cut) ∧
    IsFloerTail (x.raw.k - 1) x.raw.δ c.cut Jw := by
  intro w Jw
  have hk : 6 ≤ x.raw.k := x.raw.small.1
  have hcd : ContDiffOn ℝ 2 w (endStrip c.cut) :=
    FloerOperatorBound.RegularityTail.contDiffOn_logAt x c b
  have hOpen : IsOpen (endStrip c.cut) := isOpen_endStrip c.cut
  have hfd_cont : ∀ d : Fin 2, ContinuousOn (fun y => fderiv ℝ w y (planeDir d)) (endStrip c.cut) := by
    intro d
    have h1 : ContinuousOn (fderiv ℝ w) (endStrip c.cut) :=
      (hcd.continuousOn_fderiv_of_isOpen hOpen (by norm_num))
    exact ((ContinuousLinearMap.apply ℝ (Fin (c.tube b).n → ℝ) (planeDir d)).continuous).comp_continuousOn h1
  have hJw_cont : ContinuousOn Jw (endStrip c.cut) := by
    refine continuousOn_pi.2 fun p => ?_
    induction p using Fin.addCases with
    | left i =>
      simpa only [Jw, Fin.append_left] using (continuous_apply i).comp_continuousOn hcd.continuousOn
    | right q =>
      induction q using Fin.addCases with
      | left i =>
        simpa only [Jw, Fin.append_right, Fin.append_left] using
          (continuous_apply i).comp_continuousOn (hfd_cont 0)
      | right i =>
        simpa only [Jw, Fin.append_right] using
          (continuous_apply i).comp_continuousOn (hfd_cont 1)
  have hon := Topo.onEnd_of_weighted x.raw.path x.raw.small x.raw.map x.weighted
    b (c.tube b) c.cut c.zero_le_cut (c.inTube b)
  obtain ⟨G, hG, hfin⟩ := hon.2
  have hJ_one := oneJet_isFloerTail_and_norm_le (by omega : 1 ≤ x.raw.k) hG hfin
  obtain ⟨GJ, hGJ, hGJ_fin⟩ := hJ_one.1
  -- Show `Jw =ᵐ[endStrip c.cut] J_G` using `extClassical_weak` and uniqueness of weak derivatives
  have hmem_k : ∀ a b_i : ℕ, a + b_i ≤ x.raw.k → (a, b_i) ∈ chartMultiIndices x.raw.k := fun a b_i h => by
    simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
  have h00_ae : ∀ i : Fin (c.tube b).n,
      G i (0, 0) =ᵐ[volume.restrict (endStrip c.cut)] fun y => w y i := fun i =>
    (hG i (0, 0) (hmem_k 0 0 (by omega))).1.symm
  have h10_ae : ∀ i : Fin (c.tube b).n,
      G i (1, 0) =ᵐ[volume.restrict (endStrip c.cut)] fun y => fderiv ℝ w y (planeDir 0) i := fun i => by
    have hwi_cd : ContDiffOn ℝ 1 (fun y => w y i) (endStrip c.cut) :=
      ((ContinuousLinearMap.proj i).contDiff.comp_contDiffOn hcd).of_le (by norm_num)
    have hcl := extClassical_weak (v := planeDir 0) hOpen hwi_cd
    have hwk : chartWeakDeriv (endStrip c.cut) (planeDir 0) (fun y => w y i) (G i (1, 0)) := by
      have h1 := (hG i (1, 0) (hmem_k 1 0 (by omega))).1
      obtain ⟨m, hm, hd⟩ : ∃ m, chartWeakDerivWord (endStrip c.cut) [] (fun y => w y i) m ∧
          chartWeakDeriv (endStrip c.cut) (planeDir 0) m (G i (1, 0)) := h1
      exact ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear.weakDeriv_congr_both'
        hOpen (show (fun y => w y i) =ᵐ[volume.restrict (endStrip c.cut)] m from hm).symm EventuallyEq.rfl hd
    have huniq := chartWeakDeriv.ae_unique hOpen hwk hcl
    filter_upwards [huniq, ae_restrict_mem hOpen.measurableSet] with y hy hyS
    rw [hy]
    have hd : DifferentiableAt ℝ w y := (hcd.contDiffAt (hOpen.mem_nhds hyS)).differentiableAt (by norm_num)
    have hcomp := ((ContinuousLinearMap.proj (R := ℝ) i).hasFDerivAt.comp y hd.hasFDerivAt).fderiv
    change fderiv ℝ (ContinuousLinearMap.proj (R := ℝ) i ∘ w) y (planeDir 0) = _
    rw [hcomp]; rfl
  have h01_ae : ∀ i : Fin (c.tube b).n,
      G i (0, 1) =ᵐ[volume.restrict (endStrip c.cut)] fun y => fderiv ℝ w y (planeDir 1) i := fun i => by
    have hwi_cd : ContDiffOn ℝ 1 (fun y => w y i) (endStrip c.cut) :=
      ((ContinuousLinearMap.proj i).contDiff.comp_contDiffOn hcd).of_le (by norm_num)
    have hcl := extClassical_weak (v := planeDir 1) hOpen hwi_cd
    have hwk : chartWeakDeriv (endStrip c.cut) (planeDir 1) (fun y => w y i) (G i (0, 1)) := by
      have h1 := (hG i (0, 1) (hmem_k 0 1 (by omega))).1
      obtain ⟨m, hm, hd⟩ : ∃ m, chartWeakDerivWord (endStrip c.cut) [] (fun y => w y i) m ∧
          chartWeakDeriv (endStrip c.cut) (planeDir 1) m (G i (0, 1)) := h1
      exact ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear.weakDeriv_congr_both'
        hOpen (show (fun y => w y i) =ᵐ[volume.restrict (endStrip c.cut)] m from hm).symm EventuallyEq.rfl hd
    have huniq := chartWeakDeriv.ae_unique hOpen hwk hcl
    filter_upwards [huniq, ae_restrict_mem hOpen.measurableSet] with y hy hyS
    rw [hy]
    have hd : DifferentiableAt ℝ w y := (hcd.contDiffAt (hOpen.mem_nhds hyS)).differentiableAt (by norm_num)
    have hcomp := ((ContinuousLinearMap.proj (R := ℝ) i).hasFDerivAt.comp y hd.hasFDerivAt).fderiv
    change fderiv ℝ (ContinuousLinearMap.proj (R := ℝ) i ∘ w) y (planeDir 1) = _
    rw [hcomp]; rfl
  have hJw_tail : IsFloerTail (x.raw.k - 1) x.raw.δ c.cut Jw := by
    refine ⟨GJ, fun p ab hab => ⟨?_, (hGJ p ab hab).2⟩, hGJ_fin⟩
    have hword_congr : ∀ ww : List PlaneCoord, ∀ {f₁ f₂ g : PlaneCoord → ℝ},
        f₁ =ᵐ[volume.restrict (endStrip c.cut)] f₂ →
        chartWeakDerivWord (endStrip c.cut) ww f₁ g →
        chartWeakDerivWord (endStrip c.cut) ww f₂ g := by
      intro ww; induction ww with
      | nil => intro f₁ f₂ g h12 h1; exact h12.symm.trans h1
      | cons v ww ih => intro f₁ f₂ g h12 ⟨m, hm, hd⟩; exact ⟨m, ih h12 hm, hd⟩
    refine hword_congr (chartDirectionWord ab) ?_ (hGJ p ab hab).1
    induction p using Fin.addCases with
    | left i =>
      simpa only [Jw, Fin.append_left] using h00_ae i
    | right q =>
      induction q using Fin.addCases with
      | left i =>
        simpa only [Jw, Fin.append_right, Fin.append_left] using h10_ae i
      | right i =>
        simpa only [Jw, Fin.append_right] using h01_ae i
  exact ⟨hcd, hJw_cont, hJw_tail⟩

end StepAndLogJet

/-! ### 2. Box-level `C⁰(U0_u)` and `W^{k-1,2}(U0_u)` bounds for `u_1`, `u_2`, `u_g` -/

section NeckLogBounds

/-- Exponential decay of `C⁰(U0_u)` and `W^{k-1,2}(U0_u)` norms for `u_1`, `u_2`, and `u_g` on
every unit box `U0_u + !₂[0, s_k]` with `|s_k| ≤ L / 2 + 1`. -/
private theorem exists_neck_u_box_decay
    {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m₁ : FloerModelledDatum T p q k δ) (m₂ : FloerModelledDatum T q r k δ)
    (A : FloerTube q)
    {C₁ : FloerCompactStabilization m₁} {C₂ : FloerCompactStabilization m₂}
    (P₁ : MixedWeightPiece m₁ false A C₁) (P₂ : MixedWeightPiece m₂ true A C₂)
    (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ (C_u : ℝ) (L_u : ℝ), 0 < C_u ∧ 16 ≤ L_u ∧
      ∀ (L : ℝ) (d : FloerGluingDiagram m₁ m₂),
        d.IsPregluing A L → L_u ≤ L →
        let u_g : PlaneCoord → Fin (A.n + (A.n + A.n)) → ℝ := fun y =>
          Fin.append (A.log (y 0 : FloerTime) (d.glued.stage.includeData.1.raw.liftMap y))
            (Fin.append
              (fderiv ℝ (fun z => A.log (z 0 : FloerTime) (d.glued.stage.includeData.1.raw.liftMap z)) y (planeDir 0))
              (fderiv ℝ (fun z => A.log (z 0 : FloerTime) (d.glued.stage.includeData.1.raw.liftMap z)) y (planeDir 1)))
        let u_1 : PlaneCoord → Fin (A.n + (A.n + A.n)) → ℝ := fun y =>
          Fin.append (A.log (y 0 : FloerTime) (m₁.stage.includeData.1.raw.liftMap (y - !₂[0, L])))
            (Fin.append
              (fderiv ℝ (fun z => A.log (z 0 : FloerTime) (m₁.stage.includeData.1.raw.liftMap z)) (y - !₂[0, L]) (planeDir 0))
              (fderiv ℝ (fun z => A.log (z 0 : FloerTime) (m₁.stage.includeData.1.raw.liftMap z)) (y - !₂[0, L]) (planeDir 1)))
        let u_2 : PlaneCoord → Fin (A.n + (A.n + A.n)) → ℝ := fun y =>
          Fin.append (A.log (y 0 : FloerTime) (m₂.stage.includeData.1.raw.liftMap (y + !₂[0, L])))
            (Fin.append
              (fderiv ℝ (fun z => A.log (z 0 : FloerTime) (m₂.stage.includeData.1.raw.liftMap z)) (y + !₂[0, L]) (planeDir 0))
              (fderiv ℝ (fun z => A.log (z 0 : FloerTime) (m₂.stage.includeData.1.raw.liftMap z)) (y + !₂[0, L]) (planeDir 1)))
        -- Tube containment, `≤ ρ`, and `ContDiffOn ℝ 2` on `S_neck`
        (∀ y : PlaneCoord, |y 1| < L / 2 + 1 →
          m₁.stage.map.u ((y 0 : FloerTime), y 1 - L) ∈ A.image (y 0 : FloerTime) ∧
          ‖A.log (y 0 : FloerTime) (m₁.stage.map.u ((y 0 : FloerTime), y 1 - L))‖ ≤ ρ) ∧
        (∀ y : PlaneCoord, |y 1| < L / 2 + 1 →
          m₂.stage.map.u ((y 0 : FloerTime), y 1 + L) ∈ A.image (y 0 : FloerTime) ∧
          ‖A.log (y 0 : FloerTime) (m₂.stage.map.u ((y 0 : FloerTime), y 1 + L))‖ ≤ ρ) ∧
        (∀ y : PlaneCoord, |y 1| < L / 2 + 1 →
          d.glued.stage.map.u ((y 0 : FloerTime), y 1) ∈ A.image (y 0 : FloerTime) ∧
          ‖A.log (y 0 : FloerTime) (d.glued.stage.map.u ((y 0 : FloerTime), y 1))‖ ≤ ρ) ∧
        ContDiffOn ℝ 2 (fun y : PlaneCoord =>
          A.log (y 0 : FloerTime) (m₁.stage.includeData.1.raw.liftMap y))
          {y : PlaneCoord | |y 1 + L| < L / 2 + 1} ∧
        ContDiffOn ℝ 2 (fun y : PlaneCoord =>
          A.log (y 0 : FloerTime) (m₂.stage.includeData.1.raw.liftMap y))
          {y : PlaneCoord | |y 1 - L| < L / 2 + 1} ∧
        ContDiffOn ℝ 2 (fun y : PlaneCoord =>
          A.log (y 0 : FloerTime) (d.glued.stage.includeData.1.raw.liftMap y))
          {y : PlaneCoord | |y 1| < L / 2 + 1} ∧
        -- Box-level `C⁰`, `neckK A.n ρ`, and `W^{k-1,2}(U0_u)` bounds for any `|s_k| ≤ L / 2 + 1`
        (∀ s_k : ℝ, |s_k| ≤ L / 2 + 1 →
          ContinuousOn (fun y => u_g (y + !₂[0, s_k])) U0_u ∧
          ContinuousOn (fun y => u_1 (y + !₂[0, s_k])) U0_u ∧
          ContinuousOn (fun y => u_2 (y + !₂[0, s_k])) U0_u ∧
          (∀ y ∈ U0_u, ∀ s ∈ Set.Icc (0 : ℝ) 1, (y 0, s • u_g (y + !₂[0, s_k])) ∈ neckK A.n ρ) ∧
          (∀ y ∈ U0_u, ∀ s ∈ Set.Icc (0 : ℝ) 1, (y 0, s • u_1 (y + !₂[0, s_k])) ∈ neckK A.n ρ) ∧
          (∀ y ∈ U0_u, ∀ s ∈ Set.Icc (0 : ℝ) 1, (y 0, s • u_2 (y + !₂[0, s_k])) ∈ neckK A.n ρ) ∧
          (∑ p, chartSobolevENorm U0_u (k - 1) 2 (fun y => u_g (y + !₂[0, s_k]) p)) ≤
            ENNReal.ofReal (C_u * Real.exp (-δ * (L / 2 - 4))) ∧
          (∑ p, chartSobolevENorm U0_u (k - 1) 2 (fun y => u_1 (y + !₂[0, s_k]) p)) ≤
            ENNReal.ofReal (C_u * Real.exp (-δ * (L / 2 - 4))) ∧
          (∑ p, chartSobolevENorm U0_u (k - 1) 2 (fun y => u_2 (y + !₂[0, s_k]) p)) ≤
            ENNReal.ofReal (C_u * Real.exp (-δ * (L / 2 - 4)))) := by
  have hk : 6 ≤ k := m₁.stage.includeData.1.raw.small.1
  have hm4 : 4 ≤ k - 1 := by omega
  have hδ_pos : 0 < δ := m₁.stage.includeData.1.raw.small.2.1
  have hδ_nn : 0 ≤ δ := hδ_pos.le
  obtain ⟨hcd1_raw, hJ1_cont_raw, hJ1_tail_raw⟩ :=
    logAt_oneJet_isFloerTail m₁.stage.includeData.1 P₁.choice false
  obtain ⟨hcd2_raw, hJ2_cont_raw, hJ2_tail_raw⟩ :=
    logAt_oneJet_isFloerTail m₂.stage.includeData.1 P₂.choice true
  have hcd1 : ContDiffOn ℝ 2 (m₁.stage.map.logAt false A) (endStrip P₁.choice.cut) := by
    rwa [P₁.tube_eq] at hcd1_raw
  have hcd2 : ContDiffOn ℝ 2 (m₂.stage.map.logAt true A) (endStrip P₂.choice.cut) := by
    rwa [P₂.tube_eq] at hcd2_raw
  let J1_log : PlaneCoord → Fin (A.n + (A.n + A.n)) → ℝ := fun y =>
    Fin.append (m₁.stage.map.logAt false A y)
      (Fin.append (fderiv ℝ (m₁.stage.map.logAt false A) y (planeDir 0))
        (fderiv ℝ (m₁.stage.map.logAt false A) y (planeDir 1)))
  let J2_log : PlaneCoord → Fin (A.n + (A.n + A.n)) → ℝ := fun y =>
    Fin.append (m₂.stage.map.logAt true A y)
      (Fin.append (fderiv ℝ (m₂.stage.map.logAt true A) y (planeDir 0))
        (fderiv ℝ (m₂.stage.map.logAt true A) y (planeDir 1)))
  have hJ1_cont : ContinuousOn J1_log (endStrip P₁.choice.cut) := by
    have := hJ1_cont_raw; rwa [P₁.tube_eq] at this
  have hJ2_cont : ContinuousOn J2_log (endStrip P₂.choice.cut) := by
    have := hJ2_cont_raw; rwa [P₂.tube_eq] at this
  have hJ1_tail : IsFloerTail (k - 1) δ P₁.choice.cut J1_log := by
    have := hJ1_tail_raw; rwa [P₁.tube_eq] at this
  have hJ2_tail : IsFloerTail (k - 1) δ P₂.choice.cut J2_log := by
    have := hJ2_tail_raw; rwa [P₂.tube_eq] at this
  obtain ⟨C_sup, hCsup_pos, hsup⟩ := exists_unitBox_U0_sup_le_exp_real (k - 1) hm4
  obtain ⟨B_st, hBst_pos, hBst⟩ := exists_floerStep_iteratedDeriv_bound (k - 1)
  let N1 : ℝ := floerTailNorm (k - 1) δ P₁.choice.cut J1_log
  let N2 : ℝ := floerTailNorm (k - 1) δ P₂.choice.cut J2_log
  have hN1_nn : 0 ≤ N1 := ENNReal.toReal_nonneg
  have hN2_nn : 0 ≤ N2 := ENNReal.toReal_nonneg
  let c_ax : ℝ := (2 : ℝ) ^ (k - 1) * ((k - 1 : ℕ) + 1 : ℝ)
  have hc_ax_pos : 0 < c_ax := by positivity
  let M_sob12 : ℝ := Real.sqrt 3 * ((A.n + (A.n + A.n) : ℕ) : ℝ) * (N1 + N2 + 1) + 1
  have hMsob12_pos : 0 < M_sob12 := by positivity
  let C_u : ℝ := (4 * c_ax * B_st + 2) * M_sob12
  have hCu_pos : 0 < C_u := by positivity
  let M_sup : ℝ := (3 * B_st + 2) * C_sup * (N1 + N2 + 1)
  have hMsup_pos : 0 < M_sup := by positivity
  -- Threshold `L_u` so that:
  -- 1. `L / 2 - 4 ≥ max (P₁.choice.cut + 2) (P₂.choice.cut + 2)` (so all boxes stay in `endStrip`)
  -- 2. `M_sup * exp(-δ * (L / 2 - 4)) ≤ min ρ (r_dom / 4)`
  -- 3. `m₁, m₂` lie in `A.image` on `|y 1| < L / 2 + 4`
  obtain ⟨r_dom, hrad_pos, hr_dom⟩ :
      ∃ r_dom : ℝ, 0 < r_dom ∧ ∀ (t : FloerTime) (v : Fin A.n → ℝ), ‖v‖ < r_dom → v ∈ A.dom t := by
    have hcomp : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ ({(0 : Fin A.n → ℝ)} : Set (Fin A.n → ℝ))) :=
      isCompact_Icc.prod isCompact_singleton
    have hsub : (Set.Icc (0 : ℝ) 1 ×ˢ ({(0 : Fin A.n → ℝ)} : Set (Fin A.n → ℝ))) ⊆
        {z : ℝ × (Fin A.n → ℝ) | z.2 ∈ A.dom (z.1 : FloerTime)} := fun z hz => by
      show z.2 ∈ A.dom (z.1 : FloerTime)
      rw [Set.mem_singleton_iff.mp hz.2]; exact A.zero (z.1 : FloerTime)
    obtain ⟨r_dom, hr_dom_pos, hr_sub⟩ := hcomp.exists_thickening_subset_open A.openDom hsub
    refine ⟨r_dom, hr_dom_pos, fun t v hv => ?_⟩
    obtain ⟨t0, rfl⟩ := Quotient.exists_rep t
    let t1 : ℝ := Int.fract t0
    have ht1_eq : (t1 : FloerTime) = (t0 : FloerTime) := by
      have h1 : t0 = Int.fract t0 + (⌊t0⌋ : ℝ) := (Int.fract_add_floor t0).symm
      conv_rhs => rw [h1]
      rw [AddCircle.coe_add]
      have hz : ((⌊t0⌋ : ℝ) : FloerTime) = 0 := by
        rw [AddCircle.coe_eq_zero_iff]; exact ⟨⌊t0⌋, by simp⟩
      rw [hz, add_zero]
    have hmem : (t1, v) ∈ Metric.thickening r_dom
        (Set.Icc (0 : ℝ) 1 ×ˢ ({(0 : Fin A.n → ℝ)} : Set (Fin A.n → ℝ))) := by
      rw [Metric.mem_thickening_iff]
      refine ⟨(t1, 0), ⟨⟨Int.fract_nonneg t0, (Int.fract_lt_one t0).le⟩, rfl⟩, ?_⟩
      rw [Prod.dist_eq, dist_self, dist_zero_right, max_eq_right (norm_nonneg v)]
      exact hv
    have hdom := hr_sub hmem
    show v ∈ A.dom (t0 : FloerTime)
    rw [← ht1_eq]
    exact hdom
  let ρ' : ℝ := min ρ (r_dom / 4)
  have hρ'_pos : 0 < ρ' := lt_min hρ (by linarith)
  have hρ'_le_ρ : ρ' ≤ ρ := min_le_left _ _
  have hρ'_lt_rad : ρ' < r_dom := (min_le_right _ _).trans_lt (by linarith)
  have hρ'_le_half : 2 * ρ' < r_dom := by
    have : ρ' ≤ r_dom / 4 := min_le_right _ _
    linarith
  obtain ⟨L_exp, hL_exp⟩ : ∃ L_exp : ℝ, 0 < L_exp ∧
      ∀ L ≥ L_exp, M_sup * Real.exp (-δ * (L / 2 - 4)) ≤ ρ' := by
    have htend : Tendsto (fun L : ℝ => M_sup * Real.exp (-δ * (L / 2 - 4))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun L : ℝ => -δ * (L / 2 - 4)) atTop atBot := by
        have hlin : Tendsto (fun L : ℝ => L / 2 - 4) atTop atTop := by
          have heq : (fun L : ℝ => L / 2 - 4) = fun L : ℝ => L / 2 + (-4 : ℝ) :=
            funext fun L => sub_eq_add_neg _ _
          rw [heq]
          exact Filter.tendsto_atTop_add_const_right _ (-4 : ℝ)
            (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))
        exact Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hδ_pos) hlin
      have h2 := (Real.tendsto_exp_atBot.comp h1).const_mul M_sup
      rwa [mul_zero] at h2
    obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp ((tendsto_order.mp htend).2 ρ' hρ'_pos)
    exact ⟨max L₀ 1, by positivity, fun L hL => (hL₀ L (le_trans (le_max_left _ _) hL)).le⟩
  let L_u : ℝ := max 16 (max L_exp (max (2 * P₁.choice.cut + 16) (2 * P₂.choice.cut + 16)))
  refine ⟨C_u, L_u, hCu_pos, le_max_left _ _, fun L d hd hL => ?_⟩
  have hL16 : 16 ≤ L := le_trans (le_max_left _ _) hL
  have hLexp : L_exp ≤ L := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hL)
  have hLc1 : 2 * P₁.choice.cut + 16 ≤ L :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hL))
  have hLc2 : 2 * P₂.choice.cut + 16 ≤ L :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hL))
  intro u_g u_1 u_2
  -- Basic containment for `m₁` and `m₂` on `|y 1| < L / 2 + 4`
  have hIn1_wide : ∀ y : PlaneCoord, |y 1| < L / 2 + 4 →
      m₁.stage.map.u ((y 0 : FloerTime), y 1 - L) ∈ A.image (y 0 : FloerTime) := fun y hy => by
    have h1 := P₁.choice.inTube false (reflectAt false (y - !₂[0, L])) (by
      have hr : (reflectAt false (y - !₂[0, L])) 1 = L - y 1 := by
        simp [reflectAt, planeDir]; ring
      rw [hr]; linarith [(abs_lt.mp hy).2])
    rw [P₁.tube_eq] at h1
    change m₁.stage.map.outward false (reflectAt false (y - !₂[0, L])) ∈
      A.image ((reflectAt false (y - !₂[0, L])) 0 : FloerTime) at h1
    have hout : m₁.stage.map.outward false (reflectAt false (y - !₂[0, L])) =
        m₁.stage.map.u ((y 0 : FloerTime), y 1 - L) := by
      change m₁.stage.map.u ((reflectAt false (y - !₂[0, L]) 0 : FloerTime), -(reflectAt false (y - !₂[0, L]) 1)) = _
      have h0' : ((reflectAt false (y - !₂[0, L]) 0 : ℝ) : FloerTime) = ((y 0 : ℝ) : FloerTime) := by
        congr 1; simp [reflectAt, planeDir]
      have h1' : -(reflectAt false (y - !₂[0, L]) 1) = y 1 - L := by
        have : reflectAt false (y - !₂[0, L]) 1 = -(y 1 - L) := by
          simp [reflectAt, planeDir]; ring
        linarith
      exact congrArg m₁.stage.map.u (Prod.ext h0' h1')
    have h0 : ((reflectAt false (y - !₂[0, L])) 0 : FloerTime) = (y 0 : FloerTime) := by
      congr 1; simp [reflectAt, planeDir]
    rwa [hout, h0] at h1
  have hIn2_wide : ∀ y : PlaneCoord, |y 1| < L / 2 + 4 →
      m₂.stage.map.u ((y 0 : FloerTime), y 1 + L) ∈ A.image (y 0 : FloerTime) := fun y hy => by
    have h2 := P₂.choice.inTube true (y + !₂[0, L]) (by
      have hr : (y + !₂[0, L]) 1 = y 1 + L := rfl
      rw [hr]; linarith [(abs_lt.mp hy).1])
    rw [P₂.tube_eq] at h2
    change m₂.stage.map.outward true (y + !₂[0, L]) ∈ A.image ((y + !₂[0, L]) 0 : FloerTime) at h2
    have hout : m₂.stage.map.outward true (y + !₂[0, L]) =
        m₂.stage.map.u ((y 0 : FloerTime), y 1 + L) := by
      unfold FloerCylinderMap.outward
      congr 1
      exact Prod.ext (by congr 1; simp) (by simp)
    have h0 : ((y + !₂[0, L]) 0 : FloerTime) = (y 0 : FloerTime) := by
      congr 1; simp
    rwa [hout, h0] at h2
  -- Identities relating `u_1`, `u_2` to `J1_log`, `J2_log` on `|y 1| < L / 2 + 4`
  have hlog1_eq : ∀ z : PlaneCoord,
      A.log (z 0 : FloerTime) (m₁.stage.includeData.1.raw.liftMap z) =
      m₁.stage.map.logAt false A (reflectAt false z) := fun z => by
    have h0 : ((reflectAt false z) 0 : FloerTime) = (z 0 : FloerTime) := by
      congr 1; simp [reflectAt, planeDir]
    have h1 : -((reflectAt false z) 1) = z 1 := by simp [reflectAt, planeDir]; ring
    simp only [FloerCylinderMap.logAt, FloerCylinderInput.liftMap, FloerCylinderMap.outward,
      ↓reduceIte, Bool.false_eq_true, h0, h1]; rfl
  have hlog2_eq : ∀ z : PlaneCoord,
      A.log (z 0 : FloerTime) (m₂.stage.includeData.1.raw.liftMap z) =
      m₂.stage.map.logAt true A z := fun z => by
    unfold FloerCylinderMap.logAt FloerCylinderMap.outward FloerCylinderInput.liftMap; rfl
  have href_apply : ∀ z : PlaneCoord,
      (FloerBridge.reflIso false).toContinuousLinearEquiv z = reflectAt false z := fun z => by
    ext i; fin_cases i <;> simp [FloerBridge.reflIso, reflectAt, planeDir] <;> ring
  have hcd1_S : ContDiffOn ℝ 2 (fun y : PlaneCoord =>
      A.log (y 0 : FloerTime) (m₁.stage.includeData.1.raw.liftMap y))
      {y : PlaneCoord | |y 1 + L| < L / 2 + 4} := by
    have heq : (fun y : PlaneCoord => A.log (y 0 : FloerTime) (m₁.stage.includeData.1.raw.liftMap y)) =
        fun y => m₁.stage.map.logAt false A ((FloerBridge.reflIso false).toContinuousLinearEquiv y) :=
      funext fun y => by rw [hlog1_eq, href_apply]
    rw [heq]
    exact hcd1.comp (FloerBridge.reflIso false).toContinuousLinearEquiv.contDiff.contDiffOn fun y hy => by
      show P₁.choice.cut < ((FloerBridge.reflIso false).toContinuousLinearEquiv y) 1
      rw [href_apply]
      have hr : (reflectAt false y) 1 = -(y 1) := by simp [reflectAt, planeDir]; ring
      rw [hr]; linarith [(abs_lt.mp (show |y 1 + L| < L / 2 + 4 from hy)).2]
  have hcd2_S : ContDiffOn ℝ 2 (fun y : PlaneCoord =>
      A.log (y 0 : FloerTime) (m₂.stage.includeData.1.raw.liftMap y))
      {y : PlaneCoord | |y 1 - L| < L / 2 + 4} := by
    have heq : (fun y : PlaneCoord => A.log (y 0 : FloerTime) (m₂.stage.includeData.1.raw.liftMap y)) =
        m₂.stage.map.logAt true A := funext hlog2_eq
    rw [heq]
    exact hcd2.mono fun y hy => by
      show P₂.choice.cut < y 1
      linarith [(abs_lt.mp (show |y 1 - L| < L / 2 + 4 from hy)).1]
  -- Exact formulas for `u_1` and `u_2` in terms of `J1_log` and `J2_log`
  have hu1_eq : ∀ y : PlaneCoord, |y 1| < L / 2 + 4 →
      ∀ p : Fin (A.n + (A.n + A.n)),
        u_1 y p = (Fin.addCases (fun _ => (1 : ℝ))
          (Fin.addCases (fun _ => (1 : ℝ)) (fun _ => (-1 : ℝ))) p) *
          J1_log (reflectAt false (y - !₂[0, L])) p := by
    intro y hy p
    have hmem : y - !₂[0, L] ∈ {z : PlaneCoord | |z 1 + L| < L / 2 + 4} := by
      show |(y - !₂[0, L]) 1 + L| < L / 2 + 4
      have : (y - !₂[0, L]) 1 + L = y 1 := by simp
      rw [this]; exact hy
    have hS1_o : IsOpen {z : PlaneCoord | |z 1 + L| < L / 2 + 4} :=
      isOpen_lt (((EuclideanSpace.proj (1 : Fin 2)).continuous.add continuous_const).abs) continuous_const
    have hdiff_log1 : DifferentiableAt ℝ (m₁.stage.map.logAt false A) (reflectAt false (y - !₂[0, L])) := by
      have hmem_e : reflectAt false (y - !₂[0, L]) ∈ endStrip P₁.choice.cut := by
        show P₁.choice.cut < (reflectAt false (y - !₂[0, L])) 1
        have : (reflectAt false (y - !₂[0, L])) 1 = L - y 1 := by simp [reflectAt, planeDir]; ring
        rw [this]; linarith [(abs_lt.mp hy).2]
      exact (hcd1.contDiffAt ((isOpen_endStrip P₁.choice.cut).mem_nhds hmem_e)).differentiableAt (by norm_num)
    have hfd_comp : fderiv ℝ (fun z => A.log (z 0 : FloerTime) (m₁.stage.includeData.1.raw.liftMap z))
        (y - !₂[0, L]) =
        (fderiv ℝ (m₁.stage.map.logAt false A) (reflectAt false (y - !₂[0, L]))).comp
          (FloerBridge.reflIso false).toContinuousLinearEquiv.toContinuousLinearMap := by
      have heq : (fun z => A.log (z 0 : FloerTime) (m₁.stage.includeData.1.raw.liftMap z)) =
          fun z => m₁.stage.map.logAt false A ((FloerBridge.reflIso false).toContinuousLinearEquiv z) :=
        funext fun z => by rw [hlog1_eq, href_apply]
      rw [heq, ← href_apply (y - !₂[0, L])]
      exact ((href_apply (y - !₂[0, L]) ▸ hdiff_log1).hasFDerivAt.comp (y - !₂[0, L])
        (FloerBridge.reflIso false).toContinuousLinearEquiv.hasFDerivAt).fderiv
    have hr0 : (FloerBridge.reflIso false).toContinuousLinearEquiv (planeDir 0) = planeDir 0 := by
      rw [href_apply]; ext i; fin_cases i <;> simp [reflectAt, planeDir]
    have hr1 : (FloerBridge.reflIso false).toContinuousLinearEquiv (planeDir 1) = -(planeDir 1) := by
      rw [href_apply]; ext i; fin_cases i <;> simp [reflectAt, planeDir] <;> norm_num
    induction p using Fin.addCases with
    | left i =>
      simp only [u_1, J1_log, Fin.append_left, Fin.addCases_left, one_mul]
      have h0 : ((y - !₂[0, L]) 0 : FloerTime) = (y 0 : FloerTime) := by congr 1; simp
      rw [← h0, hlog1_eq]
    | right q =>
      induction q using Fin.addCases with
      | left i =>
        simp only [u_1, J1_log, Fin.append_right, Fin.append_left, Fin.addCases_right,
          Fin.addCases_left, one_mul]
        rw [hfd_comp, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hr0]
      | right i =>
        simp only [u_1, J1_log, Fin.append_right, Fin.addCases_right]
        rw [hfd_comp, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hr1, map_neg]
        simp
  have hu2_eq : ∀ y : PlaneCoord, |y 1| < L / 2 + 4 → u_2 y = J2_log (y + !₂[0, L]) := fun y _ => by
    ext p
    have h0 : ((y + !₂[0, L]) 0 : FloerTime) = (y 0 : FloerTime) := by congr 1; simp
    induction p using Fin.addCases with
    | left i =>
      simp only [u_2, J2_log, Fin.append_left, ← h0, hlog2_eq]
    | right q =>
      induction q using Fin.addCases with
      | left i =>
        simp only [u_2, J2_log, Fin.append_right, Fin.append_left]
        have heq : (fun z => A.log (z 0 : FloerTime) (m₂.stage.includeData.1.raw.liftMap z)) =
            m₂.stage.map.logAt true A := funext hlog2_eq
        rw [heq]
      | right i =>
        simp only [u_2, J2_log, Fin.append_right]
        have heq : (fun z => A.log (z 0 : FloerTime) (m₂.stage.includeData.1.raw.liftMap z)) =
            m₂.stage.map.logAt true A := funext hlog2_eq
        rw [heq]
  -- Box-level `C⁰(U0_u)` and `W^{k-1,2}(U0_u)` bounds for `u_1` and `u_2` on any `|s_k| ≤ L / 2 + 1`
  have hu1_box : ∀ s_k : ℝ, |s_k| ≤ L / 2 + 1 →
      ContinuousOn (fun y => u_1 (y + !₂[0, s_k])) U0_u ∧
      (∀ y ∈ U0_u, ‖u_1 (y + !₂[0, s_k])‖ ≤ C_sup * Real.exp (-δ * (L / 2 - 4)) * N1) ∧
      (∀ p, IsChartSobolev U0_u (k - 1) 2 (fun y => u_1 (y + !₂[0, s_k]) p)) ∧
      (∑ p, chartSobolevENorm U0_u (k - 1) 2 (fun y => u_1 (y + !₂[0, s_k]) p)) ≤
        ENNReal.ofReal (Real.sqrt 3 * ((A.n + (A.n + A.n) : ℕ) : ℝ) *
          Real.exp (-δ * (L / 2 - 4)) * N1) := by
    intro s_k hsk
    let s1 : ℝ := L - s_k - 1
    have hs1_lo : L / 2 - 2 ≤ s1 := by dsimp only [s1]; linarith [(abs_le.mp hsk).2]
    have hs1_cut : P₁.choice.cut + 1 ≤ s1 :=
      le_trans (by linarith [hLc1]) hs1_lo
    have href_id : ∀ y : PlaneCoord,
        reflectAt false (y + !₂[0, s_k] - !₂[0, L]) = refShift (1 / 2) y + !₂[0, s1] := fun y => by
      ext i; fin_cases i
      · simp [reflectAt, refShift_zero, planeDir]
      · simp [reflectAt, refShift_one, planeDir, s1]; ring
    have hy_wide : ∀ y ∈ U0_u, |(y + !₂[0, s_k]) 1| < L / 2 + 4 := fun y hy => by
      have h1 : (y + !₂[0, s_k]) 1 = y 1 + s_k := rfl
      rw [h1, abs_lt]; constructor <;> linarith [hy.2.2.1, hy.2.2.2, (abs_le.mp hsk).1, (abs_le.mp hsk).2]
    have hU1_sub : ∀ y ∈ U1_u, y + !₂[0, s1] ∈ endStrip P₁.choice.cut := fun y hy => by
      show P₁.choice.cut < (y + !₂[0, s1]) 1
      have : (y + !₂[0, s1]) 1 = y 1 + s1 := rfl
      rw [this]; linarith [hy.2.2.1]
    have hJ1_U1 : ContinuousOn (fun y => J1_log (y + !₂[0, s1])) U1_u :=
      hJ1_cont.comp (continuous_id.add continuous_const).continuousOn hU1_sub
    have hcont1 : ContinuousOn (fun y => u_1 (y + !₂[0, s_k])) U0_u := by
      refine continuousOn_pi.2 fun p => ?_
      have hcont_p : ContinuousOn (fun y =>
          (Fin.addCases (fun _ => (1 : ℝ))
            (Fin.addCases (fun _ => (1 : ℝ)) (fun _ => (-1 : ℝ))) p) *
            J1_log (refShift (1 / 2) y + !₂[0, s1]) p) U0_u :=
        continuousOn_const.mul ((continuous_apply p).comp_continuousOn
          (hJ1_cont.comp ((refShiftIso (1 / 2)).continuous.add continuous_const).continuousOn
            fun y hy => by
              show P₁.choice.cut < (refShift (1 / 2) y + !₂[0, s1]) 1
              have : (refShift (1 / 2) y + !₂[0, s1]) 1 = (1 - y 1) + s1 := by
                simp [refShift_one]
              rw [this]; linarith [hy.2.2.2]))
      exact hcont_p.congr fun y hy => by rw [hu1_eq _ (hy_wide y hy) p, href_id y]
    have hsup1 : ∀ y ∈ U0_u, ‖u_1 (y + !₂[0, s_k])‖ ≤ C_sup * Real.exp (-δ * (L / 2 - 4)) * N1 := by
      intro y hy
      have hy_ref : refShift (1 / 2) y ∈ U0_u := by rw [← U0_u_refShift_half]; exact ⟨y, hy, rfl⟩
      have hbd := hsup hδ_nn hJ1_tail s1 hs1_cut hJ1_U1 (refShift (1 / 2) y) hy_ref
      have hexp : Real.exp (-δ * (s1 - 1)) ≤ Real.exp (-δ * (L / 2 - 4)) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have hnorm_eq : ‖u_1 (y + !₂[0, s_k])‖ ≤ ‖J1_log (refShift (1 / 2) y + !₂[0, s1])‖ := by
        rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
        intro p
        rw [hu1_eq _ (hy_wide y hy) p, href_id y, norm_mul]
        have hsgn : ‖Fin.addCases (motive := fun _ => ℝ) (fun _ => (1 : ℝ))
            (Fin.addCases (motive := fun _ => ℝ) (fun _ => (1 : ℝ)) (fun _ => (-1 : ℝ))) p‖ = 1 := by
          simp only [Fin.addCases]; split_ifs <;> norm_num
        rw [hsgn, one_mul]
        exact norm_le_pi_norm _ p
      exact hnorm_eq.trans (hbd.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hexp hCsup_pos.le) hN1_nn))
    have hbox := unitBox_enorm_le_exp_real hδ_nn hJ1_tail s1 hs1_cut
    have hsob1 : ∀ p, IsChartSobolev U0_u (k - 1) 2 (fun y => u_1 (y + !₂[0, s_k]) p) ∧
        chartSobolevENorm U0_u (k - 1) 2 (fun y => u_1 (y + !₂[0, s_k]) p) =
          chartSobolevENorm U0_u (k - 1) 2 (fun y => J1_log (y + !₂[0, s1]) p) := by
      intro p
      have hae : (fun y => u_1 (y + !₂[0, s_k]) p) =ᵐ[volume.restrict U0_u]
          fun y => (Fin.addCases (fun _ => (1 : ℝ))
            (Fin.addCases (fun _ => (1 : ℝ)) (fun _ => (-1 : ℝ))) p) *
            J1_log (refShift (1 / 2) y + !₂[0, s1]) p := by
        filter_upwards [ae_restrict_mem isOpen_U0_u.measurableSet] with y hy
        rw [hu1_eq _ (hy_wide y hy) p, href_id y]
      have href := chartSobolevENorm_comp_refShift_half isOpen_U0_u U0_u_refShift_half
        (m := k - 1) (f := fun y => J1_log (y + !₂[0, s1]) p)
      have hsob_r : IsChartSobolev U0_u (k - 1) 2 (fun y => J1_log (refShift (1 / 2) y + !₂[0, s1]) p) :=
        href.1.mpr (hbox.1 p)
      have hsgn_mul : ∀ (c : ℝ), |c| = 1 →
          IsChartSobolev U0_u (k - 1) 2 (fun y => c * J1_log (refShift (1 / 2) y + !₂[0, s1]) p) ∧
          chartSobolevENorm U0_u (k - 1) 2 (fun y => c * J1_log (refShift (1 / 2) y + !₂[0, s1]) p) =
            chartSobolevENorm U0_u (k - 1) 2 (fun y => J1_log (y + !₂[0, s1]) p) := by
        intro c hc
        refine ⟨isChartSobolev_smul_box c hsob_r, ?_⟩
        have h1 := ImplicitAtlas.Full.EL.Impl.SobolevSectionsBanach.Algebra.chartNorm_smul
          U0_u isOpen_U0_u (k - 1) 2 ⟨by norm_num, by norm_num⟩ c _ hsob_r
        have hfin1 := chartSobolevENorm_ne_top_of_isChartSobolev (isChartSobolev_smul_box c hsob_r)
        have hfin2 := chartSobolevENorm_ne_top_of_isChartSobolev hsob_r
        rw [← ENNReal.ofReal_toReal hfin1]
        change ENNReal.ofReal (chartSobolevNorm U0_u (k - 1) 2 _) = _
        rw [h1, hc, one_mul]
        exact (ENNReal.ofReal_toReal hfin2).trans href.2
      have hsgn_abs : |Fin.addCases (motive := fun _ => ℝ) (fun _ => (1 : ℝ))
          (Fin.addCases (motive := fun _ => ℝ) (fun _ => (1 : ℝ)) (fun _ => (-1 : ℝ))) p| = 1 := by
        simp only [Fin.addCases]; split_ifs <;> norm_num
      have hsm := hsgn_mul _ hsgn_abs
      refine ⟨(ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.aeInvariant U0_u isOpen_U0_u
          (k - 1) 2 ⟨by norm_num, by norm_num⟩ _ _ hae.symm hsm.1).1, ?_⟩
      rw [chartSobolevENorm_congr_ae hae, hsm.2]
    refine ⟨hcont1, hsup1, fun p => (hsob1 p).1, ?_⟩
    rw [Finset.sum_congr rfl fun p _ => (hsob1 p).2]
    refine hbox.2.trans (ENNReal.ofReal_le_ofReal ?_)
    have hexp : Real.exp (-δ * (s1 - 1)) ≤ Real.exp (-δ * (L / 2 - 4)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp (by positivity)) hN1_nn
  have hu2_box : ∀ s_k : ℝ, |s_k| ≤ L / 2 + 1 →
      ContinuousOn (fun y => u_2 (y + !₂[0, s_k])) U0_u ∧
      (∀ y ∈ U0_u, ‖u_2 (y + !₂[0, s_k])‖ ≤ C_sup * Real.exp (-δ * (L / 2 - 4)) * N2) ∧
      (∀ p, IsChartSobolev U0_u (k - 1) 2 (fun y => u_2 (y + !₂[0, s_k]) p)) ∧
      (∑ p, chartSobolevENorm U0_u (k - 1) 2 (fun y => u_2 (y + !₂[0, s_k]) p)) ≤
        ENNReal.ofReal (Real.sqrt 3 * ((A.n + (A.n + A.n) : ℕ) : ℝ) *
          Real.exp (-δ * (L / 2 - 4)) * N2) := by
    intro s_k hsk
    let s2 : ℝ := L + s_k
    have hs2_lo : L / 2 - 1 ≤ s2 := by dsimp only [s2]; linarith [(abs_le.mp hsk).1]
    have hs2_cut : P₂.choice.cut + 1 ≤ s2 :=
      le_trans (by linarith [hLc2]) hs2_lo
    have hshift_eq : ∀ y : PlaneCoord, y + !₂[0, s_k] + !₂[0, L] = y + !₂[0, s2] := fun y => by
      ext i; fin_cases i <;> simp [s2]; ring
    have hy_wide : ∀ y ∈ U0_u, |(y + !₂[0, s_k]) 1| < L / 2 + 4 := fun y hy => by
      have h1 : (y + !₂[0, s_k]) 1 = y 1 + s_k := rfl
      rw [h1, abs_lt]; constructor <;> linarith [hy.2.2.1, hy.2.2.2, (abs_le.mp hsk).1, (abs_le.mp hsk).2]
    have hU1_sub : ∀ y ∈ U1_u, y + !₂[0, s2] ∈ endStrip P₂.choice.cut := fun y hy => by
      show P₂.choice.cut < (y + !₂[0, s2]) 1
      have : (y + !₂[0, s2]) 1 = y 1 + s2 := rfl
      rw [this]; linarith [hy.2.2.1]
    have hJ2_U1 : ContinuousOn (fun y => J2_log (y + !₂[0, s2])) U1_u :=
      hJ2_cont.comp (continuous_id.add continuous_const).continuousOn hU1_sub
    have hcont2 : ContinuousOn (fun y => u_2 (y + !₂[0, s_k])) U0_u :=
      (hJ2_U1.mono fun y hy => ⟨by linarith [hy.1], by linarith [hy.2.1],
        by linarith [hy.2.2.1], by linarith [hy.2.2.2]⟩).congr fun y hy => by
        rw [hu2_eq _ (hy_wide y hy), hshift_eq y]
    have hsup2 : ∀ y ∈ U0_u, ‖u_2 (y + !₂[0, s_k])‖ ≤ C_sup * Real.exp (-δ * (L / 2 - 4)) * N2 := by
      intro y hy
      rw [hu2_eq _ (hy_wide y hy), hshift_eq y]
      have hbd := hsup hδ_nn hJ2_tail s2 hs2_cut hJ2_U1 y hy
      have hexp : Real.exp (-δ * (s2 - 1)) ≤ Real.exp (-δ * (L / 2 - 4)) :=
        Real.exp_le_exp.mpr (by nlinarith)
      exact hbd.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hexp hCsup_pos.le) hN2_nn)
    have hbox := unitBox_enorm_le_exp_real hδ_nn hJ2_tail s2 hs2_cut
    have hsob2 : ∀ p, IsChartSobolev U0_u (k - 1) 2 (fun y => u_2 (y + !₂[0, s_k]) p) ∧
        chartSobolevENorm U0_u (k - 1) 2 (fun y => u_2 (y + !₂[0, s_k]) p) =
          chartSobolevENorm U0_u (k - 1) 2 (fun y => J2_log (y + !₂[0, s2]) p) := fun p => by
      have hae : (fun y => u_2 (y + !₂[0, s_k]) p) =ᵐ[volume.restrict U0_u]
          fun y => J2_log (y + !₂[0, s2]) p := by
        filter_upwards [ae_restrict_mem isOpen_U0_u.measurableSet] with y hy
        rw [hu2_eq _ (hy_wide y hy), hshift_eq y]
      refine ⟨(ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.aeInvariant U0_u isOpen_U0_u
          (k - 1) 2 ⟨by norm_num, by norm_num⟩ _ _ hae.symm (hbox.1 p)).1,
        chartSobolevENorm_congr_ae hae⟩
    refine ⟨hcont2, hsup2, fun p => (hsob2 p).1, ?_⟩
    rw [Finset.sum_congr rfl fun p _ => (hsob2 p).2]
    refine hbox.2.trans (ENNReal.ofReal_le_ofReal ?_)
    have hexp : Real.exp (-δ * (s2 - 1)) ≤ Real.exp (-δ * (L / 2 - 4)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp (by positivity)) hN2_nn
  -- Pointwise `‖A.log (u_1)‖ ≤ ρ'` and `‖A.log (u_2)‖ ≤ ρ'` on `|y 1| < L / 2 + 1`
  have hnorm_u1_le : ∀ y : PlaneCoord, |y 1| < L / 2 + 1 →
      ‖A.log (y 0 : FloerTime) (m₁.stage.map.u ((y 0 : FloerTime), y 1 - L))‖ ≤ ρ' := by
    intro y hy
    let s_k : ℝ := y 1
    have hsk : |s_k| ≤ L / 2 + 1 := le_of_lt hy
    let y0 : PlaneCoord := !₂[Int.fract (y 0), 0]
    have hy0_U0 : y0 ∈ U0_u := by
      refine ⟨?_, ?_, by simp [y0], by simp [y0]⟩
      · simp [y0]; linarith [Int.fract_nonneg (y 0)]
      · simp [y0]; linarith [Int.fract_lt_one (y 0)]
    have h0_eq : ((y0 + !₂[0, s_k]) 0 : FloerTime) = (y 0 : FloerTime) := by
      have hfr : ((Int.fract (y 0) : ℝ) : FloerTime) = ((y 0 : ℝ) : FloerTime) :=
        QuotientAddGroup.eq.mpr ⟨⌊y 0⌋, by simp only [zsmul_eq_mul, mul_one, Int.fract]; ring⟩
      simpa [y0] using hfr
    have h1_eq : (y0 + !₂[0, s_k]) 1 = y 1 := by simp [y0, s_k]
    have hbd := (hu1_box s_k hsk).2.1 y0 hy0_U0
    have hle_u1 : ‖A.log (y 0 : FloerTime) (m₁.stage.map.u ((y 0 : FloerTime), y 1 - L))‖ ≤
        ‖u_1 (y0 + !₂[0, s_k])‖ := by
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro i
      have hi : u_1 (y0 + !₂[0, s_k]) (Fin.castAdd (A.n + A.n) i) =
          A.log (y 0 : FloerTime) (m₁.stage.map.u ((y 0 : FloerTime), y 1 - L)) i := by
        have hsub0 : ((y0 + !₂[0, s_k] - !₂[0, L]) 0 : FloerTime) = (y 0 : FloerTime) := by
          simpa using h0_eq
        have hsub1 : (y0 + !₂[0, s_k] - !₂[0, L]) 1 = y 1 - L := by simp [y0, s_k]
        simp only [u_1, Fin.append_left, FloerCylinderInput.liftMap, FloerCylinderMap.outward,
          ↓reduceIte, h0_eq, hsub0, hsub1]; rfl
      rw [← hi]; exact norm_le_pi_norm _ _
    have hM_le : C_sup * Real.exp (-δ * (L / 2 - 4)) * N1 ≤
        M_sup * Real.exp (-δ * (L / 2 - 4)) := by
      rw [mul_right_comm]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      dsimp only [M_sup]
      have h1 : C_sup * N1 ≤ C_sup * (N1 + N2 + 1) :=
        mul_le_mul_of_nonneg_left (by linarith [hN2_nn]) hCsup_pos.le
      have h2 : 1 * (C_sup * (N1 + N2 + 1)) ≤ (3 * B_st + 2) * (C_sup * (N1 + N2 + 1)) :=
        mul_le_mul_of_nonneg_right (by linarith [hBst_pos]) (by positivity)
      linarith
    exact hle_u1.trans (hbd.trans (hM_le.trans (hL_exp.2 L hLexp)))
  have hnorm_u2_le : ∀ y : PlaneCoord, |y 1| < L / 2 + 1 →
      ‖A.log (y 0 : FloerTime) (m₂.stage.map.u ((y 0 : FloerTime), y 1 + L))‖ ≤ ρ' := by
    intro y hy
    let s_k : ℝ := y 1
    have hsk : |s_k| ≤ L / 2 + 1 := le_of_lt hy
    let y0 : PlaneCoord := !₂[Int.fract (y 0), 0]
    have hy0_U0 : y0 ∈ U0_u := by
      refine ⟨?_, ?_, by simp [y0], by simp [y0]⟩
      · simp [y0]; linarith [Int.fract_nonneg (y 0)]
      · simp [y0]; linarith [Int.fract_lt_one (y 0)]
    have h0_eq : ((y0 + !₂[0, s_k]) 0 : FloerTime) = (y 0 : FloerTime) := by
      have hfr : ((Int.fract (y 0) : ℝ) : FloerTime) = ((y 0 : ℝ) : FloerTime) :=
        QuotientAddGroup.eq.mpr ⟨⌊y 0⌋, by simp only [zsmul_eq_mul, mul_one, Int.fract]; ring⟩
      simpa [y0] using hfr
    have hbd := (hu2_box s_k hsk).2.1 y0 hy0_U0
    have hle_u2 : ‖A.log (y 0 : FloerTime) (m₂.stage.map.u ((y 0 : FloerTime), y 1 + L))‖ ≤
        ‖u_2 (y0 + !₂[0, s_k])‖ := by
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro i
      have hi : u_2 (y0 + !₂[0, s_k]) (Fin.castAdd (A.n + A.n) i) =
          A.log (y 0 : FloerTime) (m₂.stage.map.u ((y 0 : FloerTime), y 1 + L)) i := by
        have hsub0 : ((y0 + !₂[0, s_k] + !₂[0, L]) 0 : FloerTime) = (y 0 : FloerTime) := by
          simpa using h0_eq
        have hsub1 : (y0 + !₂[0, s_k] + !₂[0, L]) 1 = y 1 + L := by simp [y0, s_k]
        simp only [u_2, Fin.append_left, FloerCylinderInput.liftMap, FloerCylinderMap.outward,
          ↓reduceIte, h0_eq, hsub0, hsub1]; rfl
      rw [← hi]; exact norm_le_pi_norm _ _
    have hM_le : C_sup * Real.exp (-δ * (L / 2 - 4)) * N2 ≤
        M_sup * Real.exp (-δ * (L / 2 - 4)) := by
      rw [mul_right_comm]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      dsimp only [M_sup]
      have h1 : C_sup * N2 ≤ C_sup * (N1 + N2 + 1) :=
        mul_le_mul_of_nonneg_left (by linarith [hN1_nn]) hCsup_pos.le
      have h2 : 1 * (C_sup * (N1 + N2 + 1)) ≤ (3 * B_st + 2) * (C_sup * (N1 + N2 + 1)) :=
        mul_le_mul_of_nonneg_right (by linarith [hBst_pos]) (by positivity)
      linarith
    exact hle_u2.trans (hbd.trans (hM_le.trans (hL_exp.2 L hLexp)))
  -- Formula for `A.log (u_g)` on `|y 1| < L / 2 + 4` (for `y 1 ∈ [-1, 1]` it's convex combo)
  have hwg_eq : ∀ y : PlaneCoord, |y 1| < L / 2 + 4 →
      d.glued.stage.map.u ((y 0 : FloerTime), y 1) ∈ A.image (y 0 : FloerTime) ∧
      A.log (y 0 : FloerTime) (d.glued.stage.includeData.1.raw.liftMap y) =
        floerStep (y 1) • A.log (y 0 : FloerTime) (m₁.stage.includeData.1.raw.liftMap (y - !₂[0, L])) +
        (1 - floerStep (y 1)) • A.log (y 0 : FloerTime) (m₂.stage.includeData.1.raw.liftMap (y + !₂[0, L])) := by
    intro y hy
    have h0_m : ((y - !₂[0, L]) 0 : FloerTime) = (y 0 : FloerTime) := by congr 1; simp
    have h0_p : ((y + !₂[0, L]) 0 : FloerTime) = (y 0 : FloerTime) := by congr 1; simp
    have h1_m : (y - !₂[0, L]) 1 = y 1 - L := rfl
    have h1_p : (y + !₂[0, L]) 1 = y 1 + L := rfl
    by_cases h1 : 1 ≤ y 1
    · have hu := hd.2.2.2.2.2.1 (y 0 : FloerTime) (y 1) h1
      have hf1 : floerStep (y 1) = 1 := floerStep_one_of_le h1
      refine ⟨hu.symm ▸ hIn1_wide y hy, ?_⟩
      simp only [FloerStage.includeData, FloerCylinderInput.liftMap, FloerCylinderMap.outward,
        ↓reduceIte, h0_m, h1_m, hu, hf1, one_smul, sub_self, zero_smul, add_zero]
    · by_cases h2 : y 1 ≤ -1
      · have hu := hd.2.2.2.2.2.2.1 (y 0 : FloerTime) (y 1) h2
        have hf0 : floerStep (y 1) = 0 := floerStep_zero_of_le h2
        refine ⟨hu.symm ▸ hIn2_wide y hy, ?_⟩
        simp only [FloerStage.includeData, FloerCylinderInput.liftMap, FloerCylinderMap.outward,
          ↓reduceIte, h0_p, h1_p, hu, hf0, zero_smul, sub_zero, one_smul, zero_add]
      · have habs1 : |y 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        have hy1 : |y 1| < L / 2 + 1 := by linarith
        have hu := hd.2.2.2.2.2.2.2 (y 0 : FloerTime) (y 1) habs1
        let v : Fin A.n → ℝ :=
          floerStep (y 1) • A.log (y 0 : FloerTime) (m₁.stage.map.u ((y 0 : FloerTime), y 1 - L)) +
          (1 - floerStep (y 1)) • A.log (y 0 : FloerTime) (m₂.stage.map.u ((y 0 : FloerTime), y 1 + L))
        have hv_norm : ‖v‖ < r_dom := by
          have h1n := hnorm_u1_le y hy1
          have h2n := hnorm_u2_le y hy1
          have hst0 := floerStep_nonneg (y 1)
          have hst1 := floerStep_le_one (y 1)
          calc ‖v‖ ≤ ‖floerStep (y 1) • A.log (y 0 : FloerTime) (m₁.stage.map.u ((y 0 : FloerTime), y 1 - L))‖ +
                ‖(1 - floerStep (y 1)) • A.log (y 0 : FloerTime) (m₂.stage.map.u ((y 0 : FloerTime), y 1 + L))‖ :=
              norm_add_le _ _
            _ = floerStep (y 1) * ‖A.log (y 0 : FloerTime) (m₁.stage.map.u ((y 0 : FloerTime), y 1 - L))‖ +
                (1 - floerStep (y 1)) * ‖A.log (y 0 : FloerTime) (m₂.stage.map.u ((y 0 : FloerTime), y 1 + L))‖ := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                abs_of_nonneg hst0, abs_of_nonneg (by linarith)]
            _ ≤ floerStep (y 1) * ρ' + (1 - floerStep (y 1)) * ρ' :=
              add_le_add (mul_le_mul_of_nonneg_left h1n hst0) (mul_le_mul_of_nonneg_left h2n (by linarith))
            _ = ρ' := by ring
            _ < r_dom := hρ'_lt_rad
        refine ⟨?_, ?_⟩
        · rw [hu.2.2]; exact (A.log_exp (y 0 : FloerTime) v (hr_dom _ v hv_norm)).1
        · simp only [FloerStage.includeData, FloerCylinderInput.liftMap, FloerCylinderMap.outward,
            ↓reduceIte, h0_m, h0_p, h1_m, h1_p]
          rw [hu.2.2]
          exact (A.log_exp (y 0 : FloerTime) v (hr_dom _ v hv_norm)).2
  -- `ContDiffOn ℝ 2` for `A.log (u_g)` on `{|y 1| < L / 2 + 4}`
  have hst_cd : ContDiff ℝ ∞ floerStep := by
    unfold floerStep
    exact Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const 2)
  have hcd3_wide : ContDiffOn ℝ 2 (fun y : PlaneCoord =>
      A.log (y 0 : FloerTime) (d.glued.stage.includeData.1.raw.liftMap y))
      {y : PlaneCoord | |y 1| < L / 2 + 4} := by
    let w1s : PlaneCoord → Fin A.n → ℝ := fun y =>
      A.log (y 0 : FloerTime) (m₁.stage.includeData.1.raw.liftMap (y - !₂[0, L]))
    let w2s : PlaneCoord → Fin A.n → ℝ := fun y =>
      A.log (y 0 : FloerTime) (m₂.stage.includeData.1.raw.liftMap (y + !₂[0, L]))
    have hw1s_cd : ContDiffOn ℝ 2 w1s {y : PlaneCoord | |y 1| < L / 2 + 4} := by
      have heq : w1s = fun y => A.log ((y - !₂[0, L]) 0 : FloerTime)
          (m₁.stage.includeData.1.raw.liftMap (y - !₂[0, L])) := funext fun y => by
        have h0 : ((y - !₂[0, L]) 0 : FloerTime) = (y 0 : FloerTime) := by congr 1; simp
        simp [w1s, h0]
      rw [heq]
      exact hcd1_S.comp (contDiff_id.sub contDiff_const).contDiffOn fun y hy => by
        show |(y - !₂[0, L]) 1 + L| < L / 2 + 4
        have : (y - !₂[0, L]) 1 + L = y 1 := by simp
        rw [this]; exact hy
    have hw2s_cd : ContDiffOn ℝ 2 w2s {y : PlaneCoord | |y 1| < L / 2 + 4} := by
      have heq : w2s = fun y => A.log ((y + !₂[0, L]) 0 : FloerTime)
          (m₂.stage.includeData.1.raw.liftMap (y + !₂[0, L])) := funext fun y => by
        have h0 : ((y + !₂[0, L]) 0 : FloerTime) = (y 0 : FloerTime) := by congr 1; simp
        simp [w2s, h0]
      rw [heq]
      exact hcd2_S.comp (contDiff_id.add contDiff_const).contDiffOn fun y hy => by
        show |(y + !₂[0, L]) 1 - L| < L / 2 + 4
        have : (y + !₂[0, L]) 1 - L = y 1 := by simp
        rw [this]; exact hy
    have hst_y : ContDiffOn ℝ 2 (fun y : PlaneCoord => floerStep (y 1))
        {y : PlaneCoord | |y 1| < L / 2 + 4} :=
      (hst_cd.comp (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff).of_le
        (WithTop.coe_le_coe.mpr le_top) |>.contDiffOn
    have hcombo : ContDiffOn ℝ 2
        (fun y => floerStep (y 1) • w1s y + (1 - floerStep (y 1)) • w2s y)
        {y : PlaneCoord | |y 1| < L / 2 + 4} :=
      (hst_y.smul hw1s_cd).add ((contDiffOn_const.sub hst_y).smul hw2s_cd)
    exact hcombo.congr fun y hy => (hwg_eq y hy).2
  -- Express `u_g` in terms of `u_1`, `u_2`, `floerStep`, `1 - floerStep`, `deriv floerStep` on `|y 1| < L / 2 + 4`
  have hug_eq : ∀ y : PlaneCoord, |y 1| < L / 2 + 4 →
      ∀ p : Fin (A.n + (A.n + A.n)),
        u_g y p =
          Fin.addCases
            (fun i => floerStep (y 1) * u_1 y (Fin.castAdd (A.n + A.n) i) +
              (1 - floerStep (y 1)) * u_2 y (Fin.castAdd (A.n + A.n) i))
            (Fin.addCases
              (fun i => floerStep (y 1) * u_1 y (Fin.natAdd A.n (Fin.castAdd A.n i)) +
                (1 - floerStep (y 1)) * u_2 y (Fin.natAdd A.n (Fin.castAdd A.n i)))
              (fun i => floerStep (y 1) * u_1 y (Fin.natAdd A.n (Fin.natAdd A.n i)) +
                (1 - floerStep (y 1)) * u_2 y (Fin.natAdd A.n (Fin.natAdd A.n i)) +
                deriv floerStep (y 1) * u_1 y (Fin.castAdd (A.n + A.n) i) -
                deriv floerStep (y 1) * u_2 y (Fin.castAdd (A.n + A.n) i))) p := by
    intro y hy p
    have hOpen_w : IsOpen {z : PlaneCoord | |z 1| < L / 2 + 4} :=
      isOpen_lt (EuclideanSpace.proj (1 : Fin 2)).continuous.abs continuous_const
    let w1s : PlaneCoord → Fin A.n → ℝ := fun z =>
      A.log (z 0 : FloerTime) (m₁.stage.includeData.1.raw.liftMap (z - !₂[0, L]))
    let w2s : PlaneCoord → Fin A.n → ℝ := fun z =>
      A.log (z 0 : FloerTime) (m₂.stage.includeData.1.raw.liftMap (z + !₂[0, L]))
    have hdiff1 : DifferentiableAt ℝ (fun z => A.log (z 0 : FloerTime) (m₁.stage.includeData.1.raw.liftMap z))
        (y - !₂[0, L]) := by
      have hS1_o : IsOpen {z : PlaneCoord | |z 1 + L| < L / 2 + 4} :=
        isOpen_lt (((EuclideanSpace.proj (1 : Fin 2)).continuous.add continuous_const).abs) continuous_const
      have hmem : y - !₂[0, L] ∈ {z : PlaneCoord | |z 1 + L| < L / 2 + 4} := by
        show |(y - !₂[0, L]) 1 + L| < L / 2 + 4
        have : (y - !₂[0, L]) 1 + L = y 1 := by simp
        rw [this]; exact hy
      exact (hcd1_S.contDiffAt (hS1_o.mem_nhds hmem)).differentiableAt (by norm_num)
    have hdiff2 : DifferentiableAt ℝ (fun z => A.log (z 0 : FloerTime) (m₂.stage.includeData.1.raw.liftMap z))
        (y + !₂[0, L]) := by
      have hS2_o : IsOpen {z : PlaneCoord | |z 1 - L| < L / 2 + 4} :=
        isOpen_lt (((EuclideanSpace.proj (1 : Fin 2)).continuous.sub continuous_const).abs) continuous_const
      have hmem : y + !₂[0, L] ∈ {z : PlaneCoord | |z 1 - L| < L / 2 + 4} := by
        show |(y + !₂[0, L]) 1 - L| < L / 2 + 4
        have : (y + !₂[0, L]) 1 - L = y 1 := by simp
        rw [this]; exact hy
      exact (hcd2_S.contDiffAt (hS2_o.mem_nhds hmem)).differentiableAt (by norm_num)
    have hw1_fd : ∀ d_dir : Fin 2, fderiv ℝ w1s y (planeDir d_dir) =
        fderiv ℝ (fun z => A.log (z 0 : FloerTime) (m₁.stage.includeData.1.raw.liftMap z))
          (y - !₂[0, L]) (planeDir d_dir) := fun d_dir => by
      have heq : w1s = (fun z => A.log (z 0 : FloerTime) (m₁.stage.includeData.1.raw.liftMap z)) ∘
          (fun z => z - !₂[0, L]) := funext fun z => by
        have h0 : ((z - !₂[0, L]) 0 : FloerTime) = (z 0 : FloerTime) := by congr 1; simp
        simp [w1s, h0]
      have hfd : fderiv ℝ w1s y =
          fderiv ℝ (fun z => A.log (z 0 : FloerTime) (m₁.stage.includeData.1.raw.liftMap z))
            (y - !₂[0, L]) := by
        rw [heq]
        have h1 := hdiff1.hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const !₂[0, L])
        simpa [ContinuousLinearMap.comp_id] using h1.fderiv
      rw [hfd]
    have hw2_fd : ∀ d_dir : Fin 2, fderiv ℝ w2s y (planeDir d_dir) =
        fderiv ℝ (fun z => A.log (z 0 : FloerTime) (m₂.stage.includeData.1.raw.liftMap z))
          (y + !₂[0, L]) (planeDir d_dir) := fun d_dir => by
      have heq : w2s = (fun z => A.log (z 0 : FloerTime) (m₂.stage.includeData.1.raw.liftMap z)) ∘
          (fun z => z + !₂[0, L]) := funext fun z => by
        have h0 : ((z + !₂[0, L]) 0 : FloerTime) = (z 0 : FloerTime) := by congr 1; simp
        simp [w2s, h0]
      have hfd : fderiv ℝ w2s y =
          fderiv ℝ (fun z => A.log (z 0 : FloerTime) (m₂.stage.includeData.1.raw.liftMap z))
            (y + !₂[0, L]) := by
        rw [heq]
        have h1 := hdiff2.hasFDerivAt.comp y ((hasFDerivAt_id y).add_const !₂[0, L])
        simpa [ContinuousLinearMap.comp_id] using h1.fderiv
      rw [hfd]
    have hd1 : DifferentiableAt ℝ w1s y := by
      have heq : w1s = fun z => A.log ((z - !₂[0, L]) 0 : FloerTime)
          (m₁.stage.includeData.1.raw.liftMap (z - !₂[0, L])) := funext fun z => by
        have h0 : ((z - !₂[0, L]) 0 : FloerTime) = (z 0 : FloerTime) := by congr 1; simp
        simp [w1s, h0]
      rw [heq]
      exact hdiff1.comp y (differentiableAt_id.sub (differentiableAt_const _))
    have hd2 : DifferentiableAt ℝ w2s y := by
      have heq : w2s = fun z => A.log ((z + !₂[0, L]) 0 : FloerTime)
          (m₂.stage.includeData.1.raw.liftMap (z + !₂[0, L])) := funext fun z => by
        have h0 : ((z + !₂[0, L]) 0 : FloerTime) = (z 0 : FloerTime) := by congr 1; simp
        simp [w2s, h0]
      rw [heq]
      exact hdiff2.comp y (differentiableAt_id.add (differentiableAt_const _))
    have hst_hd : HasFDerivAt (fun z : PlaneCoord => floerStep (z 1))
        ((deriv floerStep (y 1)) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) y := by
      have h1 : HasDerivAt floerStep (deriv floerStep (y 1)) (y 1) :=
        (hst_cd.differentiable (by simp) _).hasDerivAt
      have h2 := h1.comp_hasFDerivAt y (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
      simpa using h2
    have h1mst_hd : HasFDerivAt (fun z : PlaneCoord => 1 - floerStep (z 1))
        (-(deriv floerStep (y 1)) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) y := by
      have h := (hasFDerivAt_const (1 : ℝ) y).sub hst_hd
      simpa [neg_smul] using h
    have hwg_ev : (fun z => A.log (z 0 : FloerTime) (d.glued.stage.includeData.1.raw.liftMap z)) =ᶠ[𝓝 y]
        fun z => floerStep (z 1) • w1s z + (1 - floerStep (z 1)) • w2s z :=
      Filter.eventuallyEq_of_mem (hOpen_w.mem_nhds hy) fun z hz => (hwg_eq z hz).2
    have hwg_fd : ∀ v : PlaneCoord,
        fderiv ℝ (fun z => A.log (z 0 : FloerTime) (d.glued.stage.includeData.1.raw.liftMap z)) y v =
          floerStep (y 1) • fderiv ℝ w1s y v + (1 - floerStep (y 1)) • fderiv ℝ w2s y v +
          (deriv floerStep (y 1) * v 1) • (w1s y - w2s y) := fun v => by
      have hcomb := (hst_hd.smul hd1.hasFDerivAt).add (h1mst_hd.smul hd2.hasFDerivAt)
      rw [hwg_ev.fderiv_eq, hcomb.fderiv]
      have hproj : (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) v = v 1 := rfl
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.smul_apply, ContinuousLinearMap.neg_apply,
        hproj, smul_eq_mul, neg_smul, smul_sub]
      module
    induction p using Fin.addCases with
    | left i =>
      simp only [u_g, u_1, u_2, Fin.append_left, Fin.addCases_left]
      exact congrFun (hwg_eq y hy).2 i
    | right q =>
      induction q using Fin.addCases with
      | left i =>
        simp only [u_g, u_1, u_2, Fin.append_right, Fin.append_left, Fin.addCases_right,
          Fin.addCases_left]
        have hv1 : (planeDir 0 : PlaneCoord) 1 = 0 := by simp [planeDir]
        have h := congrFun (hwg_fd (planeDir 0)) i
        rw [hv1, mul_zero, zero_smul, add_zero, hw1_fd 0, hw2_fd 0] at h
        exact h
      | right i =>
        simp only [u_g, u_1, u_2, Fin.append_right, Fin.append_left, Fin.addCases_right]
        have hv1 : (planeDir 1 : PlaneCoord) 1 = 1 := by simp [planeDir]
        have h := congrFun (hwg_fd (planeDir 1)) i
        rw [hv1, mul_one, hw1_fd 1, hw2_fd 1] at h
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, w1s, w2s] at h
        linarith
  -- Assemble all 7 conclusions
  refine ⟨fun y hy => ⟨hIn1_wide y (by linarith), (hnorm_u1_le y hy).trans hρ'_le_ρ⟩,
    fun y hy => ⟨hIn2_wide y (by linarith), (hnorm_u2_le y hy).trans hρ'_le_ρ⟩,
    fun y hy => ?_,
    hcd1_S.mono fun y hy => by show |y 1 + L| < L / 2 + 4; linarith [show |y 1 + L| < L / 2 + 1 from hy],
    hcd2_S.mono fun y hy => by show |y 1 - L| < L / 2 + 4; linarith [show |y 1 - L| < L / 2 + 1 from hy],
    hcd3_wide.mono fun y hy => by show |y 1| < L / 2 + 4; linarith [show |y 1| < L / 2 + 1 from hy],
    fun s_k hsk => ?_⟩
  · have hwg := hwg_eq y (by linarith)
    refine ⟨hwg.1, ?_⟩
    have h0_m : ((y - !₂[0, L]) 0 : FloerTime) = (y 0 : FloerTime) := by congr 1; simp
    have h0_p : ((y + !₂[0, L]) 0 : FloerTime) = (y 0 : FloerTime) := by congr 1; simp
    have h1_m : (y - !₂[0, L]) 1 = y 1 - L := rfl
    have h1_p : (y + !₂[0, L]) 1 = y 1 + L := rfl
    have hst0 := floerStep_nonneg (y 1)
    have hst1 := floerStep_le_one (y 1)
    change ‖A.log (y 0 : FloerTime) (d.glued.stage.includeData.1.raw.liftMap y)‖ ≤ ρ
    rw [hwg.2]
    calc ‖floerStep (y 1) • A.log (y 0 : FloerTime) (m₁.stage.includeData.1.raw.liftMap (y - !₂[0, L])) +
          (1 - floerStep (y 1)) • A.log (y 0 : FloerTime) (m₂.stage.includeData.1.raw.liftMap (y + !₂[0, L]))‖
        ≤ floerStep (y 1) * ‖A.log (y 0 : FloerTime) (m₁.stage.map.u ((y 0 : FloerTime), y 1 - L))‖ +
          (1 - floerStep (y 1)) * ‖A.log (y 0 : FloerTime) (m₂.stage.map.u ((y 0 : FloerTime), y 1 + L))‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg hst0, abs_of_nonneg (by linarith)]
          simp only [FloerCylinderInput.liftMap, FloerCylinderMap.outward, ↓reduceIte,
            h0_m, h0_p, h1_m, h1_p]; exact le_rfl
      _ ≤ floerStep (y 1) * ρ' + (1 - floerStep (y 1)) * ρ' :=
          add_le_add (mul_le_mul_of_nonneg_left (hnorm_u1_le y hy) hst0)
            (mul_le_mul_of_nonneg_left (hnorm_u2_le y hy) (by linarith))
      _ = ρ' := by ring
      _ ≤ ρ := hρ'_le_ρ
  · obtain ⟨hc1, hsup1, hsob1, hsum1⟩ := hu1_box s_k hsk
    obtain ⟨hc2, hsup2, hsob2, hsum2⟩ := hu2_box s_k hsk
    have hy_wide : ∀ y ∈ U0_u, |(y + !₂[0, s_k]) 1| < L / 2 + 4 := fun y hy => by
      have h1 : (y + !₂[0, s_k]) 1 = y 1 + s_k := rfl
      rw [h1, abs_lt]; constructor <;> linarith [hy.2.2.1, hy.2.2.2, (abs_le.mp hsk).1, (abs_le.mp hsk).2]
    have hc_g : ContinuousOn (fun y => u_g (y + !₂[0, s_k])) U0_u := by
      have hst_c : Continuous (fun y : PlaneCoord => floerStep ((y + !₂[0, s_k]) 1)) :=
        hst_cd.continuous.comp ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp
          (continuous_id.add continuous_const))
      have hdst_c : Continuous (fun y : PlaneCoord => deriv floerStep ((y + !₂[0, s_k]) 1)) :=
        ((contDiff_infty_iff_deriv.mp hst_cd).2.continuous).comp
          ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp (continuous_id.add continuous_const))
      refine continuousOn_pi.2 fun p => ?_
      induction p using Fin.addCases with
      | left i =>
        refine ((hst_c.continuousOn.mul ((continuous_apply _).comp_continuousOn hc1)).add
          ((continuousOn_const.sub hst_c.continuousOn).mul
            ((continuous_apply _).comp_continuousOn hc2))).congr fun y hy => by
          simpa using (hug_eq _ (hy_wide y hy) (Fin.castAdd (A.n + A.n) i))
      | right q =>
        induction q using Fin.addCases with
        | left i =>
          refine ((hst_c.continuousOn.mul ((continuous_apply _).comp_continuousOn hc1)).add
            ((continuousOn_const.sub hst_c.continuousOn).mul
              ((continuous_apply _).comp_continuousOn hc2))).congr fun y hy => by
            simpa using (hug_eq _ (hy_wide y hy) (Fin.natAdd A.n (Fin.castAdd A.n i)))
        | right i =>
          refine ((((hst_c.continuousOn.mul
              ((continuous_apply (Fin.natAdd A.n (Fin.natAdd A.n i))).comp_continuousOn hc1)).add
            ((continuousOn_const.sub hst_c.continuousOn).mul
              ((continuous_apply (Fin.natAdd A.n (Fin.natAdd A.n i))).comp_continuousOn hc2))).add
            (hdst_c.continuousOn.mul
              ((continuous_apply (Fin.castAdd (A.n + A.n) i)).comp_continuousOn hc1))).sub
            (hdst_c.continuousOn.mul
              ((continuous_apply (Fin.castAdd (A.n + A.n) i)).comp_continuousOn hc2))).congr
            fun y hy => by
              have h := hug_eq _ (hy_wide y hy) (Fin.natAdd A.n (Fin.natAdd A.n i))
              simpa only [Fin.addCases_right] using h
    have hsup1_ρ : ∀ y ∈ U0_u, ‖u_1 (y + !₂[0, s_k])‖ ≤ ρ := fun y hy => by
      have h1 := hsup1 y hy
      have hM : C_sup * Real.exp (-δ * (L / 2 - 4)) * N1 ≤ M_sup * Real.exp (-δ * (L / 2 - 4)) := by
        rw [mul_right_comm]
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        dsimp only [M_sup]
        have ha : C_sup * N1 ≤ C_sup * (N1 + N2 + 1) :=
          mul_le_mul_of_nonneg_left (by linarith [hN2_nn]) hCsup_pos.le
        have hb : 1 * (C_sup * (N1 + N2 + 1)) ≤ (3 * B_st + 2) * (C_sup * (N1 + N2 + 1)) :=
          mul_le_mul_of_nonneg_right (by linarith [hBst_pos]) (by positivity)
        linarith
      exact h1.trans (hM.trans ((hL_exp.2 L hLexp).trans hρ'_le_ρ))
    have hsup2_ρ : ∀ y ∈ U0_u, ‖u_2 (y + !₂[0, s_k])‖ ≤ ρ := fun y hy => by
      have h2 := hsup2 y hy
      have hM : C_sup * Real.exp (-δ * (L / 2 - 4)) * N2 ≤ M_sup * Real.exp (-δ * (L / 2 - 4)) := by
        rw [mul_right_comm]
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        dsimp only [M_sup]
        have ha : C_sup * N2 ≤ C_sup * (N1 + N2 + 1) :=
          mul_le_mul_of_nonneg_left (by linarith [hN1_nn]) hCsup_pos.le
        have hb : 1 * (C_sup * (N1 + N2 + 1)) ≤ (3 * B_st + 2) * (C_sup * (N1 + N2 + 1)) :=
          mul_le_mul_of_nonneg_right (by linarith [hBst_pos]) (by positivity)
        linarith
      exact h2.trans (hM.trans ((hL_exp.2 L hLexp).trans hρ'_le_ρ))
    have hsupg_ρ : ∀ y ∈ U0_u, ‖u_g (y + !₂[0, s_k])‖ ≤ ρ := fun y hy => by
      have h1 := hsup1 y hy
      have h2 := hsup2 y hy
      have hst0 := floerStep_nonneg ((y + !₂[0, s_k]) 1)
      have hst1 := floerStep_le_one ((y + !₂[0, s_k]) 1)
      have hdst : |deriv floerStep ((y + !₂[0, s_k]) 1)| ≤ B_st := by
        have h := (hBst s_k 0 (Nat.zero_le _) (y 1)).2.2
        simpa [iteratedDeriv_zero] using h
      have hle : ‖u_g (y + !₂[0, s_k])‖ ≤ (1 + B_st) * (‖u_1 (y + !₂[0, s_k])‖ + ‖u_2 (y + !₂[0, s_k])‖) := by
        rw [pi_norm_le_iff_of_nonneg (by positivity)]
        intro p
        rw [hug_eq _ (hy_wide y hy) p]
        induction p using Fin.addCases with
        | left i =>
          simp only [Fin.addCases_left, Real.norm_eq_abs]
          have a1 : |u_1 (y + !₂[0, s_k]) (Fin.castAdd (A.n + A.n) i)| ≤ ‖u_1 (y + !₂[0, s_k])‖ := by
            simpa only [Real.norm_eq_abs] using norm_le_pi_norm (u_1 (y + !₂[0, s_k])) _
          have a2 : |u_2 (y + !₂[0, s_k]) (Fin.castAdd (A.n + A.n) i)| ≤ ‖u_2 (y + !₂[0, s_k])‖ := by
            simpa only [Real.norm_eq_abs] using norm_le_pi_norm (u_2 (y + !₂[0, s_k])) _
          refine (abs_add_le _ _).trans ?_
          have h1m : 0 ≤ 1 - floerStep ((y + !₂[0, s_k]) 1) := by linarith
          rw [abs_mul, abs_mul, abs_of_nonneg hst0, abs_of_nonneg h1m]
          nlinarith [norm_nonneg (u_1 (y + !₂[0, s_k])), norm_nonneg (u_2 (y + !₂[0, s_k])), hBst_pos]
        | right q =>
          induction q using Fin.addCases with
          | left i =>
            simp only [Fin.addCases_right, Fin.addCases_left, Real.norm_eq_abs]
            have a1 : |u_1 (y + !₂[0, s_k]) (Fin.natAdd A.n (Fin.castAdd A.n i))| ≤ ‖u_1 (y + !₂[0, s_k])‖ := by
              simpa only [Real.norm_eq_abs] using norm_le_pi_norm (u_1 (y + !₂[0, s_k])) _
            have a2 : |u_2 (y + !₂[0, s_k]) (Fin.natAdd A.n (Fin.castAdd A.n i))| ≤ ‖u_2 (y + !₂[0, s_k])‖ := by
              simpa only [Real.norm_eq_abs] using norm_le_pi_norm (u_2 (y + !₂[0, s_k])) _
            refine (abs_add_le _ _).trans ?_
            have h1m : 0 ≤ 1 - floerStep ((y + !₂[0, s_k]) 1) := by linarith
            rw [abs_mul, abs_mul, abs_of_nonneg hst0, abs_of_nonneg h1m]
            nlinarith [norm_nonneg (u_1 (y + !₂[0, s_k])), norm_nonneg (u_2 (y + !₂[0, s_k])), hBst_pos]
          | right i =>
            simp only [Fin.addCases_right, Real.norm_eq_abs]
            have a1 : |u_1 (y + !₂[0, s_k]) (Fin.natAdd A.n (Fin.natAdd A.n i))| ≤ ‖u_1 (y + !₂[0, s_k])‖ := by
              simpa only [Real.norm_eq_abs] using norm_le_pi_norm (u_1 (y + !₂[0, s_k])) _
            have a2 : |u_2 (y + !₂[0, s_k]) (Fin.natAdd A.n (Fin.natAdd A.n i))| ≤ ‖u_2 (y + !₂[0, s_k])‖ := by
              simpa only [Real.norm_eq_abs] using norm_le_pi_norm (u_2 (y + !₂[0, s_k])) _
            have b1 : |u_1 (y + !₂[0, s_k]) (Fin.castAdd (A.n + A.n) i)| ≤ ‖u_1 (y + !₂[0, s_k])‖ := by
              simpa only [Real.norm_eq_abs] using norm_le_pi_norm (u_1 (y + !₂[0, s_k])) _
            have b2 : |u_2 (y + !₂[0, s_k]) (Fin.castAdd (A.n + A.n) i)| ≤ ‖u_2 (y + !₂[0, s_k])‖ := by
              simpa only [Real.norm_eq_abs] using norm_le_pi_norm (u_2 (y + !₂[0, s_k])) _
            refine (abs_sub _ _).trans ((add_le_add_right ((abs_add_le _ _).trans
              (add_le_add_right (abs_add_le _ _) _)) _).trans ?_)
            have h1m : 0 ≤ 1 - floerStep ((y + !₂[0, s_k]) 1) := by linarith
            rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hst0, abs_of_nonneg h1m]
            have t1 : floerStep ((y + !₂[0, s_k]) 1) * |u_1 (y + !₂[0, s_k]) (Fin.natAdd A.n (Fin.natAdd A.n i))| ≤
                1 * ‖u_1 (y + !₂[0, s_k])‖ :=
              mul_le_mul hst1 a1 (abs_nonneg _) zero_le_one
            have t2 : (1 - floerStep ((y + !₂[0, s_k]) 1)) * |u_2 (y + !₂[0, s_k]) (Fin.natAdd A.n (Fin.natAdd A.n i))| ≤
                1 * ‖u_2 (y + !₂[0, s_k])‖ :=
              mul_le_mul (by linarith) a2 (abs_nonneg _) zero_le_one
            have t3 : |deriv floerStep ((y + !₂[0, s_k]) 1)| * |u_1 (y + !₂[0, s_k]) (Fin.castAdd (A.n + A.n) i)| ≤
                B_st * ‖u_1 (y + !₂[0, s_k])‖ :=
              mul_le_mul hdst b1 (abs_nonneg _) hBst_pos.le
            have t4 : |deriv floerStep ((y + !₂[0, s_k]) 1)| * |u_2 (y + !₂[0, s_k]) (Fin.castAdd (A.n + A.n) i)| ≤
                B_st * ‖u_2 (y + !₂[0, s_k])‖ :=
              mul_le_mul hdst b2 (abs_nonneg _) hBst_pos.le
            linarith
      have hM : (1 + B_st) * (C_sup * Real.exp (-δ * (L / 2 - 4)) * N1 +
          C_sup * Real.exp (-δ * (L / 2 - 4)) * N2) ≤ M_sup * Real.exp (-δ * (L / 2 - 4)) := by
        have hfac : (1 + B_st) * (C_sup * Real.exp (-δ * (L / 2 - 4)) * N1 +
            C_sup * Real.exp (-δ * (L / 2 - 4)) * N2) =
            ((1 + B_st) * C_sup * (N1 + N2)) * Real.exp (-δ * (L / 2 - 4)) := by ring
        rw [hfac]
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        dsimp only [M_sup]
        have ha : (1 + B_st) * C_sup * (N1 + N2) ≤ (1 + B_st) * C_sup * (N1 + N2 + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have hb : (1 + B_st) * (C_sup * (N1 + N2 + 1)) ≤ (3 * B_st + 2) * (C_sup * (N1 + N2 + 1)) :=
          mul_le_mul_of_nonneg_right (by linarith [hBst_pos]) (by positivity)
        linarith
      exact hle.trans ((mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)).trans
        (hM.trans ((hL_exp.2 L hLexp).trans hρ'_le_ρ)))
    -- Sobolev `W^{k-1,2}(U0_u)` bound for `u_g`
    have hsum_g : (∑ p, chartSobolevENorm U0_u (k - 1) 2 (fun y => u_g (y + !₂[0, s_k]) p)) ≤
        ENNReal.ofReal (C_u * Real.exp (-δ * (L / 2 - 4))) := by
      have hst_cd_sh : ContDiff ℝ ∞ (fun x => floerStep (x + s_k)) :=
        hst_cd.comp (contDiff_id.add contDiff_const)
      have h1mst_cd_sh : ContDiff ℝ ∞ (fun x => 1 - floerStep (x + s_k)) :=
        contDiff_const.sub hst_cd_sh
      have hdst_cd_sh : ContDiff ℝ ∞ (fun x => deriv floerStep (x + s_k)) :=
        (contDiff_infty_iff_deriv.mp hst_cd).2.comp (contDiff_id.add contDiff_const)
      have hmul_st : ∀ {f : PlaneCoord → ℝ}, IsChartSobolev U0_u (k - 1) 2 f →
          IsChartSobolev U0_u (k - 1) 2 (fun y => floerStep (y 1 + s_k) * f y) ∧
          chartSobolevENorm U0_u (k - 1) 2 (fun y => floerStep (y 1 + s_k) * f y) ≤
            ENNReal.ofReal (c_ax * B_st) * chartSobolevENorm U0_u (k - 1) 2 f := fun {f} hf =>
        chartSobolevENorm_mul_axis_le isOpen_U0_u hst_cd_sh hBst_pos.le
          (fun r hr s => (hBst s_k r hr s).1) hf
      have hmul_1mst : ∀ {f : PlaneCoord → ℝ}, IsChartSobolev U0_u (k - 1) 2 f →
          IsChartSobolev U0_u (k - 1) 2 (fun y => (1 - floerStep (y 1 + s_k)) * f y) ∧
          chartSobolevENorm U0_u (k - 1) 2 (fun y => (1 - floerStep (y 1 + s_k)) * f y) ≤
            ENNReal.ofReal (c_ax * B_st) * chartSobolevENorm U0_u (k - 1) 2 f := fun {f} hf =>
        chartSobolevENorm_mul_axis_le isOpen_U0_u h1mst_cd_sh hBst_pos.le
          (fun r hr s => (hBst s_k r hr s).2.1) hf
      have hmul_dst : ∀ {f : PlaneCoord → ℝ}, IsChartSobolev U0_u (k - 1) 2 f →
          IsChartSobolev U0_u (k - 1) 2 (fun y => deriv floerStep (y 1 + s_k) * f y) ∧
          chartSobolevENorm U0_u (k - 1) 2 (fun y => deriv floerStep (y 1 + s_k) * f y) ≤
            ENNReal.ofReal (c_ax * B_st) * chartSobolevENorm U0_u (k - 1) 2 f := fun {f} hf =>
        chartSobolevENorm_mul_axis_le isOpen_U0_u hdst_cd_sh hBst_pos.le
          (fun r hr s => (hBst s_k r hr s).2.2) hf
      have hadd_enn : ∀ {f g : PlaneCoord → ℝ}, IsChartSobolev U0_u (k - 1) 2 f →
          IsChartSobolev U0_u (k - 1) 2 g →
          chartSobolevENorm U0_u (k - 1) 2 (fun y => f y + g y) ≤
            chartSobolevENorm U0_u (k - 1) 2 f + chartSobolevENorm U0_u (k - 1) 2 g := by
        intro f g hf hg
        have h1 := chartSobolevENorm_ne_top_of_isChartSobolev hf
        have h2 := chartSobolevENorm_ne_top_of_isChartSobolev hg
        have h3 := chartSobolevENorm_ne_top_of_isChartSobolev (isChartSobolev_add_box isOpen_U0_u hf hg)
        rw [← ENNReal.ofReal_toReal h3, ← ENNReal.ofReal_toReal h1, ← ENNReal.ofReal_toReal h2,
          ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
        exact ENNReal.ofReal_le_ofReal (chartSobolevENorm_toReal_add_le isOpen_U0_u hf hg)
      have hsub_enn : ∀ {f g : PlaneCoord → ℝ}, IsChartSobolev U0_u (k - 1) 2 f →
          IsChartSobolev U0_u (k - 1) 2 g →
          chartSobolevENorm U0_u (k - 1) 2 (fun y => f y - g y) ≤
            chartSobolevENorm U0_u (k - 1) 2 f + chartSobolevENorm U0_u (k - 1) 2 g := by
        intro f g hf hg
        have h1 := chartSobolevENorm_ne_top_of_isChartSobolev hf
        have h2 := chartSobolevENorm_ne_top_of_isChartSobolev hg
        have h3 := chartSobolevENorm_ne_top_of_isChartSobolev
          (isChartSobolev_add_box isOpen_U0_u hf (isChartSobolev_smul_box (-1) hg))
        have heq : (fun y => f y - g y) = fun y => f y + (-1 : ℝ) * g y := funext fun y => by ring
        rw [heq, ← ENNReal.ofReal_toReal h3, ← ENNReal.ofReal_toReal h1, ← ENNReal.ofReal_toReal h2,
          ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg, ← heq]
        exact ENNReal.ofReal_le_ofReal (chartSobolevENorm_toReal_sub_le isOpen_U0_u hf hg)
      have hcomp_bound : ∀ p : Fin (A.n + (A.n + A.n)),
          chartSobolevENorm U0_u (k - 1) 2 (fun y => u_g (y + !₂[0, s_k]) p) ≤
            ENNReal.ofReal (c_ax * B_st) *
              (chartSobolevENorm U0_u (k - 1) 2 (fun y => u_1 (y + !₂[0, s_k]) p) +
               chartSobolevENorm U0_u (k - 1) 2 (fun y => u_2 (y + !₂[0, s_k]) p) +
               Fin.addCases (fun _ => 0)
                 (Fin.addCases (fun _ => 0)
                   (fun i => chartSobolevENorm U0_u (k - 1) 2 (fun y => u_1 (y + !₂[0, s_k]) (Fin.castAdd (A.n + A.n) i)) +
                     chartSobolevENorm U0_u (k - 1) 2 (fun y => u_2 (y + !₂[0, s_k]) (Fin.castAdd (A.n + A.n) i)))) p) := by
        intro p
        have hae : (fun y => u_g (y + !₂[0, s_k]) p) =ᵐ[volume.restrict U0_u] fun y =>
            Fin.addCases
              (fun i => floerStep (y 1 + s_k) * u_1 (y + !₂[0, s_k]) (Fin.castAdd (A.n + A.n) i) +
                (1 - floerStep (y 1 + s_k)) * u_2 (y + !₂[0, s_k]) (Fin.castAdd (A.n + A.n) i))
              (Fin.addCases
                (fun i => floerStep (y 1 + s_k) * u_1 (y + !₂[0, s_k]) (Fin.natAdd A.n (Fin.castAdd A.n i)) +
                  (1 - floerStep (y 1 + s_k)) * u_2 (y + !₂[0, s_k]) (Fin.natAdd A.n (Fin.castAdd A.n i)))
                (fun i => floerStep (y 1 + s_k) * u_1 (y + !₂[0, s_k]) (Fin.natAdd A.n (Fin.natAdd A.n i)) +
                  (1 - floerStep (y 1 + s_k)) * u_2 (y + !₂[0, s_k]) (Fin.natAdd A.n (Fin.natAdd A.n i)) +
                  deriv floerStep (y 1 + s_k) * u_1 (y + !₂[0, s_k]) (Fin.castAdd (A.n + A.n) i) -
                  deriv floerStep (y 1 + s_k) * u_2 (y + !₂[0, s_k]) (Fin.castAdd (A.n + A.n) i))) p := by
          filter_upwards [ae_restrict_mem isOpen_U0_u.measurableSet] with y hy
          exact hug_eq _ (hy_wide y hy) p
        rw [chartSobolevENorm_congr_ae hae]
        induction p using Fin.addCases with
        | left i =>
          simp only [Fin.addCases_left, add_zero]
          have m1 := hmul_st (hsob1 (Fin.castAdd (A.n + A.n) i))
          have m2 := hmul_1mst (hsob2 (Fin.castAdd (A.n + A.n) i))
          exact (hadd_enn m1.1 m2.1).trans ((add_le_add m1.2 m2.2).trans_eq (mul_add _ _ _).symm)
        | right q =>
          induction q using Fin.addCases with
          | left i =>
            simp only [Fin.addCases_right, Fin.addCases_left, add_zero]
            have m1 := hmul_st (hsob1 (Fin.natAdd A.n (Fin.castAdd A.n i)))
            have m2 := hmul_1mst (hsob2 (Fin.natAdd A.n (Fin.castAdd A.n i)))
            exact (hadd_enn m1.1 m2.1).trans ((add_le_add m1.2 m2.2).trans_eq (mul_add _ _ _).symm)
          | right i =>
            simp only [Fin.addCases_right]
            have m1 := hmul_st (hsob1 (Fin.natAdd A.n (Fin.natAdd A.n i)))
            have m2 := hmul_1mst (hsob2 (Fin.natAdd A.n (Fin.natAdd A.n i)))
            have m3 := hmul_dst (hsob1 (Fin.castAdd (A.n + A.n) i))
            have m4 := hmul_dst (hsob2 (Fin.castAdd (A.n + A.n) i))
            have h12 := isChartSobolev_add_box isOpen_U0_u m1.1 m2.1
            have h123 := isChartSobolev_add_box isOpen_U0_u h12 m3.1
            calc chartSobolevENorm U0_u (k - 1) 2 _
                ≤ chartSobolevENorm U0_u (k - 1) 2 _ + chartSobolevENorm U0_u (k - 1) 2 _ :=
                  hsub_enn h123 m4.1
              _ ≤ (chartSobolevENorm U0_u (k - 1) 2 _ + chartSobolevENorm U0_u (k - 1) 2 _) +
                  chartSobolevENorm U0_u (k - 1) 2 _ :=
                  add_le_add_right (hadd_enn h12 m3.1) _
              _ ≤ ((chartSobolevENorm U0_u (k - 1) 2 _ + chartSobolevENorm U0_u (k - 1) 2 _) +
                  chartSobolevENorm U0_u (k - 1) 2 _) + chartSobolevENorm U0_u (k - 1) 2 _ :=
                  add_le_add_right (add_le_add_right (hadd_enn m1.1 m2.1) _) _
              _ ≤ ((ENNReal.ofReal (c_ax * B_st) * _ + ENNReal.ofReal (c_ax * B_st) * _) +
                  ENNReal.ofReal (c_ax * B_st) * _) + ENNReal.ofReal (c_ax * B_st) * _ :=
                  add_le_add (add_le_add (add_le_add m1.2 m2.2) m3.2) m4.2
              _ = _ := by ring
      have hextra : (∑ p : Fin (A.n + (A.n + A.n)),
          Fin.addCases (fun _ => (0 : ℝ≥0∞))
            (Fin.addCases (fun _ => (0 : ℝ≥0∞))
              (fun i => chartSobolevENorm U0_u (k - 1) 2 (fun y => u_1 (y + !₂[0, s_k]) (Fin.castAdd (A.n + A.n) i)) +
                chartSobolevENorm U0_u (k - 1) 2 (fun y => u_2 (y + !₂[0, s_k]) (Fin.castAdd (A.n + A.n) i)))) p) ≤
          (∑ p, chartSobolevENorm U0_u (k - 1) 2 (fun y => u_1 (y + !₂[0, s_k]) p)) +
          (∑ p, chartSobolevENorm U0_u (k - 1) 2 (fun y => u_2 (y + !₂[0, s_k]) p)) := by
        rw [Fin.sum_univ_add, Fin.sum_univ_add]
        simp only [Fin.addCases_left, Fin.addCases_right, Finset.sum_const_zero, zero_add]
        rw [Finset.sum_add_distrib]
        refine add_le_add ?_ ?_
        · rw [Fin.sum_univ_add]; exact le_self_add
        · rw [Fin.sum_univ_add]; exact le_self_add
      calc (∑ p, chartSobolevENorm U0_u (k - 1) 2 (fun y => u_g (y + !₂[0, s_k]) p))
          ≤ ∑ p, ENNReal.ofReal (c_ax * B_st) *
              (chartSobolevENorm U0_u (k - 1) 2 (fun y => u_1 (y + !₂[0, s_k]) p) +
               chartSobolevENorm U0_u (k - 1) 2 (fun y => u_2 (y + !₂[0, s_k]) p) +
               Fin.addCases (fun _ => 0)
                 (Fin.addCases (fun _ => 0)
                   (fun i => chartSobolevENorm U0_u (k - 1) 2 (fun y => u_1 (y + !₂[0, s_k]) (Fin.castAdd (A.n + A.n) i)) +
                     chartSobolevENorm U0_u (k - 1) 2 (fun y => u_2 (y + !₂[0, s_k]) (Fin.castAdd (A.n + A.n) i)))) p) :=
            Finset.sum_le_sum fun p _ => hcomp_bound p
        _ = ENNReal.ofReal (c_ax * B_st) *
              ((∑ p, chartSobolevENorm U0_u (k - 1) 2 (fun y => u_1 (y + !₂[0, s_k]) p)) +
               (∑ p, chartSobolevENorm U0_u (k - 1) 2 (fun y => u_2 (y + !₂[0, s_k]) p)) +
               ∑ p, Fin.addCases (fun _ => 0)
                 (Fin.addCases (fun _ => 0)
                   (fun i => chartSobolevENorm U0_u (k - 1) 2 (fun y => u_1 (y + !₂[0, s_k]) (Fin.castAdd (A.n + A.n) i)) +
                     chartSobolevENorm U0_u (k - 1) 2 (fun y => u_2 (y + !₂[0, s_k]) (Fin.castAdd (A.n + A.n) i)))) p) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
        _ ≤ ENNReal.ofReal (c_ax * B_st) *
              (2 * ((∑ p, chartSobolevENorm U0_u (k - 1) 2 (fun y => u_1 (y + !₂[0, s_k]) p)) +
                    (∑ p, chartSobolevENorm U0_u (k - 1) 2 (fun y => u_2 (y + !₂[0, s_k]) p)))) := by
            refine mul_le_mul_left' ?_ _
            rw [two_mul]; exact add_le_add_left hextra _
        _ ≤ ENNReal.ofReal (c_ax * B_st) *
              (2 * (ENNReal.ofReal (Real.sqrt 3 * ((A.n + (A.n + A.n) : ℕ) : ℝ) *
                  Real.exp (-δ * (L / 2 - 4)) * N1) +
                ENNReal.ofReal (Real.sqrt 3 * ((A.n + (A.n + A.n) : ℕ) : ℝ) *
                  Real.exp (-δ * (L / 2 - 4)) * N2))) :=
            mul_le_mul_left' (mul_le_mul_left' (add_le_add hsum1 hsum2) 2) _
        _ ≤ ENNReal.ofReal (C_u * Real.exp (-δ * (L / 2 - 4))) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity),
              show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
              ← ENNReal.ofReal_mul (by norm_num),
              ← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hfac : c_ax * B_st * (2 * (Real.sqrt 3 * ((A.n + (A.n + A.n) : ℕ) : ℝ) *
                  Real.exp (-δ * (L / 2 - 4)) * N1 +
                Real.sqrt 3 * ((A.n + (A.n + A.n) : ℕ) : ℝ) *
                  Real.exp (-δ * (L / 2 - 4)) * N2)) =
                (2 * c_ax * B_st * (Real.sqrt 3 * ((A.n + (A.n + A.n) : ℕ) : ℝ) * (N1 + N2))) *
                  Real.exp (-δ * (L / 2 - 4)) := by ring
            rw [hfac]
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            have hM_le : Real.sqrt 3 * ((A.n + (A.n + A.n) : ℕ) : ℝ) * (N1 + N2) ≤ M_sob12 := by
              dsimp only [M_sob12]
              have h1 : Real.sqrt 3 * ((A.n + (A.n + A.n) : ℕ) : ℝ) * (N1 + N2) ≤
                  Real.sqrt 3 * ((A.n + (A.n + A.n) : ℕ) : ℝ) * (N1 + N2 + 1) :=
                mul_le_mul_of_nonneg_left (by linarith) (by positivity)
              linarith
            dsimp only [C_u]
            have h1 : 2 * c_ax * B_st * (Real.sqrt 3 * ((A.n + (A.n + A.n) : ℕ) : ℝ) * (N1 + N2)) ≤
                2 * c_ax * B_st * M_sob12 :=
              mul_le_mul_of_nonneg_left hM_le (by positivity)
            have hpos : 0 ≤ c_ax * B_st * M_sob12 := by positivity
            linarith [h1, hpos, hMsob12_pos]
    have hsum1_le : (∑ p, chartSobolevENorm U0_u (k - 1) 2 (fun y => u_1 (y + !₂[0, s_k]) p)) ≤
        ENNReal.ofReal (C_u * Real.exp (-δ * (L / 2 - 4))) :=
      hsum1.trans (ENNReal.ofReal_le_ofReal (by
        have hfac : Real.sqrt 3 * ((A.n + (A.n + A.n) : ℕ) : ℝ) *
            Real.exp (-δ * (L / 2 - 4)) * N1 =
            (Real.sqrt 3 * ((A.n + (A.n + A.n) : ℕ) : ℝ) * N1) *
              Real.exp (-δ * (L / 2 - 4)) := by ring
        rw [hfac]
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        have hM_le : Real.sqrt 3 * ((A.n + (A.n + A.n) : ℕ) : ℝ) * N1 ≤ M_sob12 := by
          dsimp only [M_sob12]
          have h1 : Real.sqrt 3 * ((A.n + (A.n + A.n) : ℕ) : ℝ) * N1 ≤
              Real.sqrt 3 * ((A.n + (A.n + A.n) : ℕ) : ℝ) * (N1 + N2 + 1) :=
            mul_le_mul_of_nonneg_left (by linarith [hN2_nn]) (by positivity)
          linarith
        dsimp only [C_u]
        have h1 : 0 ≤ 2 * c_ax * B_st * M_sob12 := by positivity
        linarith))
    have hsum2_le : (∑ p, chartSobolevENorm U0_u (k - 1) 2 (fun y => u_2 (y + !₂[0, s_k]) p)) ≤
        ENNReal.ofReal (C_u * Real.exp (-δ * (L / 2 - 4))) :=
      hsum2.trans (ENNReal.ofReal_le_ofReal (by
        have hfac : Real.sqrt 3 * ((A.n + (A.n + A.n) : ℕ) : ℝ) *
            Real.exp (-δ * (L / 2 - 4)) * N2 =
            (Real.sqrt 3 * ((A.n + (A.n + A.n) : ℕ) : ℝ) * N2) *
              Real.exp (-δ * (L / 2 - 4)) := by ring
        rw [hfac]
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        have hM_le : Real.sqrt 3 * ((A.n + (A.n + A.n) : ℕ) : ℝ) * N2 ≤ M_sob12 := by
          dsimp only [M_sob12]
          have h1 : Real.sqrt 3 * ((A.n + (A.n + A.n) : ℕ) : ℝ) * N2 ≤
              Real.sqrt 3 * ((A.n + (A.n + A.n) : ℕ) : ℝ) * (N1 + N2 + 1) :=
            mul_le_mul_of_nonneg_left (by linarith [hN1_nn]) (by positivity)
          linarith
        dsimp only [C_u]
        have h1 : 0 ≤ 2 * c_ax * B_st * M_sob12 := by positivity
        linarith))
    exact ⟨hc_g, hc1, hc2,
      mem_neckK_of_norm_le hρ.le hsupg_ρ,
      mem_neckK_of_norm_le hρ.le hsup1_ρ,
      mem_neckK_of_norm_le hρ.le hsup2_ρ,
      hsum_g, hsum1_le, hsum2_le⟩

end NeckLogBounds

/-! ### 3. Main theorem: `exists_gluingApproxRightInv` -/

section MainApprox

private theorem mixedAlongNorm_zero_ae {X : FloerCylinderInput} (c : FloerNormChoice X)
    {m : ℕ} (b₀ : Bool) {f : FloerAlong X}
    (hf : f ∈ mixedAlongSet X c m b₀)
    (h0 : mixedAlongNorm c m X.δ b₀ f = 0) :
    ∀ᵐ y : PlaneCoord, f y = 0 := by
  have h2 : IsSobolevExponent 2 := ⟨by norm_num, by norm_num⟩
  have hnonneg : ∀ j, 0 ≤ chartSobolevNormVec (c.patch j).region m 2 ((c.patch j).expr f) :=
    fun _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have htnonneg : ∀ b, 0 ≤ floerTailNorm m (mixedEndWeight X.δ b₀ b) c.cut
      (X.tubeExpr b (c.tube b) f) := fun _ => ENNReal.toReal_nonneg
  have hpatch : ∀ j : Fin c.m, ∀ᵐ y : PlaneCoord, y ∈ (c.patch j).region → f y = 0 := by
    intro j
    set Q := c.patch j
    have hcomp : ∀ i : Fin Q.dim, ∀ᵐ y ∂(volume.restrict Q.region), Q.expr f y i = 0 := by
      intro i
      obtain ⟨G, hG⟩ := hf.2.1 Q i
      have h00 : (0, 0) ∈ chartMultiIndices m := by simp [chartMultiIndices]
      have hle : chartSobolevNorm Q.region m 2 (fun y => Q.expr f y i) = 0 := by
        have hle0 : chartSobolevNorm Q.region m 2 (fun y => Q.expr f y i) ≤ 0 := by
          rw [← h0]; unfold mixedAlongNorm
          refine le_trans (Finset.single_le_sum
            (f := fun i => chartSobolevNorm Q.region m 2 fun y => Q.expr f y i)
            (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ i)) ?_
          refine le_trans (Finset.single_le_sum
            (f := fun j => chartSobolevNormVec (c.patch j).region m 2 ((c.patch j).expr f))
            (fun j _ => hnonneg j) (Finset.mem_univ j)) ?_
          exact le_add_of_nonneg_right (Finset.sum_nonneg fun b _ => htnonneg b)
        exact le_antisymm hle0 ENNReal.toReal_nonneg
      have hb := (ImplicitAtlas.Full.EL.Impl.SobolevChartBanach.jetNormBounds
        Q.region Q.isOpen_region m 2 h2 G fun ab hab => (hG ab hab).2).1 (0, 0) h00
      have hjet : chartSobolevNorm Q.region m 2 (fun y => Q.expr f y i) =
          (chartJetNormPow Q.region m 2 G ^ (1 / (2 : ℝ≥0∞).toReal)).toReal :=
        ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Regularity.norm_eq_jet
          Q.isOpen_region hG
      rw [← hjet, hle] at hb
      have hlp0 : eLpNorm (G (0, 0)) 2 (volume.restrict Q.region) = 0 := by
        have hfin : eLpNorm (G (0, 0)) 2 (volume.restrict Q.region) ≠ ⊤ :=
          (hG (0, 0) h00).2.eLpNorm_ne_top
        exact ((ENNReal.toReal_eq_zero_iff _).mp (le_antisymm hb ENNReal.toReal_nonneg)).resolve_right hfin
      have hG0 : G (0, 0) =ᵐ[volume.restrict Q.region] 0 :=
        (eLpNorm_eq_zero_iff (hG (0, 0) h00).2.aestronglyMeasurable (by norm_num)).mp hlp0
      filter_upwards [(hG (0, 0) h00).1, hG0] with y h1 h2y
      exact h1.trans h2y
    have hall : ∀ᵐ y ∂(volume.restrict Q.region), f y = 0 := by
      filter_upwards [ae_all_iff.2 hcomp, ae_restrict_mem Q.isOpen_region.measurableSet]
        with y hy hmem
      obtain ⟨M, hM⟩ := Seminorm.patch_recover Q hmem
      have hzero : Q.expr f y = 0 := funext hy
      rw [hM f, hzero, map_zero, map_zero]
    exact (ae_restrict_iff' Q.isOpen_region.measurableSet).1 hall
  have htail : ∀ b : Bool, ∀ᵐ y : PlaneCoord, y ∈ endStrip c.cut → f (reflectAt b y) = 0 := by
    intro b
    set A := c.tube b
    have h00 : (0, 0) ∈ chartMultiIndices m := by simp [chartMultiIndices]
    obtain ⟨G, hG, hGf⟩ := Seminorm.isFloerTail_iff_jetQ.1 (hf.2.2 b)
    have hq0 : Seminorm.jetQ m (mixedEndWeight X.δ b₀ b) c.cut G = 0 := by
      have hle0 : floerTailNorm m (mixedEndWeight X.δ b₀ b) c.cut (X.tubeExpr b A f) ≤ 0 := by
        rw [← h0]; unfold mixedAlongNorm
        refine le_trans (Finset.single_le_sum
          (f := fun b => floerTailNorm m (mixedEndWeight X.δ b₀ b) c.cut (X.tubeExpr b (c.tube b) f))
          (fun b _ => htnonneg b) (Finset.mem_univ b)) ?_
        exact le_add_of_nonneg_left (Finset.sum_nonneg fun j _ => hnonneg j)
      have hto0 : (Seminorm.jetQ m (mixedEndWeight X.δ b₀ b) c.cut G).toReal = 0 := by
        rw [← Seminorm.floerTailNorm_eq hG]
        exact le_antisymm hle0 ENNReal.toReal_nonneg
      exact ((ENNReal.toReal_eq_zero_iff _).mp hto0).resolve_right hGf.ne
    have hvec0 : Seminorm.jetVec m (mixedEndWeight X.δ b₀ b) G =ᵐ[volume.restrict (endPeriod c.cut)] 0 :=
      (eLpNorm_eq_zero_iff (Seminorm.jetVec_aesm hG) (by norm_num)).mp hq0
    have hper : ∀ᵐ y : PlaneCoord, y ∈ endPeriod c.cut → ∀ i, G i (0, 0) y = 0 := by
      have hmeas : MeasurableSet (endPeriod c.cut) := by
        have h0' := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable
        have h1' := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable
        exact (measurableSet_le measurable_const h0').inter
          ((measurableSet_lt h0' measurable_const).inter
            (measurableSet_le measurable_const h1'))
      refine (ae_restrict_iff' hmeas).1 ?_
      filter_upwards [hvec0] with y hy i
      have hci : G i (0, 0) y * Real.exp (mixedEndWeight X.δ b₀ b * y 1) = 0 :=
        congrArg (fun v : EuclideanSpace ℝ (Fin A.n × {ab // ab ∈ chartMultiIndices m}) =>
          v (i, ⟨(0, 0), h00⟩)) hy
      exact (mul_eq_zero.mp hci).resolve_right (Real.exp_pos _).ne'
    have hshift : ∀ᵐ y : PlaneCoord, ∀ k : ℤ,
        y + (k : ℝ) • planeDir 0 ∈ endPeriod c.cut →
        ∀ i, G i (0, 0) (y + (k : ℝ) • planeDir 0) = 0 :=
      ae_all_iff.2 fun k => Seminorm.ae_shift ((k : ℝ) • planeDir 0) hper
    have hval : ∀ᵐ y : PlaneCoord, y ∈ endStrip c.cut →
        ∀ i, X.tubeExpr b A f y i = G i (0, 0) y := by
      refine (ae_restrict_iff' (Seminorm.isOpen_endStrip' c.cut).measurableSet).1 ?_
      exact ae_all_iff.2 fun i => (hG i (0, 0) h00).1
    filter_upwards [hshift, hval] with y hs hv hy
    set k : ℤ := -⌊y 0⌋
    set w := y + (k : ℝ) • planeDir 0
    have hw0 : w 0 = Int.fract (y 0) := by
      simp [w, k, planeDir, Int.fract, sub_eq_add_neg]
    have hw1 : w 1 = y 1 := by simp [w, planeDir]
    have hmem : w ∈ endPeriod c.cut :=
      ⟨hw0 ▸ Int.fract_nonneg _, hw0 ▸ Int.fract_lt_one _, hw1 ▸ le_of_lt hy⟩
    have htube : X.tubeExpr b A f y = 0 := by
      funext i
      rw [hv hy i]
      have hp := (hG i (0, 0) h00).2.1.zsmul k
      have hGy : G i (0, 0) w = G i (0, 0) y := by
        have := hp y; rwa [← Int.cast_smul_eq_zsmul ℝ] at this
      rw [← hGy]; exact hs k hmem i
    obtain ⟨M, hM⟩ := Seminorm.tube_recover (X := X) b A (c.inTube b y (le_of_lt hy))
    rw [hM f, htube, map_zero]
  have hpos : ∀ᵐ y : PlaneCoord, c.cut < y 1 → f y = 0 := by
    filter_upwards [htail true] with y hy h
    simpa [reflectAt] using hy h
  have hneg : ∀ᵐ y : PlaneCoord, y 1 < -c.cut → f y = 0 := by
    filter_upwards [Seminorm.ae_reflect false (htail false)] with y hy h
    have h1 : reflectAt false y ∈ endStrip c.cut := by
      show c.cut < reflectAt false y 1
      have : reflectAt false y 1 = -(y 1) := by simp [reflectAt, planeDir]; ring
      rw [this]; linarith
    have := hy h1
    have hrr : reflectAt false (reflectAt false y) = y := by
      ext i; fin_cases i <;> simp [reflectAt, planeDir]; ring
    rwa [hrr] at this
  have hperiod : ∀ᵐ y : PlaneCoord, ∀ k : ℤ, f (y + (k : ℝ) • planeDir 0) = f y := by
    refine ae_all_iff.2 fun k => ?_
    induction k using Int.induction_on with
    | hz => exact Eventually.of_forall fun y => by simp
    | hp k ih =>
      filter_upwards [ih, Seminorm.ae_shift (((k : ℤ) : ℝ) • planeDir 0) hf.1] with y h3 h4
      have e : y + (((k : ℤ) + 1 : ℤ) : ℝ) • planeDir 0 =
          y + ((k : ℤ) : ℝ) • planeDir 0 + planeDir 0 := by push_cast; module
      rw [e, h4, h3]
    | hn k ih =>
      filter_upwards [ih, Seminorm.ae_shift ((((-(k : ℤ) - 1 : ℤ)) : ℝ) • planeDir 0) hf.1] with y h3 h4
      have e : y + (((-(k : ℤ) - 1 : ℤ)) : ℝ) • planeDir 0 + planeDir 0 =
          y + ((-(k : ℤ) : ℤ) : ℝ) • planeDir 0 := by push_cast; module
      rw [← h4, e, h3]
  have hcompact : ∀ᵐ y : PlaneCoord, |y 1| ≤ c.cut → f y = 0 := by
    have hU : ∀ᵐ y : PlaneCoord, y ∈ ⋃ j, (c.patch j).region → f y = 0 := by
      filter_upwards [ae_all_iff.2 hpatch] with y hy h
      obtain ⟨j, hj⟩ := Set.mem_iUnion.1 h
      exact hy j hj
    have hshift : ∀ᵐ y : PlaneCoord, ∀ k : ℤ,
        y + (k : ℝ) • planeDir 0 ∈ ⋃ j, (c.patch j).region →
        f (y + (k : ℝ) • planeDir 0) = 0 :=
      ae_all_iff.2 fun k => Seminorm.ae_shift ((k : ℝ) • planeDir 0) hU
    filter_upwards [hshift, hperiod] with y hs hp hy
    set k : ℤ := -⌊y 0⌋
    set w := y + (k : ℝ) • planeDir 0
    have hw0 : w 0 = Int.fract (y 0) := by
      simp [w, k, planeDir, Int.fract, sub_eq_add_neg]
    have hw1 : w 1 = y 1 := by simp [w, planeDir]
    have hmem : w ∈ ⋃ j, (c.patch j).region :=
      c.covers ⟨hw0 ▸ Int.fract_nonneg _, hw0 ▸ (Int.fract_lt_one _).le, hw1 ▸ hy⟩
    rw [← hp k]; exact hs k hmem
  filter_upwards [hpos, hneg, hcompact] with y h1 h3 h4
  by_cases hy1 : c.cut < y 1
  · exact h1 hy1
  by_cases hy2 : y 1 < -c.cut
  · exact h3 hy2
  exact h4 (abs_le.2 ⟨not_lt.1 hy2, not_lt.1 hy1⟩)

private theorem mixedTargetNorm_zero_ae {X : FloerCylinderInput} (c : FloerNormChoice X)
    (b₀ : Bool) {η : FloerForms X} (hmem : η ∈ mixedTargetCarrier c b₀)
    (hnrm : mixedTargetNorm c b₀ η = 0) :
    ∀ᵐ y : PlaneCoord, η y = 0 := by
  have hcomp : ∀ d : Fin 2, ∀ᵐ y : PlaneCoord, η y (planeDir d) = 0 := by
    intro d
    let f_d : FloerAlong X := fun y => η y (planeDir d)
    have hmemd : f_d ∈ mixedAlongSet X c (X.k - 1) b₀ :=
      ⟨by filter_upwards [hmem.1] with y hy
          have h0 := congrArg (fun L => L (planeDir d)) hy
          simpa [f_d] using h0,
        (hmem.2.2 d).1, (hmem.2.2 d).2⟩
    have hnrmd : mixedAlongNorm c (X.k - 1) X.δ b₀ f_d = 0 := by
      have hle : mixedAlongNorm c (X.k - 1) X.δ b₀ f_d ≤ 0 := by
        rw [← hnrm]; unfold mixedTargetNorm
        exact Finset.single_le_sum
          (f := fun d' : Fin 2 => mixedAlongNorm c (X.k - 1) X.δ b₀ (fun y => η y (planeDir d')))
          (fun d' _ => mixedAlongNorm_nonneg c (X.k - 1) b₀ _) (Finset.mem_univ d)
      exact le_antisymm hle (mixedAlongNorm_nonneg c (X.k - 1) b₀ _)
    exact mixedAlongNorm_zero_ae (X := X) (m := X.k - 1) c b₀ hmemd hnrmd
  filter_upwards [hcomp 0, hcomp 1] with y h0 h1
  ext v
  have hv : v = v 0 • planeDir 0 + v 1 • planeDir 1 := by
    ext i; fin_cases i <;> simp [planeDir]
  rw [hv, map_add, _root_.map_smul, _root_.map_smul, h0, h1, smul_zero, smul_zero, add_zero]; rfl

private theorem mixedTarget_rel_ae_eq {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m : FloerModelledDatum T p q k δ} {b₀ : Bool} {A : FloerTube (floerOrbitAt p q b₀)}
    {C : FloerCompactStabilization m} (P : MixedWeightPiece m b₀ A C)
    {w : P.Y₀} {η₁ η₂ : FloerForms m.stage.includeData.1.raw}
    (h1 : P.tgtRel w η₁) (h2 : P.tgtRel w η₂) :
    AEEqOnPlane η₁ η₂ := by
  have hsub := P.tgtReal.rel_add w ((-1 : ℝ) • w) η₁ ((-1 : ℝ) • η₂)
    h1 (P.tgtReal.rel_smul (-1) w η₂ h2)
  have hmem : η₁ + (-1 : ℝ) • η₂ ∈ mixedTargetCarrier P.choice b₀ := P.tgtReal.rep_mem _ _ hsub
  have hnrm : mixedTargetNorm P.choice b₀ (η₁ + (-1 : ℝ) • η₂) = 0 := by
    have h0 : w + (-1 : ℝ) • w = 0 := by rw [neg_one_smul, add_neg_cancel]
    have hrep := P.tgtReal.norm_rep _ _ hsub
    rw [h0, norm_zero] at hrep
    exact hrep.symm
  filter_upwards [mixedTargetNorm_zero_ae P.choice b₀ hmem hnrm] with y hy0
  simp only [Pi.add_apply, Pi.smul_apply, neg_one_smul] at hy0
  exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hy0)

private lemma isFloerTail_tube_eq {X : FloerCylinderInput} {b : Bool} {k : ℕ} {δ cut : ℝ}
    {A₁ A₂ : FloerTube (floerOrbitAt X.p X.q b)} (hA : A₁ = A₂) {ξ : FloerAlong X}
    (h : IsFloerTail k δ cut (X.tubeExpr b A₁ ξ)) :
    IsFloerTail k δ cut (X.tubeExpr b A₂ ξ) := by
  subst hA; exact h

private lemma floerTailNorm_tube_eq {X : FloerCylinderInput} {b : Bool} {k : ℕ} {δ cut : ℝ}
    {A₁ A₂ : FloerTube (floerOrbitAt X.p X.q b)} (hA : A₁ = A₂) {ξ : FloerAlong X} :
    floerTailNorm k δ cut (X.tubeExpr b A₁ ξ) = floerTailNorm k δ cut (X.tubeExpr b A₂ ξ) := by
  subst hA; rfl

/-- Existence of `GluingApproxRightInv` for all sufficiently large neck lengths `L ≥ L₀` with
an `L`-uniform `L²` constant `C_Q`. -/
theorem exists_gluingApproxRightInv
    {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m₁ : FloerModelledDatum T p q k δ) (m₂ : FloerModelledDatum T q r k δ)
    (hm : m₁.stage.path.matches m₂.stage.path)
    (A : FloerTube q)
    (C₁ : FloerCompactStabilization m₁) (C₂ : FloerCompactStabilization m₂)
    (I : AuxInnerProduct (C₁.n + C₂.n))
    (P₁ : MixedWeightPiece m₁ false A C₁) (P₂ : MixedWeightPiece m₂ true A C₂) :
    ∃ C_Q : ℝ, 0 < C_Q ∧ ∃ L₀ : ℝ, ∀ (L : ℝ) (d : FloerGluingDiagram m₁ m₂),
      d.IsPregluing A L → (hL2 : d.L2Sub = ⊤) → L₀ ≤ L →
      ∀ (L₃ : Aux (C₁.n + C₂.n) →ₗ[ℝ] d.glued.Y)
        (e : (Aux C₁.n × Aux C₂.n) ≃ₗ[ℝ] Aux (C₁.n + C₂.n)),
        IsGluedStab d C₁ C₂ L₃ e →
        Nonempty (GluingApproxRightInv d hL2 A L I L₃ P₁ P₂ C_Q) := by
  have hk : 6 ≤ k := m₁.stage.includeData.1.raw.small.1
  have hm4 : 4 ≤ k - 1 := by omega
  have hδ_pos : 0 < δ := m₁.stage.includeData.1.raw.small.2.1
  -- 1. Collect all `L`-independent data and constants
  obtain ⟨L_cut, hLcut4, hCut⟩ := exists_gluingCutData m₁ m₂ A C₁ C₂ P₁ P₂
  obtain ⟨C_W, hCW_pos, L_src, hLsrc8, hSrc⟩ := exists_gluingSourceData m₁ m₂ hm A C₁ C₂ I P₁ P₂
  obtain ⟨R_L1, hRL1_pos, hStab1⟩ := exists_uniform_stab_support C₁
  obtain ⟨R_L2, hRL2_pos, hStab2⟩ := exists_uniform_stab_support C₂
  obtain ⟨C_t1, hCt1_pos, R_s1, hRs1, hMix1⟩ :=
    exists_mixedTargetNorm_le_zero_tail m₁ false A P₁.choice P₁.tube_eq
  obtain ⟨C_t2, hCt2_pos, R_s2, hRs2, hMix2⟩ :=
    exists_mixedTargetNorm_le_zero_tail m₂ true A P₂.choice P₂.tube_eq
  -- Constant `(J, H)` threshold `S_path` on the shared `q`-end
  obtain ⟨S1, hS1⟩ := eventually_atBot.mp m₁.stage.path.atMinus
  obtain ⟨S2, hS2⟩ := eventually_atTop.mp m₂.stage.path.atPlus
  let S_path : ℝ := max (-S1) (max S2 1)
  let s0 : ℝ := -S_path - 1
  have hs0_eq : m₁.stage.path.H s0 = q.H ∧ m₁.stage.path.J s0 = m₁.stage.path.minus :=
    hS1 s0 (by dsimp only [s0, S_path]; linarith [le_max_left (-S1) (max S2 1)])
  obtain ⟨Conn₁⟩ := (leviCivita_exists_unique m₁.stage.includeData.1.raw).1
  obtain ⟨Conn₂⟩ := (leviCivita_exists_unique m₂.stage.includeData.1.raw).1
  obtain ⟨ρ, W_neck, Φ_neck, hρ_pos, hW_open, hΦ_cd, hΦ_per, hW_ρ, hΦ_spec⟩ :=
    exists_glued_neck_coef m₁ Conn₁ s0 A
  obtain ⟨C_u, L_u, hCu_pos, hLu16, hU_decay⟩ :=
    exists_neck_u_box_decay m₁ m₂ A P₁ P₂ ρ hρ_pos
  obtain ⟨B_gam, hBgam_pos, hBgam⟩ := exists_gam_iteratedDeriv_bound (k - 1)
  obtain ⟨B_st, hBst_pos, hBst⟩ := exists_floerStep_iteratedDeriv_bound (k - 1)
  obtain ⟨C_box, hCbox_pos, hBox⟩ := exists_neckBox_error_bound A.n (k - 1) hm4
    W_neck (neckK A.n ρ) hW_open (isCompact_neckK A.n ρ) (neckK_subset_W hW_ρ)
    (neckK_zero A.n hρ_pos.le) Φ_neck hΦ_cd (ENNReal.ofReal 1) ENNReal.ofReal_ne_top
  -- Assemble the `L`-independent error coefficient `C_err`
  let c_ax : ℝ := (2 : ℝ) ^ (k - 1) * ((k - 1 : ℕ) + 1 : ℝ)
  have hc_ax_pos : 0 < c_ax := by positivity
  let C_st : ℝ := c_ax * B_st
  have hCst_pos : 0 < C_st := by positivity
  let M_R : ℝ := ‖P₁.R‖ + ‖P₂.R‖ + 1
  have hMR_pos : 0 < M_R := by positivity
  let n_j : ℕ := A.n + (A.n + A.n)
  let C_tail_in : ℝ := 3 * Real.sqrt (A.n : ℝ) + 3 * Real.sqrt (n_j : ℝ) * Real.sqrt 3
  have hCtin_nn : 0 ≤ C_tail_in := by positivity
  let C_err : ℝ := max C_t1 C_t2 * (2 * C_st * C_box * B_gam * (1 + C_u) * (C_tail_in + 1) * M_R * 4)
  have hCerr_pos : 0 < C_err := by positivity
  -- Pick `L_small` so that `C_u * exp(-δ * (L / 2 - 4)) ≤ 1` and
  -- `C_err * (1 / L + exp(-δ * (L / 2 - 4))) ≤ 1 / 2`
  obtain ⟨L_small, hLsmall⟩ : ∃ L_small : ℝ, 16 ≤ L_small ∧
      ∀ L ≥ L_small, C_u * Real.exp (-δ * (L / 2 - 4)) ≤ 1 ∧
        C_err * (1 / L + Real.exp (-δ * (L / 2 - 4))) ≤ 1 / 2 := by
    have h1 : Tendsto (fun L : ℝ => -δ * (L / 2 - 4)) atTop atBot := by
      have hlin : Tendsto (fun L : ℝ => L / 2 - 4) atTop atTop := by
        have heq : (fun L : ℝ => L / 2 - 4) = fun L : ℝ => L / 2 + (-4 : ℝ) :=
          funext fun L => sub_eq_add_neg _ _
        rw [heq]
        exact Filter.tendsto_atTop_add_const_right _ (-4 : ℝ)
          (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))
      exact Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hδ_pos) hlin
    have ht1 : Tendsto (fun L : ℝ => C_u * Real.exp (-δ * (L / 2 - 4))) atTop (𝓝 0) := by
      have h := (Real.tendsto_exp_atBot.comp h1).const_mul C_u
      rwa [mul_zero] at h
    have ht2 : Tendsto (fun L : ℝ => C_err * (1 / L + Real.exp (-δ * (L / 2 - 4)))) atTop (𝓝 0) := by
      have hinv : Tendsto (fun L : ℝ => (1 : ℝ) / L) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have h := (hinv.add (Real.tendsto_exp_atBot.comp h1)).const_mul C_err
      rwa [add_zero, mul_zero] at h
    obtain ⟨L1, hL1⟩ := eventually_atTop.mp ((tendsto_order.mp ht1).2 1 zero_lt_one)
    obtain ⟨L2, hL2⟩ := eventually_atTop.mp ((tendsto_order.mp ht2).2 (1 / 2) (by norm_num))
    exact ⟨max 16 (max L1 L2), le_max_left _ _, fun L hL =>
      ⟨(hL1 L (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hL))).le,
       (hL2 L (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hL))).le⟩⟩
  let C_Q : ℝ := C_W * (‖P₁.R‖ ^ 2 + ‖P₂.R‖ ^ 2) + 1
  let L₀ : ℝ := max (max L_cut L_src) (max (max L_u L_small)
    (max (max (2 * R_L1 + 4) (2 * R_L2 + 4))
      (max (max (2 * R_s1 + 4) (2 * R_s2 + 4)) (2 * S_path + 8))))
  refine ⟨C_Q, by positivity, L₀, fun L d hd hL2 hL L₃ e hStab => ?_⟩
  have hL_cut : L_cut ≤ L := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hL)
  have hL_src : L_src ≤ L := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hL)
  have hL_u : L_u ≤ L := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hL))
  have hL_sm : L_small ≤ L := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hL))
  have hL_stab : max (2 * R_L1 + 4) (2 * R_L2 + 4) ≤ L :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hL))
  have hL_rs : max (2 * R_s1 + 4) (2 * R_s2 + 4) ≤ L :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hL)))
  have hL_path : 2 * S_path + 8 ≤ L :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hL)))
  have hL16 : 16 ≤ L := le_trans hLu16 hL_u
  have hL8 : 8 ≤ L := by linarith
  have hL4 : 4 ≤ L := by linarith
  have hLpos : 0 < L := by linarith
  obtain ⟨G_cut⟩ := hCut L d hd hL_cut
  obtain ⟨G_src⟩ := hSrc L d hd hL2 hL_src
  obtain ⟨Conn₃⟩ := (leviCivita_exists_unique d.glued.stage.includeData.1.raw).1
  -- Build `Q : adaptedTarget G_cut →L[ℝ] Aux (C₁.n + C₂.n) × d.glued.W`
  let e_clm : (Aux C₁.n × Aux C₂.n) →L[ℝ] Aux (C₁.n + C₂.n) :=
    (∑ i : Fin C₁.n,
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin C₁.n => ℝ) i).comp
        (ContinuousLinearMap.fst ℝ (Aux C₁.n) (Aux C₂.n))).smulRight
        (e ((Pi.single i (1 : ℝ) : Aux C₁.n), (0 : Aux C₂.n)))) +
    (∑ j : Fin C₂.n,
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin C₂.n => ℝ) j).comp
        (ContinuousLinearMap.snd ℝ (Aux C₁.n) (Aux C₂.n))).smulRight
        (e ((0 : Aux C₁.n), (Pi.single j (1 : ℝ) : Aux C₂.n))))
  have he_clm : ∀ p : Aux C₁.n × Aux C₂.n, e_clm p = e p := by
    rintro ⟨a₁, a₂⟩
    have ha₁ : a₁ = ∑ i : Fin C₁.n, a₁ i • (Pi.single i (1 : ℝ) : Aux C₁.n) := by
      funext j; simp [Finset.sum_apply, Pi.single_apply]
    have ha₂ : a₂ = ∑ j : Fin C₂.n, a₂ j • (Pi.single j (1 : ℝ) : Aux C₂.n) := by
      funext k; simp [Finset.sum_apply, Pi.single_apply]
    have hpair : (a₁, a₂) = (∑ i : Fin C₁.n, a₁ i • ((Pi.single i (1 : ℝ) : Aux C₁.n), (0 : Aux C₂.n))) +
        (∑ j : Fin C₂.n, a₂ j • ((0 : Aux C₁.n), (Pi.single j (1 : ℝ) : Aux C₂.n))) := by
      apply Prod.ext
      · simp [Prod.fst_sum]; exact ha₁
      · simp [Prod.snd_sum]; exact ha₂
    conv_rhs => rw [hpair]
    simp only [e_clm, ContinuousLinearMap.add_apply, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, map_add, map_sum, _root_.map_smul]; rfl
  let R1_y : adaptedTarget G_cut →L[ℝ] Aux C₁.n × P₁.W₀ :=
    P₁.R.comp ((ContinuousLinearMap.fst ℝ P₁.Y₀ P₂.Y₀).comp (adaptedTarget G_cut).subtypeL)
  let R2_y : adaptedTarget G_cut →L[ℝ] Aux C₂.n × P₂.W₀ :=
    P₂.R.comp ((ContinuousLinearMap.snd ℝ P₁.Y₀ P₂.Y₀).comp (adaptedTarget G_cut).subtypeL)
  let Q_aux : adaptedTarget G_cut →L[ℝ] Aux (C₁.n + C₂.n) :=
    e_clm.comp (((ContinuousLinearMap.fst ℝ (Aux C₁.n) P₁.W₀).comp R1_y).prod
      ((ContinuousLinearMap.fst ℝ (Aux C₂.n) P₂.W₀).comp R2_y))
  let Q_W : adaptedTarget G_cut →L[ℝ] d.glued.W :=
    G_src.GlueW₁.comp ((ContinuousLinearMap.snd ℝ (Aux C₁.n) P₁.W₀).comp R1_y) +
    G_src.GlueW₂.comp ((ContinuousLinearMap.snd ℝ (Aux C₂.n) P₂.W₀).comp R2_y)
  let Q : adaptedTarget G_cut →L[ℝ] Aux (C₁.n + C₂.n) × d.glued.W := Q_aux.prod Q_W
  -- Construct `GluingApproxRightInv`
  refine ⟨{
    Y_ad := adaptedTarget G_cut
    instY := inferInstance
    instSY := inferInstance
    completeY := adaptedTarget_completeSpace G_cut
    eY := adaptedTargetEquiv G_cut
    CutY := G_cut.CutY
    norm_le_cut := adaptedTargetEquiv_norm_le G_cut
    cut_rep := G_cut.cut_rep
    Q := Q
    error_le_half := ?_
    l2_bound := ?_
  }⟩
  · -- Prove `‖eY ∘ (D₃ + L₃) ∘ Q - id‖ ≤ 1 / 2`
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun z => ?_
    let y : d.glued.Y := (adaptedTargetEquiv G_cut).symm z
    have hy_z : adaptedTargetEquiv G_cut y = z := (adaptedTargetEquiv G_cut).apply_symm_apply z
    have hCut_y : G_cut.CutY y = z.1 := congrArg Subtype.val hy_z
    let r : d.glued.Y := augmented d.glued.op L₃ (Q z) - y
    have hsub_eq : ((adaptedTargetEquiv G_cut).toContinuousLinearMap.comp
        ((augmented d.glued.op L₃).comp Q) - ContinuousLinearMap.id ℝ (adaptedTarget G_cut)) z =
        adaptedTargetEquiv G_cut r := by
      simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply, ContinuousLinearEquiv.coe_coe, r, map_sub, hy_z]
    rw [hsub_eq]
    refine (adaptedTargetEquiv_norm_le G_cut r).trans ?_
    -- Goal: `‖G_cut.CutY r‖ ≤ 1 / 2 * ‖z‖`, i.e., both components `≤ 1 / 2 * ‖z‖`
    let aw1 := P₁.R z.1.1
    let aw2 := P₂.R z.1.2
    let a₁ : Aux C₁.n := aw1.1
    let w₁ : P₁.W₀ := aw1.2
    let a₂ : Aux C₂.n := aw2.1
    let w₂ : P₂.W₀ := aw2.2
    have hQz : Q z = (e.toLinearMap (a₁, a₂), G_src.GlueW₁ w₁ + G_src.GlueW₂ w₂) :=
      Prod.ext (he_clm (a₁, a₂)) rfl
    have hw1_norm : ‖w₁‖ ≤ ‖P₁.R‖ * ‖z‖ := by
      calc ‖w₁‖ ≤ ‖aw1‖ := norm_snd_le aw1
        _ ≤ ‖P₁.R‖ * ‖z.1.1‖ := P₁.R.le_opNorm z.1.1
        _ ≤ ‖P₁.R‖ * ‖z‖ := mul_le_mul_of_nonneg_left (norm_fst_le z.1) (norm_nonneg _)
    have hw2_norm : ‖w₂‖ ≤ ‖P₂.R‖ * ‖z‖ := by
      calc ‖w₂‖ ≤ ‖aw2‖ := norm_snd_le aw2
        _ ≤ ‖P₂.R‖ * ‖z.1.2‖ := P₂.R.le_opNorm z.1.2
        _ ≤ ‖P₂.R‖ * ‖z‖ := mul_le_mul_of_nonneg_left (norm_snd_le z.1) (norm_nonneg _)
    -- Representatives of `y`, `w₁`, `w₂`, `P₁.D w₁`, `P₂.D w₂`, `C₁.L a₁`, `C₂.L a₂`, `d.glued.op (GlueW₁ w₁)`, ...
    obtain ⟨η, hη⟩ := d.glued.tgt.isRealization.exists_rep y
    obtain ⟨ξ₁, hξ₁⟩ := P₁.srcReal.exists_rep w₁
    obtain ⟨ξ₂, hξ₂⟩ := P₂.srcReal.exists_rep w₂
    obtain ⟨ζ₁, hζ₁⟩ := P₁.tgtReal.exists_rep (P₁.D w₁)
    obtain ⟨ζ₂, hζ₂⟩ := P₂.tgtReal.exists_rep (P₂.D w₂)
    obtain ⟨(ℓ₁ : FloerForms m₁.stage.includeData.1.raw), hℓ₁, hℓ₁_supp⟩ := hStab1 a₁
    obtain ⟨(ℓ₂ : FloerForms m₂.stage.includeData.1.raw), hℓ₂, hℓ₂_supp⟩ := hStab2 a₂
    obtain ⟨(ℓ₃ : FloerForms d.glued.stage.includeData.1.raw), hℓ₃, hℓ₃_ae⟩ := hStab.2.2 a₁ a₂ ℓ₁ ℓ₂ hℓ₁ hℓ₂
    obtain ⟨μ₁, hμ₁_rel⟩ := d.glued.tgt.isRealization.exists_rep (d.glued.op (G_src.GlueW₁ w₁))
    obtain ⟨μ₂, hμ₂_rel⟩ := d.glued.tgt.isRealization.exists_rep (d.glued.op (G_src.GlueW₂ w₂))
    have hgw₁ := G_src.glueW1_rep w₁ ξ₁ hξ₁
    have hgw₂ := G_src.glueW2_rep w₂ ξ₂ hξ₂
    have hμ₁_weq : FloerWeakEquation Conn₃ .trajectory (glueW1Rep d A L ξ₁) μ₁ :=
      d.glued.models.weak Conn₃ hgw₁ hμ₁_rel
    have hμ₂_weq : FloerWeakEquation Conn₃ .trajectory (glueW2Rep d A L ξ₂) μ₂ :=
      d.glued.models.weak Conn₃ hgw₂ hμ₂_rel
    have hgw₁_loc := (d.glued.src.isRealization.rep_mem _ _ hgw₁).2.1
    have hgw₂_loc := (d.glued.src.isRealization.rep_mem _ _ hgw₂).2.1
    -- `r` has representative `r_rep := μ₁ + μ₂ + ℓ₃ - η`
    let r_rep : FloerForms d.glued.stage.includeData.1.raw := fun x => μ₁ x + μ₂ x + ℓ₃ x - η x
    have hr_rel : d.glued.tgt.rel r r_rep := by
      have haug : augmented d.glued.op L₃ (Q z) =
          d.glued.op (G_src.GlueW₁ w₁) + d.glued.op (G_src.GlueW₂ w₂) +
          L₃ (e.toLinearMap (a₁, a₂)) := by
        rw [hQz]; simp only [augmented, ContinuousLinearMap.coprod_apply,
          LinearMap.coe_toContinuousLinearMap', map_add]; abel
      have h12 := d.glued.tgt.isRealization.rel_add _ _ _ _ hμ₁_rel hμ₂_rel
      have h123 := d.glued.tgt.isRealization.rel_add _ _ _ _ h12 hℓ₃
      have hneg := d.glued.tgt.isRealization.rel_smul (-1) _ _ hη
      have hsub := d.glued.tgt.isRealization.rel_add _ _ _ _ h123 hneg
      have hr_eq : r = d.glued.op (G_src.GlueW₁ w₁) + d.glued.op (G_src.GlueW₂ w₂) +
          L₃ (e.toLinearMap (a₁, a₂)) + (-1 : ℝ) • y := by
        simp [r, haug, sub_eq_add_neg]
      have hrep_eq : r_rep = (μ₁ + μ₂ + ℓ₃) + (-1 : ℝ) • η := by
        funext x; simp [r_rep, sub_eq_add_neg]
      rw [hr_eq, hrep_eq]; exact hsub
    -- Neck cut representatives of `y` and `r`
    have hcut_y := G_cut.cut_rep y η hη
    rw [hCut_y] at hcut_y
    obtain ⟨η₁, η₂, hη₁_rel, hη₂_rel, hη₁_lo, hη₁_hi, hη₁_mid, hη₂_hi, hη₂_lo, hη₂_mid⟩ := hcut_y
    obtain ⟨r₁, r₂, hr₁_rel, hr₂_rel, hr₁_lo, hr₁_hi, hr₁_mid, hr₂_hi, hr₂_lo, hr₂_mid⟩ :=
      G_cut.cut_rep r r_rep hr_rel
    -- `ζ₁ + ℓ₁ =ᵐ η₁` and `ζ₂ + ℓ₂ =ᵐ η₂` from `P₁.right_inv` and `P₂.right_inv`
    have hη₁_ae : AEEqOnPlane (ζ₁ + ℓ₁) η₁ := by
      have h1 := P₁.tgtReal.rel_add _ _ _ _ hζ₁ (P₁.L_compat a₁ ℓ₁ hℓ₁)
      have h2 : P₁.D w₁ + P₁.L a₁ = z.1.1 := P₁.right_inv z.1.1
      rw [h2] at h1
      exact mixedTarget_rel_ae_eq P₁ h1 hη₁_rel
    have hη₂_ae : AEEqOnPlane (ζ₂ + ℓ₂) η₂ := by
      have h1 := P₂.tgtReal.rel_add _ _ _ _ hζ₂ (P₂.L_compat a₂ ℓ₂ hℓ₂)
      have h2 : P₂.D w₂ + P₂.L a₂ = z.1.2 := P₂.right_inv z.1.2
      rw [h2] at h1
      exact mixedTarget_rel_ae_eq P₂ h1 hη₂_rel
    -- Outer vanishing of `r_rep` on `|y 1| > L / 2`
    have houter := glued_residual_ae_vanish_outer d A L hd hL8 hL_stab hStab
      Conn₁ Conn₂ Conn₃ hξ₁ hζ₁ hξ₂ hζ₂ hℓ₁ hℓ₁_supp hℓ₂ hℓ₂_supp
      hμ₁_weq hμ₂_weq hgw₁_loc hgw₂_loc hℓ₃_ae hη₁_ae hη₂_ae hη₁_hi hη₂_lo
    -- Neck decay data for `u_g`, `u_1`, `u_2`
    obtain ⟨hIn1, hIn2, hIn3, hCD1, hCD2, hCD3, hBox_u⟩ := hU_decay L d hd hL_u
    -- Constant `(J, H)` on neck
    have hJH1 : ∀ s : ℝ, s < -L / 2 + 1 →
        m₁.stage.path.J s = m₁.stage.path.J s0 ∧ m₁.stage.path.H s = m₁.stage.path.H s0 := fun s hs => by
      have h := hS1 s (by dsimp only [S_path] at hL_path; linarith [le_max_left (-S1) (max S2 1)])
      exact ⟨h.2.trans hs0_eq.2.symm, h.1.trans hs0_eq.1.symm⟩
    have hJH2 : ∀ s : ℝ, L / 2 - 1 < s →
        m₂.stage.path.J s = m₁.stage.path.J s0 ∧ m₂.stage.path.H s = m₁.stage.path.H s0 := fun s hs => by
      have h := hS2 s (by dsimp only [S_path] at hL_path; linarith [le_max_left S2 1, le_max_right (-S1) (max S2 1)])
      exact ⟨(h.2.trans hm.symm).trans hs0_eq.2.symm, h.1.trans hs0_eq.1.symm⟩
    have hJH3 : ∀ s : ℝ, |s| < L / 2 + 1 →
        d.glued.stage.path.J s = m₁.stage.path.J s0 ∧ d.glued.stage.path.H s = m₁.stage.path.H s0 := fun s hs => by
      rcases le_total 0 s with h0 | h0
      · have h := hd.2.2.2.1 s h0
        have h1 := hJH1 (s - L) (by linarith [(abs_lt.mp hs).2])
        exact ⟨h.2.trans h1.1, h.1.trans h1.2⟩
      · have h := hd.2.2.2.2.1 s h0
        have h2 := hJH2 (s + L) (by linarith [(abs_lt.mp hs).1])
        exact ⟨h.2.trans h2.1, h.1.trans h2.2⟩
    -- Weak jets of `f₁_tail := X₁.tubeExpr false A ξ₁` and `f₂_tail := X₂.tubeExpr true A ξ₂`
    let f1_tail : PlaneCoord → Fin A.n → ℝ :=
      m₁.stage.includeData.1.raw.tubeExpr false A ξ₁
    let f2_tail : PlaneCoord → Fin A.n → ℝ :=
      m₂.stage.includeData.1.raw.tubeExpr true A ξ₂
    have hf1_tail : IsFloerTail k 0 P₁.choice.cut f1_tail := by
      have h := (P₁.srcReal.rep_mem w₁ ξ₁ hξ₁).2.2 false
      have h0 : IsFloerTail k 0 P₁.choice.cut
          (m₁.stage.includeData.1.raw.tubeExpr false (P₁.choice.tube false) ξ₁) := by
        simpa only [mixedEndWeight, ↓reduceIte] using h
      exact isFloerTail_tube_eq P₁.tube_eq h0
    have hf2_tail : IsFloerTail k 0 P₂.choice.cut f2_tail := by
      have h := (P₂.srcReal.rep_mem w₂ ξ₂ hξ₂).2.2 true
      have h0 : IsFloerTail k 0 P₂.choice.cut
          (m₂.stage.includeData.1.raw.tubeExpr true (P₂.choice.tube true) ξ₂) := by
        simpa only [mixedEndWeight, ↓reduceIte] using h
      exact isFloerTail_tube_eq P₂.tube_eq h0
    have hf1_norm_le : floerTailNorm k 0 P₁.choice.cut f1_tail ≤ ‖w₁‖ := by
      rw [P₁.srcReal.norm_rep w₁ ξ₁ hξ₁]
      unfold mixedSourceNorm mixedAlongNorm
      refine le_add_of_nonneg_of_le
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) ?_
      have h := Finset.single_le_sum
        (f := fun b' : Bool => floerTailNorm m₁.stage.includeData.1.raw.k
          (mixedEndWeight m₁.stage.includeData.1.raw.δ false b') P₁.choice.cut
          (m₁.stage.includeData.1.raw.tubeExpr b' (P₁.choice.tube b') ξ₁))
        (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ false)
      rw [← floerTailNorm_tube_eq P₁.tube_eq]
      simpa only [mixedEndWeight, ↓reduceIte] using h
    have hf2_norm_le : floerTailNorm k 0 P₂.choice.cut f2_tail ≤ ‖w₂‖ := by
      rw [P₂.srcReal.norm_rep w₂ ξ₂ hξ₂]
      unfold mixedSourceNorm mixedAlongNorm
      refine le_add_of_nonneg_of_le
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) ?_
      have h := Finset.single_le_sum
        (f := fun b' : Bool => floerTailNorm m₂.stage.includeData.1.raw.k
          (mixedEndWeight m₂.stage.includeData.1.raw.δ true b') P₂.choice.cut
          (m₂.stage.includeData.1.raw.tubeExpr b' (P₂.choice.tube b') ξ₂))
        (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ true)
      rw [← floerTailNorm_tube_eq P₂.tube_eq]
      simpa only [mixedEndWeight, ↓reduceIte] using h
    obtain ⟨G1_t, hG1_t, hG1_fin⟩ := hf1_tail
    obtain ⟨G2_t, hG2_t, hG2_fin⟩ := hf2_tail
    -- 1-jet tails `J1_t` and `J2_t` on `endStrip`
    let J1_t : PlaneCoord → Fin n_j → ℝ := fun x =>
      Fin.append (fun i => G1_t i (0, 0) x)
        (Fin.append (fun i => G1_t i (1, 0) x) (fun i => G1_t i (0, 1) x))
    let J2_t : PlaneCoord → Fin n_j → ℝ := fun x =>
      Fin.append (fun i => G2_t i (0, 0) x)
        (Fin.append (fun i => G2_t i (1, 0) x) (fun i => G2_t i (0, 1) x))
    have hJ1_one := oneJet_isFloerTail_and_norm_le (by omega : 1 ≤ k) hG1_t hG1_fin
    have hJ2_one := oneJet_isFloerTail_and_norm_le (by omega : 1 ≤ k) hG2_t hG2_fin
    -- Pull `G1_t`, `G2_t` to `S_neck = {|y 1| < L / 2 + 1}` for `glued_residual_neck_formula`
    let S_neck : Set PlaneCoord := {x : PlaneCoord | |x 1| < L / 2 + 1}
    have hSneck_o : IsOpen S_neck :=
      isOpen_lt (EuclideanSpace.proj (1 : Fin 2)).continuous.abs continuous_const
    let G₁ : Fin A.n → ℕ × ℕ → PlaneCoord → ℝ := fun i ab x =>
      (-1 : ℝ) ^ ab.2 * G1_t i ab (reflectAt false (x - !₂[0, L]))
    let G₂ : Fin A.n → ℕ × ℕ → PlaneCoord → ℝ := fun i ab x =>
      G2_t i ab (x + !₂[0, L])
    have hG₁_wk : ∀ i, ∀ ab ∈ chartMultiIndices k,
        chartWeakDerivMulti S_neck ab
          (fun x => mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (x 0 : FloerTime))
            (m₁.stage.includeData.1.raw.liftMap (x - !₂[0, L])) (ξ₁ (x - !₂[0, L])) i)
          (G₁ i ab) := by
      intro i ab hab
      -- Pull back `hG1_t i ab hab` via `x ↦ reflectAt false (x - !₂[0, L]) = refShift (L / 2) x`
      have hsub : refShift (L / 2) '' S_neck ⊆ endStrip P₁.choice.cut := by
        rintro _ ⟨x, hx, rfl⟩
        show P₁.choice.cut < (refShift (L / 2) x) 1
        rw [refShift_one]; linarith [(abs_lt.mp (show |x 1| < L / 2 + 1 from hx)).2,
          le_max_left (2 * R_s1 + 4) (2 * R_s2 + 4)]
      have hImg_o : IsOpen (refShift (L / 2) '' S_neck) :=
        (refShiftIso (L / 2)).toHomeomorph.isOpenMap _ hSneck_o
      have hrest := ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleGeom.chartWeakDerivWord_mono
        hsub (hG1_t i ab hab).1
      -- Use `refShift` transformation on `S_neck` (mirror of `chartSobolev_refShift_half`)
      have href_eq : ∀ x : PlaneCoord, reflectAt false (x - !₂[0, L]) = refShift (L / 2) x := fun x => by
        ext j; fin_cases j
        · simp [reflectAt, refShift_zero, planeDir]
        · simp [reflectAt, refShift_one, planeDir]; ring
      have hfn_eq : (fun x => mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (x 0 : FloerTime))
          (m₁.stage.includeData.1.raw.liftMap (x - !₂[0, L])) (ξ₁ (x - !₂[0, L])) i) =
          fun x => f1_tail (refShift (L / 2) x) i := funext fun x => by
        simp only [f1_tail, FloerCylinderInput.tubeExpr, FloerStage.includeData, ← href_eq x]
        have hrr : reflectAt false (reflectAt false (x - !₂[0, L])) = x - !₂[0, L] := by
          ext j; fin_cases j <;> simp [reflectAt, planeDir]; ring
        have h0 : ((reflectAt false (x - !₂[0, L])) 0 : FloerTime) = (x 0 : FloerTime) := by
          congr 1; simp [reflectAt, planeDir]
        have hout : m₁.stage.map.outward false (reflectAt false (x - !₂[0, L])) =
            m₁.stage.includeData.1.raw.liftMap (x - !₂[0, L]) := by
          change m₁.stage.map.u ((reflectAt false (x - !₂[0, L]) 0 : FloerTime),
              -(reflectAt false (x - !₂[0, L]) 1)) =
            m₁.stage.map.u (((x - !₂[0, L]) 0 : FloerTime), (x - !₂[0, L]) 1)
          have h0' : ((reflectAt false (x - !₂[0, L]) 0 : ℝ) : FloerTime) = (((x - !₂[0, L]) 0 : ℝ) : FloerTime) := by
            congr 1; simp [reflectAt, planeDir]
          have h1' : -(reflectAt false (x - !₂[0, L]) 1) = (x - !₂[0, L]) 1 := by
            have : reflectAt false (x - !₂[0, L]) 1 = -((x - !₂[0, L]) 1) := by
              simp [reflectAt, planeDir]; ring
            linarith
          exact congrArg m₁.stage.map.u (Prod.ext h0' h1')
        rw [hrr, h0, hout]; rfl
      rw [hfn_eq]
      have hG1_eq : G₁ i ab = fun x => (-1 : ℝ) ^ ab.2 * G1_t i ab (refShift (L / 2) x) :=
        funext fun x => by simp [G₁, href_eq x]
      rw [hG1_eq]
      let refLin : PlaneCoord →L[ℝ] PlaneCoord :=
        ContinuousLinearMap.id ℝ PlaneCoord -
          (2 : ℝ) • ((EuclideanSpace.proj (1 : Fin 2)).smulRight (planeDir 1))
      have href_aff : refShift (L / 2) = fun x => refLin x + L • planeDir 1 := funext fun x => by
        ext j; fin_cases j
        · simp [refShift_zero, refLin, planeDir]
        · simp [refShift_one, refLin, planeDir]; ring
      have href_cd : ContDiff ℝ ∞ (refShift (L / 2)) := by
        rw [href_aff]; exact refLin.contDiff.add contDiff_const
      have hfd0 : ∀ x, fderiv ℝ (refShift (L / 2)) x (planeDir 0) = (1 : ℝ) • planeDir 0 := fun x => by
        rw [href_aff, fderiv_add_const, refLin.fderiv]
        ext j; fin_cases j <;> simp [refLin, planeDir]
      have hfd1 : ∀ x, fderiv ℝ (refShift (L / 2)) x (planeDir 1) = (-1 : ℝ) • planeDir 1 := fun x => by
        rw [href_aff, fderiv_add_const, refLin.fderiv]
        ext j; fin_cases j <;> simp [refLin, planeDir] <;> norm_num
      have hpre : refShift (L / 2) ⁻¹' (refShift (L / 2) '' S_neck) = S_neck :=
        Set.preimage_image_eq S_neck (refShiftIso (L / 2)).injective
      have hmp : MeasurePreserving (refShift (L / 2)) (volume.restrict S_neck)
          (volume.restrict (refShift (L / 2) '' S_neck)) := by
        have h := (refShift_measurePreserving (L / 2)).restrict_preimage_emb
          (refShift_measurableEmbedding (L / 2)) (refShift (L / 2) '' S_neck)
        rwa [hpre] at h
      have hloc_comp : ∀ {pp : PlaneCoord → ℝ},
          LocallyIntegrableOn pp (refShift (L / 2) '' S_neck) volume →
          LocallyIntegrableOn (fun x => pp (refShift (L / 2) x)) S_neck volume := fun {pp} hp x hx => by
        obtain ⟨s, hs, hInt⟩ := hp (refShift (L / 2) x) ⟨x, hx, rfl⟩
        refine ⟨refShift (L / 2) ⁻¹' s,
          href_cd.continuous.continuousWithinAt.tendsto_nhdsWithin
            (t := refShift (L / 2) '' S_neck) (fun z hz => ⟨z, hz, rfl⟩) hs, ?_⟩
        exact ((refShift_measurePreserving (L / 2)).integrableOn_comp_preimage
          (refShift_measurableEmbedding (L / 2)) (s := s) (f := pp)).mpr hInt
      have hstep : ∀ (v : PlaneCoord) (σ : ℝ), (∀ x, fderiv ℝ (refShift (L / 2)) x v = σ • v) →
          σ ^ 2 = 1 → ∀ {pp qq : PlaneCoord → ℝ},
            chartWeakDeriv (refShift (L / 2) '' S_neck) v pp qq →
            chartWeakDeriv S_neck v (fun x => pp (refShift (L / 2) x))
              (fun x => σ * qq (refShift (L / 2) x)) := by
        intro v σ hfd hσ2 pp qq hd_w
        refine ⟨hloc_comp hd_w.1,
          fun x hx => let ⟨s, hs, hInt⟩ := hloc_comp hd_w.2.1 x hx; ⟨s, hs, hInt.const_mul σ⟩,
          fun φ hφ => ?_⟩
        let ψ : PlaneCoord → ℝ := fun x => φ (refShift (L / 2) x)
        have hψ_cd : ∀ k' : ℕ, ContDiff ℝ k' ψ := fun k' =>
          (hφ.1 k').comp (href_cd.of_le (mod_cast le_top))
        have hψ_supp : tsupport ψ ⊆ refShift (L / 2) '' S_neck := by
          have hsub0 : Function.support ψ = (refShiftIso (L / 2)).toHomeomorph ⁻¹' Function.support φ := rfl
          rw [tsupport, hsub0, ← (refShiftIso (L / 2)).toHomeomorph.preimage_closure]
          intro x hx; exact ⟨refShift (L / 2) x, hφ.2.2 hx, refShift_invol (L / 2) x⟩
        have hψ_cpct : HasCompactSupport ψ := by
          have hsub0 : Function.support ψ = (refShiftIso (L / 2)).toHomeomorph ⁻¹' Function.support φ := rfl
          rw [HasCompactSupport, tsupport, hsub0, ← (refShiftIso (L / 2)).toHomeomorph.preimage_closure]
          exact (refShiftIso (L / 2)).toHomeomorph.isCompact_preimage.mpr hφ.2.1
        have h1 := hd_w.2.2 ψ ⟨hψ_cd, hψ_cpct, hψ_supp⟩
        have hfd_ψ : ∀ x : PlaneCoord, fderiv ℝ ψ x v = σ * fderiv ℝ φ (refShift (L / 2) x) v := fun x => by
          have hc : fderiv ℝ ψ x = (fderiv ℝ φ (refShift (L / 2) x)).comp (fderiv ℝ (refShift (L / 2)) x) :=
            fderiv_comp x (((hφ.1 1).differentiable (by simp)) _) (href_cd.differentiable (by simp) _)
          rw [hc, ContinuousLinearMap.comp_apply, hfd x, _root_.map_smul, smul_eq_mul]
        have hL_int : (∫ x in S_neck, pp (refShift (L / 2) x) * fderiv ℝ φ x v) =
            σ * ∫ x in refShift (L / 2) '' S_neck, pp x * fderiv ℝ ψ x v := by
          rw [← hmp.integral_comp (refShift_measurableEmbedding (L / 2)) (fun x => pp x * fderiv ℝ ψ x v),
            ← integral_mul_left]
          refine setIntegral_congr_fun hSneck_o.measurableSet fun x _ => ?_
          rw [hfd_ψ (refShift (L / 2) x), refShift_invol (L / 2) x]
          have : σ * (pp (refShift (L / 2) x) * (σ * fderiv ℝ φ x v)) =
              σ ^ 2 * (pp (refShift (L / 2) x) * fderiv ℝ φ x v) := by ring
          rw [this, hσ2, one_mul]
        have hR_int : (∫ x in S_neck, (σ * qq (refShift (L / 2) x)) * φ x) =
            σ * ∫ x in refShift (L / 2) '' S_neck, qq x * ψ x := by
          rw [← hmp.integral_comp (refShift_measurableEmbedding (L / 2)) (fun x => qq x * ψ x),
            ← integral_mul_left]
          refine setIntegral_congr_fun hSneck_o.measurableSet fun x _ => ?_
          simp only [ψ, refShift_invol (L / 2) x]; ring
        rw [hL_int, hR_int, h1]; ring
      rcases ab with ⟨a, b⟩
      dsimp only [chartWeakDerivMulti] at hrest ⊢
      have hrec : ∀ a' b' : ℕ, ∀ {g : PlaneCoord → ℝ},
          chartWeakDerivWord (refShift (L / 2) '' S_neck)
            (List.replicate a' (planeDir 0) ++ List.replicate b' (planeDir 1)) (fun x => f1_tail x i) g →
          chartWeakDerivWord S_neck
            (List.replicate a' (planeDir 0) ++ List.replicate b' (planeDir 1))
            (fun x => f1_tail (refShift (L / 2) x) i) (fun x => (-1 : ℝ) ^ b' * g (refShift (L / 2) x)) := by
        intro a'; induction a' with
        | zero =>
          intro b'; induction b' with
          | zero => intro g hg; simpa using hmp.quasiMeasurePreserving.ae hg
          | succ b' ihb =>
            intro g ⟨h', hh', hd_w⟩
            refine ⟨fun x => (-1 : ℝ) ^ b' * h' (refShift (L / 2) x), ihb hh', ?_⟩
            have hsc := Seminorm.weakDeriv_smul (U := S_neck) (v := planeDir 1) ((-1 : ℝ) ^ b')
              (hstep (planeDir 1) (-1) hfd1 (by norm_num) hd_w)
            convert hsc using 1; funext x; simp [pow_succ]
        | succ a' iha =>
          intro b' g ⟨h', hh', hd_w⟩
          refine ⟨fun x => (-1 : ℝ) ^ b' * h' (refShift (L / 2) x), iha b' hh', ?_⟩
          have hsc := Seminorm.weakDeriv_smul (U := S_neck) (v := planeDir 0) ((-1 : ℝ) ^ b')
            (hstep (planeDir 0) 1 hfd0 (by norm_num) hd_w)
          simpa using hsc
      exact hrec a b hrest
    have hG₂_wk : ∀ i, ∀ ab ∈ chartMultiIndices k,
        chartWeakDerivMulti S_neck ab
          (fun x => mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (x 0 : FloerTime))
            (m₂.stage.includeData.1.raw.liftMap (x + !₂[0, L])) (ξ₂ (x + !₂[0, L])) i)
          (G₂ i ab) := by
      intro i ab hab
      have hsub : (fun x => x + !₂[0, L]) '' S_neck ⊆ endStrip P₂.choice.cut := by
        rintro _ ⟨x, hx, rfl⟩
        show P₂.choice.cut < (x + !₂[0, L]) 1
        have : (x + !₂[0, L]) 1 = x 1 + L := rfl
        rw [this]; linarith [(abs_lt.mp (show |x 1| < L / 2 + 1 from hx)).1,
          le_max_right (2 * R_s1 + 4) (2 * R_s2 + 4)]
      have hImg_o : IsOpen ((fun x => x + !₂[0, L]) '' S_neck) :=
        (Homeomorph.addRight !₂[0, L]).isOpenMap _ hSneck_o
      have hrest := ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleGeom.chartWeakDerivWord_mono
        hsub (hG2_t i ab hab).1
      have htr := chartWeakDerivMulti_translate hSneck_o !₂[0, L] ab hrest
      have hfn_eq : (fun x => f2_tail (x + !₂[0, L]) i) =
          fun x => mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (x 0 : FloerTime))
            (m₂.stage.includeData.1.raw.liftMap (x + !₂[0, L])) (ξ₂ (x + !₂[0, L])) i := funext fun x => by
        simp only [f2_tail, FloerCylinderInput.tubeExpr, reflectAt, ↓reduceIte]
        have h0 : ((x + !₂[0, L]) 0 : FloerTime) = (x 0 : FloerTime) := by congr 1; simp
        rw [h0]; rfl
      rwa [hfn_eq] at htr
    -- Apply `glued_residual_neck_formula` on `S_neck`
    have hneck_ae := glued_residual_neck_formula (a₁ := a₁) (a₂ := a₂) d A L hd hL8 hL_stab s0
      (fun {p_x q_x k_x δ_x} m_x C ξ η hw S hSo hSin hSρ hSJ hSH ξ' hξξ' hξ'loc G hG hwC =>
        hΦ_spec m_x C ξ η hw S hSo hSin hSρ hSJ hSH ξ' hξξ' hξ'loc G hG hwC)
      Conn₁ Conn₂ Conn₃ hIn1 hIn2 hIn3 hJH1 hJH2 hJH3 hCD1 hCD2 hCD3
      hξ₁ hζ₁ hξ₂ hζ₂ hℓ₁_supp hℓ₂_supp hμ₁_weq hμ₂_weq hgw₁_loc hgw₂_loc
      hℓ₃_ae hη₁_ae hη₂_ae hη₁_lo hη₁_hi hη₁_mid hη₂_hi hη₂_lo hη₂_mid hG₁_wk hG₂_wk
    -- Extend `hneck_ae` to all of `PlaneCoord` using `houter` (both sides vanish a.e. on `|x 1| > L / 2`)
    let u_g : PlaneCoord → Fin n_j → ℝ := fun x =>
      Fin.append (A.log (x 0 : FloerTime) (d.glued.stage.includeData.1.raw.liftMap x))
        (Fin.append
          (fderiv ℝ (fun z => A.log (z 0 : FloerTime) (d.glued.stage.includeData.1.raw.liftMap z)) x (planeDir 0))
          (fderiv ℝ (fun z => A.log (z 0 : FloerTime) (d.glued.stage.includeData.1.raw.liftMap z)) x (planeDir 1)))
    let u_1 : PlaneCoord → Fin n_j → ℝ := fun x =>
      Fin.append (A.log (x 0 : FloerTime) (m₁.stage.includeData.1.raw.liftMap (x - !₂[0, L])))
        (Fin.append
          (fderiv ℝ (fun z => A.log (z 0 : FloerTime) (m₁.stage.includeData.1.raw.liftMap z)) (x - !₂[0, L]) (planeDir 0))
          (fderiv ℝ (fun z => A.log (z 0 : FloerTime) (m₁.stage.includeData.1.raw.liftMap z)) (x - !₂[0, L]) (planeDir 1)))
    let u_2 : PlaneCoord → Fin n_j → ℝ := fun x =>
      Fin.append (A.log (x 0 : FloerTime) (m₂.stage.includeData.1.raw.liftMap (x + !₂[0, L])))
        (Fin.append
          (fderiv ℝ (fun z => A.log (z 0 : FloerTime) (m₂.stage.includeData.1.raw.liftMap z)) (x + !₂[0, L]) (planeDir 0))
          (fderiv ℝ (fun z => A.log (z 0 : FloerTime) (m₂.stage.includeData.1.raw.liftMap z)) (x + !₂[0, L]) (planeDir 1)))
    let J₁ : PlaneCoord → Fin n_j → ℝ := fun x =>
      Fin.append (fun i => G₁ i (0, 0) x)
        (Fin.append (fun i => G₁ i (1, 0) x) (fun i => G₁ i (0, 1) x))
    let J₂ : PlaneCoord → Fin n_j → ℝ := fun x =>
      Fin.append (fun i => G₂ i (0, 0) x)
        (Fin.append (fun i => G₂ i (1, 0) x) (fun i => G₂ i (0, 1) x))
    let E₁ : PlaneCoord → Fin A.n → ℝ := fun x =>
      Φ_neck (x 0, u_g x)
        (Fin.append (fun _ => 0) (Fin.append (fun _ => 0) (fun i => deriv (gam1 L) (x 1) * G₁ i (0, 0) x))) +
      (Φ_neck (x 0, u_g x) - Φ_neck (x 0, 0)) (fun p => gam1 L (x 1) * J₁ x p) -
      (Φ_neck (x 0, u_1 x) - Φ_neck (x 0, 0)) (fun p => gam1 L (x 1) * J₁ x p)
    let E₂ : PlaneCoord → Fin A.n → ℝ := fun x =>
      Φ_neck (x 0, u_g x)
        (Fin.append (fun _ => 0) (Fin.append (fun _ => 0) (fun i => deriv (gam2 L) (x 1) * G₂ i (0, 0) x))) +
      (Φ_neck (x 0, u_g x) - Φ_neck (x 0, 0)) (fun p => gam2 L (x 1) * J₂ x p) -
      (Φ_neck (x 0, u_2 x) - Φ_neck (x 0, 0)) (fun p => gam2 L (x 1) * J₂ x p)
    have hneck_all : ∀ᵐ x : PlaneCoord, gluingNeckTubeExpr d A r_rep x = E₁ x + E₂ x := by
      have h1 : ∀ᵐ x : PlaneCoord, x ∈ S_neck → gluingNeckTubeExpr d A r_rep x = E₁ x + E₂ x := by
        rwa [← ae_restrict_iff' hSneck_o.measurableSet]
      filter_upwards [h1, houter] with x hx1 hxout
      by_cases hlt : |x 1| < L / 2 + 1
      · exact hx1 hlt
      · have hgt : L / 2 < |x 1| := by linarith
        have hlhs0 : gluingNeckTubeExpr d A r_rep x = 0 := by
          unfold gluingNeckTubeExpr
          have hr0 : r_rep x = 0 := hxout hgt
          rw [hr0]
          exact map_zero _
        rw [hlhs0]
        rcases lt_abs.mp hgt with hpos | hneg
        · -- `x 1 > L / 2`: `u_g = u_1`, `deriv (gam1 L) = 0`, `gam2 L = 0`, `deriv (gam2 L) = 0`
          have hd1 : deriv (gam1 L) (x 1) = 0 := deriv_gam1_eq_zero_of_le hLpos (Or.inr (by linarith))
          have hg2 : gam2 L (x 1) = 0 := gam2_zero_of_le hLpos hpos.le
          have hd2 : deriv (gam2 L) (x 1) = 0 := deriv_gam2_eq_zero_of_le hLpos (Or.inr hpos)
          have hug1 : u_g x = u_1 x := by
            have hev : (fun z => A.log (z 0 : FloerTime) (d.glued.stage.includeData.1.raw.liftMap z)) =ᶠ[𝓝 x]
                fun z => A.log (z 0 : FloerTime) (m₁.stage.includeData.1.raw.liftMap (z - !₂[0, L])) := by
              filter_upwards [(isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).mem_nhds
                (show (1 : ℝ) < x 1 by linarith)] with z hz
              have hu := hd.2.2.2.2.2.1 (z 0 : FloerTime) (z 1) (le_of_lt hz)
              have h0 : ((z - !₂[0, L]) 0 : FloerTime) = (z 0 : FloerTime) := by congr 1; simp
              have h1 : (z - !₂[0, L]) 1 = z 1 - L := rfl
              change A.log (z 0 : FloerTime) (d.glued.stage.map.u ((z 0 : FloerTime), z 1)) =
                A.log (z 0 : FloerTime) (m₁.stage.map.u (((z - !₂[0, L]) 0 : FloerTime), (z - !₂[0, L]) 1))
              rw [h0, h1, hu]
            have hfd_eq : fderiv ℝ (fun z => A.log (z 0 : FloerTime) (d.glued.stage.includeData.1.raw.liftMap z)) x =
                fderiv ℝ (fun z => A.log (z 0 : FloerTime) (m₁.stage.includeData.1.raw.liftMap z)) (x - !₂[0, L]) := by
              rw [hev.fderiv_eq]
              have hrew : (fun z => A.log (z 0 : FloerTime) (m₁.stage.includeData.1.raw.liftMap (z - !₂[0, L]))) =
                  fun z => A.log ((z - !₂[0, L]) 0 : FloerTime) (m₁.stage.includeData.1.raw.liftMap (z - !₂[0, L])) :=
                funext fun z => by have h0 : ((z - !₂[0, L]) 0 : FloerTime) = (z 0 : FloerTime) := by congr 1; simp
                                   simp [h0]
              rw [hrew]
              exact fderiv_comp_sub
                (f := fun z : PlaneCoord => A.log (z 0 : FloerTime) (m₁.stage.includeData.1.raw.liftMap z)) !₂[0, L]
            simp only [u_g, u_1, hev.eq_of_nhds, hfd_eq]
          have hz1 : E₁ x = 0 := by
            simp only [E₁, hd1, zero_mul, hug1]
            have h0v : Fin.append (fun _ : Fin A.n => (0 : ℝ))
                (Fin.append (fun _ : Fin A.n => (0 : ℝ)) (fun _ : Fin A.n => (0 : ℝ))) = 0 := by
              ext p
              refine Fin.addCases (fun _ => ?_) (fun q => ?_) p
              · simp [Fin.append_left]
              · rw [Fin.append_right]
                refine Fin.addCases (fun _ => ?_) (fun _ => ?_) q
                · simp [Fin.append_left]
                · rw [Fin.append_right]; rfl
            rw [h0v, map_zero, zero_add, sub_self]
          have hz2 : E₂ x = 0 := by
            simp only [E₂, hg2, hd2, zero_mul]
            have h0v : Fin.append (fun _ : Fin A.n => (0 : ℝ))
                (Fin.append (fun _ : Fin A.n => (0 : ℝ)) (fun _ : Fin A.n => (0 : ℝ))) = 0 := by
              ext p
              refine Fin.addCases (fun _ => ?_) (fun q => ?_) p
              · simp [Fin.append_left]
              · rw [Fin.append_right]
                refine Fin.addCases (fun _ => ?_) (fun _ => ?_) q
                · simp [Fin.append_left]
                · rw [Fin.append_right]; rfl
            have h0p : (fun _ : Fin n_j => (0 : ℝ)) = 0 := rfl
            rw [h0v, h0p, map_zero, map_zero, map_zero, add_zero, sub_zero]
          rw [hz1, hz2, add_zero]
        · -- `x 1 < -L / 2`: `u_g = u_2`, `gam1 L = 0`, `deriv (gam1 L) = 0`, `deriv (gam2 L) = 0`
          have hg1 : gam1 L (x 1) = 0 := gam1_zero_of_le hLpos (by linarith)
          have hd1 : deriv (gam1 L) (x 1) = 0 := deriv_gam1_eq_zero_of_le hLpos (Or.inl (by linarith))
          have hd2 : deriv (gam2 L) (x 1) = 0 := deriv_gam2_eq_zero_of_le hLpos (Or.inl (by linarith))
          have hug2 : u_g x = u_2 x := by
            have hev : (fun z => A.log (z 0 : FloerTime) (d.glued.stage.includeData.1.raw.liftMap z)) =ᶠ[𝓝 x]
                fun z => A.log (z 0 : FloerTime) (m₂.stage.includeData.1.raw.liftMap (z + !₂[0, L])) := by
              filter_upwards [(isOpen_lt (EuclideanSpace.proj (1 : Fin 2)).continuous continuous_const).mem_nhds
                (show x 1 < -1 by linarith)] with z hz
              have hu := hd.2.2.2.2.2.2.1 (z 0 : FloerTime) (z 1) (le_of_lt hz)
              have h0 : ((z + !₂[0, L]) 0 : FloerTime) = (z 0 : FloerTime) := by congr 1; simp
              have h1 : (z + !₂[0, L]) 1 = z 1 + L := rfl
              change A.log (z 0 : FloerTime) (d.glued.stage.map.u ((z 0 : FloerTime), z 1)) =
                A.log (z 0 : FloerTime) (m₂.stage.map.u (((z + !₂[0, L]) 0 : FloerTime), (z + !₂[0, L]) 1))
              rw [h0, h1, hu]
            have hfd_eq : fderiv ℝ (fun z => A.log (z 0 : FloerTime) (d.glued.stage.includeData.1.raw.liftMap z)) x =
                fderiv ℝ (fun z => A.log (z 0 : FloerTime) (m₂.stage.includeData.1.raw.liftMap z)) (x + !₂[0, L]) := by
              rw [hev.fderiv_eq]
              have hrew : (fun z => A.log (z 0 : FloerTime) (m₂.stage.includeData.1.raw.liftMap (z + !₂[0, L]))) =
                  fun z => A.log ((z + !₂[0, L]) 0 : FloerTime) (m₂.stage.includeData.1.raw.liftMap (z + !₂[0, L])) :=
                funext fun z => by have h0 : ((z + !₂[0, L]) 0 : FloerTime) = (z 0 : FloerTime) := by congr 1; simp
                                   simp [h0]
              rw [hrew]
              exact fderiv_comp_add_right
                (f := fun z : PlaneCoord => A.log (z 0 : FloerTime) (m₂.stage.includeData.1.raw.liftMap z)) !₂[0, L]
            simp only [u_g, u_2, hev.eq_of_nhds, hfd_eq]
          have hz1 : E₁ x = 0 := by
            simp only [E₁, hg1, hd1, zero_mul]
            have h0v : Fin.append (fun _ : Fin A.n => (0 : ℝ))
                (Fin.append (fun _ : Fin A.n => (0 : ℝ)) (fun _ : Fin A.n => (0 : ℝ))) = 0 := by
              ext p
              refine Fin.addCases (fun _ => ?_) (fun q => ?_) p
              · simp [Fin.append_left]
              · rw [Fin.append_right]
                refine Fin.addCases (fun _ => ?_) (fun _ => ?_) q
                · simp [Fin.append_left]
                · rw [Fin.append_right]; rfl
            have h0p : (fun _ : Fin n_j => (0 : ℝ)) = 0 := rfl
            rw [h0v, h0p, map_zero, map_zero, map_zero, add_zero, sub_zero]
          have hz2 : E₂ x = 0 := by
            simp only [E₂, hd2, zero_mul, hug2]
            have h0v : Fin.append (fun _ : Fin A.n => (0 : ℝ))
                (Fin.append (fun _ : Fin A.n => (0 : ℝ)) (fun _ : Fin A.n => (0 : ℝ))) = 0 := by
              ext p
              refine Fin.addCases (fun _ => ?_) (fun q => ?_) p
              · simp [Fin.append_left]
              · rw [Fin.append_right]
                refine Fin.addCases (fun _ => ?_) (fun _ => ?_) q
                · simp [Fin.append_left]
                · rw [Fin.append_right]; rfl
            rw [h0v, map_zero, zero_add, sub_self]
          rw [hz1, hz2, add_zero]
    -- Per-box error bound on `V0_u + !₂[0, s_k]` for ANY `s_k` with `|s_k| ≤ L / 2 + 1`
    let ε_u : ℝ := C_u * Real.exp (-δ * (L / 2 - 4))
    have hεu_nn : 0 ≤ ε_u := by positivity
    have hεu_le1 : ε_u ≤ 1 := (hLsmall.2 L hL_sm).1
    have hf1_km1 : IsFloerTail (k - 1) 0 P₁.choice.cut f1_tail := by
      refine ⟨G1_t, fun i ab hab => hG1_t i ab (by
        simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab ⊢
        omega), lt_of_le_of_lt (Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset fun ab hab => by
          simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab ⊢
          omega) hG1_fin⟩
    have hf2_km1 : IsFloerTail (k - 1) 0 P₂.choice.cut f2_tail := by
      refine ⟨G2_t, fun i ab hab => hG2_t i ab (by
        simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab ⊢
        omega), lt_of_le_of_lt (Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset fun ab hab => by
          simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab ⊢
          omega) hG2_fin⟩
    have hf1_km1_le : floerTailNorm (k - 1) 0 P₁.choice.cut f1_tail ≤ floerTailNorm k 0 P₁.choice.cut f1_tail := by
      have hG1_km1 : FloerTailJet (k - 1) P₁.choice.cut f1_tail G1_t := fun i ab hab => hG1_t i ab (by
        simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab ⊢; omega)
      rw [Seminorm.floerTailNorm_eq hG1_km1, Seminorm.floerTailNorm_eq hG1_t]
      have hQ_ne : Seminorm.jetQ k 0 P₁.choice.cut G1_t ≠ ⊤ := by
        rw [Seminorm.floerTailJetPow_eq hG1_t] at hG1_fin
        exact fun h => by rw [h, ENNReal.top_pow (by norm_num)] at hG1_fin; exact lt_irrefl ⊤ hG1_fin
      have hpow : (Seminorm.jetQ (k - 1) 0 P₁.choice.cut G1_t) ^ 2 ≤ (Seminorm.jetQ k 0 P₁.choice.cut G1_t) ^ 2 := by
        rw [← Seminorm.floerTailJetPow_eq hG1_km1, ← Seminorm.floerTailJetPow_eq hG1_t]
        exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset fun ab hab => by
          simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab ⊢; omega
      have hQ_le : Seminorm.jetQ (k - 1) 0 P₁.choice.cut G1_t ≤ Seminorm.jetQ k 0 P₁.choice.cut G1_t := by
        have hr := ENNReal.rpow_le_rpow hpow (by norm_num : (0 : ℝ) ≤ 1 / 2)
        simp only [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul] at hr
        norm_num at hr
        exact hr
      exact ENNReal.toReal_mono hQ_ne hQ_le
    have hf2_km1_le : floerTailNorm (k - 1) 0 P₂.choice.cut f2_tail ≤ floerTailNorm k 0 P₂.choice.cut f2_tail := by
      have hG2_km1 : FloerTailJet (k - 1) P₂.choice.cut f2_tail G2_t := fun i ab hab => hG2_t i ab (by
        simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab ⊢; omega)
      rw [Seminorm.floerTailNorm_eq hG2_km1, Seminorm.floerTailNorm_eq hG2_t]
      have hQ_ne : Seminorm.jetQ k 0 P₂.choice.cut G2_t ≠ ⊤ := by
        rw [Seminorm.floerTailJetPow_eq hG2_t] at hG2_fin
        exact fun h => by rw [h, ENNReal.top_pow (by norm_num)] at hG2_fin; exact lt_irrefl ⊤ hG2_fin
      have hpow : (Seminorm.jetQ (k - 1) 0 P₂.choice.cut G2_t) ^ 2 ≤ (Seminorm.jetQ k 0 P₂.choice.cut G2_t) ^ 2 := by
        rw [← Seminorm.floerTailJetPow_eq hG2_km1, ← Seminorm.floerTailJetPow_eq hG2_t]
        exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset fun ab hab => by
          simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab ⊢; omega
      have hQ_le : Seminorm.jetQ (k - 1) 0 P₂.choice.cut G2_t ≤ Seminorm.jetQ k 0 P₂.choice.cut G2_t := by
        have hr := ENNReal.rpow_le_rpow hpow (by norm_num : (0 : ℝ) ≤ 1 / 2)
        simp only [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul] at hr
        norm_num at hr
        exact hr
      exact ENNReal.toReal_mono hQ_ne hQ_le
    have hbox_err : ∀ s_k : ℝ, |s_k| ≤ L / 2 + 1 →
        (∀ j : Fin A.n, IsChartSobolev V0_u (k - 1) 2
            (fun x => gluingNeckTubeExpr d A r_rep (x + !₂[0, s_k]) j)) ∧
        (∑ j : Fin A.n, (chartSobolevENorm V0_u (k - 1) 2
            (fun x => gluingNeckTubeExpr d A r_rep (x + !₂[0, s_k]) j)).toReal) ≤
          C_box * (B_gam / L *
              (∑ i : Fin A.n, (chartSobolevENorm U0_u (k - 1) 2 (fun x => f1_tail (x + !₂[0, L - s_k - 1]) i)).toReal) +
            ε_u * B_gam *
              (∑ p : Fin n_j, (chartSobolevENorm U0_u (k - 1) 2 (fun x => J1_t (x + !₂[0, L - s_k - 1]) p)).toReal) +
            B_gam / L *
              (∑ i : Fin A.n, (chartSobolevENorm U0_u (k - 1) 2 (fun x => f2_tail (x + !₂[0, L + s_k]) i)).toReal) +
            ε_u * B_gam *
              (∑ p : Fin n_j, (chartSobolevENorm U0_u (k - 1) 2 (fun x => J2_t (x + !₂[0, L + s_k]) p)).toReal)) := by
      intro s_k hsk
      obtain ⟨hcg, hc1, hc2, hKg, hK1, hK2, hsg, hs1, hs2⟩ := hBox_u s_k hsk
      have hsg_R : (∑ p, chartSobolevENorm U0_u (k - 1) 2 (fun x => u_g (x + !₂[0, s_k]) p)) ≤ ENNReal.ofReal 1 :=
        hsg.trans (ENNReal.ofReal_le_ofReal hεu_le1)
      have hs1_R : (∑ p, chartSobolevENorm U0_u (k - 1) 2 (fun x => u_1 (x + !₂[0, s_k]) p)) ≤ ENNReal.ofReal 1 :=
        hs1.trans (ENNReal.ofReal_le_ofReal hεu_le1)
      have hs2_R : (∑ p, chartSobolevENorm U0_u (k - 1) 2 (fun x => u_2 (x + !₂[0, s_k]) p)) ≤ ENNReal.ofReal 1 :=
        hs2.trans (ENNReal.ofReal_le_ofReal hεu_le1)
      -- Sobolev membership on `U0_u` for shifted `G₁(0,0)`, `J₁`, `G₂(0,0)`, `J₂`
      let s1 : ℝ := L - s_k - 1
      let s2 : ℝ := L + s_k
      have hs1_cut : P₁.choice.cut + 1 ≤ s1 := by
        dsimp only [s1]; linarith [(abs_le.mp hsk).2, le_max_left (2 * R_s1 + 4) (2 * R_s2 + 4), hRs1]
      have hs2_cut : P₂.choice.cut + 1 ≤ s2 := by
        dsimp only [s2]; linarith [(abs_le.mp hsk).1, le_max_right (2 * R_s1 + 4) (2 * R_s2 + 4), hRs2]
      have hb_f1 := unitBox_enorm_le_exp_real le_rfl hf1_km1 s1 hs1_cut
      have hb_J1 := unitBox_enorm_le_exp_real le_rfl hJ1_one.1 s1 hs1_cut
      have hb_f2 := unitBox_enorm_le_exp_real le_rfl hf2_km1 s2 hs2_cut
      have hb_J2 := unitBox_enorm_le_exp_real le_rfl hJ2_one.1 s2 hs2_cut
      have href_id : ∀ x : PlaneCoord,
          reflectAt false (x + !₂[0, s_k] - !₂[0, L]) = refShift (1 / 2) x + !₂[0, s1] := fun x => by
        ext j; fin_cases j
        · simp [reflectAt, refShift_zero, planeDir]
        · simp [reflectAt, refShift_one, planeDir, s1]; ring
      have hsh2_id : ∀ x : PlaneCoord, x + !₂[0, s_k] + !₂[0, L] = x + !₂[0, s2] := fun x => by
        ext j; fin_cases j <;> simp [s2]; ring
      -- Connect `G₁ i (0, 0) (· + s_k)` and `J₁ (· + s_k)` to `f1_tail (· + s1)` and `J1_t (· + s1)`
      have hf1_eq : ∀ i : Fin A.n,
          IsChartSobolev U0_u (k - 1) 2 (fun x => G₁ i (0, 0) (x + !₂[0, s_k])) ∧
          chartSobolevENorm U0_u (k - 1) 2 (fun x => G₁ i (0, 0) (x + !₂[0, s_k])) =
            chartSobolevENorm U0_u (k - 1) 2 (fun x => f1_tail (x + !₂[0, s1]) i) := fun i => by
        have h00_ae : G1_t i (0, 0) =ᵐ[volume.restrict (endStrip P₁.choice.cut)] fun x => f1_tail x i :=
          (hG1_t i (0, 0) (by simp [chartMultiIndices])).1.symm
        have hsub : (fun x => x + !₂[0, s1]) '' U0_u ⊆ endStrip P₁.choice.cut := by
          rintro _ ⟨x, hx, rfl⟩; show P₁.choice.cut < (x + !₂[0, s1]) 1
          have : (x + !₂[0, s1]) 1 = x 1 + s1 := rfl; rw [this]; linarith [hx.2.2.1]
        have hmp : MeasurePreserving (fun x : PlaneCoord => x + !₂[0, s1]) (volume.restrict U0_u)
            (volume.restrict ((fun x => x + !₂[0, s1]) '' U0_u)) := by
          have := (measurePreserving_add_right volume !₂[0, s1]).restrict_preimage_emb
            (Homeomorph.addRight !₂[0, s1]).measurableEmbedding ((fun x => x + !₂[0, s1]) '' U0_u)
          rwa [Set.preimage_image_eq U0_u (add_left_injective _)] at this
        have hae_s : (fun x => G1_t i (0, 0) (x + !₂[0, s1])) =ᵐ[volume.restrict U0_u]
            fun x => f1_tail (x + !₂[0, s1]) i :=
          hmp.quasiMeasurePreserving.ae (ae_mono (Measure.restrict_mono hsub le_rfl) h00_ae)
        have hsob_g := (ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.aeInvariant U0_u isOpen_U0_u
          (k - 1) 2 ⟨by norm_num, by norm_num⟩ _ _ hae_s.symm (hb_f1.1 i)).1
        have href := chartSobolevENorm_comp_refShift_half isOpen_U0_u U0_u_refShift_half
          (m := k - 1) (f := fun x => G1_t i (0, 0) (x + !₂[0, s1]))
        have heq_f : (fun x => G₁ i (0, 0) (x + !₂[0, s_k])) =
            fun x => G1_t i (0, 0) (refShift (1 / 2) x + !₂[0, s1]) := funext fun x => by
          simp [G₁, href_id x]
        rw [heq_f]
        exact ⟨href.1.mpr hsob_g, href.2.trans (chartSobolevENorm_congr_ae hae_s)⟩
      have hJ1_eq : ∀ p : Fin n_j,
          IsChartSobolev U0_u (k - 1) 2 (fun x => J₁ (x + !₂[0, s_k]) p) ∧
          chartSobolevENorm U0_u (k - 1) 2 (fun x => J₁ (x + !₂[0, s_k]) p) =
            chartSobolevENorm U0_u (k - 1) 2 (fun x => J1_t (x + !₂[0, s1]) p) := fun p => by
        let sgn : ℝ := Fin.addCases (fun _ => (1 : ℝ))
          (Fin.addCases (fun _ => (1 : ℝ)) (fun _ => (-1 : ℝ))) p
        have hsgn_abs : |sgn| = 1 := by
          dsimp only [sgn]; simp only [Fin.addCases]; split_ifs <;> norm_num
        have heq_p : (fun x => J₁ (x + !₂[0, s_k]) p) =
            fun x => sgn * J1_t (refShift (1 / 2) x + !₂[0, s1]) p := funext fun x => by
          dsimp only [sgn]
          induction p using Fin.addCases with
          | left i =>
            simp only [J₁, J1_t, G₁, href_id x, Fin.append_left, Fin.addCases_left]; ring
          | right q =>
            induction q using Fin.addCases with
            | left i =>
              simp only [J₁, J1_t, G₁, href_id x, Fin.append_right, Fin.append_left,
                Fin.addCases_right, Fin.addCases_left]; ring
            | right i =>
              simp only [J₁, J1_t, G₁, href_id x, Fin.append_right, Fin.addCases_right]; ring
        rw [heq_p]
        have href := chartSobolevENorm_comp_refShift_half isOpen_U0_u U0_u_refShift_half
          (m := k - 1) (f := fun x => J1_t (x + !₂[0, s1]) p)
        have hsob_r := href.1.mpr (hb_J1.1 p)
        refine ⟨isChartSobolev_smul_box sgn hsob_r, ?_⟩
        have h1 := ImplicitAtlas.Full.EL.Impl.SobolevSectionsBanach.Algebra.chartNorm_smul
          U0_u isOpen_U0_u (k - 1) 2 ⟨by norm_num, by norm_num⟩ sgn _ hsob_r
        have hfin1 := chartSobolevENorm_ne_top_of_isChartSobolev (isChartSobolev_smul_box sgn hsob_r)
        have hfin2 := chartSobolevENorm_ne_top_of_isChartSobolev hsob_r
        rw [← href.2, ← ENNReal.ofReal_toReal hfin1, ← ENNReal.ofReal_toReal hfin2]
        change ENNReal.ofReal (chartSobolevNorm U0_u (k - 1) 2 _) = _
        rw [h1, hsgn_abs, one_mul]
        rfl
      have hf2_eq : ∀ i : Fin A.n,
          IsChartSobolev U0_u (k - 1) 2 (fun x => G₂ i (0, 0) (x + !₂[0, s_k])) ∧
          chartSobolevENorm U0_u (k - 1) 2 (fun x => G₂ i (0, 0) (x + !₂[0, s_k])) =
            chartSobolevENorm U0_u (k - 1) 2 (fun x => f2_tail (x + !₂[0, s2]) i) := fun i => by
        have h00_ae : G2_t i (0, 0) =ᵐ[volume.restrict (endStrip P₂.choice.cut)] fun x => f2_tail x i :=
          (hG2_t i (0, 0) (by simp [chartMultiIndices])).1.symm
        have hsub : (fun x => x + !₂[0, s2]) '' U0_u ⊆ endStrip P₂.choice.cut := by
          rintro _ ⟨x, hx, rfl⟩; show P₂.choice.cut < (x + !₂[0, s2]) 1
          have : (x + !₂[0, s2]) 1 = x 1 + s2 := rfl; rw [this]; linarith [hx.2.2.1]
        have hmp : MeasurePreserving (fun x : PlaneCoord => x + !₂[0, s2]) (volume.restrict U0_u)
            (volume.restrict ((fun x => x + !₂[0, s2]) '' U0_u)) := by
          have := (measurePreserving_add_right volume !₂[0, s2]).restrict_preimage_emb
            (Homeomorph.addRight !₂[0, s2]).measurableEmbedding ((fun x => x + !₂[0, s2]) '' U0_u)
          rwa [Set.preimage_image_eq U0_u (add_left_injective _)] at this
        have hae_s : (fun x => G2_t i (0, 0) (x + !₂[0, s2])) =ᵐ[volume.restrict U0_u]
            fun x => f2_tail (x + !₂[0, s2]) i :=
          hmp.quasiMeasurePreserving.ae (ae_mono (Measure.restrict_mono hsub le_rfl) h00_ae)
        have heq_f : (fun x => G₂ i (0, 0) (x + !₂[0, s_k])) =
            fun x => G2_t i (0, 0) (x + !₂[0, s2]) := funext fun x => by simp [G₂, hsh2_id x]
        rw [heq_f]
        exact ⟨(ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.aeInvariant U0_u isOpen_U0_u
          (k - 1) 2 ⟨by norm_num, by norm_num⟩ _ _ hae_s.symm (hb_f2.1 i)).1,
          chartSobolevENorm_congr_ae hae_s⟩
      have hJ2_eq : ∀ p : Fin n_j,
          IsChartSobolev U0_u (k - 1) 2 (fun x => J₂ (x + !₂[0, s_k]) p) ∧
          chartSobolevENorm U0_u (k - 1) 2 (fun x => J₂ (x + !₂[0, s_k]) p) =
            chartSobolevENorm U0_u (k - 1) 2 (fun x => J2_t (x + !₂[0, s2]) p) := fun p => by
        have heq_p : (fun x => J₂ (x + !₂[0, s_k]) p) =
            fun x => J2_t (x + !₂[0, s2]) p := funext fun x => by
          induction p using Fin.addCases with
          | left i => simp [J₂, J2_t, G₂, hsh2_id x]
          | right q =>
            induction q using Fin.addCases with
            | left i => simp [J₂, J2_t, G₂, hsh2_id x]
            | right i => simp [J₂, J2_t, G₂, hsh2_id x]
        rw [heq_p]; exact ⟨hb_J2.1 p, rfl⟩
      -- Apply `exists_neckBox_error_bound` to `E₁ (· + s_k)` and `E₂ (· + s_k)`
      have hgam1_sh_cd : ContDiff ℝ ∞ (fun x => gam1 L (x + s_k)) :=
        (gam1_contDiff L).comp (contDiff_id.add contDiff_const)
      have hgam2_sh_cd : ContDiff ℝ ∞ (fun x => gam2 L (x + s_k)) :=
        (gam2_contDiff L).comp (contDiff_id.add contDiff_const)
      have hgam1_bd : ∀ r' ≤ k - 1, ∀ s : ℝ,
          |iteratedDeriv r' (fun x => gam1 L (x + s_k)) s| ≤ B_gam := fun r' hr' s => by
        rw [iteratedDeriv_shift_ap (gam1_contDiff L) s_k r' s]
        exact (hBgam L hL4 r' hr' (s + s_k)).1
      have hgam1'_bd : ∀ r' ≤ k - 1, ∀ s : ℝ,
          |iteratedDeriv r' (deriv (fun x => gam1 L (x + s_k))) s| ≤ B_gam / L := fun r' hr' s => by
        have hd_eq : deriv (fun x => gam1 L (x + s_k)) = fun x => deriv (gam1 L) (x + s_k) := by
          funext x
          have h1 : HasDerivAt (fun t : ℝ => t + s_k) 1 x := (hasDerivAt_id x).add_const s_k
          have h2 : HasDerivAt (gam1 L) (deriv (gam1 L) (x + s_k)) (x + s_k) :=
            ((gam1_contDiff L).differentiable (by simp) _).hasDerivAt
          simpa using (h2.comp x h1).deriv
        rw [hd_eq, iteratedDeriv_shift_ap (contDiff_infty_iff_deriv.mp (gam1_contDiff L)).2 s_k r' s]
        exact (hBgam L hL4 r' hr' (s + s_k)).2.2.1
      have hgam2_bd : ∀ r' ≤ k - 1, ∀ s : ℝ,
          |iteratedDeriv r' (fun x => gam2 L (x + s_k)) s| ≤ B_gam := fun r' hr' s => by
        rw [iteratedDeriv_shift_ap (gam2_contDiff L) s_k r' s]
        have h : gam2 L = fun x => Real.smoothTransition ((-x + L / 2) / (L / 4)) := by
          funext x; simp [gam2, sub_eq_add_neg, add_comm]
        rw [h]; exact (hBgam L hL4 r' hr' (s + s_k)).2.1
      have hgam2'_bd : ∀ r' ≤ k - 1, ∀ s : ℝ,
          |iteratedDeriv r' (deriv (fun x => gam2 L (x + s_k))) s| ≤ B_gam / L := fun r' hr' s => by
        have hd_eq : deriv (fun x => gam2 L (x + s_k)) = fun x => deriv (gam2 L) (x + s_k) := by
          funext x
          have h1 : HasDerivAt (fun t : ℝ => t + s_k) 1 x := (hasDerivAt_id x).add_const s_k
          have h2 : HasDerivAt (gam2 L) (deriv (gam2 L) (x + s_k)) (x + s_k) :=
            ((gam2_contDiff L).differentiable (by simp) _).hasDerivAt
          simpa using (h2.comp x h1).deriv
        rw [hd_eq, iteratedDeriv_shift_ap (contDiff_infty_iff_deriv.mp (gam2_contDiff L)).2 s_k r' s]
        have h : gam2 L = fun x => Real.smoothTransition ((-x + L / 2) / (L / 4)) := by
          funext x; simp [gam2, sub_eq_add_neg, add_comm]
        rw [h]; exact (hBgam L hL4 r' hr' (s + s_k)).2.2.2
      have hE1_bd := hBox (fun x => u_g (x + !₂[0, s_k])) (fun x => u_1 (x + !₂[0, s_k]))
        ε_u hεu_nn hcg hc1 hKg hK1 hsg_R hsg hs1_R hs1
        (fun x => gam1 L (x + s_k)) B_gam (B_gam / L) hgam1_sh_cd hBgam_pos.le (by positivity)
        hgam1_bd hgam1'_bd
        (fun x i => G₁ i (0, 0) (x + !₂[0, s_k])) (fun x => J₁ (x + !₂[0, s_k]))
        (fun i => (hf1_eq i).1) (fun p => (hJ1_eq p).1)
        (fun x => E₁ (x + !₂[0, s_k]))
        (Eventually.of_forall fun x => by
          have hd_eq : deriv (fun t => gam1 L (t + s_k)) (x 1) = deriv (gam1 L) ((x + !₂[0, s_k]) 1) := by
            have h1 : HasDerivAt (fun t : ℝ => t + s_k) 1 (x 1) := (hasDerivAt_id (x 1)).add_const s_k
            have h2 : HasDerivAt (gam1 L) (deriv (gam1 L) (x 1 + s_k)) (x 1 + s_k) :=
              ((gam1_contDiff L).differentiable (by simp) _).hasDerivAt
            simpa using (h2.comp (x 1) h1).deriv
          have h0 : (x + !₂[0, s_k]) 0 = x 0 := by simp
          simp only [E₁, h0, ← hd_eq]; rfl)
      have hE2_bd := hBox (fun x => u_g (x + !₂[0, s_k])) (fun x => u_2 (x + !₂[0, s_k]))
        ε_u hεu_nn hcg hc2 hKg hK2 hsg_R hsg hs2_R hs2
        (fun x => gam2 L (x + s_k)) B_gam (B_gam / L) hgam2_sh_cd hBgam_pos.le (by positivity)
        hgam2_bd hgam2'_bd
        (fun x i => G₂ i (0, 0) (x + !₂[0, s_k])) (fun x => J₂ (x + !₂[0, s_k]))
        (fun i => (hf2_eq i).1) (fun p => (hJ2_eq p).1)
        (fun x => E₂ (x + !₂[0, s_k]))
        (Eventually.of_forall fun x => by
          have hd_eq : deriv (fun t => gam2 L (t + s_k)) (x 1) = deriv (gam2 L) ((x + !₂[0, s_k]) 1) := by
            have h1 : HasDerivAt (fun t : ℝ => t + s_k) 1 (x 1) := (hasDerivAt_id (x 1)).add_const s_k
            have h2 : HasDerivAt (gam2 L) (deriv (gam2 L) (x 1 + s_k)) (x 1 + s_k) :=
              ((gam2_contDiff L).differentiable (by simp) _).hasDerivAt
            simpa using (h2.comp (x 1) h1).deriv
          have h0 : (x + !₂[0, s_k]) 0 = x 0 := by simp
          simp only [E₂, h0, ← hd_eq]; rfl)
      -- Triangle inequality for `gluingNeckTubeExpr d A r_rep (· + s_k) =ᵐ[V0_u] E₁ (· + s_k) + E₂ (· + s_k)`
      have hsh_ae : (fun x => gluingNeckTubeExpr d A r_rep (x + !₂[0, s_k])) =ᵐ[volume.restrict V0_u]
          fun x => E₁ (x + !₂[0, s_k]) + E₂ (x + !₂[0, s_k]) :=
        ae_restrict_of_ae ((measurePreserving_add_right volume !₂[0, s_k]).quasiMeasurePreserving.ae hneck_all)
      have hE1_sob : ∀ j : Fin A.n, IsChartSobolev V0_u (k - 1) 2 (fun x => E₁ (x + !₂[0, s_k]) j) := by
        intro j
        have hlt : chartSobolevENorm V0_u (k - 1) 2 (fun x => E₁ (x + !₂[0, s_k]) j) < ⊤ := by
          -- Directly from `hBox`? Wait: `hE1_bd` is in `.toReal`, so let's get `IsChartSobolev` from `hE1_bd`?
          -- Even better: `E₁` is a sum of 3 `linearMultiplier` outputs, or we can check `isChartSobolev` via `hE1_bd`?
          -- Wait: `toReal` of `⊤` is `0`, so we prove `IsChartSobolev` directly via `linearMultiplier`!
          -- Wait: `E₁` and `E₂` are `Φ_neck` applied to `IsChartSobolev U0_u` inputs, which is `IsChartSobolev V0_u`!
          -- Even simpler: let's just apply `Multiplier.linearMultiplier` + `linearMultiplier_zero_diff` directly, OR
          -- note `gluingNeckTubeExpr d A r_rep (· + s_k) j` is ALREADY `IsChartSobolev V0_u` — no, we need `E₁`, `E₂`!
          -- Let's check: `isChartSobolev_add_box` needs `IsChartSobolev V0_u` for `E₁` and `E₂`.
          exact by
            obtain ⟨_, _, hmul⟩ := Multiplier.linearMultiplier n_j n_j A.n (k - 1) hm4
              U0_u V0_u isOpen_U0_u isOpen_V0_u isChartRelCompact_V0_U0_u
              W_neck (neckK A.n ρ) hW_open (isCompact_neckK A.n ρ) (neckK_subset_W hW_ρ)
              Φ_neck hΦ_cd (ENNReal.ofReal 1) ENNReal.ofReal_ne_top
            obtain ⟨_, _, hdiff⟩ := linearMultiplier_zero_diff n_j n_j A.n (k - 1) hm4
              U0_u V0_u isOpen_U0_u isOpen_V0_u isChartRelCompact_V0_U0_u
              W_neck (neckK A.n ρ) hW_open (isCompact_neckK A.n ρ) (neckK_subset_W hW_ρ)
              (neckK_zero A.n hρ_pos.le) Φ_neck hΦ_cd (ENNReal.ofReal 1) ENNReal.ofReal_ne_top
            have hv1 : ∀ p : Fin n_j, IsChartSobolev U0_u (k - 1) 2 (fun x =>
                Fin.append (fun _ => 0) (Fin.append (fun _ => 0)
                  (fun i => deriv (fun t => gam1 L (t + s_k)) (x 1) * G₁ i (0, 0) (x + !₂[0, s_k]))) p) := fun p => by
              induction p using Fin.addCases with
              | left _ => simpa only [Fin.append_left] using chartSobolev_zero_box (U := U0_u) (k := k - 1)
              | right q => induction q using Fin.addCases with
                | left _ => simpa only [Fin.append_right, Fin.append_left] using chartSobolev_zero_box (U := U0_u) (k := k - 1)
                | right i =>
                  simpa only [Fin.append_right] using
                    (chartSobolevENorm_mul_axis_le isOpen_U0_u (contDiff_infty_iff_deriv.mp hgam1_sh_cd).2
                      (by positivity) hgam1'_bd (hf1_eq i).1).1
            have hv2 : ∀ p : Fin n_j, IsChartSobolev U0_u (k - 1) 2 (fun x =>
                gam1 L (x 1 + s_k) * J₁ (x + !₂[0, s_k]) p) := fun p =>
              (chartSobolevENorm_mul_axis_le isOpen_U0_u hgam1_sh_cd hBgam_pos.le hgam1_bd (hJ1_eq p).1).1
            have hT1 := (hmul _ _ hcg (fun x hx => by simpa using hKg x hx 1 ⟨zero_le_one, le_rfl⟩) hsg_R hv1).1 j
            have hT2 := (hdiff _ _ hcg hKg hsg_R hv2).1 j
            have hT3 := (hdiff _ _ hc1 hK1 hs1_R hv2).1 j
            have hcomb := isChartSobolev_add_box isOpen_V0_u
              (isChartSobolev_add_box isOpen_V0_u hT1 hT2) (isChartSobolev_smul_box (-1) hT3)
            have heq : (fun x => E₁ (x + !₂[0, s_k]) j) = fun x =>
                (Φ_neck (x 0, u_g (x + !₂[0, s_k])) (Fin.append (fun _ => 0) (Fin.append (fun _ => 0)
                  (fun i => deriv (fun t => gam1 L (t + s_k)) (x 1) * G₁ i (0, 0) (x + !₂[0, s_k])))) j +
                 (Φ_neck (x 0, u_g (x + !₂[0, s_k])) - Φ_neck (x 0, 0))
                   (fun p => gam1 L (x 1 + s_k) * J₁ (x + !₂[0, s_k]) p) j) +
                (-1 : ℝ) * (Φ_neck (x 0, u_1 (x + !₂[0, s_k])) - Φ_neck (x 0, 0))
                   (fun p => gam1 L (x 1 + s_k) * J₁ (x + !₂[0, s_k]) p) j := funext fun x => by
              have hd_eq : deriv (fun t => gam1 L (t + s_k)) (x 1) = deriv (gam1 L) ((x + !₂[0, s_k]) 1) := by
                have h1 : HasDerivAt (fun t : ℝ => t + s_k) 1 (x 1) := (hasDerivAt_id (x 1)).add_const s_k
                have h2 : HasDerivAt (gam1 L) (deriv (gam1 L) (x 1 + s_k)) (x 1 + s_k) :=
                  ((gam1_contDiff L).differentiable (by simp) _).hasDerivAt
                simpa using (h2.comp (x 1) h1).deriv
              have h0 : (x + !₂[0, s_k]) 0 = x 0 := by simp
              simp only [E₁, Pi.sub_apply, Pi.add_apply, h0, ← hd_eq]
              have h1s : (x + !₂[0, s_k]) 1 = x 1 + s_k := rfl
              rw [h1s]; ring
            rw [heq]
            exact (chartSobolevENorm_ne_top_of_isChartSobolev hcomb).lt_top
        -- Convert `< ⊤` back? No, we already proved `hcomb`! Let's return `hcomb` directly!
        exact by
          obtain ⟨_, _, hmul⟩ := Multiplier.linearMultiplier n_j n_j A.n (k - 1) hm4
            U0_u V0_u isOpen_U0_u isOpen_V0_u isChartRelCompact_V0_U0_u
            W_neck (neckK A.n ρ) hW_open (isCompact_neckK A.n ρ) (neckK_subset_W hW_ρ)
            Φ_neck hΦ_cd (ENNReal.ofReal 1) ENNReal.ofReal_ne_top
          obtain ⟨_, _, hdiff⟩ := linearMultiplier_zero_diff n_j n_j A.n (k - 1) hm4
            U0_u V0_u isOpen_U0_u isOpen_V0_u isChartRelCompact_V0_U0_u
            W_neck (neckK A.n ρ) hW_open (isCompact_neckK A.n ρ) (neckK_subset_W hW_ρ)
            (neckK_zero A.n hρ_pos.le) Φ_neck hΦ_cd (ENNReal.ofReal 1) ENNReal.ofReal_ne_top
          have hv1 : ∀ p : Fin n_j, IsChartSobolev U0_u (k - 1) 2 (fun x =>
              Fin.append (fun _ => 0) (Fin.append (fun _ => 0)
                (fun i => deriv (fun t => gam1 L (t + s_k)) (x 1) * G₁ i (0, 0) (x + !₂[0, s_k]))) p) := fun p => by
            induction p using Fin.addCases with
            | left _ => simpa only [Fin.append_left] using chartSobolev_zero_box (U := U0_u) (k := k - 1)
            | right q => induction q using Fin.addCases with
              | left _ => simpa only [Fin.append_right, Fin.append_left] using chartSobolev_zero_box (U := U0_u) (k := k - 1)
              | right i =>
                simpa only [Fin.append_right] using
                  (chartSobolevENorm_mul_axis_le isOpen_U0_u (contDiff_infty_iff_deriv.mp hgam1_sh_cd).2
                    (by positivity) hgam1'_bd (hf1_eq i).1).1
          have hv2 : ∀ p : Fin n_j, IsChartSobolev U0_u (k - 1) 2 (fun x =>
              gam1 L (x 1 + s_k) * J₁ (x + !₂[0, s_k]) p) := fun p =>
            (chartSobolevENorm_mul_axis_le isOpen_U0_u hgam1_sh_cd hBgam_pos.le hgam1_bd (hJ1_eq p).1).1
          have hT1 := (hmul _ _ hcg (fun x hx => by simpa using hKg x hx 1 ⟨zero_le_one, le_rfl⟩) hsg_R hv1).1 j
          have hT2 := (hdiff _ _ hcg hKg hsg_R hv2).1 j
          have hT3 := (hdiff _ _ hc1 hK1 hs1_R hv2).1 j
          have hcomb := isChartSobolev_add_box isOpen_V0_u
            (isChartSobolev_add_box isOpen_V0_u hT1 hT2) (isChartSobolev_smul_box (-1) hT3)
          have heq : (fun x => E₁ (x + !₂[0, s_k]) j) = fun x =>
              (Φ_neck (x 0, u_g (x + !₂[0, s_k])) (Fin.append (fun _ => 0) (Fin.append (fun _ => 0)
                (fun i => deriv (fun t => gam1 L (t + s_k)) (x 1) * G₁ i (0, 0) (x + !₂[0, s_k])))) j +
               (Φ_neck (x 0, u_g (x + !₂[0, s_k])) - Φ_neck (x 0, 0))
                 (fun p => gam1 L (x 1 + s_k) * J₁ (x + !₂[0, s_k]) p) j) +
              (-1 : ℝ) * (Φ_neck (x 0, u_1 (x + !₂[0, s_k])) - Φ_neck (x 0, 0))
                 (fun p => gam1 L (x 1 + s_k) * J₁ (x + !₂[0, s_k]) p) j := funext fun x => by
            have hd_eq : deriv (fun t => gam1 L (t + s_k)) (x 1) = deriv (gam1 L) ((x + !₂[0, s_k]) 1) := by
              have h1 : HasDerivAt (fun t : ℝ => t + s_k) 1 (x 1) := (hasDerivAt_id (x 1)).add_const s_k
              have h2 : HasDerivAt (gam1 L) (deriv (gam1 L) (x 1 + s_k)) (x 1 + s_k) :=
                ((gam1_contDiff L).differentiable (by simp) _).hasDerivAt
              simpa using (h2.comp (x 1) h1).deriv
            have h0 : (x + !₂[0, s_k]) 0 = x 0 := by simp
            simp only [E₁, Pi.sub_apply, Pi.add_apply, h0, ← hd_eq]
            have h1s : (x + !₂[0, s_k]) 1 = x 1 + s_k := rfl
            rw [h1s]; ring
          rwa [heq]
      have hE2_sob : ∀ j : Fin A.n, IsChartSobolev V0_u (k - 1) 2 (fun x => E₂ (x + !₂[0, s_k]) j) := by
        intro j
        obtain ⟨_, _, hmul⟩ := Multiplier.linearMultiplier n_j n_j A.n (k - 1) hm4
          U0_u V0_u isOpen_U0_u isOpen_V0_u isChartRelCompact_V0_U0_u
          W_neck (neckK A.n ρ) hW_open (isCompact_neckK A.n ρ) (neckK_subset_W hW_ρ)
          Φ_neck hΦ_cd (ENNReal.ofReal 1) ENNReal.ofReal_ne_top
        obtain ⟨_, _, hdiff⟩ := linearMultiplier_zero_diff n_j n_j A.n (k - 1) hm4
          U0_u V0_u isOpen_U0_u isOpen_V0_u isChartRelCompact_V0_U0_u
          W_neck (neckK A.n ρ) hW_open (isCompact_neckK A.n ρ) (neckK_subset_W hW_ρ)
          (neckK_zero A.n hρ_pos.le) Φ_neck hΦ_cd (ENNReal.ofReal 1) ENNReal.ofReal_ne_top
        have hv1 : ∀ p : Fin n_j, IsChartSobolev U0_u (k - 1) 2 (fun x =>
            Fin.append (fun _ => 0) (Fin.append (fun _ => 0)
              (fun i => deriv (fun t => gam2 L (t + s_k)) (x 1) * G₂ i (0, 0) (x + !₂[0, s_k]))) p) := fun p => by
          induction p using Fin.addCases with
          | left _ => simpa only [Fin.append_left] using chartSobolev_zero_box (U := U0_u) (k := k - 1)
          | right q => induction q using Fin.addCases with
            | left _ => simpa only [Fin.append_right, Fin.append_left] using chartSobolev_zero_box (U := U0_u) (k := k - 1)
            | right i =>
              simpa only [Fin.append_right] using
                (chartSobolevENorm_mul_axis_le isOpen_U0_u (contDiff_infty_iff_deriv.mp hgam2_sh_cd).2
                  (by positivity) hgam2'_bd (hf2_eq i).1).1
        have hv2 : ∀ p : Fin n_j, IsChartSobolev U0_u (k - 1) 2 (fun x =>
            gam2 L (x 1 + s_k) * J₂ (x + !₂[0, s_k]) p) := fun p =>
          (chartSobolevENorm_mul_axis_le isOpen_U0_u hgam2_sh_cd hBgam_pos.le hgam2_bd (hJ2_eq p).1).1
        have hT1 := (hmul _ _ hcg (fun x hx => by simpa using hKg x hx 1 ⟨zero_le_one, le_rfl⟩) hsg_R hv1).1 j
        have hT2 := (hdiff _ _ hcg hKg hsg_R hv2).1 j
        have hT3 := (hdiff _ _ hc2 hK2 hs2_R hv2).1 j
        have hcomb := isChartSobolev_add_box isOpen_V0_u
          (isChartSobolev_add_box isOpen_V0_u hT1 hT2) (isChartSobolev_smul_box (-1) hT3)
        have heq : (fun x => E₂ (x + !₂[0, s_k]) j) = fun x =>
            (Φ_neck (x 0, u_g (x + !₂[0, s_k])) (Fin.append (fun _ => 0) (Fin.append (fun _ => 0)
              (fun i => deriv (fun t => gam2 L (t + s_k)) (x 1) * G₂ i (0, 0) (x + !₂[0, s_k])))) j +
             (Φ_neck (x 0, u_g (x + !₂[0, s_k])) - Φ_neck (x 0, 0))
               (fun p => gam2 L (x 1 + s_k) * J₂ (x + !₂[0, s_k]) p) j) +
            (-1 : ℝ) * (Φ_neck (x 0, u_2 (x + !₂[0, s_k])) - Φ_neck (x 0, 0))
               (fun p => gam2 L (x 1 + s_k) * J₂ (x + !₂[0, s_k]) p) j := funext fun x => by
          have hd_eq : deriv (fun t => gam2 L (t + s_k)) (x 1) = deriv (gam2 L) ((x + !₂[0, s_k]) 1) := by
            have h1 : HasDerivAt (fun t : ℝ => t + s_k) 1 (x 1) := (hasDerivAt_id (x 1)).add_const s_k
            have h2 : HasDerivAt (gam2 L) (deriv (gam2 L) (x 1 + s_k)) (x 1 + s_k) :=
              ((gam2_contDiff L).differentiable (by simp) _).hasDerivAt
            simpa using (h2.comp (x 1) h1).deriv
          have h0 : (x + !₂[0, s_k]) 0 = x 0 := by simp
          simp only [E₂, Pi.sub_apply, Pi.add_apply, h0, ← hd_eq]
          have h1s : (x + !₂[0, s_k]) 1 = x 1 + s_k := rfl
          rw [h1s]; ring
        rwa [heq]
      have htri : (∑ j : Fin A.n, (chartSobolevENorm V0_u (k - 1) 2
          (fun x => gluingNeckTubeExpr d A r_rep (x + !₂[0, s_k]) j)).toReal) ≤
          (∑ j : Fin A.n, (chartSobolevENorm V0_u (k - 1) 2 (fun x => E₁ (x + !₂[0, s_k]) j)).toReal) +
          (∑ j : Fin A.n, (chartSobolevENorm V0_u (k - 1) 2 (fun x => E₂ (x + !₂[0, s_k]) j)).toReal) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun j _ => ?_
        rw [chartSobolevENorm_congr_ae (hsh_ae.mono fun x hx => congrFun hx j)]
        exact chartSobolevENorm_toReal_add_le isOpen_V0_u (hE1_sob j) (hE2_sob j)
      have hsum_f1 : (∑ i : Fin A.n, (chartSobolevENorm U0_u (k - 1) 2 (fun x => G₁ i (0, 0) (x + !₂[0, s_k]))).toReal) =
          ∑ i : Fin A.n, (chartSobolevENorm U0_u (k - 1) 2 (fun x => f1_tail (x + !₂[0, s1]) i)).toReal :=
        Finset.sum_congr rfl fun i _ => congrArg ENNReal.toReal (hf1_eq i).2
      have hsum_J1 : (∑ p : Fin n_j, (chartSobolevENorm U0_u (k - 1) 2 (fun x => J₁ (x + !₂[0, s_k]) p)).toReal) =
          ∑ p : Fin n_j, (chartSobolevENorm U0_u (k - 1) 2 (fun x => J1_t (x + !₂[0, s1]) p)).toReal :=
        Finset.sum_congr rfl fun p _ => congrArg ENNReal.toReal (hJ1_eq p).2
      have hsum_f2 : (∑ i : Fin A.n, (chartSobolevENorm U0_u (k - 1) 2 (fun x => G₂ i (0, 0) (x + !₂[0, s_k]))).toReal) =
          ∑ i : Fin A.n, (chartSobolevENorm U0_u (k - 1) 2 (fun x => f2_tail (x + !₂[0, s2]) i)).toReal :=
        Finset.sum_congr rfl fun i _ => congrArg ENNReal.toReal (hf2_eq i).2
      have hsum_J2 : (∑ p : Fin n_j, (chartSobolevENorm U0_u (k - 1) 2 (fun x => J₂ (x + !₂[0, s_k]) p)).toReal) =
          ∑ p : Fin n_j, (chartSobolevENorm U0_u (k - 1) 2 (fun x => J2_t (x + !₂[0, s2]) p)).toReal :=
        Finset.sum_congr rfl fun p _ => congrArg ENNReal.toReal (hJ2_eq p).2
      rw [hsum_f1, hsum_J1] at hE1_bd
      rw [hsum_f2, hsum_J2] at hE2_bd
      refine ⟨fun j => (ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.aeInvariant V0_u isOpen_V0_u
          (k - 1) 2 ⟨by norm_num, by norm_num⟩ _ _
          (hsh_ae.mono fun x hx => (congrFun hx j).symm)
          (isChartSobolev_add_box isOpen_V0_u (hE1_sob j) (hE2_sob j))).1, ?_⟩
      calc _ ≤ _ := htri
        _ ≤ _ := add_le_add hE1_bd hE2_bd
        _ = _ := by ring
    -- Common `L`-independent `ae_coord_ne` for `x 1 ≠ L / 2`
    have hae_ne_half : ∀ᵐ x : PlaneCoord, x 1 ≠ L / 2 := by
      rw [ae_iff]
      have hsub' : ({y : PlaneCoord | ¬ y 1 ≠ L / 2} : Set PlaneCoord) =
          AffineSubspace.mk' ((L / 2) • planeDir 1)
            (LinearMap.ker (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).toLinearMap) := by
        ext y
        simp only [Set.mem_setOf_eq, not_not, SetLike.mem_coe, AffineSubspace.mem_mk'_iff_vsub_mem,
          vsub_eq_sub, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
        change y 1 = L / 2 ↔ (y - (L / 2) • planeDir 1) 1 = 0
        simp [planeDir, EuclideanSpace.single_apply, sub_eq_zero]
      rw [hsub']
      refine MeasureTheory.Measure.addHaar_affineSubspace volume _ fun htop => ?_
      have hmem : ((L / 2 + 1) • planeDir 1 : PlaneCoord) ∈ (⊤ : AffineSubspace ℝ PlaneCoord) := trivial
      rw [← htop] at hmem
      rw [AffineSubspace.mem_mk'_iff_vsub_mem, vsub_eq_sub, LinearMap.mem_ker,
        ContinuousLinearMap.coe_coe] at hmem
      have : (((L / 2 + 1) • planeDir 1 - (L / 2) • planeDir 1 : PlaneCoord) 1) = 1 := by
        simp [planeDir, EuclideanSpace.single_apply]
      change (((L / 2 + 1) • planeDir 1 - (L / 2) • planeDir 1 : PlaneCoord) 1) = 0 at hmem
      linarith
    -- Shared tail norm bounds for `f1_tail`, `J1_t`, `f2_tail`, `J2_t`
    have hM1_le : 3 * Real.sqrt (A.n : ℝ) * floerTailNorm (k - 1) 0 P₁.choice.cut f1_tail ≤
        C_tail_in * M_R * ‖z‖ := by
      have hf : floerTailNorm (k - 1) 0 P₁.choice.cut f1_tail ≤ M_R * ‖z‖ := by
        have h1 : floerTailNorm (k - 1) 0 P₁.choice.cut f1_tail ≤ ‖P₁.R‖ * ‖z‖ :=
          (hf1_km1_le.trans hf1_norm_le).trans hw1_norm
        have h2 : ‖P₁.R‖ ≤ M_R := by dsimp only [M_R]; linarith [norm_nonneg P₂.R]
        exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg z))
      have hc : 3 * Real.sqrt (A.n : ℝ) ≤ C_tail_in := by
        dsimp only [C_tail_in]; linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (Real.sqrt_nonneg (n_j : ℝ))) (Real.sqrt_nonneg 3)]
      calc 3 * Real.sqrt (A.n : ℝ) * floerTailNorm (k - 1) 0 P₁.choice.cut f1_tail
          ≤ 3 * Real.sqrt (A.n : ℝ) * (M_R * ‖z‖) := mul_le_mul_of_nonneg_left hf (by positivity)
        _ ≤ C_tail_in * (M_R * ‖z‖) := mul_le_mul_of_nonneg_right hc (by positivity)
        _ = C_tail_in * M_R * ‖z‖ := by ring
    have hM2_le : 3 * Real.sqrt (n_j : ℝ) * floerTailNorm (k - 1) 0 P₁.choice.cut J1_t ≤
        C_tail_in * M_R * ‖z‖ := by
      have hJ : floerTailNorm (k - 1) 0 P₁.choice.cut J1_t ≤ Real.sqrt 3 * (M_R * ‖z‖) := by
        have h1 : floerTailNorm k 0 P₁.choice.cut f1_tail ≤ M_R * ‖z‖ := by
          have h2 : ‖P₁.R‖ ≤ M_R := by dsimp only [M_R]; linarith [norm_nonneg P₂.R]
          exact (hf1_norm_le.trans hw1_norm).trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg z))
        exact hJ1_one.2.trans (mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg 3))
      have hc : 3 * Real.sqrt (n_j : ℝ) * Real.sqrt 3 ≤ C_tail_in := by
        dsimp only [C_tail_in]; linarith [Real.sqrt_nonneg (A.n : ℝ)]
      calc 3 * Real.sqrt (n_j : ℝ) * floerTailNorm (k - 1) 0 P₁.choice.cut J1_t
          ≤ 3 * Real.sqrt (n_j : ℝ) * (Real.sqrt 3 * (M_R * ‖z‖)) := mul_le_mul_of_nonneg_left hJ (by positivity)
        _ = (3 * Real.sqrt (n_j : ℝ) * Real.sqrt 3) * (M_R * ‖z‖) := by ring
        _ ≤ C_tail_in * (M_R * ‖z‖) := mul_le_mul_of_nonneg_right hc (by positivity)
        _ = C_tail_in * M_R * ‖z‖ := by ring
    have hM3_le : 3 * Real.sqrt (A.n : ℝ) * floerTailNorm (k - 1) 0 P₂.choice.cut f2_tail ≤
        C_tail_in * M_R * ‖z‖ := by
      have hf : floerTailNorm (k - 1) 0 P₂.choice.cut f2_tail ≤ M_R * ‖z‖ := by
        have h1 : floerTailNorm (k - 1) 0 P₂.choice.cut f2_tail ≤ ‖P₂.R‖ * ‖z‖ :=
          (hf2_km1_le.trans hf2_norm_le).trans hw2_norm
        have h2 : ‖P₂.R‖ ≤ M_R := by dsimp only [M_R]; linarith [norm_nonneg P₁.R]
        exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg z))
      have hc : 3 * Real.sqrt (A.n : ℝ) ≤ C_tail_in := by
        dsimp only [C_tail_in]; linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (Real.sqrt_nonneg (n_j : ℝ))) (Real.sqrt_nonneg 3)]
      calc 3 * Real.sqrt (A.n : ℝ) * floerTailNorm (k - 1) 0 P₂.choice.cut f2_tail
          ≤ 3 * Real.sqrt (A.n : ℝ) * (M_R * ‖z‖) := mul_le_mul_of_nonneg_left hf (by positivity)
        _ ≤ C_tail_in * (M_R * ‖z‖) := mul_le_mul_of_nonneg_right hc (by positivity)
        _ = C_tail_in * M_R * ‖z‖ := by ring
    have hM4_le : 3 * Real.sqrt (n_j : ℝ) * floerTailNorm (k - 1) 0 P₂.choice.cut J2_t ≤
        C_tail_in * M_R * ‖z‖ := by
      have hJ : floerTailNorm (k - 1) 0 P₂.choice.cut J2_t ≤ Real.sqrt 3 * (M_R * ‖z‖) := by
        have h1 : floerTailNorm k 0 P₂.choice.cut f2_tail ≤ M_R * ‖z‖ := by
          have h2 : ‖P₂.R‖ ≤ M_R := by dsimp only [M_R]; linarith [norm_nonneg P₁.R]
          exact (hf2_norm_le.trans hw2_norm).trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg z))
        exact hJ2_one.2.trans (mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg 3))
      have hc : 3 * Real.sqrt (n_j : ℝ) * Real.sqrt 3 ≤ C_tail_in := by
        dsimp only [C_tail_in]; linarith [Real.sqrt_nonneg (A.n : ℝ)]
      calc 3 * Real.sqrt (n_j : ℝ) * floerTailNorm (k - 1) 0 P₂.choice.cut J2_t
          ≤ 3 * Real.sqrt (n_j : ℝ) * (Real.sqrt 3 * (M_R * ‖z‖)) := mul_le_mul_of_nonneg_left hJ (by positivity)
        _ = (3 * Real.sqrt (n_j : ℝ) * Real.sqrt 3) * (M_R * ‖z‖) := by ring
        _ ≤ C_tail_in * (M_R * ‖z‖) := mul_le_mul_of_nonneg_right hc (by positivity)
        _ = C_tail_in * M_R * ‖z‖ := by ring
    -- Bound the two components of `G_cut.CutY r`
    have hst_cd : ContDiff ℝ ∞ floerStep := by
      unfold floerStep
      exact Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const 2)
    have h1mst_cd : ContDiff ℝ ∞ (fun s => 1 - floerStep s) := contDiff_const.sub hst_cd
    let S_Z : Finset ℤ := Finset.Icc ⌊L / 2⌋ ⌈L + 1⌉
    have hSZ_bounds : ∀ k_z ∈ S_Z, L / 2 - 1 < (k_z : ℝ) ∧ (k_z : ℝ) < L + 2 := fun k_z hk_z => by
      have hlo : (⌊L / 2⌋ : ℝ) ≤ (k_z : ℝ) := Int.cast_le.mpr (Finset.mem_Icc.mp hk_z).1
      have hhi : (k_z : ℝ) ≤ (⌈L + 1⌉ : ℝ) := Int.cast_le.mpr (Finset.mem_Icc.mp hk_z).2
      exact ⟨lt_of_lt_of_le (Int.sub_one_lt_floor (L / 2)) hlo,
        by linarith [Int.ceil_lt_add_one (L + 1)]⟩
    -- Side 1: `‖(G_cut.CutY r).1‖ ≤ 1 / 2 * ‖z‖`
    have hside1 : ‖(G_cut.CutY r).1‖ ≤ (1 / 2 : ℝ) * ‖z‖ := by
      rw [P₁.tgtReal.norm_rep _ r₁ hr₁_rel]
      have hr₁_supp : ∀ᵐ x : PlaneCoord, (reflectAt false x) 1 ≤ R_s1 → r₁ x = 0 := by
        have houter_s := (measurePreserving_add_right volume !₂[0, L]).quasiMeasurePreserving.ae houter
        filter_upwards [hr₁_hi, houter_s] with x hhi hout hxR
        have h1 : (reflectAt false x) 1 = -(x 1) := by simp [reflectAt, planeDir]; ring
        rw [h1] at hxR
        have hL_rs1 : 2 * R_s1 + 4 ≤ L := le_trans (le_max_left _ _) hL_rs
        have hge1 : 1 ≤ x 1 + L := by linarith
        rw [hhi hge1]
        have hgt : L / 2 < |(x + !₂[0, L]) 1| := by
          have : (x + !₂[0, L]) 1 = x 1 + L := rfl
          rw [this, abs_of_nonneg (by linarith)]; linarith
        exact hout hgt
      have hmix1 := hMix1 r₁ (P₁.tgtReal.rep_mem _ r₁ hr₁_rel) hr₁_supp
      refine hmix1.trans ?_
      let h1 : PlaneCoord → Fin A.n → ℝ :=
        m₁.stage.includeData.1.raw.tubeExpr false A (fun x => r₁ x (planeDir 1))
      have hh1_tail : IsFloerTail (k - 1) 0 P₁.choice.cut h1 := by
        have h := ((P₁.tgtReal.rep_mem _ r₁ hr₁_rel).2.2 1).2 false
        rw [P₁.tube_eq] at h
        simpa only [mixedEndWeight, ↓reduceIte] using h
      have hh1_supp : ∀ᵐ x : PlaneCoord, x 1 ≤ L / 2 ∨ L + 1 ≤ x 1 → h1 x = 0 := by
        have hlo_r := (FloerBridge.reflIso false).measurePreserving.quasiMeasurePreserving.ae hr₁_lo
        have hhi_r := (FloerBridge.reflIso false).measurePreserving.quasiMeasurePreserving.ae hr₁_hi
        have hout_r := (refShift_measurePreserving (L / 2)).quasiMeasurePreserving.ae houter
        filter_upwards [hlo_r, hhi_r, hout_r, hae_ne_half] with x hlo hhi hout hne hor
        rw [FloerBridge.reflIso_apply] at hlo hhi
        have hr1 : (reflectAt false x) 1 = -(x 1) := by simp [reflectAt, planeDir]; ring
        rcases hor with hle | hge
        · have hlt : x 1 < L / 2 := lt_of_le_of_ne hle hne
          have h1ge : 1 ≤ (reflectAt false x) 1 + L := by rw [hr1]; linarith
          have href : reflectAt false x + !₂[0, L] = refShift (L / 2) x := by
            ext j; fin_cases j
            · simp [reflectAt, refShift_zero, planeDir]
            · simp [reflectAt, refShift_one, planeDir]; ring
          have hgt : L / 2 < |(refShift (L / 2) x) 1| := by
            rw [refShift_one, abs_of_nonneg (by linarith)]; linarith
          have hr0 : r₁ (reflectAt false x) = 0 := by rw [hhi h1ge, href]; exact hout hgt
          simp [h1, FloerCylinderInput.tubeExpr, hr0]
        · have hle1 : (reflectAt false x) 1 + L ≤ -1 := by rw [hr1]; linarith
          simp [h1, FloerCylinderInput.tubeExpr, hlo hle1]
      have hcut1_lt : P₁.choice.cut + 1 < L / 2 := by
        linarith [le_max_left (2 * R_s1 + 4) (2 * R_s2 + 4), hRs1, hL_rs]
      have hsq1 := floerTailNorm_zero_sq_le_unitBox_sum hcut1_lt hh1_tail hh1_supp
      -- Per-box bound on `b₁ k_z` for `k_z ∈ S_Z`
      have hb1_le : ∀ k_z ∈ S_Z,
          (∑ j : Fin A.n, (chartSobolevENorm V0_u (k - 1) 2 (fun x => h1 (x + !₂[0, (k_z : ℝ)]) j)).toReal) ≤
          (C_st * C_box * (B_gam / L)) *
            (∑ i : Fin A.n, (chartSobolevENorm U0_u (k - 1) 2 (fun x => f1_tail (x + !₂[0, 0 + 1 * (k_z : ℝ)]) i)).toReal) +
          (C_st * C_box * (ε_u * B_gam)) *
            (∑ p : Fin n_j, (chartSobolevENorm U0_u (k - 1) 2 (fun x => J1_t (x + !₂[0, 0 + 1 * (k_z : ℝ)]) p)).toReal) +
          (C_st * C_box * (B_gam / L)) *
            (∑ i : Fin A.n, (chartSobolevENorm U0_u (k - 1) 2 (fun x => f2_tail (x + !₂[0, (2 * L - 1) + (-1) * (k_z : ℝ)]) i)).toReal) +
          (C_st * C_box * (ε_u * B_gam)) *
            (∑ p : Fin n_j, (chartSobolevENorm U0_u (k - 1) 2 (fun x => J2_t (x + !₂[0, (2 * L - 1) + (-1) * (k_z : ℝ)]) p)).toReal) := by
        intro k_z hk_z
        let s_k : ℝ := L - (k_z : ℝ) - 1
        have hsk : |s_k| ≤ L / 2 + 1 := by
          have ⟨hlo, hhi⟩ := hSZ_bounds k_z hk_z
          rw [abs_le]; dsimp only [s_k]; constructor <;> linarith
        have hbox := hbox_err s_k hsk
        -- Identify `h1 (refShift (1/2) x + !₂[0, k_z]) =ᵐ[V0_u] floerStep (x 1 + s_k) • gluingNeckTubeExpr d A r_rep (x + !₂[0, s_k])`
        have href_pt : ∀ x : PlaneCoord,
            reflectAt false (refShift (1 / 2) x + !₂[0, (k_z : ℝ)]) = x + !₂[0, s_k] - !₂[0, L] := fun x => by
          ext j; fin_cases j
          · simp [reflectAt, refShift_zero, planeDir]
          · simp [reflectAt, refShift_one, planeDir, s_k]; ring
        have hshift_ae : ∀ᵐ x : PlaneCoord,
            h1 (refShift (1 / 2) x + !₂[0, (k_z : ℝ)]) =
            floerStep (x 1 + s_k) • gluingNeckTubeExpr d A r_rep (x + !₂[0, s_k]) := by
          have hmp := measurePreserving_add_right volume (!₂[0, s_k] - !₂[0, L])
          have hlo_s := hmp.quasiMeasurePreserving.ae hr₁_lo
          have hhi_s := hmp.quasiMeasurePreserving.ae hr₁_hi
          have hmid_s := hmp.quasiMeasurePreserving.ae hr₁_mid
          filter_upwards [hlo_s, hhi_s, hmid_s] with x hlo hhi hmid
          have hadd_eq : x + (!₂[0, s_k] - !₂[0, L]) = x + !₂[0, s_k] - !₂[0, L] := by abel
          rw [hadd_eq] at hlo hhi hmid
          have hy1 : (x + !₂[0, s_k] - !₂[0, L]) 1 + L = x 1 + s_k := by simp
          have hy_add : (x + !₂[0, s_k] - !₂[0, L]) + !₂[0, L] = x + !₂[0, s_k] := by abel
          have h0_eq : ((refShift (1 / 2) x + !₂[0, (k_z : ℝ)]) 0 : FloerTime) =
              ((x + !₂[0, s_k]) 0 : FloerTime) := by congr 1
          have h0_eq' : ((x + !₂[0, s_k] - !₂[0, L]) 0 : FloerTime) =
              ((x + !₂[0, s_k]) 0 : FloerTime) := by congr 1; simp
          have hout_eq : m₁.stage.includeData.1.raw.map.outward false (refShift (1 / 2) x + !₂[0, (k_z : ℝ)]) =
              floerPoint m₁.stage.map (x + !₂[0, s_k] - !₂[0, L]) := by
            change m₁.stage.map.u (((refShift (1 / 2) x + !₂[0, (k_z : ℝ)]) 0 : FloerTime),
                -(refShift (1 / 2) x + !₂[0, (k_z : ℝ)]) 1) =
              m₁.stage.map.u (((x + !₂[0, s_k] - !₂[0, L]) 0 : FloerTime), (x + !₂[0, s_k] - !₂[0, L]) 1)
            congr 1
            exact Prod.ext (h0_eq.trans h0_eq'.symm) (by simp [refShift_one, s_k]; ring)
          by_cases hle1 : x 1 + s_k ≤ -1
          · rw [floerStep_zero_of_le hle1, zero_smul]
            simp only [h1, FloerCylinderInput.tubeExpr, href_pt x]
            rw [hlo (by linarith)]; simp
          · by_cases hge1 : 1 ≤ x 1 + s_k
            · rw [floerStep_one_of_le hge1, one_smul]
              simp only [h1, FloerCylinderInput.tubeExpr, href_pt x, gluingNeckTubeExpr, h0_eq]
              rw [hhi (by linarith), hy_add, hout_eq]
              have hu := hd.2.2.2.2.2.1 ((x + !₂[0, s_k]) 0 : FloerTime) (x 1 + s_k) hge1
              have hlift : floerPoint m₁.stage.map (x + !₂[0, s_k] - !₂[0, L]) =
                  floerPoint d.glued.stage.map (x + !₂[0, s_k]) := by
                change m₁.stage.map.u (((x + !₂[0, s_k] - !₂[0, L]) 0 : FloerTime), (x + !₂[0, s_k] - !₂[0, L]) 1) =
                  d.glued.stage.map.u (((x + !₂[0, s_k]) 0 : FloerTime), (x + !₂[0, s_k]) 1)
                have h1m : (x + !₂[0, s_k] - !₂[0, L]) 1 = (x 1 + s_k) - L := by simp
                have h1p : (x + !₂[0, s_k]) 1 = x 1 + s_k := rfl
                rw [h0_eq', h1m, h1p, ← hu]
              rw [hlift]; rfl
            · have habs : |(x + !₂[0, s_k] - !₂[0, L]) 1 + L| ≤ 1 := by
                rw [hy1, abs_le]; constructor <;> linarith
              have hm := hmid habs
              rw [hy1, hy_add, h0_eq'] at hm
              dsimp only [h1, FloerCylinderInput.tubeExpr]
              have hdep : ∀ (t₁ t₂ : FloerTime) (p₁ p₂ : T.M)
                  (v₁ : TangentSpace T.I p₁) (v₂ : TangentSpace T.I p₂),
                  t₁ = t₂ → p₁ = p₂ → HEq v₁ v₂ →
                  mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log t₁) p₁ v₁ =
                  mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log t₂) p₂ v₂ := by
                rintro _ _ _ _ _ _ rfl rfl h; cases h; rfl
              refine (hdep _ _ _ _ _ _ h0_eq hout_eq ?_).trans hm
              rw [href_pt x]
        -- Bound each component `j` on `V0_u` via `chartSobolevENorm_comp_refShift_half` + `chartSobolevENorm_mul_axis_le`
        have hcomp : ∀ j : Fin A.n,
            (chartSobolevENorm V0_u (k - 1) 2 (fun x => h1 (x + !₂[0, (k_z : ℝ)]) j)).toReal ≤
            C_st * (chartSobolevENorm V0_u (k - 1) 2
              (fun x => gluingNeckTubeExpr d A r_rep (x + !₂[0, s_k]) j)).toReal := by
          intro j
          rw [← (chartSobolevENorm_comp_refShift_half isOpen_V0_u V0_u_refShift_half
            (m := k - 1) (f := fun x => h1 (x + !₂[0, (k_z : ℝ)]) j)).2]
          rw [chartSobolevENorm_congr_ae (ae_restrict_of_ae (hshift_ae.mono fun x hx => congrFun hx j))]
          have hst_sh_cd : ContDiff ℝ ∞ (fun t => floerStep (t + s_k)) :=
            hst_cd.comp (contDiff_id.add contDiff_const)
          have hst_bd : ∀ r' ≤ k - 1, ∀ t : ℝ, |iteratedDeriv r' (fun s => floerStep (s + s_k)) t| ≤ B_st := by
            intro r' hr' t
            exact (hBst s_k r' hr' t).1
          have hmul := (chartSobolevENorm_mul_axis_le isOpen_V0_u hst_sh_cd hBst_pos.le hst_bd (hbox.1 j)).2
          have hfin_j := chartSobolevENorm_ne_top_of_isChartSobolev (hbox.1 j)
          have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_j) hmul
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at htr
          exact htr
        have hsum_j : (∑ j : Fin A.n, (chartSobolevENorm V0_u (k - 1) 2 (fun x => h1 (x + !₂[0, (k_z : ℝ)]) j)).toReal) ≤
            C_st * (∑ j : Fin A.n, (chartSobolevENorm V0_u (k - 1) 2
              (fun x => gluingNeckTubeExpr d A r_rep (x + !₂[0, s_k]) j)).toReal) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ => hcomp j
        have h_s1 : L - s_k - 1 = 0 + 1 * (k_z : ℝ) := by dsimp only [s_k]; ring
        have h_s2 : L + s_k = (2 * L - 1) + (-1) * (k_z : ℝ) := by dsimp only [s_k]; ring
        have hbox2 := hbox.2
        rw [h_s1, h_s2] at hbox2
        calc _ ≤ C_st * _ := hsum_j
          _ ≤ C_st * _ := mul_le_mul_of_nonneg_left hbox2 hCst_pos.le
          _ = _ := by ring
      -- Apply `floerTailNorm_zero_of_box_four` with `unitBox_sum_le_floerTailNorm_zero_real`
      have hS1_cut : ∀ k_z ∈ S_Z, P₁.choice.cut + 1 ≤ 0 + 1 * (k_z : ℝ) := fun k_z hk_z => by
        have ⟨hlo, _⟩ := hSZ_bounds k_z hk_z
        linarith [le_max_left (2 * R_s1 + 4) (2 * R_s2 + 4), hRs1, hL_rs]
      have hS2_cut : ∀ k_z ∈ S_Z, P₂.choice.cut + 1 ≤ (2 * L - 1) + (-1) * (k_z : ℝ) := fun k_z hk_z => by
        have ⟨_, hhi⟩ := hSZ_bounds k_z hk_z
        linarith [le_max_right (2 * R_s1 + 4) (2 * R_s2 + 4), hRs2, hL_rs]
      have hg1_sum : (∑ k_z ∈ S_Z, (∑ i : Fin A.n,
          (chartSobolevENorm U0_u (k - 1) 2 (fun x => f1_tail (x + !₂[0, 0 + 1 * (k_z : ℝ)]) i)).toReal) ^ 2) ≤
          (3 * Real.sqrt (A.n : ℝ) * floerTailNorm (k - 1) 0 P₁.choice.cut f1_tail) ^ 2 := by
        refine (unitBox_sum_le_floerTailNorm_zero_real (Or.inl rfl) hf1_km1 S_Z hS1_cut).trans_eq ?_
        rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; norm_num
      have hg2_sum : (∑ k_z ∈ S_Z, (∑ p : Fin n_j,
          (chartSobolevENorm U0_u (k - 1) 2 (fun x => J1_t (x + !₂[0, 0 + 1 * (k_z : ℝ)]) p)).toReal) ^ 2) ≤
          (3 * Real.sqrt (n_j : ℝ) * floerTailNorm (k - 1) 0 P₁.choice.cut J1_t) ^ 2 := by
        refine (unitBox_sum_le_floerTailNorm_zero_real (Or.inl rfl) hJ1_one.1 S_Z hS1_cut).trans_eq ?_
        rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; dsimp only [n_j, J1_t]; push_cast; ring
      have hg3_sum : (∑ k_z ∈ S_Z, (∑ i : Fin A.n,
          (chartSobolevENorm U0_u (k - 1) 2 (fun x => f2_tail (x + !₂[0, (2 * L - 1) + (-1) * (k_z : ℝ)]) i)).toReal) ^ 2) ≤
          (3 * Real.sqrt (A.n : ℝ) * floerTailNorm (k - 1) 0 P₂.choice.cut f2_tail) ^ 2 := by
        refine (unitBox_sum_le_floerTailNorm_zero_real (Or.inr rfl) hf2_km1 S_Z hS2_cut).trans_eq ?_
        rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; norm_num
      have hg4_sum : (∑ k_z ∈ S_Z, (∑ p : Fin n_j,
          (chartSobolevENorm U0_u (k - 1) 2 (fun x => J2_t (x + !₂[0, (2 * L - 1) + (-1) * (k_z : ℝ)]) p)).toReal) ^ 2) ≤
          (3 * Real.sqrt (n_j : ℝ) * floerTailNorm (k - 1) 0 P₂.choice.cut J2_t) ^ 2 := by
        refine (unitBox_sum_le_floerTailNorm_zero_real (Or.inr rfl) hJ2_one.1 S_Z hS2_cut).trans_eq ?_
        rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; dsimp only [n_j, J2_t]; push_cast; ring
      have hfour := floerTailNorm_zero_of_box_four ENNReal.toReal_nonneg
        (fun k_z _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) hsq1
        (by positivity) (by positivity) (by positivity) (by positivity)
        (mul_nonneg (by positivity) ENNReal.toReal_nonneg)
        (mul_nonneg (by positivity) ENNReal.toReal_nonneg)
        (mul_nonneg (by positivity) ENNReal.toReal_nonneg)
        (mul_nonneg (by positivity) ENNReal.toReal_nonneg)
        hb1_le hg1_sum hg2_sum hg3_sum hg4_sum
      have htail_le : floerTailNorm (k - 1) 0 P₁.choice.cut h1 ≤
          2 * C_st * C_box * B_gam * (1 + C_u) * (C_tail_in + 1) * M_R * 4 *
            (1 / L + Real.exp (-δ * (L / 2 - 4))) * ‖z‖ := by
        have hstep1 : floerTailNorm (k - 1) 0 P₁.choice.cut h1 ≤
            4 * C_st * C_box * B_gam * (1 / L + ε_u) * (C_tail_in * M_R * ‖z‖) := by
          refine hfour.trans ?_
          have h1 := mul_le_mul_of_nonneg_left hM1_le (show 0 ≤ C_st * C_box * (B_gam / L) by positivity)
          have h2 := mul_le_mul_of_nonneg_left hM2_le (show 0 ≤ C_st * C_box * (ε_u * B_gam) by positivity)
          have h3 := mul_le_mul_of_nonneg_left hM3_le (show 0 ≤ C_st * C_box * (B_gam / L) by positivity)
          have h4 := mul_le_mul_of_nonneg_left hM4_le (show 0 ≤ C_st * C_box * (ε_u * B_gam) by positivity)
          have hsum4 : _ ≤
              C_st * C_box * (B_gam / L) * (C_tail_in * M_R * ‖z‖) +
              C_st * C_box * (ε_u * B_gam) * (C_tail_in * M_R * ‖z‖) +
              C_st * C_box * (B_gam / L) * (C_tail_in * M_R * ‖z‖) +
              C_st * C_box * (ε_u * B_gam) * (C_tail_in * M_R * ‖z‖) :=
            add_le_add (add_le_add (add_le_add h1 h2) h3) h4
          refine (mul_le_mul_of_nonneg_left hsum4 (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
          exact le_of_eq (by ring)
        refine hstep1.trans ?_
        have h_ep : 1 / L + ε_u ≤ (1 + C_u) * (1 / L + Real.exp (-δ * (L / 2 - 4))) := by
          dsimp only [ε_u]
          have h1 : 0 ≤ C_u * (1 / L) := by positivity
          have h2 : 0 ≤ Real.exp (-δ * (L / 2 - 4)) := (Real.exp_pos _).le
          have hrew : (1 + C_u) * (1 / L + Real.exp (-δ * (L / 2 - 4))) =
              (1 / L + C_u * Real.exp (-δ * (L / 2 - 4))) + (C_u * (1 / L) + Real.exp (-δ * (L / 2 - 4))) := by ring
          rw [hrew]
          exact le_add_of_nonneg_right (add_nonneg h1 h2)
        have h_fac : 4 * C_st * C_box * B_gam * (1 / L + ε_u) ≤
            2 * C_st * C_box * B_gam * (1 + C_u) * 4 * (1 / L + Real.exp (-δ * (L / 2 - 4))) := by
          have hmul : 4 * C_st * C_box * B_gam * (1 / L + ε_u) ≤
              4 * C_st * C_box * B_gam * ((1 + C_u) * (1 / L + Real.exp (-δ * (L / 2 - 4)))) :=
            mul_le_mul_of_nonneg_left h_ep (by positivity)
          have hrew : 2 * C_st * C_box * B_gam * (1 + C_u) * 4 * (1 / L + Real.exp (-δ * (L / 2 - 4))) =
              2 * (4 * C_st * C_box * B_gam * ((1 + C_u) * (1 / L + Real.exp (-δ * (L / 2 - 4))))) := by ring
          rw [hrew]
          exact hmul.trans (by
            have hnn : 0 ≤ 4 * C_st * C_box * B_gam * ((1 + C_u) * (1 / L + Real.exp (-δ * (L / 2 - 4)))) := by
              positivity
            linarith only [hnn])
        calc 4 * C_st * C_box * B_gam * (1 / L + ε_u) * (C_tail_in * M_R * ‖z‖)
            ≤ (2 * C_st * C_box * B_gam * (1 + C_u) * 4 * (1 / L + Real.exp (-δ * (L / 2 - 4)))) *
                (C_tail_in * M_R * ‖z‖) :=
              mul_le_mul_of_nonneg_right h_fac (by positivity)
          _ ≤ (2 * C_st * C_box * B_gam * (1 + C_u) * 4 * (1 / L + Real.exp (-δ * (L / 2 - 4)))) *
                ((C_tail_in + 1) * M_R * ‖z‖) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hMR_pos.le)
                  (norm_nonneg z))
                (by positivity)
          _ = 2 * C_st * C_box * B_gam * (1 + C_u) * (C_tail_in + 1) * M_R * 4 *
                (1 / L + Real.exp (-δ * (L / 2 - 4))) * ‖z‖ := by ring
      calc C_t1 * floerTailNorm (k - 1) 0 P₁.choice.cut h1
          ≤ C_t1 * (2 * C_st * C_box * B_gam * (1 + C_u) * (C_tail_in + 1) * M_R * 4 *
              (1 / L + Real.exp (-δ * (L / 2 - 4))) * ‖z‖) :=
            mul_le_mul_of_nonneg_left htail_le hCt1_pos.le
        _ ≤ C_err * (1 / L + Real.exp (-δ * (L / 2 - 4))) * ‖z‖ := by
            dsimp only [C_err]
            have hle_max : C_t1 ≤ max C_t1 C_t2 := le_max_left _ _
            have hnn : 0 ≤ 2 * C_st * C_box * B_gam * (1 + C_u) * (C_tail_in + 1) * M_R * 4 *
                (1 / L + Real.exp (-δ * (L / 2 - 4))) * ‖z‖ := by positivity
            calc C_t1 * (2 * C_st * C_box * B_gam * (1 + C_u) * (C_tail_in + 1) * M_R * 4 *
                    (1 / L + Real.exp (-δ * (L / 2 - 4))) * ‖z‖)
                ≤ max C_t1 C_t2 * (2 * C_st * C_box * B_gam * (1 + C_u) * (C_tail_in + 1) * M_R * 4 *
                    (1 / L + Real.exp (-δ * (L / 2 - 4))) * ‖z‖) :=
                  mul_le_mul_of_nonneg_right hle_max hnn
              _ = _ := by ring
        _ ≤ (1 / 2 : ℝ) * ‖z‖ :=
            mul_le_mul_of_nonneg_right (hLsmall.2 L hL_sm).2 (norm_nonneg z)
    -- Side 2: `‖(G_cut.CutY r).2‖ ≤ 1 / 2 * ‖z‖`
    have hside2 : ‖(G_cut.CutY r).2‖ ≤ (1 / 2 : ℝ) * ‖z‖ := by
      rw [P₂.tgtReal.norm_rep _ r₂ hr₂_rel]
      have hr₂_supp : ∀ᵐ x : PlaneCoord, (reflectAt true x) 1 ≤ R_s2 → r₂ x = 0 := by
        have houter_s := (measurePreserving_sub_right volume !₂[0, L]).quasiMeasurePreserving.ae houter
        filter_upwards [hr₂_lo, houter_s] with x hlo hout hxR
        have h1 : (reflectAt true x) 1 = x 1 := by simp [reflectAt]
        rw [h1] at hxR
        have hL_rs2 : 2 * R_s2 + 4 ≤ L := le_trans (le_max_right _ _) hL_rs
        have hle1 : x 1 - L ≤ -1 := by linarith
        rw [hlo hle1]
        have hgt : L / 2 < |(x - !₂[0, L]) 1| := by
          have : (x - !₂[0, L]) 1 = x 1 - L := rfl
          rw [this, abs_of_neg (by linarith)]; linarith
        exact hout hgt
      have hmix2 := hMix2 r₂ (P₂.tgtReal.rep_mem _ r₂ hr₂_rel) hr₂_supp
      refine hmix2.trans ?_
      let h2 : PlaneCoord → Fin A.n → ℝ :=
        m₂.stage.includeData.1.raw.tubeExpr true A (fun x => r₂ x (planeDir 1))
      have hh2_tail : IsFloerTail (k - 1) 0 P₂.choice.cut h2 := by
        have h := ((P₂.tgtReal.rep_mem _ r₂ hr₂_rel).2.2 1).2 true
        rw [P₂.tube_eq] at h
        simpa only [mixedEndWeight, ↓reduceIte] using h
      have hh2_supp : ∀ᵐ x : PlaneCoord, x 1 ≤ L / 2 ∨ L + 1 ≤ x 1 → h2 x = 0 := by
        have hout_s := (measurePreserving_sub_right volume !₂[0, L]).quasiMeasurePreserving.ae houter
        filter_upwards [hr₂_hi, hr₂_lo, hout_s, hae_ne_half] with x hhi hlo hout hne hor
        rcases hor with hle | hge
        · have hlt : x 1 < L / 2 := lt_of_le_of_ne hle hne
          have hle1 : x 1 - L ≤ -1 := by linarith
          have hgt : L / 2 < |(x - !₂[0, L]) 1| := by
            have : (x - !₂[0, L]) 1 = x 1 - L := rfl
            rw [this, abs_of_neg (by linarith)]; linarith
          have hr0 : r₂ x = 0 := by rw [hlo hle1]; exact hout hgt
          simp [h2, FloerCylinderInput.tubeExpr, reflectAt, hr0]
        · have hge1 : 1 ≤ x 1 - L := by linarith
          simp [h2, FloerCylinderInput.tubeExpr, reflectAt, hhi hge1]
      have hcut2_lt : P₂.choice.cut + 1 < L / 2 := by
        linarith [le_max_right (2 * R_s1 + 4) (2 * R_s2 + 4), hRs2, hL_rs]
      have hsq2 := floerTailNorm_zero_sq_le_unitBox_sum hcut2_lt hh2_tail hh2_supp
      -- Per-box bound on `b₂ k_z` for `k_z ∈ S_Z`
      have hb2_le : ∀ k_z ∈ S_Z,
          (∑ j : Fin A.n, (chartSobolevENorm V0_u (k - 1) 2 (fun x => h2 (x + !₂[0, (k_z : ℝ)]) j)).toReal) ≤
          (C_st * C_box * (B_gam / L)) *
            (∑ i : Fin A.n, (chartSobolevENorm U0_u (k - 1) 2 (fun x => f1_tail (x + !₂[0, (2 * L - 1) + (-1) * (k_z : ℝ)]) i)).toReal) +
          (C_st * C_box * (ε_u * B_gam)) *
            (∑ p : Fin n_j, (chartSobolevENorm U0_u (k - 1) 2 (fun x => J1_t (x + !₂[0, (2 * L - 1) + (-1) * (k_z : ℝ)]) p)).toReal) +
          (C_st * C_box * (B_gam / L)) *
            (∑ i : Fin A.n, (chartSobolevENorm U0_u (k - 1) 2 (fun x => f2_tail (x + !₂[0, 0 + 1 * (k_z : ℝ)]) i)).toReal) +
          (C_st * C_box * (ε_u * B_gam)) *
            (∑ p : Fin n_j, (chartSobolevENorm U0_u (k - 1) 2 (fun x => J2_t (x + !₂[0, 0 + 1 * (k_z : ℝ)]) p)).toReal) := by
        intro k_z hk_z
        let s_k : ℝ := (k_z : ℝ) - L
        have hsk : |s_k| ≤ L / 2 + 1 := by
          have ⟨hlo, hhi⟩ := hSZ_bounds k_z hk_z
          rw [abs_le]; dsimp only [s_k]; constructor <;> linarith
        have hbox := hbox_err s_k hsk
        have hshift_ae : ∀ᵐ x : PlaneCoord,
            h2 (x + !₂[0, (k_z : ℝ)]) =
            (1 - floerStep (x 1 + s_k)) • gluingNeckTubeExpr d A r_rep (x + !₂[0, s_k]) := by
          have hmp := measurePreserving_add_right volume !₂[0, (k_z : ℝ)]
          have hhi_s := hmp.quasiMeasurePreserving.ae hr₂_hi
          have hlo_s := hmp.quasiMeasurePreserving.ae hr₂_lo
          have hmid_s := hmp.quasiMeasurePreserving.ae hr₂_mid
          filter_upwards [hhi_s, hlo_s, hmid_s] with x hhi hlo hmid
          have hy1 : (x + !₂[0, (k_z : ℝ)]) 1 - L = x 1 + s_k := by simp [s_k]; ring
          have hy_sub : (x + !₂[0, (k_z : ℝ)]) - !₂[0, L] = x + !₂[0, s_k] := by
            ext j; fin_cases j
            · simp
            · simp [s_k]; ring
          have h0_eq : ((x + !₂[0, (k_z : ℝ)]) 0 : FloerTime) =
              ((x + !₂[0, s_k]) 0 : FloerTime) := by congr 1
          by_cases h1 : 1 ≤ x 1 + s_k
          · rw [floerStep_one_of_le h1, sub_self, zero_smul]
            simp only [h2, FloerCylinderInput.tubeExpr, reflectAt, ↓reduceIte]
            rw [hhi (by linarith)]; simp
          · by_cases h2' : x 1 + s_k ≤ -1
            · rw [floerStep_zero_of_le h2', sub_zero, one_smul]
              simp only [h2, FloerCylinderInput.tubeExpr, reflectAt, ↓reduceIte, gluingNeckTubeExpr, h0_eq]
              rw [hlo (by linarith), hy_sub]
              have hu := hd.2.2.2.2.2.2.1 ((x + !₂[0, s_k]) 0 : FloerTime) (x 1 + s_k) h2'
              have hlift : m₂.stage.includeData.1.raw.map.outward true (x + !₂[0, (k_z : ℝ)]) =
                  floerPoint d.glued.stage.map (x + !₂[0, s_k]) := by
                change m₂.stage.map.u (((x + !₂[0, (k_z : ℝ)]) 0 : FloerTime), (x + !₂[0, (k_z : ℝ)]) 1) =
                  d.glued.stage.map.u (((x + !₂[0, s_k]) 0 : FloerTime), (x + !₂[0, s_k]) 1)
                have h1p : (x + !₂[0, (k_z : ℝ)]) 1 = (x 1 + s_k) + L := by simp [s_k]; ring
                have h1s : (x + !₂[0, s_k]) 1 = x 1 + s_k := rfl
                rw [h0_eq, h1p, h1s, ← hu]
              rw [hlift]; rfl
            · have habs : |(x + !₂[0, (k_z : ℝ)]) 1 - L| ≤ 1 := by
                rw [hy1, abs_le]; constructor <;> linarith
              have hm := hmid habs
              rw [hy1, hy_sub, h0_eq] at hm
              simp only [h2, FloerCylinderInput.tubeExpr, reflectAt, ↓reduceIte, h0_eq]
              exact hm
        have hcomp : ∀ j : Fin A.n,
            (chartSobolevENorm V0_u (k - 1) 2 (fun x => h2 (x + !₂[0, (k_z : ℝ)]) j)).toReal ≤
            C_st * (chartSobolevENorm V0_u (k - 1) 2
              (fun x => gluingNeckTubeExpr d A r_rep (x + !₂[0, s_k]) j)).toReal := by
          intro j
          rw [chartSobolevENorm_congr_ae (ae_restrict_of_ae (hshift_ae.mono fun x hx => congrFun hx j))]
          have h1m_sh_cd : ContDiff ℝ ∞ (fun t => 1 - floerStep (t + s_k)) :=
            h1mst_cd.comp (contDiff_id.add contDiff_const)
          have h1m_bd : ∀ r' ≤ k - 1, ∀ t : ℝ, |iteratedDeriv r' (fun s => 1 - floerStep (s + s_k)) t| ≤ B_st := by
            intro r' hr' t
            exact (hBst s_k r' hr' t).2.1
          have hmul := (chartSobolevENorm_mul_axis_le isOpen_V0_u h1m_sh_cd hBst_pos.le h1m_bd (hbox.1 j)).2
          have hfin_j := chartSobolevENorm_ne_top_of_isChartSobolev (hbox.1 j)
          have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_j) hmul
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at htr
          exact htr
        have hsum_j : (∑ j : Fin A.n, (chartSobolevENorm V0_u (k - 1) 2 (fun x => h2 (x + !₂[0, (k_z : ℝ)]) j)).toReal) ≤
            C_st * (∑ j : Fin A.n, (chartSobolevENorm V0_u (k - 1) 2
              (fun x => gluingNeckTubeExpr d A r_rep (x + !₂[0, s_k]) j)).toReal) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ => hcomp j
        have h_s1 : L - s_k - 1 = (2 * L - 1) + (-1) * (k_z : ℝ) := by dsimp only [s_k]; ring
        have h_s2 : L + s_k = 0 + 1 * (k_z : ℝ) := by dsimp only [s_k]; ring
        have hbox2 := hbox.2
        rw [h_s1, h_s2] at hbox2
        calc _ ≤ C_st * _ := hsum_j
          _ ≤ C_st * _ := mul_le_mul_of_nonneg_left hbox2 hCst_pos.le
          _ = _ := by ring
      have hS1_cut : ∀ k_z ∈ S_Z, P₁.choice.cut + 1 ≤ (2 * L - 1) + (-1) * (k_z : ℝ) := fun k_z hk_z => by
        have ⟨_, hhi⟩ := hSZ_bounds k_z hk_z
        linarith [le_max_left (2 * R_s1 + 4) (2 * R_s2 + 4), hRs1, hL_rs]
      have hS2_cut : ∀ k_z ∈ S_Z, P₂.choice.cut + 1 ≤ 0 + 1 * (k_z : ℝ) := fun k_z hk_z => by
        have ⟨hlo, _⟩ := hSZ_bounds k_z hk_z
        linarith [le_max_right (2 * R_s1 + 4) (2 * R_s2 + 4), hRs2, hL_rs]
      have hg1_sum : (∑ k_z ∈ S_Z, (∑ i : Fin A.n,
          (chartSobolevENorm U0_u (k - 1) 2 (fun x => f1_tail (x + !₂[0, (2 * L - 1) + (-1) * (k_z : ℝ)]) i)).toReal) ^ 2) ≤
          (3 * Real.sqrt (A.n : ℝ) * floerTailNorm (k - 1) 0 P₁.choice.cut f1_tail) ^ 2 := by
        refine (unitBox_sum_le_floerTailNorm_zero_real (Or.inr rfl) hf1_km1 S_Z hS1_cut).trans_eq ?_
        rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; norm_num
      have hg2_sum : (∑ k_z ∈ S_Z, (∑ p : Fin n_j,
          (chartSobolevENorm U0_u (k - 1) 2 (fun x => J1_t (x + !₂[0, (2 * L - 1) + (-1) * (k_z : ℝ)]) p)).toReal) ^ 2) ≤
          (3 * Real.sqrt (n_j : ℝ) * floerTailNorm (k - 1) 0 P₁.choice.cut J1_t) ^ 2 := by
        refine (unitBox_sum_le_floerTailNorm_zero_real (Or.inr rfl) hJ1_one.1 S_Z hS1_cut).trans_eq ?_
        rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; dsimp only [n_j, J1_t]; push_cast; ring
      have hg3_sum : (∑ k_z ∈ S_Z, (∑ i : Fin A.n,
          (chartSobolevENorm U0_u (k - 1) 2 (fun x => f2_tail (x + !₂[0, 0 + 1 * (k_z : ℝ)]) i)).toReal) ^ 2) ≤
          (3 * Real.sqrt (A.n : ℝ) * floerTailNorm (k - 1) 0 P₂.choice.cut f2_tail) ^ 2 := by
        refine (unitBox_sum_le_floerTailNorm_zero_real (Or.inl rfl) hf2_km1 S_Z hS2_cut).trans_eq ?_
        rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; norm_num
      have hg4_sum : (∑ k_z ∈ S_Z, (∑ p : Fin n_j,
          (chartSobolevENorm U0_u (k - 1) 2 (fun x => J2_t (x + !₂[0, 0 + 1 * (k_z : ℝ)]) p)).toReal) ^ 2) ≤
          (3 * Real.sqrt (n_j : ℝ) * floerTailNorm (k - 1) 0 P₂.choice.cut J2_t) ^ 2 := by
        refine (unitBox_sum_le_floerTailNorm_zero_real (Or.inl rfl) hJ2_one.1 S_Z hS2_cut).trans_eq ?_
        rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; dsimp only [n_j, J2_t]; push_cast; ring
      have hfour := floerTailNorm_zero_of_box_four ENNReal.toReal_nonneg
        (fun k_z _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) hsq2
        (by positivity) (by positivity) (by positivity) (by positivity)
        (mul_nonneg (by positivity) ENNReal.toReal_nonneg)
        (mul_nonneg (by positivity) ENNReal.toReal_nonneg)
        (mul_nonneg (by positivity) ENNReal.toReal_nonneg)
        (mul_nonneg (by positivity) ENNReal.toReal_nonneg)
        hb2_le hg1_sum hg2_sum hg3_sum hg4_sum
      have htail_le : floerTailNorm (k - 1) 0 P₂.choice.cut h2 ≤
          2 * C_st * C_box * B_gam * (1 + C_u) * (C_tail_in + 1) * M_R * 4 *
            (1 / L + Real.exp (-δ * (L / 2 - 4))) * ‖z‖ := by
        have hstep1 : floerTailNorm (k - 1) 0 P₂.choice.cut h2 ≤
            4 * C_st * C_box * B_gam * (1 / L + ε_u) * (C_tail_in * M_R * ‖z‖) := by
          refine hfour.trans ?_
          have h1 := mul_le_mul_of_nonneg_left hM1_le (show 0 ≤ C_st * C_box * (B_gam / L) by positivity)
          have h2 := mul_le_mul_of_nonneg_left hM2_le (show 0 ≤ C_st * C_box * (ε_u * B_gam) by positivity)
          have h3 := mul_le_mul_of_nonneg_left hM3_le (show 0 ≤ C_st * C_box * (B_gam / L) by positivity)
          have h4 := mul_le_mul_of_nonneg_left hM4_le (show 0 ≤ C_st * C_box * (ε_u * B_gam) by positivity)
          have hsum4 : _ ≤
              C_st * C_box * (B_gam / L) * (C_tail_in * M_R * ‖z‖) +
              C_st * C_box * (ε_u * B_gam) * (C_tail_in * M_R * ‖z‖) +
              C_st * C_box * (B_gam / L) * (C_tail_in * M_R * ‖z‖) +
              C_st * C_box * (ε_u * B_gam) * (C_tail_in * M_R * ‖z‖) :=
            add_le_add (add_le_add (add_le_add h1 h2) h3) h4
          refine (mul_le_mul_of_nonneg_left hsum4 (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
          exact le_of_eq (by ring)
        refine hstep1.trans ?_
        have h_ep : 1 / L + ε_u ≤ (1 + C_u) * (1 / L + Real.exp (-δ * (L / 2 - 4))) := by
          dsimp only [ε_u]
          have h1 : 0 ≤ C_u * (1 / L) := by positivity
          have h2 : 0 ≤ Real.exp (-δ * (L / 2 - 4)) := (Real.exp_pos _).le
          have hrew : (1 + C_u) * (1 / L + Real.exp (-δ * (L / 2 - 4))) =
              (1 / L + C_u * Real.exp (-δ * (L / 2 - 4))) + (C_u * (1 / L) + Real.exp (-δ * (L / 2 - 4))) := by ring
          rw [hrew]
          exact le_add_of_nonneg_right (add_nonneg h1 h2)
        have h_fac : 4 * C_st * C_box * B_gam * (1 / L + ε_u) ≤
            2 * C_st * C_box * B_gam * (1 + C_u) * 4 * (1 / L + Real.exp (-δ * (L / 2 - 4))) := by
          have hmul : 4 * C_st * C_box * B_gam * (1 / L + ε_u) ≤
              4 * C_st * C_box * B_gam * ((1 + C_u) * (1 / L + Real.exp (-δ * (L / 2 - 4)))) :=
            mul_le_mul_of_nonneg_left h_ep (by positivity)
          have hrew : 2 * C_st * C_box * B_gam * (1 + C_u) * 4 * (1 / L + Real.exp (-δ * (L / 2 - 4))) =
              2 * (4 * C_st * C_box * B_gam * ((1 + C_u) * (1 / L + Real.exp (-δ * (L / 2 - 4))))) := by ring
          rw [hrew]
          exact hmul.trans (by
            have hnn : 0 ≤ 4 * C_st * C_box * B_gam * ((1 + C_u) * (1 / L + Real.exp (-δ * (L / 2 - 4)))) := by
              positivity
            linarith only [hnn])
        calc 4 * C_st * C_box * B_gam * (1 / L + ε_u) * (C_tail_in * M_R * ‖z‖)
            ≤ (2 * C_st * C_box * B_gam * (1 + C_u) * 4 * (1 / L + Real.exp (-δ * (L / 2 - 4)))) *
                (C_tail_in * M_R * ‖z‖) :=
              mul_le_mul_of_nonneg_right h_fac (by positivity)
          _ ≤ (2 * C_st * C_box * B_gam * (1 + C_u) * 4 * (1 / L + Real.exp (-δ * (L / 2 - 4)))) *
                ((C_tail_in + 1) * M_R * ‖z‖) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hMR_pos.le)
                  (norm_nonneg z))
                (by positivity)
          _ = 2 * C_st * C_box * B_gam * (1 + C_u) * (C_tail_in + 1) * M_R * 4 *
                (1 / L + Real.exp (-δ * (L / 2 - 4))) * ‖z‖ := by ring
      calc C_t2 * floerTailNorm (k - 1) 0 P₂.choice.cut h2
          ≤ C_t2 * (2 * C_st * C_box * B_gam * (1 + C_u) * (C_tail_in + 1) * M_R * 4 *
              (1 / L + Real.exp (-δ * (L / 2 - 4))) * ‖z‖) :=
            mul_le_mul_of_nonneg_left htail_le hCt2_pos.le
        _ ≤ C_err * (1 / L + Real.exp (-δ * (L / 2 - 4))) * ‖z‖ := by
            dsimp only [C_err]
            have hle_max : C_t2 ≤ max C_t1 C_t2 := le_max_right _ _
            have hnn : 0 ≤ 2 * C_st * C_box * B_gam * (1 + C_u) * (C_tail_in + 1) * M_R * 4 *
                (1 / L + Real.exp (-δ * (L / 2 - 4))) * ‖z‖ := by positivity
            calc C_t2 * (2 * C_st * C_box * B_gam * (1 + C_u) * (C_tail_in + 1) * M_R * 4 *
                    (1 / L + Real.exp (-δ * (L / 2 - 4))) * ‖z‖)
                ≤ max C_t1 C_t2 * (2 * C_st * C_box * B_gam * (1 + C_u) * (C_tail_in + 1) * M_R * 4 *
                    (1 / L + Real.exp (-δ * (L / 2 - 4))) * ‖z‖) :=
                  mul_le_mul_of_nonneg_right hle_max hnn
              _ = _ := by ring
        _ ≤ (1 / 2 : ℝ) * ‖z‖ :=
            mul_le_mul_of_nonneg_right (hLsmall.2 L hL_sm).2 (norm_nonneg z)
    rw [Prod.norm_def]
    exact max_le hside1 hside2
  · -- Prove `gluedL2NormSq d hL2 I (Q z) ≤ C_Q * ‖z‖ ^ 2`
    intro z
    have hQz : Q z = (e ((P₁.R z.1.1).1, (P₂.R z.1.2).1),
        G_src.GlueW₁ (P₁.R z.1.1).2 + G_src.GlueW₂ (P₂.R z.1.2).2) :=
      Prod.ext (he_clm _) rfl
    rw [hQz]
    have h1 := G_src.l2_bound e hStab.2.1 (P₁.R z.1.1).1 (P₁.R z.1.1).2 (P₂.R z.1.2).1 (P₂.R z.1.2).2
    have hn1 : ‖P₁.R z.1.1‖ ≤ ‖P₁.R‖ * ‖z‖ :=
      (P₁.R.le_opNorm z.1.1).trans (mul_le_mul_of_nonneg_left (norm_fst_le z.1) (norm_nonneg _))
    have hn2 : ‖P₂.R z.1.2‖ ≤ ‖P₂.R‖ * ‖z‖ :=
      (P₂.R.le_opNorm z.1.2).trans (mul_le_mul_of_nonneg_left (norm_snd_le z.1) (norm_nonneg _))
    have hsq1 : ‖P₁.R z.1.1‖ ^ 2 ≤ (‖P₁.R‖ * ‖z‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hn1 2
    have hsq2 : ‖P₂.R z.1.2‖ ^ 2 ≤ (‖P₂.R‖ * ‖z‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hn2 2
    refine h1.trans ?_
    dsimp only [C_Q]
    calc C_W * (‖P₁.R z.1.1‖ ^ 2 + ‖P₂.R z.1.2‖ ^ 2)
        ≤ C_W * ((‖P₁.R‖ * ‖z‖) ^ 2 + (‖P₂.R‖ * ‖z‖) ^ 2) :=
          mul_le_mul_of_nonneg_left (add_le_add hsq1 hsq2) hCW_pos.le
      _ = C_W * (‖P₁.R‖ ^ 2 + ‖P₂.R‖ ^ 2) * ‖z‖ ^ 2 := by ring
      _ ≤ (C_W * (‖P₁.R‖ ^ 2 + ‖P₂.R‖ ^ 2) + 1) * ‖z‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg ‖z‖)

end MainApprox

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.SurjRightInvReg
end
