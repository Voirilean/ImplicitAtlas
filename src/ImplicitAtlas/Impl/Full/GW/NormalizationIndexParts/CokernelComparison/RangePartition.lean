import Mathlib
import ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison.RangeHelpers

/-!
# Partition-of-unity `∂̄` identities and integration-by-parts reduction

Establishes the local support/sum identities for `dbarScalar (χ_in_chart j)` and reduces
`pairing hHol C RY g (D w)` to the boundaryless formal-adjoint integral over `K j`.
-/

noncomputable section

open Set Filter Metric MeasureTheory TopologicalSpace
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.GW.NodalIndex
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.Components
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Cokernel
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization
open scoped Topology Manifold ContDiff BigOperators Classical ENNReal Matrix

namespace ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison

section RangePartition

variable {Γ : NodalCurve} {A ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
  {B : CompactNormalizedBundle Γ.N A ι} {n : ℕ} {d : Divisors Γ n} {τ : FrameFamily Γ A ι n}

lemma dbarScalar_χ_in_chart_zero_off (C : SplitBallCover B d τ) (m j : C.t)
    {x : PlaneCoord} (hx : x ∈ B.S.core (C.a m))
    (hnot : ¬ (x ∈ B.S.overlap (C.a m) (C.a j) ∧
      B.S.change (C.a m) (C.a j) x ∈ closedBall (C.c j) (2 * C.r j))) :
    dbarScalar (fun z => (C.χ_in_chart j (C.a m) z : ℂ)) x = 0 := by
  let am := C.a m
  let aj := C.a j
  let K : Set PlaneCoord := closedBall (C.c j) (2 * C.r j)
  have hKt : K ⊆ (B.S.chart aj).target :=
    (closedBall_subset_closedBall (by linarith [C.hr j])).trans
      ((C.hsubCore j).trans (extCore_sub B aj))
  have hx_not_reach : x ∉ reach B aj am K := fun hr =>
    hnot (reach_overlap B hKt (extCore_sub B am hx) hr)
  have hU_open : IsOpen (((B.S.chart am).target \ reach B aj am K) ∩ B.S.core am) :=
    (isOpen_compl_reach B aj am (isCompact_closedBall _ _) hKt).inter (B.S.isOpen_core am)
  have hx_U : x ∈ ((B.S.chart am).target \ reach B aj am K) ∩ B.S.core am :=
    ⟨⟨extCore_sub B am hx, hx_not_reach⟩, hx⟩
  have hev : (fun z => (C.χ_in_chart j am z : ℂ)) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [hU_open.mem_nhds hx_U] with z hz
    rw [← C.χ_ext_transport j am hz.2]
    by_cases hoz : z ∈ B.S.overlap am aj
    · rw [if_pos hoz]
      have hnot2 : B.S.change am aj z ∉ K := fun hmem => hz.1.2 (mem_reach B hoz hmem)
      rw [C.χ_ext_supp j hnot2]; simp
    · rw [if_neg hoz]; simp
  unfold dbarScalar
  rw [hev.fderiv_eq, fderiv_const_apply]
  simp

lemma continuous_dbarScalar_of_contDiffOn {U : Set PlaneCoord} (hU : IsOpen U)
    {f : PlaneCoord → ℂ} (hf : ContDiffOn ℝ 2 f U) :
    ContinuousOn (dbarScalar f) U := by
  have hfd : ContinuousOn (fderiv ℝ f) U :=
    hf.continuousOn_fderiv_of_isOpen hU (by norm_num)
  have h0 : ContinuousOn (fun x => fderiv ℝ f x (planeDir 0)) U :=
    (ContinuousLinearMap.apply ℝ ℂ (planeDir 0)).continuous.comp_continuousOn hfd
  have h1 : ContinuousOn (fun x => fderiv ℝ f x (planeDir 1)) U :=
    (ContinuousLinearMap.apply ℝ ℂ (planeDir 1)).continuous.comp_continuousOn hfd
  exact continuousOn_const.mul (h0.add (continuousOn_const.mul h1))

lemma sum_dbarScalar_χ_in_chart (C : SplitBallCover B d τ) (m : C.t)
    {x : PlaneCoord} (hx : x ∈ B.S.core (C.a m)) :
    ∑ j : C.t, dbarScalar (fun z => (C.χ_in_chart j (C.a m) z : ℂ)) x = 0 := by
  have hd : ∀ j : C.t, DifferentiableAt ℝ (fun z => (C.χ_in_chart j (C.a m) z : ℂ)) x := fun j =>
    Complex.ofRealCLM.differentiableAt.comp x
      (((C.χ_in_chart_contDiffOn j (C.a m) 1).contDiffAt
        ((B.S.isOpen_core (C.a m)).mem_nhds hx)).differentiableAt le_rfl)
  have hsum_fd := (HasFDerivAt.sum fun j (_ : j ∈ Finset.univ) => (hd j).hasFDerivAt).fderiv
  have hev : (fun y => ∑ j : C.t, (C.χ_in_chart j (C.a m) y : ℂ)) =ᶠ[𝓝 x] fun _ => (1 : ℂ) := by
    filter_upwards [(B.S.isOpen_core (C.a m)).mem_nhds hx] with z hz
    simp only [← Complex.ofReal_sum, C.χ_in_chart_sum_one (C.a m) hz, Complex.ofReal_one]
  unfold dbarScalar
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h0 : ∑ j : C.t, fderiv ℝ (fun z => (C.χ_in_chart j (C.a m) z : ℂ)) x (planeDir 0) = 0 := by
    rw [← ContinuousLinearMap.sum_apply, ← hsum_fd, hev.fderiv_eq, fderiv_const_apply]; simp
  have h1 : ∑ j : C.t, fderiv ℝ (fun z => (C.χ_in_chart j (C.a m) z : ℂ)) x (planeDir 1) = 0 := by
    rw [← ContinuousLinearMap.sum_apply, ← hsum_fd, hev.fderiv_eq, fderiv_const_apply]; simp
  rw [h0, h1]; ring

/-- Negative formal adjoint of `pairingWeight C g j`, supported in `closedBall (C.c j) (2 * C.r j)`. -/
def rangePsi (C : SplitBallCover B d τ) (g : DualSpace d) (j : C.t) (y : PlaneCoord) : ι → ℝ :=
  if y ∈ (C.P j).coordOpen then
    dualFrame ((C.P j).coordFrame y)
      (fun l => dbarScalar (fun z => (C.χ_ext j z : ℂ)) y * localDensity (C.P j) g y l)
  else 0

lemma rangePsi_eq_neg_formalAdjoint (hHol : HolomorphicCharts Γ B)
    (hKill : ∀ (P : SplitPatch B d τ), ∀ y ∈ P.coordOpen, ∀ v : Fin n → ℂ,
      (B.localOperator P.chartIdx).applySmooth (fun x => P.coordFrame x v) y = 0)
    (C : SplitBallCover B d τ) (g : DualSpace d) (j : C.t) (y : PlaneCoord) :
    (B.localOperator (C.a j)).formalAdjoint (pairingWeight C g j) y = - rangePsi C g j y := by
  rw [formalAdjoint_pairingWeight hHol hKill C g j]
  simp only [rangePsi]; split_ifs <;> simp

lemma rangePsi_supp (hHol : HolomorphicCharts Γ B)
    (hKill : ∀ (P : SplitPatch B d τ), ∀ y ∈ P.coordOpen, ∀ v : Fin n → ℂ,
      (B.localOperator P.chartIdx).applySmooth (fun x => P.coordFrame x v) y = 0)
    (C : SplitBallCover B d τ) (g : DualSpace d) (j : C.t) {y : PlaneCoord}
    (hy : y ∉ closedBall (C.c j) (2 * C.r j)) :
    rangePsi C g j y = 0 := by
  have hfa := rangePsi_eq_neg_formalAdjoint hHol hKill C g j y
  have hcl : IsClosed (closedBall (C.c j) (2 * C.r j)) := isClosed_ball
  have hev0 : pairingWeight C g j =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [hcl.isOpen_compl.mem_nhds hy] with z hz
    exact pairingWeight_supp C g j hz
  have hfa0 : (B.localOperator (C.a j)).formalAdjoint (pairingWeight C g j) y = 0 := by
    ext a
    simp only [ChartFirstOrder.formalAdjoint, hev0.self_of_nhds, Pi.zero_apply, mul_zero,
      Finset.sum_const_zero, zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero fun d _ => ?_
    have hev_d : (fun x => ∑ b : ι, (B.localOperator (C.a j)).A x d b a * pairingWeight C g j x b) =ᶠ[𝓝 y]
        fun _ => 0 := by
      filter_upwards [hev0] with x hx; simp [hx]
    rw [hev_d.fderiv_eq, fderiv_const_apply]; simp
  rw [hfa0] at hfa
  exact neg_eq_zero.1 hfa.symm

lemma rangePsi_continuous (hHol : HolomorphicCharts Γ B)
    (hKill : ∀ (P : SplitPatch B d τ), ∀ y ∈ P.coordOpen, ∀ v : Fin n → ℂ,
      (B.localOperator P.chartIdx).applySmooth (fun x => P.coordFrame x v) y = 0)
    (C : SplitBallCover B d τ) (g : DualSpace d) (j : C.t) (i : ι) :
    Continuous (fun y => rangePsi C g j y i) := by
  have hK_sub_P : closedBall (C.c j) (2 * C.r j) ⊆ (C.P j).coordOpen :=
    (closedBall_subset_closedBall (by linarith [C.hr j])).trans (C.hsub j)
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hy : y ∈ (C.P j).coordOpen
  · have hopen := (C.P j).isOpen_coordOpen hHol
    have hχ2 : ContDiff ℝ 2 (fun z => (C.χ_ext j z : ℂ)) :=
      (Complex.ofRealCLM.contDiff.comp (C.χ_ext_contDiff j)).of_le (WithTop.coe_le_coe.mpr le_top)
    have hdbar_c : ContinuousOn (dbarScalar (fun z => (C.χ_ext j z : ℂ))) (C.P j).coordOpen :=
      continuous_dbarScalar_of_contDiffOn hopen hχ2.contDiffOn
    have hloc_c : ContinuousOn (localDensity (C.P j) g) (C.P j).coordOpen :=
      (localDensity_contDiffOn hHol (C.P j) g).continuousOn
    have hsym_c : ∀ l : Fin n, ContinuousOn (fun x => ((C.P j).coordFrame x).symm (Pi.single i 1) l)
        (C.P j).coordOpen := fun l =>
      (contDiffOn_pi.1 (frame_symm_contDiffOn hopen (C.P j).coordFrame
        ((C.P j).coordFrame_contDiffOn hHol) (Pi.single i 1)) l).continuousOn
    have hdu_c : ContinuousOn (fun x => dualFrame ((C.P j).coordFrame x)
        (fun l => dbarScalar (fun z => (C.χ_ext j z : ℂ)) x * localDensity (C.P j) g x l) i)
        (C.P j).coordOpen := by
      refine Complex.reCLM.continuous.comp_continuousOn ?_
      refine continuousOn_finset_sum _ fun l _ => ?_
      exact (hsym_c l).mul (hdbar_c.mul (continuousOn_pi.1 hloc_c l))
    refine (hdu_c.continuousAt (hopen.mem_nhds hy)).congr ?_
    filter_upwards [hopen.mem_nhds hy] with x hx
    simp only [rangePsi, if_pos hx]
  · have hy2 : y ∉ closedBall (C.c j) (2 * C.r j) := fun hm => hy (hK_sub_P hm)
    refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [(isClosed_ball (x := C.c j) (ε := 2 * C.r j)).isOpen_compl.mem_nhds hy2] with x hx
    exact (congrFun (rangePsi_supp hHol hKill C g j hx) i).symm

/-- Step 1 of `pairing_vanishes_on_range`: integration by parts reduces `pairing hHol C RY g (D w)`
to `- ∑ j, ∫ y in K j, ∑ a, RW.sec w (C.a j) y a * rangePsi C g j y a`. -/
lemma pairing_range_step1 (hHol : HolomorphicCharts Γ B)
    (hKill : ∀ (P : SplitPatch B d τ), ∀ y ∈ P.coordOpen, ∀ v : Fin n → ℂ,
      (B.localOperator P.chartIdx).applySmooth (fun x => P.coordFrame x v) y = 0)
    (C : SplitBallCover B d τ)
    {k : ℕ} {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (RW : SobolevRealization B.S B.T k 2 W) (RY : SobolevRealization B.S B.F (k - 1) 2 Y)
    {D : W →L[ℝ] Y} (hD : ActsAsOperator B k RW RY D)
    (g : DualSpace d) (w : W) :
    pairing hHol C RY g (D w) =
      - ∑ j : C.t, ∫ y in closedBall (C.c j) (2 * C.r j),
          ∑ a : ι, RW.sec w (C.a j) y a * rangePsi C g j y a := by
  have hcore_fin : ∀ b : A, volume (B.S.core b) < ⊤ := fun b =>
    lt_of_le_of_lt (measure_mono subset_closure) (B.S.relCompact_core b).1.measure_lt_top
  let K : C.t → Set PlaneCoord := fun j => closedBall (C.c j) (2 * C.r j)
  have hK_sub_core : ∀ j : C.t, K j ⊆ B.S.core (C.a j) := fun j =>
    (closedBall_subset_closedBall (by linarith [C.hr j])).trans (C.hsubCore j)
  have hterm_int_core : ∀ (j : C.t) (b : ι),
      IntegrableOn (fun y => RY.sec (D w) (C.a j) y b * pairingWeight C g j y b)
        (B.S.core (C.a j)) volume := fun j b => by
    obtain ⟨M, _, hM⟩ := pairingWeight_bdd hHol C g j b
    exact (integrable_mul_of_isChartSobolev (hcore_fin (C.a j)) ((RY.mem (D w)).2 (C.a j) b)
      ((contDiff_pi.1 (pairingWeight_contDiff hHol C g j)) b).continuous hM).1
  have hadj_int_core : ∀ (j : C.t) (b : ι),
      IntegrableOn (fun y => ∑ a : ι, RW.sec w (C.a j) y a *
        (B.localOperator (C.a j)).adjointTest b (fun x => pairingWeight C g j x b) y a)
        (B.S.core (C.a j)) volume := by
    intro j b
    refine integrable_finset_sum _ fun a _ => ?_
    have hse := B.localOperator_smoothElliptic (C.a j)
    have hcont_on : ContinuousOn
        (fun y => (B.localOperator (C.a j)).adjointTest b (fun x => pairingWeight C g j x b) y a)
        (B.S.core (C.a j)) := by
      unfold ChartFirstOrder.adjointTest ChartFirstOrder.formalAdjoint
      refine (continuousOn_finset_sum _ fun c _ => ?_).sub (continuousOn_finset_sum _ fun d _ => ?_)
      · by_cases hcb : c = b
        · subst hcb; simp only [↓reduceIte]
          exact (hse.2.1 c a 0).continuousOn.mul
            ((contDiff_pi.1 (pairingWeight_contDiff hHol C g j)) c).continuous.continuousOn
        · simp only [if_neg hcb, mul_zero]; exact continuousOn_const
      · have hcd : ContDiffOn ℝ 1
            (fun x => ∑ c : ι, (B.localOperator (C.a j)).A x d c a *
              (if c = b then pairingWeight C g j x b else 0)) (B.S.core (C.a j)) := by
          refine ContDiffOn.sum fun c _ => ?_
          by_cases hcb : c = b
          · subst hcb; simp only [↓reduceIte]
            exact (hse.1 d c a 1).mul
              (((contDiff_pi.1 (pairingWeight_contDiff hHol C g j)) c).of_le (by simp)).contDiffOn
          · simp only [if_neg hcb, mul_zero]; exact contDiffOn_const
        refine ((ContinuousLinearMap.apply ℝ ℝ (planeDir d)).continuous.comp_continuousOn
          (hcd.continuousOn_fderiv_of_isOpen (B.S.isOpen_core (C.a j)) le_rfl)).congr fun x _ => ?_
        dsimp only [Function.comp_apply, ContinuousLinearMap.apply_apply]
        congr 2; ext y; refine Finset.sum_congr rfl fun c _ => ?_; split_ifs <;> rfl
    have hsupp_adj : ∀ y, y ∉ K j →
        (B.localOperator (C.a j)).adjointTest b (fun x => pairingWeight C g j x b) y a = 0 := by
      intro y hy
      have hev0 : (fun x => pairingWeight C g j x b) =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [(isClosed_ball (x := C.c j) (ε := 2 * C.r j)).isOpen_compl.mem_nhds hy] with z hz
        simp [pairingWeight_supp C g j hz]
      simp only [ChartFirstOrder.adjointTest, ChartFirstOrder.formalAdjoint, hev0.self_of_nhds,
        ite_self, mul_zero, Finset.sum_const_zero, zero_sub, neg_eq_zero]
      refine Finset.sum_eq_zero fun d _ => ?_
      have hevd : (fun x => ∑ c : ι, (B.localOperator (C.a j)).A x d c a *
          (if c = b then pairingWeight C g j x b else 0)) =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [hev0] with z hz; simp [hz]
      rw [hevd.fderiv_eq, fderiv_const_apply]; simp
    have hcont_all : Continuous
        (fun y => (B.localOperator (C.a j)).adjointTest b (fun x => pairingWeight C g j x b) y a) := by
      rw [continuous_iff_continuousAt]
      intro y
      by_cases hy : y ∈ B.S.core (C.a j)
      · exact hcont_on.continuousAt ((B.S.isOpen_core (C.a j)).mem_nhds hy)
      · have hy2 : y ∉ K j := fun hm => hy (hK_sub_core j hm)
        refine (continuousAt_const (y := (0 : ℝ))).congr ?_
        filter_upwards [(isClosed_ball (x := C.c j) (ε := 2 * C.r j)).isOpen_compl.mem_nhds hy2] with z hz
        exact (hsupp_adj z hz).symm
    obtain ⟨M, hM⟩ := (isCompact_closedBall (C.c j) (2 * C.r j)).exists_bound_of_continuousOn
      hcont_all.norm.continuousOn
    refine (integrable_mul_of_isChartSobolev (hcore_fin (C.a j)) ((RW.mem w).2 (C.a j) a) hcont_all
      (M := max M 0) fun y => ?_).1
    by_cases hy : y ∈ K j
    · have h1 := hM y hy; rw [Real.norm_of_nonneg (norm_nonneg _)] at h1; exact h1.trans (le_max_left _ _)
    · rw [hsupp_adj y hy]; simp
  rw [pairing, LinearMap.coe_mk, AddHom.coe_mk, pairingCLM_apply]
  unfold pairingVal
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finset_sum _ fun b _ => hterm_int_core j b]
  have hweak : ∀ b : ι,
      ∫ y in B.S.core (C.a j), RY.sec (D w) (C.a j) y b * pairingWeight C g j y b =
        ∫ y in B.S.core (C.a j), ∑ a : ι, RW.sec w (C.a j) y a *
          (B.localOperator (C.a j)).adjointTest b (fun x => pairingWeight C g j x b) y a := by
    intro b
    have h0 := (hD w (C.a j)).2.2 b _ (pairingWeight_isTest hHol C g j b)
    unfold ChartFirstOrder.defect nodeDefectPairing at h0
    linarith
  simp_rw [hweak]
  rw [← integral_finset_sum _ fun b _ => hadj_int_core j b]
  have hsum_eq : ∀ y ∈ B.S.core (C.a j),
      (∑ b : ι, ∑ a : ι, RW.sec w (C.a j) y a *
        (B.localOperator (C.a j)).adjointTest b (fun x => pairingWeight C g j x b) y a) =
      - (∑ a : ι, RW.sec w (C.a j) y a * rangePsi C g j y a) := by
    intro y hy
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.mul_sum]
    have hA : ∀ (d : Fin 2) (i k : ι), DifferentiableAt ℝ (fun x => (B.localOperator (C.a j)).A x d i k) y :=
      fun d i k => (((B.localOperator_smoothElliptic (C.a j)).1 d i k 1).contDiffAt
        ((B.S.isOpen_core (C.a j)).mem_nhds hy)).differentiableAt le_rfl
    have hψd : ∀ i : ι, DifferentiableAt ℝ (fun x => pairingWeight C g j x i) y :=
      fun i => ((contDiff_pi.1 (pairingWeight_contDiff hHol C g j)) i).contDiffAt.differentiableAt (by simp)
    rw [sum_adjointTest_eq_formalAdjoint (B.localOperator (C.a j)) hA hψd a,
      rangePsi_eq_neg_formalAdjoint hHol hKill C g j y]
    simp
  rw [setIntegral_congr_fun (B.S.isOpen_core (C.a j)).measurableSet hsum_eq, integral_neg]
  congr 1
  refine setIntegral_eq_of_subset_of_ae_diff_eq_zero (B.S.isOpen_core (C.a j)).nullMeasurableSet
    (hK_sub_core j) (Eventually.of_forall fun y hy => ?_)
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [rangePsi_supp hHol hKill C g j hy.2]; simp

end RangePartition

end ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison
end
