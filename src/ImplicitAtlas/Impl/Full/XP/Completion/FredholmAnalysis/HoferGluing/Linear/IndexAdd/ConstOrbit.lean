import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.IndexAdd.ConstOrbitPrep
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.IndexAdd.ConstOrbitDensity

/-!
# Surjectivity and index vanishing on the constant-orbit cylinder (`Dq`)
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.IndexAdd

open Set Filter Topology MeasureTheory Metric Matrix
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.KernelRange hiding pt pt_zero pt_one contDiff_coord
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Cokernel
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Models
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerThickening.Bridge
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Presentation hiding localMap_eq
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open scoped ENNReal ContDiff Manifold RealInnerProductSpace

/-! ### 0. Small self-contained weak-derivative & Sobolev helpers -/

private theorem contDiff_deriv_infty' {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (deriv f) := by
  have hfd : ContDiff ℝ ∞ (fun s : ℝ => fderiv ℝ f s 1) :=
    (hf.fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)).clm_apply contDiff_const
  have heq : deriv f = (fun s : ℝ => fderiv ℝ f s 1) := by
    funext s
    have h1 : HasDerivAt f (deriv f s) s := (hf.differentiable (by simp) s).hasDerivAt
    have h2 := congrArg (fun L => L (1 : ℝ)) h1.hasFDerivAt.fderiv
    simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_apply, one_smul] at h2
    exact h2.symm
  rwa [heq]

private theorem contDiff_iteratedDeriv_infty' {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ∀ r : ℕ, ContDiff ℝ ∞ (iteratedDeriv r f)
  | 0 => by simpa [iteratedDeriv_zero] using hf
  | r + 1 => by
    rw [iteratedDeriv_succ]
    exact contDiff_deriv_infty' (contDiff_iteratedDeriv_infty' hf r)

private theorem word_unique' {U : Set PlaneCoord} (hU : IsOpen U) :
    ∀ (w : List PlaneCoord) {f g₁ g₂ : PlaneCoord → ℝ},
      chartWeakDerivWord U w f g₁ → chartWeakDerivWord U w f g₂ →
      g₁ =ᵐ[volume.restrict U] g₂
  | [], _, _, _, h1, h2 => h1.symm.trans h2
  | _ :: w, _, _, _, ⟨_, hm₁, hd₁⟩, ⟨_, hm₂, hd₂⟩ =>
    FloerThickening.Bridge.weak_unique hU
      (FloerThickening.Bridge.weak_congr hU hd₁ (word_unique' hU w hm₁ hm₂) EventuallyEq.rfl) hd₂

private theorem word_congr_both' {U : Set PlaneCoord} (hU : IsOpen U) :
    ∀ (w : List PlaneCoord) {f f' g g' : PlaneCoord → ℝ},
      chartWeakDerivWord U w f g →
      f =ᵐ[volume.restrict U] f' → g =ᵐ[volume.restrict U] g' →
      chartWeakDerivWord U w f' g'
  | [], _, _, _, _, h, hf, hg => hf.symm.trans (h.trans hg)
  | _ :: w, _, _, _, _, ⟨m, hm, hd⟩, hf, hg =>
    ⟨m, word_congr_both' hU w hm hf EventuallyEq.rfl,
      FloerThickening.Bridge.weak_congr hU hd EventuallyEq.rfl hg⟩

private theorem word_zero' (U : Set PlaneCoord) :
    ∀ w : List PlaneCoord, chartWeakDerivWord U w (0 : PlaneCoord → ℝ) 0
  | [] => EventuallyEq.rfl
  | _ :: w => ⟨0, word_zero' U w, locallyIntegrableOn_zero, locallyIntegrableOn_zero,
      fun φ _ => by simp⟩

private theorem memℒp_two_union {f : PlaneCoord → ℝ} {s t : Set PlaneCoord}
    (hs : Memℒp f 2 (volume.restrict s)) (ht : Memℒp f 2 (volume.restrict t)) :
    Memℒp f 2 (volume.restrict (s ∪ t)) := by
  have hm : AEStronglyMeasurable f (volume.restrict (s ∪ t)) := by
    rw [aestronglyMeasurable_union_iff]; exact ⟨hs.1, ht.1⟩
  rw [memℒp_two_iff_integrable_sq_norm hm]
  exact IntegrableOn.union ((memℒp_two_iff_integrable_sq_norm hs.1).1 hs)
    ((memℒp_two_iff_integrable_sq_norm ht.1).1 ht)

private theorem weakEquation_sub' {ι : Type} [Fintype ι] [DecidableEq ι]
    (P : ChartFirstOrder ι) {U : Set PlaneCoord} (hU : IsOpen U) (hP : P.SmoothEllipticOn U)
    {u₁ u₂ η₁ η₂ : PlaneCoord → ι → ℝ}
    (h1 : P.WeakEquation U u₁ η₁) (h2 : P.WeakEquation U u₂ η₂) :
    P.WeakEquation U (fun y => u₁ y - u₂ y) (fun y => η₁ y - η₂ y) := by
  have hneg := ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.weakEquation_smul P (-1 : ℝ) h2
  have hadd := ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.weakEquation_add P hU hP h1 hneg
  have hu : u₁ + (-1 : ℝ) • u₂ = fun y => u₁ y - u₂ y := by
    funext y i; simp [sub_eq_add_neg]
  have hη : η₁ + (-1 : ℝ) • η₂ = fun y => η₁ y - η₂ y := by
    funext y i; simp [sub_eq_add_neg]
  rwa [hu, hη] at hadd

/-! ### 1. Local `W^{k-1,2}` jet of a compactly supported target datum -/

private theorem compact_datum_jet {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    (nd : NeckGluingData T p q r k δ) (rs : RotationSystem nd) (cp : ConstOrbitPack nd)
    {η : FloerForms nd.sq.includeData.1.raw} (hη_mem : η ∈ rs.mtq.choice.targetCarrier)
    {M : ℝ} (hM : ∀ z : PlaneCoord, M ≤ |z 1| → η z = 0) :
    let g0 : PlaneCoord → (Fin (2 * cp.C.d) → ℝ) :=
      fun y => (2 : ℝ) • (etgt cp.C cp.C.T (y 0)).symm (η y (planeDir 0))
    let g : PlaneCoord → (Fin (2 * cp.C.d) → ℝ) := fun y => g0 (fold y)
    (∀ y, g (y + planeDir 0) = g y) ∧ g0 =ᵐ[volume] g ∧
    (∀ i, AEStronglyMeasurable (fun y => g y i) volume) ∧
    (∃ G₀ : Fin (2 * cp.C.d) → ℕ × ℕ → PlaneCoord → ℝ,
      (∀ i, ∀ ab ∈ chartMultiIndices (k - 1),
        chartWeakDerivWord univ (chartDirectionWord ab) (fun y => g y i) (G₀ i ab) ∧
        Memℒp (G₀ i ab) 2 (volume.restrict strip01) ∧
        G₀ i ab =ᵐ[volume.restrict {y : PlaneCoord | max M 0 + 1 < |y 1|}] 0)) := by
  classical
  letI := T.σ.manifold
  letI := T.σ.finite
  let X := nd.sq.includeData.1.raw
  letI : ChartedSpace T.B X.target.M := X.target.charts
  letI : ChartedSpace X.target.B T.M := X.target.charts
  have hlift_sq : ∀ y : PlaneCoord, X.liftMap y = q.loop (y 0 : FloerTime) := nd.sq_map
  let g0 : PlaneCoord → (Fin (2 * cp.C.d) → ℝ) :=
    fun y => (2 : ℝ) • (etgt cp.C cp.C.T (y 0)).symm (η y (planeDir 0))
  let g : PlaneCoord → (Fin (2 * cp.C.d) → ℝ) := fun y => g0 (fold y)
  have hg_per : ∀ y, g (y + planeDir 0) = g y := fun y => by simp [g, fold_add_period]
  have hg0_per : (fun y => g0 (y + planeDir 0)) =ᵐ[volume] g0 := by
    filter_upwards [hη_mem.1] with y hy
    have h0 : (y + planeDir 0) 0 = y 0 + 1 := by simp [planeDir, EuclideanSpace.single_apply]
    simp only [g0, h0, hy, etgt, efr_pt_per]
  have hg_ae : g0 =ᵐ[volume] g := (fold_ae hg0_per).symm
  have hu : ContMDiff 𝓘(ℝ, PlaneCoord) X.target.I ∞ X.liftMap := by
    have h : X.liftMap = fun w : PlaneCoord => q.loop (w 0 : FloerTime) := funext hlift_sq
    show ContMDiff 𝓘(ℝ, PlaneCoord) T.I ∞ X.liftMap
    rw [h]
    exact q.smooth.comp (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff.contMDiff
  have hg_ball : ∀ (a : ℤ × ℤ) (i : Fin (2 * cp.C.d)),
      IsChartSobolev (ball (pt (a.1 : ℝ) (a.2 : ℝ)) 2) (k - 1) 2 (fun y => g y i) := by
    intro a i
    refine FloerBridge.sob_ae isOpen_ball ?_ (ae_restrict_of_ae (hg_ae.mono fun y hy => congrFun hy i))
    refine isChartSobolev_of_compact_local isOpen_ball
      ((isCompact_closedBall _ 2).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall)
      fun z _ => ?_
    have hsrc_open : IsOpen {y : PlaneCoord | X.liftMap y ∈ (extChartAt X.target.I (X.liftMap z)).source} :=
      (isOpen_extChartAt_source (I := X.target.I) _).preimage (Norm.continuous_liftMap X)
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hsrc_open z (mem_extChartAt_source _)
    let c0 := rs.mtq.choice
    have h0cov : (0 : PlaneCoord) ∈ ⋃ j : Fin c0.m, (c0.patch j).region :=
      c0.covers (show (0 : PlaneCoord) ∈ {y : PlaneCoord | 0 ≤ y 0 ∧ y 0 ≤ 1 ∧ |y 1| ≤ c0.cut} from
        ⟨le_rfl, zero_le_one, by simp [c0.zero_le_cut]⟩)
    let j0 : Fin c0.m := Classical.choose (mem_iUnion.1 h0cov)
    let P : FloerPatch X :=
      { base := X.liftMap z, dim := (c0.patch j0).dim, frame := (c0.patch j0).frame,
        region := ball z (r / 2), isOpen_region := isOpen_ball,
        isCompact_closure := (isCompact_closedBall z (r / 2)).of_isClosed_subset isClosed_closure
          closure_ball_subset_closedBall,
        inPatch := fun w hw => hsub (closedBall_subset_ball (by linarith) (closure_ball_subset_closedBall hw)) }
    have hPsob : ∀ j : Fin P.dim, IsChartSobolev (ball z (r / 2)) (k - 1) 2
        (fun y => P.expr (fun w => η w (planeDir 0)) y j) := fun j => (hη_mem.2.2 0).1 P j
    let U0 := ball z (3 * r / 4)
    have hU0_src : ∀ y ∈ U0, X.liftMap y ∈ (extChartAt X.target.I (X.liftMap z)).source := fun y hy =>
      hsub (ball_subset_ball (by linarith) hy)
    let A : PlaneCoord → ((Fin P.dim → ℝ) →L[ℝ] (Fin (2 * cp.C.d) → ℝ)) := fun y =>
      (2 : ℝ) • (((etgt cp.C cp.C.T (y 0)).symm : X.target.E →L[ℝ] (Fin (2 * cp.C.d) → ℝ)).comp
        ((X.fromCoords (X.liftMap z) (extChartAt X.target.I (X.liftMap z) (X.liftMap y))).comp
          (P.frame.symm : (Fin P.dim → ℝ) →L[ℝ] X.target.E)))
    have hA_sm : ∀ m : ℕ, ContDiffOn ℝ m A U0 := by
      intro m
      refine ContDiffOn.of_le ?_ (by exact_mod_cast (le_top : (m : ℕ∞) ≤ ⊤) :
        (m : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))
      intro y hy
      have hinv := (contDiffOn_invPsi cp.C hu (X.liftMap z)).contDiffAt
        ((isOpen_dom hu (X.liftMap z)).mem_nhds (hU0_src y hy))
      have hcomp : ContDiffAt ℝ ∞ (fun w =>
          (2 : ℝ) • (((eu cp.C.d : EuclideanSpace ℝ (Fin (2 * cp.C.d)) →L[ℝ] (Fin (2 * cp.C.d) → ℝ)).comp
            (((negJ cp.C.d).symm : EuclideanSpace ℝ (Fin (2 * cp.C.d)) →L[ℝ] EuclideanSpace ℝ (Fin (2 * cp.C.d))).comp
              ((Psi cp.C (X.liftMap z) w).inverse.comp (P.frame.symm : (Fin P.dim → ℝ) →L[ℝ] X.target.E)))))) y :=
        (contDiffAt_const.clm_comp (contDiffAt_const.clm_comp (hinv.clm_comp contDiffAt_const))).const_smul 2
      refine (hcomp.congr_of_eventuallyEq ?_).contDiffWithinAt
      filter_upwards [(isOpen_dom hu (X.liftMap z)).mem_nhds (hU0_src y hy)] with w hw
      refine ContinuousLinearMap.ext fun u => ?_
      have h1 := Psi_inv_apply cp.C (X.liftMap z) w hw
        ((efr cp.C w).symm (fromC X (X.liftMap z) (extChartAt X.target.I (X.liftMap z) (X.liftMap w))
          (P.frame.symm u)))
      rw [Psi_apply, ContinuousLinearEquiv.apply_symm_apply, toC_fromC hw] at h1
      change (2 : ℝ) • eu cp.C.d ((negJ cp.C.d).symm ((efr cp.C (pt (w 0) cp.C.T)).symm
          (fromC X (X.liftMap z) (extChartAt X.target.I (X.liftMap z) (X.liftMap w)) (P.frame.symm u)))) =
        (2 : ℝ) • eu cp.C.d ((negJ cp.C.d).symm ((Psi cp.C (X.liftMap z) w).inverse (P.frame.symm u)))
      rw [← cp.F_indep w, ← h1]
    refine ⟨ball z (r / 2), isOpen_ball, mem_ball_self (half_pos hr), ?_⟩
    have hsob_A := FloerBridge.sob_clm isOpen_ball isOpen_ball
      ⟨(isCompact_closedBall z (r / 2)).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall,
        closure_ball_subset_closedBall.trans (closedBall_subset_ball (by linarith))⟩ A hA_sm hPsob i
    refine FloerBridge.sob_ae isOpen_ball hsob_A ?_
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
    have hys : X.liftMap y ∈ (extChartAt X.target.I (X.liftMap z)).source :=
      hU0_src y (ball_subset_ball (by linarith) hy)
    change 2 * (etgt cp.C cp.C.T (y 0)).symm
        (X.fromCoords (X.liftMap z) (extChartAt X.target.I (X.liftMap z) (X.liftMap y))
          (P.frame.symm (P.frame (X.toCoords (X.liftMap z) (X.liftMap y) (η y (planeDir 0)))))) i =
      2 * (etgt cp.C cp.C.T (y 0)).symm (η y (planeDir 0)) i
    rw [P.frame.symm_apply_apply]
    have hfc := FloerConnectionSection.Connection.fromCoords_toCoords X (X.liftMap z) hys.1 (η y (planeDir 0))
    exact congrArg (fun v => 2 * (etgt cp.C cp.C.T (y 0)).symm v i) hfc
  let V : ℤ × ℤ → Set PlaneCoord := fun a => ball (pt (a.1 : ℝ) (a.2 : ℝ)) 2
  have hcov : ∀ y : PlaneCoord, ∃ a : ℤ × ℤ, y ∈ V a := fun y => by
    refine ⟨(⌊y 0⌋, ⌊y 1⌋), ?_⟩
    simp only [V, mem_ball, dist_eq_norm]
    refine (sq_lt_sq₀ (norm_nonneg _) two_pos.le).1 ?_
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    have a0 : (y - pt (⌊y 0⌋ : ℝ) (⌊y 1⌋ : ℝ)) 0 = Int.fract (y 0) := by
      show y 0 - pt (⌊y 0⌋ : ℝ) (⌊y 1⌋ : ℝ) 0 = Int.fract (y 0); rw [pt_zero]; rfl
    have a1 : (y - pt (⌊y 0⌋ : ℝ) (⌊y 1⌋ : ℝ)) 1 = Int.fract (y 1) := by
      show y 1 - pt (⌊y 0⌋ : ℝ) (⌊y 1⌋ : ℝ) 1 = Int.fract (y 1); rw [pt_one]; rfl
    rw [a0, a1, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    have b0 := Int.fract_nonneg (y 0); have b1 := Int.fract_nonneg (y 1)
    have c0 := Int.fract_lt_one (y 0); have c1 := Int.fract_lt_one (y 1)
    nlinarith
  choose J hJ using fun a i => hg_ball a i
  have hglue : ∀ i ab, ab ∈ chartMultiIndices (k - 1) →
      ∃ H, chartWeakDerivWord univ (chartDirectionWord ab) (fun y => g y i) H ∧
        ∀ a, H =ᵐ[volume.restrict (V a)] J a i ab := fun i ab hab =>
    glue_word V (fun _ => isOpen_ball) hcov (fun y => g y i) (chartDirectionWord ab)
      (fun a => J a i ab) (fun a => (hJ a i ab hab).1)
  let G₀ : Fin (2 * cp.C.d) → ℕ × ℕ → PlaneCoord → ℝ := fun i ab =>
    if h : ab ∈ chartMultiIndices (k - 1) then Classical.choose (hglue i ab h) else 0
  have hG₀_spec : ∀ i, ∀ ab ∈ chartMultiIndices (k - 1),
      chartWeakDerivWord univ (chartDirectionWord ab) (fun y => g y i) (G₀ i ab) ∧
      ∀ a, G₀ i ab =ᵐ[volume.restrict (V a)] J a i ab := fun i ab hab => by
    simp only [G₀, dif_pos hab]; exact Classical.choose_spec (hglue i ab hab)
  have hg_aesm : ∀ i, AEStronglyMeasurable (fun y => g y i) volume := fun i => by
    have h00 : ((0, 0) : ℕ × ℕ) ∈ chartMultiIndices (k - 1) := by simp [chartMultiIndices]
    have hcov_eq : (univ : Set PlaneCoord) = ⋃ a : ℤ × ℤ, V a := by ext y; simp [hcov y]
    rw [← Measure.restrict_univ (μ := volume), hcov_eq, aestronglyMeasurable_iUnion_iff]
    intro a
    exact ((hJ a i (0, 0) h00).2.1).congr (hJ a i (0, 0) h00).1.symm
  have hG₀_supp : ∀ i, ∀ ab ∈ chartMultiIndices (k - 1),
      G₀ i ab =ᵐ[volume.restrict {y : PlaneCoord | max M 0 + 1 < |y 1|}] 0 := by
    intro i ab hab
    let O : Set PlaneCoord := {y : PlaneCoord | max M 0 + 1 < |y 1|}
    have hOo : IsOpen O := isOpen_lt continuous_const (continuous_coord 1).abs
    have h0_eq : (fun y => g y i) =ᵐ[volume.restrict O] 0 := by
      filter_upwards [ae_restrict_mem hOo.measurableSet] with y hy
      have hfy1 : (fold y) 1 = y 1 := by simp [fold, planeDir, EuclideanSpace.single_apply]
      have hge : M ≤ |(fold y) 1| := by rw [hfy1]; linarith [le_max_left M 0, show max M 0 + 1 < |y 1| from hy]
      simp [g, g0, hM (fold y) hge]
    have hw1 := ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.KernelRange.word_restrict
      isOpen_univ hOo (subset_univ O) _ _ _ (hG₀_spec i ab hab).1
    have hw2 := word_congr_both' hOo (chartDirectionWord ab) (word_zero' O _) h0_eq.symm EventuallyEq.rfl
    exact word_unique' hOo _ hw1 hw2
  have hG₀_L2 : ∀ i, ∀ ab ∈ chartMultiIndices (k - 1), Memℒp (G₀ i ab) 2 (volume.restrict strip01) := by
    intro i ab hab
    let R : ℤ := ⌈max M 0⌉ + 3
    let S : Finset (ℤ × ℤ) := Finset.Icc (-2 : ℤ) 2 ×ˢ Finset.Icc (-R) R
    have hK_sub : strip01 ∩ {y : PlaneCoord | |y 1| ≤ max M 0 + 1} ⊆ ⋃ a ∈ S, V a := by
      intro y ⟨hy0, hy1⟩
      refine Set.mem_biUnion (x := (⌊y 0⌋, ⌊y 1⌋))
        (Finset.mem_product.2 ⟨Finset.mem_Icc.2 ⟨?_, ?_⟩, Finset.mem_Icc.2 ⟨?_, ?_⟩⟩) ?_
      · have : (0 : ℤ) ≤ ⌊y 0⌋ := Int.floor_nonneg.2 hy0.1; omega
      · have hlt : y 0 < 1 := hy0.2
        have : ⌊y 0⌋ ≤ 1 := Int.floor_le_iff.2 (by push_cast; linarith)
        omega
      · have hle : -(max M 0 + 1) ≤ y 1 := (abs_le.1 hy1).1
        have hc : max M 0 ≤ (⌈max M 0⌉ : ℝ) := Int.le_ceil _
        have : ((-R : ℤ) : ℝ) ≤ y 1 := by simp only [R, Int.cast_neg, Int.cast_add, Int.cast_ofNat]; linarith
        exact Int.le_floor.2 this
      · have hle : y 1 ≤ max M 0 + 1 := (abs_le.1 hy1).2
        have hc : max M 0 ≤ (⌈max M 0⌉ : ℝ) := Int.le_ceil _
        have : y 1 < (R : ℝ) := by simp only [R, Int.cast_add, Int.cast_ofNat]; linarith
        exact (Int.floor_lt.2 this).le
      · simp only [V, mem_ball, dist_eq_norm]
        refine (sq_lt_sq₀ (norm_nonneg _) two_pos.le).1 ?_
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
        have a0 : (y - pt (⌊y 0⌋ : ℝ) (⌊y 1⌋ : ℝ)) 0 = Int.fract (y 0) := by
          show y 0 - pt (⌊y 0⌋ : ℝ) (⌊y 1⌋ : ℝ) 0 = Int.fract (y 0); rw [pt_zero]; rfl
        have a1 : (y - pt (⌊y 0⌋ : ℝ) (⌊y 1⌋ : ℝ)) 1 = Int.fract (y 1) := by
          show y 1 - pt (⌊y 0⌋ : ℝ) (⌊y 1⌋ : ℝ) 1 = Int.fract (y 1); rw [pt_one]; rfl
        rw [a0, a1, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
        have b0 := Int.fract_nonneg (y 0); have b1 := Int.fract_nonneg (y 1)
        have c0 := Int.fract_lt_one (y 0); have c1 := Int.fract_lt_one (y 1)
        nlinarith
    have hV_L2 : ∀ a ∈ S, Memℒp (G₀ i ab) 2 (volume.restrict (V a)) := fun a _ =>
      (hJ a i ab hab).2.ae_eq ((hG₀_spec i ab hab).2 a).symm
    have hfin_L2 : Memℒp (G₀ i ab) 2 (volume.restrict (⋃ a ∈ S, V a)) := by
      have h : ∀ (T' : Finset (ℤ × ℤ)), (∀ a ∈ T', Memℒp (G₀ i ab) 2 (volume.restrict (V a))) →
          Memℒp (G₀ i ab) 2 (volume.restrict (⋃ a ∈ T', V a)) := by
        intro T'
        induction T' using Finset.induction with
        | empty =>
          intro _
          simp only [Finset.not_mem_empty, iUnion_of_empty, iUnion_empty, Measure.restrict_empty]
          exact ⟨aestronglyMeasurable_zero_measure _, by rw [eLpNorm_measure_zero]; exact ENNReal.zero_lt_top⟩
        | @insert a T' _ ih =>
          intro hT'
          rw [Finset.set_biUnion_insert]
          exact memℒp_two_union (hT' a (Finset.mem_insert_self _ _))
            (ih fun b hb => hT' b (Finset.mem_insert_of_mem hb))
      exact h S hV_L2
    have hmid_L2 : Memℒp (G₀ i ab) 2 (volume.restrict (strip01 ∩ {y : PlaneCoord | |y 1| ≤ max M 0 + 1})) :=
      hfin_L2.mono_measure (Measure.restrict_mono hK_sub le_rfl)
    have hout_L2 : Memℒp (G₀ i ab) 2 (volume.restrict (strip01 ∩ {y : PlaneCoord | max M 0 + 1 < |y 1|})) :=
      (Memℒp.zero (p := 2)).ae_eq
        (Filter.EventuallyEq.symm (ae_restrict_of_ae_restrict_of_subset inter_subset_right (hG₀_supp i ab hab)))
    have hsub_s : strip01 ⊆ (strip01 ∩ {y : PlaneCoord | |y 1| ≤ max M 0 + 1}) ∪
        (strip01 ∩ {y : PlaneCoord | max M 0 + 1 < |y 1|}) := fun y hy => by
      by_cases h1 : |y 1| ≤ max M 0 + 1
      · exact Or.inl ⟨hy, h1⟩
      · exact Or.inr ⟨hy, lt_of_not_ge h1⟩
    exact (memℒp_two_union hmid_L2 hout_L2).mono_measure (Measure.restrict_mono hsub_s le_rfl)
  exact ⟨hg_per, hg_ae, hg_aesm, G₀, fun i ab hab => ⟨(hG₀_spec i ab hab).1, hG₀_L2 i ab hab, hG₀_supp i ab hab⟩⟩

/-! ### 2. Solving the exponentially conjugated model equation for `σ = ±1` -/

private theorem constOrbit_solve_exp_sign {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    (nd : NeckGluingData T p q r k δ) (cp : ConstOrbitPack nd)
    {g : PlaneCoord → (Fin (2 * cp.C.d) → ℝ)} {M : ℝ}
    (hg_per : ∀ y, g (y + planeDir 0) = g y)
    (hg_aesm : ∀ i, AEStronglyMeasurable (fun y => g y i) volume)
    {G₀ : Fin (2 * cp.C.d) → ℕ × ℕ → PlaneCoord → ℝ}
    (hG₀ : ∀ i, ∀ ab ∈ chartMultiIndices (k - 1),
      chartWeakDerivWord univ (chartDirectionWord ab) (fun y => g y i) (G₀ i ab) ∧
      Memℒp (G₀ i ab) 2 (volume.restrict strip01) ∧
      G₀ i ab =ᵐ[volume.restrict {y : PlaneCoord | max M 0 + 1 < |y 1|}] 0)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    let L := endLimit cp.C.d cp.P.S cp.P.hS cp.P.hSp
    ∃ (v : PlaneCoord → (Fin (2 * cp.C.d) → ℝ)) (H : Fin (2 * cp.C.d) → ℕ × ℕ → PlaneCoord → ℝ),
      (∀ y, v (y + planeDir 0) = v y) ∧
      (Dinf L (σ * δ)).WeakEquation univ v (fun y => Real.exp (σ * δ * y 1) • g y) ∧
      (∀ i, ∀ ab ∈ chartMultiIndices k,
        chartWeakDerivWord univ (chartDirectionWord ab) (fun y => v y i) (H i ab) ∧
        Function.Periodic (H i ab) (planeDir 0) ∧
        AEStronglyMeasurable (H i ab) volume ∧
        Memℒp (H i ab) 2 (volume.restrict strip01)) := by
  let L := endLimit cp.C.d cp.P.S cp.P.hS cp.P.hSp
  obtain ⟨Csol, hCsol_ne, hsol⟩ := cylinder_solve cp.D k (1 / 2) δ cp.hD cp.e σ hσ
  let ψ : ℝ → ℝ := fun s => Real.exp (σ * δ * s)
  have hψ : ContDiff ℝ ∞ ψ := Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  let gψ : PlaneCoord → (Fin (2 * cp.C.d) → ℝ) := fun y => ψ (y 1) • g y
  let Gψ : Fin (2 * cp.C.d) → ℕ × ℕ → PlaneCoord → ℝ := fun i ab y =>
    ∑ j ∈ Finset.range (ab.2 + 1),
      (Nat.choose ab.2 j : ℝ) * iteratedDeriv j ψ (y 1) * G₀ i (ab.1, ab.2 - j) y
  have hGψ_ok : ∀ i, ∀ ab ∈ chartMultiIndices (k - 1),
      chartWeakDerivWord univ (chartDirectionWord ab) (fun y => gψ y i) (Gψ i ab) ∧
      Memℒp (Gψ i ab) 2 (volume.restrict strip01) := by
    intro i ab hab
    refine ⟨word_mul_axis_leibniz isOpen_univ hψ (fun cd hcd => (hG₀ i cd hcd).1) ab hab, ?_⟩
    refine memℒp_finset_sum _ fun j hj => ?_
    have hj' : j ≤ ab.2 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have hcd : (ab.1, ab.2 - j) ∈ chartMultiIndices (k - 1) := by
      simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab ⊢
      omega
    let c_j : PlaneCoord → ℝ := fun y => (Nat.choose ab.2 j : ℝ) * iteratedDeriv j ψ (y 1)
    have hc_cont : Continuous c_j := continuous_const.mul
      (((contDiff_iteratedDeriv_infty' hψ j).continuous).comp (continuous_coord 1))
    obtain ⟨B, hB⟩ := isCompact_Icc (a := -(max M 0 + 1)) (b := max M 0 + 1) |>.exists_bound_of_continuousOn
      ((continuous_const.mul ((contDiff_iteratedDeriv_infty' hψ j).continuous)).continuousOn)
    have hdom : ∀ᵐ y ∂volume.restrict strip01,
        ‖c_j y * G₀ i (ab.1, ab.2 - j) y‖ ≤ max B 0 * ‖G₀ i (ab.1, ab.2 - j) y‖ := by
      have hout := (ae_restrict_iff' (isOpen_lt continuous_const (continuous_coord 1).abs).measurableSet).1
        (hG₀ i (ab.1, ab.2 - j) hcd).2.2
      filter_upwards [ae_restrict_of_ae hout] with y hy
      by_cases hy1 : |y 1| ≤ max M 0 + 1
      · have ⟨h1, h2⟩ := abs_le.1 hy1
        have hbj : ‖c_j y‖ ≤ max B 0 := (hB (y 1) ⟨h1, h2⟩).trans (le_max_left _ _)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right hbj (norm_nonneg _)
      · have hz0 : G₀ i (ab.1, ab.2 - j) y = 0 := hy (lt_of_not_ge hy1)
        simp [hz0]
    exact (((hG₀ i (ab.1, ab.2 - j) hcd).2.1).norm.const_mul (max B 0)).mono'
      (hc_cont.aestronglyMeasurable.mul (hG₀ i (ab.1, ab.2 - j) hcd).2.1.1) hdom
  have hgψ_per : ∀ y, gψ (y + planeDir 0) = gψ y := fun y => by
    have h1 : (y + planeDir 0) 1 = y 1 := by simp [planeDir, EuclideanSpace.single_apply]
    simp only [gψ, h1, hg_per y]
  have hgψ_aesm : ∀ i, AEStronglyMeasurable (fun y => gψ y i) volume := fun i =>
    (hψ.continuous.comp (continuous_coord 1)).aestronglyMeasurable.mul (hg_aesm i)
  obtain ⟨v, H0, hv_per, hv_weak, hH0_word, hH0_est⟩ := hsol gψ hgψ_per hgψ_aesm Gψ hGψ_ok
  rw [cp.e_lim, cp.e_wt] at hv_weak
  have hRHS_lt : ∑ i, ∑ ab ∈ chartMultiIndices (k - 1), ∫⁻ y in strip01, ‖Gψ i ab y‖ₑ ^ (2 : ℝ) < ⊤ := by
    refine ENNReal.sum_lt_top.2 fun i _ => ENNReal.sum_lt_top.2 fun ab hab => ?_
    exact (eLpNorm_lt_top_iff_lintegral_rpow_nnnorm_lt_top (by norm_num) (by norm_num)).1 (hGψ_ok i ab hab).2.2
  have hLHS_lt : ∑ i, ∑ ab ∈ chartMultiIndices k, ∫⁻ y in strip01, ‖H0 i ab y‖ₑ ^ (2 : ℝ) < ⊤ :=
    lt_of_le_of_lt hH0_est (ENNReal.mul_lt_top hCsol_ne.lt_top hRHS_lt)
  let H : Fin (2 * cp.C.d) → ℕ × ℕ → PlaneCoord → ℝ := fun i ab y => H0 i ab (fold y)
  have hH_ae : ∀ i, ∀ ab ∈ chartMultiIndices k, H0 i ab =ᵐ[volume] H i ab := fun i ab hab =>
    (fold_ae (ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Cokernel.word_periodic
      (hH0_word i ab hab) fun y => congrFun (hv_per y) i)).symm
  refine ⟨v, H, hv_per, hv_weak, fun i ab hab => ?_⟩
  have hH_word : chartWeakDerivWord univ (chartDirectionWord ab) (fun y => v y i) (H i ab) :=
    word_congr_both' isOpen_univ _ (hH0_word i ab hab) EventuallyEq.rfl
      (by rw [Measure.restrict_univ]; exact hH_ae i ab hab)
  have hH_per : Function.Periodic (H i ab) (planeDir 0) := fun y => by simp [H, fold_add_period]
  have hH_aesm : AEStronglyMeasurable (H i ab) volume := by
    have hvm : AEStronglyMeasurable (fun y => v y i) volume := by
      have hcov_b : (univ : Set PlaneCoord) = ⋃ n : ℕ, closedBall (0 : PlaneCoord) (n + 1 : ℝ) := by
        ext y; simp only [mem_univ, mem_iUnion, mem_closedBall_zero_iff, true_iff]
        obtain ⟨n, hn⟩ := exists_nat_gt ‖y‖
        exact ⟨n, by linarith⟩
      rw [← Measure.restrict_univ (μ := volume), hcov_b, aestronglyMeasurable_iUnion_iff]
      intro n
      have hint : IntegrableOn v (closedBall (0 : PlaneCoord) (n + 1 : ℝ)) volume := by
        have hcov : ∀ x ∈ closedBall (0 : PlaneCoord) (n + 1 : ℝ),
            ∃ r > 0, IntegrableOn v (ball x r) volume := fun x _ => by
          obtain ⟨s, hs, hi⟩ := hv_weak.1 x (mem_univ x)
          obtain ⟨r, hr, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hs
          exact ⟨r, hr, hi.mono_set (fun y hy => hsub ⟨hy, mem_univ y⟩)⟩
        choose r hr hi using fun x : closedBall (0 : PlaneCoord) (n + 1 : ℝ) => hcov x.1 x.2
        obtain ⟨t, ht⟩ := (isCompact_closedBall (0 : PlaneCoord) (n + 1 : ℝ)).elim_finite_subcover
          (fun x : closedBall (0 : PlaneCoord) (n + 1 : ℝ) => ball x.1 (r x))
          (fun _ => isOpen_ball)
          (fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, mem_ball_self (hr ⟨x, hx⟩)⟩)
        have hbi : ∀ (s : Finset (closedBall (0 : PlaneCoord) (n + 1 : ℝ))),
            IntegrableOn v (⋃ x ∈ s, ball x.1 (r x)) volume := by
          classical
          intro s
          induction s using Finset.induction with
          | empty =>
            simp only [Finset.not_mem_empty, iUnion_of_empty, iUnion_empty]
            exact integrableOn_empty
          | @insert x s _ ih =>
            rw [Finset.set_biUnion_insert]
            exact (hi x).union ih
        exact (hbi t).mono_set ht
      exact (continuous_apply i).comp_aestronglyMeasurable hint.aestronglyMeasurable
    exact ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Cokernel.word_aesm hH_word hvm
  have hH_L2 : Memℒp (H i ab) 2 (volume.restrict strip01) := by
    refine ⟨hH_aesm.restrict, ?_⟩
    rw [eLpNorm_lt_top_iff_lintegral_rpow_nnnorm_lt_top (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat]
    have hcongr : ∫⁻ y in strip01, ‖H i ab y‖ₑ ^ (2 : ℝ) = ∫⁻ y in strip01, ‖H0 i ab y‖ₑ ^ (2 : ℝ) :=
      lintegral_congr_ae (by
        filter_upwards [ae_restrict_of_ae (hH_ae i ab hab)] with y hy; rw [hy])
    rw [hcongr]
    refine lt_of_le_of_lt ?_ hLHS_lt
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le _) (Finset.mem_univ i))
    exact Finset.single_le_sum (f := fun cd => ∫⁻ y in strip01, ‖H0 i cd y‖ₑ ^ (2 : ℝ))
      (fun _ _ => zero_le _) hab
  exact ⟨hH_word, hH_per, hH_aesm, hH_L2⟩

/-! ### 3. Weak derivatives under `reflectAt false` and tail membership -/

private theorem weakDeriv_reflect_false {f g : PlaneCoord → ℝ} (dir : Fin 2)
    (hwd : chartWeakDeriv univ (planeDir dir) f g) :
    chartWeakDeriv univ (planeDir dir) (fun y => f (reflectAt false y))
      (fun y => (if dir = 0 then (1 : ℝ) else -1) * g (reflectAt false y)) := by
  have hmp := (reflIso false).measurePreserving
  have hloc_ref : ∀ {h : PlaneCoord → ℝ}, LocallyIntegrableOn h univ volume →
      LocallyIntegrableOn (fun y => h (reflectAt false y)) univ volume := by
    intro h hh x _
    obtain ⟨s, hs, hi⟩ := hh (reflectAt false x) (mem_univ _)
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hs
    refine ⟨univ ∩ ball x r, inter_mem_nhdsWithin _ (Metric.ball_mem_nhds x hr), ?_⟩
    have hpre : (reflIso false) ⁻¹' (ball (reflectAt false x) r ∩ univ) = univ ∩ ball x r := by
      ext y
      simp only [mem_preimage, mem_inter_iff, mem_univ, and_true, true_and, mem_ball, reflIso_apply]
      rw [← reflIso_apply false y, ← reflIso_apply false x, (reflIso false).isometry.dist_eq]
    have hi' : IntegrableOn h (ball (reflectAt false x) r ∩ univ) volume := hi.mono_set hsub
    have hcomp : IntegrableOn (h ∘ reflIso false) (reflIso false ⁻¹' (ball (reflectAt false x) r ∩ univ)) volume :=
      (hmp.integrableOn_comp_preimage (reflIso false).toHomeomorph.measurableEmbedding).2 hi'
    rw [hpre] at hcomp
    exact hcomp.congr (Eventually.of_forall fun y => by simp [reflIso_apply])
  refine ⟨hloc_ref hwd.1, ?_, fun φ hφ => ?_⟩
  · have h := hloc_ref hwd.2.1
    intro x hx; obtain ⟨s, hs, hi⟩ := h x hx; exact ⟨s, hs, hi.const_mul _⟩
  · let ψ : PlaneCoord → ℝ := fun y => φ (reflectAt false y)
    have hψ : IsChartTestFunction univ ψ := by
      refine ⟨fun m => ?_, ?_, subset_univ _⟩
      · have hψ_eq : ψ = φ ∘ reflIso false := funext fun y => by simp [ψ, reflIso_apply]
        rw [hψ_eq]
        exact (hφ.1 m).comp (reflIso false).contDiff
      · have hψ_eq : ψ = φ ∘ (reflIso false).toHomeomorph := funext fun y => by simp [ψ, reflIso_apply]
        rw [hψ_eq]
        exact hφ.2.1.comp_homeomorph (reflIso false).toHomeomorph
    have hfd : ∀ y, fderiv ℝ φ (reflectAt false y) (planeDir dir) =
        (if dir = 0 then (1 : ℝ) else -1) * fderiv ℝ ψ y (planeDir dir) := fun y => by
      let R : PlaneCoord →L[ℝ] PlaneCoord := (reflIso false).toLinearIsometry.toContinuousLinearMap
      have hψ_eq : ψ = φ ∘ R := funext fun y => by simp [ψ, R, reflIso_apply]
      have hdiff : DifferentiableAt ℝ φ (R y) := (hφ.1 1).differentiable (by norm_num) (R y)
      have hcomp : fderiv ℝ ψ y = (fderiv ℝ φ (R y)).comp R := by
        rw [hψ_eq, fderiv_comp y hdiff R.differentiableAt, R.fderiv]
      have h1 : fderiv ℝ ψ y (planeDir dir) =
          fderiv ℝ φ (reflectAt false y) (reflIso false (planeDir dir)) := by
        rw [hcomp, ContinuousLinearMap.comp_apply]
        simp [R, reflIso_apply]
      fin_cases dir
      · have hr0 : reflIso false (planeDir 0) = planeDir 0 := by
          rw [reflIso_apply]; ext j; fin_cases j <;>
            simp [FloerBridge.reflectAt_apply_zero, FloerBridge.reflectAt_apply_one, planeDir]
        have h1' : fderiv ℝ ψ y (planeDir 0) = fderiv ℝ φ (reflectAt false y) (reflIso false (planeDir 0)) := h1
        simp [h1', hr0]
      · have hr1 : reflIso false (planeDir 1) = -(planeDir 1) := by
          rw [reflIso_apply]; ext j; fin_cases j <;>
            simp [FloerBridge.reflectAt_apply_zero, FloerBridge.reflectAt_apply_one, planeDir]
        have h1' : fderiv ℝ ψ y (planeDir 1) = fderiv ℝ φ (reflectAt false y) (reflIso false (planeDir 1)) := h1
        simp [h1', hr1, map_neg]
    have h1 := hwd.2.2 ψ hψ
    simp only [Measure.restrict_univ] at h1 ⊢
    have hi1 : ∫ x, f (reflectAt false x) * fderiv ℝ φ x (planeDir dir) =
        (if dir = 0 then (1 : ℝ) else -1) * ∫ x, f x * fderiv ℝ ψ x (planeDir dir) := by
      rw [← integral_mul_left]
      have := hmp.integral_comp (reflIso false).toHomeomorph.measurableEmbedding
        (fun x => f (reflectAt false x) * fderiv ℝ φ x (planeDir dir))
      rw [← this]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [reflIso_apply, FloerBridge.reflect_reflect, hfd x]; ring
    have hi2 : ∫ x, ((if dir = 0 then (1 : ℝ) else -1) * g (reflectAt false x)) * φ x =
        (if dir = 0 then (1 : ℝ) else -1) * ∫ x, g x * ψ x := by
      rw [← integral_mul_left]
      have := hmp.integral_comp (reflIso false).toHomeomorph.measurableEmbedding
        (fun x => ((if dir = 0 then (1 : ℝ) else -1) * g (reflectAt false x)) * φ x)
      rw [← this]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [reflIso_apply, FloerBridge.reflect_reflect, ψ]; ring
    rw [hi1, h1, hi2]; ring

private theorem word_reflect_false {k : ℕ} {f : PlaneCoord → ℝ} {H : ℕ × ℕ → PlaneCoord → ℝ}
    (hH : ∀ ab ∈ chartMultiIndices k, chartWeakDerivWord univ (chartDirectionWord ab) f (H ab)) :
    ∀ ab ∈ chartMultiIndices k,
      chartWeakDerivWord univ (chartDirectionWord ab) (fun y => f (reflectAt false y))
        (fun y => ((-1 : ℝ) ^ ab.2) * H ab (reflectAt false y)) := by
  intro ⟨a, b⟩ hab
  have hab' : a + b ≤ k :=
    (by simpa [chartMultiIndices] using hab : (a < k + 1 ∧ b < k + 1) ∧ a + b ≤ k).2
  induction a with
  | zero =>
    induction b with
    | zero =>
      have h := hH (0, 0) (by simp [chartMultiIndices])
      change f =ᵐ[volume.restrict univ] H (0, 0) at h
      rw [Measure.restrict_univ] at h
      have h' := (reflIso false).measurePreserving.quasiMeasurePreserving.ae_eq h
      change (fun y => f (reflectAt false y)) =ᵐ[volume.restrict univ] _
      rw [Measure.restrict_univ]
      filter_upwards [h'] with y hy; simpa [reflIso_apply] using hy
    | succ b' ih =>
      have hw : chartDirectionWord (0, b' + 1) = planeDir 1 :: chartDirectionWord (0, b') := by
        simp [chartDirectionWord, List.replicate_succ]
      rw [hw]
      refine ⟨fun y => ((-1 : ℝ) ^ b') * H (0, b') (reflectAt false y), ih (by simp [chartMultiIndices]; omega) (by omega), ?_⟩
      have hst := hH (0, b' + 1) (by simp [chartMultiIndices]; omega)
      rw [hw] at hst
      obtain ⟨mid, hmid, hwd⟩ := hst
      have hm_eq := word_unique' isOpen_univ _ hmid (hH (0, b') (by simp [chartMultiIndices]; omega))
      have hwd' := FloerThickening.Bridge.weak_congr isOpen_univ hwd hm_eq EventuallyEq.rfl
      have href := weakDeriv_reflect_false (1 : Fin 2) hwd'
      have hsc := ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.weakMultiplier univ isOpen_univ
        (planeDir 1) (fun _ => (-1 : ℝ) ^ b') _ _ (fun _ => contDiffOn_const) href
      refine FloerThickening.Bridge.weak_congr isOpen_univ hsc EventuallyEq.rfl
        (Eventually.of_forall fun y => by
          dsimp only
          simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, fderiv_const, Pi.zero_apply,
            ContinuousLinearMap.zero_apply, mul_zero, add_zero, pow_succ]
          ring)
  | succ a' ih =>
    have hw : chartDirectionWord (a' + 1, b) = planeDir 0 :: chartDirectionWord (a', b) := by
      simp [chartDirectionWord, List.replicate_succ]
    rw [hw]
    refine ⟨fun y => ((-1 : ℝ) ^ b) * H (a', b) (reflectAt false y),
      ih (by simp [chartMultiIndices]; omega) (by omega), ?_⟩
    have hst := hH (a' + 1, b) (by simp [chartMultiIndices]; omega)
    rw [hw] at hst
    obtain ⟨mid, hmid, hwd⟩ := hst
    have hm_eq := word_unique' isOpen_univ _ hmid (hH (a', b) (by simp [chartMultiIndices]; omega))
    have hwd' := FloerThickening.Bridge.weak_congr isOpen_univ hwd hm_eq EventuallyEq.rfl
    have href := weakDeriv_reflect_false (0 : Fin 2) hwd'
    have hsc := ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.weakMultiplier univ isOpen_univ
      (planeDir 0) (fun _ => (-1 : ℝ) ^ b) _ _ (fun _ => contDiffOn_const) href
    refine FloerThickening.Bridge.weak_congr isOpen_univ hsc EventuallyEq.rfl
      (Eventually.of_forall fun y => by
        dsimp only
        simp only [↓reduceIte, one_mul, fderiv_const, Pi.zero_apply, ContinuousLinearMap.zero_apply,
          mul_zero, add_zero])

private theorem weightedSob_zero (δ N : ℝ) : ∀ m : ℕ, FloerEndMap.WeightedSob δ N m (0 : PlaneCoord → ℝ)
  | 0 => ⟨fun _ => rfl, aestronglyMeasurable_const, by
      simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_mul, ENNReal.ofReal_zero, lintegral_zero, ENNReal.zero_lt_top]⟩
  | m + 1 => ⟨weightedSob_zero δ N 0, fun _ =>
      ⟨0, ⟨locallyIntegrableOn_zero, locallyIntegrableOn_zero, fun _ _ => by simp⟩,
        weightedSob_zero δ N m⟩⟩

private theorem weightedSob_finset_sum {α : Type*} {δ N : ℝ} (m : ℕ) (s : Finset α)
    (f : α → PlaneCoord → ℝ) (hf : ∀ a ∈ s, FloerEndMap.WeightedSob δ N m (f a)) :
    FloerEndMap.WeightedSob δ N m (fun y => ∑ a ∈ s, f a y) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simpa only [Finset.sum_empty] using weightedSob_zero δ N m
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact FloerEndMap.sob_add m (f a) (fun y => ∑ b ∈ s, f b y)
      (hf a (Finset.mem_insert_self _ _)) (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

/-- Helper isolated from manifold typeclasses: the unweighted end-function `v_end` lies in
`IsFloerTail k 0 N`. -/
private theorem v_end_isFloerTail0 {d k : ℕ} {N : ℝ}
    {vp vm : PlaneCoord → (Fin (2 * d) → ℝ)}
    {Hp Hm : Fin (2 * d) → ℕ × ℕ → PlaneCoord → ℝ}
    (hHp : ∀ i, ∀ ab ∈ chartMultiIndices k,
      chartWeakDerivWord univ (chartDirectionWord ab) (fun y => vp y i) (Hp i ab) ∧
      Function.Periodic (Hp i ab) (planeDir 0) ∧
      AEStronglyMeasurable (Hp i ab) volume ∧
      Memℒp (Hp i ab) 2 (volume.restrict strip01))
    (hHm : ∀ i, ∀ ab ∈ chartMultiIndices k,
      chartWeakDerivWord univ (chartDirectionWord ab) (fun y => vm y i) (Hm i ab) ∧
      Function.Periodic (Hm i ab) (planeDir 0) ∧
      AEStronglyMeasurable (Hm i ab) volume ∧
      Memℒp (Hm i ab) 2 (volume.restrict strip01))
    (b : Bool) :
    IsFloerTail k 0 N (fun y => if b then vp y else vm (reflectAt false y)) := by
  have hsub_ep : endPeriod N ⊆ strip01 := fun y hy => ⟨hy.1, hy.2.1⟩
  cases b with
  | true =>
    refine ⟨Hp, fun i ab hab => ⟨?_, (hHp i ab hab).2.1, (hHp i ab hab).2.2.1.restrict⟩, ?_⟩
    · exact ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.KernelRange.word_restrict
        isOpen_univ (FloerEndMap.isOpen_endStrip N) (subset_univ _) _ _ _ (hHp i ab hab).1
    · unfold floerTailJetPow
      refine ENNReal.sum_lt_top.2 fun i _ => ENNReal.sum_lt_top.2 fun ab hab => ?_
      have hlt : ∫⁻ y in strip01, ‖Hp i ab y‖ₑ ^ (2 : ℝ) < ⊤ := by
        have h := (eLpNorm_lt_top_iff_lintegral_rpow_nnnorm_lt_top (by norm_num) (by norm_num)).1
          (hHp i ab hab).2.2.2.2
        simpa only [ENNReal.toReal_ofNat] using h
      refine lt_of_le_of_lt (lintegral_mono_set hsub_ep) ?_
      refine lt_of_eq_of_lt ?_ hlt
      refine lintegral_congr fun y => ?_
      simp only [mul_zero, zero_mul, Real.exp_zero, mul_one, Real.enorm_eq_ofReal_abs,
        ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  | false =>
    let Href : Fin (2 * d) → ℕ × ℕ → PlaneCoord → ℝ := fun i ab y =>
      ((-1 : ℝ) ^ ab.2) * Hm i ab (reflectAt false y)
    refine ⟨Href, fun i ab hab => ⟨?_, fun y => ?_, ?_⟩, ?_⟩
    · exact ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.KernelRange.word_restrict
        isOpen_univ (FloerEndMap.isOpen_endStrip N) (subset_univ _) _ _ _
        (word_reflect_false (fun cd hcd => (hHm i cd hcd).1) ab hab)
    · dsimp only [Href]
      rw [FloerBridge.reflect_period, (hHm i ab hab).2.1 (reflectAt false y)]
    · have h1 : AEStronglyMeasurable (fun y => Hm i ab (reflIso false y)) volume :=
        (hHm i ab hab).2.2.1.comp_measurePreserving (reflIso false).measurePreserving
      have h2 : AEStronglyMeasurable (fun y => Hm i ab (reflectAt false y)) volume :=
        h1.congr (Eventually.of_forall fun y => by dsimp only; rw [reflIso_apply])
      exact (h2.const_mul _).restrict
    · unfold floerTailJetPow
      refine ENNReal.sum_lt_top.2 fun i _ => ENNReal.sum_lt_top.2 fun ab hab => ?_
      have hlt : ∫⁻ y in strip01, ‖Hm i ab y‖ₑ ^ (2 : ℝ) < ⊤ := by
        have h := (eLpNorm_lt_top_iff_lintegral_rpow_nnnorm_lt_top (by norm_num) (by norm_num)).1
          (hHm i ab hab).2.2.2.2
        simpa only [ENNReal.toReal_ofNat] using h
      have hmp := (reflIso false).measurePreserving
      have hpre : (reflIso false) ⁻¹' strip01 = strip01 := by
        ext y; simp [strip01, reflIso_apply, FloerBridge.reflectAt_apply_zero]
      have heq_l : ∫⁻ y in strip01, ‖Hm i ab (reflectAt false y)‖ₑ ^ (2 : ℝ) =
          ∫⁻ y in strip01, ‖Hm i ab y‖ₑ ^ (2 : ℝ) := by
        have h := hmp.setLIntegral_comp_preimage_emb (reflIso false).toHomeomorph.measurableEmbedding
          (fun y => ‖Hm i ab y‖ₑ ^ (2 : ℝ)) strip01
        rw [hpre] at h
        simpa [reflIso_apply] using h
      refine lt_of_le_of_lt (lintegral_mono_set hsub_ep) ?_
      refine lt_of_eq_of_lt ?_ (heq_l.symm ▸ hlt)
      refine lintegral_congr fun y => ?_
      have hsq_eq : (Href i ab y) ^ 2 = (Hm i ab (reflectAt false y)) ^ 2 := by
        have hneg1 : ((-1 : ℝ) ^ ab.2) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        simp only [Href, mul_pow, hneg1, one_mul]
      rw [hsq_eq]
      simp only [mul_zero, zero_mul, Real.exp_zero, mul_one, Real.enorm_eq_ofReal_abs,
        ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

private theorem constOrbit_tail_from_sol {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    (nd : NeckGluingData T p q r k δ) (rs : RotationSystem nd) (cp : ConstOrbitPack nd)
    {vp vm : PlaneCoord → (Fin (2 * cp.C.d) → ℝ)}
    {Hp Hm : Fin (2 * cp.C.d) → ℕ × ℕ → PlaneCoord → ℝ}
    (hvp_per : ∀ y, vp (y + planeDir 0) = vp y)
    (hvm_per : ∀ y, vm (y + planeDir 0) = vm y)
    (hHp : ∀ i, ∀ ab ∈ chartMultiIndices k,
      chartWeakDerivWord univ (chartDirectionWord ab) (fun y => vp y i) (Hp i ab) ∧
      Function.Periodic (Hp i ab) (planeDir 0) ∧
      AEStronglyMeasurable (Hp i ab) volume ∧
      Memℒp (Hp i ab) 2 (volume.restrict strip01))
    (hHm : ∀ i, ∀ ab ∈ chartMultiIndices k,
      chartWeakDerivWord univ (chartDirectionWord ab) (fun y => vm y i) (Hm i ab) ∧
      Function.Periodic (Hm i ab) (planeDir 0) ∧
      AEStronglyMeasurable (Hm i ab) volume ∧
      Memℒp (Hm i ab) 2 (volume.restrict strip01))
    (hup_eq_um : (fun y => Real.exp (-(δ * y 1)) • vp y) =ᵐ[volume]
      fun y => Real.exp (δ * y 1) • vm y)
    (b : Bool) :
    let X := nd.sq.includeData.1.raw
    let ξ : FloerAlong X := fun y => esrc cp.C cp.C.T (y 0) (Real.exp (-(δ * y 1)) • vp y)
    IsFloerTail k δ rs.msq.choice.cut (X.tubeExpr b (rs.msq.choice.tube b) ξ) := by
  letI := T.σ.manifold
  let X := nd.sq.includeData.1.raw
  letI : ChartedSpace T.B X.target.M := X.target.charts
  letI : ChartedSpace X.target.B T.M := X.target.charts
  have hlift_sq : ∀ y : PlaneCoord, X.liftMap y = q.loop (y 0 : FloerTime) := nd.sq_map
  let up : PlaneCoord → (Fin (2 * cp.C.d) → ℝ) := fun y => Real.exp (-(δ * y 1)) • vp y
  let um : PlaneCoord → (Fin (2 * cp.C.d) → ℝ) := fun y => Real.exp (δ * y 1) • vm y
  let ξ : FloerAlong X := fun y => esrc cp.C cp.C.T (y 0) (up y)
  let N := rs.msq.choice.cut
  have htb : floerOrbitAt X.p X.q b = q := by cases b <;> rfl
  let Ab : FloerTube q := htb ▸ rs.msq.choice.tube b
  obtain ⟨RF, hRF_frame⟩ := esrc_relFrame nd cp Ab k
  have hbd := (relFrame_bdCoeff RF N).1
  have htube_eq : ∀ y ∈ endStrip N,
      (by
        cases b with
        | false => exact X.tubeExpr false (rs.msq.choice.tube false) ξ y
        | true => exact X.tubeExpr true (rs.msq.choice.tube true) ξ y : Fin Ab.n → ℝ) =
      RF.toTube y (up (reflectAt b y)) := by
    intro y hy
    have hlift_y : X.liftMap y = X.map.outward b y := by
      cases b with
      | true => rfl
      | false =>
        show X.liftMap y = X.map.u ((y 0 : FloerTime), -(y 1))
        rw [hlift_sq]
        have h1 := hlift_sq (pt (y 0) (-(y 1)))
        simpa [FloerCylinderInput.liftMap, FloerCylinderMap.outward, pt_zero, pt_one] using h1.symm
    have h0 : reflectAt b y 0 = y 0 := FloerBridge.reflectAt_apply_zero b y
    have hfr := RF.frame_rel y (mem_univ y) (up (reflectAt b y))
    rw [hRF_frame y] at hfr
    rw [← hfr]
    cases b with
    | true =>
      show mfderiv T.I 𝓘(ℝ, Fin Ab.n → ℝ) (Ab.log (y 0 : FloerTime)) (X.map.outward true y)
          (esrc cp.C cp.C.T (reflectAt true y 0) (up (reflectAt true y))) =
        mfderiv T.I 𝓘(ℝ, Fin Ab.n → ℝ) (Ab.log (y 0 : FloerTime)) (X.liftMap y)
          (esrc cp.C cp.C.T (y 0) (up (reflectAt true y)))
      rw [h0]; rfl
    | false =>
      show mfderiv T.I 𝓘(ℝ, Fin Ab.n → ℝ) (Ab.log (y 0 : FloerTime)) (X.map.outward false y)
          (esrc cp.C cp.C.T (reflectAt false y 0) (up (reflectAt false y))) =
        mfderiv T.I 𝓘(ℝ, Fin Ab.n → ℝ) (Ab.log (y 0 : FloerTime)) (X.liftMap y)
          (esrc cp.C cp.C.T (y 0) (up (reflectAt false y)))
      rw [h0]
      have hkey : ∀ (m₁ m₂ : T.M), m₁ = m₂ →
          mfderiv T.I 𝓘(ℝ, Fin Ab.n → ℝ) (Ab.log (y 0 : FloerTime)) m₁
            (esrc cp.C cp.C.T (y 0) (up (reflectAt false y))) =
          mfderiv T.I 𝓘(ℝ, Fin Ab.n → ℝ) (Ab.log (y 0 : FloerTime)) m₂
            (esrc cp.C cp.C.T (y 0) (up (reflectAt false y))) := by
        rintro m _ rfl; rfl
      exact hkey _ _ hlift_y.symm
  let v_end : PlaneCoord → (Fin (2 * cp.C.d) → ℝ) := fun y =>
    if b then vp y else vm (reflectAt false y)
  have hv_end_per : Function.Periodic v_end (planeDir 0) := fun y => by
    cases b
    · simp [v_end, FloerBridge.reflect_period, hvm_per]
    · simp [v_end, hvp_per]
  have hv_end_sob0 : ∀ i, FloerEndMap.WeightedSob 0 N k (fun y => v_end y i) :=
    (FloerBridge.isFloerTail_iff_sob hv_end_per).1 (v_end_isFloerTail0 hHp hHm b)
  have hv_end_sob : ∀ i, FloerEndMap.WeightedSob δ N k (fun y => Real.exp (-(δ * y 1)) * v_end y i) := fun i => by
    simpa only [zero_add] using FloerBridge.sob_expweight (δ := 0) δ k _ (hv_end_sob0 i)
  let f_end : PlaneCoord → Fin Ab.n → ℝ := fun y => RF.toTube y (fun i => Real.exp (-(δ * y 1)) * v_end y i)
  have hf_end_per : Function.Periodic f_end (planeDir 0) := fun y => by
    have h1 : (y + planeDir 0) 1 = y 1 := by simp [planeDir, EuclideanSpace.single_apply]
    have hv1 := hv_end_per y
    simp only [f_end, RF.periodic_toTube y, h1, hv1]
  have hf_end_sob : ∀ j : Fin Ab.n, FloerEndMap.WeightedSob δ N k (fun y => f_end y j) := fun j => by
    have hexp : (fun y => f_end y j) =
        fun y => ∑ i : Fin (2 * cp.C.d), RF.toTube y (Pi.single i 1) j *
          (Real.exp (-(δ * y 1)) * v_end y i) := by
      funext y
      have hv_dec : (fun i => Real.exp (-(δ * y 1)) * v_end y i) =
          ∑ i : Fin (2 * cp.C.d),
            (Real.exp (-(δ * y 1)) * v_end y i) • (Pi.single i (1 : ℝ) : Fin (2 * cp.C.d) → ℝ) := by
        ext i'; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => simp only [f_end]; rw [hv_dec, map_sum]
      simp only [Finset.sum_apply, _root_.map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [hexp]
    refine weightedSob_finset_sum k Finset.univ _ fun i _ =>
      FloerBridge.sob_bdd k _ _ (hbd j i) (hv_end_sob i)
  have htail_f : IsFloerTail k δ N f_end := (FloerBridge.isFloerTail_iff_sob hf_end_per).2 hf_end_sob
  have hae_u : ∀ᵐ y ∂volume.restrict (endStrip N),
      up (reflectAt b y) = fun i => Real.exp (-(δ * y 1)) * v_end y i := by
    cases b with
    | true =>
      exact Eventually.of_forall fun y => by funext i; simp [up, v_end, reflectAt]
    | false =>
      have hmp := (reflIso false).measurePreserving.quasiMeasurePreserving.ae_eq hup_eq_um
      filter_upwards [ae_restrict_of_ae hmp] with y hy
      have h1 : (reflectAt false y) 1 = -(y 1) := by rw [FloerBridge.reflectAt_apply_one]; simp
      have h2 : up (reflectAt false y) = um (reflectAt false y) := by simpa [reflIso_apply] using hy
      rw [h2]; funext i; simp [um, v_end, h1]
  obtain ⟨Gf, hGf, hfin_f⟩ := htail_f
  cases b with
  | true =>
    refine ⟨Gf, fun j ab hab => ⟨?_, (hGf j ab hab).2.1, (hGf j ab hab).2.2⟩, hfin_f⟩
    refine word_congr_both' (FloerEndMap.isOpen_endStrip N) _ (hGf j ab hab).1 ?_ EventuallyEq.rfl
    filter_upwards [ae_restrict_mem (FloerEndMap.isOpen_endStrip N).measurableSet, hae_u] with y hy hu_eq
    have ht := htube_eq y hy
    change f_end y j = X.tubeExpr true (rs.msq.choice.tube true) ξ y j
    dsimp only at ht; rw [ht, hu_eq]
  | false =>
    refine ⟨Gf, fun j ab hab => ⟨?_, (hGf j ab hab).2.1, (hGf j ab hab).2.2⟩, hfin_f⟩
    refine word_congr_both' (FloerEndMap.isOpen_endStrip N) _ (hGf j ab hab).1 ?_ EventuallyEq.rfl
    filter_upwards [ae_restrict_mem (FloerEndMap.isOpen_endStrip N).measurableSet, hae_u] with y hy hu_eq
    have ht := htube_eq y hy
    change f_end y j = X.tubeExpr false (rs.msq.choice.tube false) ξ y j
    dsimp only at ht; rw [ht, hu_eq]

/-! ### 4. Surjectivity on compactly supported forms and main theorem -/

/-- Multiplying a `W^{m,2}(U)` function on a relatively compact open set `U` by a smooth axial function. -/
private theorem isChartSobolev_mul_axis_compact {U : Set PlaneCoord} (hU : IsOpen U)
    (hUc : IsCompact (closure U)) {m : ℕ} {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {f : PlaneCoord → ℝ} (hf : IsChartSobolev U m 2 f) :
    IsChartSobolev U m 2 (fun y => ψ (y 1) * f y) := by
  obtain ⟨G, hG⟩ := hf
  refine ⟨fun ab y => ∑ j ∈ Finset.range (ab.2 + 1),
    (Nat.choose ab.2 j : ℝ) * iteratedDeriv j ψ (y 1) * G (ab.1, ab.2 - j) y, fun ab hab => ?_⟩
  have hab' : ab.1 + ab.2 ≤ m :=
    (by simpa [chartMultiIndices] using hab : (ab.1 < m + 1 ∧ ab.2 < m + 1) ∧ ab.1 + ab.2 ≤ m).2
  refine ⟨word_mul_axis_leibniz hU hψ (fun cd hcd => (hG cd hcd).1) ab hab, ?_⟩
  refine memℒp_finset_sum _ fun j hj => ?_
  have hj' : j ≤ ab.2 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have hcd : (ab.1, ab.2 - j) ∈ chartMultiIndices m := by
    simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
  have hc : Continuous (fun y : PlaneCoord => (Nat.choose ab.2 j : ℝ) * iteratedDeriv j ψ (y 1)) :=
    continuous_const.mul ((contDiff_iteratedDeriv_infty' hψ j).continuous.comp (continuous_coord 1))
  obtain ⟨B, hB⟩ := hUc.exists_bound_of_continuousOn hc.continuousOn
  refine ((hG _ hcd).2.norm.const_mul (max B 0)).mono' (hc.aestronglyMeasurable.mul (hG _ hcd).2.1) ?_
  filter_upwards [ae_restrict_mem hU.measurableSet] with y hy
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right ((hB y (subset_closure hy)).trans (le_max_left _ _)) (norm_nonneg _)

/-- Surjectivity of `rs.Dq` on compactly supported target forms. -/
private theorem constOrbit_solve_compact {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    (nd : NeckGluingData T p q r k δ) (rs : RotationSystem nd) (cp : ConstOrbitPack nd)
    (hCn : ∀ w ξ η, rs.msq.rel w ξ → rs.mtq.rel (rs.Dq w) η →
      FloerWeakEquation cp.Cn .trajectory ξ η)
    {y' : rs.Yq} {η : FloerForms nd.sq.includeData.1.raw}
    (hy' : rs.mtq.rel y' η) {M : ℝ} (hM : ∀ z : PlaneCoord, M ≤ |z 1| → η z = 0) :
    ∃ w : rs.Wq, rs.Dq w = y' := by
  letI := T.σ.manifold
  letI := T.σ.finite
  let X := nd.sq.includeData.1.raw
  letI : ChartedSpace T.B X.target.M := X.target.charts
  letI : ChartedSpace X.target.B T.M := X.target.charts
  have hlift_sq : ∀ y : PlaneCoord, X.liftMap y = q.loop (y 0 : FloerTime) := nd.sq_map
  let L := endLimit cp.C.d cp.P.S cp.P.hS cp.P.hSp
  have hη_mem : η ∈ rs.mtq.choice.targetCarrier := rs.mtq.isRealization.rep_mem y' η hy'
  let g0 : PlaneCoord → (Fin (2 * cp.C.d) → ℝ) :=
    fun y => (2 : ℝ) • (etgt cp.C cp.C.T (y 0)).symm (η y (planeDir 0))
  let g : PlaneCoord → (Fin (2 * cp.C.d) → ℝ) := fun y => g0 (fold y)
  obtain ⟨hg_per, hg_ae, hg_aesm, G₀, hG₀⟩ := compact_datum_jet nd rs cp hη_mem hM
  obtain ⟨vp, Hp, hvp_per, hvp_weak, hHp⟩ :=
    constOrbit_solve_exp_sign nd cp hg_per hg_aesm hG₀ 1 (Or.inl rfl)
  obtain ⟨vm, Hm, hvm_per, hvm_weak, hHm⟩ :=
    constOrbit_solve_exp_sign nd cp hg_per hg_aesm hG₀ (-1) (Or.inr rfl)
  let up : PlaneCoord → (Fin (2 * cp.C.d) → ℝ) := fun y => Real.exp (-(δ * y 1)) • vp y
  let um : PlaneCoord → (Fin (2 * cp.C.d) → ℝ) := fun y => Real.exp (δ * y 1) • vm y
  have hup_weak : (Dinf L 0).WeakEquation univ up g :=
    Dinf_weakEquation_exp L (endLimit_det_a₁ cp.P.hS cp.P.hSp) δ (by simpa only [one_mul] using hvp_weak)
  have hum_weak : (Dinf L 0).WeakEquation univ um g := by
    have h := Dinf_weakEquation_exp L (endLimit_det_a₁ cp.P.hS cp.P.hSp) (-δ)
      (by simpa only [neg_mul, one_mul] using hvm_weak)
    simpa only [um, neg_mul, neg_neg] using h
  let wdiff : PlaneCoord → (Fin (2 * cp.C.d) → ℝ) := fun y => up y - um y
  have hw_per : ∀ y, wdiff (y + planeDir 0) = wdiff y := fun y => by
    have h1 : (y + planeDir 0) 1 = y 1 := by simp [planeDir, EuclideanSpace.single_apply]
    simp only [wdiff, up, um, h1, hvp_per y, hvm_per y]
  have hw_weak : (Dinf L 0).WeakEquation univ wdiff 0 := by
    have hP := smoothElliptic_Dinf L 0 (endLimit_det_a₁ cp.P.hS cp.P.hSp)
      (endLimit_elliptic cp.P.hS cp.P.hSp)
    have h := weakEquation_sub' (Dinf L 0) isOpen_univ hP hup_weak hum_weak
    simpa only [sub_self] using h
  have h00 : ((0, 0) : ℕ × ℕ) ∈ chartMultiIndices k := by simp [chartMultiIndices]
  have hvp_eq0 : ∀ i, (fun y => vp y i) =ᵐ[volume] Hp i (0, 0) := fun i => by
    have h : (fun y => vp y i) =ᵐ[volume.restrict univ] Hp i (0, 0) := (hHp i (0, 0) h00).1
    rwa [Measure.restrict_univ] at h
  have hvm_eq0 : ∀ i, (fun y => vm y i) =ᵐ[volume] Hm i (0, 0) := fun i => by
    have h : (fun y => vm y i) =ᵐ[volume.restrict univ] Hm i (0, 0) := (hHm i (0, 0) h00).1
    rwa [Measure.restrict_univ] at h
  have hvp_L2_s : ∀ i, Memℒp (fun y => vp y i) 2 (volume.restrict strip01) := fun i =>
    (hHp i (0, 0) h00).2.2.2.ae_eq (ae_restrict_of_ae (hvp_eq0 i).symm)
  have hvm_L2_s : ∀ i, Memℒp (fun y => vm y i) 2 (volume.restrict strip01) := fun i =>
    (hHm i (0, 0) h00).2.2.2.ae_eq (ae_restrict_of_ae (hvm_eq0 i).symm)
  have hw_loc : IsChartSobolevLocVec univ 0 2 wdiff := by
    intro i V hVo hVc
    have hbd : Bornology.IsBounded V := hVc.1.isBounded.subset subset_closure
    have hvp_V : Memℒp (fun y => vp y i) 2 (volume.restrict V) :=
      memℒp_bounded ((hHp i (0, 0) h00).2.2.1.congr (hvp_eq0 i).symm)
        (fun y => congrFun (hvp_per y) i) (hvp_L2_s i) hbd
    have hvm_V : Memℒp (fun y => vm y i) 2 (volume.restrict V) :=
      memℒp_bounded ((hHm i (0, 0) h00).2.2.1.congr (hvm_eq0 i).symm)
        (fun y => congrFun (hvm_per y) i) (hvm_L2_s i) hbd
    obtain ⟨Bp, hBp⟩ := hVc.1.exists_bound_of_continuousOn
      (Real.continuous_exp.comp (continuous_const.mul (continuous_coord 1)).neg).continuousOn
    obtain ⟨Bm, hBm⟩ := hVc.1.exists_bound_of_continuousOn
      (Real.continuous_exp.comp (continuous_const.mul (continuous_coord 1))).continuousOn
    have hup_V : Memℒp (fun y => up y i) 2 (volume.restrict V) :=
      (hvp_V.norm.const_mul (max Bp 0)).mono'
        ((Real.continuous_exp.comp (continuous_const.mul (continuous_coord 1)).neg).aestronglyMeasurable.mul hvp_V.1)
        (by
          filter_upwards [ae_restrict_mem hVo.measurableSet] with y hy
          dsimp only [up, Pi.smul_apply, smul_eq_mul]
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right ((hBp y (subset_closure hy)).trans (le_max_left _ _)) (norm_nonneg _))
    have hum_V : Memℒp (fun y => um y i) 2 (volume.restrict V) :=
      (hvm_V.norm.const_mul (max Bm 0)).mono'
        ((Real.continuous_exp.comp (continuous_const.mul (continuous_coord 1))).aestronglyMeasurable.mul hvm_V.1)
        (by
          filter_upwards [ae_restrict_mem hVo.measurableSet] with y hy
          dsimp only [um, Pi.smul_apply, smul_eq_mul]
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right ((hBm y (subset_closure hy)).trans (le_max_left _ _)) (norm_nonneg _))
    refine ⟨fun _ y => wdiff y i, fun ab hab => ?_⟩
    have hab0 : ab = (0, 0) := by
      simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab
      ext <;> omega
    subst hab0
    exact ⟨EventuallyEq.rfl, hup_V.sub hum_V⟩
  have hw_decay : IntegrableOn (fun y => Real.exp (-(2 * δ * |y 1|)) * (wdiff y ⬝ᵥ wdiff y)) strip01 := by
    have hdom : IntegrableOn (fun y => 2 * (vp y ⬝ᵥ vp y + vm y ⬝ᵥ vm y)) strip01 := by
      have hp_int : IntegrableOn (fun y => vp y ⬝ᵥ vp y) strip01 := by
        have e : (fun y => vp y ⬝ᵥ vp y) = fun y => ∑ i, vp y i ^ 2 := by funext y; simp [dotProduct, sq]
        rw [e]; exact integrable_finset_sum _ fun i _ => (hvp_L2_s i).integrable_sq
      have hm_int : IntegrableOn (fun y => vm y ⬝ᵥ vm y) strip01 := by
        have e : (fun y => vm y ⬝ᵥ vm y) = fun y => ∑ i, vm y i ^ 2 := by funext y; simp [dotProduct, sq]
        rw [e]; exact integrable_finset_sum _ fun i _ => (hvm_L2_s i).integrable_sq
      exact (hp_int.add hm_int).const_mul 2
    have hmeas : AEStronglyMeasurable (fun y => Real.exp (-(2 * δ * |y 1|)) * (wdiff y ⬝ᵥ wdiff y))
        (volume.restrict strip01) := by
      have hw_i : ∀ i, AEStronglyMeasurable (fun y => wdiff y i) (volume.restrict strip01) := fun i =>
        ((Real.continuous_exp.comp (continuous_const.mul (continuous_coord 1)).neg).aestronglyMeasurable.mul
          (hvp_L2_s i).1).sub
          ((Real.continuous_exp.comp (continuous_const.mul (continuous_coord 1))).aestronglyMeasurable.mul
            (hvm_L2_s i).1)
      have h2 : AEStronglyMeasurable (fun y => wdiff y ⬝ᵥ wdiff y) (volume.restrict strip01) :=
        Finset.aestronglyMeasurable_sum _ fun i _ => (hw_i i).mul (hw_i i)
      exact (Real.continuous_exp.comp ((continuous_const.mul (continuous_coord 1).abs).neg)).aestronglyMeasurable.mul h2
    refine hdom.mono' hmeas (Eventually.of_forall fun y => ?_)
    have hnn_w : 0 ≤ Real.exp (-(2 * δ * |y 1|)) * (wdiff y ⬝ᵥ wdiff y) :=
      mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
    rw [Real.norm_of_nonneg hnn_w]
    have hδ0 : 0 < δ := nd.sq.small.2.1
    have hp_e : Real.exp (-(2 * δ * |y 1|)) * Real.exp (-(δ * y 1)) ^ 2 ≤ 1 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      exact Real.exp_le_one_iff.2 (by push_cast; nlinarith [neg_abs_le (y 1)])
    have hm_e : Real.exp (-(2 * δ * |y 1|)) * Real.exp (δ * y 1) ^ 2 ≤ 1 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      exact Real.exp_le_one_iff.2 (by push_cast; nlinarith [le_abs_self (y 1)])
    simp only [dotProduct, wdiff, up, um, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hsq : (Real.exp (-(δ * y 1)) * vp y i - Real.exp (δ * y 1) * vm y i) ^ 2 ≤
        2 * (Real.exp (-(δ * y 1)) ^ 2 * (vp y i) ^ 2 + Real.exp (δ * y 1) ^ 2 * (vm y i) ^ 2) := by
      nlinarith [sq_nonneg (Real.exp (-(δ * y 1)) * vp y i + Real.exp (δ * y 1) * vm y i)]
    have h1 := mul_le_mul_of_nonneg_left hsq (Real.exp_pos (-(2 * δ * |y 1|))).le
    have h2 : Real.exp (-(2 * δ * |y 1|)) * (Real.exp (-(δ * y 1)) ^ 2 * vp y i ^ 2) ≤ vp y i ^ 2 := by
      rw [← mul_assoc]; exact (mul_le_mul_of_nonneg_right hp_e (sq_nonneg _)).trans (by simp)
    have h3 : Real.exp (-(2 * δ * |y 1|)) * (Real.exp (δ * y 1) ^ 2 * vm y i ^ 2) ≤ vm y i ^ 2 := by
      rw [← mul_assoc]; exact (mul_le_mul_of_nonneg_right hm_e (sq_nonneg _)).trans (by simp)
    nlinarith [sq (Real.exp (-(δ * y 1)) * vp y i - Real.exp (δ * y 1) * vm y i),
      sq (vp y i), sq (vm y i)]
  have hw_zero : wdiff =ᵐ[volume] 0 :=
    eq_zero_of_weak_Dinf_zero cp.P.hS cp.P.hSp cp.P.limit cp.P.selfAdjoint
      cp.gap_pos cp.δ_lt_gap cp.hbound hw_per hw_loc hw_weak hw_decay
  have hup_eq_um : up =ᵐ[volume] um := by
    filter_upwards [hw_zero] with y hy
    exact sub_eq_zero.1 hy
  let ξ : FloerAlong X := fun y => esrc cp.C cp.C.T (y 0) (up y)
  have hu_sm : ContMDiff 𝓘(ℝ, PlaneCoord) X.target.I ∞ X.liftMap := by
    have h : X.liftMap = fun w : PlaneCoord => q.loop (w 0 : FloerTime) := funext hlift_sq
    show ContMDiff 𝓘(ℝ, PlaneCoord) T.I ∞ X.liftMap
    rw [h]
    exact q.smooth.comp (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff.contMDiff
  have hξ_per : IsPeriodicAE ξ := Eventually.of_forall fun y => by
    have h0 : (y + planeDir 0) 0 = y 0 + 1 := by simp [planeDir, EuclideanSpace.single_apply]
    have h1 : (y + planeDir 0) 1 = y 1 := by simp [planeDir, EuclideanSpace.single_apply]
    simp only [ξ, up, h0, h1, hvp_per y, esrc, efr_pt_per]
  have hξ_sob : X.IsLocalSobolev k ξ := by
    intro P j
    have hvp_P : ∀ i, IsChartSobolev P.region k 2 (fun y => vp y i) := fun i => by
      refine ⟨fun ab => Hp i ab, fun ab hab => ⟨?_, ?_⟩⟩
      · exact ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.KernelRange.word_restrict
          isOpen_univ P.isOpen_region (subset_univ _) _ _ _ (hHp i ab hab).1
      · exact memℒp_bounded (hHp i ab hab).2.2.1 (hHp i ab hab).2.1 (hHp i ab hab).2.2.2
          (P.isCompact_closure.isBounded.subset subset_closure)
    have hup_P : ∀ i, IsChartSobolev P.region k 2 (fun y => up y i) := fun i =>
      isChartSobolev_mul_axis_compact P.isOpen_region P.isCompact_closure
        (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id).neg) (hvp_P i)
    let U0 : Set PlaneCoord := {y | X.liftMap y ∈ (extChartAt X.target.I P.base).source}
    have hU0_open : IsOpen U0 := (isOpen_extChartAt_source (I := X.target.I) P.base).preimage (Norm.continuous_liftMap X)
    let B : PlaneCoord → ((Fin (2 * cp.C.d) → ℝ) →L[ℝ] (Fin P.dim → ℝ)) := fun y =>
      (P.frame : X.target.E →L[ℝ] (Fin P.dim → ℝ)).comp
        ((toC X P.base (X.liftMap y)).comp (esrc cp.C cp.C.T (y 0) : (Fin (2 * cp.C.d) → ℝ) →L[ℝ] X.target.E))
    have hB_sm : ∀ m : ℕ, ContDiffOn ℝ m B U0 := fun m => by
      refine ContDiffOn.of_le ?_ (by exact_mod_cast (le_top : (m : ℕ∞) ≤ ⊤) :
        (m : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))
      intro y hy
      have hpsi := (contDiffOn_Psi cp.C P.base).contDiffAt (hU0_open.mem_nhds hy)
      have hcomp : ContDiffAt ℝ ∞ (fun w =>
          (P.frame : X.target.E →L[ℝ] (Fin P.dim → ℝ)).comp
            ((Psi cp.C P.base w : EuclideanSpace ℝ (Fin (2 * cp.C.d)) →L[ℝ] X.target.E).comp
              ((eu cp.C.d).symm : (Fin (2 * cp.C.d) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (2 * cp.C.d))))) y :=
        contDiffAt_const.clm_comp (hpsi.clm_comp contDiffAt_const)
      refine (hcomp.congr_of_eventuallyEq ?_).contDiffWithinAt
      filter_upwards [hU0_open.mem_nhds hy] with w _
      refine ContinuousLinearMap.ext fun u => ?_
      show P.frame (toC X P.base (X.liftMap w) (efr cp.C (pt (w 0) cp.C.T) ((eu cp.C.d).symm u))) =
        P.frame (toC X P.base (X.liftMap w) (efr cp.C w ((eu cp.C.d).symm u)))
      rw [cp.F_indep w]
    have hsob_B := FloerBridge.sob_clm hU0_open P.isOpen_region
      ⟨P.isCompact_closure, fun y hy => P.inPatch hy⟩ B hB_sm hup_P j
    refine FloerBridge.sob_ae P.isOpen_region hsob_B ?_
    filter_upwards [ae_restrict_mem P.isOpen_region.measurableSet] with y _
    rfl
  have hξ_tail : ∀ b : Bool, IsFloerTail k δ rs.msq.choice.cut (X.tubeExpr b (rs.msq.choice.tube b) ξ) :=
    fun b => constOrbit_tail_from_sol nd rs cp hvp_per hvm_per hHp hHm hup_eq_um b
  have hξ_mem : ξ ∈ rs.msq.choice.sourceCarrier := ⟨hξ_per, hξ_sob, hξ_tail⟩
  obtain ⟨w, hw⟩ := rs.msq.isRealization.surj ξ hξ_mem
  refine ⟨w, ?_⟩
  obtain ⟨ηD, hηD⟩ := rs.mtq.isRealization.exists_rep (rs.Dq w)
  have hηD_mem := rs.mtq.isRealization.rep_mem _ _ hηD
  have hweq_D : FloerWeakEquation cp.Cn .trajectory ξ ηD := hCn w ξ ηD hw hηD
  have hweq_Dinf_D : (Dinf L 0).WeakEquation univ up
      ((2 : ℝ) • fun y => (etgt cp.C cp.C.T (y 0)).symm (ηD y (planeDir 0))) := by
    have h := (weakEq_iff_Dinf_const nd cp hξ_per hηD_mem.1 hηD_mem.2.1 hξ_sob (hηD_mem.2.2 0).1).1 hweq_D
    have hu_eq : (fun y => (esrc cp.C cp.C.T (y 0)).symm (ξ y)) = up := funext fun y => by
      simp [ξ]
    rwa [hu_eq] at h
  have hweq_Dinf_η : (Dinf L 0).WeakEquation univ up g0 :=
    ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.weakEquation_congr
      (Dinf L 0) isOpen_univ hup_weak EventuallyEq.rfl (by rw [Measure.restrict_univ]; exact hg_ae.symm)
  have hae_rhs : ((2 : ℝ) • fun y => (etgt cp.C cp.C.T (y 0)).symm (ηD y (planeDir 0))) =ᵐ[volume] g0 := by
    have h := ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.weakEquation_unique
      (Dinf L 0) isOpen_univ hweq_Dinf_D hweq_Dinf_η
    rwa [Measure.restrict_univ] at h
  have hae_η : ηD =ᵐ[volume] η := by
    filter_upwards [hae_rhs, hηD_mem.2.1, hη_mem.2.1] with y hy hAD hA
    have h0 : ηD y (planeDir 0) = η y (planeDir 0) := by
      have h1 : (2 : ℝ) • (etgt cp.C cp.C.T (y 0)).symm (ηD y (planeDir 0)) =
          (2 : ℝ) • (etgt cp.C cp.C.T (y 0)).symm (η y (planeDir 0)) := hy
      have h2 := smul_right_injective _ (two_ne_zero (α := ℝ)) h1
      exact (etgt cp.C cp.C.T (y 0)).symm.injective h2
    have hrot : planeRot (planeDir 0) = -(planeDir 1) := by
      ext j; fin_cases j <;> simp [planeRot, planeDir, EuclideanSpace.single_apply]
    have h1 : ηD y (planeDir 1) = η y (planeDir 1) := by
      have hn : ηD y (-(planeDir 1)) = η y (-(planeDir 1)) := by
        rw [← hrot, hAD (planeDir 0), hA (planeDir 0), h0]
      simp only [map_neg, neg_inj] at hn
      exact hn
    refine ContinuousLinearMap.ext fun v => ?_
    have hv : v = v 0 • planeDir 0 + v 1 • planeDir 1 := by
      ext j; fin_cases j <;> simp [planeDir, EuclideanSpace.single_apply]
    rw [hv, map_add, map_add, _root_.map_smul, _root_.map_smul, _root_.map_smul, _root_.map_smul, h0, h1]
  have hrel_η : rs.mtq.rel (rs.Dq w) η := rs.mtq.ae_rep (rs.Dq w) ηD η hηD hae_η hη_mem
  exact rs.mtq.isRealization.unique (rs.Dq w) y' η hrel_η hy'

/-- For a nontrivial target, the constant-orbit Floer operator `rs.Dq` is bijective and therefore
has Fredholm index `0`. -/
theorem constOrbit_operatorIndex_eq_zero {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    (hnt : Nontrivial T.E) (nd : NeckGluingData T p q r k δ) (rs : RotationSystem nd) :
    operatorIndex rs.Dq = 0 := by
  obtain ⟨⟨Cn0⟩, hreal⟩ := rs.hDq
  obtain ⟨cp⟩ := constOrbitPack_exists hnt nd Cn0
  have hCn : ∀ w ξ η, rs.msq.rel w ξ → rs.mtq.rel (rs.Dq w) η →
      FloerWeakEquation cp.Cn .trajectory ξ η := fun w ξ η hξ hη =>
    (hreal cp.Cn w ξ hξ η (rs.mtq.isRealization.rep_mem _ _ hη)).1 hη
  have hinj : Function.Injective rs.Dq := constOrbit_inj nd rs cp hCn
  have hdense : Dense (Set.range rs.Dq) := by
    rw [Metric.dense_iff]
    intro y ε hε
    obtain ⟨y', η', hy', ⟨M, hM⟩, hdist⟩ := target_compact_dense nd rs y ε hε
    obtain ⟨w, rfl⟩ := constOrbit_solve_compact nd rs cp hCn hy' hM
    exact ⟨rs.Dq w, by rw [Metric.mem_ball, dist_comm, dist_eq_norm]; exact hdist, ⟨w, rfl⟩⟩
  have hsurj : Function.Surjective rs.Dq := by
    have hcl : Set.range rs.Dq = univ := by
      rw [← rs.fredq.1.closure_eq, hdense.closure_eq]
    intro y
    exact Set.eq_univ_iff_forall.1 hcl y
  have hker : Subsingleton ↥(LinearMap.ker rs.Dq.toLinearMap) := by
    refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ => Subtype.ext ?_⟩
    exact hinj ((LinearMap.mem_ker.1 ha).trans (LinearMap.mem_ker.1 hb).symm)
  have hcoker : Subsingleton (rs.Yq ⧸ LinearMap.range rs.Dq.toLinearMap) := by
    refine ⟨fun a b => ?_⟩
    obtain ⟨y₁, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨y₂, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    rw [Submodule.Quotient.eq]
    obtain ⟨w, hw⟩ := hsurj (y₁ - y₂)
    exact ⟨w, hw⟩
  unfold operatorIndex
  rw [Module.finrank_zero_of_subsingleton, Module.finrank_zero_of_subsingleton]
  rfl

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.IndexAdd
end
