import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange.LinearizedPertLocalAux

/-!
Local `W^{k-1,p}` linearization bound around a regular point `y₀ ∈ closure (M.H.core ic)`
via finite-dimensional differentiation of the local model `Φ` from `LinearizedPertLocalAux`.
-/

noncomputable section

set_option maxHeartbeats 1200000

open scoped Manifold ContDiff ENNReal Topology BigOperators
open MeasureTheory Set Filter Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Impl.Full.GW.ChartEquivariance
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Pert
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Pert.LocalNem
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Pert.Partition
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Pert.VertProj
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Pert.LocalPert

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange

section LinearizedPertLocal

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  {a : ThickenedMap J β α} {k : ℕ} {p : ℝ}

/-- Local `W^{k-1,p}` linearization bound around a regular point `y₀ ∈ closure (M.H.core ic)`. -/
lemma exists_local_linearized_pertComp_case2
    (M : Model a k p) (c : Coordinates M)
    {R_φ : Set M.U} {φ : M.U → Lifts a} (hext : ExtendsOn c R_φ φ)
    (i : ι) (e : (α i).E) (l_dir : Fin 2) (ic : Fin M.H.count) (j_dim : Fin M.H.dim)
    {R_i : Set M.U} {U_i : Set (ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Pad.Coord (α i).r)}
    {w_i : M.U → ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Pad.Coord (α i).r}
    {Ψ_i : a.domain.curve.C → ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Pad.Coord (α i).r → (α i).C} {C_w : ℝ}
    (hRi_open : IsOpen R_i) (h0Ri : (0 : M.U) ∈ R_i) (hRi_sub : R_i ⊆ R_φ)
    (hUi_open : IsOpen U_i) (h0Ui : (0 : ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Pad.Coord (α i).r) ∈ U_i)
    (hw0 : w_i 0 = 0) (hw_sm : ContDiffOn ℝ (1 : ℕ) w_i R_i)
    (hCw_nn : 0 ≤ C_w)
    (hw_deriv : ∀ u : M.U, ‖fderiv ℝ w_i 0 u‖ ≤ C_w * M.H.norm (k - 1) p (M.H.source (M.ξ u)))
    (hΨ0 : ∀ z, Ψ_i z 0 = a.φ i z) (hφ_eq : ∀ t ∈ R_i, φ t i = fun z => Ψ_i z (w_i t))
    (hΨ_sm : ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Pad.Coord (α i).r))
      𝓘(ℝ, DM.TotalModel g (n + (α i).r)) ∞
      (fun q : a.domain.curve.N × ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Pad.Coord (α i).r =>
        Ψ_i (a.domain.curve.ν q.1) q.2)
      (Set.univ ×ˢ U_i))
    {y₀ : PlaneCoord} (hy₀ : y₀ ∈ closure (M.H.core ic))
    (hreg : a.φ i (a.domain.curve.ν ((M.H.coord ic).symm y₀)) ∈ (α i).family.regular) :
    let hp := Coords.sobolevExponent M
    let hk := pointwise_pred M
    ∃ (W_loc : Set PlaneCoord) (hW : IsOpen W_loc) (C_loc : ℝ)
      (L_loc : M.U → ChartW W_loc hW (k - 1) (ENNReal.ofReal p) hp),
      y₀ ∈ W_loc ∧ 0 ≤ C_loc ∧
      (∀ u : M.U, ‖L_loc u‖ ≤ C_loc * M.H.norm (k - 1) p (M.H.source (M.ξ u))) ∧
      (∀ u : M.U, ∀ y ∈ W_loc ∩ M.H.core ic,
        DifferentiableAt ℝ (fun s : ℝ => pertComp c φ i e l_dir ic j_dim (s • u) y) 0 ∧
        rep hk (L_loc u) y = deriv (fun s : ℝ => pertComp c φ i e l_dir ic j_dim (s • u) y) 0) := by
  classical
  let hp := Coords.sobolevExponent M
  let hk := pointwise_pred M
  let WCoord := ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Pad.Coord (α i).r
  let Arg := PlaneCoord × (Fin M.H.dim → ℝ) × WCoord
  obtain ⟨ic', r, W_ξ, W_w, Φ, hr, hWξ_open, h0Wξ, hWw_open, h0Ww,
    hΦ_cd, hWy_ech, hWy_maps, hech_sm, hech_symm_sm, hΦ_eq⟩ :=
    exists_local_pertComp_model M c hext i e l_dir ic j_dim hRi_open h0Ri hRi_sub
      hUi_open h0Ui hw0 hw_sm hΨ0 hφ_eq hΨ_sm hy₀ hreg
  let e_ch : PartialHomeomorph PlaneCoord PlaneCoord := (M.H.coord ic).symm.trans (M.H.coord ic')
  let W_y : Set PlaneCoord := ball y₀ r
  let V_y' : Set PlaneCoord := ball y₀ (r / 2)
  let V_y : Set PlaneCoord := ball y₀ (r / 4)
  have hWy_open : IsOpen W_y := isOpen_ball
  have hVy'_open : IsOpen V_y' := isOpen_ball
  have hVy_open : IsOpen V_y := isOpen_ball
  have hVy'_rc : IsChartRelCompact V_y' W_y :=
    ⟨(isCompact_closedBall y₀ (r / 2)).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall,
      closure_ball_subset_closedBall.trans (closedBall_subset_ball (half_lt_self hr))⟩
  have hVy_rc : IsChartRelCompact V_y V_y' :=
    ⟨(isCompact_closedBall y₀ (r / 4)).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall,
      closure_ball_subset_closedBall.trans (closedBall_subset_ball (by linarith))⟩
  let A : Fin M.H.dim → PlaneCoord → ℝ := fun j' y =>
    fderiv ℝ Φ (y, 0, 0) (0, Pi.single j' 1, 0)
  let B_re : Fin (α i).r → PlaneCoord → ℝ := fun b y =>
    fderiv ℝ Φ (y, 0, 0) (0, 0, Pi.single b (1 : ℂ))
  let B_im : Fin (α i).r → PlaneCoord → ℝ := fun b y =>
    fderiv ℝ Φ (y, 0, 0) (0, 0, Pi.single b Complex.I)
  have hfd_cd : ContDiffOn ℝ ((k : ℕ) : WithTop ℕ∞) (fun y : PlaneCoord => fderiv ℝ Φ (y, 0, 0)) W_y := by
    have h1 : ContDiffOn ℝ ((k : ℕ) : WithTop ℕ∞) (fderiv ℝ Φ) (W_y ×ˢ (W_ξ ×ˢ W_w)) :=
      hΦ_cd.fderiv_of_isOpen (hWy_open.prod (hWξ_open.prod hWw_open))
        (by norm_cast : ((k : ℕ) : WithTop ℕ∞) + 1 ≤ ((k + 1 : ℕ) : WithTop ℕ∞))
    exact h1.comp (contDiffOn_id.prod (contDiffOn_const.prod contDiffOn_const))
      (fun y hy => ⟨hy, h0Wξ, h0Ww⟩)
  have hA_cd : ∀ j', ContDiffOn ℝ ((k - 1 : ℕ) : WithTop ℕ∞) (A j') W_y := fun j' =>
    ((hfd_cd.clm_apply contDiffOn_const).of_le (by exact_mod_cast Nat.sub_le k 1))
  have hBre_cd : ∀ b, ContDiffOn ℝ ((k - 1 : ℕ) : WithTop ℕ∞) (B_re b) W_y := fun b =>
    ((hfd_cd.clm_apply contDiffOn_const).of_le (by exact_mod_cast Nat.sub_le k 1))
  have hBim_cd : ∀ b, ContDiffOn ℝ ((k - 1 : ℕ) : WithTop ℕ∞) (B_im b) W_y := fun b =>
    ((hfd_cd.clm_apply contDiffOn_const).of_le (by exact_mod_cast Nat.sub_le k 1))
  let A_W : Fin M.H.dim → ChartW V_y' hVy'_open (k - 1) (ENNReal.ofReal p) hp := fun j' =>
    ChartW.ofFun (hU := hVy'_open) (hp := hp) (A j')
      ⟨_, ChartW.hasChartWeakJet_of_contDiffOn hVy'_open hWy_open hVy'_rc (hA_cd j')⟩
  let B_re_W : Fin (α i).r → ChartW V_y hVy_open (k - 1) (ENNReal.ofReal p) hp := fun b =>
    ChartW.ofFun (hU := hVy_open) (hp := hp) (B_re b)
      ⟨_, ChartW.hasChartWeakJet_of_contDiffOn hVy_open hWy_open
        ⟨hVy_rc.1, hVy_rc.2.trans (subset_closure.trans hVy'_rc.2)⟩ (hBre_cd b)⟩
  let B_im_W : Fin (α i).r → ChartW V_y hVy_open (k - 1) (ENNReal.ofReal p) hp := fun b =>
    ChartW.ofFun (hU := hVy_open) (hp := hp) (B_im b)
      ⟨_, ChartW.hasChartWeakJet_of_contDiffOn hVy_open hWy_open
        ⟨hVy_rc.1, hVy_rc.2.trans (subset_closure.trans hVy'_rc.2)⟩ (hBim_cd b)⟩
  obtain ⟨V', hV'_open, hV'_rc, hcl_V', T_pb, hT_pb⟩ :=
    ChartW.exists_pullbackCLM (k := k - 1) (p := ENNReal.ofReal p) (hp := hp)
      hWy_open (M.H.isOpen ic') hVy'_open hVy'_rc e_ch
      (fun r' => (hech_sm.of_le (by exact_mod_cast (le_top : (r' : ℕ∞) ≤ ⊤))).mono hWy_ech)
      hWy_maps (hasSmoothChartInverse_of_partialHomeomorph e_ch hWy_open hWy_ech hech_symm_sm)
  let ξ_pb : Fin M.H.dim → M.U →L[ℝ] ChartW V_y' hVy'_open (k - 1) (ENNReal.ofReal p) hp := fun j' =>
    (T_pb.comp (ChartW.restrictCLM (hU := M.H.isOpen ic') (hp := hp) hV'_open
      (subset_closure.trans hV'_rc.2))).comp (sourceCompCLM M ic' j')
  obtain ⟨mulB, hmulB⟩ := exists_mulCLM (hU := hVy'_open) (k := k - 1) (p := ENNReal.ofReal p)
    (hp := hp) hk hVy_open hVy_rc
  let L_loc : M.U → ChartW V_y hVy_open (k - 1) (ENNReal.ofReal p) hp := fun u =>
    (∑ j' : Fin M.H.dim, mulB (A_W j') (ξ_pb j' u)) +
    ∑ b : Fin (α i).r,
      ((fderiv ℝ w_i 0 u b).re • B_re_W b + (fderiv ℝ w_i 0 u b).im • B_im_W b)
  let C_loc : ℝ := (∑ j' : Fin M.H.dim, ‖mulB (A_W j')‖ * ‖T_pb‖) +
    ∑ b : Fin (α i).r, C_w * (‖B_re_W b‖ + ‖B_im_W b‖)
  have hnn_norm : ∀ (i' : Fin M.H.count) (F : PlaneCoord → ℝ),
      0 ≤ chartSobolevNorm (M.H.core i') (k - 1) (ENNReal.ofReal p) F := fun _ _ => by
    unfold chartSobolevNorm; exact ENNReal.toReal_nonneg
  have hsrc_le : ∀ (u : M.U) (j' : Fin M.H.dim),
      ‖sourceCompCLM M ic' j' u‖ ≤ M.H.norm (k - 1) p (M.H.source (M.ξ u)) := by
    intro u j'
    have h1 : ‖sourceCompCLM M ic' j' u‖ =
        chartSobolevNorm (M.H.core ic') (k - 1) (ENNReal.ofReal p) (M.H.source (M.ξ u) ic' j') := by
      simp [sourceCompCLM, ChartW.norm_ofFun]
    rw [h1]; unfold Cover.norm
    exact (Finset.single_le_sum (fun _ _ => hnn_norm ic' _) (Finset.mem_univ j')).trans
      (Finset.single_le_sum (fun i' _ => Finset.sum_nonneg fun _ _ => hnn_norm i' _)
        (Finset.mem_univ ic'))
  refine ⟨V_y, hVy_open, C_loc, L_loc, mem_ball_self (by positivity),
    add_nonneg (Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (Finset.sum_nonneg fun _ _ => mul_nonneg hCw_nn (add_nonneg (norm_nonneg _) (norm_nonneg _))),
    fun u => ?_, fun u y hy => ?_⟩
  · have h1 : ‖∑ j' : Fin M.H.dim, mulB (A_W j') (ξ_pb j' u)‖ ≤
        (∑ j' : Fin M.H.dim, ‖mulB (A_W j')‖ * ‖T_pb‖) * M.H.norm (k - 1) p (M.H.source (M.ξ u)) := by
      rw [Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j' _ => ?_)
      calc ‖mulB (A_W j') (ξ_pb j' u)‖
          ≤ ‖mulB (A_W j')‖ * ‖ξ_pb j' u‖ := (mulB (A_W j')).le_opNorm _
        _ ≤ ‖mulB (A_W j')‖ * (‖T_pb‖ * ‖ChartW.restrictCLM (hU := M.H.isOpen ic') (hp := hp)
            hV'_open (subset_closure.trans hV'_rc.2) (sourceCompCLM M ic' j' u)‖) :=
            mul_le_mul_of_nonneg_left (T_pb.le_opNorm _) (norm_nonneg _)
        _ ≤ ‖mulB (A_W j')‖ * (‖T_pb‖ * ‖sourceCompCLM M ic' j' u‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (norm_restrictCLM_le hV'_open (subset_closure.trans hV'_rc.2) _) (norm_nonneg _)) (norm_nonneg _)
        _ ≤ ‖mulB (A_W j')‖ * (‖T_pb‖ * M.H.norm (k - 1) p (M.H.source (M.ξ u))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hsrc_le u j') (norm_nonneg _)) (norm_nonneg _)
        _ = ‖mulB (A_W j')‖ * ‖T_pb‖ * M.H.norm (k - 1) p (M.H.source (M.ξ u)) := by ring
    have h2 : ‖∑ b : Fin (α i).r,
        ((fderiv ℝ w_i 0 u b).re • B_re_W b + (fderiv ℝ w_i 0 u b).im • B_im_W b)‖ ≤
        (∑ b : Fin (α i).r, C_w * (‖B_re_W b‖ + ‖B_im_W b‖)) * M.H.norm (k - 1) p (M.H.source (M.ξ u)) := by
      rw [Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
      have hb : ‖fderiv ℝ w_i 0 u b‖ ≤ C_w * M.H.norm (k - 1) p (M.H.source (M.ξ u)) :=
        (norm_le_pi_norm (fderiv ℝ w_i 0 u) b).trans (hw_deriv u)
      have hre : ‖(fderiv ℝ w_i 0 u b).re‖ ≤ C_w * M.H.norm (k - 1) p (M.H.source (M.ξ u)) := by
        calc ‖(fderiv ℝ w_i 0 u b).re‖ = |(fderiv ℝ w_i 0 u b).re| := Real.norm_eq_abs _
          _ ≤ ‖fderiv ℝ w_i 0 u b‖ := by rw [Complex.norm_eq_abs]; exact Complex.abs_re_le_abs _
          _ ≤ _ := hb
      have him : ‖(fderiv ℝ w_i 0 u b).im‖ ≤ C_w * M.H.norm (k - 1) p (M.H.source (M.ξ u)) := by
        calc ‖(fderiv ℝ w_i 0 u b).im‖ = |(fderiv ℝ w_i 0 u b).im| := Real.norm_eq_abs _
          _ ≤ ‖fderiv ℝ w_i 0 u b‖ := by rw [Complex.norm_eq_abs]; exact Complex.abs_im_le_abs _
          _ ≤ _ := hb
      calc ‖(fderiv ℝ w_i 0 u b).re • B_re_W b + (fderiv ℝ w_i 0 u b).im • B_im_W b‖
          ≤ ‖(fderiv ℝ w_i 0 u b).re • B_re_W b‖ + ‖(fderiv ℝ w_i 0 u b).im • B_im_W b‖ :=
            norm_add_le _ _
        _ = ‖(fderiv ℝ w_i 0 u b).re‖ * ‖B_re_W b‖ + ‖(fderiv ℝ w_i 0 u b).im‖ * ‖B_im_W b‖ := by
            rw [norm_smul, norm_smul]
        _ ≤ (C_w * M.H.norm (k - 1) p (M.H.source (M.ξ u))) * ‖B_re_W b‖ +
            (C_w * M.H.norm (k - 1) p (M.H.source (M.ξ u))) * ‖B_im_W b‖ :=
            add_le_add (mul_le_mul_of_nonneg_right hre (norm_nonneg _))
              (mul_le_mul_of_nonneg_right him (norm_nonneg _))
        _ = C_w * (‖B_re_W b‖ + ‖B_im_W b‖) * M.H.norm (k - 1) p (M.H.source (M.ξ u)) := by ring
    calc ‖L_loc u‖
        ≤ ‖∑ j' : Fin M.H.dim, mulB (A_W j') (ξ_pb j' u)‖ +
          ‖∑ b : Fin (α i).r,
            ((fderiv ℝ w_i 0 u b).re • B_re_W b + (fderiv ℝ w_i 0 u b).im • B_im_W b)‖ := norm_add_le _ _
      _ ≤ _ := by dsimp only [C_loc]; linarith
  · have hy_Vy' : y ∈ V_y' := (subset_closure.trans hVy_rc.2) hy.1
    have hy_Wy : y ∈ W_y := (subset_closure.trans hVy'_rc.2) hy_Vy'
    let ξ_u : Fin M.H.dim → ℝ := fun j' => M.H.source (M.ξ u) ic' j' (e_ch y)
    let γ : ℝ → Arg := fun s => (y, s • ξ_u, w_i (s • u))
    have hγ_deriv : HasDerivAt γ (0, ξ_u, fderiv ℝ w_i 0 u) 0 := by
      have hw_d : HasDerivAt (fun s : ℝ => w_i (s • u)) (fderiv ℝ w_i 0 u) 0 := by
        have hdw : HasFDerivAt w_i (fderiv ℝ w_i 0) ((0 : ℝ) • u) := by
          rw [zero_smul]
          exact ((hw_sm.contDiffAt (hRi_open.mem_nhds h0Ri)).differentiableAt le_rfl).hasFDerivAt
        exact hdw.comp_hasDerivAt (0 : ℝ) (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const u)
      have hξ_d : HasDerivAt (fun s : ℝ => s • ξ_u) ξ_u 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const ξ_u
      exact (hasDerivAt_const (0 : ℝ) y).prod (hξ_d.prod hw_d)
    have hΦ_diff : HasFDerivAt Φ (fderiv ℝ Φ (y, 0, 0)) (γ 0) := by
      have hγ0 : γ 0 = (y, 0, 0) := by dsimp only [γ]; rw [zero_smul, zero_smul, hw0]
      rw [hγ0]
      have hΦ_at_y : ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) Φ (y, 0, 0) :=
        hΦ_cd.contDiffAt ((hWy_open.prod (hWξ_open.prod hWw_open)).mem_nhds ⟨hy_Wy, h0Wξ, h0Ww⟩)
      exact (hΦ_at_y.differentiableAt (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))).hasFDerivAt
    have hd_pert : HasDerivAt (fun s : ℝ => pertComp c φ i e l_dir ic j_dim (s • u) y)
        (fderiv ℝ Φ (y, 0, 0) (0, ξ_u, fderiv ℝ w_i 0 u)) 0 :=
      (hΦ_diff.comp_hasDerivAt 0 hγ_deriv).congr_of_eventuallyEq (hΦ_eq u y ⟨hy_Wy, hy.2⟩).symm
    refine ⟨hd_pert.differentiableAt, ?_⟩
    rw [hd_pert.deriv]
    have hξ_rep : ∀ j', rep hk (ξ_pb j' u) y = ξ_u j' := fun j' => by
      have hae1 := hT_pb (rep hk (ChartW.restrictCLM (hU := M.H.isOpen ic') (hp := hp)
        hV'_open (subset_closure.trans hV'_rc.2) (sourceCompCLM M ic' j' u))) (rep_isChartSobolev hk _)
      have hof : ChartW.ofFun (hU := hV'_open) (hp := hp) (rep hk (ChartW.restrictCLM
          (hU := M.H.isOpen ic') (hp := hp) hV'_open (subset_closure.trans hV'_rc.2)
          (sourceCompCLM M ic' j' u))) (rep_isChartSobolev hk _) =
          ChartW.restrictCLM (hU := M.H.isOpen ic') (hp := hp) hV'_open
            (subset_closure.trans hV'_rc.2) (sourceCompCLM M ic' j' u) :=
        ext_rep hk fun y' hy' => rep_ofFun hk (rep_continuousOn hk _) (rep_isChartSobolev hk _) hy'
      rw [hof] at hae1
      have hcont : ContinuousOn (fun y' => M.H.source (M.ξ u) ic' j' (e_ch y')) V_y' :=
        ((M.source (M.ξ u)).1 ⟨u, rfl⟩ ic' j').2.comp
          (hech_sm.continuousOn.mono ((subset_closure.trans hVy'_rc.2).trans hWy_ech))
          (fun y' hy' => hWy_maps ((subset_closure.trans hVy'_rc.2) hy'))
      have hae2 : ((ξ_pb j' u).val : PlaneCoord → ℝ) =ᵐ[volume.restrict V_y']
          fun y' => M.H.source (M.ξ u) ic' j' (e_ch y') := by
        filter_upwards [hae1, ae_restrict_mem hVy'_open.measurableSet] with y' hy' hmem
        change (T_pb (ChartW.restrictCLM (hU := M.H.isOpen ic') (hp := hp) hV'_open
          (subset_closure.trans hV'_rc.2) (sourceCompCLM M ic' j' u))).val y' = _
        rw [hy', rep_restrictCLM hk hV'_open (subset_closure.trans hV'_rc.2) _ (hcl_V' (subset_closure hmem)),
          rep_sourceCompCLM M ic' j' u (hWy_maps ((subset_closure.trans hVy'_rc.2) hmem))]
      exact rep_eqOn hk (ξ_pb j' u) hcont hae2.symm hy_Vy'
    have hA_rep : ∀ j', rep hk (A_W j') y = A j' y := fun j' =>
      rep_ofFun hk ((hA_cd j').continuousOn.mono (subset_closure.trans hVy'_rc.2)) _ hy_Vy'
    have hBre_rep : ∀ b, rep hk (B_re_W b) y = B_re b y := fun b =>
      rep_ofFun hk ((hBre_cd b).continuousOn.mono ((subset_closure.trans hVy_rc.2).trans
        (subset_closure.trans hVy'_rc.2))) _ hy.1
    have hBim_rep : ∀ b, rep hk (B_im_W b) y = B_im b y := fun b =>
      rep_ofFun hk ((hBim_cd b).continuousOn.mono ((subset_closure.trans hVy_rc.2).trans
        (subset_closure.trans hVy'_rc.2))) _ hy.1
    rw [rep_add hk _ _ hy.1, rep_sum hk _ _ hy.1, rep_sum hk _ _ hy.1]
    simp_rw [hmulB _ _ y hy.1, hA_rep, hξ_rep, rep_add hk _ _ hy.1, rep_smul hk _ _ hy.1,
      hBre_rep, hBim_rep]
    have hdec : ((0 : PlaneCoord), ξ_u, fderiv ℝ w_i 0 u) =
        (∑ j' : Fin M.H.dim, ξ_u j' • (((0 : PlaneCoord), (Pi.single j' (1 : ℝ) : Fin M.H.dim → ℝ), (0 : WCoord)) : Arg)) +
        ∑ b : Fin (α i).r,
          ((fderiv ℝ w_i 0 u b).re • (((0 : PlaneCoord), (0 : Fin M.H.dim → ℝ), (Pi.single b (1 : ℂ) : WCoord)) : Arg) +
           (fderiv ℝ w_i 0 u b).im • (((0 : PlaneCoord), (0 : Fin M.H.dim → ℝ), (Pi.single b Complex.I : WCoord)) : Arg)) := by
      apply Prod.ext
      · simp [Prod.fst_sum]
      · apply Prod.ext
        · funext j'; simp [Prod.snd_sum, Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
        · funext b
          have hsm : ∀ (r : ℝ) (v : Fin (α i).r → ℂ), (r • v) b = r • v b := fun _ _ => rfl
          simp [Prod.snd_sum, Finset.sum_apply, Pi.add_apply, Finset.sum_add_distrib,
            hsm, Pi.single_apply, smul_ite, Complex.real_smul, Complex.re_add_im]
    conv_rhs => rw [hdec, map_add, map_sum, map_sum]
    simp only [map_add, _root_.map_smul, smul_eq_mul, A, B_re, B_im, mul_comm]

end LinearizedPertLocal

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange
