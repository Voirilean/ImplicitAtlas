import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange.LinearizedPertLocal

/-!
Linearized perturbation bound in `W^{k-1,p}`:
1. `exists_factored_lift_eq`: uses `FactoredLift.exists_factored_single_lift` and
   `LiftUniqueness.extendsOn_eventuallyEq` to factor `φ t i = fun z => Ψ_i z (w_i t)` on a
   neighborhood of `0 : M.U`.
2. `exists_linearized_pertComp_bound`: global `W^{k-1,p}(M.H.core ic)` bound on
   `deriv (fun s => pertComp c φ i e l_dir ic j_dim (s • u) y) 0` via partition-of-unity gluing.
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

section LinearizedPert

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  {a : ThickenedMap J β α} {k : ℕ} {p : ℝ}

/-- Factor `φ t i` as `fun z => Ψ_i z (w_i t)` on a neighborhood of `0 : M.U`. -/
theorem exists_factored_lift_eq
    (hatlas : atlas.Holomorphic) (M : Model a k p) (c : Coordinates M)
    {R_φ : Set M.U} (hR_φ : IsOpen R_φ) (h0R_φ : (0 : M.U) ∈ R_φ)
    {φ : M.U → Lifts a} (hext : ExtendsOn c R_φ φ) (i : ι) :
    ∃ (R_i : Set M.U) (U_i : Set (ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Pad.Coord (α i).r))
      (w_i : M.U → ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Pad.Coord (α i).r)
      (Ψ_i : a.domain.curve.C → ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Pad.Coord (α i).r → (α i).C) (C_w : ℝ),
      IsOpen R_i ∧ (0 : M.U) ∈ R_i ∧ R_i ⊆ R_φ ∧
      IsOpen U_i ∧ (0 : ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Pad.Coord (α i).r) ∈ U_i ∧
      w_i 0 = 0 ∧ (∀ t ∈ R_i, w_i t ∈ U_i) ∧ ContDiffOn ℝ (1 : ℕ) w_i R_i ∧
      0 ≤ C_w ∧ (∀ u : M.U, ‖fderiv ℝ w_i 0 u‖ ≤ C_w * M.H.norm (k - 1) p (M.H.source (M.ξ u))) ∧
      (∀ z, Ψ_i z 0 = a.φ i z) ∧
      (∀ t ∈ R_i, φ t i = fun z => Ψ_i z (w_i t)) ∧
      ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Pad.Coord (α i).r))
        𝓘(ℝ, DM.TotalModel g (n + (α i).r)) ∞
        (fun q : a.domain.curve.N × ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Pad.Coord (α i).r =>
          Ψ_i (a.domain.curve.ν q.1) q.2)
        (Set.univ ×ˢ U_i) := by
  classical
  obtain ⟨R₁, hR₁_open, h0R₁, _, hvary⟩ := exists_vary_contMDiffOn_one M c
  have hall : ∀ j : ι, ∃ (R_d : Set M.U) (U_d : Set (ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Pad.Coord (α j).r))
      (w : M.U → ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Pad.Coord (α j).r)
      (Ψ_d : a.domain.curve.C → ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Pad.Coord (α j).r → (α j).C) (C_w : ℝ),
      IsOpen R_d ∧ (0 : M.U) ∈ R_d ∧ R_d ⊆ R₁ ∧ IsOpen U_d ∧ (0 : _) ∈ U_d ∧
      w 0 = 0 ∧ (∀ t ∈ R_d, w t ∈ U_d) ∧ ContDiffOn ℝ (1 : ℕ) w R_d ∧
      0 ≤ C_w ∧ (∀ u : M.U, ‖fderiv ℝ w 0 u‖ ≤ C_w * M.H.norm (k - 1) p (M.H.source (M.ξ u))) ∧
      (∀ z, Ψ_d z 0 = a.φ j z) ∧
      ContinuousOn (fun q : a.domain.curve.C × M.U => Ψ_d q.1 (w q.2)) (Set.univ ×ˢ R_d) ∧
      (∀ t ∈ R_d, movingIdentification (α j) a.domain (vary c t) (fun z => Ψ_d z (w t))) ∧
      ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Pad.Coord (α j).r))
        𝓘(ℝ, DM.TotalModel g (n + (α j).r)) ∞
        (fun q : a.domain.curve.N × ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Pad.Coord (α j).r =>
          Ψ_d (a.domain.curve.ν q.1) q.2)
        (Set.univ ×ˢ U_d) :=
    fun j => exists_factored_single_lift hatlas M c (α j) (a.incident j) (a.φ j) (a.identifies j)
      hR₁_open h0R₁ hvary
  choose R_d U_d w Ψ_d C_w hRd_open h0Rd _ hUd_open h0Ud hw0 hwU hw_sm hCw_nn hw_deriv
    hΨ0 hΨ_cont hΨ_mov hΨ_sm using hall
  let R_all : Set M.U := ⋂ j : ι, R_d j
  have hRall_open : IsOpen R_all := isOpen_iInter_of_finite hRd_open
  have h0Rall : (0 : M.U) ∈ R_all := mem_iInter.2 h0Rd
  let ψ : M.U → Lifts a := fun t j z => Ψ_d j z (w j t)
  have hψ_ext : ExtendsOn c R_all ψ := by
    refine ⟨?_, fun j => ⟨?_, fun t ht => hΨ_mov j t (mem_iInter.1 ht j)⟩⟩
    · funext j z; simp only [ψ, hw0 j, hΨ0 j]
    · exact (hΨ_cont j).mono (prod_mono Subset.rfl (iInter_subset R_d j))
  have hev := LiftUniqueness.extendsOn_eventuallyEq c (hR_φ.mem_nhds h0R_φ)
    (hRall_open.mem_nhds h0Rall) hext hψ_ext
  obtain ⟨R_eq, hReq_sub, hReq_open, h0Req⟩ := _root_.mem_nhds_iff.1 hev
  let R_i : Set M.U := R_eq ∩ R_φ ∩ R_all
  refine ⟨R_i, U_d i, w i, Ψ_d i, C_w i, (hReq_open.inter hR_φ).inter hRall_open,
    ⟨⟨h0Req, h0R_φ⟩, h0Rall⟩, fun t ht => ht.1.2, hUd_open i, h0Ud i, hw0 i,
    fun t ht => hwU i t (mem_iInter.1 ht.2 i),
    (hw_sm i).mono (fun t ht => mem_iInter.1 ht.2 i), hCw_nn i, hw_deriv i, hΨ0 i,
    fun t ht => congrFun (hReq_sub ht.1.1) i, hΨ_sm i⟩

/-- Global `W^{k-1,p}(M.H.core ic)` bound on the linearized perturbation component. -/
theorem exists_linearized_pertComp_bound
    (hatlas : atlas.Holomorphic) (M : Model a k p) (c : Coordinates M)
    {R_φ : Set M.U} (hR_φ : IsOpen R_φ) (h0R_φ : (0 : M.U) ∈ R_φ)
    {φ : M.U → Lifts a} (hext : ExtendsOn c R_φ φ)
    (i : ι) (e : (α i).E) (l_dir : Fin 2) (ic : Fin M.H.count) (j_dim : Fin M.H.dim) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : M.U,
      (∀ y ∈ M.H.core ic,
        DifferentiableAt ℝ (fun s : ℝ => pertComp c φ i e l_dir ic j_dim (s • u) y) 0) ∧
      IsChartSobolev (M.H.core ic) (k - 1) (ENNReal.ofReal p)
        (fun y => deriv (fun s : ℝ => pertComp c φ i e l_dir ic j_dim (s • u) y) 0) ∧
      chartSobolevNorm (M.H.core ic) (k - 1) (ENNReal.ofReal p)
        (fun y => deriv (fun s : ℝ => pertComp c φ i e l_dir ic j_dim (s • u) y) 0) ≤
        C * M.H.norm (k - 1) p (M.H.source (M.ξ u)) := by
  classical
  let hp := Coords.sobolevExponent M
  let hk := pointwise_pred M
  obtain ⟨R_i, U_i, w_i, Ψ_i, C_w, hRi_open, h0Ri, hRi_sub, hUi_open, h0Ui, hw0, _, hw_sm,
    hCw_nn, hw_deriv, hΨ0, hφ_eq, hΨ_sm⟩ := exists_factored_lift_eq hatlas M c hR_φ h0R_φ hext i
  have hloc : ∀ y₀ : closure (M.H.core ic),
      ∃ (W_loc : Set PlaneCoord) (hW : IsOpen W_loc) (δ : ℝ) (C_loc : ℝ)
        (L_loc : M.U → ChartW W_loc hW (k - 1) (ENNReal.ofReal p) hp),
        0 < δ ∧ closedBall y₀.1 (2 * δ) ⊆ W_loc ∧ 0 ≤ C_loc ∧
        (∀ u : M.U, ‖L_loc u‖ ≤ C_loc * M.H.norm (k - 1) p (M.H.source (M.ξ u))) ∧
        (∀ u : M.U, ∀ y ∈ W_loc ∩ M.H.core ic,
          DifferentiableAt ℝ (fun s : ℝ => pertComp c φ i e l_dir ic j_dim (s • u) y) 0 ∧
          rep hk (L_loc u) y = deriv (fun s : ℝ => pertComp c φ i e l_dir ic j_dim (s • u) y) 0) := by
    intro ⟨y₀, hy₀⟩
    by_cases hreg : a.φ i (a.domain.curve.ν ((M.H.coord ic).symm y₀)) ∈ (α i).family.regular
    · obtain ⟨W_loc, hW, C_loc, L_loc, hyW, hC_nn, hL_norm, hL_eq⟩ :=
        exists_local_linearized_pertComp_case2 M c hext i e l_dir ic j_dim hRi_open h0Ri hRi_sub
          hUi_open h0Ui hw0 hw_sm hCw_nn hw_deriv hΨ0 hφ_eq hΨ_sm hy₀ hreg
      obtain ⟨ε, hε, hεW⟩ := Metric.isOpen_iff.1 hW y₀ hyW
      exact ⟨W_loc, hW, ε / 3, C_loc, L_loc, by positivity,
        (closedBall_subset_ball (by linarith)).trans hεW, hC_nn, hL_norm, hL_eq⟩
    · obtain ⟨U_away, hU_open, hU_sub, hU_zero⟩ := (α i).perturbation.away
      have hc₀_away : a.φ i (a.domain.curve.ν ((M.H.coord ic).symm y₀)) ∈ U_away :=
        hU_sub (Or.inl hreg)
      have hcont_pair : ContinuousOn
          (fun q : PlaneCoord × M.U => φ q.2 i (a.domain.curve.ν ((M.H.coord ic).symm q.1)))
          ((M.H.coord ic).target ×ˢ R_φ) := by
        have h1 : ContinuousOn (fun y : PlaneCoord => a.domain.curve.ν ((M.H.coord ic).symm y))
            (M.H.coord ic).target :=
          a.domain.curve.isQuotientMap.continuous.comp_continuousOn (M.H.coord ic).continuousOn_symm
        have h2 : ContinuousOn (fun q : PlaneCoord × M.U => (a.domain.curve.ν ((M.H.coord ic).symm q.1), q.2))
            ((M.H.coord ic).target ×ˢ R_φ) :=
          (h1.comp continuousOn_fst fun _ h => h.1).prod continuousOn_snd
        exact (hext.2 i).1.comp h2 fun _ h => ⟨mem_univ _, h.2⟩
      have hpre_open : IsOpen (((M.H.coord ic).target ×ˢ R_φ) ∩
          (fun q : PlaneCoord × M.U => φ q.2 i (a.domain.curve.ν ((M.H.coord ic).symm q.1))) ⁻¹' U_away) :=
        hcont_pair.isOpen_inter_preimage ((M.H.coord ic).open_target.prod hR_φ) hU_open
      have hmem0 : (y₀, (0 : M.U)) ∈ ((M.H.coord ic).target ×ˢ R_φ) ∩
          (fun q : PlaneCoord × M.U => φ q.2 i (a.domain.curve.ν ((M.H.coord ic).symm q.1))) ⁻¹' U_away :=
        ⟨⟨(M.H.compact ic).2 hy₀, h0R_φ⟩, by simpa [hext.1] using hc₀_away⟩
      rw [isOpen_prod_iff] at hpre_open
      obtain ⟨W_loc, R₀, hW, hR₀, hyW, h0R₀, hWR₀⟩ := hpre_open y₀ 0 hmem0
      obtain ⟨ε, hε, hεW⟩ := Metric.isOpen_iff.1 hW y₀ hyW
      refine ⟨W_loc, hW, ε / 3, 0, fun _ => 0, by positivity,
        (closedBall_subset_ball (by linarith)).trans hεW, le_rfl,
        fun _ => by simp, fun u y hy => ?_⟩
      have hev0 : (fun s : ℝ => pertComp c φ i e l_dir ic j_dim (s • u) y) =ᶠ[𝓝 (0 : ℝ)] fun _ => 0 := by
        have hs0 : ∀ᶠ s : ℝ in 𝓝 (0 : ℝ), s • u ∈ R₀ := by
          obtain ⟨δ₀, hδ₀, hball⟩ := Metric.isOpen_iff.1 hR₀ 0 h0R₀
          filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (show 0 < δ₀ / (‖u‖ + 1) by positivity)] with s hs
          apply hball
          rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs]
          rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hs
          have h1 : |s| * ‖u‖ ≤ |s| * (‖u‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg s)
          have h2 : |s| * (‖u‖ + 1) < δ₀ := (lt_div_iff₀ (by positivity)).1 hs
          linarith
        filter_upwards [hs0] with s hs
        have haway : φ (s • u) i (a.domain.curve.ν ((M.H.coord ic).symm y)) ∈ U_away :=
          (hWR₀ (mk_mem_prod hy.1 hs)).2
        unfold pertComp Cover.target Cover.components
        dsimp only
        have hpf0 : (α i).pulledForm a.domain (vary c (s • u)) (φ (s • u) i) e ((M.H.coord ic).symm y)
            (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord ic).symm y (planeDir l_dir)) = 0 := by
          unfold ThickeningDatum.pulledForm
          dsimp only
          split_ifs with hc
          · have h0 := hU_zero e _ hc.1 haway (vary c (s • u) (a.domain.curve.ν ((M.H.coord ic).symm y)))
            exact congrArg (fun L => L ⟨_, hc.2⟩) h0
          · rfl
        rw [hpf0, map_zero, map_zero, map_zero, Pi.zero_apply]
      have hd0 : HasDerivAt (fun s : ℝ => pertComp c φ i e l_dir ic j_dim (s • u) y) 0 0 :=
        (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev0
      exact ⟨hd0.differentiableAt, (rep_zero hk hy.1).trans hd0.deriv.symm⟩
  choose W_loc hW δ C_loc L_loc hδ hcbW hC_nn hL_norm hL_eq using hloc
  obtain ⟨s, hs⟩ := (M.H.compact ic).1.elim_finite_subcover
    (fun y₀ : closure (M.H.core ic) => ball y₀.1 (δ y₀)) (fun _ => isOpen_ball)
    (fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, mem_ball_self (hδ ⟨y, hy⟩)⟩)
  let N := s.card
  let eqv : Fin N ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let ctr : Fin N → closure (M.H.core ic) := fun idx => (eqv idx).1
  let bump : ∀ idx : Fin N, ContDiffBump (ctr idx).1 := fun idx =>
    ⟨δ (ctr idx), 2 * δ (ctr idx), hδ (ctr idx), by linarith [hδ (ctr idx)]⟩
  let χ : Fin N → PlaneCoord → ℝ := fun idx => telescopeWeight (fun j => bump j) idx
  have hχ_cd : ∀ idx, ContDiff ℝ ∞ (χ idx) := fun idx =>
    telescopeWeight_contDiff (fun j => (bump j).contDiff) idx
  have hχ_cs : ∀ idx, HasCompactSupport (χ idx) := fun idx =>
    telescopeWeight_hasCompactSupport (fun j => (bump j).hasCompactSupport) idx
  have hχ_ts : ∀ idx, tsupport (χ idx) ⊆ W_loc (ctr idx) := fun idx =>
    (tsupport_telescopeWeight_subset _ idx).trans (by rw [(bump idx).tsupport_eq]; exact hcbW (ctr idx))
  have hχ_sum : ∀ y ∈ closure (M.H.core ic), ∑ idx : Fin N, χ idx y = 1 := fun y hy => by
    obtain ⟨y₀, hy₀s, hyb⟩ := mem_iUnion₂.1 (hs hy)
    refine sum_telescopeWeight_eq_one ⟨eqv.symm ⟨y₀, hy₀s⟩, ?_⟩
    have hctr : ctr (eqv.symm ⟨y₀, hy₀s⟩) = y₀ := by simp [ctr]
    exact (bump _).one_of_mem_closedBall (by dsimp only [bump]; rw [hctr]; exact ball_subset_closedBall hyb)
  have hT_ex : ∀ idx : Fin N,
      ∃ T : ChartW (W_loc (ctr idx)) (hW (ctr idx)) (k - 1) (ENNReal.ofReal p) hp →L[ℝ]
            ChartW (M.H.core ic) (M.H.isOpen ic) (k - 1) (ENNReal.ofReal p) hp,
        ∀ u, ((T u).val : PlaneCoord → ℝ) =ᵐ[volume.restrict (M.H.core ic)] fun x => χ idx x * u.val x := by
    intro idx
    obtain ⟨E_idx, hE_idx⟩ := ChartW.exists_extByZeroCLM (hU := isOpen_univ) (k := k - 1) (hp := hp)
      (hW (ctr idx)) (subset_univ _) (hχ_cd idx) (hχ_cs idx) (hχ_ts idx)
    let T := (ChartW.restrictCLM (hU := isOpen_univ) (k := k - 1) (hp := hp)
      (M.H.isOpen ic) (subset_univ _)).comp E_idx
    refine ⟨T, fun u => ?_⟩
    have hu_eq : ChartW.ofFun (hU := hW (ctr idx)) (k := k - 1) (hp := hp)
        (u.val : PlaneCoord → ℝ) u.mem = u := by ext1; exact AEEqFun.ext (AEEqFun.coeFn_mk _ _)
    have h1 : ((E_idx u).val : PlaneCoord → ℝ) =ᵐ[volume.restrict Set.univ] fun x => χ idx x * u.val x := by
      simpa [hu_eq] using hE_idx (u.val : PlaneCoord → ℝ) u.mem
    exact (AEEqFun.coeFn_mk _ _).trans (ae_restrict_of_ae_restrict_of_subset (subset_univ _) h1)
  choose T hT_ae using hT_ex
  let L : M.U → ChartW (M.H.core ic) (M.H.isOpen ic) (k - 1) (ENNReal.ofReal p) hp :=
    fun u => ∑ idx : Fin N, T idx (L_loc (ctr idx) u)
  let C : ℝ := ∑ idx : Fin N, ‖T idx‖ * C_loc (ctr idx)
  refine ⟨C, Finset.sum_nonneg fun idx _ => mul_nonneg (norm_nonneg _) (hC_nn (ctr idx)), fun u => ?_⟩
  let g_u : PlaneCoord → ℝ := fun y => deriv (fun s : ℝ => pertComp c φ i e l_dir ic j_dim (s • u) y) 0
  have hg_diff : ∀ y ∈ M.H.core ic,
      DifferentiableAt ℝ (fun s : ℝ => pertComp c φ i e l_dir ic j_dim (s • u) y) 0 := by
    intro y hy
    obtain ⟨y₀, hy₀s, hyb⟩ := mem_iUnion₂.1 (hs (subset_closure hy))
    have hyW : y ∈ W_loc y₀ := hcbW y₀ (closedBall_subset_closedBall (by linarith [hδ y₀]) (ball_subset_closedBall hyb))
    exact (hL_eq y₀ u y ⟨hyW, hy⟩).1
  have hg_cont : ContinuousOn g_u (M.H.core ic) := by
    intro y hy
    obtain ⟨y₀, hy₀s, hyb⟩ := mem_iUnion₂.1 (hs (subset_closure hy))
    have hyW : y ∈ W_loc y₀ := hcbW y₀ (closedBall_subset_closedBall (by linarith [hδ y₀]) (ball_subset_closedBall hyb))
    have hc : ContinuousAt (rep hk (L_loc y₀ u)) y :=
      ((rep_continuousOn hk (L_loc y₀ u)).continuousWithinAt hyW).continuousAt ((hW y₀).mem_nhds hyW)
    have hev : rep hk (L_loc y₀ u) =ᶠ[𝓝 y] g_u :=
      Filter.eventually_of_mem (((hW y₀).inter (M.H.isOpen ic)).mem_nhds ⟨hyW, hy⟩) fun y' hy' =>
        (hL_eq y₀ u y' hy').2
    exact (hc.congr hev).continuousWithinAt
  have hrep_L : ∀ y ∈ M.H.core ic, rep hk (L u) y = g_u y := by
    intro y hy
    have hterm : ∀ idx : Fin N, rep hk (T idx (L_loc (ctr idx) u)) y = χ idx y * g_u y := by
      intro idx
      have hae_rep := (rep_ae hk (L_loc (ctr idx) u)).symm
      have hae_WV : ((L_loc (ctr idx) u).val : PlaneCoord → ℝ) =ᵐ[volume.restrict (W_loc (ctr idx) ∩ M.H.core ic)] g_u := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left hae_rep,
          ae_restrict_mem ((hW (ctr idx)).inter (M.H.isOpen ic)).measurableSet] with x hx hxm
        exact hx.trans (hL_eq (ctr idx) u x hxm).2
      have hae_mul : (fun x => χ idx x * (L_loc (ctr idx) u).val x) =ᵐ[volume.restrict (M.H.core ic)]
          fun x => χ idx x * g_u x := by
        have h1 : ∀ᵐ x ∂volume.restrict (M.H.core ic), x ∈ W_loc (ctr idx) → (L_loc (ctr idx) u).val x = g_u x := by
          rw [ae_restrict_iff' (M.H.isOpen ic).measurableSet]
          filter_upwards [(ae_restrict_iff' ((hW (ctr idx)).inter (M.H.isOpen ic)).measurableSet).1 hae_WV] with x hx hxV hxW
          exact hx ⟨hxW, hxV⟩
        filter_upwards [h1] with x hx
        by_cases hxW : x ∈ W_loc (ctr idx)
        · rw [hx hxW]
        · have hχ0 : χ idx x = 0 := by
            by_contra hne; exact hxW (hχ_ts idx (subset_tsupport (χ idx) (Function.mem_support.2 hne)))
          simp [hχ0]
      exact rep_eqOn hk _ ((hχ_cd idx).continuous.continuousOn.mul hg_cont)
        ((hT_ae idx _).trans hae_mul).symm hy
    rw [rep_sum hk Finset.univ _ hy]; simp_rw [hterm]
    rw [← Finset.sum_mul, hχ_sum y (subset_closure hy), one_mul]
  have hae_g : rep hk (L u) =ᵐ[volume.restrict (M.H.core ic)] g_u := by
    filter_upwards [ae_restrict_mem (M.H.isOpen ic).measurableSet] with y hy; exact hrep_L y hy
  have hcongr := (XP.TerminalAnalysis.RecoveredFredholm.LocalChart.localChartAnalysis.2.2.2.1
    (M.H.core ic) (M.H.isOpen ic) (k - 1) (ENNReal.ofReal p) hp).2.1 _ _ hae_g (rep_isChartSobolev hk (L u))
  refine ⟨hg_diff, hcongr.1, ?_⟩
  rw [← hcongr.2.2, chartSobolevNorm_rep hk (L u)]
  calc ‖L u‖
      ≤ ∑ idx : Fin N, ‖T idx (L_loc (ctr idx) u)‖ := norm_sum_le _ _
    _ ≤ ∑ idx : Fin N, ‖T idx‖ * ‖L_loc (ctr idx) u‖ := Finset.sum_le_sum fun idx _ => (T idx).le_opNorm _
    _ ≤ ∑ idx : Fin N, ‖T idx‖ * (C_loc (ctr idx) * M.H.norm (k - 1) p (M.H.source (M.ξ u))) :=
        Finset.sum_le_sum fun idx _ => mul_le_mul_of_nonneg_left (hL_norm (ctr idx) u) (norm_nonneg _)
    _ = C * M.H.norm (k - 1) p (M.H.source (M.ξ u)) := by
        simp only [C, Finset.sum_mul, mul_assoc]

end LinearizedPert

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange
