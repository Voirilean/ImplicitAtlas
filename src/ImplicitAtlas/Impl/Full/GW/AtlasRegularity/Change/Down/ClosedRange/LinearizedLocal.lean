import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange.LinearizedLocalAux

/-!
Pointwise holomorphic-chart elliptic estimate around any `y₀ ∈ M.H.core ic`.
-/

noncomputable section

set_option maxHeartbeats 800000

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal Manifold ContDiff BigOperators
open ImplicitAtlas.Full ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Dbar
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Pert.HoloJet
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Pert.LocalPert
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.SemiFredholm
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Regularity

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange

section LinearizedLocal

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  {a : ThickenedMap J β α} {k : ℕ} {p : ℝ}

/-- Pointwise holomorphic-chart elliptic `W^{k,p}` estimate around `y₀ ∈ M.H.core ic`. -/
theorem holo_chart_local_estimate
    (hatlas : atlas.Holomorphic) (M : Model a k p) (f : Chart M) (ic : Fin M.H.count)
    {y₀ : PlaneCoord} (hy₀_core : y₀ ∈ M.H.core ic) :
    ∃ (Ω B V_x : Set PlaneCoord) (Ψ Φ : PlaneCoord → PlaneCoord) (C_loc : ℝ),
      IsOpen Ω ∧ IsOpen B ∧ y₀ ∈ B ∧ IsChartRelCompact B Ω ∧
      IsOpen V_x ∧ 0 < C_loc ∧
      (∀ r : ℕ, ContDiffOn ℝ r Ψ Ω) ∧ HasSmoothChartInverse Ω Ψ ∧ MapsTo Ψ Ω V_x ∧
      (∀ u : M.U, IsChartSobolevVec V_x k (ENNReal.ofReal p)
        (fun x j => M.H.source (M.ξ u) ic j (Φ x))) ∧
      (∀ (u : M.U) (j : Fin M.H.dim),
        (fun y => M.H.source (M.ξ u) ic j y) =ᵐ[volume.restrict B]
          (fun y => (1 : Matrix (Fin M.H.dim) (Fin M.H.dim) ℝ).mulVec
            (fun j' => M.H.source (M.ξ u) ic j' (Φ (Ψ y))) j)) ∧
      (∀ u : M.U,
        chartSobolevNormVec V_x k (ENNReal.ofReal p) (fun x j => M.H.source (M.ξ u) ic j (Φ x)) ≤
          C_loc * (M.H.norm (k - 1) p (M.H.source (M.ξ u)) + ‖fderiv ℝ f.F f.center (u, 0)‖)) := by
  classical
  letI : IsManifold 𝓘(ℝ, V) ∞ X := J.ac.manifold
  letI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  let H := M.H
  set p' : ℝ≥0∞ := ENNReal.ofReal p
  have hp1 : 1 < p := M.order.1
  have hp : IsSobolevExponent p' := Coords.sobolevExponent M
  have hk : 1 ≤ k := by
    have h2 : 2 < ((k : ℝ) - 1) * p := by simpa using M.order.2
    have hpos : (0 : ℝ) < (k : ℝ) - 1 := by nlinarith
    have h1k : (1 : ℝ) < k := by linarith
    exact_mod_cast h1k.le
  have hpert_all : ∀ (i : ι) (l : Fin 2) (j : Fin H.dim),
      ∃ C_p : ℝ, 0 ≤ C_p ∧ ∀ u : M.U,
        (∀ y ∈ H.core ic, DifferentiableAt ℝ
          (fun s : ℝ => pertComp f.toCoordinates f.φ i (a.param i) l ic j (s • u) y) 0) ∧
        IsChartSobolev (H.core ic) (k - 1) p'
          (fun y => deriv (fun s : ℝ =>
            pertComp f.toCoordinates f.φ i (a.param i) l ic j (s • u) y) 0) ∧
        chartSobolevNorm (H.core ic) (k - 1) p'
          (fun y => deriv (fun s : ℝ =>
            pertComp f.toCoordinates f.φ i (a.param i) l ic j (s • u) y) 0) ≤
          C_p * H.norm (k - 1) p (H.source (M.ξ u)) := fun i l j =>
    exists_linearized_pertComp_bound hatlas M f.toCoordinates f.isOpen f.zero_mem
      f.extendsMap i (a.param i) l ic j
  choose C_pert hCp_nn hpert using hpert_all
  have hy₀_tgt : y₀ ∈ (H.coord ic).target := (H.compact ic).2 (subset_closure hy₀_core)
  set z₀ : a.domain.curve.N := (H.coord ic).symm y₀
  have hz₀_src : z₀ ∈ (H.coord ic).source := (H.coord ic).map_target hy₀_tgt
  let Φ : PlaneCoord → PlaneCoord := fun x => H.coord ic ((chartAt ℂ z₀).symm (complexOfPlane x))
  let Ψ : PlaneCoord → PlaneCoord := fun y => planeOfComplex ((chartAt ℂ z₀) ((H.coord ic).symm y))
  let x₀ : PlaneCoord := planeOfComplex ((chartAt ℂ z₀) z₀)
  let U₀ : Set PlaneCoord :=
    (complexOfPlane ⁻¹' (chartAt ℂ z₀).target) ∩
    ((fun x => (chartAt ℂ z₀).symm (complexOfPlane x)) ⁻¹' (H.coord ic).source) ∩
    (Φ ⁻¹' H.core ic)
  let Y₀ : Set PlaneCoord := H.core ic ∩ ((H.coord ic).symm ⁻¹' (chartAt ℂ z₀).source)
  have hY₀_sub_tgt : Y₀ ⊆ (H.coord ic).target := fun y hy =>
    (H.compact ic).2 (subset_closure hy.1)
  have hU₀_open : IsOpen U₀ := by
    have h1 : IsOpen (complexOfPlane ⁻¹' (chartAt ℂ z₀).target) :=
      (chartAt ℂ z₀).open_target.preimage complexOfPlaneCLM.continuous
    have h2 : ContinuousOn (fun x => (chartAt ℂ z₀).symm (complexOfPlane x))
        (complexOfPlane ⁻¹' (chartAt ℂ z₀).target) :=
      (chartAt ℂ z₀).symm.continuousOn.comp complexOfPlaneCLM.continuous.continuousOn
        (fun _ hx => hx)
    have h12 : IsOpen ((complexOfPlane ⁻¹' (chartAt ℂ z₀).target) ∩
        ((fun x => (chartAt ℂ z₀).symm (complexOfPlane x)) ⁻¹' (H.coord ic).source)) :=
      h2.isOpen_inter_preimage h1 (H.coord ic).open_source
    have hΦ_c : ContinuousOn Φ ((complexOfPlane ⁻¹' (chartAt ℂ z₀).target) ∩
        ((fun x => (chartAt ℂ z₀).symm (complexOfPlane x)) ⁻¹' (H.coord ic).source)) :=
      (H.coord ic).continuousOn.comp (h2.mono inter_subset_left) (fun _ hx => hx.2)
    exact hΦ_c.isOpen_inter_preimage h12 (H.isOpen ic)
  have hY₀_open : IsOpen Y₀ := by
    have h1 : ContinuousOn (H.coord ic).symm (H.core ic) :=
      (H.coord ic).symm.continuousOn.mono fun y hy => (H.compact ic).2 (subset_closure hy)
    exact h1.isOpen_inter_preimage (H.isOpen ic) (chartAt ℂ z₀).open_source
  have hx₀_U₀ : x₀ ∈ U₀ := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simp [x₀, complexOfPlane_planeOfComplex, mem_chart_target ℂ z₀]
    · simpa [x₀, complexOfPlane_planeOfComplex, (chartAt ℂ z₀).left_inv (mem_chart_source ℂ z₀)]
        using hz₀_src
    · simpa [Φ, x₀, z₀, complexOfPlane_planeOfComplex, (chartAt ℂ z₀).left_inv (mem_chart_source ℂ z₀),
        (H.coord ic).right_inv hy₀_tgt] using hy₀_core
  have hy₀_Y₀ : y₀ ∈ Y₀ := ⟨hy₀_core, mem_chart_source ℂ z₀⟩
  have hΦ_sm : ∀ r : ℕ, ContDiffOn ℝ r Φ U₀ := fun r => by
    have h1 : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞
        (fun x => (chartAt ℂ z₀).symm (complexOfPlane x)) U₀ :=
      (contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (n := ∞) (x := z₀)).comp
        complexOfPlaneCLM.contDiff.contMDiff.contMDiffOn (fun _ hx => hx.1.1)
    have h2 : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord) ∞ Φ U₀ :=
      (H.smooth ic).comp h1 (fun _ hx => hx.1.2)
    exact (contMDiffOn_iff_contDiffOn.1 h2).of_le (WithTop.coe_le_coe.mpr le_top)
  have hΨ_sm : ∀ r : ℕ, ContDiffOn ℝ r Ψ Y₀ := fun r => by
    have h1 : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (H.coord ic).symm Y₀ :=
      (H.inv ic).mono hY₀_sub_tgt
    have h2 : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞
        (fun y => (chartAt ℂ z₀) ((H.coord ic).symm y)) Y₀ :=
      (contMDiffOn_chart (I := 𝓘(ℝ, ℂ)) (n := ∞) (x := z₀)).comp h1 (fun _ hy => hy.2)
    have h3 : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord) ∞ Ψ Y₀ :=
      planeOfComplexCLM.contDiff.contMDiff.comp_contMDiffOn h2
    exact (contMDiffOn_iff_contDiffOn.1 h3).of_le (WithTop.coe_le_coe.mpr le_top)
  have hΨΦ : ∀ x ∈ U₀, Ψ (Φ x) = x := fun x hx => by
    dsimp only [Ψ, Φ]
    rw [(H.coord ic).left_inv hx.1.2, (chartAt ℂ z₀).right_inv hx.1.1,
      planeOfComplex_complexOfPlane]
  have hΦΨ : ∀ y ∈ Y₀, Φ (Ψ y) = y := fun y hy => by
    dsimp only [Φ, Ψ]
    rw [complexOfPlane_planeOfComplex, (chartAt ℂ z₀).left_inv hy.2,
      (H.coord ic).right_inv (hY₀_sub_tgt hy)]
  have hΦ_maps : MapsTo Φ U₀ Y₀ := fun x hx =>
    ⟨hx.2, by
      show (H.coord ic).symm (Φ x) ∈ (chartAt ℂ z₀).source
      dsimp only [Φ]
      rw [(H.coord ic).left_inv hx.1.2]
      exact (chartAt ℂ z₀).map_target hx.1.1⟩
  have hΨ_maps : MapsTo Ψ Y₀ U₀ := fun y hy =>
    ⟨⟨by simpa [Ψ, complexOfPlane_planeOfComplex] using (chartAt ℂ z₀).map_source hy.2,
      by simpa [Ψ, complexOfPlane_planeOfComplex, (chartAt ℂ z₀).left_inv hy.2] using
        (H.coord ic).map_target (hY₀_sub_tgt hy)⟩,
      by change Φ (Ψ y) ∈ H.core ic; rw [hΦΨ y hy]; exact hy.1⟩
  have hΦ_img : Φ '' U₀ = Y₀ := Subset.antisymm (mapsTo'.1 hΦ_maps) fun y hy =>
    ⟨Ψ y, hΨ_maps hy, hΦΨ y hy⟩
  have hΦ_inv : HasSmoothChartInverse U₀ Φ :=
    ⟨by rw [hΦ_img]; exact hY₀_open, Ψ, by rw [hΦ_img]; exact hΨ_sm, hΨΦ⟩
  obtain ⟨U_x, hUxo, hx₀Ux, hUxU₀, hUxc⟩ :=
    exists_open_between_and_isCompact_closure isCompact_singleton hU₀_open
      (singleton_subset_iff.2 hx₀_U₀)
  obtain ⟨W_x, hWxo, hx₀Wx, hWxUx, hWxc⟩ :=
    exists_open_between_and_isCompact_closure isCompact_singleton hUxo
      (singleton_subset_iff.2 (hx₀Ux rfl))
  obtain ⟨V_x, hVxo, hx₀Vx, hVxWx, hVxc⟩ :=
    exists_open_between_and_isCompact_closure isCompact_singleton hWxo
      (singleton_subset_iff.2 (hx₀Wx rfl))
  have hUx_sub_U₀ : U_x ⊆ U₀ := subset_closure.trans hUxU₀
  have hWx_sub_Ux : W_x ⊆ U_x := subset_closure.trans hWxUx
  let Ω : Set PlaneCoord := Y₀ ∩ (Ψ ⁻¹' V_x)
  have hΩo : IsOpen Ω := (hΨ_sm 0).continuousOn.isOpen_inter_preimage hY₀_open hVxo
  have hy₀Ω : y₀ ∈ Ω := ⟨hy₀_Y₀, by
    show Ψ y₀ ∈ V_x
    have : Ψ y₀ = x₀ := by dsimp only [Ψ, x₀, z₀]
    rw [this]; exact hx₀Vx rfl⟩
  obtain ⟨B, hBo, hy₀B, hBΩ, hBc⟩ :=
    exists_open_between_and_isCompact_closure isCompact_singleton hΩo
      (singleton_subset_iff.2 hy₀Ω)
  have hΨ_img_Ω : Ψ '' Ω = V_x := by
    refine Subset.antisymm (fun x ⟨y, hy, hxy⟩ => hxy ▸ hy.2) fun x hx => ?_
    have hxU₀ : x ∈ U₀ := hUx_sub_U₀ (hWx_sub_Ux (subset_closure.trans hVxWx hx))
    exact ⟨Φ x, ⟨hΦ_maps hxU₀, by simpa [hΨΦ x hxU₀] using hx⟩, hΨΦ x hxU₀⟩
  have hΨ_inv_Ω : HasSmoothChartInverse Ω Ψ :=
    ⟨by rw [hΨ_img_Ω]; exact hVxo, Φ,
      fun r => by rw [hΨ_img_Ω]; exact (hΦ_sm r).mono (subset_closure.trans hVxWx |>.trans hWx_sub_Ux |>.trans hUx_sub_U₀),
      fun y hy => hΦΨ y hy.1⟩
  obtain ⟨_, _, V_pbk, hVpbko, hVpbk_rc, _, hpb_k⟩ :=
    pullback (Fin H.dim) U₀ (H.core ic) hU₀_open (H.isOpen ic) Φ hΦ_sm
      (fun x hx => hx.2) hΦ_inv k p' hp U_x hUxo ⟨hUxc, hUxU₀⟩
  obtain ⟨C_pb1, hCpb1, V_pb1, hVpb1o, hVpb1_rc, _, hpb_km1⟩ :=
    pullback (Fin H.dim) U₀ (H.core ic) hU₀_open (H.isOpen ic) Φ hΦ_sm
      (fun x hx => hx.2) hΦ_inv (k - 1) p' hp U_x hUxo ⟨hUxc, hUxU₀⟩
  obtain ⟨C_pbW, hCpbW, V_pbW, hVpbWo, hVpbW_rc, _, hpb_W⟩ :=
    pullback Unit U₀ (H.core ic) hU₀_open (H.isOpen ic) Φ hΦ_sm
      (fun x hx => hx.2) hΦ_inv (k - 1) p' hp W_x hWxo
      ⟨hWxc, hWxUx.trans hUx_sub_U₀⟩
  have hΦ_fit : MapsTo Φ U_x (coverFitSet H ic) := fun x hx =>
    ⟨(H.compact ic).2 (subset_closure (hUx_sub_U₀ hx).2),
      H.fits ic (Φ x) (subset_closure (hUx_sub_U₀ hx).2)⟩
  have hJ_sm : ∀ r : ℕ, ContDiffOn ℝ r (fun x j l => jMat M ic (Φ x) j l) U_x := fun r =>
    (contDiffOn_jMat M ic r).comp ((hΦ_sm r).mono hUx_sub_U₀) hΦ_fit
  have hJ_sq : ∀ x ∈ U_x, jMat M ic (Φ x) * jMat M ic (Φ x) = -1 := fun x hx =>
    jMat_mul_self M ic (hΦ_fit hx)
  obtain ⟨C_ell, hCell, hell⟩ := crOp_interior_wkp hk hp1 hUxo hVxo ⟨hVxc, hVxWx⟩
    hWxo ⟨hWxc, hWxUx⟩ hJ_sm hJ_sq
  have hmul_dΦ : ∀ l : Fin 2, ∃ C_d : ℝ, 0 < C_d ∧ ∀ F : PlaneCoord → ℝ,
      IsChartSobolev W_x (k - 1) p' F →
      IsChartSobolev W_x (k - 1) p' (fun x => (2 * (fderiv ℝ Φ x (planeDir 0)) l) * F x) ∧
      chartSobolevNorm W_x (k - 1) p' (fun x => (2 * (fderiv ℝ Φ x (planeDir 0)) l) * F x) ≤
        C_d * chartSobolevNorm W_x (k - 1) p' F := by
    intro l
    have hsm_dΦ : ∀ r : ℕ, ContDiffOn ℝ r (fun x => 2 * (fderiv ℝ Φ x (planeDir 0)) l) U_x := by
      have hinf : ContDiffOn ℝ ∞ Φ U₀ := contDiffOn_infty.2 hΦ_sm
      have hfd : ContDiffOn ℝ ∞ (fun x => fderiv ℝ Φ x) U_x := fun x hx =>
        ((hinf.contDiffAt (hU₀_open.mem_nhds (hUx_sub_U₀ hx))).fderiv_right (by simp)).contDiffWithinAt
      let pL : PlaneCoord →L[ℝ] ℝ := EuclideanSpace.proj l
      have hcomp : ContDiffOn ℝ ∞ (fun x => 2 * (fderiv ℝ Φ x (planeDir 0)) l) U_x :=
        contDiffOn_const.mul (pL.contDiff.comp_contDiffOn
          ((ContinuousLinearMap.apply ℝ PlaneCoord (planeDir 0)).contDiff.comp_contDiffOn hfd))
      exact fun r => hcomp.of_le (WithTop.coe_le_coe.mpr le_top)
    exact exists_scalar_mul_bound hUxo hWxo ⟨hWxc, hWxUx⟩ hsm_dΦ hp
  choose C_dΦ hCdΦ hmul_dΦ_bd using hmul_dΦ
  have hmul_A : ∀ (l : Fin 2) (j j' : Fin H.dim), ∃ C_a : ℝ, 0 < C_a ∧ ∀ F : PlaneCoord → ℝ,
      IsChartSobolev W_x (k - 1) p' F →
      IsChartSobolev W_x (k - 1) p' (fun x => dbarLinA M f.toCoordinates ic l j j' (Φ x) * F x) ∧
      chartSobolevNorm W_x (k - 1) p' (fun x => dbarLinA M f.toCoordinates ic l j j' (Φ x) * F x) ≤
        C_a * chartSobolevNorm W_x (k - 1) p' F := fun l j j' =>
    exists_scalar_mul_bound hUxo hWxo ⟨hWxc, hWxUx⟩
      (fun r => (contDiffOn_dbarLinA M f.toCoordinates ic l j j' r).comp
        ((hΦ_sm r).mono hUx_sub_U₀) hΦ_fit) hp
  choose C_A hCA hmul_A_bd using hmul_A
  have hpb_W_sc : ∀ F : PlaneCoord → ℝ, IsChartSobolev (H.core ic) (k - 1) p' F →
      IsChartSobolev W_x (k - 1) p' (fun x => F (Φ x)) ∧
      chartSobolevNorm W_x (k - 1) p' (fun x => F (Φ x)) ≤
        C_pbW * chartSobolevNorm (H.core ic) (k - 1) p' F := by
    intro F hF
    have hres := chartSobolevNorm_restrict_le (H.isOpen ic) hVpbWo
      (subset_closure.trans hVpbW_rc.2) hp hF
    have h1 := hpb_W (fun y _ => F y) (fun _ => hres.1)
    refine ⟨h1.1 (), ?_⟩
    have h2 : chartSobolevNorm W_x (k - 1) p' (fun x => F (Φ x)) ≤
        C_pbW * chartSobolevNorm V_pbW (k - 1) p' F := by
      simpa [chartSobolevNormVec] using h1.2
    exact h2.trans (mul_le_mul_of_nonneg_left hres.2 hCpbW.le)
  let C_cr_u : ℝ := ∑ j : Fin H.dim, ∑ l : Fin 2, C_dΦ l * C_pbW *
    (1 + (∑ j' : Fin H.dim, C_A l j j') + ∑ i : ι, C_pert i l j)
  have hCcr_nn : 0 ≤ C_cr_u := Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ =>
    mul_nonneg (mul_nonneg (hCdΦ l).le hCpbW.le)
      (add_nonneg (add_nonneg zero_le_one (Finset.sum_nonneg fun j' _ => (hCA l j j').le))
        (Finset.sum_nonneg fun i _ => hCp_nn i l j))
  let C_loc : ℝ := C_ell * (C_pb1 * (H.dim : ℝ) + C_cr_u) + 1
  have hCloc_pos : 0 < C_loc := add_pos_of_nonneg_of_pos
    (mul_nonneg hCell.le (add_nonneg (mul_nonneg hCpb1.le (Nat.cast_nonneg _)) hCcr_nn))
    zero_lt_one
  refine ⟨Ω, B, V_x, Ψ, Φ, C_loc, hΩo, hBo, hy₀B rfl, ⟨hBc, hBΩ⟩, hVxo, hCloc_pos,
    fun r => (hΨ_sm r).mono inter_subset_left, hΨ_inv_Ω, fun _ hy => hy.2,
    fun u => ?_, fun u j => ?_, fun u => ?_⟩
  · have hV_src : IsChartSobolevVec V_pbk k p' (fun y j => H.source (M.ξ u) ic j y) := fun j =>
      (chartSobolevNorm_restrict_le (H.isOpen ic) hVpbko (subset_closure.trans hVpbk_rc.2) hp
        ((M.source (M.ξ u)).mp ⟨u, rfl⟩ ic j).1).1
    intro j
    exact (chartSobolevNorm_restrict_le hUxo hVxo (subset_closure.trans hVxWx |>.trans hWx_sub_Ux) hp
      ((hpb_k _ hV_src).1 j)).1
  · filter_upwards [ae_restrict_mem hBo.measurableSet] with y hyB
    have hyΩ : y ∈ Ω := hBΩ (subset_closure hyB)
    simp only [Matrix.one_mulVec, hΦΨ y hyΩ.1]
  · let v_u : PlaneCoord → Fin H.dim → ℝ := fun x j => H.source (M.ξ u) ic j (Φ x)
    have hv_sob : IsChartSobolevVec U_x k p' v_u := (hpb_k (fun y j => H.source (M.ξ u) ic j y)
      (fun j => (chartSobolevNorm_restrict_le (H.isOpen ic) hVpbko
        (subset_closure.trans hVpbk_rc.2) hp ((M.source (M.ξ u)).mp ⟨u, rfl⟩ ic j).1).1)).1
    choose G_u hG_u using hv_sob
    have hell_u := hell v_u G_u hG_u
    have hU_bd : chartSobolevNormVec U_x (k - 1) p' v_u ≤
        (C_pb1 * (H.dim : ℝ)) * H.norm (k - 1) p (H.source (M.ξ u)) := by
      have h1 := (hpb_km1 (fun y j => H.source (M.ξ u) ic j y) (fun j =>
        (chartSobolevNorm_restrict_le (H.isOpen ic) hVpb1o
          (subset_closure.trans hVpb1_rc.2) hp (source_km1_bound M ic u j).1).1)).2
      have h2 : chartSobolevNormVec V_pb1 (k - 1) p' (fun y j => H.source (M.ξ u) ic j y) ≤
          (H.dim : ℝ) * H.norm (k - 1) p (H.source (M.ξ u)) := by
        calc ∑ j : Fin H.dim, chartSobolevNorm V_pb1 (k - 1) p' (H.source (M.ξ u) ic j)
            ≤ ∑ _j : Fin H.dim, H.norm (k - 1) p (H.source (M.ξ u)) :=
              Finset.sum_le_sum fun j _ => (chartSobolevNorm_restrict_le (H.isOpen ic) hVpb1o
                (subset_closure.trans hVpb1_rc.2) hp (source_km1_bound M ic u j).1).2.trans
                  (source_km1_bound M ic u j).2
          _ = (H.dim : ℝ) * H.norm (k - 1) p (H.source (M.ξ u)) := by
              simp [Finset.sum_const, nsmul_eq_mul]
      calc chartSobolevNormVec U_x (k - 1) p' v_u
          ≤ C_pb1 * chartSobolevNormVec V_pb1 (k - 1) p' (fun y j => H.source (M.ξ u) ic j y) := h1
        _ ≤ C_pb1 * ((H.dim : ℝ) * H.norm (k - 1) p (H.source (M.ξ u))) :=
            mul_le_mul_of_nonneg_left h2 hCpb1.le
        _ = (C_pb1 * (H.dim : ℝ)) * H.norm (k - 1) p (H.source (M.ξ u)) := by ring
    have hv_c1 : ∀ j : Fin H.dim, ContDiffOn ℝ (1 : ℕ) (fun x => v_u x j) U_x := fun j =>
      (contDiffOn_source_fitSet M u ic j).comp ((hΦ_sm 1).mono hUx_sub_U₀) hΦ_fit
    have hG_ae : ∀ j : Fin H.dim,
        G_u j (1, 0) =ᵐ[volume.restrict W_x] (fun x => fderiv ℝ (fun x' => v_u x' j) x (planeDir 0)) ∧
        G_u j (0, 1) =ᵐ[volume.restrict W_x] (fun x => fderiv ℝ (fun x' => v_u x' j) x (planeDir 1)) := fun j =>
      let h := hasChartWeakJet_c1_fderiv hUxo hk (hv_c1 j) (hG_u j)
      ⟨ae_restrict_of_ae_restrict_of_subset hWx_sub_Ux h.1,
       ae_restrict_of_ae_restrict_of_subset hWx_sub_Ux h.2⟩
    have hcr_vec := holo_chart_cr_rhs_bound M f ic z₀ hWxo
      (fun x hxW => let hxU := hUx_sub_U₀ (hWx_sub_Ux hxW); ⟨hxU.1.1, hxU.1.2, hxU.2⟩)
      hCpbW hpb_W_sc hCdΦ hmul_dΦ_bd hCA hmul_A_bd hCp_nn u (fun i l j => hpert i l j u) G_u hG_ae
    have hN_nn : 0 ≤ H.norm (k - 1) p (H.source (M.ξ u)) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
    have hF_nn : 0 ≤ ‖fderiv ℝ f.F f.center (u, 0)‖ := norm_nonneg _
    have hpb1_nn : 0 ≤ C_pb1 * (H.dim : ℝ) := mul_nonneg hCpb1.le (Nat.cast_nonneg _)
    calc chartSobolevNormVec V_x k p' v_u
        ≤ C_ell * (chartSobolevNormVec U_x (k - 1) p' v_u +
            chartSobolevNormVec W_x (k - 1) p'
              (fun x j => G_u j (1, 0) x + (jMat M ic (Φ x)).mulVec (fun l => G_u l (0, 1) x) j)) := hell_u
      _ ≤ C_ell * ((C_pb1 * (H.dim : ℝ)) * (H.norm (k - 1) p (H.source (M.ξ u)) + ‖fderiv ℝ f.F f.center (u, 0)‖) +
            C_cr_u * (H.norm (k - 1) p (H.source (M.ξ u)) + ‖fderiv ℝ f.F f.center (u, 0)‖)) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ hcr_vec) hCell.le
          nlinarith
      _ ≤ C_loc * (H.norm (k - 1) p (H.source (M.ξ u)) + ‖fderiv ℝ f.F f.center (u, 0)‖) := by
          dsimp only [C_loc]; nlinarith

end LinearizedLocal

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange
