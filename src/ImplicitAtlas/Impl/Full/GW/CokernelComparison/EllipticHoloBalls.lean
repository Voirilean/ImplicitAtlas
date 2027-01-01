import ImplicitAtlas.Impl.Full.GW.CokernelComparison.EllipticHoloOp

/-!
# `W^{k, p}` elliptic a priori estimate for `sobolevOp`

Proves the global `W^{k, p}` a priori estimate
`‖v‖ ≤ C * (M.H.norm (k - 1) p (M.H.source v) + ‖sobolevOp M c M.H k p hadm v‖)`
for every `AdmissibleExponents k p`, valid for all `k ≥ 1` and `1 < p < ∞`.
-/

noncomputable section

open scoped Manifold ContDiff ENNReal BigOperators Topology
open Set Filter MeasureTheory Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.Vertical.Impl
open ImplicitAtlas.Full.EL.Impl.SobolevChartBanach
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Dbar
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Pert.HoloJet
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Pert.LocalPert
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Regularity
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.Rellich
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization

namespace ImplicitAtlas.Impl.Full.GW.CokernelComparison

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  {a : ThickenedMap J β α}

/-- Nested holomorphic-chart balls `V_x ⋐ W_x ⋐ U_x ⋐ U₀` and smooth inverse transition
`Φ : U₀ → M.H.core ic`, `Ψ : Y₀ → PlaneCoord` around any point `y₀ ∈ M.H.core ic`. -/
theorem holo_chart_balls {k₀ : ℕ} {p₀ : ℝ} (M : Model a k₀ p₀) (ic : Fin M.H.count)
    {y₀ : PlaneCoord} (hy₀ : y₀ ∈ M.H.core ic) :
    letI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
    let z₀ : a.domain.curve.N := (M.H.coord ic).symm y₀
    let Φ : PlaneCoord → PlaneCoord := fun x => M.H.coord ic ((chartAt ℂ z₀).symm (complexOfPlane x))
    let Ψ : PlaneCoord → PlaneCoord := fun y => planeOfComplex (chartAt ℂ z₀ ((M.H.coord ic).symm y))
    let U₀ : Set PlaneCoord :=
      {x | (complexOfPlane x ∈ (chartAt ℂ z₀).target ∧
            (chartAt ℂ z₀).symm (complexOfPlane x) ∈ (M.H.coord ic).source) ∧ Φ x ∈ M.H.core ic}
    let Y₀ : Set PlaneCoord := {y | y ∈ M.H.core ic ∧ (M.H.coord ic).symm y ∈ (chartAt ℂ z₀).source}
    ∃ (U_x W_x V_x Ω B : Set PlaneCoord),
      IsOpen U₀ ∧ IsOpen Y₀ ∧ IsOpen U_x ∧ IsOpen W_x ∧ IsOpen V_x ∧ IsOpen Ω ∧ IsOpen B ∧
      y₀ ∈ B ∧ IsChartRelCompact B Ω ∧ IsChartRelCompact U_x U₀ ∧
      IsChartRelCompact W_x U_x ∧ IsChartRelCompact V_x W_x ∧
      (∀ r : ℕ, ContDiffOn ℝ r Φ U₀) ∧ (∀ r : ℕ, ContDiffOn ℝ r Ψ Y₀) ∧
      (∀ y ∈ Y₀, Φ (Ψ y) = y) ∧ (∀ x ∈ U₀, Ψ (Φ x) = x) ∧
      (Ω ⊆ Y₀) ∧ MapsTo Ψ Ω V_x ∧ HasSmoothChartInverse Ω Ψ ∧
      HasSmoothChartInverse U₀ Φ ∧ HasSmoothChartInverse U_x Φ := by
  letI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  have hy₀_tgt : y₀ ∈ (M.H.coord ic).target := (M.H.compact ic).2 (subset_closure hy₀)
  set z₀ : a.domain.curve.N := (M.H.coord ic).symm y₀
  have hz₀_src : z₀ ∈ (M.H.coord ic).source := (M.H.coord ic).map_target hy₀_tgt
  set x₀ : PlaneCoord := planeOfComplex (chartAt ℂ z₀ z₀)
  let Φ : PlaneCoord → PlaneCoord := fun x => M.H.coord ic ((chartAt ℂ z₀).symm (complexOfPlane x))
  let Ψ : PlaneCoord → PlaneCoord := fun y => planeOfComplex (chartAt ℂ z₀ ((M.H.coord ic).symm y))
  let U₀ : Set PlaneCoord :=
    {x | (complexOfPlane x ∈ (chartAt ℂ z₀).target ∧
          (chartAt ℂ z₀).symm (complexOfPlane x) ∈ (M.H.coord ic).source) ∧ Φ x ∈ M.H.core ic}
  let Y₀ : Set PlaneCoord := {y | y ∈ M.H.core ic ∧ (M.H.coord ic).symm y ∈ (chartAt ℂ z₀).source}
  have hU₀_open : IsOpen U₀ := by
    have h1 : IsOpen {x : PlaneCoord | complexOfPlane x ∈ (chartAt ℂ z₀).target} :=
      (chartAt ℂ z₀).open_target.preimage complexOfPlaneCLM.continuous
    have h2 : IsOpen {x : PlaneCoord | complexOfPlane x ∈ (chartAt ℂ z₀).target ∧
        (chartAt ℂ z₀).symm (complexOfPlane x) ∈ (M.H.coord ic).source} := by
      have hc : ContinuousOn (fun x => (chartAt ℂ z₀).symm (complexOfPlane x))
          {x | complexOfPlane x ∈ (chartAt ℂ z₀).target} :=
        (chartAt ℂ z₀).continuousOn_symm.comp complexOfPlaneCLM.continuous.continuousOn (fun _ hx => hx)
      exact hc.isOpen_inter_preimage h1 (M.H.coord ic).open_source
    have hcΦ : ContinuousOn Φ {x | complexOfPlane x ∈ (chartAt ℂ z₀).target ∧
        (chartAt ℂ z₀).symm (complexOfPlane x) ∈ (M.H.coord ic).source} :=
      (M.H.coord ic).continuousOn.comp
        ((chartAt ℂ z₀).continuousOn_symm.comp complexOfPlaneCLM.continuous.continuousOn fun _ hx => hx.1)
        (fun _ hx => hx.2)
    exact hcΦ.isOpen_inter_preimage h2 (M.H.isOpen ic)
  have hY₀_open : IsOpen Y₀ := by
    have hsub : M.H.core ic ⊆ (M.H.coord ic).target := subset_closure.trans (M.H.compact ic).2
    exact ((M.H.coord ic).continuousOn_symm.mono hsub).isOpen_inter_preimage
      (M.H.isOpen ic) (chartAt ℂ z₀).open_source
  have hx₀_U₀ : x₀ ∈ U₀ := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simp only [x₀, complexOfPlane_planeOfComplex]; exact (chartAt ℂ z₀).map_source (mem_chart_source ℂ z₀)
    · simpa [x₀, complexOfPlane_planeOfComplex, (chartAt ℂ z₀).left_inv (mem_chart_source ℂ z₀)] using hz₀_src
    · simpa [Φ, x₀, z₀, complexOfPlane_planeOfComplex, (chartAt ℂ z₀).left_inv (mem_chart_source ℂ z₀),
        (M.H.coord ic).right_inv hy₀_tgt] using hy₀
  have hy₀_Y₀ : y₀ ∈ Y₀ := ⟨hy₀, mem_chart_source ℂ z₀⟩
  have hΦ_sm : ∀ r : ℕ, ContDiffOn ℝ r Φ U₀ := fun r => by
    have h1 : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (fun x => (chartAt ℂ z₀).symm (complexOfPlane x)) U₀ :=
      (contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (n := ∞) (x := z₀)).comp
        complexOfPlaneCLM.contDiff.contMDiff.contMDiffOn (fun _ hx => hx.1.1)
    have h2 : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord) ∞ Φ U₀ :=
      (M.H.smooth ic).comp h1 (fun _ hx => hx.1.2)
    exact (contMDiffOn_iff_contDiffOn.1 h2).of_le (WithTop.coe_le_coe.mpr le_top)
  have hΨ_sm : ∀ r : ℕ, ContDiffOn ℝ r Ψ Y₀ := fun r => by
    have h1 : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (fun y => chartAt ℂ z₀ ((M.H.coord ic).symm y)) Y₀ :=
      (contMDiffOn_chart (I := 𝓘(ℝ, ℂ)) (n := ∞) (x := z₀)).comp
        ((M.H.inv ic).mono fun _ hy => (M.H.compact ic).2 (subset_closure hy.1)) (fun _ hy => hy.2)
    have h2 : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord) ∞ Ψ Y₀ :=
      (planeOfComplexCLM.contDiff.contMDiff.contMDiffOn (s := Set.univ)).comp h1 (fun _ _ => mem_univ _)
    exact (contMDiffOn_iff_contDiffOn.1 h2).of_le (WithTop.coe_le_coe.mpr le_top)
  have hΦΨ : ∀ y ∈ Y₀, Φ (Ψ y) = y := fun y hy => by
    simp only [Φ, Ψ, complexOfPlane_planeOfComplex, (chartAt ℂ z₀).left_inv hy.2]
    exact (M.H.coord ic).right_inv ((M.H.compact ic).2 (subset_closure hy.1))
  have hΨΦ : ∀ x ∈ U₀, Ψ (Φ x) = x := fun x hx => by
    simp only [Φ, Ψ, (M.H.coord ic).left_inv hx.1.2, (chartAt ℂ z₀).right_inv hx.1.1,
      planeOfComplex_complexOfPlane]
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.1 hU₀_open x₀ hx₀_U₀
  set U_x := ball x₀ (r₀ / 2)
  set W_x := ball x₀ (r₀ / 4)
  set V_x := ball x₀ (r₀ / 8)
  have hUx_rc : IsChartRelCompact U_x U₀ :=
    ⟨(isCompact_closedBall x₀ (r₀ / 2)).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall,
     closure_ball_subset_closedBall.trans ((closedBall_subset_ball (by linarith)).trans hball)⟩
  have hWU : IsChartRelCompact W_x U_x :=
    ⟨(isCompact_closedBall x₀ (r₀ / 4)).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall,
     closure_ball_subset_closedBall.trans (closedBall_subset_ball (by linarith))⟩
  have hVW : IsChartRelCompact V_x W_x :=
    ⟨(isCompact_closedBall x₀ (r₀ / 8)).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall,
     closure_ball_subset_closedBall.trans (closedBall_subset_ball (by linarith))⟩
  have hUx_U₀ : U_x ⊆ U₀ := subset_closure.trans hUx_rc.2
  have hWx_Ux : W_x ⊆ U_x := subset_closure.trans hWU.2
  have hVx_Wx : V_x ⊆ W_x := subset_closure.trans hVW.2
  let Ω : Set PlaneCoord := Y₀ ∩ Ψ ⁻¹' V_x
  have hΩo : IsOpen Ω := (hΨ_sm 0).continuousOn.isOpen_inter_preimage hY₀_open isOpen_ball
  have hy₀_Ω : y₀ ∈ Ω := ⟨hy₀_Y₀, by
    show Ψ y₀ ∈ ball x₀ (r₀ / 8)
    have : Ψ y₀ = x₀ := by simp [Ψ, x₀, z₀]
    rw [this]; exact mem_ball_self (by positivity)⟩
  obtain ⟨B, hBo, hy₀B, hBΩ, hBc⟩ :=
    exists_open_between_and_isCompact_closure isCompact_singleton hΩo (singleton_subset_iff.2 hy₀_Ω)
  have hΨ_img_Ω : Ψ '' Ω = V_x := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩; exact hy.2
    · intro hx; refine ⟨Φ x, ⟨⟨(hUx_U₀ (hWx_Ux (hVx_Wx hx))).2, ?_⟩, ?_⟩, hΨΦ x (hUx_U₀ (hWx_Ux (hVx_Wx hx)))⟩
      · rw [(M.H.coord ic).left_inv (hUx_U₀ (hWx_Ux (hVx_Wx hx))).1.2]
        exact (chartAt ℂ z₀).map_target (hUx_U₀ (hWx_Ux (hVx_Wx hx))).1.1
      · show Ψ (Φ x) ∈ V_x; rwa [hΨΦ x (hUx_U₀ (hWx_Ux (hVx_Wx hx)))]
  have hΦ_img_U₀ : ∀ S ⊆ U₀, IsOpen S → IsOpen (Φ '' S) := fun S hSU hSo => by
    have heq : Φ '' S = Y₀ ∩ Ψ ⁻¹' S := by
      ext y; constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨⟨(hSU hx).2, ?_⟩, by show Ψ (Φ x) ∈ S; rwa [hΨΦ x (hSU hx)]⟩
        rw [(M.H.coord ic).left_inv (hSU hx).1.2]; exact (chartAt ℂ z₀).map_target (hSU hx).1.1
      · rintro ⟨hyY, hyS⟩; exact ⟨Ψ y, hyS, hΦΨ y hyY⟩
    rw [heq]; exact (hΨ_sm 0).continuousOn.isOpen_inter_preimage hY₀_open hSo
  refine ⟨U_x, W_x, V_x, Ω, B, hU₀_open, hY₀_open, isOpen_ball, isOpen_ball, isOpen_ball, hΩo, hBo,
    hy₀B rfl, ⟨hBc, hBΩ⟩, hUx_rc, hWU, hVW, hΦ_sm, hΨ_sm, hΦΨ, hΨΦ, inter_subset_left,
    fun _ hy => hy.2,
    ⟨hΨ_img_Ω.symm ▸ isOpen_ball, Φ, fun r => (hΦ_sm r).mono (hΨ_img_Ω.symm ▸ hVx_Wx.trans (hWx_Ux.trans hUx_U₀)),
     fun y hy => hΦΨ y hy.1⟩,
    ⟨hΦ_img_U₀ U₀ Subset.rfl hU₀_open, Ψ,
     fun r => (hΨ_sm r).mono fun y ⟨x, hx, hxy⟩ => hxy ▸ ⟨hx.2, by
       rw [(M.H.coord ic).left_inv hx.1.2]; exact (chartAt ℂ z₀).map_target hx.1.1⟩, hΨΦ⟩,
    ⟨hΦ_img_U₀ U_x hUx_U₀ isOpen_ball, Ψ,
     fun r => (hΨ_sm r).mono fun y ⟨x, hx, hxy⟩ => hxy ▸ ⟨(hUx_U₀ hx).2, by
       rw [(M.H.coord ic).left_inv (hUx_U₀ hx).1.2]; exact (chartAt ℂ z₀).map_target (hUx_U₀ hx).1.1⟩,
     fun x hx => hΨΦ x (hUx_U₀ hx)⟩⟩

/-- First-order weak derivatives of a smooth function agree a.e. with classical `fderiv`. -/
theorem chart_weakDeriv_ae_fderiv {U₀ U_x W_x : Set PlaneCoord}
    (hU₀ : IsOpen U₀) (hUx : IsOpen U_x) (hUx_U₀ : U_x ⊆ U₀) (hWx_Ux : W_x ⊆ U_x)
    {k : ℕ} (hk : 1 ≤ k) {p' : ℝ≥0∞} {f : PlaneCoord → ℝ}
    (hf : ContDiffOn ℝ ∞ f U₀) {G : (ℕ × ℕ) → PlaneCoord → ℝ} (hG : HasChartWeakJet U_x k p' f G) :
    G (1, 0) =ᵐ[volume.restrict W_x] (fun x => fderiv ℝ f x (planeDir 0)) ∧
    G (0, 1) =ᵐ[volume.restrict W_x] (fun x => fderiv ℝ f x (planeDir 1)) := by
  have hcd1 : ContDiffOn ℝ (1 : ℕ) f U₀ := hf.of_le (WithTop.coe_le_coe.mpr le_top)
  have h0 := extWd_unique hUx (by simpa [unitMultiIndex] using unit_weakDeriv (by omega) hG 0)
    (chartWeakDeriv_of_contDiffOn hUx hU₀ hUx_U₀ hcd1 (planeDir 0))
  have h1 := extWd_unique hUx (by simpa [unitMultiIndex] using unit_weakDeriv (by omega) hG 1)
    (chartWeakDeriv_of_contDiffOn hUx hU₀ hUx_U₀ hcd1 (planeDir 1))
  exact ⟨ae_restrict_of_ae_restrict_of_subset hWx_Ux h0, ae_restrict_of_ae_restrict_of_subset hWx_Ux h1⟩

/-- Componentwise lower-order Sobolev membership and norm bound for a smooth direction `w`. -/
theorem smooth_source_low_bound (H : Cover a) {k : ℕ} {p : ℝ} (hp1 : 1 < p)
    {w : Directions a} (hw : SmoothDirection a w) (ic : Fin H.count) (j : Fin H.dim) :
    IsChartSobolev (H.core ic) (k - 1) (ENNReal.ofReal p) (H.source w ic j) ∧
    chartSobolevNorm (H.core ic) (k - 1) (ENNReal.ofReal p) (H.source w ic j) ≤
      H.norm (k - 1) p (H.source w) := by
  set p' : ℝ≥0∞ := ENNReal.ofReal p
  have hp : IsSobolevExponent p' := ⟨ENNReal.one_lt_ofReal.2 hp1, ENNReal.ofReal_lt_top⟩
  have hw_sob := smoothDirection_sobolev hw H k hp1
  exact ⟨(chartSobolevNorm_le_of_order_le (H.isOpen ic) (Nat.sub_le k 1) hp (hw_sob ic j).1).1,
    (Finset.single_le_sum (f := fun j₁ => chartSobolevNorm (H.core ic) (k - 1) p' (H.source w ic j₁))
      (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i₁ => ∑ j₁, chartSobolevNorm (H.core i₁) (k - 1) p' (H.source w i₁ j₁))
        (fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ ic))⟩

end ImplicitAtlas.Impl.Full.GW.CokernelComparison

end
