import ImplicitAtlas.Impl.Full.GW.CokernelComparison.EllipticHoloBalls

/-!
# Local holomorphic-chart `W^{k, p}` elliptic a priori estimate

Proves `holo_local_wkp_smooth` using `holo_chart_balls`, `holo_chart_crOp_smooth`, and
`crOp_interior_wkp`.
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

/-- Pointwise holomorphic-chart `W^{k, p}` interior estimate around any `y₀ ∈ M.H.core ic`
for all smooth directions `w`. -/
theorem holo_local_wkp_smooth {k₀ : ℕ} {p₀ : ℝ} (M : Model a k₀ p₀) (c : Coordinates M)
    (k : ℕ) (hk : 1 ≤ k) {p : ℝ} (hp1 : 1 < p) (ic : Fin M.H.count)
    {y₀ : PlaneCoord} (hy₀ : y₀ ∈ M.H.core ic) :
    ∃ (Ω B V_x : Set PlaneCoord) (Ψ Φ : PlaneCoord → PlaneCoord) (C_loc : ℝ),
      IsOpen Ω ∧ IsOpen B ∧ y₀ ∈ B ∧ IsChartRelCompact B Ω ∧
      IsOpen V_x ∧ 0 < C_loc ∧
      (∀ r : ℕ, ContDiffOn ℝ r Ψ Ω) ∧ HasSmoothChartInverse Ω Ψ ∧ MapsTo Ψ Ω V_x ∧
      (∀ w : Directions a, SmoothDirection a w →
        IsChartSobolevVec V_x k (ENNReal.ofReal p) (fun x j => M.H.source w ic j (Φ x)) ∧
        (∀ j, (fun y => M.H.source w ic j y) =ᵐ[volume.restrict B]
          (fun y => (1 : Matrix (Fin M.H.dim) (Fin M.H.dim) ℝ).mulVec
            (fun j' => M.H.source w ic j' (Φ (Ψ y))) j)) ∧
        chartSobolevNormVec V_x k (ENNReal.ofReal p) (fun x j => M.H.source w ic j (Φ x)) ≤
          C_loc * (M.H.norm (k - 1) p (M.H.source w) + formNorm M.H k p (linearizedDbar c w))) := by
  classical
  letI : IsManifold 𝓘(ℝ, V) ∞ X := W.symp.manifold
  letI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  set p' : ℝ≥0∞ := ENNReal.ofReal p
  have hp : IsSobolevExponent p' := ⟨ENNReal.one_lt_ofReal.2 hp1, ENNReal.ofReal_lt_top⟩
  set z₀ : a.domain.curve.N := (M.H.coord ic).symm y₀
  let Φ : PlaneCoord → PlaneCoord := fun x => M.H.coord ic ((chartAt ℂ z₀).symm (complexOfPlane x))
  let Ψ : PlaneCoord → PlaneCoord := fun y => planeOfComplex (chartAt ℂ z₀ ((M.H.coord ic).symm y))
  let U₀ : Set PlaneCoord :=
    {x | (complexOfPlane x ∈ (chartAt ℂ z₀).target ∧
          (chartAt ℂ z₀).symm (complexOfPlane x) ∈ (M.H.coord ic).source) ∧ Φ x ∈ M.H.core ic}
  obtain ⟨U_x, W_x, V_x, Ω, B, hU₀_open, _, hUxo, hWxo, hVxo, hΩo, hBo, hy₀B, hBrc,
    hUx_rc, hWU, hVW, hΦ_sm, hΨ_sm, hΦΨ, _, hΩ_Y₀, hΨ_maps, hΨ_inv_Ω, hΦ_inv_U₀, hΦ_inv_Ux'⟩ :=
    holo_chart_balls M ic hy₀
  have hUx_U₀ : U_x ⊆ U₀ := subset_closure.trans hUx_rc.2
  have hWx_Ux : W_x ⊆ U_x := subset_closure.trans hWU.2
  have hVx_Wx : V_x ⊆ W_x := subset_closure.trans hVW.2
  have hΦ_fit : MapsTo Φ U_x (chartDomain M.H ic) := fun x hx =>
    (core_relCompact_chartDomain M.H ic).2 (subset_closure (hUx_U₀ hx).2)
  have hJ_sm : ∀ r : ℕ, ContDiffOn ℝ r (fun x j l => jMat M ic (Φ x) j l) U_x := fun r =>
    (contDiffOn_jMat M ic r).comp ((hΦ_sm r).mono hUx_U₀) hΦ_fit
  have hJ_sq : ∀ x ∈ U_x, jMat M ic (Φ x) * jMat M ic (Φ x) = -1 := fun x hx => by
    rw [jMat_eq_JMat M ic (hΦ_fit hx)]; exact JMat_sq M.H ic (hΦ_fit hx)
  obtain ⟨C_ell, hCell, hell⟩ := crOp_interior_wkp hk hp1 hUxo hVxo hVW hWxo hWU hJ_sm hJ_sq
  obtain ⟨C_pbU, hCpbU, V_pbU, hVpbUo, hVpbU_rc, -, hpbU⟩ :=
    chartCalculus.2.1 (Fin M.H.dim) U₀ (M.H.core ic) hU₀_open (M.H.isOpen ic)
      Φ hΦ_sm (fun _ hx => hx.2) hΦ_inv_U₀ (k - 1) p' hp U_x hUxo hUx_rc
  obtain ⟨C_pbW, hCpbW, V_pbW, hVpbWo, hVpbW_rc, -, hpbW⟩ :=
    chartCalculus.2.1 Unit U_x (M.H.core ic) hUxo (M.H.isOpen ic)
      Φ (fun r => (hΦ_sm r).mono hUx_U₀) (fun _ hx => (hUx_U₀ hx).2) hΦ_inv_Ux'
      (k - 1) p' hp W_x hWxo hWU
  have hpbW_sc : ∀ F : PlaneCoord → ℝ, IsChartSobolev (M.H.core ic) (k - 1) p' F →
      IsChartSobolev W_x (k - 1) p' (fun x => F (Φ x)) ∧
      chartSobolevNorm W_x (k - 1) p' (fun x => F (Φ x)) ≤
        C_pbW * chartSobolevNorm (M.H.core ic) (k - 1) p' F := fun F hF => by
    have hres := ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange.chartSobolevNorm_restrict_le (M.H.isOpen ic) hVpbWo
      (subset_closure.trans hVpbW_rc.2) hp hF
    have h1 := hpbW (fun y _ => F y) (fun _ => hres.1)
    exact ⟨h1.1 (), (by simpa [chartSobolevNormVec] using h1.2 : chartSobolevNorm W_x (k - 1) p' _ ≤ _).trans
      (mul_le_mul_of_nonneg_left hres.2 hCpbW.le)⟩
  have hmul_dΦ : ∀ l : Fin 2, ∃ C_d : ℝ, 0 < C_d ∧ ∀ F : PlaneCoord → ℝ,
      IsChartSobolev W_x (k - 1) p' F →
      IsChartSobolev W_x (k - 1) p' (fun x => (2 * fderiv ℝ Φ x (planeDir 0) l) * F x) ∧
      chartSobolevNorm W_x (k - 1) p' (fun x => (2 * fderiv ℝ Φ x (planeDir 0) l) * F x) ≤
        C_d * chartSobolevNorm W_x (k - 1) p' F := fun l => by
    have hsm : ∀ r : ℕ, ContDiffOn ℝ r (fun x => 2 * fderiv ℝ Φ x (planeDir 0) l) U_x := fun r => by
      have hfd : ContDiffOn ℝ ∞ (fun x => fderiv ℝ Φ x) U_x :=
        ((contDiffOn_infty.2 hΦ_sm).mono hUx_U₀).fderiv_of_isOpen hUxo (by simp)
      have hcomp : ContDiffOn ℝ ∞ (fun x => (2 : ℝ) * (EuclideanSpace.proj l) (fderiv ℝ Φ x (planeDir 0))) U_x :=
        contDiffOn_const.mul ((EuclideanSpace.proj l : PlaneCoord →L[ℝ] ℝ).contDiff.comp_contDiffOn
          (((ContinuousLinearMap.apply ℝ PlaneCoord (planeDir 0)).contDiff.comp_contDiffOn hfd) :
            ContDiffOn ℝ ∞ (fun x => fderiv ℝ Φ x (planeDir 0)) U_x))
      exact hcomp.of_le (WithTop.coe_le_coe.mpr le_top)
    exact scalar_mul_sobolev_bound hUxo hWxo hWU (k - 1) hp _ hsm
  choose C_dΦ hCdΦ hbd_dΦ using hmul_dΦ
  have hmul_A : ∀ (l : Fin 2) (j j' : Fin M.H.dim), ∃ C_a : ℝ, 0 < C_a ∧ ∀ F : PlaneCoord → ℝ,
      IsChartSobolev W_x (k - 1) p' F →
      IsChartSobolev W_x (k - 1) p' (fun x => dbarLinA M c ic l j j' (Φ x) * F x) ∧
      chartSobolevNorm W_x (k - 1) p' (fun x => dbarLinA M c ic l j j' (Φ x) * F x) ≤
        C_a * chartSobolevNorm W_x (k - 1) p' F := fun l j j' =>
    scalar_mul_sobolev_bound hUxo hWxo hWU (k - 1) hp _
      (fun r => (contDiffOn_dbarLinA M c ic l j j' r).comp ((hΦ_sm r).mono hUx_U₀) hΦ_fit)
  choose C_A hCA hbd_A using hmul_A
  let C_cr : ℝ := ∑ j : Fin M.H.dim, ∑ l : Fin 2, C_dΦ l * C_pbW * (1 + ∑ j' : Fin M.H.dim, C_A l j j')
  let C_loc : ℝ := C_ell * (C_pbU + C_cr) + 1
  have hCcr_nn : 0 ≤ C_cr := Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ =>
    mul_nonneg (mul_nonneg (hCdΦ l).le hCpbW.le) (add_nonneg zero_le_one (Finset.sum_nonneg fun j' _ => (hCA l j j').le))
  have hCloc : 0 < C_loc := add_pos_of_nonneg_of_pos (mul_nonneg hCell.le (add_nonneg hCpbU.le hCcr_nn)) zero_lt_one
  refine ⟨Ω, B, V_x, Ψ, Φ, C_loc, hΩo, hBo, hy₀B, hBrc, hVxo, hCloc,
    fun r => (hΨ_sm r).mono hΩ_Y₀, hΨ_inv_Ω, hΨ_maps, fun w hw => ?_⟩
  have hw_cd : ∀ j, ContDiffOn ℝ ∞ (fun x => M.H.source w ic j (Φ x)) U₀ := fun j =>
    (smoothDirection_contDiffOn hw M.H ic j).comp (contDiffOn_infty.2 hΦ_sm)
      (fun x hx => (core_relCompact_chartDomain M.H ic).2 (subset_closure hx.2))
  have hv_sobU : IsChartSobolevVec U_x k p' (fun x j => M.H.source w ic j (Φ x)) := fun j =>
    (isChartSobolev_of_contDiffOn hU₀_open hUxo hUx_rc hp
      ((hw_cd j).of_le (WithTop.coe_le_coe.mpr le_top))).1
  have hv_sobV : IsChartSobolevVec V_x k p' (fun x j => M.H.source w ic j (Φ x)) := fun j =>
    (ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange.chartSobolevNorm_restrict_le hUxo hVxo (hVx_Wx.trans hWx_Ux) hp (hv_sobU j)).1
  refine ⟨hv_sobV, fun j => ?_, ?_⟩
  · filter_upwards [ae_restrict_mem hBo.measurableSet] with y hyB
    rw [Matrix.one_mulVec]
    exact congrArg (M.H.source w ic j) (hΦΨ y (hΩ_Y₀ (hBrc.2 (subset_closure hyB)))).symm
  · choose G hG using hv_sobU
    have hell_w := hell (fun x j => M.H.source w ic j (Φ x)) G hG
    have hG_ae := fun j => chart_weakDeriv_ae_fderiv hU₀_open hUxo hUx_U₀ hWx_Ux hk (hw_cd j) (hG j)
    have hlow := fun j => smooth_source_low_bound M.H (k := k) hp1 hw ic j
    have hU_bd : chartSobolevNormVec U_x (k - 1) p' (fun x j => M.H.source w ic j (Φ x)) ≤
        C_pbU * M.H.norm (k - 1) p (M.H.source w) := by
      have hres : ∀ j, IsChartSobolev V_pbU (k - 1) p' (M.H.source w ic j) ∧
          chartSobolevNorm V_pbU (k - 1) p' (M.H.source w ic j) ≤
            chartSobolevNorm (M.H.core ic) (k - 1) p' (M.H.source w ic j) := fun j =>
        ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange.chartSobolevNorm_restrict_le (M.H.isOpen ic) hVpbUo (subset_closure.trans hVpbU_rc.2) hp (hlow j).1
      have h1 := (hpbU (fun y j => M.H.source w ic j y) (fun j => (hres j).1)).2
      have h2 : chartSobolevNormVec V_pbU (k - 1) p' (fun y j => M.H.source w ic j y) ≤
          M.H.norm (k - 1) p (M.H.source w) :=
        (Finset.sum_le_sum fun j _ => (hres j).2).trans
          (Finset.single_le_sum (f := fun i₁ => ∑ j₁, chartSobolevNorm (M.H.core i₁) (k - 1) p' (M.H.source w i₁ j₁))
            (fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ ic))
      exact h1.trans (mul_le_mul_of_nonneg_left h2 hCpbU.le)
    have hcr_bd : chartSobolevNormVec W_x (k - 1) p'
          (fun x j => G j (1, 0) x + (jMat M ic (Φ x)).mulVec (fun l => G l (0, 1) x) j) ≤
        C_cr * (M.H.norm (k - 1) p (M.H.source w) + formNorm M.H k p (linearizedDbar c w)) := by
      have hN_nn : 0 ≤ M.H.norm (k - 1) p (M.H.source w) :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
      have hF_nn : 0 ≤ formNorm M.H k p (linearizedDbar c w) := by
        unfold formNorm Cover.norm
        exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
      dsimp only [C_cr]
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ => ?_
      have hterm_l : ∀ l : Fin 2, IsChartSobolev W_x (k - 1) p'
            (fun x => (2 * fderiv ℝ Φ x (planeDir 0) l) *
              (M.H.target (linearizedDbar c w) l ic j (Φ x) -
                ∑ j' : Fin M.H.dim, dbarLinA M c ic l j j' (Φ x) * M.H.source w ic j' (Φ x))) ∧
          chartSobolevNorm W_x (k - 1) p'
            (fun x => (2 * fderiv ℝ Φ x (planeDir 0) l) *
              (M.H.target (linearizedDbar c w) l ic j (Φ x) -
                ∑ j' : Fin M.H.dim, dbarLinA M c ic l j j' (Φ x) * M.H.source w ic j' (Φ x))) ≤
            C_dΦ l * C_pbW * (1 + ∑ j' : Fin M.H.dim, C_A l j j') *
              (M.H.norm (k - 1) p (M.H.source w) + formNorm M.H k p (linearizedDbar c w)) := fun l => by
        have ht_sob := smoothForm_sobolev (linearizedDbar_smoothForm M c hw) M.H k hp1
        have hpb_t := hpbW_sc _ (ht_sob.2 l ic j)
        have ht_le : chartSobolevNorm (M.H.core ic) (k - 1) p' (M.H.target (linearizedDbar c w) l ic j) ≤
            formNorm M.H k p (linearizedDbar c w) := by
          unfold formNorm Cover.norm
          exact (Finset.single_le_sum (f := fun j₁ => chartSobolevNorm (M.H.core ic) (k - 1) p' (M.H.target (linearizedDbar c w) l ic j₁))
            (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ j)).trans <|
            (Finset.single_le_sum (f := fun i₁ => ∑ j₁, chartSobolevNorm (M.H.core i₁) (k - 1) p' (M.H.target (linearizedDbar c w) l i₁ j₁))
              (fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ ic)).trans <|
              Finset.single_le_sum (f := fun l₁ => ∑ i₁, ∑ j₁, chartSobolevNorm (M.H.core i₁) (k - 1) p' (M.H.target (linearizedDbar c w) l₁ i₁ j₁))
                (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ l)
        have hA_term : ∀ j' : Fin M.H.dim, IsChartSobolev W_x (k - 1) p'
              (fun x => dbarLinA M c ic l j j' (Φ x) * M.H.source w ic j' (Φ x)) ∧
            chartSobolevNorm W_x (k - 1) p'
              (fun x => dbarLinA M c ic l j j' (Φ x) * M.H.source w ic j' (Φ x)) ≤
              C_A l j j' * C_pbW * M.H.norm (k - 1) p (M.H.source w) := fun j' => by
          have hp_s := hpbW_sc _ (hlow j').1
          have hm := hbd_A l j j' _ hp_s.1
          refine ⟨hm.1, hm.2.trans ?_⟩
          have h1 := hp_s.2.trans (mul_le_mul_of_nonneg_left (hlow j').2 hCpbW.le)
          exact (mul_le_mul_of_nonneg_left h1 (hCA l j j').le).trans (le_of_eq (by ring))
        have hA_sum := chartSobolev_sum Finset.univ hWxo hp (fun j' _ => (hA_term j').1)
        have hsub := chartSobolev_sub hWxo hp hpb_t.1 hA_sum.1
        have hmul := hbd_dΦ l _ hsub.1
        refine ⟨hmul.1, hmul.2.trans ?_⟩
        have hA_le : ∑ j' : Fin M.H.dim, chartSobolevNorm W_x (k - 1) p'
              (fun x => dbarLinA M c ic l j j' (Φ x) * M.H.source w ic j' (Φ x)) ≤
            C_pbW * (∑ j' : Fin M.H.dim, C_A l j j') * M.H.norm (k - 1) p (M.H.source w) := by
          calc _ ≤ ∑ j' : Fin M.H.dim, C_A l j j' * C_pbW * M.H.norm (k - 1) p (M.H.source w) :=
                Finset.sum_le_sum fun j' _ => (hA_term j').2
            _ = C_pbW * (∑ j' : Fin M.H.dim, C_A l j j') * M.H.norm (k - 1) p (M.H.source w) := by
                rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
        have hinner : chartSobolevNorm W_x (k - 1) p'
              (fun x => M.H.target (linearizedDbar c w) l ic j (Φ x) -
                ∑ j' : Fin M.H.dim, dbarLinA M c ic l j j' (Φ x) * M.H.source w ic j' (Φ x)) ≤
            C_pbW * (1 + ∑ j' : Fin M.H.dim, C_A l j j') *
              (M.H.norm (k - 1) p (M.H.source w) + formNorm M.H k p (linearizedDbar c w)) := by
          have h1 := hsub.2.trans (add_le_add (hpb_t.2.trans (mul_le_mul_of_nonneg_left ht_le hCpbW.le))
            (hA_sum.2.trans hA_le))
          have hCA_nn : 0 ≤ ∑ j' : Fin M.H.dim, C_A l j j' := Finset.sum_nonneg fun j' _ => (hCA l j j').le
          nlinarith [mul_nonneg hCpbW.le hN_nn, mul_nonneg hCpbW.le (mul_nonneg hCA_nn hF_nn)]
        exact (mul_le_mul_of_nonneg_left hinner (hCdΦ l).le).trans (le_of_eq (by ring))
      have hsum_l := chartSobolev_sum Finset.univ hWxo hp (fun l _ => (hterm_l l).1)
      have hae_cr : (fun x => G j (1, 0) x + (jMat M ic (Φ x)).mulVec (fun l => G l (0, 1) x) j) =ᵐ[volume.restrict W_x]
          (fun x => ∑ l : Fin 2, (2 * fderiv ℝ Φ x (planeDir 0) l) *
            (M.H.target (linearizedDbar c w) l ic j (Φ x) -
              ∑ j' : Fin M.H.dim, dbarLinA M c ic l j j' (Φ x) * M.H.source w ic j' (Φ x))) := by
        have hall : ∀ᵐ x ∂volume.restrict W_x, ∀ j', G j' (0, 1) x = fderiv ℝ (fun x' => M.H.source w ic j' (Φ x')) x (planeDir 1) :=
          ae_all_iff.2 fun j' => (hG_ae j').2
        filter_upwards [ae_restrict_mem hWxo.measurableSet, (hG_ae j).1, hall] with x hxW h0 h1
        rw [h0, show (fun l => G l (0, 1) x) = fun j' => fderiv ℝ (fun x' => M.H.source w ic j' (Φ x')) x (planeDir 1) from funext h1]
        have hxU₀ := hUx_U₀ (hWx_Ux hxW)
        exact holo_chart_crOp_smooth M c ic z₀ hxU₀.1.1 hxU₀.1.2 hxU₀.2 hw j
      dsimp only
      rw [← (chartCalculus.1 W_x hWxo (k - 1) p' hp _ _ hae_cr.symm hsum_l.1).2.2]
      refine hsum_l.2.trans ?_
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun l _ => (hterm_l l).2
    have hN_nn : 0 ≤ M.H.norm (k - 1) p (M.H.source w) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
    have hF_nn : 0 ≤ formNorm M.H k p (linearizedDbar c w) := by
      unfold formNorm Cover.norm
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
    calc chartSobolevNormVec V_x k p' (fun x j => M.H.source w ic j (Φ x))
        ≤ C_ell * (C_pbU * M.H.norm (k - 1) p (M.H.source w) +
            C_cr * (M.H.norm (k - 1) p (M.H.source w) + formNorm M.H k p (linearizedDbar c w))) :=
          hell_w.trans (mul_le_mul_of_nonneg_left (add_le_add hU_bd hcr_bd) hCell.le)
      _ ≤ C_loc * (M.H.norm (k - 1) p (M.H.source w) + formNorm M.H k p (linearizedDbar c w)) := by
          dsimp only [C_loc]
          nlinarith [mul_nonneg hCell.le (mul_nonneg hCpbU.le hF_nn)]

end ImplicitAtlas.Impl.Full.GW.CokernelComparison

end
