import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange.LinearizedDbar
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange.LinearizedPert

/-!
Pointwise identification of `M.H.target (M.η (fderiv ℝ f.F f.center (u, 0)))` and its
pullback to holomorphic charts on `a.domain.curve.N`:
1. `targetEvalCLM`: pointwise evaluation `w ↦ M.H.target (M.η w) l ic j y` is a CLM on `M.Y`.
2. `target_fderiv_eq`: identifies `M.H.target (M.η (fderiv ℝ f.F f.center (u, 0))) l ic j y`
   with the sum of `hasDerivAt_rawDbar` and the linearized perturbation terms.
3. `holo_chart_crOp_eq`: in a holomorphic chart `Φ = M.H.coord ic ∘ (chartAt ℂ z₀).symm ∘ complexOfPlane`,
   `∂₀ v_j + (jMat ∘ Φ) · ∂₁ v = 2 ∑_l (∂₀ Φ)_l * (target_deriv - dbarLinA·w - pert_deriv)`.
-/

noncomputable section

set_option maxHeartbeats 800000

open scoped Manifold ContDiff ENNReal Topology BigOperators
open Set Filter Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityHighOrder
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Dbar
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Pert.HoloJet
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Pert.LocalPert

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange

section LinearizedId

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  {a : ThickenedMap J β α} {k : ℕ} {p : ℝ}

/-- Pointwise evaluation `w ↦ M.H.target (M.η w) l ic j y` is a continuous linear functional
on `M.Y` for any `y ∈ M.H.core ic`. -/
theorem exists_targetEvalCLM (M : Model a k p) (l : Fin 2) (ic : Fin M.H.count) (j : Fin M.H.dim)
    {y : PlaneCoord} (hy : y ∈ M.H.core ic) :
    ∃ ev : M.Y →L[ℝ] ℝ, ∀ w : M.Y, ev w = M.H.target (M.η w) l ic j y := by
  obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.1 (M.H.isOpen ic) y hy
  set ε := ρ / 2
  have hε : 0 < ε := half_pos hρ
  have hcl : closedBall y ε ⊆ M.H.core ic := (closedBall_subset_ball (half_lt_self hρ)).trans hsub
  have hrc : IsChartRelCompact (ball y ε) (M.H.core ic) :=
    ⟨(isCompact_closedBall y ε).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall,
      closure_ball_subset_closedBall.trans hcl⟩
  obtain ⟨C, hC, hEst⟩ :=
    EL.Impl.SobolevChartEmbedding.InteriorEstimate.interiorChartEstimate
      (M.H.core ic) (M.H.isOpen ic) (k - 1) 0 (ENNReal.ofReal p) (Coords.sobolevExponent M)
      (pointwise_pred M) (ball y ε) isOpen_ball hrc
  have hnn : ∀ (l' : Fin 2) (i' : Fin M.H.count) (F : PlaneCoord → ℝ),
      0 ≤ chartSobolevNorm (M.H.core i') (k - 1) (ENNReal.ofReal p) F := fun _ _ _ => by
    unfold chartSobolevNorm; exact ENNReal.toReal_nonneg
  refine ⟨LinearMap.mkContinuous
    { toFun := fun w => M.H.target (M.η w) l ic j y
      map_add' := fun w₁ w₂ => by
        dsimp only; unfold Cover.target; rw [map_add]
        exact Impl.components_add M.H (fun z => M.η w₁ z _) (fun z => M.η w₂ z _) ic j y
      map_smul' := fun r w => by
        dsimp only [RingHom.id_apply]; unfold Cover.target; rw [_root_.map_smul]
        exact Impl.components_smul M.H r (fun z => M.η w z _) ic j y }
    C (fun w => ?_), fun _ => rfl⟩
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  have ht := ((M.target (M.η w)).1 ⟨w, rfl⟩).2 l ic j
  have hc0 : ContDiffOn ℝ (0 : ℕ) (M.H.target (M.η w) l ic j) (M.H.core ic) := by
    exact_mod_cast contDiffOn_zero.2 ht.2
  have hb := (hEst _ ht.1 hc0 y (subset_closure (mem_ball_self hε))).1
  have hle : chartSobolevNorm (M.H.core ic) (k - 1) (ENNReal.ofReal p)
      (M.H.target (M.η w) l ic j) ≤ ‖w‖ := by
    rw [M.tnorm w]
    have h1 : chartSobolevNorm (M.H.core ic) (k - 1) (ENNReal.ofReal p)
        (M.H.target (M.η w) l ic j) ≤ M.H.norm (k - 1) p (M.H.target (M.η w) l) := by
      unfold Cover.norm
      exact (Finset.single_le_sum (fun _ _ => hnn l ic _) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (fun i' _ => Finset.sum_nonneg fun _ _ => hnn l i' _)
          (Finset.mem_univ ic))
    have h2 : M.H.norm (k - 1) p (M.H.target (M.η w) l) ≤
        ∑ l' : Fin 2, M.H.norm (k - 1) p (M.H.target (M.η w) l') :=
      Finset.single_le_sum (f := fun l' => M.H.norm (k - 1) p (M.H.target (M.η w) l'))
        (fun l' _ => Finset.sum_nonneg fun i' _ => Finset.sum_nonneg fun _ _ => hnn l' i' _)
        (Finset.mem_univ l)
    exact h1.trans h2
  exact hb.trans (mul_le_mul_of_nonneg_left hle hC.le)

/-- Pointwise formula for `M.H.target (M.η (fderiv ℝ f.F f.center (u, 0))) l ic j y`. -/
theorem target_fderiv_eq (M : Model a k p) (f : Chart M) (u : M.U)
    (l : Fin 2) (ic : Fin M.H.count) (j : Fin M.H.dim)
    {y : PlaneCoord} (hy : y ∈ M.H.core ic)
    (hpert_diff : ∀ i : ι, DifferentiableAt ℝ
      (fun s : ℝ => pertComp f.toCoordinates f.φ i (a.param i) l ic j (s • u) y) 0) :
    M.H.target (M.η (fderiv ℝ f.F f.center (u, 0))) l ic j y =
      (1 / 2 : ℝ) * (fderiv ℝ (M.H.source (M.ξ u) ic j) y (planeDir l) +
        ∑ m : Fin 2, jDomChart M ic l y m *
          ∑ j' : Fin M.H.dim, jMat M ic y j j' *
            fderiv ℝ (M.H.source (M.ξ u) ic j') y (planeDir m)) +
      (∑ j' : Fin M.H.dim, dbarLinA M f.toCoordinates ic l j j' y * M.H.source (M.ξ u) ic j' y) +
      ∑ i : ι, deriv (fun s : ℝ => pertComp f.toCoordinates f.φ i (a.param i) l ic j (s • u) y) 0 := by
  obtain ⟨ev, hev⟩ := exists_targetEvalCLM M l ic j hy
  have hF_diff : HasFDerivAt f.F (fderiv ℝ f.F f.center) f.center := by
    have hmem : f.center ∈ f.radius ×ˢ (Set.univ : Set M.E) := ⟨f.zero_mem, trivial⟩
    have hopen : IsOpen (f.radius ×ˢ (Set.univ : Set M.E)) := f.isOpen.prod isOpen_univ
    exact ((f.differentiable.contDiffAt (hopen.mem_nhds hmem)).differentiableAt le_rfl).hasFDerivAt
  have hline : HasDerivAt (fun s : ℝ => (s • u, f.center.2)) (u, (0 : M.E)) (0 : ℝ) := by
    have h1 : HasDerivAt (fun s : ℝ => s • u) u (0 : ℝ) := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const u
    exact h1.prod (hasDerivAt_const (0 : ℝ) f.center.2)
  have hcomp : HasDerivAt (fun s : ℝ => ev (f.F (s • u, f.center.2)))
      (ev (fderiv ℝ f.F f.center (u, 0))) (0 : ℝ) := by
    have h0 : ((0 : ℝ) • u, f.center.2) = f.center := by simp [Chart.center]
    have hF0 : HasFDerivAt (ev ∘ f.F) (ev.comp (fderiv ℝ f.F f.center)) ((0 : ℝ) • u, f.center.2) := by
      rw [h0]; exact ev.hasFDerivAt.comp f.center hF_diff
    simpa [Function.comp_def] using hF0.comp_hasDerivAt (0 : ℝ) hline
  have heq_nhds : (fun s : ℝ => ev (f.F (s • u, f.center.2))) =ᶠ[𝓝 (0 : ℝ)]
      fun s : ℝ => M.H.target (rawDbar f.toCoordinates (s • u)) l ic j y +
        ∑ i : ι, pertComp f.toCoordinates f.φ i (a.param i) l ic j (s • u) y := by
    have hs_rad : ∀ᶠ s : ℝ in 𝓝 (0 : ℝ), s • u ∈ f.radius :=
      (continuous_id.smul continuous_const).continuousAt.preimage_mem_nhds
        (by simpa [zero_smul] using f.isOpen.mem_nhds f.zero_mem)
    filter_upwards [hs_rad] with s hs
    rw [hev, f.equation (s • u, f.center.2) hs]
    have hcoeff : M.coeff f.center.2 = a.param := by
      simp [Chart.center]
    unfold raw GW.residual pertComp rawDbar Cover.target Cover.components
    simp only [hcoeff, Pi.add_apply, Finset.sum_apply, map_add, map_sum]
    rfl
  have hy_fit : y ∈ coverFitSet M.H ic := ⟨(M.H.compact ic).2 (subset_closure hy), M.H.fits ic y (subset_closure hy)⟩
  have hd_dbar := hasDerivAt_rawDbar M f.toCoordinates ic u l j hy_fit
  have hd_pert : HasDerivAt
      (fun s : ℝ => ∑ i : ι, pertComp f.toCoordinates f.φ i (a.param i) l ic j (s • u) y)
      (∑ i : ι, deriv (fun s : ℝ => pertComp f.toCoordinates f.φ i (a.param i) l ic j (s • u) y) 0) 0 :=
    HasDerivAt.sum fun i _ => (hpert_diff i).hasDerivAt
  have hd_rhs := hd_dbar.add hd_pert
  rw [← hev]
  exact (hcomp.congr_of_eventuallyEq heq_nhds.symm).unique hd_rhs

/-- Holomorphic transition `Φ(x) = M.H.coord ic ((chartAt ℂ z₀).symm (complexOfPlane x))`
satisfies `∂₁ Φ(x) = ∑_l (∂₀ Φ(x))_l • jDomChart M ic l (Φ x)`. -/
theorem holo_chart_jDom_eq (M : Model a k p) (ic : Fin M.H.count) (z₀ : a.domain.curve.N)
    {x : PlaneCoord} (hx_tgt : complexOfPlane x ∈ (chartAt ℂ z₀).target)
    (hx_src : (chartAt ℂ z₀).symm (complexOfPlane x) ∈ (M.H.coord ic).source) :
    let Φ : PlaneCoord → PlaneCoord :=
      fun x' => M.H.coord ic ((chartAt ℂ z₀).symm (complexOfPlane x'))
    fderiv ℝ Φ x (planeDir 1) =
      ∑ l : Fin 2, (fderiv ℝ Φ x (planeDir 0)) l • jDomChart M ic l (Φ x) := by
  letI : IsManifold 𝓘(ℂ, ℂ) ω a.domain.curve.N := a.domain.curve.surface.analytic
  letI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  intro Φ
  set w : ℂ := complexOfPlane x
  set z : a.domain.curve.N := (chartAt ℂ z₀).symm w
  have hz_ch : z ∈ (chartAt ℂ z₀).source := (chartAt ℂ z₀).map_target hx_tgt
  have hmd_symm_C : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (chartAt ℂ z₀).symm w :=
    ((contMDiffOn_chart_symm (I := 𝓘(ℂ, ℂ)) (n := ω) (x := z₀)).mdifferentiableOn
      (by simp)).mdifferentiableAt ((chartAt ℂ z₀).open_target.mem_nhds hx_tgt)
  have hmd_symm_R : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ z₀).symm w :=
    ((contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (n := ∞) (x := z₀)).mdifferentiableOn
      (by simp)).mdifferentiableAt ((chartAt ℂ z₀).open_target.mem_nhds hx_tgt)
  have hmd_ic : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (M.H.coord ic) z :=
    ((M.H.smooth ic).mdifferentiableOn (by simp)).mdifferentiableAt
      ((M.H.coord ic).open_source.mem_nhds hx_src)
  have hmd_ic_inv : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord ic).symm (Φ x) :=
    ((M.H.inv ic).mdifferentiableOn (by simp)).mdifferentiableAt
      ((M.H.coord ic).open_target.mem_nhds ((M.H.coord ic).map_source hx_src))
  -- `mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ z₀).symm w` commutes with `Complex.I * ·`
  have hI_lin : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ z₀).symm w (Complex.I : ℂ) =
      a.domain.curve.surface.j z (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ z₀).symm w (1 : ℂ)) := by
    have hC_eq : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ z₀).symm w =
        (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (chartAt ℂ z₀).symm w).restrictScalars ℝ := by
      have hfdC := hmd_symm_C.hasMFDerivAt
      have hmfR : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ z₀).symm w
          ((mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (chartAt ℂ z₀).symm w).restrictScalars ℝ) :=
        ⟨hmd_symm_R.continuousAt, hfdC.2.restrictScalars ℝ⟩
      exact hmfR.mfderiv
    rw [hC_eq, AN.NormalizingSurface.j_apply]
    have h1 : (Complex.I : ℂ) = Complex.I • (1 : ℂ) := by simp
    conv_lhs => rw [h1]
    exact (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (chartAt ℂ z₀).symm w).map_smul Complex.I (1 : ℂ)
  have hΦ_dir : ∀ d : Fin 2, fderiv ℝ Φ x (planeDir d) =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (M.H.coord ic) z
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ z₀).symm w (complexOfPlane (planeDir d))) := fun d => by
    rw [← mfderiv_eq_fderiv]
    have hcomp1 := mfderiv_comp (I := 𝓘(ℝ, PlaneCoord)) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, PlaneCoord)) x
      (hmd_ic.comp w hmd_symm_R) complexOfPlaneCLM.mdifferentiableAt
    have hcomp2 := mfderiv_comp (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, PlaneCoord)) w
      hmd_ic hmd_symm_R
    have hclm : mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) complexOfPlaneCLM x = complexOfPlaneCLM := by
      rw [mfderiv_eq_fderiv]; exact complexOfPlaneCLM.fderiv
    change mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord)
      ((M.H.coord ic ∘ (chartAt ℂ z₀).toPartialEquiv.2) ∘ complexOfPlaneCLM) x (planeDir d) = _
    rw [hcomp1]
    change (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (M.H.coord ic ∘ (chartAt ℂ z₀).toPartialEquiv.2) w)
      ((mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) complexOfPlaneCLM x) (planeDir d)) = _
    rw [hclm, hcomp2]
    rfl
  have hc0 : complexOfPlane (planeDir 0) = 1 := by
    apply Complex.ext <;> simp [complexOfPlane, complexOfPlaneCLM, planeDir]
  have hc1 : complexOfPlane (planeDir 1) = Complex.I := by
    apply Complex.ext <;> simp [complexOfPlane, complexOfPlaneCLM, planeDir]
  have hinv_z : (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord ic).symm (Φ x)).comp
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (M.H.coord ic) z) = ContinuousLinearMap.id ℝ _ := by
    have hc := mfderiv_comp z hmd_ic_inv hmd_ic
    have hev : ((M.H.coord ic).symm ∘ M.H.coord ic) =ᶠ[𝓝 z] id :=
      Filter.eventually_of_mem ((M.H.coord ic).open_source.mem_nhds hx_src) fun z' hz' =>
        (M.H.coord ic).left_inv hz'
    change (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord ic).symm ((M.H.coord ic).toPartialEquiv.1 z)).comp
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (M.H.coord ic).toPartialEquiv.1 z) = _
    rw [← hc]
    exact hev.mfderiv_eq.trans (mfderiv_id (I := 𝓘(ℝ, ℂ)))
  have hdec0 : fderiv ℝ Φ x (planeDir 0) =
      ∑ l : Fin 2, (fderiv ℝ Φ x (planeDir 0)) l • planeDir l := by
    ext k'; fin_cases k' <;> simp [Fin.sum_univ_two, planeDir]
  have hrec0 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ z₀).symm w (1 : ℂ) =
      mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord ic).symm (Φ x) (fderiv ℝ Φ x (planeDir 0)) := by
    rw [hΦ_dir 0, hc0]
    exact (DFunLike.congr_fun hinv_z _).symm
  rw [hΦ_dir 1, hc1, hI_lin, hrec0]
  conv_lhs => rw [hdec0, map_sum]
  simp only [map_smul, AN.NormalizingSurface.j_apply, Finset.mul_sum, map_sum]
  have hsymm_eq : (M.H.coord ic).symm (Φ x) = z := (M.H.coord ic).left_inv hx_src
  refine Finset.sum_congr rfl fun l _ => ?_
  dsimp only [jDomChart]
  rw [hsymm_eq, AN.NormalizingSurface.j_apply]
  have hmul : ∀ (r : ℝ) (v : ℂ), Complex.I * (r • v) = r • (Complex.I * v) := fun r v => by
    rw [Complex.real_smul, Complex.real_smul]; ring
  rw [hmul, map_smul]

/-- In a holomorphic chart `Φ = M.H.coord ic ∘ (chartAt ℂ z₀).symm ∘ complexOfPlane`, the
Cauchy-Riemann operator `∂₀ v_j + (jMat ∘ Φ) · ∂₁ v` equals `2 ∑_l (∂₀ Φ)_l * (target - linA - pert)`. -/
theorem holo_chart_crOp_eq (M : Model a k p) (f : Chart M) (u : M.U)
    (ic : Fin M.H.count) (j : Fin M.H.dim) (z₀ : a.domain.curve.N)
    {x : PlaneCoord} (hx_tgt : complexOfPlane x ∈ (chartAt ℂ z₀).target)
    (hx_src : (chartAt ℂ z₀).symm (complexOfPlane x) ∈ (M.H.coord ic).source)
    (hΦ_core : M.H.coord ic ((chartAt ℂ z₀).symm (complexOfPlane x)) ∈ M.H.core ic)
    (hpert_diff : ∀ l : Fin 2, ∀ i : ι, DifferentiableAt ℝ
      (fun s : ℝ => pertComp f.toCoordinates f.φ i (a.param i) l ic j (s • u)
        (M.H.coord ic ((chartAt ℂ z₀).symm (complexOfPlane x)))) 0) :
    let Φ : PlaneCoord → PlaneCoord :=
      fun x' => M.H.coord ic ((chartAt ℂ z₀).symm (complexOfPlane x'))
    fderiv ℝ (fun x' => M.H.source (M.ξ u) ic j (Φ x')) x (planeDir 0) +
      ∑ j' : Fin M.H.dim, jMat M ic (Φ x) j j' *
        fderiv ℝ (fun x' => M.H.source (M.ξ u) ic j' (Φ x')) x (planeDir 1) =
    2 * ∑ l : Fin 2, (fderiv ℝ Φ x (planeDir 0)) l *
      (M.H.target (M.η (fderiv ℝ f.F f.center (u, 0))) l ic j (Φ x) -
        (∑ j' : Fin M.H.dim, dbarLinA M f.toCoordinates ic l j j' (Φ x) *
          M.H.source (M.ξ u) ic j' (Φ x)) -
        ∑ i : ι, deriv (fun s : ℝ =>
          pertComp f.toCoordinates f.φ i (a.param i) l ic j (s • u) (Φ x)) 0) := by
  letI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  intro Φ
  have hΦ_diff : DifferentiableAt ℝ Φ x := by
    have h1 : ContMDiffAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (fun x' => (chartAt ℂ z₀).symm (complexOfPlane x')) x :=
      ((contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (n := ∞) (x := z₀)).contMDiffAt
        ((chartAt ℂ z₀).open_target.mem_nhds hx_tgt)).comp x complexOfPlaneCLM.contDiff.contMDiff.contMDiffAt
    have h2 : ContMDiffAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord) ∞ Φ x :=
      ((M.H.smooth ic).contMDiffAt ((M.H.coord ic).open_source.mem_nhds hx_src)).comp x h1
    exact (contMDiffAt_iff_contDiffAt.1 h2).differentiableAt (by simp)
  have hy_fit : Φ x ∈ coverFitSet M.H ic :=
    ⟨(M.H.compact ic).2 (subset_closure hΦ_core), M.H.fits ic (Φ x) (subset_closure hΦ_core)⟩
  have hw_diff : ∀ j' : Fin M.H.dim, DifferentiableAt ℝ (M.H.source (M.ξ u) ic j') (Φ x) := fun j' =>
    ((contDiffOn_source_fitSet M u ic j').contDiffAt
      ((isOpen_coverFitSet M.H ic).mem_nhds hy_fit)).differentiableAt le_rfl
  have hchain : ∀ (j' : Fin M.H.dim) (d : Fin 2),
      fderiv ℝ (fun x' => M.H.source (M.ξ u) ic j' (Φ x')) x (planeDir d) =
        fderiv ℝ (M.H.source (M.ξ u) ic j') (Φ x) (fderiv ℝ Φ x (planeDir d)) := fun j' d => by
    have hc := (hw_diff j').hasFDerivAt.comp x hΦ_diff.hasFDerivAt
    exact congrArg (fun L => L (planeDir d)) hc.fderiv
  have hdec0 : fderiv ℝ Φ x (planeDir 0) =
      ∑ l : Fin 2, (fderiv ℝ Φ x (planeDir 0)) l • planeDir l := by
    ext k'; fin_cases k' <;> simp [Fin.sum_univ_two, planeDir]
  have hdec_jDom : ∀ l : Fin 2, jDomChart M ic l (Φ x) =
      ∑ m : Fin 2, jDomChart M ic l (Φ x) m • planeDir m := fun l => by
    ext k'; fin_cases k' <;> simp [Fin.sum_univ_two, planeDir]
  have h1 : fderiv ℝ (fun x' => M.H.source (M.ξ u) ic j (Φ x')) x (planeDir 0) =
      ∑ l : Fin 2, (fderiv ℝ Φ x (planeDir 0)) l *
        fderiv ℝ (M.H.source (M.ξ u) ic j) (Φ x) (planeDir l) := by
    rw [hchain j 0]; conv_lhs => rw [hdec0, map_sum]; simp only [map_smul, smul_eq_mul]
  have h2 : ∑ j' : Fin M.H.dim, jMat M ic (Φ x) j j' *
        fderiv ℝ (fun x' => M.H.source (M.ξ u) ic j' (Φ x')) x (planeDir 1) =
      ∑ l : Fin 2, (fderiv ℝ Φ x (planeDir 0)) l *
        (∑ m : Fin 2, jDomChart M ic l (Φ x) m *
          ∑ j' : Fin M.H.dim, jMat M ic (Φ x) j j' *
            fderiv ℝ (M.H.source (M.ξ u) ic j') (Φ x) (planeDir m)) := by
    have hj := holo_chart_jDom_eq M ic z₀ hx_tgt hx_src
    have hinner : ∀ j' : Fin M.H.dim,
        fderiv ℝ (fun x' => M.H.source (M.ξ u) ic j' (Φ x')) x (planeDir 1) =
          ∑ l : Fin 2, (fderiv ℝ Φ x (planeDir 0)) l *
            ∑ m : Fin 2, jDomChart M ic l (Φ x) m *
              fderiv ℝ (M.H.source (M.ξ u) ic j') (Φ x) (planeDir m) := fun j' => by
      rw [hchain j' 1, hj, map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_smul, smul_eq_mul]; congr 1
      conv_lhs => rw [hdec_jDom l, map_sum]; simp only [map_smul, smul_eq_mul]
    simp_rw [hinner, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    refine Finset.sum_congr rfl fun j' _ => by ring
  have hsub : ∀ l : Fin 2,
      M.H.target (M.η (fderiv ℝ f.F f.center (u, 0))) l ic j (Φ x) -
        (∑ j' : Fin M.H.dim, dbarLinA M f.toCoordinates ic l j j' (Φ x) *
          M.H.source (M.ξ u) ic j' (Φ x)) -
        (∑ i : ι, deriv (fun s : ℝ =>
          pertComp f.toCoordinates f.φ i (a.param i) l ic j (s • u) (Φ x)) 0) =
      (1 / 2 : ℝ) * (fderiv ℝ (M.H.source (M.ξ u) ic j) (Φ x) (planeDir l) +
        ∑ m : Fin 2, jDomChart M ic l (Φ x) m *
          ∑ j' : Fin M.H.dim, jMat M ic (Φ x) j j' *
            fderiv ℝ (M.H.source (M.ξ u) ic j') (Φ x) (planeDir m)) := fun l => by
    rw [target_fderiv_eq M f u l ic j hΦ_core (hpert_diff l)]; ring
  simp_rw [hsub]
  rw [h1, h2, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => by ring

end LinearizedId

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange
