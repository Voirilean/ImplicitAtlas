import ImplicitAtlas.Specs.Full.GW.AtlasRegularityStages
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Representative.Basic
import ImplicitAtlas.Impl.Full.EL.SobolevChartEmbedding.InteriorEstimate
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up.SmoothSobolev

/-!
Source `C¹` regularity, continuous pointwise target evaluation, `raw` ray differentiation,
and `(0,1)`-form uniqueness for `XT3_GW_REG_CHANGE_UP`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up

open MeasureTheory Set Filter Topology
open scoped Manifold ContDiff ENNReal
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.InteriorEstimate
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Representative

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  {a : ThickenedMap J β α}

/-- Open chart domain in `PlaneCoord` where `a.u ∘ ν ∘ (H.coord i).symm` stays inside
`chartAt V (H.center i)`. Contains `closure (H.core i)` by `H.compact` and `H.fits`. -/
def chartDomain (H : Cover a) (i : Fin H.count) : Set PlaneCoord :=
  (H.coord i).target ∩
    (H.coord i).symm ⁻¹' ((a.u ∘ a.domain.curve.ν) ⁻¹' (chartAt V (H.center i)).source)

theorem isOpen_chartDomain (H : Cover a) (i : Fin H.count) : IsOpen (chartDomain H i) := by
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  haveI : IsManifold 𝓘(ℝ, V) ∞ X := W.symp.manifold
  exact (H.coord i).continuousOn_symm.isOpen_inter_preimage (H.coord i).open_target
    ((chartAt V (H.center i)).open_source.preimage a.smooth.continuous)

theorem closure_core_subset_chartDomain (H : Cover a) (i : Fin H.count) :
    closure (H.core i) ⊆ chartDomain H i :=
  fun y hy => ⟨(H.compact i).2 hy, H.fits i y hy⟩

theorem core_subset_chartDomain (H : Cover a) (i : Fin H.count) :
    H.core i ⊆ chartDomain H i :=
  subset_closure.trans (closure_core_subset_chartDomain H i)

theorem model_one_lt_p {k : ℕ} {p : ℝ} (M : Model a k p) : 1 < p := M.order.1

theorem model_isSobolevExponent {k : ℕ} {p : ℝ} (M : Model a k p) :
    IsSobolevExponent (ENNReal.ofReal p) := by
  have hp : 1 < p := M.order.1
  refine ⟨?_, ENNReal.ofReal_lt_top⟩
  rw [← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hp

theorem model_pointwise_source {k : ℕ} {p : ℝ} (M : Model a k p) :
    ChartSobolevPointwiseCondition k 1 (ENNReal.ofReal p) :=
  ((evaluationOrder_iff_pointwise k 1 p).mp M.order).2

theorem model_pointwise_target {k : ℕ} {p : ℝ} (M : Model a k p) :
    ChartSobolevPointwiseCondition (k - 1) 0 (ENNReal.ofReal p) := by
  have hord := M.order
  have hp1 : 1 < p := hord.1
  have hkp : 2 < ((k : ℝ) - 1) * p := by simpa [evaluationOrder] using hord.2
  have hk1 : 1 ≤ k := by
    by_contra hk
    push_neg at hk
    have hk0 : k = 0 := by omega
    subst hk0
    norm_num at hkp
    nlinarith
  unfold ChartSobolevPointwiseCondition
  rw [ENNReal.toReal_ofReal (by linarith), Nat.cast_sub hk1]
  simpa using hkp

/-- Every section `M.ξ v` is classically `C¹` on each core of `M.H`. -/
theorem source_contDiffOn {k : ℕ} {p : ℝ} (M : Model a k p) (v : M.U)
    (i : Fin M.H.count) (j : Fin M.H.dim) :
    ContDiffOn ℝ 1 (M.H.source (M.ξ v) i j) (M.H.core i) := by
  have hsob : M.H.sobolev k p (M.H.source (M.ξ v)) := (M.source _).mp ⟨v, rfl⟩
  obtain ⟨hW, hcont⟩ := hsob i j
  obtain ⟨F, hFcd, hFae⟩ := representativeEmbedding
    (M.H.core i) (M.H.isOpen i) k 1 (ENNReal.ofReal p)
    (model_isSobolevExponent M) (model_pointwise_source M) (M.H.source (M.ξ v) i j) hW
  exact hFcd.congr (eqOn_of_ae_eq_open (M.H.isOpen i) hcont hFcd.continuousOn hFae)

/-- Smooth coordinate/frame change for `Cover.source`: `M.ξ v` is `C¹` on `chartDomain H i`
for any cover `H : Cover a`. -/
theorem source_contDiffOn_cover {k : ℕ} {p : ℝ} (M : Model a k p) (H : Cover a)
    (v : M.U) (i : Fin H.count) (j : Fin H.dim) :
    ContDiffOn ℝ 1 (H.source (M.ξ v) i j) (chartDomain H i) := by
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  haveI : IsManifold 𝓘(ℝ, V) ∞ X := W.symp.manifold
  haveI : IsManifold 𝓘(ℝ, V) 1 X := IsManifold.of_le (n := ∞) (mod_cast le_top)
  intro y hy
  obtain ⟨i', hz_src, hz_core⟩ := M.H.covers ((H.coord i).symm y)
  let O : Set PlaneCoord :=
    (H.coord i).target ∩
      (H.coord i).symm ⁻¹' ((M.H.coord i').source ∩ (M.H.coord i') ⁻¹' M.H.core i' ∩
        (a.u ∘ a.domain.curve.ν) ⁻¹'
          ((chartAt V (H.center i)).source ∩ (chartAt V (M.H.center i')).source))
  have hO_open : IsOpen O :=
    (H.coord i).continuousOn_symm.isOpen_inter_preimage (H.coord i).open_target
      (((M.H.coord i').isOpen_inter_preimage (M.H.isOpen i')).inter
        (((chartAt V (H.center i)).open_source.inter
          (chartAt V (M.H.center i')).open_source).preimage a.smooth.continuous))
  have hyO : y ∈ O := by
    refine ⟨hy.1, ⟨hz_src, hz_core⟩, hy.2, ?_⟩
    have h1 := M.H.fits i' (M.H.coord i' ((H.coord i).symm y)) (subset_closure hz_core)
    rwa [(M.H.coord i').left_inv hz_src] at h1
  let Φ : PlaneCoord → PlaneCoord := fun x => M.H.coord i' ((H.coord i).symm x)
  have hΦ : ContDiffOn ℝ ∞ Φ O := contMDiffOn_iff_contDiffOn.mp <|
    (M.H.smooth i').comp ((H.inv i).mono Set.inter_subset_left) (fun _ hx => hx.2.1.1)
  let ψ : PlaneCoord → V := fun x =>
    chartAt V (M.H.center i') (a.u (a.domain.curve.ν ((H.coord i).symm x)))
  have hψ : ContDiffOn ℝ ∞ ψ O := contMDiffOn_iff_contDiffOn.mp <|
    (contMDiffOn_chart (n := ∞)).comp
      (a.smooth.comp_contMDiffOn ((H.inv i).mono Set.inter_subset_left)) (fun _ hx => hx.2.2.2)
  let transX : V → V := (chartAt V (M.H.center i')).symm.trans (chartAt V (H.center i))
  let domX : Set V := ((chartAt V (M.H.center i')).symm.trans (chartAt V (H.center i))).source
  have hdomX_open : IsOpen domX :=
    ((chartAt V (M.H.center i')).symm.trans (chartAt V (H.center i))).open_source
  have htransX : ContDiffOn ℝ ∞ transX domX := contMDiffOn_iff_contDiffOn.mp <|
    (contMDiffOn_chart (n := ∞)).comp
      ((contMDiffOn_chart_symm (n := ∞)).mono Set.inter_subset_left) (fun _ hv => hv.2)
  have hψ_maps : MapsTo ψ O domX := fun x hx => by
    have hx2 : a.u (a.domain.curve.ν ((H.coord i).symm x)) ∈ (chartAt V (M.H.center i')).source :=
      hx.2.2.2
    refine ⟨(chartAt V (M.H.center i')).map_source hx2, ?_⟩
    dsimp only [ψ]
    simp only [PartialHomeomorph.symm_symm, Set.mem_preimage]
    rw [(chartAt V (M.H.center i')).left_inv hx2]
    exact hx.2.2.1
  have hDtrans : ContDiffOn ℝ ∞ (fun x => fderiv ℝ transX (ψ x)) O :=
    (htransX.fderiv_of_isOpen hdomX_open (by simp)).comp hψ hψ_maps
  have hsum : ContDiffOn ℝ 1
      (fun x => ∑ j' : Fin M.H.dim,
        (H.frame (fderiv ℝ transX (ψ x) (M.H.frame.symm (Pi.single j' (1 : ℝ)))) j) *
        M.H.source (M.ξ v) i' j' (Φ x)) O := by
    refine ContDiffOn.sum fun j' _ => ?_
    have hc1 : ContDiffOn ℝ 1
        (fun x => H.frame (fderiv ℝ transX (ψ x) (M.H.frame.symm (Pi.single j' (1 : ℝ)))) j) O :=
      (((ContinuousLinearMap.proj (R := ℝ) j).comp H.frame.toContinuousLinearMap).contDiff.comp_contDiffOn
        (hDtrans.clm_apply contDiffOn_const)).of_le (mod_cast le_top)
    have hc2 : ContDiffOn ℝ 1 (fun x => M.H.source (M.ξ v) i' j' (Φ x)) O :=
      (source_contDiffOn M v i' j').comp (hΦ.of_le (mod_cast le_top)) (fun _ hx => hx.2.1.2)
    exact hc1.mul hc2
  have hcongr : ContDiffOn ℝ 1 (H.source (M.ξ v) i j) O := by
    refine hsum.congr fun x hx => ?_
    set z := (H.coord i).symm x
    set x' := Φ x
    have hz_eq : (M.H.coord i').symm x' = z := (M.H.coord i').left_inv hx.2.1.1
    set p_x := a.u (a.domain.curve.ν z)
    have hchart_comp : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H.center i)) p_x =
        (fderiv ℝ transX (ψ x)).comp (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i')) p_x) := by
      have hev : chartAt V (H.center i) =ᶠ[𝓝 p_x] transX ∘ chartAt V (M.H.center i') :=
        Filter.eventually_of_mem ((chartAt V (M.H.center i')).open_source.mem_nhds hx.2.2.2)
          fun q hq => by
            change chartAt V (H.center i) q =
              chartAt V (H.center i) ((chartAt V (M.H.center i')).symm (chartAt V (M.H.center i') q))
            rw [(chartAt V (M.H.center i')).left_inv hq]
      have hd1 : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) transX (ψ x) :=
        (contMDiffOn_iff_contDiffOn.mpr htransX).mdifferentiableOn (mod_cast le_top)
          |>.mdifferentiableAt (hdomX_open.mem_nhds (hψ_maps hx))
      have hd2 : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i')) p_x :=
        (contMDiffOn_chart (n := ∞) (I := 𝓘(ℝ, V)) (H := V) (x := M.H.center i')).mdifferentiableOn
          (mod_cast le_top) |>.mdifferentiableAt
          ((chartAt V (M.H.center i')).open_source.mem_nhds hx.2.2.2)
      rw [hev.mfderiv_eq (I := 𝓘(ℝ, V)) (I' := 𝓘(ℝ, V))]
      change mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (transX ∘ chartAt V (M.H.center i')) p_x = _
      have hc : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (transX ∘ chartAt V (M.H.center i')) p_x =
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) transX (ψ x)).comp
            (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i')) p_x) :=
        mfderiv_comp p_x hd1 hd2
      rw [hc]
      congr 1; exact mfderiv_eq_fderiv
    set w : V := mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i')) p_x (M.ξ v (a.domain.curve.ν z))
    have hw_exp : w = ∑ j' : Fin M.H.dim,
        M.H.frame w j' • M.H.frame.symm (Pi.single j' (1 : ℝ)) := by
      have h1 : M.H.frame w =
          ∑ j' : Fin M.H.dim, M.H.frame w j' • (Pi.single j' (1 : ℝ) : Fin M.H.dim → ℝ) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      calc w = M.H.frame.symm (M.H.frame w) := (M.H.frame.symm_apply_apply w).symm
        _ = M.H.frame.symm (∑ j' : Fin M.H.dim,
              M.H.frame w j' • (Pi.single j' (1 : ℝ) : Fin M.H.dim → ℝ)) := by
            conv_lhs => rw [h1]
        _ = ∑ j' : Fin M.H.dim, M.H.frame w j' • M.H.frame.symm (Pi.single j' (1 : ℝ)) := by
            rw [map_sum]; exact Finset.sum_congr rfl fun _ _ => _root_.map_smul _ _ _
    show H.frame (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H.center i)) p_x
        (M.ξ v (a.domain.curve.ν z))) j = _
    rw [hchart_comp]
    erw [ContinuousLinearMap.comp_apply]
    change H.frame (fderiv ℝ transX (ψ x) w) j = _
    conv_lhs => rw [hw_exp]
    rw [map_sum, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j' _ => ?_
    rw [_root_.map_smul, _root_.map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    congr 1
    show M.H.frame w j' = M.H.source (M.ξ v) i' j' x'
    dsimp only [Cover.source, Cover.components, w, p_x]
    rw [hz_eq]
  exact (hcongr.contDiffAt (hO_open.mem_nhds hyO)).contDiffWithinAt

/-- Pointwise evaluation on `M.Y` at any point in a core is a continuous linear functional. -/
theorem target_eval_clm {k : ℕ} {p : ℝ} (M : Model a k p)
    (l : Fin 2) (i : Fin M.H.count) (j : Fin M.H.dim) {y : PlaneCoord} (hy : y ∈ M.H.core i) :
    ∃ L : M.Y →L[ℝ] ℝ, ∀ w : M.Y, L w = M.H.target (M.η w) l i j y := by
  let Llin : M.Y →ₗ[ℝ] ℝ :=
    { toFun := fun w => M.H.target (M.η w) l i j y
      map_add' := fun w₁ w₂ => by
        simp [Cover.target, Cover.components, map_add]
      map_smul' := fun c w => by
        simp [Cover.target, Cover.components, _root_.map_smul] }
  obtain ⟨r, hrpos, hrsub⟩ := Metric.isOpen_iff.mp (M.H.isOpen i) y hy
  let Vball : Set PlaneCoord := Metric.ball y (r / 2)
  have hVopen : IsOpen Vball := Metric.isOpen_ball
  have hVrc : IsChartRelCompact Vball (M.H.core i) := by
    have hcl : closure Vball ⊆ Metric.closedBall y (r / 2) := Metric.closure_ball_subset_closedBall
    have hcb : Metric.closedBall y (r / 2) ⊆ Metric.ball y r :=
      Metric.closedBall_subset_ball (by linarith)
    exact ⟨(isCompact_closedBall y (r / 2)).of_isClosed_subset isClosed_closure hcl,
      hcl.trans (hcb.trans hrsub)⟩
  obtain ⟨C, hCpos, hC⟩ := interiorChartEstimate (M.H.core i) (M.H.isOpen i) (k - 1) 0
    (ENNReal.ofReal p) (model_isSobolevExponent M) (model_pointwise_target M) Vball hVopen hVrc
  refine ⟨Llin.mkContinuous C fun w => ?_, fun _ => rfl⟩
  have hsob := ((M.target (M.η w)).mp ⟨w, rfl⟩).2 l i j
  have hcd : ContDiffOn ℝ (0 : ℕ) (M.H.target (M.η w) l i j) (M.H.core i) :=
    contDiffOn_zero.mpr hsob.2
  have hpt := (hC _ hsob.1 hcd y (subset_closure (Metric.mem_ball_self (by linarith)))).1
  have hle : chartSobolevNorm (M.H.core i) (k - 1) (ENNReal.ofReal p)
      (M.H.target (M.η w) l i j) ≤ ‖w‖ := by
    rw [M.tnorm w]
    have hnn : ∀ l' i' j', 0 ≤ chartSobolevNorm (M.H.core i') (k - 1) (ENNReal.ofReal p)
        (M.H.target (M.η w) l' i' j') := fun _ _ _ => ENNReal.toReal_nonneg
    have h1 : chartSobolevNorm (M.H.core i) (k - 1) (ENNReal.ofReal p)
        (M.H.target (M.η w) l i j) ≤ M.H.norm (k - 1) p (M.H.target (M.η w) l) := by
      unfold Cover.norm
      have ha := Finset.single_le_sum
        (f := fun j' => chartSobolevNorm (M.H.core i) (k - 1) (ENNReal.ofReal p)
          (M.H.target (M.η w) l i j'))
        (fun j' _ => hnn l i j') (Finset.mem_univ j)
      have hb := Finset.single_le_sum
        (f := fun i' => ∑ j' : Fin M.H.dim,
          chartSobolevNorm (M.H.core i') (k - 1) (ENNReal.ofReal p)
            (M.H.target (M.η w) l i' j'))
        (fun i' _ => Finset.sum_nonneg fun j' _ => hnn l i' j') (Finset.mem_univ i)
      exact ha.trans hb
    have h2 := Finset.single_le_sum
      (f := fun l' => M.H.norm (k - 1) p (M.H.target (M.η w) l'))
      (fun l' _ => Finset.sum_nonneg fun i' _ => Finset.sum_nonneg fun j' _ => hnn l' i' j')
      (Finset.mem_univ l)
    exact h1.trans h2
  exact hpt.trans (mul_le_mul_of_nonneg_left hle hCpos.le)

/-- Differentiating `raw` along a ray `(t • v, M.coeff.symm a.param + t • e)` at `t = 0`
recovers the pointwise value of `fderiv ℝ f.F f.center (v, e)`. -/
theorem hasDerivAt_target_raw {k : ℕ} {p : ℝ} {M : Model a k p} (f : Chart M)
    (v : M.U) (e : M.E) (l : Fin 2) (i : Fin M.H.count) (j : Fin M.H.dim)
    {y : PlaneCoord} (hy : y ∈ M.H.core i) :
    HasDerivAt
      (fun t : ℝ => M.H.target (raw f.toCoordinates f.φ (t • v, M.coeff.symm a.param + t • e)) l i j y)
      (M.H.target (M.η (fderiv ℝ f.F f.center (v, e))) l i j y) 0 := by
  obtain ⟨L, hL⟩ := target_eval_clm M l i j hy
  have hFopen : IsOpen (f.radius ×ˢ (Set.univ : Set M.E)) := f.isOpen.prod isOpen_univ
  have hcenter : f.center ∈ f.radius ×ˢ (Set.univ : Set M.E) := ⟨f.zero_mem, trivial⟩
  have hFd : HasFDerivAt f.F (fderiv ℝ f.F f.center) f.center :=
    ((f.differentiable.contDiffAt (hFopen.mem_nhds hcenter)).differentiableAt (by norm_num)).hasFDerivAt
  let γ : ℝ → M.U × M.E := fun t => (t • v, M.coeff.symm a.param + t • e)
  have hγ0 : γ 0 = f.center := by simp [γ, Chart.center]
  have hγd : HasDerivAt γ (v, e) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => t • v) v 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
    have h2 : HasDerivAt (fun t : ℝ => M.coeff.symm a.param + t • e) e 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) (M.coeff.symm a.param)).add
        ((hasDerivAt_id (0 : ℝ)).smul_const e)
    have hf12 := h1.hasFDerivAt.prod h2.hasFDerivAt
    simpa [γ] using hf12.hasDerivAt
  have hcomp : HasDerivAt (fun t : ℝ => L (f.F (γ t))) (L (fderiv ℝ f.F f.center (v, e))) 0 := by
    have hFd' : HasFDerivAt f.F (fderiv ℝ f.F f.center) (γ 0) := by rwa [hγ0]
    have h1 : HasDerivAt (fun t : ℝ => f.F (γ t)) (fderiv ℝ f.F f.center (v, e)) 0 :=
      hFd'.comp_hasDerivAt (0 : ℝ) hγd
    exact L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
  rw [hL] at hcomp
  refine hcomp.congr_of_eventuallyEq ?_
  have hrad : ∀ᶠ t : ℝ in 𝓝 0, t • v ∈ f.radius :=
    ((continuous_id.smul continuous_const).continuousAt.preimage_mem_nhds
      (by simpa using f.isOpen.mem_nhds f.zero_mem))
  filter_upwards [hrad] with t ht
  rw [hL, f.equation (γ t) ht]

/-- Two `(0,1)`-forms agreeing on the `l = 0` coordinate vector in every core of a cover are equal. -/
theorem form_eq_of_target_zero (H : Cover a) {s₁ s₂ : NormalizedSections J a.domain a.u}
    (h₁ : Form a s₁) (h₂ : Form a s₂)
    (heq : ∀ i j y, y ∈ H.core i → H.target s₁ 0 i j y = H.target s₂ 0 i j y) :
    s₁ = s₂ := by
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  haveI : IsManifold 𝓘(ℝ, V) ∞ X := W.symp.manifold
  haveI : IsManifold 𝓘(ℝ, ℂ) 1 a.domain.curve.N := IsManifold.of_le (n := ∞) (mod_cast le_top)
  haveI : IsManifold 𝓘(ℝ, V) 1 X := IsManifold.of_le (n := ∞) (mod_cast le_top)
  funext z v
  obtain ⟨i, hz_src, hz_core⟩ := H.covers z
  set y := H.coord i z
  have hy_inv : (H.coord i).symm y = z := (H.coord i).left_inv hz_src
  have hz_chart : a.u (a.domain.curve.ν z) ∈ (chartAt V (H.center i)).source := by
    have h1 := H.fits i y (subset_closure hz_core)
    rwa [hy_inv] at h1
  set w₀ : TangentSpace 𝓘(ℝ, ℂ) z := mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i).symm y (planeDir 0)
  let wc : ℂ := w₀
  let vc : ℂ := v
  have hw₀_ne : wc ≠ 0 := by
    intro h0
    have hev : H.coord i ∘ (H.coord i).symm =ᶠ[𝓝 y] id :=
      Filter.eventually_of_mem ((H.coord i).open_target.mem_nhds ((H.coord i).map_source hz_src))
        fun y' hy' => (H.coord i).right_inv hy'
    have hd1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (H.coord i) z :=
      (H.smooth i).mdifferentiableOn (mod_cast le_top)
        |>.mdifferentiableAt ((H.coord i).open_source.mem_nhds hz_src)
    have hd2 : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i).symm y :=
      (H.inv i).mdifferentiableOn (mod_cast le_top)
        |>.mdifferentiableAt ((H.coord i).open_target.mem_nhds ((H.coord i).map_source hz_src))
    have hcomp := mfderiv_comp y (hy_inv.symm ▸ hd1) hd2
    have hid : mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord) (H.coord i ∘ (H.coord i).symm) y =
        ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, PlaneCoord) y) := by
      rw [hev.mfderiv_eq, mfderiv_id]
    have hpd : planeDir 0 = 0 := by
      have := congrArg (fun L => L (planeDir 0)) (hcomp.symm.trans hid)
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at this
      change (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (H.coord i) ((H.coord i).symm y)) w₀ = planeDir 0 at this
      change w₀ = 0 at h0
      rw [h0, map_zero] at this
      exact this.symm
    have h1 : (planeDir 0 : PlaneCoord) 0 = 1 := by simp [planeDir]
    rw [hpd] at h1
    norm_num at h1
  have hs_w₀ : s₁ z w₀ = s₂ z w₀ := by
    have hframe : H.frame (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H.center i))
        (a.u (a.domain.curve.ν z)) (s₁ z w₀)) =
        H.frame (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H.center i))
        (a.u (a.domain.curve.ν z)) (s₂ z w₀)) := by
      ext j
      have hj := heq i j y hz_core
      dsimp only [Cover.target, Cover.components] at hj
      rw [hy_inv] at hj
      exact hj
    have hmf := H.frame.injective hframe
    have hev : (chartAt V (H.center i)).symm ∘ chartAt V (H.center i) =ᶠ[𝓝 (a.u (a.domain.curve.ν z))] id :=
      Filter.eventually_of_mem ((chartAt V (H.center i)).open_source.mem_nhds hz_chart)
        fun q hq => (chartAt V (H.center i)).left_inv hq
    have hd1 : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H.center i)).symm
        (chartAt V (H.center i) (a.u (a.domain.curve.ν z))) :=
      (contMDiffOn_chart_symm (n := ∞) (I := 𝓘(ℝ, V)) (H := V) (x := H.center i)).mdifferentiableOn
        (mod_cast le_top) |>.mdifferentiableAt
        ((chartAt V (H.center i)).open_target.mem_nhds ((chartAt V (H.center i)).map_source hz_chart))
    have hd2 : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H.center i)) (a.u (a.domain.curve.ν z)) :=
      (contMDiffOn_chart (n := ∞) (I := 𝓘(ℝ, V)) (H := V) (x := H.center i)).mdifferentiableOn
        (mod_cast le_top) |>.mdifferentiableAt ((chartAt V (H.center i)).open_source.mem_nhds hz_chart)
    have hcid : (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H.center i)).symm
        (chartAt V (H.center i) (a.u (a.domain.curve.ν z)))).comp
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H.center i)) (a.u (a.domain.curve.ν z))) =
        ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, V) (a.u (a.domain.curve.ν z))) := by
      rw [← mfderiv_comp _ hd1 hd2, hev.mfderiv_eq, mfderiv_id]
    have hinv : ∀ u : V, mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H.center i)).symm
        (chartAt V (H.center i) (a.u (a.domain.curve.ν z)))
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H.center i)) (a.u (a.domain.curve.ν z)) u) = u :=
      fun u => congrArg (fun L => L u) hcid
    rw [← hinv (s₁ z w₀), ← hinv (s₂ z w₀), hmf]
  obtain ⟨L₁, hL₁⟩ := (h₁ z).1
  obtain ⟨L₂, hL₂⟩ := (h₂ z).1
  have hv_decomp : vc = (vc / wc).re • wc + (vc / wc).im • (Complex.I * wc) := by
    have hmul : (vc / wc) * wc = vc := div_mul_cancel₀ _ hw₀_ne
    calc vc = (vc / wc) * wc := hmul.symm
      _ = (((vc / wc).re : ℂ) + ((vc / wc).im : ℂ) * Complex.I) * wc := by
          rw [Complex.re_add_im]
      _ = (vc / wc).re • wc + (vc / wc).im • (Complex.I * wc) := by
          simp only [Complex.real_smul]; ring
  have hs_Iw₀ : s₁ z (Complex.I * wc) = s₂ z (Complex.I * wc) := by
    have h1j := (h₁ z).2 w₀
    have h2j := (h₂ z).2 w₀
    change s₁ z (Complex.I * wc) = -J.ac.endo (a.u (a.domain.curve.ν z)) (s₁ z w₀) at h1j
    change s₂ z (Complex.I * wc) = -J.ac.endo (a.u (a.domain.curve.ν z)) (s₂ z w₀) at h2j
    rw [h1j, h2j, hs_w₀]
  change s₁ z vc = s₂ z vc
  conv_lhs => rw [hv_decomp, hL₁, map_add, _root_.map_smul, _root_.map_smul, ← hL₁]
  conv_rhs => rw [hv_decomp, hL₂, map_add, _root_.map_smul, _root_.map_smul, ← hL₂]
  rw [hs_w₀, hs_Iw₀]

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up
