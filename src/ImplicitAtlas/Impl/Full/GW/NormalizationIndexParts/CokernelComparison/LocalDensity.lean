import Mathlib
import ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison.DualAlg
import ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison.SplitDbar

/-!
# Local holomorphic densities for `g : DualSpace d` on a `SplitPatch`
-/

noncomputable section
open Set Filter TopologicalSpace ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.GW.NodalIndex
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.Components
open scoped Topology Manifold ContDiff Classical

namespace ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison

section ChartFactor

variable {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]

lemma chart_transition_analyticAt (a x : M) {y : M}
    (ha : y ∈ (chartAt ℂ a).source) (hx : y ∈ (chartAt ℂ x).source) :
    AnalyticAt ℂ (fun w => chartAt ℂ x ((chartAt ℂ a).symm w)) (chartAt ℂ a y) := by
  have h1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (chartAt ℂ a).symm (chartAt ℂ a y) :=
    (contMDiffOn_chart_symm (x := a)).contMDiffAt
      ((chartAt ℂ a).open_target.mem_nhds ((chartAt ℂ a).map_source ha))
  have h2 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (chartAt ℂ x) ((chartAt ℂ a).symm (chartAt ℂ a y)) := by
    rw [(chartAt ℂ a).left_inv ha]
    exact (contMDiffOn_chart (x := x)).contMDiffAt ((chartAt ℂ x).open_source.mem_nhds hx)
  exact (contMDiffAt_iff_contDiffAt.mp (h2.comp _ h1)).analyticAt

omit [IsManifold 𝓘(ℂ, ℂ) ω M] in
lemma eventually_chart_symm_mem (a : M) {y : M} (ha : y ∈ (chartAt ℂ a).source)
    {U : Set M} (hU : IsOpen U) (hy : y ∈ U) :
    ∀ᶠ z in 𝓝 (chartAt ℂ a y), z ∈ (chartAt ℂ a).target ∧ (chartAt ℂ a).symm z ∈ U := by
  have ht : chartAt ℂ a y ∈ (chartAt ℂ a).target := (chartAt ℂ a).map_source ha
  refine Filter.Eventually.and ((chartAt ℂ a).open_target.mem_nhds ht) ?_
  apply ((chartAt ℂ a).continuousAt_symm ht).preimage_mem_nhds
  rw [(chartAt ℂ a).left_inv ha]
  exact hU.mem_nhds hy

lemma chartFactor_change (a x : M) {y : M}
    (ha : y ∈ (chartAt ℂ a).source) (hx : y ∈ (chartAt ℂ x).source) :
    chartFactor M a (chartAt ℂ a y) =
      deriv (fun w => chartAt ℂ x ((chartAt ℂ a).symm w)) (chartAt ℂ a y) *
        chartFactor M x (chartAt ℂ x y) := by
  have hy := mem_chart_source ℂ y
  have hla : (chartAt ℂ a).symm (chartAt ℂ a y) = y := (chartAt ℂ a).left_inv ha
  have hlx : (chartAt ℂ x).symm (chartAt ℂ x y) = y := (chartAt ℂ x).left_inv hx
  have h1 : HasDerivAt (fun w => chartAt ℂ x ((chartAt ℂ a).symm w))
      (deriv (fun w => chartAt ℂ x ((chartAt ℂ a).symm w)) (chartAt ℂ a y)) (chartAt ℂ a y) :=
    (chart_transition_analyticAt a x ha hx).differentiableAt.hasDerivAt
  have h2 : HasDerivAt (fun w => chartAt ℂ y ((chartAt ℂ x).symm w))
      (deriv (fun w => chartAt ℂ y ((chartAt ℂ x).symm w)) (chartAt ℂ x y))
      ((fun w => chartAt ℂ x ((chartAt ℂ a).symm w)) (chartAt ℂ a y)) := by
    show HasDerivAt _ _ (chartAt ℂ x ((chartAt ℂ a).symm (chartAt ℂ a y)))
    rw [hla]
    exact (chart_transition_analyticAt x y hx hy).differentiableAt.hasDerivAt
  have hc := HasDerivAt.comp (chartAt ℂ a y) h2 h1
  have heq : (fun w => chartAt ℂ y ((chartAt ℂ a).symm w)) =ᶠ[𝓝 (chartAt ℂ a y)]
      ((fun w => chartAt ℂ y ((chartAt ℂ x).symm w)) ∘
        (fun w => chartAt ℂ x ((chartAt ℂ a).symm w))) := by
    filter_upwards [eventually_chart_symm_mem a ha (chartAt ℂ x).open_source hx] with w hw
    show _ = chartAt ℂ y ((chartAt ℂ x).symm (chartAt ℂ x ((chartAt ℂ a).symm w)))
    rw [(chartAt ℂ x).left_inv hw.2]
  have h := (hc.congr_of_eventuallyEq heq).deriv
  unfold chartFactor
  rw [hla, hlx, h, mul_comm]

omit [IsManifold 𝓘(ℂ, ℂ) ω M] in
lemma chartFactor_self (y : M) : chartFactor M y (chartAt ℂ y y) = 1 := by
  have h1 : (chartAt ℂ y).symm (chartAt ℂ y y) = y :=
    (chartAt ℂ y).left_inv (mem_chart_source ℂ y)
  have h2 : (fun w => chartAt ℂ y ((chartAt ℂ y).symm w)) =ᶠ[𝓝 (chartAt ℂ y y)] id := by
    filter_upwards [(chartAt ℂ y).open_target.mem_nhds (mem_chart_target ℂ y)] with w hw
    exact (chartAt ℂ y).right_inv hw
  unfold chartFactor
  rw [h1, h2.deriv_eq, deriv_id]

lemma chartFactor_ne_zero (a : M) {y : M} (ha : y ∈ (chartAt ℂ a).source) :
    chartFactor M a (chartAt ℂ a y) ≠ 0 := by
  have h := chartFactor_change y a (mem_chart_source ℂ y) ha
  rw [chartFactor_self] at h
  exact right_ne_zero_of_mul_eq_one h.symm

end ChartFactor

section LocalDensity

variable {Γ : NodalCurve} {A ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
  {B : CompactNormalizedBundle Γ.N A ι} {n : ℕ} {d : Divisors Γ n} {τ : FrameFamily Γ A ι n}

/-- Local holomorphic density `H_P(g) : PlaneCoord → Fin n → ℂ` on a `SplitPatch`,
extending smoothly across `P.centerCoord` via `HasOrderBound`. -/
def localDensity (P : SplitPatch B d τ) (g : DualSpace d) (y : PlaneCoord) (j : Fin n) : ℂ :=
  let ψ : ℂ → ℂ := fun w => P.toCenter (planeToC.symm w)
  if y = P.centerCoord then
    Classical.choose ((g P.K j).property P.p) (chartAt ℂ P.p P.p) * deriv ψ (planeToC y)
  else
    (g P.K j).val (P.toPiece y) *
      chartFactor (Piece ℂ P.K) P.p (P.toCenter y) *
      (P.toCenter y - chartAt ℂ P.p P.p) ^ (-d P.K j P.p) *
      deriv ψ (planeToC y)

lemma localDensity_eq_off_center (P : SplitPatch B d τ) (g : DualSpace d)
    {y : PlaneCoord} (hy : y ≠ P.centerCoord) (j : Fin n) :
    localDensity P g y j =
      (g P.K j).val (P.toPiece y) *
        chartFactor (Piece ℂ P.K) P.p (P.toCenter y) *
        (P.toCenter y - chartAt ℂ P.p P.p) ^ (-d P.K j P.p) *
        deriv (fun w => P.toCenter (planeToC.symm w)) (planeToC y) := by
  simp only [localDensity, if_neg hy]

lemma localDensity_eventuallyEq_center (hHol : HolomorphicCharts Γ B)
    (P : SplitPatch B d τ) (g : DualSpace d) (j : Fin n) :
    (fun w : ℂ => localDensity P g (planeToC.symm w) j) =ᶠ[𝓝 (planeToC P.centerCoord)]
      fun w => Classical.choose ((g P.K j).property P.p) (P.toCenter (planeToC.symm w)) *
        deriv (fun w => P.toCenter (planeToC.symm w)) w := by
  set h := Classical.choose ((g P.K j).property P.p)
  have hh := Classical.choose_spec ((g P.K j).property P.p)
  have hcont : ContinuousAt (fun w : ℂ => P.toCenter (planeToC.symm w)) (planeToC P.centerCoord) :=
    (P.toCenter_differentiableAt_C hHol P.centerCoord_mem).continuousAt
  have hopen := (P.isOpen_planeToC_coordOpen hHol).mem_nhds
    (mem_image_of_mem planeToC P.centerCoord_mem)
  have hev_z : ∀ᶠ w in 𝓝 (planeToC P.centerCoord),
      (g P.K j).val ((chartAt ℂ P.p).symm (P.toCenter (planeToC.symm w))) *
        chartFactor (Piece ℂ P.K) P.p (P.toCenter (planeToC.symm w)) ^ 1 =
      (P.toCenter (planeToC.symm w) - chartAt ℂ P.p P.p) ^ (-(-d P.K j P.p)) *
        h (P.toCenter (planeToC.symm w)) := by
    have h0 : P.toCenter (planeToC.symm (planeToC P.centerCoord)) = chartAt ℂ P.p P.p := by
      rw [planeToC.symm_apply_apply, P.toCenter_center]
    exact hcont.eventually (by dsimp only; rw [h0]; exact hh.2)
  filter_upwards [hopen, hev_z] with w hw hz
  have hx : planeToC.symm w ∈ P.coordOpen := by
    rcases hw with ⟨x, hx, rfl⟩
    simpa only [planeToC.symm_apply_apply] using hx
  by_cases hEq : planeToC.symm w = P.centerCoord
  · simp only [localDensity, if_pos hEq, planeToC.apply_symm_apply]
    rw [hEq, P.toCenter_center]
  · simp only [localDensity, if_neg hEq, planeToC.apply_symm_apply]
    have hlinv : (chartAt ℂ P.p).symm (P.toCenter (planeToC.symm w)) =
        P.toPiece (planeToC.symm w) :=
      (chartAt ℂ P.p).left_inv (P.U_sub_chartAt (P.toPiece_mem_U hx))
    rw [hlinv, pow_one, neg_neg] at hz
    have hne : P.toCenter (planeToC.symm w) - chartAt ℂ P.p P.p ≠ 0 :=
      sub_ne_zero.mpr (P.toCenter_ne_center hx hEq)
    rw [hz]
    calc (P.toCenter (planeToC.symm w) - chartAt ℂ P.p P.p) ^ d P.K j P.p *
            h (P.toCenter (planeToC.symm w)) *
            (P.toCenter (planeToC.symm w) - chartAt ℂ P.p P.p) ^ (-d P.K j P.p) *
            deriv (fun w => P.toCenter (planeToC.symm w)) w
        = ((P.toCenter (planeToC.symm w) - chartAt ℂ P.p P.p) ^ d P.K j P.p *
            (P.toCenter (planeToC.symm w) - chartAt ℂ P.p P.p) ^ (-d P.K j P.p)) *
            (h (P.toCenter (planeToC.symm w)) *
              deriv (fun w => P.toCenter (planeToC.symm w)) w) := by ring
      _ = h (P.toCenter (planeToC.symm w)) *
            deriv (fun w => P.toCenter (planeToC.symm w)) w := by
          rw [← zpow_add₀ hne, add_neg_cancel, zpow_zero, one_mul]

lemma localDensity_differentiableAt (hHol : HolomorphicCharts Γ B)
    (P : SplitPatch B d τ) (g : DualSpace d) (j : Fin n)
    {y : PlaneCoord} (hy : y ∈ P.coordOpen) :
    DifferentiableAt ℂ (fun w => localDensity P g (planeToC.symm w) j) (planeToC y) := by
  let ψ : ℂ → ℂ := fun w => P.toCenter (planeToC.symm w)
  have hψ_cd : ContDiffOn ℂ ω ψ (planeToC '' P.coordOpen) := P.toCenter_contDiffOn_C hHol
  have hopen : IsOpen (planeToC '' P.coordOpen) := P.isOpen_planeToC_coordOpen hHol
  have hdψ_diff : DifferentiableAt ℂ (deriv ψ) (planeToC y) := by
    have h1 : ContDiffOn ℂ ω (deriv ψ) (planeToC '' P.coordOpen) :=
      hψ_cd.deriv_of_isOpen hopen le_rfl
    exact (h1.contDiffAt (hopen.mem_nhds (mem_image_of_mem planeToC hy))).differentiableAt (by simp)
  by_cases hEq : y = P.centerCoord
  · subst hEq
    set h := Classical.choose ((g P.K j).property P.p)
    have hh_an : AnalyticAt ℂ h (chartAt ℂ P.p P.p) :=
      (Classical.choose_spec ((g P.K j).property P.p)).1
    have hψ_at : ψ (planeToC P.centerCoord) = chartAt ℂ P.p P.p := by
      simp only [ψ, planeToC.symm_apply_apply, P.toCenter_center]
    have hcomp : DifferentiableAt ℂ (fun w => h (ψ w) * deriv ψ w) (planeToC P.centerCoord) :=
      ((hψ_at ▸ hh_an.differentiableAt).comp (planeToC P.centerCoord)
        (P.toCenter_differentiableAt_C hHol P.centerCoord_mem)).mul hdψ_diff
    exact hcomp.congr_of_eventuallyEq (localDensity_eventuallyEq_center hHol P g j)
  · set q : Piece ℂ P.K := P.toPiece y
    have hqU : q ∈ P.U := P.toPiece_mem_U hy
    have hqp : q ≠ P.p := P.toPiece_ne_center hy hEq
    have hdq : d P.K j q = 0 := P.div_zero_off q hqU hqp j
    obtain ⟨hq_fn, hq_an, hq_ev⟩ := (g P.K j).property q
    let φ : ℂ → ℂ := fun w => chartAt ℂ q (P.toPiece (planeToC.symm w))
    let tr : ℂ → ℂ := fun z => chartAt ℂ q ((chartAt ℂ P.p).symm z)
    have htr_an : AnalyticAt ℂ tr (chartAt ℂ P.p q) :=
      chart_transition_analyticAt P.p q (P.U_sub_chartAt hqU) (mem_chart_source ℂ q)
    have hφ_eq : φ =ᶠ[𝓝 (planeToC y)] (tr ∘ ψ) := by
      filter_upwards [hopen.mem_nhds (mem_image_of_mem planeToC hy)] with w hw
      rcases hw with ⟨x, hx, rfl⟩
      simp only [φ, tr, ψ, Function.comp_apply, planeToC.symm_apply_apply, SplitPatch.toCenter]
      rw [(chartAt ℂ P.p).left_inv (P.U_sub_chartAt (P.toPiece_mem_U hx))]
    have hψ_at : ψ (planeToC y) = chartAt ℂ P.p q := by
      simp only [ψ, planeToC.symm_apply_apply, SplitPatch.toCenter, q]
    have hψ_diff : DifferentiableAt ℂ ψ (planeToC y) := P.toCenter_differentiableAt_C hHol hy
    have htr_d_diff : DifferentiableAt ℂ (deriv tr) (ψ (planeToC y)) := by
      rw [hψ_at]
      have hcd2 : ContDiffAt ℂ (2 : ℕ) tr (chartAt ℂ P.p q) :=
        htr_an.contDiffAt.of_le le_top
      have hfd : ContDiffAt ℂ (1 : ℕ) (fun z => fderiv ℂ tr z 1) (chartAt ℂ P.p q) :=
        (hcd2.fderiv_right (by norm_num)).clm_apply contDiffAt_const
      have heq_d : (fun z => fderiv ℂ tr z 1) = deriv tr := funext fun z => fderiv_deriv
      rw [heq_d] at hfd
      exact hfd.differentiableAt (by norm_num)
    have hφ_at : φ (planeToC y) = chartAt ℂ q q := by
      simp only [φ, planeToC.symm_apply_apply, q]
    have hφ_diff : DifferentiableAt ℂ φ (planeToC y) :=
      ((hψ_at ▸ htr_an.differentiableAt).comp _ hψ_diff).congr_of_eventuallyEq hφ_eq
    have hne : ψ (planeToC y) - chartAt ℂ P.p P.p ≠ 0 := by
      simpa only [ψ, planeToC.symm_apply_apply] using sub_ne_zero.mpr (P.toCenter_ne_center hy hEq)
    have hpow_diff : DifferentiableAt ℂ
        (fun w => (ψ w - chartAt ℂ P.p P.p) ^ (-d P.K j P.p)) (planeToC y) :=
      (hψ_diff.sub_const _).zpow (Or.inl hne)
    have hrhs_diff : DifferentiableAt ℂ
        (fun w => hq_fn (φ w) * deriv tr (ψ w) *
          (ψ w - chartAt ℂ P.p P.p) ^ (-d P.K j P.p) * deriv ψ w) (planeToC y) :=
      ((((hφ_at ▸ hq_an.differentiableAt).comp _ hφ_diff).mul
        (htr_d_diff.comp _ hψ_diff)).mul hpow_diff).mul hdψ_diff
    refine hrhs_diff.congr_of_eventuallyEq ?_
    have hq_src : ∀ᶠ w in 𝓝 (planeToC y),
        P.toPiece (planeToC.symm w) ∈ (chartAt ℂ q).source := by
      have hc : ContinuousAt (fun w : ℂ => P.toPiece (planeToC.symm w)) (planeToC y) :=
        ((P.toPiece_contMDiffOn hHol).continuousOn.continuousAt
          (hopen.mem_nhds (mem_image_of_mem planeToC hy)))
      exact hc.eventually (by
        dsimp only
        rw [planeToC.symm_apply_apply]
        exact (chartAt ℂ q).open_source.mem_nhds (mem_chart_source ℂ q))
    have hne_ev : ∀ᶠ w in 𝓝 (planeToC y), planeToC.symm w ≠ P.centerCoord :=
      planeToC.symm.continuous.continuousAt.eventually
        (isOpen_ne.mem_nhds (by simpa only [planeToC.symm_apply_apply] using hEq))
    have hq_ev' : ∀ᶠ w in 𝓝 (planeToC y),
        (g P.K j).val ((chartAt ℂ q).symm (φ w)) * chartFactor (Piece ℂ P.K) q (φ w) ^ 1 =
          (φ w - chartAt ℂ q q) ^ (-(-d P.K j q)) * hq_fn (φ w) :=
      hφ_diff.continuousAt.eventually (by rwa [hφ_at])
    filter_upwards [hopen.mem_nhds (mem_image_of_mem planeToC hy), hq_src, hne_ev, hq_ev'] with
      w hw hqs hne_w hqe
    have hx : planeToC.symm w ∈ P.coordOpen := by
      rcases hw with ⟨x, hx, rfl⟩; simpa only [planeToC.symm_apply_apply] using hx
    simp only [localDensity, if_neg hne_w, planeToC.apply_symm_apply]
    have hcf := chartFactor_change P.p q (P.U_sub_chartAt (P.toPiece_mem_U hx)) hqs
    have hlinv : (chartAt ℂ q).symm (φ w) = P.toPiece (planeToC.symm w) :=
      (chartAt ℂ q).left_inv hqs
    rw [hlinv, pow_one, hdq, neg_zero, neg_zero, zpow_zero, one_mul] at hqe
    change (g P.K j).val (P.toPiece (planeToC.symm w)) *
        chartFactor (Piece ℂ P.K) P.p (chartAt ℂ P.p (P.toPiece (planeToC.symm w))) *
        (ψ w - chartAt ℂ P.p P.p) ^ (-d P.K j P.p) * deriv ψ w = _
    rw [hcf]
    calc (g P.K j).val (P.toPiece (planeToC.symm w)) *
            (deriv tr (ψ w) * chartFactor (Piece ℂ P.K) q (φ w)) *
            (ψ w - chartAt ℂ P.p P.p) ^ (-d P.K j P.p) * deriv ψ w
        = ((g P.K j).val (P.toPiece (planeToC.symm w)) *
            chartFactor (Piece ℂ P.K) q (φ w)) * deriv tr (ψ w) *
            (ψ w - chartAt ℂ P.p P.p) ^ (-d P.K j P.p) * deriv ψ w := by ring
      _ = hq_fn (φ w) * deriv tr (ψ w) *
            (ψ w - chartAt ℂ P.p P.p) ^ (-d P.K j P.p) * deriv ψ w := by rw [hqe]

lemma localDensity_contDiffOn (hHol : HolomorphicCharts Γ B)
    (P : SplitPatch B d τ) (g : DualSpace d) :
    ContDiffOn ℝ ∞ (fun y => localDensity P g y) P.coordOpen := by
  refine contDiffOn_pi.2 fun j => ?_
  have hd : DifferentiableOn ℂ (fun w => localDensity P g (planeToC.symm w) j)
      (planeToC '' P.coordOpen) := by
    rintro w ⟨y, hy, rfl⟩
    exact (localDensity_differentiableAt hHol P g j hy).differentiableWithinAt
  have hc : ContDiffOn ℝ ∞ (fun w => localDensity P g (planeToC.symm w) j)
      (planeToC '' P.coordOpen) :=
    ((hd.contDiffOn (P.isOpen_planeToC_coordOpen hHol)).restrict_scalars ℝ).of_le le_top
  refine (hc.comp planeToC.contDiff.contDiffOn (mapsTo_image planeToC P.coordOpen)).congr fun y _ => ?_
  simp only [Function.comp_apply, planeToC.symm_apply_apply]

lemma localDensity_dbar (hHol : HolomorphicCharts Γ B)
    (P : SplitPatch B d τ) (g : DualSpace d) {y : PlaneCoord} (hy : y ∈ P.coordOpen) :
    dbarVec (localDensity P g) y = 0 := by
  ext j
  exact dbarScalar_eq_zero_of_holomorphic (localDensity_differentiableAt hHol P g j hy)

lemma localDensity_add (hHol : HolomorphicCharts Γ B)
    (P : SplitPatch B d τ) (g₁ g₂ : DualSpace d) {y : PlaneCoord} (hy : y ∈ P.coordOpen) :
    localDensity P (g₁ + g₂) y = localDensity P g₁ y + localDensity P g₂ y := by
  ext j
  have hoff : ∀ x ≠ P.centerCoord,
      localDensity P (g₁ + g₂) x j = localDensity P g₁ x j + localDensity P g₂ x j := by
    intro x hx
    simp only [localDensity_eq_off_center P _ hx j, Pi.add_apply, Submodule.coe_add]
    ring
  by_cases hEq : y = P.centerCoord
  · subst hEq
    have hcont1 : ContinuousAt (fun x => localDensity P (g₁ + g₂) x j) P.centerCoord :=
      ((contDiffOn_pi.1 (localDensity_contDiffOn hHol P (g₁ + g₂)) j).continuousOn.continuousAt
        ((P.isOpen_coordOpen hHol).mem_nhds P.centerCoord_mem))
    have hcont2 : ContinuousAt (fun x => localDensity P g₁ x j + localDensity P g₂ x j) P.centerCoord :=
      ((contDiffOn_pi.1 (localDensity_contDiffOn hHol P g₁) j).continuousOn.continuousAt
        ((P.isOpen_coordOpen hHol).mem_nhds P.centerCoord_mem)).add
      ((contDiffOn_pi.1 (localDensity_contDiffOn hHol P g₂) j).continuousOn.continuousAt
        ((P.isOpen_coordOpen hHol).mem_nhds P.centerCoord_mem))
    have hev : (fun x => localDensity P (g₁ + g₂) x j) =ᶠ[𝓝[≠] P.centerCoord]
        fun x => localDensity P g₁ x j + localDensity P g₂ x j :=
      eventually_nhdsWithin_of_forall fun x hx => hoff x hx
    exact tendsto_nhds_unique (hcont1.tendsto.mono_left nhdsWithin_le_nhds)
      ((hcont2.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm)
  · exact hoff y hEq

lemma localDensity_smul (hHol : HolomorphicCharts Γ B)
    (P : SplitPatch B d τ) (r : ℝ) (g : DualSpace d) {y : PlaneCoord} (hy : y ∈ P.coordOpen) :
    localDensity P (r • g) y = r • localDensity P g y := by
  ext j
  have hoff : ∀ x ≠ P.centerCoord,
      localDensity P (r • g) x j = (r : ℂ) * localDensity P g x j := by
    intro x hx
    simp only [localDensity_eq_off_center P _ hx j, Pi.smul_apply]
    change ((r : ℂ) * (g P.K j).val (P.toPiece x)) * _ * _ * _ = _
    ring
  by_cases hEq : y = P.centerCoord
  · subst hEq
    have hcont1 : ContinuousAt (fun x => localDensity P (r • g) x j) P.centerCoord :=
      ((contDiffOn_pi.1 (localDensity_contDiffOn hHol P (r • g)) j).continuousOn.continuousAt
        ((P.isOpen_coordOpen hHol).mem_nhds P.centerCoord_mem))
    have hcont2 : ContinuousAt (fun x => (r : ℂ) * localDensity P g x j) P.centerCoord :=
      continuousAt_const.mul ((contDiffOn_pi.1 (localDensity_contDiffOn hHol P g) j).continuousOn.continuousAt
        ((P.isOpen_coordOpen hHol).mem_nhds P.centerCoord_mem))
    have hev : (fun x => localDensity P (r • g) x j) =ᶠ[𝓝[≠] P.centerCoord]
        fun x => (r : ℂ) * localDensity P g x j :=
      eventually_nhdsWithin_of_forall fun x hx => hoff x hx
    simpa only [Pi.smul_apply, Complex.real_smul] using
      tendsto_nhds_unique (hcont1.tendsto.mono_left nhdsWithin_le_nhds)
        ((hcont2.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm)
  · simpa only [Pi.smul_apply, Complex.real_smul] using hoff y hEq

end LocalDensity

end ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison
end
