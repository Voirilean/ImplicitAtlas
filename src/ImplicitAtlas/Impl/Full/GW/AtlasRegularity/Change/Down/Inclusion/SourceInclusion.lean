import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion.PlaneEmbed
import ImplicitAtlas.Specs.Full.GW.AtlasRegularityChangeDown

/-!
Part 1 of `InclusionAndDensity`: under `max (k + 2) 6 ≤ k₀`, every `W^{k₀, 2}` direction
belongs to the `W^{k, p}` source model (`∀ v : M₀.U, M₀.ξ v ∈ Set.range M.ξ`).
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion

set_option maxHeartbeats 800000

open Set Filter Topology
open scoped Manifold ContDiff ENNReal
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.GW.Vertical

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}

/-- Smoothness of chart transitions on `X`. -/
theorem chartTrans_contDiffAt [IsManifold 𝓘(ℝ, V) ∞ X] {c₀ c₁ x : X}
    (hx₀ : x ∈ (chartAt V c₀).source) (hx₁ : x ∈ (chartAt V c₁).source) :
    ContDiffAt ℝ ∞ ((chartAt V c₁) ∘ (chartAt V c₀).symm) (chartAt V c₀ x) := by
  have h1 : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (chartAt V c₀).symm (chartAt V c₀ x) :=
    (contMDiffOn_chart_symm (H := V) (x := c₀)).contMDiffAt
      ((chartAt V c₀).open_target.mem_nhds ((chartAt V c₀).map_source hx₀))
  have h2 : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (chartAt V c₁) ((chartAt V c₀).symm (chartAt V c₀ x)) := by
    rw [(chartAt V c₀).left_inv hx₀]
    exact (contMDiffOn_chart (H := V) (x := c₁)).contMDiffAt
      ((chartAt V c₁).open_source.mem_nhds hx₁)
  exact contMDiffAt_iff_contDiffAt.mp (h2.comp (chartAt V c₀ x) h1)

/-- Express `mfderiv (chartAt V c₁) x` in terms of `mfderiv (chartAt V c₀) x` via the chart
transition `T = (chartAt V c₁) ∘ (chartAt V c₀).symm`. -/
theorem mfderiv_chartAt_eq_fderiv_trans [IsManifold 𝓘(ℝ, V) ∞ X] {c₀ c₁ x : X}
    (hx₀ : x ∈ (chartAt V c₀).source) (hx₁ : x ∈ (chartAt V c₁).source)
    (v : TangentSpace 𝓘(ℝ, V) x) :
    mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V c₁) x v =
      fderiv ℝ ((chartAt V c₁) ∘ (chartAt V c₀).symm) (chartAt V c₀ x)
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V c₀) x v) := by
  haveI : IsManifold 𝓘(ℝ, V) 1 X := IsManifold.of_le (n := ∞) (mod_cast le_top)
  let T : V → V := (chartAt V c₁) ∘ (chartAt V c₀).symm
  have hT_cd : ContDiffAt ℝ ∞ T (chartAt V c₀ x) := chartTrans_contDiffAt hx₀ hx₁
  have hT_md : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) T (chartAt V c₀ x) :=
    (contMDiffAt_iff_contDiffAt.mpr hT_cd).mdifferentiableAt (by exact_mod_cast le_top)
  have hc₀_md : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V c₀) x :=
    (contMDiffOn_chart (n := ∞) (H := V) (x := c₀)).mdifferentiableOn (by exact_mod_cast le_top) x hx₀
      |>.mdifferentiableAt ((chartAt V c₀).open_source.mem_nhds hx₀)
  have hev : (chartAt V c₁ : X → V) =ᶠ[𝓝 x] T ∘ (chartAt V c₀ : X → V) := by
    filter_upwards [(chartAt V c₀).open_source.mem_nhds hx₀] with y hy
    simp only [T, Function.comp_apply, (chartAt V c₀).left_inv hy]
  have hm := hev.mfderiv_eq (I := 𝓘(ℝ, V)) (I' := 𝓘(ℝ, V))
  rw [hm, mfderiv_comp x hT_md hc₀_md, mfderiv_eq_fderiv]
  rfl

/-- Under `max (k + 2) 6 ≤ k₀`, every `W^{k₀, 2}` source direction belongs to the `W^{k, p}`
source model. -/
theorem source_inclusion {a : ThickenedMap J β α} {k : ℕ} {p : ℝ} {k₀ : ℕ}
    (hk : max (k + 2) 6 ≤ k₀) (M : Model a k p) (M₀ : Model a k₀ 2)
    (v : M₀.U) :
    M₀.ξ v ∈ Set.range M.ξ := by
  haveI : IsManifold 𝓘(ℝ, V) ∞ X := W.symp.manifold
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  have hp : IsSobolevExponent (ENNReal.ofReal p) := by
    refine ⟨?_, ENNReal.ofReal_lt_top⟩
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff (lt_trans zero_lt_one M.order.1) |>.mpr M.order.1
  have h₀ : M₀.H.sobolev k₀ 2 (M₀.H.source (M₀.ξ v)) :=
    (M₀.source (M₀.ξ v)).1 ⟨v, rfl⟩
  let s : ∀ z : a.domain.curve.N, TangentSpace 𝓘(ℝ, V) (a.u (a.domain.curve.ν z)) :=
    fun z => M₀.ξ v (a.domain.curve.ν z)
  have hcd₀ : ∀ i₀ j₀, ContDiffOn ℝ k (M₀.H.components s i₀ j₀) (M₀.H.core i₀) := by
    intro i₀ j₀
    have hs := h₀ i₀ j₀
    have h2 : ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) := by norm_num
    rw [h2] at hs
    exact contDiffOn_of_isChartSobolev_two (M₀.H.isOpen i₀) (le_trans (le_max_left _ _) hk) hs.1 hs.2
  rw [M.source]
  intro i j
  let U : Set PlaneCoord :=
    (M.H.coord i).target ∩
      (fun y => a.u (a.domain.curve.ν ((M.H.coord i).symm y))) ⁻¹'
        (chartAt V (M.H.center i)).source
  have hsmooth_u : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, V) ∞ (a.u ∘ a.domain.curve.ν) := a.smooth
  have hU_open : IsOpen U := by
    have hc : ContinuousOn (fun y => a.u (a.domain.curve.ν ((M.H.coord i).symm y)))
        (M.H.coord i).target :=
      hsmooth_u.continuous.comp_continuousOn (M.H.coord i).continuousOn_symm
    exact hc.isOpen_inter_preimage (M.H.coord i).open_target (chartAt V (M.H.center i)).open_source
  have hcore_U : IsChartRelCompact (M.H.core i) U := by
    refine ⟨(M.H.compact i).1, fun y hy => ⟨(M.H.compact i).2 hy, M.H.fits i y hy⟩⟩
  refine isChartSobolev_of_contDiffOn hU_open (M.H.isOpen i) hcore_U hp ?_
  intro y hy
  have hy_tgt : y ∈ (M.H.coord i).target := hy.1
  have hy_src : a.u (a.domain.curve.ν ((M.H.coord i).symm y)) ∈ (chartAt V (M.H.center i)).source :=
    hy.2
  set z := (M.H.coord i).symm y
  obtain ⟨i₀, hz_src₀, hz_core₀⟩ := M₀.H.covers z
  have hz_tgt₀ : M₀.H.coord i₀ z ∈ (M₀.H.coord i₀).target :=
    (M₀.H.coord i₀).map_source hz_src₀
  have hfit₀ : a.u (a.domain.curve.ν z) ∈ (chartAt V (M₀.H.center i₀)).source := by
    have h := M₀.H.fits i₀ (M₀.H.coord i₀ z) (subset_closure hz_core₀)
    rwa [(M₀.H.coord i₀).left_inv hz_src₀] at h
  let φ : PlaneCoord → PlaneCoord := fun y' => M₀.H.coord i₀ ((M.H.coord i).symm y')
  have hφ_cd : ContDiffAt ℝ ∞ φ y := by
    have h1 : ContMDiffAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (M.H.coord i).symm y :=
      (M.H.inv i).contMDiffAt ((M.H.coord i).open_target.mem_nhds hy_tgt)
    have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) ∞ (M₀.H.coord i₀) z :=
      (M₀.H.smooth i₀).contMDiffAt ((M₀.H.coord i₀).open_source.mem_nhds hz_src₀)
    exact contMDiffAt_iff_contDiffAt.mp (h2.comp y h1)
  let g : PlaneCoord → V := fun y' =>
    chartAt V (M₀.H.center i₀) (a.u (a.domain.curve.ν ((M.H.coord i).symm y')))
  have hg_cd : ContDiffAt ℝ ∞ g y := by
    have h1 : ContMDiffAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (M.H.coord i).symm y :=
      (M.H.inv i).contMDiffAt ((M.H.coord i).open_target.mem_nhds hy_tgt)
    have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, V) ∞ (a.u ∘ a.domain.curve.ν) z := hsmooth_u.contMDiffAt
    have h3 : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (chartAt V (M₀.H.center i₀)) (a.u (a.domain.curve.ν z)) :=
      (contMDiffOn_chart (H := V) (x := M₀.H.center i₀)).contMDiffAt
        ((chartAt V (M₀.H.center i₀)).open_source.mem_nhds hfit₀)
    exact contMDiffAt_iff_contDiffAt.mp (h3.comp y (h2.comp y h1))
  let T : V → V := (chartAt V (M.H.center i)) ∘ (chartAt V (M₀.H.center i₀)).symm
  have hT_cd : ContDiffAt ℝ ∞ T (g y) := chartTrans_contDiffAt hfit₀ hy_src
  have hA_cd : ContDiffAt ℝ k (fun y' => fderiv ℝ T (g y')) y := by
    have hfd : ContDiffAt ℝ ∞ (fderiv ℝ T) (g y) := hT_cd.fderiv_right le_rfl
    exact (hfd.comp y hg_cd).of_le (by exact_mod_cast le_top)
  let w : PlaneCoord → V := fun y' =>
    M₀.H.frame.symm (fun j₀ => M₀.H.components s i₀ j₀ (φ y'))
  have hw_cd : ContDiffAt ℝ k w y := by
    have hpi : ContDiffAt ℝ k (fun y' j₀ => M₀.H.components s i₀ j₀ (φ y')) y := by
      refine contDiffAt_pi.2 fun j₀ => ?_
      have h1 : ContDiffAt ℝ k (M₀.H.components s i₀ j₀) (φ y) :=
        (hcd₀ i₀ j₀).contDiffAt ((M₀.H.isOpen i₀).mem_nhds hz_core₀)
      exact h1.comp y (hφ_cd.of_le (by exact_mod_cast le_top))
    exact M₀.H.frame.symm.contDiff.contDiffAt.comp y hpi
  have hprod_cd : ContDiffAt ℝ k (fun y' => M.H.frame (fderiv ℝ T (g y') (w y')) j) y := by
    have h1 : ContDiffAt ℝ k (fun y' => fderiv ℝ T (g y') (w y')) y := hA_cd.clm_apply hw_cd
    have h2 : ContDiffAt ℝ k (fun y' => M.H.frame (fderiv ℝ T (g y') (w y'))) y :=
      M.H.frame.contDiff.contDiffAt.comp y h1
    exact (contDiffAt_pi.1 h2) j
  have hev : (fun y' => M.H.components s i j y') =ᶠ[𝓝 y]
      (fun y' => M.H.frame (fderiv ℝ T (g y') (w y')) j) := by
    have hmem1 : {y' | (M.H.coord i).symm y' ∈ (M₀.H.coord i₀).source} ∈ 𝓝 y :=
      ((M.H.coord i).continuousOn_symm.continuousAt
        ((M.H.coord i).open_target.mem_nhds hy_tgt)).preimage_mem_nhds
          ((M₀.H.coord i₀).open_source.mem_nhds hz_src₀)
    have hmem2 : {y' | a.u (a.domain.curve.ν ((M.H.coord i).symm y')) ∈
        (chartAt V (M₀.H.center i₀)).source} ∈ 𝓝 y :=
      ((hsmooth_u.continuous.continuousAt.comp
        ((M.H.coord i).continuousOn_symm.continuousAt
          ((M.H.coord i).open_target.mem_nhds hy_tgt)))).preimage_mem_nhds
        ((chartAt V (M₀.H.center i₀)).open_source.mem_nhds hfit₀)
    filter_upwards [hU_open.mem_nhds hy, hmem1, hmem2] with y' hy'U hy'src₀ hy'fit₀
    have htr := mfderiv_chartAt_eq_fderiv_trans hy'fit₀ hy'U.2
      (s ((M.H.coord i).symm y'))
    have hw_eq : w y' = mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M₀.H.center i₀))
        (a.u (a.domain.curve.ν ((M.H.coord i).symm y'))) (s ((M.H.coord i).symm y')) := by
      dsimp only [w, Cover.components, φ]
      rw [(M₀.H.coord i₀).left_inv hy'src₀]
      exact M₀.H.frame.symm_apply_apply _
    dsimp only [Cover.components]
    rw [hw_eq, ← htr]
  exact (hprod_cd.congr_of_eventuallyEq hev).contDiffWithinAt

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion
end
