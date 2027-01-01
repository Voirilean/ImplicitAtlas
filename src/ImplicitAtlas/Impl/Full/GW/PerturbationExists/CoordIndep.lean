import ImplicitAtlas.Specs.Full.GW.AtlasCoverage
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.DerivCompat.DbarDeriv
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.DerivCompat.Transport
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion.SourceInclusion

/-!
Coordinate independence of `linearizedDbar` on `SmoothDirection` for an unthickened
pseudo-holomorphic stable map `a : StableMap J β g n`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.PerturbationExists

set_option maxHeartbeats 800000

open Set Filter Topology
open scoped Manifold ContDiff ENNReal
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.DerivCompat
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}

/-- Every smooth direction belongs to the source model `Set.range M.ξ` for any `Model a k p`. -/
theorem smoothDirection_mem_range_xi {ι : Type} [Fintype ι]
    {α : ι → ThickeningDatum g n atlas J} {a : ThickenedMap J β α}
    {k : ℕ} {p : ℝ} (M : Model a k p) {v : Directions a} (hv : SmoothDirection a v) :
    v ∈ Set.range M.ξ := by
  haveI : IsManifold 𝓘(ℝ, V) ∞ X := W.symp.manifold
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  have hp : IsSobolevExponent (ENNReal.ofReal p) := by
    refine ⟨?_, ENNReal.ofReal_lt_top⟩
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans zero_lt_one M.order.1)).mpr M.order.1
  obtain ⟨H₀, hcd₀⟩ := hv
  let s : ∀ z : a.domain.curve.N, TangentSpace 𝓘(ℝ, V) (a.u (a.domain.curve.ν z)) :=
    fun z => v (a.domain.curve.ν z)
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
  have hcore_U : IsChartRelCompact (M.H.core i) U :=
    ⟨(M.H.compact i).1, fun y hy => ⟨(M.H.compact i).2 hy, M.H.fits i y hy⟩⟩
  refine isChartSobolev_of_contDiffOn hU_open (M.H.isOpen i) hcore_U hp ?_
  intro y hy
  have hy_tgt : y ∈ (M.H.coord i).target := hy.1
  have hy_src : a.u (a.domain.curve.ν ((M.H.coord i).symm y)) ∈ (chartAt V (M.H.center i)).source :=
    hy.2
  set z := (M.H.coord i).symm y
  obtain ⟨i₀, hz_src₀, hz_core₀⟩ := H₀.covers z
  have hfit₀ : a.u (a.domain.curve.ν z) ∈ (chartAt V (H₀.center i₀)).source := by
    have h := H₀.fits i₀ (H₀.coord i₀ z) (subset_closure hz_core₀)
    rwa [(H₀.coord i₀).left_inv hz_src₀] at h
  let φ : PlaneCoord → PlaneCoord := fun y' => H₀.coord i₀ ((M.H.coord i).symm y')
  have hφ_cd : ContDiffAt ℝ ∞ φ y := by
    have h1 : ContMDiffAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (M.H.coord i).symm y :=
      (M.H.inv i).contMDiffAt ((M.H.coord i).open_target.mem_nhds hy_tgt)
    have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) ∞ (H₀.coord i₀) z :=
      (H₀.smooth i₀).contMDiffAt ((H₀.coord i₀).open_source.mem_nhds hz_src₀)
    exact contMDiffAt_iff_contDiffAt.mp (h2.comp y h1)
  let g_map : PlaneCoord → V := fun y' =>
    chartAt V (H₀.center i₀) (a.u (a.domain.curve.ν ((M.H.coord i).symm y')))
  have hg_cd : ContDiffAt ℝ ∞ g_map y := by
    have h1 : ContMDiffAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (M.H.coord i).symm y :=
      (M.H.inv i).contMDiffAt ((M.H.coord i).open_target.mem_nhds hy_tgt)
    have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, V) ∞ (a.u ∘ a.domain.curve.ν) z := hsmooth_u.contMDiffAt
    have h3 : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (chartAt V (H₀.center i₀)) (a.u (a.domain.curve.ν z)) :=
      (contMDiffOn_chart (H := V) (x := H₀.center i₀)).contMDiffAt
        ((chartAt V (H₀.center i₀)).open_source.mem_nhds hfit₀)
    exact contMDiffAt_iff_contDiffAt.mp (h3.comp y (h2.comp y h1))
  let T : V → V := (chartAt V (M.H.center i)) ∘ (chartAt V (H₀.center i₀)).symm
  have hT_cd : ContDiffAt ℝ ∞ T (g_map y) := chartTrans_contDiffAt hfit₀ hy_src
  have hA_cd : ContDiffAt ℝ k (fun y' => fderiv ℝ T (g_map y')) y := by
    have hfd : ContDiffAt ℝ ∞ (fderiv ℝ T) (g_map y) := hT_cd.fderiv_right le_rfl
    exact (hfd.comp y hg_cd).of_le (by exact_mod_cast le_top)
  let w : PlaneCoord → V := fun y' =>
    H₀.frame.symm (fun j₀ => H₀.components s i₀ j₀ (φ y'))
  have hw_cd : ContDiffAt ℝ k w y := by
    have hpi : ContDiffAt ℝ k (fun y' j₀ => H₀.components s i₀ j₀ (φ y')) y := by
      refine contDiffAt_pi.2 fun j₀ => ?_
      have h1 : ContDiffAt ℝ k (H₀.components s i₀ j₀) (φ y) :=
        ((hcd₀ i₀ j₀).of_le (by exact_mod_cast le_top)).contDiffAt
          ((H₀.isOpen i₀).mem_nhds hz_core₀)
      exact h1.comp y (hφ_cd.of_le (by exact_mod_cast le_top))
    exact H₀.frame.symm.contDiff.contDiffAt.comp y hpi
  have hprod_cd : ContDiffAt ℝ k (fun y' => M.H.frame (fderiv ℝ T (g_map y') (w y')) j) y := by
    have h1 : ContDiffAt ℝ k (fun y' => fderiv ℝ T (g_map y') (w y')) y := hA_cd.clm_apply hw_cd
    have h2 : ContDiffAt ℝ k (fun y' => M.H.frame (fderiv ℝ T (g_map y') (w y'))) y :=
      M.H.frame.contDiff.contDiffAt.comp y h1
    exact (contDiffAt_pi.1 h2) j
  have hev : (fun y' => M.H.components s i j y') =ᶠ[𝓝 y]
      (fun y' => M.H.frame (fderiv ℝ T (g_map y') (w y')) j) := by
    have hmem1 : {y' | (M.H.coord i).symm y' ∈ (H₀.coord i₀).source} ∈ 𝓝 y :=
      ((M.H.coord i).continuousOn_symm.continuousAt
        ((M.H.coord i).open_target.mem_nhds hy_tgt)).preimage_mem_nhds
          ((H₀.coord i₀).open_source.mem_nhds hz_src₀)
    have hmem2 : {y' | a.u (a.domain.curve.ν ((M.H.coord i).symm y')) ∈
        (chartAt V (H₀.center i₀)).source} ∈ 𝓝 y :=
      ((hsmooth_u.continuous.continuousAt.comp
        ((M.H.coord i).continuousOn_symm.continuousAt
          ((M.H.coord i).open_target.mem_nhds hy_tgt)))).preimage_mem_nhds
        ((chartAt V (H₀.center i₀)).open_source.mem_nhds hfit₀)
    filter_upwards [hU_open.mem_nhds hy, hmem1, hmem2] with y' hy'U hy'src₀ hy'fit₀
    have htr := mfderiv_chartAt_eq_fderiv_trans hy'fit₀ hy'U.2
      (s ((M.H.coord i).symm y'))
    have hw_eq : w y' = mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H₀.center i₀))
        (a.u (a.domain.curve.ν ((M.H.coord i).symm y'))) (s ((M.H.coord i).symm y')) := by
      dsimp only [w, Cover.components, φ]
      rw [(H₀.coord i₀).left_inv hy'src₀]
      exact H₀.frame.symm_apply_apply _
    rw [hw_eq]
    exact congrArg (fun u : V => M.H.frame u j) htr
  exact (hprod_cd.congr_of_eventuallyEq hev).contDiffWithinAt

/-- For an unthickened pseudo-holomorphic map `a`, the linearized Cauchy-Riemann operator on any
smooth direction `v` coincides with the coordinate-independent `dbarChartDeriv`. -/
theorem linearizedDbar_eq_dbarChartDeriv (a : StableMap J β g n)
    {k₀ : ℕ} {p₀ : ℝ} (M : Model (unthickened (atlas := atlas) a) k₀ p₀)
    (c : Coordinates M) {v : Directions (unthickened (atlas := atlas) a)}
    (hv : SmoothDirection (unthickened (atlas := atlas) a) v)
    (z : a.domain.curve.N) (w : TangentSpace 𝓘(ℝ, ℂ) z) :
    linearizedDbar c v z w = dbarChartDeriv (unthickened (atlas := atlas) a) z w v := by
  let a₀ := unthickened (atlas := atlas) a
  haveI : IsManifold 𝓘(ℝ, V) ∞ X := W.symp.manifold
  obtain ⟨u, hu⟩ := smoothDirection_mem_range_xi M hv
  let x : X := a₀.u (a₀.domain.curve.ν z)
  let ξ : V := v (a₀.domain.curve.ν z)
  have hvary : ∀ t : ℝ, vary c (t • u) = fun x' => c.exp (a₀.u x') (t • v x') := fun t => by
    funext x'
    change c.exp (a₀.u x') (M.ξ (t • u) x') = c.exp (a₀.u x') (t • v x')
    rw [map_smul, hu]; rfl
  let R : ℝ → V := fun t =>
    (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x) (vary c (t • u) (a₀.domain.curve.ν z))
      (normalizedDbar J a₀.domain.curve.surface a₀.domain.curve.ν (vary c (t • u)) z w) : V)
  have hR : HasDerivAt R (dbarChartDeriv a₀ z w v) 0 := by
    simpa [R, x, hu] using hasDerivAt_dbar_chart c u z w
  have hR0 : R 0 = 0 := by
    dsimp only [R]
    have hv0 : vary c ((0 : ℝ) • u) = a₀.u := by
      funext x'
      rw [hvary 0]
      simp [c.based]
    rw [hv0]
    have hhol : normalizedDbar J a₀.domain.curve.surface a₀.domain.curve.ν a₀.u z w = 0 :=
      a.hol.2 z w
    rw [hhol, map_zero]
  have htr := hasDerivAt_transport_of_zero c x ξ hR0 hR
  have hmem_ev : ∀ᶠ t : ℝ in 𝓝 0, c.exp x (t • ξ) ∈ (chartAt V x).source := by
    have hcont : ContinuousAt (fun t : ℝ => c.exp x (t • ξ)) 0 :=
      continuousAt_exp_ray c x ξ
    have h0 : c.exp x ((0 : ℝ) • ξ) ∈ (chartAt V x).source := by
      rw [zero_smul, c.based]; exact mem_chart_source V x
    exact hcont.preimage_mem_nhds ((chartAt V x).open_source.mem_nhds h0)
  have hev : (fun t : ℝ => (dbarAlong c v t z w : V)) =ᶠ[𝓝 0]
      (fun t : ℝ =>
        (c.transport x (t • ξ)
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x).symm
            ((chartAt V x) (c.exp x (t • ξ))) (R t)) : V)) := by
    filter_upwards [hmem_ev] with t ht
    dsimp only [dbarAlong, R, x, ξ]
    rw [hvary t]
    have hinv := mfderiv_chartAt_symm_comp x (c.exp (a₀.u (a₀.domain.curve.ν z)) (t • v (a₀.domain.curve.ν z))) ht
      (normalizedDbar J a₀.domain.curve.surface a₀.domain.curve.ν
        (fun x' => c.exp (a₀.u x') (t • v x')) z w)
    rw [hinv]
  have hderiv : HasDerivAt (fun t : ℝ => (show V from dbarAlong c v t z w))
      (dbarChartDeriv a₀ z w v) 0 :=
    HasDerivAt.congr_of_eventuallyEq (F := V) htr hev
  exact hderiv.deriv

/-- A smooth direction has smooth chart components on every cover `H`. -/
theorem smoothDirection_on_cover {ι : Type} [Fintype ι]
    {α : ι → ThickeningDatum g n atlas J} {a : ThickenedMap J β α}
    (H : Cover a) {v : Directions a} (hv : SmoothDirection a v) :
    ∀ i j, ContDiffOn ℝ ∞ (H.source v i j) (H.core i) := by
  haveI : IsManifold 𝓘(ℝ, V) ∞ X := W.symp.manifold
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  obtain ⟨H₀, hcd₀⟩ := hv
  let s : ∀ z : a.domain.curve.N, TangentSpace 𝓘(ℝ, V) (a.u (a.domain.curve.ν z)) :=
    fun z => v (a.domain.curve.ν z)
  intro i j y hy
  have hy_tgt : y ∈ (H.coord i).target := (H.compact i).2 (subset_closure hy)
  have hy_src : a.u (a.domain.curve.ν ((H.coord i).symm y)) ∈ (chartAt V (H.center i)).source :=
    H.fits i y (subset_closure hy)
  set z := (H.coord i).symm y
  obtain ⟨i₀, hz_src₀, hz_core₀⟩ := H₀.covers z
  have hfit₀ : a.u (a.domain.curve.ν z) ∈ (chartAt V (H₀.center i₀)).source := by
    have h := H₀.fits i₀ (H₀.coord i₀ z) (subset_closure hz_core₀)
    rwa [(H₀.coord i₀).left_inv hz_src₀] at h
  let φ : PlaneCoord → PlaneCoord := fun y' => H₀.coord i₀ ((H.coord i).symm y')
  have hφ_cd : ContDiffAt ℝ ∞ φ y := by
    have h1 : ContMDiffAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (H.coord i).symm y :=
      (H.inv i).contMDiffAt ((H.coord i).open_target.mem_nhds hy_tgt)
    have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) ∞ (H₀.coord i₀) z :=
      (H₀.smooth i₀).contMDiffAt ((H₀.coord i₀).open_source.mem_nhds hz_src₀)
    exact contMDiffAt_iff_contDiffAt.mp (h2.comp y h1)
  let g_map : PlaneCoord → V := fun y' =>
    chartAt V (H₀.center i₀) (a.u (a.domain.curve.ν ((H.coord i).symm y')))
  have hg_cd : ContDiffAt ℝ ∞ g_map y := by
    have h1 : ContMDiffAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (H.coord i).symm y :=
      (H.inv i).contMDiffAt ((H.coord i).open_target.mem_nhds hy_tgt)
    have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, V) ∞ (a.u ∘ a.domain.curve.ν) z := a.smooth.contMDiffAt
    have h3 : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (chartAt V (H₀.center i₀)) (a.u (a.domain.curve.ν z)) :=
      (contMDiffOn_chart (H := V) (x := H₀.center i₀)).contMDiffAt
        ((chartAt V (H₀.center i₀)).open_source.mem_nhds hfit₀)
    exact contMDiffAt_iff_contDiffAt.mp (h3.comp y (h2.comp y h1))
  let T : V → V := (chartAt V (H.center i)) ∘ (chartAt V (H₀.center i₀)).symm
  have hT_cd : ContDiffAt ℝ ∞ T (g_map y) := chartTrans_contDiffAt hfit₀ hy_src
  have hA_cd : ContDiffAt ℝ ∞ (fun y' => fderiv ℝ T (g_map y')) y :=
    (hT_cd.fderiv_right le_rfl).comp y hg_cd
  let w : PlaneCoord → V := fun y' =>
    H₀.frame.symm (fun j₀ => H₀.components s i₀ j₀ (φ y'))
  have hw_cd : ContDiffAt ℝ ∞ w y := by
    have hpi : ContDiffAt ℝ ∞ (fun y' j₀ => H₀.components s i₀ j₀ (φ y')) y := by
      refine contDiffAt_pi.2 fun j₀ => ?_
      have h1 : ContDiffAt ℝ ∞ (H₀.components s i₀ j₀) (φ y) :=
        (hcd₀ i₀ j₀).contDiffAt ((H₀.isOpen i₀).mem_nhds hz_core₀)
      exact h1.comp y hφ_cd
    exact H₀.frame.symm.contDiff.contDiffAt.comp y hpi
  have hprod_cd : ContDiffAt ℝ ∞ (fun y' => H.frame (fderiv ℝ T (g_map y') (w y')) j) y := by
    have h1 : ContDiffAt ℝ ∞ (fun y' => fderiv ℝ T (g_map y') (w y')) y := hA_cd.clm_apply hw_cd
    have h2 : ContDiffAt ℝ ∞ (fun y' => H.frame (fderiv ℝ T (g_map y') (w y'))) y :=
      H.frame.contDiff.contDiffAt.comp y h1
    exact (contDiffAt_pi.1 h2) j
  have hev : (fun y' => H.components s i j y') =ᶠ[𝓝 y]
      (fun y' => H.frame (fderiv ℝ T (g_map y') (w y')) j) := by
    have hmem1 : {y' | (H.coord i).symm y' ∈ (H₀.coord i₀).source} ∈ 𝓝 y :=
      ((H.coord i).continuousOn_symm.continuousAt
        ((H.coord i).open_target.mem_nhds hy_tgt)).preimage_mem_nhds
          ((H₀.coord i₀).open_source.mem_nhds hz_src₀)
    have hmem2 : {y' | a.u (a.domain.curve.ν ((H.coord i).symm y')) ∈
        (chartAt V (H₀.center i₀)).source} ∈ 𝓝 y :=
      ((a.smooth.continuous.continuousAt.comp
        ((H.coord i).continuousOn_symm.continuousAt
          ((H.coord i).open_target.mem_nhds hy_tgt)))).preimage_mem_nhds
        ((chartAt V (H₀.center i₀)).open_source.mem_nhds hfit₀)
    have hmem3 : {y' | a.u (a.domain.curve.ν ((H.coord i).symm y')) ∈
        (chartAt V (H.center i)).source} ∈ 𝓝 y :=
      ((a.smooth.continuous.continuousAt.comp
        ((H.coord i).continuousOn_symm.continuousAt
          ((H.coord i).open_target.mem_nhds hy_tgt)))).preimage_mem_nhds
        ((chartAt V (H.center i)).open_source.mem_nhds hy_src)
    filter_upwards [(H.isOpen i).mem_nhds hy, hmem1, hmem2, hmem3] with y' _ hy'src₀ hy'fit₀ hy'src
    have htr := mfderiv_chartAt_eq_fderiv_trans hy'fit₀ hy'src
      (s ((H.coord i).symm y'))
    have hw_eq : w y' = mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H₀.center i₀))
        (a.u (a.domain.curve.ν ((H.coord i).symm y'))) (s ((H.coord i).symm y')) := by
      dsimp only [w, Cover.components, φ]
      rw [(H₀.coord i₀).left_inv hy'src₀]
      exact H₀.frame.symm_apply_apply _
    rw [hw_eq]
    exact congrArg (fun u : V => H.frame u j) htr
  exact (hprod_cd.congr_of_eventuallyEq hev).contDiffWithinAt

theorem smoothDirection_add {ι : Type} [Fintype ι]
    {α : ι → ThickeningDatum g n atlas J} {a : ThickenedMap J β α}
    {v₁ v₂ : Directions a} (hv₁ : SmoothDirection a v₁) (hv₂ : SmoothDirection a v₂) :
    SmoothDirection a (v₁ + v₂) := by
  obtain ⟨H, h₁⟩ := hv₁
  have h₂ := smoothDirection_on_cover H hv₂
  refine ⟨H, fun i j => ?_⟩
  have heq : H.source (v₁ + v₂) i j = fun y => H.source v₁ i j y + H.source v₂ i j y := by
    funext y
    simp only [Cover.source, Cover.components, Pi.add_apply, map_add]
  rw [heq]
  exact (h₁ i j).add (h₂ i j)

theorem smoothDirection_smul {ι : Type} [Fintype ι]
    {α : ι → ThickeningDatum g n atlas J} {a : ThickenedMap J β α}
    (r : ℝ) {v : Directions a} (hv : SmoothDirection a v) :
    SmoothDirection a (r • v) := by
  obtain ⟨H, h⟩ := hv
  refine ⟨H, fun i j => ?_⟩
  have heq : H.source (r • v) i j = fun y => r * H.source v i j y := by
    funext y
    simp only [Cover.source, Cover.components, Pi.smul_apply, map_smul, smul_eq_mul]
  rw [heq]
  exact contDiffOn_const.mul (h i j)

theorem smoothDirection_sub {ι : Type} [Fintype ι]
    {α : ι → ThickeningDatum g n atlas J} {a : ThickenedMap J β α}
    {v₁ v₂ : Directions a} (hv₁ : SmoothDirection a v₁) (hv₂ : SmoothDirection a v₂) :
    SmoothDirection a (v₁ - v₂) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ v₂]
  exact smoothDirection_add hv₁ (smoothDirection_smul (-1) hv₂)

/-- `linearizedDbar` is additive on smooth directions for an unthickened stable map. -/
theorem linearizedDbar_add (a : StableMap J β g n)
    {k₀ : ℕ} {p₀ : ℝ} {M : Model (unthickened (atlas := atlas) a) k₀ p₀}
    (c : Coordinates M) {v₁ v₂ : Directions (unthickened (atlas := atlas) a)}
    (hv₁ : SmoothDirection (unthickened (atlas := atlas) a) v₁)
    (hv₂ : SmoothDirection (unthickened (atlas := atlas) a) v₂) :
    linearizedDbar c (v₁ + v₂) = linearizedDbar c v₁ + linearizedDbar c v₂ := by
  let a₀ := unthickened (atlas := atlas) a
  obtain ⟨u₁, hu₁⟩ := smoothDirection_mem_range_xi M hv₁
  obtain ⟨u₂, hu₂⟩ := smoothDirection_mem_range_xi M hv₂
  funext z w
  change linearizedDbar c (v₁ + v₂) z w = linearizedDbar c v₁ z w + linearizedDbar c v₂ z w
  rw [linearizedDbar_eq_dbarChartDeriv a M c (smoothDirection_add hv₁ hv₂) z w,
    linearizedDbar_eq_dbarChartDeriv a M c hv₁ z w,
    linearizedDbar_eq_dbarChartDeriv a M c hv₂ z w]
  have hd₁ : DifferentiableAt ℝ (xiChart a₀ v₁ z) (chartAt ℂ z z) := by
    rw [← hu₁]; exact differentiableAt_xiChart M u₁ z
  have hd₂ : DifferentiableAt ℝ (xiChart a₀ v₂ z) (chartAt ℂ z z) := by
    rw [← hu₂]; exact differentiableAt_xiChart M u₂ z
  have hxi : xiChart a₀ (v₁ + v₂) z = fun y => xiChart a₀ v₁ z y + xiChart a₀ v₂ z y := by
    funext y; simp [xiChart, map_add]
  unfold dbarChartDeriv
  dsimp only
  rw [hxi, fderiv_add hd₁ hd₂]
  simp only [ContinuousLinearMap.add_apply, Pi.add_apply, map_add]
  rw [show (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (a₀.u (a₀.domain.curve.ν z)))
        (a₀.u (a₀.domain.curve.ν z)) (v₁ (a₀.domain.curve.ν z)) +
        mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (a₀.u (a₀.domain.curve.ν z)))
        (a₀.u (a₀.domain.curve.ν z)) (v₂ (a₀.domain.curve.ν z)),
        fderiv ℝ (xiChart a₀ v₁ z) (chartAt ℂ z z) (a₀.domain.curve.surface.j z w) +
        fderiv ℝ (xiChart a₀ v₂ z) (chartAt ℂ z z) (a₀.domain.curve.surface.j z w)) =
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (a₀.u (a₀.domain.curve.ν z)))
        (a₀.u (a₀.domain.curve.ν z)) (v₁ (a₀.domain.curve.ν z)),
        fderiv ℝ (xiChart a₀ v₁ z) (chartAt ℂ z z) (a₀.domain.curve.surface.j z w)) +
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (a₀.u (a₀.domain.curve.ν z)))
        (a₀.u (a₀.domain.curve.ν z)) (v₂ (a₀.domain.curve.ν z)),
        fderiv ℝ (xiChart a₀ v₂ z) (chartAt ℂ z z) (a₀.domain.curve.surface.j z w)) from rfl,
    map_add]
  module

/-- `linearizedDbar` is homogeneous on smooth directions for an unthickened stable map. -/
theorem linearizedDbar_smul (a : StableMap J β g n)
    {k₀ : ℕ} {p₀ : ℝ} {M : Model (unthickened (atlas := atlas) a) k₀ p₀}
    (c : Coordinates M) (r : ℝ) {v : Directions (unthickened (atlas := atlas) a)}
    (hv : SmoothDirection (unthickened (atlas := atlas) a) v) :
    linearizedDbar c (r • v) = r • linearizedDbar c v := by
  let a₀ := unthickened (atlas := atlas) a
  obtain ⟨u, hu⟩ := smoothDirection_mem_range_xi M hv
  funext z w
  change linearizedDbar c (r • v) z w = r • linearizedDbar c v z w
  rw [linearizedDbar_eq_dbarChartDeriv a M c (smoothDirection_smul r hv) z w,
    linearizedDbar_eq_dbarChartDeriv a M c hv z w]
  have hd : DifferentiableAt ℝ (xiChart a₀ v z) (chartAt ℂ z z) := by
    rw [← hu]; exact differentiableAt_xiChart M u z
  have hxi : xiChart a₀ (r • v) z = fun y => r • xiChart a₀ v z y := by
    funext y; simp [xiChart, map_smul]
  unfold dbarChartDeriv
  dsimp only
  rw [hxi, fderiv_const_smul hd r]
  simp only [ContinuousLinearMap.smul_apply, Pi.smul_apply, map_smul]
  rw [show (r • mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (a₀.u (a₀.domain.curve.ν z)))
        (a₀.u (a₀.domain.curve.ν z)) (v (a₀.domain.curve.ν z)),
        r • fderiv ℝ (xiChart a₀ v z) (chartAt ℂ z z) (a₀.domain.curve.surface.j z w)) =
      r • (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (a₀.u (a₀.domain.curve.ν z)))
        (a₀.u (a₀.domain.curve.ν z)) (v (a₀.domain.curve.ν z)),
        fderiv ℝ (xiChart a₀ v z) (chartAt ℂ z z) (a₀.domain.curve.surface.j z w)) from rfl,
    map_smul]
  module

/-- `HitsSmoothCokernel` is independent of the choice of vertical model and coordinates on an
unthickened pseudo-holomorphic stable map `a`. -/
theorem hitsSmoothCokernel_of_eq (a : StableMap J β g n)
    {k₀ k₁ : ℕ} {p₀ p₁ : ℝ}
    {M₀ : Model (unthickened (atlas := atlas) a) k₀ p₀} (c₀ : Coordinates M₀)
    {M₁ : Model (unthickened (atlas := atlas) a) k₁ p₁} (c₁ : Coordinates M₁)
    {m : ℕ} {lam : (Fin m → ℝ) →ₗ[ℝ] NormalizedSections J a.domain a.u}
    (h : HitsSmoothCokernel (a := unthickened (atlas := atlas) a) c₀ lam) :
    HitsSmoothCokernel (a := unthickened (atlas := atlas) a) c₁ lam := by
  intro η hη
  obtain ⟨v, hv, e, heq⟩ := h η hη
  refine ⟨v, hv, e, ?_⟩
  have hlin : linearizedDbar c₁ v = linearizedDbar c₀ v := by
    funext z w
    rw [linearizedDbar_eq_dbarChartDeriv a M₁ c₁ hv z w,
      linearizedDbar_eq_dbarChartDeriv a M₀ c₀ hv z w]
  rw [hlin]
  exact heq

end ImplicitAtlas.Impl.Full.GW.PerturbationExists
end
