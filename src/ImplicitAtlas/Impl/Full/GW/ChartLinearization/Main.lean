import ImplicitAtlas.Specs.Full.GW.AtlasCoverage
import ImplicitAtlas.Specs.Full.GW.GromovWitten
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up.SmoothSobolev
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange.LinearizedId

/-!
# Pardon §9.2 · Chart derivatives and the linearized `∂̄` operator

Links the Fréchet derivative of a vertical chart `b.F` at `b.center` (when `a.param = 0`)
to `linearizedDbar` and the pulled-back perturbation terms, and proves cover-independence
of `SmoothDirection` inclusion into `Set.range M.ξ`.
-/

noncomputable section

open scoped Manifold ContDiff ENNReal Topology BigOperators
open Set Filter Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange

namespace ImplicitAtlas.Impl.Full.GW.ChartLinearization.Main

section Helpers

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X]
  {W : ClosedSymplectic V X} {atlas : ThickeningAtlas} {J : TameJ W}
  {β : H₂ X} {g n : ℕ} {ι : Type} [Fintype ι]
  {α : ι → ThickeningDatum g n atlas J} {a : ThickenedMap J β α}

/-- Pointwise evaluation `w ↦ M.η w z v` is a continuous linear map `M.Y →L[ℝ] V`. -/
lemma exists_evalZV_CLM {k : ℕ} {p : ℝ} (M : Model a k p)
    (z : a.domain.curve.N) (v : TangentSpace 𝓘(ℝ, ℂ) z) :
    ∃ ev : M.Y →L[ℝ] V, ∀ w : M.Y, ev w = M.η w z v := by
  letI : IsManifold 𝓘(ℝ, V) ∞ X := J.ac.manifold
  haveI : IsManifold 𝓘(ℝ, V) 1 X := IsManifold.of_le (n := ∞) (mod_cast le_top)
  letI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  haveI : IsManifold 𝓘(ℝ, ℂ) 1 a.domain.curve.N := IsManifold.of_le (n := ∞) (mod_cast le_top)
  obtain ⟨ic, hz_src, hy_core⟩ := M.H.covers z
  set y : PlaneCoord := M.H.coord ic z
  have hsymm_y : (M.H.coord ic).symm y = z := (M.H.coord ic).left_inv hz_src
  set x : X := a.u (a.domain.curve.ν z)
  have hx : x ∈ (chartAt V (M.H.center ic)).source := by
    have hfit := M.H.fits ic y (subset_closure hy_core)
    rwa [hsymm_y] at hfit
  -- Inverse of `mfderiv (chartAt V (M.H.center ic)) x`
  have hmd1 : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center ic)) x :=
    ((mdifferentiable_chart (I := 𝓘(ℝ, V)) (M.H.center ic)).1 x hx).mdifferentiableAt
      ((chartAt V (M.H.center ic)).open_source.mem_nhds hx)
  have hmd2 : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center ic)).symm
      ((chartAt V (M.H.center ic)) x) :=
    ((mdifferentiable_chart (I := 𝓘(ℝ, V)) (M.H.center ic)).2 _
      ((chartAt V (M.H.center ic)).map_source hx)).mdifferentiableAt
      ((chartAt V (M.H.center ic)).open_target.mem_nhds ((chartAt V (M.H.center ic)).map_source hx))
  have hinv_X : (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center ic)).symm
        ((chartAt V (M.H.center ic)) x)).comp
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center ic)) x) = ContinuousLinearMap.id ℝ _ := by
    have hcomp := mfderiv_comp x hmd2 hmd1
    have hev : ((chartAt V (M.H.center ic)).symm ∘ chartAt V (M.H.center ic)) =ᶠ[𝓝 x] id :=
      Filter.eventually_of_mem ((chartAt V (M.H.center ic)).open_source.mem_nhds hx) fun x' hx' =>
        (chartAt V (M.H.center ic)).left_inv hx'
    rw [← hcomp, hev.mfderiv_eq, mfderiv_id]
  -- Inverse of `mfderiv (M.H.coord ic) z`
  have hmd_ic : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (M.H.coord ic) z :=
    ((M.H.smooth ic).mdifferentiableOn (by simp)).mdifferentiableAt
      ((M.H.coord ic).open_source.mem_nhds hz_src)
  have hmd_ic_inv : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord ic).symm y :=
    ((M.H.inv ic).mdifferentiableOn (by simp)).mdifferentiableAt
      ((M.H.coord ic).open_target.mem_nhds ((M.H.coord ic).map_source hz_src))
  have hinv_N : (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord ic).symm y).comp
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (M.H.coord ic) z) = ContinuousLinearMap.id ℝ _ := by
    have hcomp := mfderiv_comp z hmd_ic_inv hmd_ic
    have hev : ((M.H.coord ic).symm ∘ M.H.coord ic) =ᶠ[𝓝 z] id :=
      Filter.eventually_of_mem ((M.H.coord ic).open_source.mem_nhds hz_src) fun z' hz' =>
        (M.H.coord ic).left_inv hz'
    change (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord ic).symm ((M.H.coord ic).toPartialEquiv.1 z)).comp
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (M.H.coord ic).toPartialEquiv.1 z) = _
    rw [← hcomp]
    exact hev.mfderiv_eq.trans (mfderiv_id (I := 𝓘(ℝ, ℂ)))
  -- Coordinate evaluation CLMs for each `(l, j)`
  choose ev_lj hev_lj using fun (l : Fin 2) (j : Fin M.H.dim) =>
    exists_targetEvalCLM M l ic j hy_core
  set v_coord : PlaneCoord := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (M.H.coord ic) z v
  set L_inv : V →L[ℝ] V :=
    mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center ic)).symm ((chartAt V (M.H.center ic)) x)
  refine ⟨∑ l : Fin 2, v_coord l •
    (L_inv.comp ((M.H.frame.symm : (Fin M.H.dim → ℝ) →L[ℝ] V).comp
      (ContinuousLinearMap.pi fun j => ev_lj l j))), fun w => ?_⟩
  have hdec_v : v_coord = ∑ l : Fin 2, v_coord l • planeDir l := by
    ext k'; fin_cases k' <;> simp [Fin.sum_univ_two, planeDir]
  have hv_eq : v = ∑ l : Fin 2, v_coord l •
      mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord ic).symm y (planeDir l) := by
    have h1 : v = mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord ic).symm y v_coord :=
      (DFunLike.congr_fun hinv_N v).symm
    conv_lhs => rw [h1, hdec_v, map_sum]
    simp only [map_smul]
  obtain ⟨L, hL⟩ := (((M.target (M.η w)).1 ⟨w, rfl⟩).1 z).1
  have hη_lin : M.η w z v = ∑ l : Fin 2, v_coord l •
      M.η w z (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord ic).symm y (planeDir l)) := by
    conv_lhs => rw [hv_eq]
    rw [hL, map_sum]
    simp only [map_smul]
  rw [hη_lin]
  simp only [ContinuousLinearMap.coe_sum', ContinuousLinearMap.coe_smul',
    ContinuousLinearMap.coe_comp', ContinuousLinearMap.coe_pi', Finset.sum_apply, Pi.smul_apply,
    Function.comp_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  congr 1
  have hpi : (fun j => ev_lj l j w) =
      M.H.frame (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center ic)) x
        (M.η w z (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord ic).symm y (planeDir l)))) := by
    ext j
    rw [hev_lj l j w]
    unfold Cover.target Cover.components
    dsimp only
    rw [hsymm_y]
  change L_inv (M.H.frame.symm (fun j => ev_lj l j w)) = _
  rw [hpi, ContinuousLinearEquiv.symm_apply_apply]
  exact DFunLike.congr_fun hinv_X _

/-- (M1): Smooth directions are cover-independent and lie in `Set.range M.ξ`. -/
theorem mem_range_ξ_of_smoothDirection {k : ℕ} {p : ℝ} (M : Model a k p)
    (w : Directions a) (hw : SmoothDirection a w) : w ∈ Set.range M.ξ := by
  letI : IsManifold 𝓘(ℝ, V) ∞ X := J.ac.manifold
  letI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  obtain ⟨H₀, hH₀⟩ := hw
  rw [M.source]
  intro i j
  have hpt : ∀ y ∈ closure (M.H.core i), ContDiffAt ℝ ∞ (M.H.source w i j) y := by
    intro y hy
    have hy_tgt : y ∈ (M.H.coord i).target := (M.H.compact i).2 hy
    set z : a.domain.curve.N := (M.H.coord i).symm y
    have hz_src : z ∈ (M.H.coord i).source := (M.H.coord i).map_target hy_tgt
    obtain ⟨i₀, hz_src₀, hy₀_core⟩ := H₀.covers z
    set e₀ := trivializationAt V (TangentSpace 𝓘(ℝ, V) : X → Type) (H₀.center i₀)
    set e := trivializationAt V (TangentSpace 𝓘(ℝ, V) : X → Type) (M.H.center i)
    set ψ : PlaneCoord → PlaneCoord := fun y' => H₀.coord i₀ ((M.H.coord i).symm y')
    set u_loc : PlaneCoord → X := fun y' => a.u (a.domain.curve.ν ((M.H.coord i).symm y'))
    -- `u_loc` is smooth at `y`
    have hu_smooth : ContMDiffAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, V) ∞ u_loc y := by
      have hinv : ContMDiffAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (M.H.coord i).symm y :=
        (M.H.inv i).contMDiffAt ((M.H.coord i).open_target.mem_nhds hy_tgt)
      exact a.smooth.contMDiffAt.comp y hinv
    -- `ψ` is smooth at `y`
    have hψ_smooth : ContMDiffAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord) ∞ ψ y := by
      have hinv : ContMDiffAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (M.H.coord i).symm y :=
        (M.H.inv i).contMDiffAt ((M.H.coord i).open_target.mem_nhds hy_tgt)
      have hfwd : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) ∞ (H₀.coord i₀) z :=
        (H₀.smooth i₀).contMDiffAt ((H₀.coord i₀).open_source.mem_nhds hz_src₀)
      exact hfwd.comp y hinv
    -- `y' ↦ H₀.frame.symm (fun j₀ => H₀.source w i₀ j₀ (ψ y'))` is smooth at `y`
    have hvec_smooth : ContMDiffAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, V) ∞
        (fun y' => H₀.frame.symm (fun j₀ => H₀.source w i₀ j₀ (ψ y'))) y := by
      have hpi : ContDiffAt ℝ ∞ (fun y' j₀ => H₀.source w i₀ j₀ (ψ y')) y := by
        rw [contDiffAt_pi]
        intro j₀
        have hs : ContDiffAt ℝ ∞ (H₀.source w i₀ j₀) (ψ y) :=
          (hH₀ i₀ j₀).contDiffAt ((H₀.isOpen i₀).mem_nhds hy₀_core)
        exact hs.comp y (contMDiffAt_iff_contDiffAt.1 hψ_smooth)
      exact (H₀.frame.symm.contDiff.contDiffAt.comp y hpi).contMDiffAt
    -- Local expression via `e` and `e₀.symm`
    set g_loc : PlaneCoord → ℝ := fun y' =>
      M.H.frame (e (e₀.toPartialHomeomorph.symm
        (u_loc y', H₀.frame.symm (fun j₀ => H₀.source w i₀ j₀ (ψ y'))))).2 j
    have hx_e : u_loc y ∈ e.baseSet := M.H.fits i y hy
    have hx_e₀ : u_loc y ∈ e₀.baseSet := by
      have hfit₀ := H₀.fits i₀ (ψ y) (subset_closure hy₀_core)
      have hsymm₀ : (H₀.coord i₀).symm (ψ y) = z := (H₀.coord i₀).left_inv hz_src₀
      rwa [hsymm₀] at hfit₀
    have hg_smooth : ContDiffAt ℝ ∞ g_loc y := by
      have hpair : ContMDiffAt 𝓘(ℝ, PlaneCoord) (𝓘(ℝ, V).prod 𝓘(ℝ, V)) ∞
          (fun y' => (u_loc y', H₀.frame.symm (fun j₀ => H₀.source w i₀ j₀ (ψ y')))) y :=
        hu_smooth.prod_mk hvec_smooth
      have he₀_symm : ContMDiffAt (𝓘(ℝ, V).prod 𝓘(ℝ, V)) 𝓘(ℝ, V).tangent ∞
          e₀.toPartialHomeomorph.symm
          (u_loc y, H₀.frame.symm (fun j₀ => H₀.source w i₀ j₀ (ψ y))) :=
        (Trivialization.contMDiffOn_symm (IB := 𝓘(ℝ, V)) (n := ∞) e₀).contMDiffAt
          (e₀.open_target.mem_nhds (e₀.mem_target.2 hx_e₀))
      have hpt_tb : e₀.toPartialHomeomorph.symm
          (u_loc y, H₀.frame.symm (fun j₀ => H₀.source w i₀ j₀ (ψ y))) ∈ e.source := by
        rw [e.mem_source]
        have hproj : (e₀.toPartialHomeomorph.symm
            (u_loc y, H₀.frame.symm (fun j₀ => H₀.source w i₀ j₀ (ψ y)))).proj = u_loc y :=
          e₀.proj_symm_apply (e₀.mem_target.2 hx_e₀)
        rw [hproj]
        exact hx_e
      have he_fwd : ContMDiffAt 𝓘(ℝ, V).tangent (𝓘(ℝ, V).prod 𝓘(ℝ, V)) ∞ e
          (e₀.toPartialHomeomorph.symm
            (u_loc y, H₀.frame.symm (fun j₀ => H₀.source w i₀ j₀ (ψ y)))) :=
        (Trivialization.contMDiffOn (IB := 𝓘(ℝ, V)) (n := ∞) e).contMDiffAt
          (e.open_source.mem_nhds hpt_tb)
      have hcomp := (he_fwd.comp y (he₀_symm.comp y hpair)).snd
      have hcomp_cd : ContDiffAt ℝ ∞
          (fun y' => (e (e₀.toPartialHomeomorph.symm
            (u_loc y', H₀.frame.symm (fun j₀ => H₀.source w i₀ j₀ (ψ y'))))).2) y :=
        contMDiffAt_iff_contDiffAt.1 hcomp
      exact (((ContinuousLinearMap.proj (R := ℝ) j).comp
        (M.H.frame : V →L[ℝ] (Fin M.H.dim → ℝ))).contDiff.contDiffAt).comp y hcomp_cd
    -- `g_loc =ᶠ[𝓝 y] M.H.source w i j`
    have hev : M.H.source w i j =ᶠ[𝓝 y] g_loc := by
      have h1 : ∀ᶠ y' in 𝓝 y, y' ∈ (M.H.coord i).target :=
        (M.H.coord i).open_target.mem_nhds hy_tgt
      have h2 : ∀ᶠ y' in 𝓝 y, (M.H.coord i).symm y' ∈ (H₀.coord i₀).source :=
        ((M.H.inv i).continuousOn.continuousAt
          ((M.H.coord i).open_target.mem_nhds hy_tgt)).preimage_mem_nhds
          ((H₀.coord i₀).open_source.mem_nhds hz_src₀)
      have h3 : ∀ᶠ y' in 𝓝 y, ψ y' ∈ H₀.core i₀ :=
        hψ_smooth.continuousAt.preimage_mem_nhds ((H₀.isOpen i₀).mem_nhds hy₀_core)
      have h4 : ∀ᶠ y' in 𝓝 y, u_loc y' ∈ (chartAt V (M.H.center i)).source :=
        hu_smooth.continuousAt.preimage_mem_nhds
          ((chartAt V (M.H.center i)).open_source.mem_nhds hx_e)
      filter_upwards [h1, h2, h3, h4] with y' _ hy'2 hy'3 hy'4
      set z' := (M.H.coord i).symm y'
      set x' := u_loc y'
      have hsymm₀' : (H₀.coord i₀).symm (ψ y') = z' := (H₀.coord i₀).left_inv hy'2
      have hx'₀ : x' ∈ e₀.baseSet := by
        have hfit₀ := H₀.fits i₀ (ψ y') (subset_closure hy'3)
        rwa [hsymm₀'] at hfit₀
      -- Recover `⟨x', w (ν z')⟩` from `e₀.symm`
      have hsrc₀' : (⟨x', w (a.domain.curve.ν z')⟩ : TangentBundle 𝓘(ℝ, V) X) ∈ e₀.source :=
        e₀.mem_source.2 hx'₀
      have hmf₀ : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H₀.center i₀)) x' =
          e₀.continuousLinearMapAt ℝ x' := by
        rw [mfderiv_chartAt_eq_tangentCoordChange hx'₀]
        exact (TangentBundle.trivializationAt_continuousLinearMapAt hx'₀).symm
      have hkey₀ : (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H₀.center i₀)) x'
            (w (a.domain.curve.ν z')) : V) =
          (e₀ ⟨x', w (a.domain.curve.ν z')⟩).2 :=
        (DFunLike.congr_fun hmf₀ _).trans
          (congrFun (e₀.coe_linearMapAt_of_mem (R := ℝ) hx'₀) _)
      have hrec : e₀.toPartialHomeomorph.symm
            (x', H₀.frame.symm (fun j₀ => H₀.source w i₀ j₀ (ψ y'))) =
          ⟨x', w (a.domain.curve.ν z')⟩ := by
        have hfr₀ : (fun j₀ => H₀.source w i₀ j₀ (ψ y')) =
            H₀.frame (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H₀.center i₀)) x'
              (w (a.domain.curve.ν z'))) := by
          ext j₀
          unfold Cover.source Cover.components
          dsimp only
          rw [hsymm₀']
        rw [hfr₀, ContinuousLinearEquiv.symm_apply_apply]
        refine Eq.trans (congrArg (fun v' : V => e₀.toPartialHomeomorph.symm (x', v')) hkey₀) ?_
        exact (congrArg e₀.toPartialHomeomorph.symm (e₀.mk_proj_snd hsrc₀')).trans
          (e₀.toPartialHomeomorph.left_inv hsrc₀')
      -- Evaluate `e` on `⟨x', w (ν z')⟩`
      have hmf : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)) x' =
          e.continuousLinearMapAt ℝ x' := by
        rw [mfderiv_chartAt_eq_tangentCoordChange hy'4]
        exact (TangentBundle.trivializationAt_continuousLinearMapAt hy'4).symm
      have hkey : (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)) x'
            (w (a.domain.curve.ν z')) : V) =
          (e ⟨x', w (a.domain.curve.ν z')⟩).2 :=
        (DFunLike.congr_fun hmf _).trans
          (congrFun (e.coe_linearMapAt_of_mem (R := ℝ) hy'4) _)
      dsimp only [g_loc]
      rw [hrec, ← hkey]
      rfl
    exact hg_smooth.congr_of_eventuallyEq hev
  -- Open neighborhood of `closure (M.H.core i)` where `M.H.source w i j` is `C^k`
  have hO_open : IsOpen {y : PlaneCoord | ContDiffAt ℝ (k : ℕ) (M.H.source w i j) y} := by
    rw [isOpen_iff_mem_nhds]
    intro y (hy : ContDiffAt ℝ (k : ℕ) (M.H.source w i j) y)
    exact hy.eventually (by simp)
  have hsub : closure (M.H.core i) ⊆
      {y : PlaneCoord | ContDiffAt ℝ (k : ℕ) (M.H.source w i j) y} :=
    fun y hy => show ContDiffAt ℝ (k : ℕ) (M.H.source w i j) y from
      (hpt y hy).of_le (mod_cast le_top)
  have hfO : ContDiffOn ℝ (k : ℕ) (M.H.source w i j)
      {y : PlaneCoord | ContDiffAt ℝ (k : ℕ) (M.H.source w i j) y} :=
    fun y (hy : ContDiffAt ℝ (k : ℕ) (M.H.source w i j) y) => hy.contDiffWithinAt
  exact ⟨isChartSobolev_of_contDiffOn (M.H.isOpen i) hO_open (M.H.compact i).1 hsub hfO,
    hfO.continuousOn.mono (subset_closure.trans hsub)⟩

/-- (M2): At `a.param = 0`, the derivative of `b.F` in the `u`-direction equals `linearizedDbar`. -/
theorem fderiv_fst_eq_linearizedDbar (ha : a.param = 0)
    {k : ℕ} {p : ℝ} (M : Model a k p) (b : Chart M) (u : M.U) :
    M.η (fderiv ℝ b.F b.center (u, 0)) = linearizedDbar b.toCoordinates (M.ξ u) := by
  have hcenter : b.center = ((0 : M.U), (0 : M.E)) := by
    simp [Chart.center, ha]
  have hF_diff : HasFDerivAt b.F (fderiv ℝ b.F b.center) b.center := by
    have hmem : b.center ∈ b.radius ×ˢ (Set.univ : Set M.E) := ⟨b.zero_mem, trivial⟩
    have hopen : IsOpen (b.radius ×ˢ (Set.univ : Set M.E)) := b.isOpen.prod isOpen_univ
    exact ((b.differentiable.contDiffAt (hopen.mem_nhds hmem)).differentiableAt le_rfl).hasFDerivAt
  funext z v
  obtain ⟨ev, hev⟩ := exists_evalZV_CLM M z v
  have hline : HasDerivAt (fun s : ℝ => (s • u, (0 : M.E))) (u, (0 : M.E)) (0 : ℝ) := by
    have h1 : HasDerivAt (fun s : ℝ => s • u) u (0 : ℝ) := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const u
    exact h1.prod (hasDerivAt_const (0 : ℝ) (0 : M.E))
  have hcomp : HasDerivAt (fun s : ℝ => ev (b.F (s • u, (0 : M.E))))
      (ev (fderiv ℝ b.F b.center (u, (0 : M.E)))) (0 : ℝ) := by
    have h0 : ((0 : ℝ) • u, (0 : M.E)) = b.center := by simp [hcenter]
    have hF0 : HasFDerivAt (ev ∘ b.F) (ev.comp (fderiv ℝ b.F b.center))
        ((0 : ℝ) • u, (0 : M.E)) := by
      rw [h0]
      exact ev.hasFDerivAt.comp b.center hF_diff
    simpa [Function.comp_def] using hF0.comp_hasDerivAt (0 : ℝ) hline
  have heq : (fun s : ℝ => ev (b.F (s • u, (0 : M.E)))) =ᶠ[𝓝 (0 : ℝ)]
      fun s : ℝ => (show V from dbarAlong b.toCoordinates (M.ξ u) s z v) := by
    have hs_rad : ∀ᶠ s : ℝ in 𝓝 (0 : ℝ), s • u ∈ b.radius :=
      (continuous_id.smul continuous_const).continuousAt.preimage_mem_nhds
        (by simpa [zero_smul] using b.isOpen.mem_nhds b.zero_mem)
    filter_upwards [hs_rad] with s hs
    rw [hev, b.equation (s • u, (0 : M.E)) hs]
    unfold raw dbarAlong vary GW.residual
    simp only [map_zero, Pi.zero_apply, Finset.sum_const_zero, add_zero]
    rw [M.ξ.map_smul s u]
    rfl
  have hd : HasDerivAt (fun s : ℝ => (show V from dbarAlong b.toCoordinates (M.ξ u) s z v))
      (M.η (fderiv ℝ b.F b.center (u, (0 : M.E))) z v) (0 : ℝ) := by
    rw [← hev]
    exact hcomp.congr_of_eventuallyEq heq.symm
  exact hd.deriv.symm

/-- (M3): At `a.param = 0`, the derivative of `b.F` in the `e`-direction equals the pulled-back
perturbation sum. -/
theorem fderiv_snd_eq_pulled_sum (ha : a.param = 0)
    {k : ℕ} {p : ℝ} (M : Model a k p) (b : Chart M) (e : M.E) :
    M.η (fderiv ℝ b.F b.center (0, e)) =
      ∑ i, (α i).pulled a.domain a.u (a.φ i) (M.coeff e i) := by
  have hcenter : b.center = ((0 : M.U), (0 : M.E)) := by
    simp [Chart.center, ha]
  have hdbar0 : normalizedDbar J a.domain.curve.surface a.domain.curve.ν a.u = 0 := by
    have h := a.equation
    rw [ha] at h
    simpa [GW.residual] using h
  have hF_diff : HasFDerivAt b.F (fderiv ℝ b.F b.center) b.center := by
    have hmem : b.center ∈ b.radius ×ˢ (Set.univ : Set M.E) := ⟨b.zero_mem, trivial⟩
    have hopen : IsOpen (b.radius ×ˢ (Set.univ : Set M.E)) := b.isOpen.prod isOpen_univ
    exact ((b.differentiable.contDiffAt (hopen.mem_nhds hmem)).differentiableAt le_rfl).hasFDerivAt
  funext z v
  obtain ⟨ev, hev⟩ := exists_evalZV_CLM M z v
  have hline : HasDerivAt (fun s : ℝ => ((0 : M.U), s • e)) ((0 : M.U), e) (0 : ℝ) := by
    have h2 : HasDerivAt (fun s : ℝ => s • e) e (0 : ℝ) := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const e
    exact (hasDerivAt_const (0 : ℝ) (0 : M.U)).prod h2
  have hcomp : HasDerivAt (fun s : ℝ => ev (b.F ((0 : M.U), s • e)))
      (ev (fderiv ℝ b.F b.center ((0 : M.U), e))) (0 : ℝ) := by
    have h0 : ((0 : M.U), (0 : ℝ) • e) = b.center := by simp [hcenter]
    have hF0 : HasFDerivAt (ev ∘ b.F) (ev.comp (fderiv ℝ b.F b.center))
        ((0 : M.U), (0 : ℝ) • e) := by
      rw [h0]
      exact ev.hasFDerivAt.comp b.center hF_diff
    simpa [Function.comp_def] using hF0.comp_hasDerivAt (0 : ℝ) hline
  set rhs : V := (∑ i, (α i).pulled a.domain a.u (a.φ i) (M.coeff e i)) z v
  have heq : (fun s : ℝ => ev (b.F ((0 : M.U), s • e))) = fun s : ℝ => s • rhs := by
    funext s
    rw [hev, b.equation ((0 : M.U), s • e) b.zero_mem]
    unfold raw
    dsimp only
    rw [vary_zero b.toCoordinates, b.extendsMap.1, hdbar0]
    have hξ0 : M.ξ 0 (a.domain.curve.ν z) = 0 := by simp
    rw [hξ0, b.identity]
    unfold GW.residual
    rw [zero_add]
    simp only [map_smul, Pi.smul_apply, Finset.sum_apply, Finset.smul_sum, rhs]
  have hrhs : HasDerivAt (fun s : ℝ => s • rhs) rhs (0 : ℝ) := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const rhs
  rw [← hev]
  exact (heq ▸ hcomp).unique hrhs

end Helpers

/-- Main conjunction for `verify_XT3_GW_ATLAS_LINEARIZATION`. -/
theorem proved :
    (∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {X : Type} [TopologicalSpace X]
        [ChartedSpace V X] (W : ClosedSymplectic V X) (atlas : ThickeningAtlas) (J : TameJ W)
        (β : H₂ X) (g n : ℕ) (ι : Type) [Fintype ι]
        (α : ι → ThickeningDatum g n atlas J) (a : ThickenedMap J β α) (k : ℕ) (p : ℝ)
        (M : Vertical.Model a k p) (w : Vertical.Directions a),
        SmoothDirection a w → w ∈ Set.range M.ξ) ∧
    (∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {X : Type} [TopologicalSpace X]
        [ChartedSpace V X] (W : ClosedSymplectic V X) (atlas : ThickeningAtlas) (J : TameJ W)
        (β : H₂ X) (g n : ℕ) (ι : Type) [Fintype ι]
        (α : ι → ThickeningDatum g n atlas J) (a : ThickenedMap J β α), a.param = 0 →
        ∀ (k : ℕ) (p : ℝ) (M : Vertical.Model a k p) (b : Vertical.Chart M) (u : M.U),
          M.η (fderiv ℝ b.F b.center (u, 0)) = linearizedDbar b.toCoordinates (M.ξ u)) ∧
    (∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {X : Type} [TopologicalSpace X]
        [ChartedSpace V X] (W : ClosedSymplectic V X) (atlas : ThickeningAtlas) (J : TameJ W)
        (β : H₂ X) (g n : ℕ) (ι : Type) [Fintype ι]
        (α : ι → ThickeningDatum g n atlas J) (a : ThickenedMap J β α), a.param = 0 →
        ∀ (k : ℕ) (p : ℝ) (M : Vertical.Model a k p) (b : Vertical.Chart M) (e : M.E),
          M.η (fderiv ℝ b.F b.center (0, e))
            = ∑ i, (α i).pulled a.domain a.u (a.φ i) (M.coeff e i)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro V _ _ X _ _ W atlas J β g n ι _ α a k p M w hw
    exact mem_range_ξ_of_smoothDirection M w hw
  · intro V _ _ X _ _ W atlas J β g n ι _ α a ha k p M b u
    exact fderiv_fst_eq_linearizedDbar ha M b u
  · intro V _ _ X _ _ W atlas J β g n ι _ α a ha k p M b e
    exact fderiv_snd_eq_pulled_sum ha M b e

end ImplicitAtlas.Impl.Full.GW.ChartLinearization.Main

end
