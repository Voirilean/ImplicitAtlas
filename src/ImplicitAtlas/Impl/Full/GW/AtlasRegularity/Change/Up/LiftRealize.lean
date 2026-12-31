import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up.BumpSection
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up.LiftPath
import ImplicitAtlas.Impl.Full.GW.LiftUniqueness.Main

/-!
# Realizing any chart's moving lift along a smooth-lift chart

Given a high-regularity chart `b₁ : Chart M₁` (from `exists_smooth_lift_chart`) and a thickening
index `j : ι`, we construct a linear map `L` from tangent vector fields along `a.u` to `M₁.U`
such that for **any** model `M`, chart `f : Chart M`, and direction `v : M.U`, there is a `C¹`
path `w : ℝ → M₁.U` with `w 0 = 0`, `HasDerivAt w (L (M.ξ v)) 0`, and
`∀ᶠ t in 𝓝 (0 : ℝ), f.φ (t • v) j = b₁.φ (w t) j`.

The construction uses localized smooth bump sections supported in pairwise disjoint neighbourhoods
of the `d.r` divisor-intersection points so that the `d.r` codimension-2 incidence equations
decouple into `d.r` independent 2×2 inverse-function problems.
-/

noncomputable section

open scoped Manifold ContDiff ENNReal Topology BigOperators
open Filter Set Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.EL

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up

section LiftRealize

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  {a : ThickenedMap J β α}

/-- Strict Fréchet derivative of the 2-parameter bump variation at `(x₀, (0, 0))` in `M₁.H`. -/
private theorem vary_chart_two_hasStrictFDerivAt {k₁ : ℕ} (M₁ : Model a k₁ 2) (b₁ : Chart M₁)
    (v₀ v₁ : M₁.U) {d : ThickeningDatum g n atlas J} {p₀ : a.domain.curve.C}
    (D : CodimTwoPointData M₁.H d p₀) :
    let z₀ := branchAt a.domain p₀
    let x₀ := M₁.H.coord D.i₀ z₀
    let w₀ := D.π₀ (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) D.c₀ (a.u p₀) (M₁.ξ v₀ p₀))
    let w₁ := D.π₀ (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) D.c₀ (a.u p₀) (M₁.ξ v₁ p₀))
    HasStrictFDerivAt
      (fun q : PlaneCoord × (ℝ × ℝ) =>
        D.π₀ (D.c₀ (vary b₁.toCoordinates (q.2.1 • v₀ + q.2.2 • v₁)
          (a.domain.curve.ν ((M₁.H.coord D.i₀).symm q.1)))))
      (D.e₀.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ PlaneCoord (ℝ × ℝ)) +
        ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) w₀).comp
            (ContinuousLinearMap.fst ℝ ℝ ℝ) +
          (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) w₁).comp
            (ContinuousLinearMap.snd ℝ ℝ ℝ)).comp
          (ContinuousLinearMap.snd ℝ PlaneCoord (ℝ × ℝ)))
      (x₀, (0, 0)) := by
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  haveI : IsManifold 𝓘(ℝ, V) ∞ X := W.symp.manifold
  haveI : FiniteDimensional ℝ V := W.symp.finite
  set z₀ := branchAt a.domain p₀
  have hνz₀ : a.domain.curve.ν z₀ = p₀ := branchAt_spec a.domain p₀
  set x₀ := M₁.H.coord D.i₀ z₀
  have hx₀_tgt : x₀ ∈ (M₁.H.coord D.i₀).target := (M₁.H.coord D.i₀).map_source D.hz₀_src
  have hinv_x₀ : (M₁.H.coord D.i₀).symm x₀ = z₀ := (M₁.H.coord D.i₀).left_inv D.hz₀_src
  set c' := chartAt V (M₁.H.center D.i₀)
  have hu_c' : a.u p₀ ∈ c'.source := by
    have := M₁.H.fits D.i₀ x₀ (subset_closure D.hx₀_core)
    rwa [hinv_x₀, hνz₀] at this
  let q₀ : PlaneCoord → V := fun x => c' (a.u (a.domain.curve.ν ((M₁.H.coord D.i₀).symm x)))
  have hq₀_cd : ContDiffAt ℝ ∞ q₀ x₀ := by
    have h1 : ContMDiffAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (M₁.H.coord D.i₀).symm x₀ :=
      (M₁.H.inv D.i₀).contMDiffAt ((M₁.H.coord D.i₀).open_target.mem_nhds hx₀_tgt)
    have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, V) ∞ (a.u ∘ a.domain.curve.ν) ((M₁.H.coord D.i₀).symm x₀) :=
      a.smooth.contMDiffAt
    have h3 : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ c' (a.u (a.domain.curve.ν ((M₁.H.coord D.i₀).symm x₀))) :=
      (contMDiffOn_chart (n := ∞) (I := 𝓘(ℝ, V)) (H := V) (x := M₁.H.center D.i₀)).contMDiffAt
        (c'.open_source.mem_nhds (by rwa [hinv_x₀, hνz₀]))
    exact (h3.comp x₀ (h2.comp x₀ h1)).contDiffAt
  let ξ₀ : PlaneCoord → V := fun x => M₁.H.frame.symm (fun j => M₁.H.source (M₁.ξ v₀) D.i₀ j x)
  let ξ₁ : PlaneCoord → V := fun x => M₁.H.frame.symm (fun j => M₁.H.source (M₁.ξ v₁) D.i₀ j x)
  have hξ₀_cd : ContDiffAt ℝ 1 ξ₀ x₀ :=
    M₁.H.frame.symm.contDiff.contDiffAt.comp x₀ <| contDiffAt_pi.mpr fun j =>
      (source_contDiffOn M₁ v₀ D.i₀ j).contDiffAt ((M₁.H.isOpen D.i₀).mem_nhds D.hx₀_core)
  have hξ₁_cd : ContDiffAt ℝ 1 ξ₁ x₀ :=
    M₁.H.frame.symm.contDiff.contDiffAt.comp x₀ <| contDiffAt_pi.mpr fun j =>
      (source_contDiffOn M₁ v₁ D.i₀ j).contDiffAt ((M₁.H.isOpen D.i₀).mem_nhds D.hx₀_core)
  let χ : V → ℝ × ℝ := fun w => D.π₀ (D.c₀ (c'.symm w))
  have hq₀_tgt : q₀ x₀ ∈ c'.target := c'.map_source (by simpa [q₀, hinv_x₀, hνz₀] using hu_c')
  have hχ_cd : ContDiffAt ℝ ∞ χ (q₀ x₀) := by
    have h1 : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ c'.symm (q₀ x₀) :=
      (contMDiffOn_chart_symm (n := ∞) (I := 𝓘(ℝ, V)) (H := V) (x := M₁.H.center D.i₀)).contMDiffAt
        (c'.open_target.mem_nhds hq₀_tgt)
    have hinv_q₀ : c'.symm (q₀ x₀) = a.u p₀ := by
      dsimp only [q₀]; rw [hinv_x₀, hνz₀]; exact c'.left_inv hu_c'
    have h2 : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ D.c₀ (c'.symm (q₀ x₀)) :=
      (contMDiffOn_of_mem_maximalAtlas D.hc₀_atlas).contMDiffAt
        (D.c₀.open_source.mem_nhds (hinv_q₀.symm ▸ D.hu_src))
    exact D.π₀.contDiff.contDiffAt.comp (q₀ x₀) (h2.comp (q₀ x₀) h1).contDiffAt
  have hexp_cd : ContDiffAt ℝ ∞ (expChart b₁ (M₁.H.center D.i₀)) (q₀ x₀, 0) :=
    expChart_contDiffAt b₁ (M₁.H.center D.i₀) hq₀_tgt
  let pairFn : PlaneCoord × (ℝ × ℝ) → V × V := fun q =>
    (q₀ q.1, q.2.1 • ξ₀ q.1 + q.2.2 • ξ₁ q.1)
  let G : PlaneCoord × (ℝ × ℝ) → ℝ × ℝ := fun q =>
    χ (expChart b₁ (M₁.H.center D.i₀) (pairFn q))
  have hpair_cd : ContDiffAt ℝ 1 pairFn (x₀, (0, 0)) :=
    (hq₀_cd.of_le (mod_cast le_top) |>.comp (x₀, (0, 0)) contDiffAt_fst).prod
      (((contDiffAt_fst.comp (x₀, (0, 0)) contDiffAt_snd).smul
          (hξ₀_cd.comp (x₀, (0, 0)) contDiffAt_fst)).add
        ((contDiffAt_snd.comp (x₀, (0, 0)) contDiffAt_snd).smul
          (hξ₁_cd.comp (x₀, (0, 0)) contDiffAt_fst)))
  have hpair0 : pairFn (x₀, (0, 0)) = (q₀ x₀, 0) := by
    simp [pairFn]
  have hexp_eval : expChart b₁ (M₁.H.center D.i₀) (q₀ x₀, 0) = q₀ x₀ := by
    simp only [expChart, map_zero, b₁.based]
    exact c'.right_inv hq₀_tgt
  have hG_cd : ContDiffAt ℝ 1 G (x₀, (0, 0)) := by
    have h1 : ContDiffAt ℝ 1 (expChart b₁ (M₁.H.center D.i₀)) (pairFn (x₀, (0, 0))) := by
      rw [hpair0]; exact hexp_cd.of_le (mod_cast le_top)
    have h2 : ContDiffAt ℝ 1 χ (expChart b₁ (M₁.H.center D.i₀) (pairFn (x₀, (0, 0)))) := by
      rw [hpair0, hexp_eval]; exact hχ_cd.of_le (mod_cast le_top)
    exact ContDiffAt.comp (g := χ) (f := fun q : PlaneCoord × (ℝ × ℝ) =>
      expChart b₁ (M₁.H.center D.i₀) (pairFn q)) (x₀, (0, 0)) h2 (h1.comp (x₀, (0, 0)) hpair_cd)
  have hG_eq : (fun q : PlaneCoord × (ℝ × ℝ) =>
      D.π₀ (D.c₀ (vary b₁.toCoordinates (q.2.1 • v₀ + q.2.2 • v₁)
        (a.domain.curve.ν ((M₁.H.coord D.i₀).symm q.1))))) =ᶠ[𝓝 (x₀, (0, 0))] G := by
    have h_x : ∀ᶠ x in 𝓝 x₀, x ∈ (M₁.H.coord D.i₀).target ∧
        a.u (a.domain.curve.ν ((M₁.H.coord D.i₀).symm x)) ∈ c'.source := by
      have h1 : ∀ᶠ x in 𝓝 x₀, x ∈ (M₁.H.coord D.i₀).target :=
        (M₁.H.coord D.i₀).open_target.mem_nhds hx₀_tgt
      have h2 := (a.smooth.continuous.continuousAt.comp
        ((M₁.H.inv D.i₀).continuousOn.continuousAt
          ((M₁.H.coord D.i₀).open_target.mem_nhds hx₀_tgt))).eventually
        (c'.open_source.mem_nhds (by simpa [hinv_x₀, hνz₀] using hu_c'))
      exact h1.and h2
    have h_in_c' : ∀ᶠ q : PlaneCoord × (ℝ × ℝ) in 𝓝 (x₀, (0, 0)),
        b₁.exp (c'.symm (pairFn q).1)
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c'.symm (pairFn q).1 (pairFn q).2) ∈ c'.source := by
      have hce : ContinuousAt (fun s : V × V =>
          b₁.exp (c'.symm s.1) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c'.symm s.1 s.2))
          (pairFn (x₀, (0, 0))) := by
        rw [hpair0]; exact exp_in_chart_continuousAt b₁ (M₁.H.center D.i₀) hq₀_tgt
      have hcont := ContinuousAt.comp (f := pairFn) (g := fun s : V × V =>
        b₁.exp (c'.symm s.1) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c'.symm s.1 s.2))
        hce hpair_cd.continuousAt
      have hval : b₁.exp (c'.symm (pairFn (x₀, (0, 0))).1)
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c'.symm (pairFn (x₀, (0, 0))).1 (pairFn (x₀, (0, 0))).2) = a.u p₀ := by
        rw [hpair0]; dsimp only; rw [map_zero, b₁.based]
        dsimp only [q₀]; rw [hinv_x₀, hνz₀]; exact c'.left_inv hu_c'
      exact hcont.eventually (c'.open_source.mem_nhds (by dsimp only [Function.comp_apply]; rw [hval]; exact hu_c'))
    filter_upwards [continuousAt_fst.eventually h_x, h_in_c'] with q hqx hqc'
    set z := (M₁.H.coord D.i₀).symm q.1
    have hinv_u : c'.symm (q₀ q.1) = a.u (a.domain.curve.ν z) := c'.left_inv hqx.2
    have hξ_eq : ∀ w : M₁.U,
        mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c'.symm (q₀ q.1)
          (M₁.H.frame.symm (fun j => M₁.H.source (M₁.ξ w) D.i₀ j q.1)) =
        M₁.ξ w (a.domain.curve.ν z) := by
      intro w
      have hcomp : (fun j => M₁.H.source (M₁.ξ w) D.i₀ j q.1) =
          M₁.H.frame (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c' (a.u (a.domain.curve.ν z))
            (M₁.ξ w (a.domain.curve.ν z))) := by
        ext j; rfl
      rw [hcomp, M₁.H.frame.symm_apply_apply]
      have hev : c'.symm ∘ c' =ᶠ[𝓝 (a.u (a.domain.curve.ν z))] id :=
        Filter.eventually_of_mem (c'.open_source.mem_nhds hqx.2) fun r hr => c'.left_inv hr
      have hd1 : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) c'.symm (q₀ q.1) :=
        (contMDiffOn_chart_symm (n := ∞) (I := 𝓘(ℝ, V)) (H := V) (x := M₁.H.center D.i₀)).mdifferentiableOn
          (mod_cast le_top) |>.mdifferentiableAt (c'.open_target.mem_nhds (c'.map_source hqx.2))
      have hd2 : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) c' (a.u (a.domain.curve.ν z)) :=
        (contMDiffOn_chart (n := ∞) (I := 𝓘(ℝ, V)) (H := V) (x := M₁.H.center D.i₀)).mdifferentiableOn
          (mod_cast le_top) |>.mdifferentiableAt (c'.open_source.mem_nhds hqx.2)
      have hcomp_c := mfderiv_comp (I := 𝓘(ℝ, V)) (I' := 𝓘(ℝ, V)) (I'' := 𝓘(ℝ, V))
        (a.u (a.domain.curve.ν z)) (g := ⇑c'.symm) (f := ⇑c') hd1 hd2
      rw [hev.mfderiv_eq, mfderiv_id] at hcomp_c
      exact congrArg (fun L => L (M₁.ξ w (a.domain.curve.ν z))) hcomp_c.symm
    have hξ_id : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c'.symm (q₀ q.1) (q.2.1 • ξ₀ q.1 + q.2.2 • ξ₁ q.1) =
        M₁.ξ (q.2.1 • v₀ + q.2.2 • v₁) (a.domain.curve.ν z) := by
      rw [map_add, map_smul, map_smul, hξ_eq v₀, hξ_eq v₁]
      simp [map_add, map_smul]
    dsimp only [G, χ, expChart, pairFn] at hqc' ⊢
    rw [c'.left_inv hqc']
    change D.π₀ (D.c₀ (b₁.exp (a.u (a.domain.curve.ν z))
        (M₁.ξ (q.2.1 • v₀ + q.2.2 • v₁) (a.domain.curve.ν z)))) = _
    rw [← hinv_u, ← hξ_id]
  have hG_strict := (hG_cd.hasStrictFDerivAt (le_refl 1)).congr_of_eventuallyEq hG_eq.symm
  set w₀ := D.π₀ (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) D.c₀ (a.u p₀) (M₁.ξ v₀ p₀))
  set w₁ := D.π₀ (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) D.c₀ (a.u p₀) (M₁.ξ v₁ p₀))
  set L_goal : PlaneCoord × (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
    D.e₀.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ PlaneCoord (ℝ × ℝ)) +
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) w₀).comp
          (ContinuousLinearMap.fst ℝ ℝ ℝ) +
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) w₁).comp
          (ContinuousLinearMap.snd ℝ ℝ ℝ)).comp
        (ContinuousLinearMap.snd ℝ PlaneCoord (ℝ × ℝ))
  suffices hL_eq : fderiv ℝ G (x₀, (0, 0)) = L_goal by
    rwa [hL_eq] at hG_strict
  have hfd_G := (hG_cd.differentiableAt (le_refl 1)).hasFDerivAt
  refine ContinuousLinearMap.ext fun ⟨dx, d₀, d₁⟩ => ?_
  have hsplit : (dx, (d₀, d₁)) = (dx, ((0 : ℝ), (0 : ℝ))) + ((0 : PlaneCoord), (d₀, d₁)) := by
    ext <;> simp
  rw [hsplit, map_add, map_add]
  congr 1
  · -- Partial derivative in `x` at `(x₀, (0, 0))`:
    have hcomp := hG_strict.hasFDerivAt.comp x₀
      ((hasFDerivAt_id (𝕜 := ℝ) x₀).prod (hasFDerivAt_const (𝕜 := ℝ) ((0 : ℝ), (0 : ℝ)) x₀))
    have hcomp' : HasFDerivAt
        (fun x : PlaneCoord =>
          D.π₀ (D.c₀ (a.u (a.domain.curve.ν ((M₁.H.coord D.i₀).symm x)))))
        ((fderiv ℝ G (x₀, (0, 0))).comp ((ContinuousLinearMap.id ℝ PlaneCoord).prod (0 : PlaneCoord →L[ℝ] ℝ × ℝ)))
        x₀ := by
      refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
      simp [vary, zero_smul, add_zero, map_zero, b₁.based]
    have hpt := congrArg (fun L => L dx) (hcomp'.unique D.he₀)
    simpa [L_goal] using hpt
  · -- Partial derivative in `(d₀, d₁)` at `(x₀, (0, 0))`:
    let A_lin : ℝ × ℝ →L[ℝ] V :=
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (ξ₀ x₀)).comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (ξ₁ x₀)).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)
    have hcomp := hfd_G.comp ((0 : ℝ), (0 : ℝ))
      ((hasFDerivAt_const (𝕜 := ℝ) x₀ ((0 : ℝ), (0 : ℝ))).prod
        (hasFDerivAt_id (𝕜 := ℝ) ((0 : ℝ), (0 : ℝ))))
    have hG_d : HasFDerivAt (fun d : ℝ × ℝ => G (x₀, d))
        ((fderiv ℝ χ (q₀ x₀)).comp A_lin) ((0 : ℝ), (0 : ℝ)) := by
      have h1 : HasFDerivAt (fun d : ℝ × ℝ => (q₀ x₀, d.1 • ξ₀ x₀ + d.2 • ξ₁ x₀))
          ((0 : ℝ × ℝ →L[ℝ] V).prod A_lin) ((0 : ℝ), (0 : ℝ)) := by
        have hA : HasFDerivAt (fun d : ℝ × ℝ => d.1 • ξ₀ x₀ + d.2 • ξ₁ x₀) A_lin ((0 : ℝ), (0 : ℝ)) := by
          simpa [A_lin] using A_lin.hasFDerivAt (x := ((0 : ℝ), (0 : ℝ)))
        exact (hasFDerivAt_const (𝕜 := ℝ) (q₀ x₀) ((0 : ℝ), (0 : ℝ))).prod hA
      have h2_raw : HasFDerivAt (expChart b₁ (M₁.H.center D.i₀))
          (fderiv ℝ (expChart b₁ (M₁.H.center D.i₀)) (q₀ x₀, (0 : ℝ) • ξ₀ x₀ + (0 : ℝ) • ξ₁ x₀))
          (q₀ x₀, (0 : ℝ) • ξ₀ x₀ + (0 : ℝ) • ξ₁ x₀) := by
        simp only [zero_smul, add_zero]; exact (hexp_cd.differentiableAt (by simp)).hasFDerivAt
      have h2 := h2_raw.comp ((0 : ℝ), (0 : ℝ)) h1
      have h3_raw : HasFDerivAt χ
          (fderiv ℝ χ (expChart b₁ (M₁.H.center D.i₀) (q₀ x₀, (0 : ℝ) • ξ₀ x₀ + (0 : ℝ) • ξ₁ x₀)))
          (expChart b₁ (M₁.H.center D.i₀) (q₀ x₀, (0 : ℝ) • ξ₀ x₀ + (0 : ℝ) • ξ₁ x₀)) := by
        simp only [zero_smul, add_zero, hexp_eval]; exact (hχ_cd.differentiableAt (by simp)).hasFDerivAt
      have h3 := h3_raw.comp ((0 : ℝ), (0 : ℝ)) h2
      refine h3.congr_fderiv ?_
      refine ContinuousLinearMap.ext fun ⟨s₀, s₁⟩ => ?_
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.zero_apply, zero_smul, add_zero, hexp_eval,
        fderiv_expChart_zero b₁ (M₁.H.center D.i₀) hq₀_tgt, zero_add]
    have hpt := congrArg (fun L => L (d₀, d₁)) (hcomp.unique hG_d)
    have hχ_eval : ∀ w : M₁.U,
        fderiv ℝ χ (q₀ x₀) (M₁.H.frame.symm (fun j => M₁.H.source (M₁.ξ w) D.i₀ j x₀)) =
        D.π₀ (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) D.c₀ (a.u p₀) (M₁.ξ w p₀)) := by
      intro w
      have hξw : M₁.H.frame.symm (fun j => M₁.H.source (M₁.ξ w) D.i₀ j x₀) =
          mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c' (a.u p₀) (M₁.ξ w p₀) := by
        have hcomp' : (fun j => M₁.H.source (M₁.ξ w) D.i₀ j x₀) =
            M₁.H.frame (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c' (a.u p₀) (M₁.ξ w p₀)) := by
          ext j; dsimp only [Cover.source, Cover.components]; rw [hinv_x₀, hνz₀]
        rw [hcomp', M₁.H.frame.symm_apply_apply]
      rw [hξw]
      have hinv_q₀ : c'.symm (q₀ x₀) = a.u p₀ := by
        dsimp only [q₀]; rw [hinv_x₀, hνz₀]; exact c'.left_inv hu_c'
      have hd_π : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, ℝ × ℝ) D.π₀ (D.c₀ (a.u p₀)) :=
        D.π₀.differentiableAt.mdifferentiableAt
      have hd_c₀ : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) D.c₀ (a.u p₀) :=
        (contMDiffOn_of_mem_maximalAtlas D.hc₀_atlas).mdifferentiableOn (mod_cast le_top)
          |>.mdifferentiableAt (D.c₀.open_source.mem_nhds D.hu_src)
      have hd_csymm : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) c'.symm (q₀ x₀) :=
        (contMDiffOn_chart_symm (n := ∞) (I := 𝓘(ℝ, V)) (H := V) (x := M₁.H.center D.i₀)).mdifferentiableOn
          (mod_cast le_top) |>.mdifferentiableAt (c'.open_target.mem_nhds hq₀_tgt)
      have hd_c' : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) c' (a.u p₀) :=
        (contMDiffOn_chart (n := ∞) (I := 𝓘(ℝ, V)) (H := V) (x := M₁.H.center D.i₀)).mdifferentiableOn
          (mod_cast le_top) |>.mdifferentiableAt (c'.open_source.mem_nhds hu_c')
      have hmf_χ : fderiv ℝ χ (q₀ x₀) =
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, ℝ × ℝ) D.π₀ (D.c₀ (a.u p₀))).comp
            ((mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) D.c₀ (a.u p₀)).comp
              (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c'.symm (q₀ x₀))) := by
        rw [← mfderiv_eq_fderiv]
        have h12 : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (D.c₀ ∘ c'.symm) (q₀ x₀) :=
          (by rwa [hinv_q₀] : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) D.c₀ (c'.symm (q₀ x₀))).comp (q₀ x₀) hd_csymm
        have h1 := mfderiv_comp (q₀ x₀) (by rw [Function.comp_apply, hinv_q₀]; exact hd_π) h12
        have h2 := mfderiv_comp (q₀ x₀) (by rwa [hinv_q₀] : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) D.c₀ (c'.symm (q₀ x₀))) hd_csymm
        change mfderiv 𝓘(ℝ, V) 𝓘(ℝ, ℝ × ℝ) (D.π₀ ∘ (D.c₀ ∘ c'.symm)) (q₀ x₀) = _
        rw [h1, h2]
        simp only [Function.comp_apply]
        rw [hinv_q₀]
      rw [hmf_χ]
      change mfderiv 𝓘(ℝ, V) 𝓘(ℝ, ℝ × ℝ) D.π₀ (D.c₀ (a.u p₀))
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) D.c₀ (a.u p₀)
            (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c'.symm (q₀ x₀)
              (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c' (a.u p₀) (M₁.ξ w p₀)))) = _
      have hev : c'.symm ∘ c' =ᶠ[𝓝 (a.u p₀)] id :=
        Filter.eventually_of_mem (c'.open_source.mem_nhds hu_c') fun r hr => c'.left_inv hr
      have hq₀_val : q₀ x₀ = c' (a.u p₀) := by dsimp only [q₀]; rw [hinv_x₀, hνz₀]
      have hcomp_c := mfderiv_comp (I := 𝓘(ℝ, V)) (I' := 𝓘(ℝ, V)) (I'' := 𝓘(ℝ, V))
        (a.u p₀) (g := ⇑c'.symm) (f := ⇑c') (hq₀_val ▸ hd_csymm) hd_c'
      rw [hev.mfderiv_eq, mfderiv_id] at hcomp_c
      have hback : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c'.symm (q₀ x₀)
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c' (a.u p₀) (M₁.ξ w p₀)) = M₁.ξ w p₀ := by
        rw [hq₀_val]
        exact congrArg (fun L => L (M₁.ξ w p₀)) hcomp_c.symm
      rw [hback, mfderiv_eq_fderiv, D.π₀.fderiv]; rfl
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.zero_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.one_apply, map_zero, zero_add, A_lin, L_goal] at hpt ⊢
    rw [hpt, map_add, map_smul, map_smul, hχ_eval v₀, hχ_eval v₁]

/-- Given bump sections `v₀, v₁ : M₁.U` whose normal derivatives at `p₀` are `(1, 0)` and `(0, 1)`,
produce a `C¹` local compensator `δ_of : PlaneCoord → ℝ × ℝ` keeping `vary b₁` on `d.D.carrier`. -/
private theorem exists_local_compensator {k₁ : ℕ} (M₁ : Model a k₁ 2) (b₁ : Chart M₁)
    (v₀ v₁ : M₁.U) {d : ThickeningDatum g n atlas J} {p₀ : a.domain.curve.C}
    (D : CodimTwoPointData M₁.H d p₀) (hmem : a.u p₀ ∈ d.D.carrier)
    (hw₀ : D.π₀ (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) D.c₀ (a.u p₀) (M₁.ξ v₀ p₀)) = (1, 0))
    (hw₁ : D.π₀ (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) D.c₀ (a.u p₀) (M₁.ξ v₁ p₀)) = (0, 1)) :
    let z₀ := branchAt a.domain p₀
    let x₀ := M₁.H.coord D.i₀ z₀
    ∃ δ_of : PlaneCoord → ℝ × ℝ,
      δ_of x₀ = (0, 0) ∧
      HasFDerivAt δ_of (-D.e₀.toContinuousLinearMap) x₀ ∧
      ∀ᶠ x in 𝓝 x₀,
        vary b₁.toCoordinates ((δ_of x).1 • v₀ + (δ_of x).2 • v₁)
          (a.domain.curve.ν ((M₁.H.coord D.i₀).symm x)) ∈ d.D.carrier := by
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  haveI : IsManifold 𝓘(ℝ, V) ∞ X := W.symp.manifold
  set z₀ := branchAt a.domain p₀
  have hνz₀ : a.domain.curve.ν z₀ = p₀ := branchAt_spec a.domain p₀
  set x₀ := M₁.H.coord D.i₀ z₀
  have hx₀_tgt : x₀ ∈ (M₁.H.coord D.i₀).target := (M₁.H.coord D.i₀).map_source D.hz₀_src
  have hinv_x₀ : (M₁.H.coord D.i₀).symm x₀ = z₀ := (M₁.H.coord D.i₀).left_inv D.hz₀_src
  let Φ : PlaneCoord × (ℝ × ℝ) → PlaneCoord × (ℝ × ℝ) := fun q =>
    (q.1, D.π₀ (D.c₀ (vary b₁.toCoordinates (q.2.1 • v₀ + q.2.2 • v₁)
      (a.domain.curve.ν ((M₁.H.coord D.i₀).symm q.1)))))
  let L_equiv : (PlaneCoord × (ℝ × ℝ)) ≃L[ℝ] (PlaneCoord × (ℝ × ℝ)) :=
    { toFun := fun q => (q.1, D.e₀ q.1 + q.2)
      invFun := fun q => (q.1, q.2 - D.e₀ q.1)
      left_inv := fun ⟨x, y⟩ => by ext <;> simp
      right_inv := fun ⟨x, y⟩ => by ext <;> simp
      map_add' := fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ => by ext <;> simp <;> abel
      map_smul' := fun c ⟨x, y⟩ => by ext <;> simp [smul_add]
      continuous_toFun := continuous_fst.prod_mk ((D.e₀.continuous.comp continuous_fst).add continuous_snd)
      continuous_invFun := continuous_fst.prod_mk (continuous_snd.sub (D.e₀.continuous.comp continuous_fst)) }
  have hΦ_strict : HasStrictFDerivAt Φ L_equiv.toContinuousLinearMap (x₀, (0, 0)) := by
    have h2 := vary_chart_two_hasStrictFDerivAt M₁ b₁ v₀ v₁ D
    have hpair := hasStrictFDerivAt_fst.prod h2
    refine hpair.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun ⟨dx, d₀, d₁⟩ => Prod.ext rfl ?_
    simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.one_apply, hw₀, hw₁, ContinuousLinearEquiv.coe_coe]
    change D.e₀ dx + (d₀ • (1, 0) + d₁ • (0, 1)) = D.e₀ dx + (d₀, d₁)
    ext <;> simp
  have hΦ0 : Φ (x₀, (0, 0)) = (x₀, (0, 0)) := by
    refine Prod.ext rfl ?_
    dsimp only [Φ]; rw [hinv_x₀, hνz₀]
    have hvar : vary b₁.toCoordinates ((0 : ℝ) • v₀ + (0 : ℝ) • v₁) p₀ = a.u p₀ := by
      simp [vary, zero_smul, add_zero, map_zero, b₁.based]
    rw [hvar, (D.hcar (a.u p₀) D.hu_src).1.mp hmem]
    rfl
  let Ψ := hΦ_strict.localInverse Φ L_equiv (x₀, (0, 0))
  let δ_of : PlaneCoord → ℝ × ℝ := fun x => (Ψ (x, (0, 0))).2
  have hδ0 : δ_of x₀ = (0, 0) := by
    dsimp only [δ_of, Ψ]
    have h := hΦ_strict.localInverse_apply_image (f := Φ) (f' := L_equiv) (a := (x₀, (0, 0)))
    rw [hΦ0] at h
    exact congrArg Prod.snd h
  have hδ_fd : HasFDerivAt δ_of (-D.e₀.toContinuousLinearMap) x₀ := by
    have hΨ_fd := hΦ_strict.to_localInverse
    rw [hΦ0] at hΨ_fd
    have hcomp := (hasStrictFDerivAt_snd.comp (x₀, (0, 0)) hΨ_fd).hasFDerivAt.comp x₀
      ((hasFDerivAt_id (𝕜 := ℝ) x₀).prod (hasFDerivAt_const (𝕜 := ℝ) ((0 : ℝ), (0 : ℝ)) x₀))
    refine hcomp.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun dx => ?_
    change ((0 : ℝ × ℝ) - D.e₀ dx) = -D.e₀ dx
    simp
  have h_in_D : ∀ᶠ x in 𝓝 x₀,
      vary b₁.toCoordinates ((δ_of x).1 • v₀ + (δ_of x).2 • v₁)
        (a.domain.curve.ν ((M₁.H.coord D.i₀).symm x)) ∈ d.D.carrier := by
    have h_right := hΦ_strict.eventually_right_inverse
    rw [hΦ0] at h_right
    have hΦ_eq : ∀ᶠ x in 𝓝 x₀, Φ (Ψ (x, (0, 0))) = (x, (0, 0)) :=
      (continuousAt_id.prod continuousAt_const).eventually h_right
    -- Also `vary b₁ ... ∈ D.c₀.source` near `x₀`.
    set c' := chartAt V (M₁.H.center D.i₀)
    have hu_c' : a.u p₀ ∈ c'.source := by
      have := M₁.H.fits D.i₀ x₀ (subset_closure D.hx₀_core)
      rwa [hinv_x₀, hνz₀] at this
    let q₀ : PlaneCoord → V := fun x => c' (a.u (a.domain.curve.ν ((M₁.H.coord D.i₀).symm x)))
    let ξ₀ : PlaneCoord → V := fun x => M₁.H.frame.symm (fun j => M₁.H.source (M₁.ξ v₀) D.i₀ j x)
    let ξ₁ : PlaneCoord → V := fun x => M₁.H.frame.symm (fun j => M₁.H.source (M₁.ξ v₁) D.i₀ j x)
    have hq₀_tgt : q₀ x₀ ∈ c'.target := c'.map_source (by simpa [q₀, hinv_x₀, hνz₀] using hu_c')
    have h_inv_cont : ContinuousAt (M₁.H.coord D.i₀).symm x₀ :=
      (M₁.H.inv D.i₀).continuousOn.continuousAt ((M₁.H.coord D.i₀).open_target.mem_nhds hx₀_tgt)
    have h_q₀_cont : ContinuousAt q₀ x₀ :=
      (c'.continuousOn.continuousAt (c'.open_source.mem_nhds (by simpa [hinv_x₀, hνz₀] using hu_c'))).comp
        (a.smooth.continuous.continuousAt.comp h_inv_cont)
    have h_ξ₀_cont : ContinuousAt ξ₀ x₀ :=
      M₁.H.frame.symm.continuous.continuousAt.comp <| continuousAt_pi.mpr fun j =>
        (source_contDiffOn M₁ v₀ D.i₀ j).continuousOn.continuousAt ((M₁.H.isOpen D.i₀).mem_nhds D.hx₀_core)
    have h_ξ₁_cont : ContinuousAt ξ₁ x₀ :=
      M₁.H.frame.symm.continuous.continuousAt.comp <| continuousAt_pi.mpr fun j =>
        (source_contDiffOn M₁ v₁ D.i₀ j).continuousOn.continuousAt ((M₁.H.isOpen D.i₀).mem_nhds D.hx₀_core)
    have h_δ_cont : ContinuousAt δ_of x₀ := hδ_fd.continuousAt
    have h_pair_cont : ContinuousAt (fun x => (q₀ x, (δ_of x).1 • ξ₀ x + (δ_of x).2 • ξ₁ x)) x₀ :=
      h_q₀_cont.prod (((continuousAt_fst.comp h_δ_cont).smul h_ξ₀_cont).add
        ((continuousAt_snd.comp h_δ_cont).smul h_ξ₁_cont))
    have hce : ContinuousAt (fun s : V × V =>
        b₁.exp (c'.symm s.1) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c'.symm s.1 s.2))
        (q₀ x₀, (δ_of x₀).1 • ξ₀ x₀ + (δ_of x₀).2 • ξ₁ x₀) := by
      rw [hδ0]; simp only [zero_smul, add_zero]
      exact exp_in_chart_continuousAt b₁ (M₁.H.center D.i₀) hq₀_tgt
    have hexp_cont := ContinuousAt.comp (f := fun x => (q₀ x, (δ_of x).1 • ξ₀ x + (δ_of x).2 • ξ₁ x))
      (g := fun s : V × V => b₁.exp (c'.symm s.1) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c'.symm s.1 s.2))
      hce h_pair_cont
    have hval0 : b₁.exp (c'.symm (q₀ x₀))
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c'.symm (q₀ x₀) ((δ_of x₀).1 • ξ₀ x₀ + (δ_of x₀).2 • ξ₁ x₀)) = a.u p₀ := by
      rw [hδ0]; simp only [zero_smul, add_zero, map_zero, b₁.based]
      dsimp only [q₀]; rw [hinv_x₀, hνz₀]; exact c'.left_inv hu_c'
    have h_ev1 := hexp_cont.eventually (D.c₀.open_source.mem_nhds (by dsimp only [Function.comp_apply]; rw [hval0]; exact D.hu_src))
    have h_ev2 : ∀ᶠ x in 𝓝 x₀, a.u (a.domain.curve.ν ((M₁.H.coord D.i₀).symm x)) ∈ c'.source :=
      (a.smooth.continuous.continuousAt.comp h_inv_cont).eventually
        (c'.open_source.mem_nhds (by simpa [hinv_x₀, hνz₀] using hu_c'))
    filter_upwards [hΦ_eq, h_ev1, h_ev2] with x hΦx h1 h2
    set z := (M₁.H.coord D.i₀).symm x
    have hinv_u : c'.symm (q₀ x) = a.u (a.domain.curve.ν z) := c'.left_inv h2
    have hξ_eq : ∀ w : M₁.U,
        mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c'.symm (q₀ x)
          (M₁.H.frame.symm (fun j => M₁.H.source (M₁.ξ w) D.i₀ j x)) =
        M₁.ξ w (a.domain.curve.ν z) := by
      intro w
      have hcomp : (fun j => M₁.H.source (M₁.ξ w) D.i₀ j x) =
          M₁.H.frame (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c' (a.u (a.domain.curve.ν z))
            (M₁.ξ w (a.domain.curve.ν z))) := by
        ext j; rfl
      rw [hcomp, M₁.H.frame.symm_apply_apply]
      have hev : c'.symm ∘ c' =ᶠ[𝓝 (a.u (a.domain.curve.ν z))] id :=
        Filter.eventually_of_mem (c'.open_source.mem_nhds h2) fun r hr => c'.left_inv hr
      have hd1 : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) c'.symm (q₀ x) :=
        (contMDiffOn_chart_symm (n := ∞) (I := 𝓘(ℝ, V)) (H := V) (x := M₁.H.center D.i₀)).mdifferentiableOn
          (mod_cast le_top) |>.mdifferentiableAt (c'.open_target.mem_nhds (c'.map_source h2))
      have hd2 : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) c' (a.u (a.domain.curve.ν z)) :=
        (contMDiffOn_chart (n := ∞) (I := 𝓘(ℝ, V)) (H := V) (x := M₁.H.center D.i₀)).mdifferentiableOn
          (mod_cast le_top) |>.mdifferentiableAt (c'.open_source.mem_nhds h2)
      have hcomp_c := mfderiv_comp (I := 𝓘(ℝ, V)) (I' := 𝓘(ℝ, V)) (I'' := 𝓘(ℝ, V))
        (a.u (a.domain.curve.ν z)) (g := ⇑c'.symm) (f := ⇑c') hd1 hd2
      rw [hev.mfderiv_eq, mfderiv_id] at hcomp_c
      exact congrArg (fun L => L (M₁.ξ w (a.domain.curve.ν z))) hcomp_c.symm
    have h_in_c₀ : vary b₁.toCoordinates ((δ_of x).1 • v₀ + (δ_of x).2 • v₁) (a.domain.curve.ν z) ∈ D.c₀.source := by
      have hξ_id : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c'.symm (q₀ x) ((δ_of x).1 • ξ₀ x + (δ_of x).2 • ξ₁ x) =
          M₁.ξ ((δ_of x).1 • v₀ + (δ_of x).2 • v₁) (a.domain.curve.ν z) := by
        rw [map_add, map_smul, map_smul, hξ_eq v₀, hξ_eq v₁]; simp [map_add, map_smul]
      rw [vary, ← hinv_u, ← hξ_id]; exact h1
    have hfst : (Ψ (x, (0, 0))).1 = x := congrArg Prod.fst hΦx
    have hsnd : D.π₀ (D.c₀ (vary b₁.toCoordinates ((δ_of x).1 • v₀ + (δ_of x).2 • v₁)
        (a.domain.curve.ν ((M₁.H.coord D.i₀).symm (Ψ (x, (0, 0))).1)))) = (0, 0) :=
      congrArg Prod.snd hΦx
    rw [hfst] at hsnd
    exact (D.hcar _ h_in_c₀).1.mpr hsnd
  exact ⟨δ_of, hδ0, hδ_fd, h_in_D⟩

/-- If two sets `S₁, S₂` each have cardinality `r` (via bijections with `Fin r`) and both contain
the range of an injection `q : Fin r → C`, then `S₁ = S₂`. -/
private theorem preimage_eq_of_injective_subset {C : Type*} {r : ℕ} {S₁ S₂ : Set C}
    (e₁ : S₁ ≃ Fin r) (e₂ : S₂ ≃ Fin r) (q : Fin r → C) (hq_inj : Function.Injective q)
    (h1 : ∀ s, q s ∈ S₁) (h2 : ∀ s, q s ∈ S₂) : S₁ = S₂ := by
  have hrange : ∀ (S : Set C) (e : S ≃ Fin r) (h : ∀ s, q s ∈ S), S = Set.range q := by
    intro S e h
    let g : Fin r → S := fun s => ⟨q s, h s⟩
    have hg_inj : Function.Injective g := fun s₁ s₂ hs => hq_inj (congrArg Subtype.val hs)
    have hfg_surj : Function.Surjective (e ∘ g) :=
      Finite.injective_iff_surjective.mp (e.injective.comp hg_inj)
    ext x; constructor
    · intro hx
      obtain ⟨s, hs⟩ := hfg_surj (e ⟨x, hx⟩)
      exact ⟨s, congrArg Subtype.val (e.injective hs)⟩
    · rintro ⟨s, rfl⟩; exact h s
  exact (hrange S₁ e₁ h1).trans (hrange S₂ e₂ h2).symm

/-- Transfer `movingIdentification` across two maps with the same divisor preimage. -/
private theorem movingIdentification_of_preimage_eq {d : ThickeningDatum g n atlas J}
    {A : MarkedCurve g n} {u₁ u₂ : A.curve.C → X} {φ₁ φ₂ : A.curve.C → d.C}
    (h₁ : movingIdentification d A u₁ φ₁) (h₂ : movingIdentification d A u₂ φ₂)
    (heq : u₁ ⁻¹' d.D.carrier = u₂ ⁻¹' d.D.carrier) :
    movingIdentification d A u₁ φ₂ := by
  refine ⟨h₁.1, h₁.2.1, ?_⟩
  obtain ⟨m, iso, hφ, hcar⟩ := h₂.2.2
  refine ⟨m, iso, hφ, fun z => ?_⟩
  have hz : u₁ z ∈ d.D.carrier ↔ u₂ z ∈ d.D.carrier := Set.ext_iff.mp heq z
  exact hz.trans (hcar z)

/-- Realize any chart's moving lift `f.φ (t • v) j` along a high-regularity chart `b₁ : Chart M₁`
via a `C¹` curve `w : ℝ → M₁.U` whose derivative at `0` depends only on `M.ξ v`. -/
theorem exists_lift_realizer {k₁ : ℕ} (M₁ : Model a k₁ 2) (b₁ : Chart M₁) (j : ι) :
    ∃ (L : (∀ z : a.domain.curve.C, TangentSpace 𝓘(ℝ, V) (a.u z)) → M₁.U),
      ∀ {k : ℕ} {p : ℝ} (M : Model a k p) (f : Chart M) (v : M.U),
        ∃ w : ℝ → M₁.U,
          w 0 = 0 ∧
          HasDerivAt w (L (M.ξ v)) 0 ∧
          ∀ᶠ t in 𝓝 (0 : ℝ), f.φ (t • v) j = b₁.φ (w t) j := by
  classical
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  haveI : IsManifold 𝓘(ℝ, V) ∞ X := W.symp.manifold
  haveI : T2Space a.domain.curve.N := a.domain.curve.surface.hausdorff
  set d := α j
  -- Extract the `d.r` transverse intersection points of `a.u` with `d.D.carrier`.
  have hmid0 : movingIdentification d a.domain a.u (a.φ j) := by
    have h := (b₁.extendsMap.2 j).2 0 b₁.zero_mem
    rwa [vary_zero b₁.toCoordinates, b₁.extendsMap.1] at h
  obtain ⟨m₀, iso₀, _, hcar₀⟩ := hmid0.2.2
  let p : Fin d.r → a.domain.curve.C := fun s =>
    iso₀.hom.symm ((d.family.obj m₀).val.mark (Fin.natAdd n s))
  have hp_inj : Function.Injective p := by
    intro s₁ s₂ hs
    have h1 := iso₀.hom.symm.injective hs
    have h2 := (d.family.obj m₀).val.legal.1 h1
    have h3 := congrArg Fin.val h2
    simp only [Fin.coe_natAdd] at h3
    exact Fin.ext (by omega)
  have hp_mem : ∀ s, a.u (p s) ∈ d.D.carrier := fun s =>
    (hcar₀ (p s)).mpr ⟨s, iso₀.hom.apply_symm_apply _⟩
  have hp_nbdry : ∀ s, a.u (p s) ∉ d.D.bdry := fun s h => by
    have : p s ∈ a.u ⁻¹' d.D.bdry := h
    rw [hmid0.1] at this; exact this
  have hp_nspec : ∀ s, p s ∉ specialPoints a.domain := fun s => (hmid0.2.1 (p s) (hp_mem s)).1
  have hp_trans : ∀ s, Function.Surjective (normalDerivative d.D a.domain a.u (p s)) :=
    fun s => (hmid0.2.1 (p s) (hp_mem s)).2
  -- Choose codim-2 data `D s` at each `p s`.
  have hD_ex : ∀ s : Fin d.r, Nonempty (CodimTwoPointData M₁.H d (p s)) := fun s =>
    exists_codimTwo_equiv M₁.H d (p s) (hp_mem s) (hp_nbdry s) (hp_trans s)
  let D : ∀ s : Fin d.r, CodimTwoPointData M₁.H d (p s) := fun s => Classical.choice (hD_ex s)
  let z : Fin d.r → a.domain.curve.N := fun s => branchAt a.domain (p s)
  have hνz : ∀ s, a.domain.curve.ν (z s) = p s := fun s => branchAt_spec a.domain (p s)
  have hz_inj : Function.Injective z := fun s₁ s₂ h => hp_inj (by rw [← hνz s₁, ← hνz s₂, h])
  have hz_nbp : ∀ s, z s ∉ a.domain.curve.branchPoints := by
    intro s ⟨w, hne, heq⟩
    exact hp_nspec s (Or.inl ⟨z s, w, hne, hνz s, heq.symm.trans (hνz s)⟩)
  -- Build pairwise disjoint open neighbourhoods `W_N s ⊆ branchPointsᶜ ∩ (M₁.H.coord (D s).i₀).source`.
  have hsep : ∀ s₁ s₂ : Fin d.r, s₁ ≠ s₂ →
      ∃ U V : Set a.domain.curve.N, IsOpen U ∧ IsOpen V ∧ z s₁ ∈ U ∧ z s₂ ∈ V ∧ Disjoint U V :=
    fun s₁ s₂ hne => t2_separation (hz_inj.ne hne)
  let W_N : Fin d.r → Set a.domain.curve.N := fun s =>
    a.domain.curve.branchPointsᶜ ∩ (M₁.H.coord (D s).i₀).source ∩
      (⋂ (s' : Fin d.r) (h : s ≠ s'), (hsep s s' h).choose) ∩
      (⋂ (s' : Fin d.r) (h : s' ≠ s), (hsep s' s h).choose_spec.choose)
  have hbp_closed : IsClosed a.domain.curve.branchPoints :=
    (branchPoints_finite a.domain.curve).isClosed
  have hW_open : ∀ s, IsOpen (W_N s) := fun s =>
    ((hbp_closed.isOpen_compl.inter (M₁.H.coord (D s).i₀).open_source).inter
      (isOpen_iInter_of_finite fun s' => isOpen_iInter_of_finite fun h =>
        (hsep s s' h).choose_spec.choose_spec.1)).inter
      (isOpen_iInter_of_finite fun s' => isOpen_iInter_of_finite fun h =>
        (hsep s' s h).choose_spec.choose_spec.2.1)
  have hz_W : ∀ s, z s ∈ W_N s := fun s =>
    ⟨⟨⟨hz_nbp s, (D s).hz₀_src⟩,
      Set.mem_iInter.mpr fun s' => Set.mem_iInter.mpr fun h =>
        (hsep s s' h).choose_spec.choose_spec.2.2.1⟩,
      Set.mem_iInter.mpr fun s' => Set.mem_iInter.mpr fun h =>
        (hsep s' s h).choose_spec.choose_spec.2.2.2.1⟩
  have hW_disj : Pairwise (Function.onFun Disjoint fun s => a.domain.curve.ν '' W_N s) := by
    intro s₁ s₂ hne
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    rintro c ⟨w₁, hw₁, rfl⟩ ⟨w₂, hw₂, heq⟩
    have hw_eq : w₁ = w₂ := by
      by_contra hneq
      exact hw₁.1.1.1 ⟨w₂, hneq, heq.symm⟩
    subst hw_eq
    have h1 := Set.mem_iInter.mp (Set.mem_iInter.mp hw₁.1.2 s₂) hne
    have h2 := Set.mem_iInter.mp (Set.mem_iInter.mp hw₂.2 s₁) hne
    exact Set.disjoint_left.mp (hsep s₁ s₂ hne).choose_spec.choose_spec.2.2.2.2 h1 h2
  -- Build bump sections `bump0 s, bump1 s : M₁.U` matching standard basis `(1, 0), (0, 1)` in `D s`.
  have hvec : ∀ (s : Fin d.r) (e : ℝ × ℝ),
      ∃ vec : TangentSpace 𝓘(ℝ, V) (a.u (p s)),
        (D s).π₀ (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (D s).c₀ (a.u (p s)) vec) = e := by
    intro s e
    set x₀s := M₁.H.coord (D s).i₀ (z s)
    have hinv : (M₁.H.coord (D s).i₀).symm x₀s = z s := (M₁.H.coord (D s).i₀).left_inv (D s).hz₀_src
    let g_u : PlaneCoord → X := fun x => a.u (a.domain.curve.ν ((M₁.H.coord (D s).i₀).symm x))
    have hgu0 : g_u x₀s = a.u (p s) := by dsimp only [g_u]; rw [hinv, hνz s]
    let ξ : PlaneCoord := (D s).e₀.symm e
    let vec : TangentSpace 𝓘(ℝ, V) (a.u (p s)) :=
      hgu0 ▸ mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, V) g_u x₀s ξ
    refine ⟨vec, ?_⟩
    have hd_inv : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M₁.H.coord (D s).i₀).symm x₀s :=
      (M₁.H.inv (D s).i₀).mdifferentiableOn (mod_cast le_top) |>.mdifferentiableAt
        ((M₁.H.coord (D s).i₀).open_target.mem_nhds ((M₁.H.coord (D s).i₀).map_source (D s).hz₀_src))
    have hd_u : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (a.u ∘ a.domain.curve.ν) ((M₁.H.coord (D s).i₀).symm x₀s) :=
      a.smooth.mdifferentiable (mod_cast le_top) _
    have hd_gu : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, V) g_u x₀s := hd_u.comp x₀s hd_inv
    have hd_c₀ : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (D s).c₀ (g_u x₀s) :=
      (contMDiffOn_of_mem_maximalAtlas (D s).hc₀_atlas).mdifferentiableOn (mod_cast le_top)
        |>.mdifferentiableAt ((D s).c₀.open_source.mem_nhds (hgu0.symm ▸ (D s).hu_src))
    have hd_π : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, ℝ × ℝ) (D s).π₀ ((D s).c₀ (g_u x₀s)) :=
      (D s).π₀.differentiableAt.mdifferentiableAt
    have hcomp1 := mfderiv_comp x₀s hd_π (hd_c₀.comp x₀s hd_gu)
    have hcomp2 := mfderiv_comp x₀s hd_c₀ hd_gu
    have hfd_eq : fderiv ℝ (fun x => (D s).π₀ ((D s).c₀ (g_u x))) x₀s = (D s).e₀.toContinuousLinearMap :=
      (D s).he₀.fderiv
    have hmf_eq : mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℝ × ℝ) ((D s).π₀ ∘ ((D s).c₀ ∘ g_u)) x₀s =
        (D s).e₀.toContinuousLinearMap := by
      rw [mfderiv_eq_fderiv]; exact hfd_eq
    have hpt := congrArg (fun L => L ξ) (hmf_eq.symm.trans (hcomp1.trans (by rw [hcomp2])))
    simp only [ContinuousLinearMap.comp_apply, Function.comp_apply, mfderiv_eq_fderiv,
      ContinuousLinearMap.fderiv, ContinuousLinearEquiv.coe_coe, ξ,
      ContinuousLinearEquiv.apply_symm_apply] at hpt
    have htr : ∀ (y : X) (hy : g_u x₀s = y),
        mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (D s).c₀ y (hy ▸ mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, V) g_u x₀s ξ) =
        mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (D s).c₀ (g_u x₀s)
          (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, V) g_u x₀s ξ) := by
      rintro _ rfl; rfl
    rw [htr (a.u (p s)) hgu0]
    exact hpt.symm.trans ((D s).e₀.apply_symm_apply e)
  have hbump0 : ∀ s : Fin d.r, ∃ v : M₁.U,
      (D s).π₀ (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (D s).c₀ (a.u (p s)) (M₁.ξ v (p s))) = (1, 0) ∧
      ∀ c, c ∉ a.domain.curve.ν '' W_N s → M₁.ξ v c = 0 := fun s => by
    obtain ⟨vec, hvec'⟩ := hvec s (1, 0)
    obtain ⟨v, hv1, hv2⟩ := exists_bump_section M₁ (p s) (hp_nspec s) (W_N s) (hW_open s) (hz_W s) vec
    exact ⟨v, hv1 ▸ hvec', hv2⟩
  have hbump1 : ∀ s : Fin d.r, ∃ v : M₁.U,
      (D s).π₀ (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (D s).c₀ (a.u (p s)) (M₁.ξ v (p s))) = (0, 1) ∧
      ∀ c, c ∉ a.domain.curve.ν '' W_N s → M₁.ξ v c = 0 := fun s => by
    obtain ⟨vec, hvec'⟩ := hvec s (0, 1)
    obtain ⟨v, hv1, hv2⟩ := exists_bump_section M₁ (p s) (hp_nspec s) (W_N s) (hW_open s) (hz_W s) vec
    exact ⟨v, hv1 ▸ hvec', hv2⟩
  let bump0 : Fin d.r → M₁.U := fun s => (hbump0 s).choose
  let bump1 : Fin d.r → M₁.U := fun s => (hbump1 s).choose
  -- Build decoupled local compensators `δ_of s` for each `s : Fin d.r`.
  have hcomp_ex : ∀ s : Fin d.r,
      ∃ δ_of : PlaneCoord → ℝ × ℝ,
        δ_of (M₁.H.coord (D s).i₀ (z s)) = (0, 0) ∧
        HasFDerivAt δ_of (-(D s).e₀.toContinuousLinearMap) (M₁.H.coord (D s).i₀ (z s)) ∧
        ∀ᶠ x in 𝓝 (M₁.H.coord (D s).i₀ (z s)),
          vary b₁.toCoordinates ((δ_of x).1 • bump0 s + (δ_of x).2 • bump1 s)
            (a.domain.curve.ν ((M₁.H.coord (D s).i₀).symm x)) ∈ d.D.carrier := fun s =>
    exists_local_compensator M₁ b₁ (bump0 s) (bump1 s) (D s) (hp_mem s)
      (hbump0 s).choose_spec.1 (hbump1 s).choose_spec.1
  let δ_of : Fin d.r → PlaneCoord → ℝ × ℝ := fun s => (hcomp_ex s).choose
  let W_lin : (Fin d.r → ℝ × ℝ) → M₁.U := fun δ =>
    ∑ s : Fin d.r, ((δ s).1 • bump0 s + (δ s).2 • bump1 s)
  let L : (∀ c : a.domain.curve.C, TangentSpace 𝓘(ℝ, V) (a.u c)) → M₁.U := fun ξ =>
    W_lin (fun s => (D s).π₀ (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (D s).c₀ (a.u (p s)) (ξ (p s))))
  refine ⟨L, ?_⟩
  intro k p_exp M f v
  -- Obtain moving roots `x_path s` for `(M, f, v)` at each `s : Fin d.r`.
  have hroot : ∀ s : Fin d.r,
      ∃ x_path : ℝ → PlaneCoord,
        x_path 0 = M₁.H.coord (D s).i₀ (z s) ∧
        HasDerivAt x_path
          (-(D s).e₀.symm ((D s).π₀ (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (D s).c₀ (a.u (p s)) (M.ξ v (p s))))) 0 ∧
        ∀ᶠ t in 𝓝 (0 : ℝ),
          vary f.toCoordinates (t • v) (a.domain.curve.ν ((M₁.H.coord (D s).i₀).symm (x_path t))) ∈ d.D.carrier :=
    fun s => exists_moving_root M f v (D s) (hp_mem s)
  let x_path : Fin d.r → ℝ → PlaneCoord := fun s => (hroot s).choose
  let w : ℝ → M₁.U := fun t => W_lin (fun s => δ_of s (x_path s t))
  have hw0 : w 0 = 0 := by
    dsimp only [w, W_lin]
    refine Finset.sum_eq_zero fun s _ => ?_
    have hx0 : x_path s 0 = M₁.H.coord (D s).i₀ (z s) := (hroot s).choose_spec.1
    have hδ0 : δ_of s (M₁.H.coord (D s).i₀ (z s)) = (0, 0) := (hcomp_ex s).choose_spec.1
    rw [hx0, hδ0]
    simp
  have hw_deriv : HasDerivAt w (L (M.ξ v)) 0 := by
    dsimp only [w, W_lin, L]
    refine HasDerivAt.sum fun s _ => ?_
    have hδx : HasDerivAt (fun t => δ_of s (x_path s t))
        ((D s).π₀ (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (D s).c₀ (a.u (p s)) (M.ξ v (p s)))) 0 := by
      have hx0 : x_path s 0 = M₁.H.coord (D s).i₀ (z s) := (hroot s).choose_spec.1
      have hfd : HasFDerivAt (δ_of s) (-(D s).e₀.toContinuousLinearMap) (x_path s 0) := by
        rw [hx0]; exact (hcomp_ex s).choose_spec.2.1
      have hch := hfd.comp_hasDerivAt 0 (hroot s).choose_spec.2.1
      simpa [ContinuousLinearMap.neg_apply, map_neg, neg_neg,
        ContinuousLinearEquiv.apply_symm_apply] using hch
    have h1 := (hasFDerivAt_fst.comp_hasDerivAt 0 hδx).smul_const (bump0 s)
    have h2 := (hasFDerivAt_snd.comp_hasDerivAt 0 hδx).smul_const (bump1 s)
    exact h1.add h2
  -- Show `f.φ (t • v) j = b₁.φ (w t) j` for `t` near `0`.
  have hφ_eq : ∀ᶠ t in 𝓝 (0 : ℝ), f.φ (t • v) j = b₁.φ (w t) j := by
    by_cases hC : Nonempty a.domain.curve.C
    swap
    · exact Eventually.of_forall fun t => funext fun c => absurd ⟨c⟩ hC
    haveI : T2Space d.C := d.family.geom.total_hausdorff
    -- For `t` near `0`, `t • v ∈ f.radius`, `w t ∈ b₁.radius`, and the two divisor preimages match!
    have ht_f : ∀ᶠ t in 𝓝 (0 : ℝ), t • v ∈ f.radius :=
      (continuousAt_id.smul continuousAt_const).eventually
        (f.isOpen.mem_nhds (by simpa using f.zero_mem))
    have ht_b : ∀ᶠ t in 𝓝 (0 : ℝ), w t ∈ b₁.radius :=
      hw_deriv.continuousAt.eventually (b₁.isOpen.mem_nhds (hw0.symm ▸ b₁.zero_mem))
    have ht_each : ∀ s : Fin d.r, ∀ᶠ t in 𝓝 (0 : ℝ),
        (M₁.H.coord (D s).i₀).symm (x_path s t) ∈ W_N s ∧
        vary f.toCoordinates (t • v) (a.domain.curve.ν ((M₁.H.coord (D s).i₀).symm (x_path s t))) ∈ d.D.carrier ∧
        vary b₁.toCoordinates (w t) (a.domain.curve.ν ((M₁.H.coord (D s).i₀).symm (x_path s t))) ∈ d.D.carrier := by
      intro s
      have hx0 : x_path s 0 = M₁.H.coord (D s).i₀ (z s) := (hroot s).choose_spec.1
      have hx_cont : ContinuousAt (x_path s) 0 := (hroot s).choose_spec.2.1.continuousAt
      have hinv_cont : ContinuousAt (fun t => (M₁.H.coord (D s).i₀).symm (x_path s t)) 0 :=
        ((M₁.H.inv (D s).i₀).continuousOn.continuousAt
          ((M₁.H.coord (D s).i₀).open_target.mem_nhds
            (by rw [hx0]; exact (M₁.H.coord (D s).i₀).map_source (D s).hz₀_src))).comp hx_cont
      have hW_ev : ∀ᶠ t in 𝓝 (0 : ℝ), (M₁.H.coord (D s).i₀).symm (x_path s t) ∈ W_N s :=
        hinv_cont.eventually ((hW_open s).mem_nhds
          (by dsimp only; rw [hx0, (M₁.H.coord (D s).i₀).left_inv (D s).hz₀_src]; exact hz_W s))
      have hD_b : ∀ᶠ t in 𝓝 (0 : ℝ),
          vary b₁.toCoordinates ((δ_of s (x_path s t)).1 • bump0 s + (δ_of s (x_path s t)).2 • bump1 s)
            (a.domain.curve.ν ((M₁.H.coord (D s).i₀).symm (x_path s t))) ∈ d.D.carrier :=
        hx_cont.eventually (by rw [hx0]; exact (hcomp_ex s).choose_spec.2.2)
      filter_upwards [hW_ev, (hroot s).choose_spec.2.2, hD_b] with t hWt hDf hDb
      refine ⟨hWt, hDf, ?_⟩
      -- Decoupling: at `c := ν ((M₁.H.coord (D s).i₀).symm (x_path s t)) ∈ ν '' W_N s`, all `s' ≠ s` vanish!
      set c := a.domain.curve.ν ((M₁.H.coord (D s).i₀).symm (x_path s t))
      have hc_mem : c ∈ a.domain.curve.ν '' W_N s := ⟨_, hWt, rfl⟩
      have hξ_eq : M₁.ξ (w t) c =
          M₁.ξ ((δ_of s (x_path s t)).1 • bump0 s + (δ_of s (x_path s t)).2 • bump1 s) c := by
        dsimp only [w, W_lin]
        rw [map_sum, Finset.sum_apply]
        rw [Finset.sum_eq_single s]
        · intro s' _ hne
          have hnot : c ∉ a.domain.curve.ν '' W_N s' :=
            Set.disjoint_left.mp (hW_disj hne.symm) hc_mem
          rw [map_add, map_smul, map_smul]
          change (δ_of s' (x_path s' t)).1 • M₁.ξ (bump0 s') c +
            (δ_of s' (x_path s' t)).2 • M₁.ξ (bump1 s') c = 0
          rw [(hbump0 s').choose_spec.2 c hnot, (hbump1 s').choose_spec.2 c hnot,
            smul_zero, smul_zero, add_zero]
        · intro h; exact (h (Finset.mem_univ s)).elim
      simpa [vary, hξ_eq] using hDb
    have hpre_eq : ∀ᶠ t in 𝓝 (0 : ℝ),
        vary f.toCoordinates (t • v) ⁻¹' d.D.carrier =
        vary b₁.toCoordinates (w t) ⁻¹' d.D.carrier := by
      filter_upwards [ht_f, ht_b, Filter.eventually_all.mpr ht_each] with t htf htb hall
      have hmid_f := (f.extendsMap.2 j).2 (t • v) htf
      have hmid_b := (b₁.extendsMap.2 j).2 (w t) htb
      obtain ⟨mf, isof, _, hcarf⟩ := hmid_f.2.2
      obtain ⟨mb, isob, _, hcarb⟩ := hmid_b.2.2
      let ef : ↥(vary f.toCoordinates (t • v) ⁻¹' d.D.carrier) ≃ Fin d.r :=
        (Equiv.ofBijective
          (fun s : Fin d.r => (⟨isof.hom.symm ((d.family.obj mf).val.mark (Fin.natAdd n s)),
            (hcarf _).mpr ⟨s, isof.hom.apply_symm_apply _⟩⟩ :
            ↥(vary f.toCoordinates (t • v) ⁻¹' d.D.carrier)))
          ⟨fun s₁ s₂ h => by
            have h1 := isof.hom.symm.injective (congrArg Subtype.val h)
            have h2 := congrArg Fin.val ((d.family.obj mf).val.legal.1 h1)
            simp only [Fin.coe_natAdd] at h2; exact Fin.ext (by omega),
          fun ⟨c, hc⟩ => by
            obtain ⟨s, hs⟩ := (hcarf c).mp hc
            exact ⟨s, Subtype.ext (by dsimp only; rw [← hs, isof.hom.symm_apply_apply])⟩⟩).symm
      let eb : ↥(vary b₁.toCoordinates (w t) ⁻¹' d.D.carrier) ≃ Fin d.r :=
        (Equiv.ofBijective
          (fun s : Fin d.r => (⟨isob.hom.symm ((d.family.obj mb).val.mark (Fin.natAdd n s)),
            (hcarb _).mpr ⟨s, isob.hom.apply_symm_apply _⟩⟩ :
            ↥(vary b₁.toCoordinates (w t) ⁻¹' d.D.carrier)))
          ⟨fun s₁ s₂ h => by
            have h1 := isob.hom.symm.injective (congrArg Subtype.val h)
            have h2 := congrArg Fin.val ((d.family.obj mb).val.legal.1 h1)
            simp only [Fin.coe_natAdd] at h2; exact Fin.ext (by omega),
          fun ⟨c, hc⟩ => by
            obtain ⟨s, hs⟩ := (hcarb c).mp hc
            exact ⟨s, Subtype.ext (by dsimp only; rw [← hs, isob.hom.symm_apply_apply])⟩⟩).symm
      let q : Fin d.r → a.domain.curve.C := fun s =>
        a.domain.curve.ν ((M₁.H.coord (D s).i₀).symm (x_path s t))
      have hq_inj : Function.Injective q := by
        intro s₁ s₂ h
        by_contra hne
        exact Set.disjoint_left.mp (hW_disj hne) ⟨_, (hall s₁).1, rfl⟩ ⟨_, (hall s₂).1, h.symm⟩
      exact preimage_eq_of_injective_subset ef eb q hq_inj
        (fun s => (hall s).2.1) (fun s => (hall s).2.2)
    -- Covering-group rigidity along `t → 0`, mirroring `LiftUniqueness.extendsOn_eventuallyEq`.
    have hkey : ∀ γ : d.family.Γ, γ ≠ 1 →
        ∀ᶠ t in 𝓝 (0 : ℝ), ¬ ∀ c, γ • f.φ (t • v) j c = b₁.φ (w t) j c := by
      intro γ hγ
      by_contra hfreq
      rw [Filter.not_eventually] at hfreq
      have hfreq' : ∃ᶠ t in 𝓝 (0 : ℝ), ∀ c, γ • f.φ (t • v) j c = b₁.φ (w t) j c :=
        hfreq.mono fun _ h => not_not.mp h
      have h0 : ∀ c, γ • a.φ j c = a.φ j c := by
        intro c
        have hcφ : ContinuousAt (fun t : ℝ => f.φ (t • v) j c) 0 := by
          have h1 : ContinuousAt (fun q : a.domain.curve.C × M.U => f.φ q.2 j q.1) (c, (0 : ℝ) • v) := by
            simpa using (f.extendsMap.2 j).1.continuousAt (prod_mem_nhds univ_mem (f.isOpen.mem_nhds f.zero_mem))
          exact h1.comp (f := fun t : ℝ => (c, t • v))
            (continuousAt_const.prod (continuousAt_id.smul continuousAt_const))
        have hcψ : ContinuousAt (fun t : ℝ => b₁.φ (w t) j c) 0 := by
          have h1 : ContinuousAt (fun q : a.domain.curve.C × M₁.U => b₁.φ q.2 j q.1) (c, w 0) := by
            simpa [hw0] using (b₁.extendsMap.2 j).1.continuousAt (prod_mem_nhds univ_mem (b₁.isOpen.mem_nhds b₁.zero_mem))
          exact h1.comp (f := fun t : ℝ => (c, w t))
            (continuousAt_const.prod hw_deriv.continuousAt)
        have hcγ : ContinuousAt (fun t : ℝ => γ • f.φ (t • v) j c) 0 :=
          (d.family.actC γ).continuous.continuousAt.comp hcφ
        have hlim := tendsto_nhds_unique_of_frequently_eq hcγ.tendsto hcψ.tendsto
          (hfreq'.mono fun _ h => h c)
        simpa [zero_smul, hw0, f.extendsMap.1, b₁.extendsMap.1] using hlim
      exact hγ (LiftUniqueness.eq_one_of_smul_lift d a.domain a.u (a.φ j) hmid0 γ h0)
    have hall_γ : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ γ : d.family.Γ, γ ≠ 1 →
        ¬ ∀ c, γ • f.φ (t • v) j c = b₁.φ (w t) j c := by
      rw [Filter.eventually_all]
      intro γ
      by_cases hγ : γ = 1
      · exact Eventually.of_forall fun _ h => absurd hγ h
      · exact (hkey γ hγ).mono fun _ h _ => h
    filter_upwards [hall_γ, ht_f, ht_b, hpre_eq] with t ht htf htb hpre
    have hmid_f := (f.extendsMap.2 j).2 (t • v) htf
    have hmid_b := (b₁.extendsMap.2 j).2 (w t) htb
    have hmid_b' := movingIdentification_of_preimage_eq hmid_f hmid_b hpre
    obtain ⟨γ, hγ⟩ := LiftUniqueness.exists_smul_eq d a.domain (vary f.toCoordinates (t • v))
      (f.φ (t • v) j) (b₁.φ (w t) j) hmid_f hmid_b'
    have h1 : γ = 1 := by
      by_contra hne; exact ht γ hne hγ
    funext c
    have h2 := hγ c
    rwa [h1, one_smul] at h2
  exact ⟨w, hw0, hw_deriv, hφ_eq⟩

end LiftRealize

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up
