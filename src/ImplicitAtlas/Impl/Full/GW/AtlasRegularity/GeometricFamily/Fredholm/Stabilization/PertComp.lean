import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up.BumpSection
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up.LiftPath

/-!
# Local bump compensators and divisor-preimage helpers for `Stabilization`

Exposes clean versions of the local bump compensator (`exists_local_compensator_stab`) and
set-cardinality preimage equality (`preimage_eq_of_injective_subset_stab`,
`movingIdentification_of_preimage_eq_stab`) used to realize both model rays and gluing rays along
the same high-regularity lift chart `b₁ : Chart M₁`.
-/

noncomputable section

set_option maxHeartbeats 1500000

open scoped Manifold ContDiff ENNReal Topology BigOperators
open Filter Set Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.Stabilization

section PertComp

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  {a : ThickenedMap J β α}

/-- Strict Fréchet derivative of the 2-parameter bump variation at `(x₀, (0, 0))` in `M₁.H`. -/
private theorem vary_chart_two_hasStrictFDerivAt_stab {k₁ : ℕ} (M₁ : Model a k₁ 2) (b₁ : Chart M₁)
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
  have hexp_cd : ContDiffAt ℝ ∞ (Change.Up.expChart b₁ (M₁.H.center D.i₀)) (q₀ x₀, 0) :=
    expChart_contDiffAt b₁ (M₁.H.center D.i₀) hq₀_tgt
  let pairFn : PlaneCoord × (ℝ × ℝ) → V × V := fun q =>
    (q₀ q.1, q.2.1 • ξ₀ q.1 + q.2.2 • ξ₁ q.1)
  let G : PlaneCoord × (ℝ × ℝ) → ℝ × ℝ := fun q =>
    χ (Change.Up.expChart b₁ (M₁.H.center D.i₀) (pairFn q))
  have hpair_cd : ContDiffAt ℝ 1 pairFn (x₀, (0, 0)) :=
    (hq₀_cd.of_le (mod_cast le_top) |>.comp (x₀, (0, 0)) contDiffAt_fst).prod
      (((contDiffAt_fst.comp (x₀, (0, 0)) contDiffAt_snd).smul
          (hξ₀_cd.comp (x₀, (0, 0)) contDiffAt_fst)).add
        ((contDiffAt_snd.comp (x₀, (0, 0)) contDiffAt_snd).smul
          (hξ₁_cd.comp (x₀, (0, 0)) contDiffAt_fst)))
  have hpair0 : pairFn (x₀, (0, 0)) = (q₀ x₀, 0) := by simp [pairFn]
  have hexp_eval : Change.Up.expChart b₁ (M₁.H.center D.i₀) (q₀ x₀, 0) = q₀ x₀ := by
    simp only [Change.Up.expChart, map_zero, b₁.based]; exact c'.right_inv hq₀_tgt
  have hG_cd : ContDiffAt ℝ 1 G (x₀, (0, 0)) := by
    have h1 : ContDiffAt ℝ 1 (Change.Up.expChart b₁ (M₁.H.center D.i₀)) (pairFn (x₀, (0, 0))) := by
      rw [hpair0]; exact hexp_cd.of_le (mod_cast le_top)
    have h2 : ContDiffAt ℝ 1 χ (Change.Up.expChart b₁ (M₁.H.center D.i₀) (pairFn (x₀, (0, 0)))) := by
      rw [hpair0, hexp_eval]; exact hχ_cd.of_le (mod_cast le_top)
    exact ContDiffAt.comp (g := χ) (f := fun q : PlaneCoord × (ℝ × ℝ) =>
      Change.Up.expChart b₁ (M₁.H.center D.i₀) (pairFn q)) (x₀, (0, 0)) h2 (h1.comp (x₀, (0, 0)) hpair_cd)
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
            (M₁.ξ w (a.domain.curve.ν z))) := by ext j; rfl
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
      rw [map_add, map_smul, map_smul, hξ_eq v₀, hξ_eq v₁]; simp [map_add, map_smul]
    dsimp only [G, χ, Change.Up.expChart, pairFn] at hqc' ⊢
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
  suffices hL_eq : fderiv ℝ G (x₀, (0, 0)) = L_goal by rwa [hL_eq] at hG_strict
  have hfd_G := (hG_cd.differentiableAt (le_refl 1)).hasFDerivAt
  refine ContinuousLinearMap.ext fun ⟨dx, d₀, d₁⟩ => ?_
  have hsplit : (dx, (d₀, d₁)) = (dx, ((0 : ℝ), (0 : ℝ))) + ((0 : PlaneCoord), (d₀, d₁)) := by
    ext <;> simp
  rw [hsplit, map_add, map_add]
  congr 1
  · have hcomp := hG_strict.hasFDerivAt.comp x₀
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
  · let A_lin : ℝ × ℝ →L[ℝ] V :=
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
      have h2_raw : HasFDerivAt (Change.Up.expChart b₁ (M₁.H.center D.i₀))
          (fderiv ℝ (Change.Up.expChart b₁ (M₁.H.center D.i₀)) (q₀ x₀, (0 : ℝ) • ξ₀ x₀ + (0 : ℝ) • ξ₁ x₀))
          (q₀ x₀, (0 : ℝ) • ξ₀ x₀ + (0 : ℝ) • ξ₁ x₀) := by
        simp only [zero_smul, add_zero]; exact (hexp_cd.differentiableAt (by simp)).hasFDerivAt
      have h2 := h2_raw.comp ((0 : ℝ), (0 : ℝ)) h1
      have h3_raw : HasFDerivAt χ
          (fderiv ℝ χ (Change.Up.expChart b₁ (M₁.H.center D.i₀) (q₀ x₀, (0 : ℝ) • ξ₀ x₀ + (0 : ℝ) • ξ₁ x₀)))
          (Change.Up.expChart b₁ (M₁.H.center D.i₀) (q₀ x₀, (0 : ℝ) • ξ₀ x₀ + (0 : ℝ) • ξ₁ x₀)) := by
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
        have h1' : (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, ℝ × ℝ) D.π₀ ((D.c₀ ∘ c'.symm) (q₀ x₀)) : V →L[ℝ] ℝ × ℝ) =
            mfderiv 𝓘(ℝ, V) 𝓘(ℝ, ℝ × ℝ) D.π₀ (D.c₀ (a.u p₀)) := by
          have : ∀ x y : V, x = y → (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, ℝ × ℝ) D.π₀ x : V →L[ℝ] ℝ × ℝ) =
              mfderiv 𝓘(ℝ, V) 𝓘(ℝ, ℝ × ℝ) D.π₀ y := by rintro _ _ rfl; rfl
          exact this _ _ (by simp only [Function.comp_apply, hinv_q₀])
        have h2' : (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) D.c₀ (c'.symm (q₀ x₀)) : V →L[ℝ] V) =
            mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) D.c₀ (a.u p₀) := by
          have : ∀ x y : X, x = y → (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) D.c₀ x : V →L[ℝ] V) =
              mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) D.c₀ y := by rintro _ _ rfl; rfl
          exact this _ _ hinv_q₀
        rw [h1, h2, h1', h2']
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
        rw [hq₀_val]; exact congrArg (fun L => L (M₁.ξ w p₀)) hcomp_c.symm
      rw [hback, mfderiv_eq_fderiv, D.π₀.fderiv]; rfl
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.zero_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.one_apply, map_zero, zero_add, A_lin, L_goal] at hpt ⊢
    rw [hpt, map_add, map_smul, map_smul, hχ_eval v₀, hχ_eval v₁]

/-- Local `C¹` compensator keeping `vary b₁` on `d.D.carrier` near `x₀`. -/
theorem exists_local_compensator_stab {k₁ : ℕ} (M₁ : Model a k₁ 2) (b₁ : Chart M₁)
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
    have h2 := vary_chart_two_hasStrictFDerivAt_stab M₁ b₁ v₀ v₁ D
    refine (hasStrictFDerivAt_fst.prod h2).congr_fderiv ?_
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
    rw [hvar, (D.hcar (a.u p₀) D.hu_src).1.mp hmem]; rfl
  let Ψ := hΦ_strict.localInverse Φ L_equiv (x₀, (0, 0))
  let δ_of : PlaneCoord → ℝ × ℝ := fun x => (Ψ (x, (0, 0))).2
  have hδ0 : δ_of x₀ = (0, 0) := by
    dsimp only [δ_of, Ψ]
    have h := hΦ_strict.localInverse_apply_image (f := Φ) (f' := L_equiv) (a := (x₀, (0, 0)))
    rw [hΦ0] at h; exact congrArg Prod.snd h
  have hδ_fd : HasFDerivAt δ_of (-D.e₀.toContinuousLinearMap) x₀ := by
    have hΨ_fd := hΦ_strict.to_localInverse
    rw [hΦ0] at hΨ_fd
    have hcomp := (hasStrictFDerivAt_snd.comp (x₀, (0, 0)) hΨ_fd).hasFDerivAt.comp x₀
      ((hasFDerivAt_id (𝕜 := ℝ) x₀).prod (hasFDerivAt_const (𝕜 := ℝ) ((0 : ℝ), (0 : ℝ)) x₀))
    refine hcomp.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun dx => ?_
    change ((0 : ℝ × ℝ) - D.e₀ dx) = -D.e₀ dx; simp
  have h_in_D : ∀ᶠ x in 𝓝 x₀,
      vary b₁.toCoordinates ((δ_of x).1 • v₀ + (δ_of x).2 • v₁)
        (a.domain.curve.ν ((M₁.H.coord D.i₀).symm x)) ∈ d.D.carrier := by
    have h_right := hΦ_strict.eventually_right_inverse
    rw [hΦ0] at h_right
    have hΦ_eq : ∀ᶠ x in 𝓝 x₀, Φ (Ψ (x, (0, 0))) = (x, (0, 0)) :=
      (continuousAt_id.prod continuousAt_const).eventually h_right
    set c' := chartAt V (M₁.H.center D.i₀)
    have hu_c' : a.u p₀ ∈ c'.source := by
      have := M₁.H.fits D.i₀ x₀ (subset_closure D.hx₀_core); rwa [hinv_x₀, hνz₀] at this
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
            (M₁.ξ w (a.domain.curve.ν z))) := by ext j; rfl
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

/-- If `S` has cardinality `r` (via `e : S ≃ Fin r`) and contains the range of an injection
`q : Fin r → C`, then `S = Set.range q`. -/
theorem set_eq_range_of_equiv_injective {C : Type*} {r : ℕ} {S : Set C}
    (e : S ≃ Fin r) (q : Fin r → C) (hq_inj : Function.Injective q)
    (h : ∀ s, q s ∈ S) : S = Set.range q := by
  let g : Fin r → S := fun s => ⟨q s, h s⟩
  have hg_inj : Function.Injective g := fun s₁ s₂ hs => hq_inj (congrArg Subtype.val hs)
  have hfg_surj : Function.Surjective (e ∘ g) :=
    Finite.injective_iff_surjective.mp (e.injective.comp hg_inj)
  ext x; constructor
  · intro hx
    obtain ⟨s, hs⟩ := hfg_surj (e ⟨x, hx⟩)
    exact ⟨s, congrArg Subtype.val (e.injective hs)⟩
  · rintro ⟨s, rfl⟩; exact h s

/-- Transfer `movingIdentification` across two maps with the same divisor preimage. -/
theorem movingIdentification_of_preimage_eq_stab {d : ThickeningDatum g n atlas J}
    {A : MarkedCurve g n} {u₁ u₂ : A.curve.C → X} {φ₁ φ₂ : A.curve.C → d.C}
    (h₁ : movingIdentification d A u₁ φ₁) (h₂ : movingIdentification d A u₂ φ₂)
    (heq : u₁ ⁻¹' d.D.carrier = u₂ ⁻¹' d.D.carrier) :
    movingIdentification d A u₁ φ₂ := by
  refine ⟨h₁.1, h₁.2.1, ?_⟩
  obtain ⟨m, iso, hφ, hcar⟩ := h₂.2.2
  refine ⟨m, iso, hφ, fun z => ?_⟩
  have hz : u₁ z ∈ d.D.carrier ↔ u₂ z ∈ d.D.carrier := Set.ext_iff.mp heq z
  exact hz.trans (hcar z)

end PertComp

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.Stabilization
