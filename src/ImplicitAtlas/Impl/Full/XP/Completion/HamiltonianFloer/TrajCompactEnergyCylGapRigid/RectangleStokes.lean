import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyCylGapRigid.PoincareLemma

/-!
# Pullback potential and rectangle Stokes identity on a ball in `E`

For a local symplectomorphism `Ψ : Metric.ball y₀ r₁ → Metric.ball y₀ r` preserving a smooth
closed 2-form `om`, constructs a scalar potential `f` vanishing at `y₀` with
`df = Ψ^*(conePrimitive y₀ om) - conePrimitive y₀ om`, and proves the rectangle Stokes identity
for `C²` strips `v : U × ℝ → Metric.ball y₀ r₁` satisfying `v (0, s) = Ψ (v (1, s))`.
-/

noncomputable section

open scoped Classical Topology ContDiff
open Set Filter MeasureTheory

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1200000

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyCylGapRigid

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Pullback of `conePrimitive y₀ om` by a local symplectomorphism `Ψ` differs from
`conePrimitive y₀ om` by `df` for an explicit scalar potential `f` vanishing at `y₀`. -/
theorem exists_pullback_potential (y₀ : E) (om : E → E →L[ℝ] E →L[ℝ] ℝ) {r r₁ : ℝ}
    (hr₁_le : r₁ ≤ r)
    (hom_cd : ContDiffOn ℝ ∞ om (Metric.ball y₀ r))
    (hom_skew : ∀ y ∈ Metric.ball y₀ r, ∀ u v, om y u v = -om y v u)
    (hom_closed : ∀ y ∈ Metric.ball y₀ r, ∀ u v w,
      fderiv ℝ om y u v w + fderiv ℝ om y v w u + fderiv ℝ om y w u v = 0)
    (Ψ : E → E) (hΨ_cd : ContDiffOn ℝ ∞ Ψ (Metric.ball y₀ r₁))
    (hΨ_maps : MapsTo Ψ (Metric.ball y₀ r₁) (Metric.ball y₀ r))
    (hΨ_symp : ∀ y ∈ Metric.ball y₀ r₁, ∀ u w,
      om (Ψ y) (fderiv ℝ Ψ y u) (fderiv ℝ Ψ y w) = om y u w) :
    ∃ f : E → ℝ, f y₀ = 0 ∧ ContinuousOn f (Metric.ball y₀ r₁) ∧
      ∀ y ∈ Metric.ball y₀ r₁,
        HasFDerivAt f ((conePrimitive y₀ om (Ψ y)).comp (fderiv ℝ Ψ y) - conePrimitive y₀ om y) y := by
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hsub : Metric.ball y₀ r₁ ⊆ Metric.ball y₀ r := Metric.ball_subset_ball hr₁_le
  obtain ⟨hlam_diff, hlam'_cont⟩ := hasFDerivAt_conePrimitive y₀ om hom_cd
  have hlam_cont : ContinuousOn (conePrimitive y₀ om) (Metric.ball y₀ r) :=
    fun z hz => (hlam_diff z hz).continuousAt.continuousWithinAt
  have hΨ_cont : ContinuousOn Ψ (Metric.ball y₀ r₁) := hΨ_cd.continuousOn
  have hΨ'_cd : ContDiffOn ℝ ∞ (fderiv ℝ Ψ) (Metric.ball y₀ r₁) :=
    hΨ_cd.fderiv_of_isOpen Metric.isOpen_ball (by exact_mod_cast le_top)
  have hΨ'_cont : ContinuousOn (fderiv ℝ Ψ) (Metric.ball y₀ r₁) := hΨ'_cd.continuousOn
  have hΨ''_cont : ContinuousOn (fderiv ℝ (fderiv ℝ Ψ)) (Metric.ball y₀ r₁) :=
    hΨ'_cd.continuousOn_fderiv_of_isOpen Metric.isOpen_ball (by exact_mod_cast le_top)
  let α : E → E →L[ℝ] ℝ := fun y =>
    (conePrimitive y₀ om (Ψ y)).comp (fderiv ℝ Ψ y) - conePrimitive y₀ om y
  let α' : E → E →L[ℝ] E →L[ℝ] ℝ := fun y =>
    ((ContinuousLinearMap.compL ℝ E E ℝ).flip (fderiv ℝ Ψ y)).comp
      ((conePrimitiveDeriv y₀ om (Ψ y)).comp (fderiv ℝ Ψ y)) +
    ((ContinuousLinearMap.compL ℝ E E ℝ) (conePrimitive y₀ om (Ψ y))).comp
      (fderiv ℝ (fderiv ℝ Ψ) y) -
    conePrimitiveDeriv y₀ om y
  have hα_diff : ∀ y ∈ Metric.ball y₀ r₁, HasFDerivAt α (α' y) y := by
    intro y hy
    have hΨ_at : HasFDerivAt Ψ (fderiv ℝ Ψ y) y :=
      ((hΨ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hy)).differentiableAt
        (by exact_mod_cast le_top)).hasFDerivAt
    have hΨ'_at : HasFDerivAt (fderiv ℝ Ψ) (fderiv ℝ (fderiv ℝ Ψ) y) y :=
      ((hΨ'_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hy)).differentiableAt
        (by exact_mod_cast le_top)).hasFDerivAt
    have hlamΨ : HasFDerivAt (fun z => conePrimitive y₀ om (Ψ z))
        ((conePrimitiveDeriv y₀ om (Ψ y)).comp (fderiv ℝ Ψ y)) y :=
      (hlam_diff (Ψ y) (hΨ_maps hy)).comp y hΨ_at
    have hcomp := (ContinuousLinearMap.compL ℝ E E ℝ).isBoundedBilinearMap.hasFDerivAt
      (conePrimitive y₀ om (Ψ y), fderiv ℝ Ψ y)
    have hprod := hcomp.comp y (hlamΨ.prod hΨ'_at)
    have hsub_d := hprod.sub (hlam_diff y (hsub hy))
    convert hsub_d using 1
    ext ξ η
    simp [α', ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.flip_apply,
      IsBoundedBilinearMap.deriv_apply]
    ring
  have hα'_cont : ContinuousOn α' (Metric.ball y₀ r₁) := by
    have hcompL : Continuous (ContinuousLinearMap.compL ℝ E E ℝ) :=
      (ContinuousLinearMap.compL ℝ E E ℝ).continuous
    have hflip_compL : Continuous (fun B : E →L[ℝ] E => (ContinuousLinearMap.compL ℝ E E ℝ).flip B) :=
      (ContinuousLinearMap.compL ℝ E E ℝ).flip.continuous
    have h1 : ContinuousOn (fun y => ((ContinuousLinearMap.compL ℝ E E ℝ).flip (fderiv ℝ Ψ y)).comp
        ((conePrimitiveDeriv y₀ om (Ψ y)).comp (fderiv ℝ Ψ y))) (Metric.ball y₀ r₁) :=
      (hflip_compL.comp_continuousOn hΨ'_cont).clm_comp
        ((hlam'_cont.comp hΨ_cont hΨ_maps).clm_comp hΨ'_cont)
    have h2 : ContinuousOn (fun y => ((ContinuousLinearMap.compL ℝ E E ℝ) (conePrimitive y₀ om (Ψ y))).comp
        (fderiv ℝ (fderiv ℝ Ψ) y)) (Metric.ball y₀ r₁) :=
      (hcompL.comp_continuousOn (hlam_cont.comp hΨ_cont hΨ_maps)).clm_comp hΨ''_cont
    exact (h1.add h2).sub (hlam'_cont.mono hsub)
  have hα_closed : ∀ y ∈ Metric.ball y₀ r₁, ∀ ξ η, α' y ξ η = α' y η ξ := by
    intro y hy ξ η
    have hΨ_sym : fderiv ℝ (fderiv ℝ Ψ) y ξ η = fderiv ℝ (fderiv ℝ Ψ) y η ξ :=
      ((hΨ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hy)).isSymmSndFDerivAt
        (by simp [minSmoothness]; exact WithTop.coe_le_coe.mpr le_top)).eq ξ η
    have hdlam_Ψ := conePrimitive_extDeriv y₀ om hom_cd hom_skew hom_closed (hΨ_maps hy)
      (fderiv ℝ Ψ y ξ) (fderiv ℝ Ψ y η)
    have hdlam_y := conePrimitive_extDeriv y₀ om hom_cd hom_skew hom_closed (hsub hy) ξ η
    have hsymp := hΨ_symp y hy ξ η
    simp only [α', ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.compL_apply]
    rw [hΨ_sym]
    linarith
  refine ⟨coneScalar y₀ α, coneScalar_center y₀ α, ?_, ?_⟩
  · intro y hy
    exact (hasFDerivAt_coneScalar y₀ α α' hα_diff hα'_cont hα_closed hy).continuousAt.continuousWithinAt
  · intro y hy
    exact hasFDerivAt_coneScalar y₀ α α' hα_diff hα'_cont hα_closed hy

/-- Rectangle Stokes identity for a `C²` strip `v : ℝ × ℝ → E` with `v (0, s) = Ψ (v (1, s))`. -/
theorem rectangle_stokes (y₀ : E) (om : E → E →L[ℝ] E →L[ℝ] ℝ) {r r₁ : ℝ}
    (hr₁_le : r₁ ≤ r)
    (hom_cd : ContDiffOn ℝ ∞ om (Metric.ball y₀ r))
    (hom_skew : ∀ y ∈ Metric.ball y₀ r, ∀ u v, om y u v = -om y v u)
    (hom_closed : ∀ y ∈ Metric.ball y₀ r, ∀ u v w,
      fderiv ℝ om y u v w + fderiv ℝ om y v w u + fderiv ℝ om y w u v = 0)
    (Ψ : E → E) (hΨ_cd : ContDiffOn ℝ ∞ Ψ (Metric.ball y₀ r₁))
    (f : E → ℝ)
    (hf_deriv : ∀ y ∈ Metric.ball y₀ r₁,
      HasFDerivAt f ((conePrimitive y₀ om (Ψ y)).comp (fderiv ℝ Ψ y) - conePrimitive y₀ om y) y)
    {U : Set ℝ} (hU_open : IsOpen U) (hIcc_sub : Icc (0 : ℝ) 1 ⊆ U)
    (v : ℝ × ℝ → E) (hv_cd : ContDiffOn ℝ 2 v (U ×ˢ univ))
    (hv_ball : ∀ τ ∈ U, ∀ s : ℝ, v (τ, s) ∈ Metric.ball y₀ r₁)
    (hv_bdry : ∀ s : ℝ, v (0, s) = Ψ (v (1, s)))
    {a b : ℝ} (hab : a ≤ b) :
    ∫ s in a..b, ∫ τ in (0 : ℝ)..1,
      om (v (τ, s)) (fderiv ℝ v (τ, s) (0, 1)) (fderiv ℝ v (τ, s) (1, 0)) =
      ((∫ τ in (0 : ℝ)..1, conePrimitive y₀ om (v (τ, b)) (fderiv ℝ v (τ, b) (1, 0))) +
        f (v (1, b))) -
      ((∫ τ in (0 : ℝ)..1, conePrimitive y₀ om (v (τ, a)) (fderiv ℝ v (τ, a) (1, 0))) +
        f (v (1, a))) := by
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hsub : Metric.ball y₀ r₁ ⊆ Metric.ball y₀ r := Metric.ball_subset_ball hr₁_le
  obtain ⟨hlam_diff, hlam'_cont⟩ := hasFDerivAt_conePrimitive y₀ om hom_cd
  have hlam_cont : ContinuousOn (conePrimitive y₀ om) (Metric.ball y₀ r) :=
    fun z hz => (hlam_diff z hz).continuousAt.continuousWithinAt
  have hU_prod_open : IsOpen (U ×ˢ (univ : Set ℝ)) := hU_open.prod isOpen_univ
  have hv_cont : ContinuousOn v (U ×ˢ univ) := hv_cd.continuousOn
  have hv'_cd : ContDiffOn ℝ 1 (fderiv ℝ v) (U ×ˢ univ) :=
    hv_cd.fderiv_of_isOpen hU_prod_open (by norm_num)
  have hv'_cont : ContinuousOn (fderiv ℝ v) (U ×ˢ univ) := hv'_cd.continuousOn
  have hv''_cont : ContinuousOn (fderiv ℝ (fderiv ℝ v)) (U ×ˢ univ) :=
    hv'_cd.continuousOn_fderiv_of_isOpen hU_prod_open le_rfl
  let lam := conePrimitive y₀ om
  let lam' := conePrimitiveDeriv y₀ om
  let P : ℝ × ℝ → ℝ := fun q => lam (v q) (fderiv ℝ v q (1, 0))
  let Q : ℝ × ℝ → ℝ := fun q => lam (v q) (fderiv ℝ v q (0, 1))
  let Ps : ℝ × ℝ → ℝ := fun q =>
    lam' (v q) (fderiv ℝ v q (0, 1)) (fderiv ℝ v q (1, 0)) +
    lam (v q) (fderiv ℝ (fderiv ℝ v) q (0, 1) (1, 0))
  let Qτ : ℝ × ℝ → ℝ := fun q =>
    lam' (v q) (fderiv ℝ v q (1, 0)) (fderiv ℝ v q (0, 1)) +
    lam (v q) (fderiv ℝ (fderiv ℝ v) q (1, 0) (0, 1))
  have hPs_deriv : ∀ τ ∈ U, ∀ s : ℝ, HasDerivAt (fun s' => P (τ, s')) (Ps (τ, s)) s := by
    intro τ hτ s
    have hq : (τ, s) ∈ U ×ˢ (univ : Set ℝ) := ⟨hτ, mem_univ s⟩
    have hv_at : HasFDerivAt v (fderiv ℝ v (τ, s)) (τ, s) :=
      ((hv_cd.contDiffAt (hU_prod_open.mem_nhds hq)).differentiableAt (by norm_num)).hasFDerivAt
    have hv'_at : HasFDerivAt (fderiv ℝ v) (fderiv ℝ (fderiv ℝ v) (τ, s)) (τ, s) :=
      ((hv'_cd.contDiffAt (hU_prod_open.mem_nhds hq)).differentiableAt le_rfl).hasFDerivAt
    have hpath : HasDerivAt (fun s' : ℝ => (τ, s')) ((0 : ℝ), (1 : ℝ)) s := by
      simpa using ((hasDerivAt_const s τ).hasFDerivAt.prod (hasDerivAt_id s).hasFDerivAt).hasDerivAt
    have hvs : HasDerivAt (fun s' => v (τ, s')) (fderiv ℝ v (τ, s) (0, 1)) s := by
      simpa [Function.comp_def] using hv_at.comp_hasDerivAt s hpath
    have hlams : HasDerivAt (fun s' => lam (v (τ, s')))
        (lam' (v (τ, s)) (fderiv ℝ v (τ, s) (0, 1))) s := by
      simpa [Function.comp_def] using
        (hlam_diff (v (τ, s)) (hsub (hv_ball τ hτ s))).comp_hasDerivAt s hvs
    have hvτs : HasDerivAt (fun s' => fderiv ℝ v (τ, s') (1, 0))
        (fderiv ℝ (fderiv ℝ v) (τ, s) (0, 1) (1, 0)) s := by
      have h1 := hv'_at.clm_apply (hasFDerivAt_const (𝕜 := ℝ) (E := ℝ × ℝ) ((1 : ℝ), (0 : ℝ)) (τ, s))
      simpa [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply] using
        h1.comp_hasDerivAt s hpath
    exact hlams.clm_apply hvτs
  have hQτ_deriv : ∀ τ ∈ U, ∀ s : ℝ, HasDerivAt (fun τ' => Q (τ', s)) (Qτ (τ, s)) τ := by
    intro τ hτ s
    have hq : (τ, s) ∈ U ×ˢ (univ : Set ℝ) := ⟨hτ, mem_univ s⟩
    have hv_at : HasFDerivAt v (fderiv ℝ v (τ, s)) (τ, s) :=
      ((hv_cd.contDiffAt (hU_prod_open.mem_nhds hq)).differentiableAt (by norm_num)).hasFDerivAt
    have hv'_at : HasFDerivAt (fderiv ℝ v) (fderiv ℝ (fderiv ℝ v) (τ, s)) (τ, s) :=
      ((hv'_cd.contDiffAt (hU_prod_open.mem_nhds hq)).differentiableAt le_rfl).hasFDerivAt
    have hpath : HasDerivAt (fun τ' : ℝ => (τ', s)) ((1 : ℝ), (0 : ℝ)) τ := by
      simpa using ((hasDerivAt_id τ).hasFDerivAt.prod (hasDerivAt_const τ s).hasFDerivAt).hasDerivAt
    have hvτ : HasDerivAt (fun τ' => v (τ', s)) (fderiv ℝ v (τ, s) (1, 0)) τ := by
      simpa [Function.comp_def] using hv_at.comp_hasDerivAt τ hpath
    have hlamτ : HasDerivAt (fun τ' => lam (v (τ', s)))
        (lam' (v (τ, s)) (fderiv ℝ v (τ, s) (1, 0))) τ := by
      simpa [Function.comp_def] using
        (hlam_diff (v (τ, s)) (hsub (hv_ball τ hτ s))).comp_hasDerivAt τ hvτ
    have hvsτ : HasDerivAt (fun τ' => fderiv ℝ v (τ', s) (0, 1))
        (fderiv ℝ (fderiv ℝ v) (τ, s) (1, 0) (0, 1)) τ := by
      have h1 := hv'_at.clm_apply (hasFDerivAt_const (𝕜 := ℝ) (E := ℝ × ℝ) ((0 : ℝ), (1 : ℝ)) (τ, s))
      simpa [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply] using
        h1.comp_hasDerivAt τ hpath
    exact hlamτ.clm_apply hvsτ
  have hpoint : ∀ τ ∈ U, ∀ s : ℝ,
      om (v (τ, s)) (fderiv ℝ v (τ, s) (0, 1)) (fderiv ℝ v (τ, s) (1, 0)) =
      Ps (τ, s) - Qτ (τ, s) := by
    intro τ hτ s
    have hsym : fderiv ℝ (fderiv ℝ v) (τ, s) (0, 1) (1, 0) =
        fderiv ℝ (fderiv ℝ v) (τ, s) (1, 0) (0, 1) :=
      ((hv_cd.contDiffAt (hU_prod_open.mem_nhds ⟨hτ, mem_univ s⟩)).isSymmSndFDerivAt
        (by simp [minSmoothness])).eq (0, 1) (1, 0)
    have hd := conePrimitive_extDeriv y₀ om hom_cd hom_skew hom_closed (hsub (hv_ball τ hτ s))
      (fderiv ℝ v (τ, s) (0, 1)) (fderiv ℝ v (τ, s) (1, 0))
    dsimp [Ps, Qτ, lam, lam']
    rw [hsym]
    linarith
  have hPs_cont : ContinuousOn Ps (U ×ˢ univ) := by
    have hv_maps : MapsTo v (U ×ˢ univ) (Metric.ball y₀ r) := fun q hq => hsub (hv_ball q.1 hq.1 q.2)
    have h1 := ((hlam'_cont.comp hv_cont hv_maps).clm_apply
      ((ContinuousLinearMap.apply ℝ E ((0 : ℝ), (1 : ℝ))).continuous.comp_continuousOn hv'_cont)).clm_apply
      ((ContinuousLinearMap.apply ℝ E ((1 : ℝ), (0 : ℝ))).continuous.comp_continuousOn hv'_cont)
    have h2 := (hlam_cont.comp hv_cont hv_maps).clm_apply
      (((ContinuousLinearMap.apply ℝ E ((1 : ℝ), (0 : ℝ))).comp
        (ContinuousLinearMap.apply ℝ ((ℝ × ℝ) →L[ℝ] E) ((0 : ℝ), (1 : ℝ)))).continuous.comp_continuousOn
        hv''_cont)
    exact h1.add h2
  have hQτ_cont : ContinuousOn Qτ (U ×ˢ univ) := by
    have hv_maps : MapsTo v (U ×ˢ univ) (Metric.ball y₀ r) := fun q hq => hsub (hv_ball q.1 hq.1 q.2)
    have h1 := ((hlam'_cont.comp hv_cont hv_maps).clm_apply
      ((ContinuousLinearMap.apply ℝ E ((1 : ℝ), (0 : ℝ))).continuous.comp_continuousOn hv'_cont)).clm_apply
      ((ContinuousLinearMap.apply ℝ E ((0 : ℝ), (1 : ℝ))).continuous.comp_continuousOn hv'_cont)
    have h2 := (hlam_cont.comp hv_cont hv_maps).clm_apply
      (((ContinuousLinearMap.apply ℝ E ((0 : ℝ), (1 : ℝ))).comp
        (ContinuousLinearMap.apply ℝ ((ℝ × ℝ) →L[ℝ] E) ((1 : ℝ), (0 : ℝ)))).continuous.comp_continuousOn
        hv''_cont)
    exact h1.add h2
  have hsplit : ∀ s ∈ Icc a b,
      (∫ τ in (0 : ℝ)..1, om (v (τ, s)) (fderiv ℝ v (τ, s) (0, 1)) (fderiv ℝ v (τ, s) (1, 0))) =
      (∫ τ in (0 : ℝ)..1, Ps (τ, s)) - (∫ τ in (0 : ℝ)..1, Qτ (τ, s)) := by
    intro s _
    have hcongr : EqOn (fun τ => om (v (τ, s)) (fderiv ℝ v (τ, s) (0, 1)) (fderiv ℝ v (τ, s) (1, 0)))
        (fun τ => Ps (τ, s) - Qτ (τ, s)) (uIcc 0 1) := by
      intro τ hτ
      rw [uIcc_of_le zero_le_one] at hτ
      exact hpoint τ (hIcc_sub hτ) s
    rw [intervalIntegral.integral_congr hcongr]
    have hi1 : IntervalIntegrable (fun τ => Ps (τ, s)) volume 0 1 :=
      (hPs_cont.comp (continuousOn_id.prod continuousOn_const) fun τ hτ =>
        ⟨hIcc_sub hτ, mem_univ s⟩).intervalIntegrable_of_Icc zero_le_one
    have hi2 : IntervalIntegrable (fun τ => Qτ (τ, s)) volume 0 1 :=
      (hQτ_cont.comp (continuousOn_id.prod continuousOn_const) fun τ hτ =>
        ⟨hIcc_sub hτ, mem_univ s⟩).intervalIntegrable_of_Icc zero_le_one
    exact intervalIntegral.integral_sub hi1 hi2
  rw [intervalIntegral.integral_congr (by rwa [uIcc_of_le hab])]
  have hIntPs : IntervalIntegrable (fun s => ∫ τ in (0 : ℝ)..1, Ps (τ, s)) volume a b := by
    have hrect : ContinuousOn (fun p : ℝ × ℝ => Ps (p.2, p.1)) (Icc a b ×ˢ Icc 0 1) :=
      hPs_cont.comp (continuousOn_snd.prod continuousOn_fst) fun p hp => ⟨hIcc_sub hp.2, mem_univ p.1⟩
    exact (continuousOn_intervalIntegral_of_continuousOn zero_le_one hrect).intervalIntegrable_of_Icc hab
  have hQ_ftc : ∀ s : ℝ, ∫ τ in (0 : ℝ)..1, Qτ (τ, s) = Q (1, s) - Q (0, s) := by
    intro s
    have hd : ∀ τ ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun τ' => Q (τ', s)) (Qτ (τ, s)) τ := by
      intro τ hτ
      rw [uIcc_of_le zero_le_one] at hτ
      exact hQτ_deriv τ (hIcc_sub hτ) s
    have hi : IntervalIntegrable (fun τ => Qτ (τ, s)) volume 0 1 :=
      (hQτ_cont.comp (continuousOn_id.prod continuousOn_const) fun τ hτ =>
        ⟨hIcc_sub hτ, mem_univ s⟩).intervalIntegrable_of_Icc zero_le_one
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have hf_comp_deriv : ∀ s : ℝ,
      HasDerivAt (fun s' => f (v (1, s'))) (Q (0, s) - Q (1, s)) s := by
    intro s
    have h1U : (1 : ℝ) ∈ U := hIcc_sub ⟨zero_le_one, le_rfl⟩
    have h0U : (0 : ℝ) ∈ U := hIcc_sub ⟨le_rfl, zero_le_one⟩
    have hv1_at : HasFDerivAt v (fderiv ℝ v (1, s)) (1, s) :=
      ((hv_cd.contDiffAt (hU_prod_open.mem_nhds ⟨h1U, mem_univ s⟩)).differentiableAt
        (by norm_num)).hasFDerivAt
    have hv0_at : HasFDerivAt v (fderiv ℝ v (0, s)) (0, s) :=
      ((hv_cd.contDiffAt (hU_prod_open.mem_nhds ⟨h0U, mem_univ s⟩)).differentiableAt
        (by norm_num)).hasFDerivAt
    have hv1s : HasDerivAt (fun s' => v (1, s')) (fderiv ℝ v (1, s) (0, 1)) s := by
      have hp : HasDerivAt (fun s' : ℝ => ((1 : ℝ), s')) ((0 : ℝ), (1 : ℝ)) s := by
        simpa using ((hasDerivAt_const s (1 : ℝ)).hasFDerivAt.prod (hasDerivAt_id s).hasFDerivAt).hasDerivAt
      simpa [Function.comp_def] using hv1_at.comp_hasDerivAt s hp
    have hv0s : HasDerivAt (fun s' => v (0, s')) (fderiv ℝ v (0, s) (0, 1)) s := by
      have hp : HasDerivAt (fun s' : ℝ => ((0 : ℝ), s')) ((0 : ℝ), (1 : ℝ)) s := by
        simpa using ((hasDerivAt_const s (0 : ℝ)).hasFDerivAt.prod (hasDerivAt_id s).hasFDerivAt).hasDerivAt
      simpa [Function.comp_def] using hv0_at.comp_hasDerivAt s hp
    have hΨ_at : HasFDerivAt Ψ (fderiv ℝ Ψ (v (1, s))) (v (1, s)) :=
      ((hΨ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (hv_ball 1 h1U s))).differentiableAt
        (by exact_mod_cast le_top)).hasFDerivAt
    have hv0s' : HasDerivAt (fun s' => v (0, s')) (fderiv ℝ Ψ (v (1, s)) (fderiv ℝ v (1, s) (0, 1))) s := by
      have hcomp : HasDerivAt (fun s' => Ψ (v (1, s')))
          (fderiv ℝ Ψ (v (1, s)) (fderiv ℝ v (1, s) (0, 1))) s := by
        simpa [Function.comp_def] using hΨ_at.comp_hasDerivAt s hv1s
      exact hcomp.congr_of_eventuallyEq (Eventually.of_forall hv_bdry)
    have hderiv_eq : fderiv ℝ v (0, s) (0, 1) = fderiv ℝ Ψ (v (1, s)) (fderiv ℝ v (1, s) (0, 1)) :=
      hv0s.unique hv0s'
    have hfd : HasDerivAt (fun s' => f (v (1, s')))
        (((conePrimitive y₀ om (Ψ (v (1, s)))).comp (fderiv ℝ Ψ (v (1, s))) -
          conePrimitive y₀ om (v (1, s))) (fderiv ℝ v (1, s) (0, 1))) s := by
      simpa [Function.comp_def] using (hf_deriv (v (1, s)) (hv_ball 1 h1U s)).comp_hasDerivAt s hv1s
    refine hfd.congr_deriv ?_
    simp only [Q, lam, ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
      hv_bdry s, hderiv_eq]
  have hQ_cont : ContinuousOn (fun s => Q (1, s) - Q (0, s)) (Icc a b) := by
    have h0U : (0 : ℝ) ∈ U := hIcc_sub ⟨le_rfl, zero_le_one⟩
    have h1U : (1 : ℝ) ∈ U := hIcc_sub ⟨zero_le_one, le_rfl⟩
    have hQ1 : ContinuousOn (fun s => Q (1, s)) (Icc a b) :=
      ((hlam_cont.comp (hv_cont.comp (continuousOn_const.prod continuousOn_id)
        fun s _ => ⟨h1U, mem_univ s⟩) fun s _ => hsub (hv_ball 1 h1U s))).clm_apply
        ((ContinuousLinearMap.apply ℝ E ((0 : ℝ), (1 : ℝ))).continuous.comp_continuousOn
          (hv'_cont.comp (continuousOn_const.prod continuousOn_id) fun s _ => ⟨h1U, mem_univ s⟩))
    have hQ0 : ContinuousOn (fun s => Q (0, s)) (Icc a b) :=
      ((hlam_cont.comp (hv_cont.comp (continuousOn_const.prod continuousOn_id)
        fun s _ => ⟨h0U, mem_univ s⟩) fun s _ => hsub (hv_ball 0 h0U s))).clm_apply
        ((ContinuousLinearMap.apply ℝ E ((0 : ℝ), (1 : ℝ))).continuous.comp_continuousOn
          (hv'_cont.comp (continuousOn_const.prod continuousOn_id) fun s _ => ⟨h0U, mem_univ s⟩))
    exact hQ1.sub hQ0
  have hIntQ : IntervalIntegrable (fun s => ∫ τ in (0 : ℝ)..1, Qτ (τ, s)) volume a b := by
    have hfun : (fun s => ∫ τ in (0 : ℝ)..1, Qτ (τ, s)) = fun s => Q (1, s) - Q (0, s) :=
      funext hQ_ftc
    rw [hfun]
    exact hQ_cont.intervalIntegrable_of_Icc hab
  rw [intervalIntegral.integral_sub hIntPs hIntQ]
  have hFub : (∫ s in a..b, ∫ τ in (0 : ℝ)..1, Ps (τ, s)) =
      ∫ τ in (0 : ℝ)..1, ∫ s in a..b, Ps (τ, s) := by
    have hcont_rect : ContinuousOn (fun p : ℝ × ℝ => Ps (p.2, p.1)) (Icc a b ×ˢ Icc 0 1) :=
      hPs_cont.comp (continuousOn_snd.prod continuousOn_fst) fun p hp =>
        ⟨hIcc_sub hp.2, mem_univ p.1⟩
    have hint_rect : Integrable (fun p : ℝ × ℝ => Ps (p.2, p.1))
        ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc 0 1))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact (hcont_rect.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le zero_le_one]
    simp_rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le hab]
    exact MeasureTheory.integral_integral_swap hint_rect
  have hTerm1 : (∫ τ in (0 : ℝ)..1, ∫ s in a..b, Ps (τ, s)) =
      (∫ τ in (0 : ℝ)..1, P (τ, b)) - (∫ τ in (0 : ℝ)..1, P (τ, a)) := by
    have hinner : EqOn (fun τ => ∫ s in a..b, Ps (τ, s)) (fun τ => P (τ, b) - P (τ, a)) (uIcc 0 1) := by
      intro τ hτ
      rw [uIcc_of_le zero_le_one] at hτ
      have hd : ∀ s ∈ uIcc a b, HasDerivAt (fun s' => P (τ, s')) (Ps (τ, s)) s :=
        fun s _ => hPs_deriv τ (hIcc_sub hτ) s
      have hi : IntervalIntegrable (fun s => Ps (τ, s)) volume a b :=
        (hPs_cont.comp (continuousOn_const.prod continuousOn_id) fun s _ =>
          ⟨hIcc_sub hτ, mem_univ s⟩).intervalIntegrable_of_Icc hab
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
    rw [intervalIntegral.integral_congr hinner]
    have hP_cont : ∀ s : ℝ, ContinuousOn (fun τ => P (τ, s)) (Icc 0 1) := fun s =>
      ((hlam_cont.comp (hv_cont.comp (continuousOn_id.prod continuousOn_const)
        fun τ hτ => ⟨hIcc_sub hτ, mem_univ s⟩) fun τ hτ => hsub (hv_ball τ (hIcc_sub hτ) s))).clm_apply
        ((ContinuousLinearMap.apply ℝ E ((1 : ℝ), (0 : ℝ))).continuous.comp_continuousOn
          (hv'_cont.comp (continuousOn_id.prod continuousOn_const) fun τ hτ => ⟨hIcc_sub hτ, mem_univ s⟩))
    exact intervalIntegral.integral_sub
      ((hP_cont b).intervalIntegrable_of_Icc zero_le_one)
      ((hP_cont a).intervalIntegrable_of_Icc zero_le_one)
  have hTerm2 : (∫ s in a..b, ∫ τ in (0 : ℝ)..1, Qτ (τ, s)) = -(f (v (1, b)) - f (v (1, a))) := by
    have hcongr : EqOn (fun s => ∫ τ in (0 : ℝ)..1, Qτ (τ, s))
        (fun s => -(Q (0, s) - Q (1, s))) (uIcc a b) := fun s _ => by
      dsimp only; rw [hQ_ftc s]; ring
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_neg]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => hf_comp_deriv s)
      ((hQ_cont.neg.congr fun s _ => by ring).intervalIntegrable_of_Icc hab)
    rw [hftc]
  rw [hFub, hTerm1, hTerm2]
  dsimp [P, lam]
  ring

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyCylGapRigid
end
