import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyCylGapRigid.VertexFlow

/-!
# Symplecticity of the global vertex Hamiltonian flow

Proves that the global smooth flow `D.phi t : X → X` preserves the symplectic form `M.symp.omega`
for every `t : ℝ`, by showing `d/dt (φ_t^* ω) = 0` in local extended charts using `M.symp.closed`
and Schwarz's symmetry of mixed second derivatives. As a corollary, `mfderiv (D.phi t) x` is
injective and hence a linear isomorphism at every `(t, x) : ℝ × X`.
-/

noncomputable section

open scoped Classical Manifold Topology ContDiff
open Set Filter

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1200000

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyCylGapRigid

open ImplicitAtlas.Full ImplicitAtlas.Full.HF
open ImplicitAtlas.Impl.Full.MC.GradientFlowExistence
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.GlobalFlow

attribute [local instance 2000] t2_normed

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]

/-- Product rule for `HasDerivAt` into a product normed space. -/
theorem hasDerivAt_prod_mk {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] {f : ℝ → F₁} {g : ℝ → F₂} {f' : F₁} {g' : F₂} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s => (f s, g s)) (f', g') t := by
  have h := (hf.hasFDerivAt.prod hg.hasFDerivAt).hasDerivAt
  simpa using h

/-- Skew-symmetry of `chartSympForm`. -/
theorem chartSympForm_skew (M : GW.ClosedSymplectic E X) (p0 : X) (y u w : E) :
    chartSympForm M p0 y u w = -chartSympForm M p0 y w u := by
  rw [chartSympForm_apply, chartSympForm_apply]
  exact M.symp.skew _ _ _

/-- Helper: `fderiv` of `(y ↦ chartSympForm M p0 y b d)` equals `fderiv (chartSympForm M p0) z · b d`. -/
theorem fderiv_chartSympForm_eval (M : GW.ClosedSymplectic E X) (p0 : X)
    {z : E} (hz : z ∈ (extChartAt 𝓘(ℝ, E) p0).target) (a b d : E) :
    fderiv ℝ (fun y => chartSympForm M p0 y b d) z a =
      fderiv ℝ (chartSympForm M p0) z a b d := by
  letI := M.symp.manifold
  have hopen : IsOpen (extChartAt 𝓘(ℝ, E) p0).target := isOpen_extChartAt_target p0
  have hdiff : DifferentiableAt ℝ (chartSympForm M p0) z :=
    ((contDiffOn_chartSympForm M p0).contDiffAt (hopen.mem_nhds hz)).differentiableAt
      (by exact_mod_cast le_top)
  have h1 : HasFDerivAt (fun y => chartSympForm M p0 y b)
      ((chartSympForm M p0 z).comp 0 + (fderiv ℝ (chartSympForm M p0) z).flip b) z :=
    hdiff.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) (E := E) b z)
  have h2 : HasFDerivAt (fun y => chartSympForm M p0 y b d)
      ((chartSympForm M p0 z b).comp 0 +
        ((chartSympForm M p0 z).comp 0 + (fderiv ℝ (chartSympForm M p0) z).flip b).flip d) z :=
    h1.clm_apply (hasFDerivAt_const (𝕜 := ℝ) (E := E) d z)
  rw [h2.fderiv]
  simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]

/-- Closedness of `chartSympForm` expressed via `fderiv`. -/
theorem chartSympForm_closed (M : GW.ClosedSymplectic E X) (p0 : X)
    {z : E} (hz : z ∈ (extChartAt 𝓘(ℝ, E) p0).target) (u v w : E) :
    fderiv ℝ (chartSympForm M p0) z u v w +
    fderiv ℝ (chartSympForm M p0) z v w u +
    fderiv ℝ (chartSympForm M p0) z w u v = 0 := by
  letI := M.symp.manifold
  set c := extChartAt 𝓘(ℝ, E) p0
  have hopen : IsOpen c.target := isOpen_extChartAt_target p0
  have hterm : ∀ a b d : E,
      fderivWithin ℝ (fun y => AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega p0 y b d) c.target z a =
      fderiv ℝ (chartSympForm M p0) z a b d := by
    intro a b d
    rw [fderivWithin_of_isOpen hopen hz]
    have hev : (fun y => AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega p0 y b d) =ᶠ[𝓝 z]
        (fun y => chartSympForm M p0 y b d) :=
      Filter.eventuallyEq_of_mem (hopen.mem_nhds hz) fun y hy => by
        rw [chartSympForm_apply, chart_form_eq M p0 y hy]
    rw [hev.fderiv_eq]
    exact fderiv_chartSympForm_eval M p0 hz a b d
  have hcl := M.symp.closed p0 z hz u v w
  unfold AN.extDeriv at hcl
  rw [hterm u v w, hterm v w u, hterm w u v] at hcl
  exact hcl

/-- Derivative of `chartSympForm` inherits skew-symmetry in the last two arguments. -/
theorem fderiv_chartSympForm_skew (M : GW.ClosedSymplectic E X) (p0 : X)
    {z : E} (hz : z ∈ (extChartAt 𝓘(ℝ, E) p0).target) (a u w : E) :
    fderiv ℝ (chartSympForm M p0) z a u w = -fderiv ℝ (chartSympForm M p0) z a w u := by
  rw [← fderiv_chartSympForm_eval M p0 hz a u w, ← fderiv_chartSympForm_eval M p0 hz a w u]
  have hfun : (fun y => chartSympForm M p0 y u w) = fun y => -(chartSympForm M p0 y w u) :=
    funext fun y => chartSympForm_skew M p0 y u w
  rw [hfun, fderiv_neg]
  rfl

/-- Characteristic Hamiltonian identity in charts: `ω_c(z)(X_c(t, z), w) = d_z h_c(t, z)(w)`. -/
theorem chartSympForm_chartHamField (M : GW.ClosedSymplectic E X) (H : Hamiltonian M) (p0 : X)
    (t : ℝ) {z : E} (hz : z ∈ (extChartAt 𝓘(ℝ, E) p0).target) (w : E) :
    chartSympForm M p0 z (chartHamField M H p0 (t, z)) w =
      fderiv ℝ (fun y => chartHamVal M H p0 (t, y)) z w := by
  letI := M.symp.manifold
  have hopenP : IsOpen (univ ×ˢ (extChartAt 𝓘(ℝ, E) p0).target : Set (ℝ × E)) :=
    isOpen_univ.prod (isOpen_extChartAt_target p0)
  obtain ⟨L, hL⟩ := chartSympForm_invertible M p0 z hz
  have h1 : chartSympForm M p0 z (chartHamField M H p0 (t, z)) =
      (fderiv ℝ (chartHamVal M H p0) (t, z)).comp (ContinuousLinearMap.inr ℝ ℝ E) := by
    unfold chartHamField
    rw [← hL, ContinuousLinearMap.inverse_equiv]
    exact L.apply_symm_apply _
  have hgd : DifferentiableAt ℝ (chartHamVal M H p0) (t, z) :=
    ((contDiffOn_chartHamVal M H p0).contDiffAt
      (hopenP.mem_nhds ⟨mem_univ t, hz⟩)).differentiableAt (by exact_mod_cast le_top)
  have hinr : HasFDerivAt (fun y : E => (t, y)) (ContinuousLinearMap.inr ℝ ℝ E) z :=
    (hasFDerivAt_const t z).prod (hasFDerivAt_id z)
  have hcomp : fderiv ℝ (fun y => chartHamVal M H p0 (t, y)) z =
      (fderiv ℝ (chartHamVal M H p0) (t, z)).comp (ContinuousLinearMap.inr ℝ ℝ E) :=
    (hgd.hasFDerivAt.comp z hinr).fderiv
  rw [h1, hcomp]

/-- Cartan magic identity in a chart: Lie derivative of `ω_c` along `X_c(t, ·)` vanishes. -/
theorem lie_deriv_chartSympForm_eq_zero (M : GW.ClosedSymplectic E X) (H : Hamiltonian M) (p0 : X)
    (t : ℝ) {z : E} (hz : z ∈ (extChartAt 𝓘(ℝ, E) p0).target) (U W : E) :
    let Xc : E → E := fun y => chartHamField M H p0 (t, y)
    let DX : E →L[ℝ] E := fderiv ℝ Xc z
    fderiv ℝ (chartSympForm M p0) z (Xc z) U W +
    chartSympForm M p0 z (DX U) W +
    chartSympForm M p0 z U (DX W) = 0 := by
  letI := M.symp.manifold
  set c := extChartAt 𝓘(ℝ, E) p0
  have hopen : IsOpen c.target := isOpen_extChartAt_target p0
  have hopenP : IsOpen (univ ×ˢ c.target : Set (ℝ × E)) := isOpen_univ.prod hopen
  set Xc : E → E := fun y => chartHamField M H p0 (t, y)
  set hc : E → ℝ := fun y => chartHamVal M H p0 (t, y)
  have hω_cd : ContDiffAt ℝ ∞ (chartSympForm M p0) z :=
    (contDiffOn_chartSympForm M p0).contDiffAt (hopen.mem_nhds hz)
  have hXc_cd : ContDiffAt ℝ ∞ Xc z :=
    ((contDiffOn_chartHamField M H p0).contDiffAt (hopenP.mem_nhds ⟨mem_univ t, hz⟩)).comp z
      (contDiffAt_const.prod contDiffAt_id)
  have hhc_cd : ContDiffAt ℝ ∞ hc z :=
    ((contDiffOn_chartHamVal M H p0).contDiffAt (hopenP.mem_nhds ⟨mem_univ t, hz⟩)).comp z
      (contDiffAt_const.prod contDiffAt_id)
  have hdiff_id : ∀ V₁ V₂ : E,
      fderiv ℝ (chartSympForm M p0) z V₁ (Xc z) V₂ +
      chartSympForm M p0 z (fderiv ℝ Xc z V₁) V₂ =
      fderiv ℝ (fderiv ℝ hc) z V₁ V₂ := by
    intro V₁ V₂
    have hev : (fun y => chartSympForm M p0 y (Xc y) V₂) =ᶠ[𝓝 z]
        (fun y => fderiv ℝ hc y V₂) :=
      Filter.eventuallyEq_of_mem (hopen.mem_nhds hz) fun y hy =>
        chartSympForm_chartHamField M H p0 t hy V₂
    have hL1 := (hω_cd.differentiableAt (by exact_mod_cast le_top)).hasFDerivAt.clm_apply
      (hXc_cd.differentiableAt (by exact_mod_cast le_top)).hasFDerivAt
    have hL := hL1.clm_apply (hasFDerivAt_const (𝕜 := ℝ) (E := E) V₂ z)
    have hR1 : DifferentiableAt ℝ (fderiv ℝ hc) z :=
      (hhc_cd.fderiv_right (m := ∞) (by exact_mod_cast le_rfl)).differentiableAt
        (by exact_mod_cast le_top)
    have hR := hR1.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) (E := E) V₂ z)
    have heq := (hL.congr_of_eventuallyEq hev.symm).unique hR
    have hval := congrArg (fun L : E →L[ℝ] ℝ => L V₁) heq
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.zero_apply, map_zero, zero_add] at hval
    linarith
  have hsym : fderiv ℝ (fderiv ℝ hc) z U W = fderiv ℝ (fderiv ℝ hc) z W U :=
    (hhc_cd.isSymmSndFDerivAt (by simp [minSmoothness]; exact WithTop.coe_le_coe.mpr le_top)).eq U W
  have hcl := chartSympForm_closed M p0 hz (Xc z) U W
  have hsk1 := fderiv_chartSympForm_skew M p0 hz U W (Xc z)
  have hsk2 := chartSympForm_skew M p0 z U (fderiv ℝ Xc z W)
  have h1 := hdiff_id U W
  have h2 := hdiff_id W U
  linarith

omit [FiniteDimensional ℝ E] in
/-- At the chart basepoint `x`, `psi x (extChartAt 𝓘(ℝ, E) x x) v = v`. -/
theorem psi_self [IsManifold 𝓘(ℝ, E) ∞ X] (x : X) (v : TangentSpace 𝓘(ℝ, E) x) :
    psi x (extChartAt 𝓘(ℝ, E) x x) v = v := by
  have h := psi_coord x (extChartAt 𝓘(ℝ, E) x x) (mem_extChartAt_target x) v
  have h2 : (extChartAt 𝓘(ℝ, E) x).symm (extChartAt 𝓘(ℝ, E) x x) = x :=
    (extChartAt 𝓘(ℝ, E) x).left_inv (mem_extChartAt_source x)
  rw [h2, tangentCoordChange_self (mem_extChartAt_source x)] at h
  exact h

/-- Express the pullback of `M.symp.omega` by a smooth map `f` near `x` in local charts. -/
theorem omega_mfderiv_eq_chartSympForm {M : GW.ClosedSymplectic E X}
    {f : X → X} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f) (x p0 : X)
    (hmem : f x ∈ (extChartAt 𝓘(ℝ, E) p0).source) (u w : TangentSpace 𝓘(ℝ, E) x) :
    letI := M.symp.manifold
    let c0 := extChartAt 𝓘(ℝ, E) x
    let c1 := extChartAt 𝓘(ℝ, E) p0
    let F : E → E := fun y => c1 (f (c0.symm y))
    M.symp.omega (f x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x u) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x w) =
      chartSympForm M p0 (c1 (f x)) (fderiv ℝ F (c0 x) u) (fderiv ℝ F (c0 x) w) := by
  letI := M.symp.manifold
  set c0 := extChartAt 𝓘(ℝ, E) x
  set c1 := extChartAt 𝓘(ℝ, E) p0
  set F : E → E := fun y => c1 (f (c0.symm y))
  have hy1 : c1 (f x) ∈ c1.target := c1.map_source hmem
  have hsrc : f x ∈ (chartAt E p0).source := by rwa [← extChartAt_source 𝓘(ℝ, E)]
  have hvec : ∀ v : TangentSpace 𝓘(ℝ, E) x,
      psi p0 (c1 (f x)) (fderiv ℝ F (c0 x) v) = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x v := by
    intro v
    have hfd_c0s : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) c0.symm (c0 x) :=
      ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) x).contMDiffAt
        ((isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x))).mdifferentiableAt
        (by exact_mod_cast le_top)
    have hfd_f : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) f x :=
      hf.contMDiffAt.mdifferentiableAt (by exact_mod_cast le_top)
    have hfd_c1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) c1 (f x) :=
      (contMDiffAt_extChartAt' (I := 𝓘(ℝ, E)) (n := ∞) hsrc).mdifferentiableAt
        (by exact_mod_cast le_top)
    have hc0s_x : c0.symm (c0 x) = x := c0.left_inv (mem_extChartAt_source x)
    have hF_comp : fderiv ℝ F (c0 x) =
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c1 (f x)).comp
          ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x).comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c0.symm (c0 x))) := by
      have hcomp_eq : ∀ (y : X) (hy : y = x),
          MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) f y →
          MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) c1 (f y) →
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c1 (f y)).comp
            ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f y).comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c0.symm (c0 x))) =
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c1 (f x)).comp
            ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x).comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c0.symm (c0 x))) := by
        rintro _ rfl _ _; rfl
      have hfd_f' : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) f (c0.symm (c0 x)) := by
        rw [hc0s_x]; exact hfd_f
      have h1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (f ∘ c0.symm) (c0 x) := hfd_f'.comp (c0 x) hfd_c0s
      have hfd_c1' : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) c1 ((f ∘ c0.symm) (c0 x)) := by
        simp only [Function.comp_def, hc0s_x]; exact hfd_c1
      have h2 := mfderiv_comp (c0 x) hfd_c1' h1
      have h3 := mfderiv_comp (c0 x) hfd_f' hfd_c0s
      rw [← mfderiv_eq_fderiv]
      change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (c1 ∘ (f ∘ c0.symm)) (c0 x) = _
      rw [h2, h3]
      exact hcomp_eq (c0.symm (c0 x)) hc0s_x hfd_f' hfd_c1'
    rw [hF_comp]
    change psi p0 (c1 (f x)) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c1 (f x)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c0.symm (c0 x) v))) = _
    have hps : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c0.symm (c0 x) v = v := psi_self x v
    rw [hps, mfderiv_chart p0 (f x) hsrc]
    have hpc := psi_coord p0 (c1 (f x)) hy1 (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x v)
    have hinv : (extChartAt 𝓘(ℝ, E) p0).symm (c1 (f x)) = f x := c1.left_inv hmem
    rw [hinv] at hpc
    exact hpc
  dsimp only
  rw [chartSympForm_apply, c1.left_inv hmem, hvec u, hvec w]

namespace VertexFlowData

/-- The global Hamiltonian flow `D.phi t` preserves `M.symp.omega` for all `t : ℝ`. -/
theorem phi_symplectic {M : GW.ClosedSymplectic E X} {n : ℕ}
    {σ : AN.FloerHamiltonianSimplex M.symp n} {v : Fin (n + 1)}
    (D : VertexFlowData σ v) (t : ℝ) (x : X) (u w : TangentSpace 𝓘(ℝ, E) x) :
    M.symp.omega (D.phi t x)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (D.phi t) x u)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (D.phi t) x w) =
    M.symp.omega x u w := by
  letI := M.symp.manifold
  let g : ℝ → ℝ := fun s =>
    M.symp.omega (D.phi s x)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (D.phi s) x u)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (D.phi s) x w)
  suffices hderiv : ∀ t0 : ℝ, HasDerivAt g 0 t0 by
    have hconst := is_const_of_deriv_eq_zero (fun s => (hderiv s).differentiableAt)
      (fun s => (hderiv s).deriv) t 0
    have h0 : g 0 = M.symp.omega x u w := by
      have hphi0 : D.phi 0 = id := funext D.phi_zero
      change M.symp.omega (D.phi 0 x)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (D.phi 0) x u)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (D.phi 0) x w) = _
      rw [hphi0, id_eq, mfderiv_id]
      rfl
    exact hconst.trans h0
  intro t0
  set p0 := D.phi t0 x
  set c0 := extChartAt 𝓘(ℝ, E) x
  set c1 := extChartAt 𝓘(ℝ, E) p0
  set y0 := c0 x
  set z0 := c1 p0
  set ψ : ℝ × E → E := fun q => c1 (D.phi q.1 (c0.symm q.2))
  have hmem_t0 : D.phi t0 x ∈ c1.source := mem_extChartAt_source p0
  have hcont_phi : Continuous (fun q : ℝ × X => D.phi q.1 q.2) := D.phi_smooth.continuous
  have hopen_pre : IsOpen {q : ℝ × E | q.2 ∈ c0.target ∧ D.phi q.1 (c0.symm q.2) ∈ c1.source} := by
    have h1 : IsOpen (univ ×ˢ c0.target : Set (ℝ × E)) :=
      isOpen_univ.prod (isOpen_extChartAt_target (I := 𝓘(ℝ, E)) x)
    have h2 : ContinuousOn (fun q : ℝ × E => D.phi q.1 (c0.symm q.2)) (univ ×ˢ c0.target) :=
      hcont_phi.comp_continuousOn (continuousOn_fst.prod
        ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) x).continuousOn.comp continuousOn_snd
          fun _ hq => hq.2))
    convert h2.isOpen_inter_preimage h1 (isOpen_extChartAt_source (I := 𝓘(ℝ, E)) p0) using 1
    ext q; simp [c0, c1]
  have hmem0 : (t0, y0) ∈ {q : ℝ × E | q.2 ∈ c0.target ∧ D.phi q.1 (c0.symm q.2) ∈ c1.source} :=
    ⟨mem_extChartAt_target x, by simpa [y0, c0.left_inv (mem_extChartAt_source x)] using hmem_t0⟩
  have hnhds0 : {q : ℝ × E | q.2 ∈ c0.target ∧ D.phi q.1 (c0.symm q.2) ∈ c1.source} ∈ 𝓝 (t0, y0) :=
    hopen_pre.mem_nhds hmem0
  have hψ_cd : ContDiffAt ℝ ∞ ψ (t0, y0) := by
    have hc0s_at : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c0.symm y0 :=
      (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) x).contMDiffAt
        ((isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x))
    have harg : ContMDiffAt 𝓘(ℝ, ℝ × E) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞
        (fun q : ℝ × E => (q.1, c0.symm q.2)) (t0, y0) :=
      contDiffAt_fst.contMDiffAt.prod_mk (hc0s_at.comp (t0, y0) contDiffAt_snd.contMDiffAt)
    have h_inner : ContMDiffAt 𝓘(ℝ, ℝ × E) 𝓘(ℝ, E) ∞
        (fun q : ℝ × E => D.phi q.1 (c0.symm q.2)) (t0, y0) :=
      D.phi_smooth.contMDiffAt.comp (t0, y0) harg
    have hc1_at : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c1 (D.phi t0 (c0.symm y0)) := by
      have hsrc : D.phi t0 (c0.symm y0) ∈ (chartAt E p0).source := by
        rw [← extChartAt_source 𝓘(ℝ, E)]; exact hmem0.2
      exact contMDiffAt_extChartAt' (I := 𝓘(ℝ, E)) (n := ∞) hsrc
    exact contMDiffAt_iff_contDiffAt.mp (hc1_at.comp (t0, y0) h_inner)
  have hψ_eq_z0 : ψ (t0, y0) = z0 := by
    dsimp [ψ, y0, z0, p0]; rw [c0.left_inv (mem_extChartAt_source x)]
  have hψ_diff_nhds : {q : ℝ × E | DifferentiableAt ℝ ψ q} ∈ 𝓝 (t0, y0) := by
    have hev : ∀ᶠ q in 𝓝 (t0, y0), ContDiffAt ℝ 1 ψ q :=
      (hψ_cd.of_le (by exact_mod_cast le_top : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)
    exact hev.mono fun q hq => hq.differentiableAt le_rfl
  -- For `s` near `t0`, `g s = chartSympForm M p0 (ψ (s, y0)) (D_y ψ (s, y0) u) (D_y ψ (s, y0) w)`
  have hg_ev : g =ᶠ[𝓝 t0] fun s =>
      chartSympForm M p0 (ψ (s, y0))
        (fderiv ℝ ψ (s, y0) (0, u)) (fderiv ℝ ψ (s, y0) (0, w)) := by
    have ht_nhds : {s : ℝ | D.phi s x ∈ c1.source} ∈ 𝓝 t0 :=
      (D.phi_smooth.continuous.comp (continuous_id.prod_mk continuous_const)).isOpen_preimage
        c1.source (isOpen_extChartAt_source p0) |>.mem_nhds hmem_t0
    have ht_diff : {s : ℝ | DifferentiableAt ℝ ψ (s, y0)} ∈ 𝓝 t0 :=
      (continuous_id.prod_mk continuous_const).continuousAt.preimage_mem_nhds hψ_diff_nhds
    filter_upwards [ht_nhds, ht_diff] with s hs hsd
    have h1 := omega_mfderiv_eq_chartSympForm (M := M) (D.phi_slice_smooth s) x p0 hs u w
    have hinr : HasFDerivAt (fun y : E => (s, y)) (ContinuousLinearMap.inr ℝ ℝ E) y0 :=
      (hasFDerivAt_const s y0).prod (hasFDerivAt_id y0)
    have hcomp : fderiv ℝ (fun y : E => ψ (s, y)) y0 =
        (fderiv ℝ ψ (s, y0)).comp (ContinuousLinearMap.inr ℝ ℝ E) :=
      (hsd.hasFDerivAt.comp y0 hinr).fderiv
    have hψs : ψ (s, y0) = c1 (D.phi s x) := by
      dsimp [ψ, y0]; rw [c0.left_inv (mem_extChartAt_source x)]
    change M.symp.omega (D.phi s x) _ _ = _
    rw [h1, hψs]
    change chartSympForm M p0 (c1 (D.phi s x)) (fderiv ℝ (fun y => ψ (s, y)) y0 u)
        (fderiv ℝ (fun y => ψ (s, y)) y0 w) = _
    rw [hcomp]
    rfl
  -- Time derivative of `ψ` in the chart is `chartHamField`
  have hdt_ψ : (fun y : E => fderiv ℝ ψ (t0, y) (1, 0)) =ᶠ[𝓝 y0]
      (fun y : E => chartHamField M (vertexHamiltonian σ v) p0 (t0, ψ (t0, y))) := by
    have hy_nhds : {y : E | (t0, y) ∈ {q : ℝ × E | q.2 ∈ c0.target ∧ D.phi q.1 (c0.symm q.2) ∈ c1.source}} ∈ 𝓝 y0 :=
      (continuous_const.prod_mk continuous_id).continuousAt.preimage_mem_nhds hnhds0
    have hy_diff : {y : E | DifferentiableAt ℝ ψ (t0, y)} ∈ 𝓝 y0 :=
      (continuous_const.prod_mk continuous_id).continuousAt.preimage_mem_nhds hψ_diff_nhds
    filter_upwards [hy_nhds, hy_diff] with y hy hyd
    have hsrc : D.phi t0 (c0.symm y) ∈ (chartAt E p0).source := by
      rw [← extChartAt_source 𝓘(ℝ, E)]; exact hy.2
    have hd1 : HasDerivAt (fun s => ψ (s, y))
        (chartHamField M (vertexHamiltonian σ v) p0 (t0, ψ (t0, y))) t0 :=
      hasDerivAt_chart_floerSolution M (vertexHamiltonian σ v) p0
        (fun s => D.phi s (c0.symm y)) t0 (D.phi_solves (c0.symm y) t0) hsrc
    have hd2 : HasDerivAt (fun s => ψ (s, y)) (fderiv ℝ ψ (t0, y) (1, 0)) t0 := by
      have hinl : HasDerivAt (fun s : ℝ => (s, y)) ((1 : ℝ), (0 : E)) t0 :=
        hasDerivAt_prod_mk (hasDerivAt_id t0) (hasDerivAt_const t0 y)
      simpa [Function.comp_def] using hyd.hasFDerivAt.comp_hasDerivAt t0 hinl
    exact hd2.unique hd1
  -- Time derivative of `s ↦ ψ (s, y0)` at `t0`
  have hz_deriv : HasDerivAt (fun s => ψ (s, y0))
      (chartHamField M (vertexHamiltonian σ v) p0 (t0, z0)) t0 := by
    have h1 := hasDerivAt_chart_floerSolution M (vertexHamiltonian σ v) p0
      (fun s => D.phi s x) t0 (D.phi_solves x t0) (by rwa [← extChartAt_source 𝓘(ℝ, E)])
    have hfun : (fun s => ψ (s, y0)) = fun s => c1 (D.phi s x) :=
      funext fun s => by dsimp [ψ, y0]; rw [c0.left_inv (mem_extChartAt_source x)]
    rw [hfun]
    simpa [z0, p0] using h1
  -- Time derivative of `s ↦ fderiv ℝ ψ (s, y0) (0, V)` at `t0`
  have hvec_deriv : ∀ V : E,
      HasDerivAt (fun s => fderiv ℝ ψ (s, y0) (0, V))
        (fderiv ℝ (fun z => chartHamField M (vertexHamiltonian σ v) p0 (t0, z)) z0
          (fderiv ℝ ψ (t0, y0) (0, V))) t0 := by
    intro V
    have hfd_cd : ContDiffAt ℝ ∞ (fderiv ℝ ψ) (t0, y0) :=
      hψ_cd.fderiv_right (m := ∞) (by exact_mod_cast le_rfl)
    have hfd_diff : DifferentiableAt ℝ (fderiv ℝ ψ) (t0, y0) :=
      hfd_cd.differentiableAt (by exact_mod_cast le_top)
    have h1 : HasDerivAt (fun s => fderiv ℝ ψ (s, y0) (0, V))
        (fderiv ℝ (fderiv ℝ ψ) (t0, y0) (1, 0) (0, V)) t0 := by
      have hf1 := hfd_diff.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) (E := ℝ × E) ((0 : ℝ), V) (t0, y0))
      have hpath : HasDerivAt (fun s : ℝ => (s, y0)) ((1 : ℝ), (0 : E)) t0 :=
        hasDerivAt_prod_mk (hasDerivAt_id t0) (hasDerivAt_const t0 y0)
      have hc := (hf1.comp t0 hpath.hasFDerivAt).hasDerivAt
      simpa [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply] using hc
    have hsym : fderiv ℝ (fderiv ℝ ψ) (t0, y0) (1, 0) (0, V) =
        fderiv ℝ (fderiv ℝ ψ) (t0, y0) (0, V) (1, 0) :=
      (hψ_cd.isSymmSndFDerivAt (by simp [minSmoothness]; exact WithTop.coe_le_coe.mpr le_top)).eq
        (1, 0) (0, V)
    have h2 : fderiv ℝ (fderiv ℝ ψ) (t0, y0) (0, V) (1, 0) =
        fderiv ℝ (fun y => fderiv ℝ ψ (t0, y) (1, 0)) y0 V := by
      have hf1 := hfd_diff.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) (E := ℝ × E) ((1 : ℝ), (0 : E)) (t0, y0))
      have hinr : HasFDerivAt (fun y : E => (t0, y)) (ContinuousLinearMap.inr ℝ ℝ E) y0 :=
        (hasFDerivAt_const t0 y0).prod (hasFDerivAt_id y0)
      have hc := hf1.comp y0 hinr
      change _ = fderiv ℝ ((fun q => fderiv ℝ ψ q (1, 0)) ∘ fun y => (t0, y)) y0 V
      rw [hc.fderiv]
      simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
    have h3 : fderiv ℝ (fun y => fderiv ℝ ψ (t0, y) (1, 0)) y0 V =
        fderiv ℝ (fun y => chartHamField M (vertexHamiltonian σ v) p0 (t0, ψ (t0, y))) y0 V := by
      rw [hdt_ψ.fderiv_eq]
    have h4 : fderiv ℝ (fun y => chartHamField M (vertexHamiltonian σ v) p0 (t0, ψ (t0, y))) y0 V =
        fderiv ℝ (fun z => chartHamField M (vertexHamiltonian σ v) p0 (t0, z)) z0
          (fderiv ℝ ψ (t0, y0) (0, V)) := by
      have hXc_diff : DifferentiableAt ℝ (fun z => chartHamField M (vertexHamiltonian σ v) p0 (t0, z)) z0 :=
        (((contDiffOn_chartHamField M (vertexHamiltonian σ v) p0).contDiffAt
          ((isOpen_univ.prod (isOpen_extChartAt_target p0)).mem_nhds
            ⟨mem_univ t0, mem_extChartAt_target p0⟩)).comp z0
          (contDiffAt_const.prod contDiffAt_id)).differentiableAt (by exact_mod_cast le_top)
      have hψy_diff : HasFDerivAt (fun y => ψ (t0, y))
          ((fderiv ℝ ψ (t0, y0)).comp (ContinuousLinearMap.inr ℝ ℝ E)) y0 :=
        (hψ_cd.differentiableAt (by exact_mod_cast le_top)).hasFDerivAt.comp y0
          ((hasFDerivAt_const t0 y0).prod (hasFDerivAt_id y0))
      have hXc_at : HasFDerivAt (fun z => chartHamField M (vertexHamiltonian σ v) p0 (t0, z))
          (fderiv ℝ (fun z => chartHamField M (vertexHamiltonian σ v) p0 (t0, z)) z0) (ψ (t0, y0)) := by
        rw [hψ_eq_z0]; exact hXc_diff.hasFDerivAt
      change fderiv ℝ ((fun z => chartHamField M (vertexHamiltonian σ v) p0 (t0, z)) ∘
        fun y => ψ (t0, y)) y0 V = _
      rw [(hXc_at.comp y0 hψy_diff).fderiv]
      rfl
    rw [hsym, h2, h3, h4] at h1
    exact h1
  -- Differentiate the chart symplectic pairing at `t0` via a finite basis of `E`
  let bas := Module.finBasis ℝ E
  set U0 : E := fderiv ℝ ψ (t0, y0) (0, u)
  set W0 : E := fderiv ℝ ψ (t0, y0) (0, w)
  set DX : E →L[ℝ] E := fderiv ℝ (fun z => chartHamField M (vertexHamiltonian σ v) p0 (t0, z)) z0
  set X0 : E := chartHamField M (vertexHamiltonian σ v) p0 (t0, z0)
  have hterm_deriv : ∀ i j : Fin (Module.finrank ℝ E),
      HasDerivAt
        (fun s => (bas.equivFun (fderiv ℝ ψ (s, y0) (0, u)) i *
          bas.equivFun (fderiv ℝ ψ (s, y0) (0, w)) j) *
          chartSympForm M p0 (ψ (s, y0)) (bas i) (bas j))
        ((bas.equivFun (DX U0) i * bas.equivFun W0 j +
            bas.equivFun U0 i * bas.equivFun (DX W0) j) *
          chartSympForm M p0 z0 (bas i) (bas j) +
          (bas.equivFun U0 i * bas.equivFun W0 j) *
            fderiv ℝ (chartSympForm M p0) z0 X0 (bas i) (bas j)) t0 := by
    intro i j
    let ci : E →L[ℝ] ℝ := (bas.coord i).toContinuousLinearMap
    let cj : E →L[ℝ] ℝ := (bas.coord j).toContinuousLinearMap
    have hci : HasDerivAt (fun s => bas.equivFun (fderiv ℝ ψ (s, y0) (0, u)) i)
        (bas.equivFun (DX U0) i) t0 := by
      simpa [ci, Function.comp_def] using ci.hasFDerivAt.comp_hasDerivAt t0 (hvec_deriv u)
    have hcj : HasDerivAt (fun s => bas.equivFun (fderiv ℝ ψ (s, y0) (0, w)) j)
        (bas.equivFun (DX W0) j) t0 := by
      simpa [cj, Function.comp_def] using cj.hasFDerivAt.comp_hasDerivAt t0 (hvec_deriv w)
    have hBij_at : HasFDerivAt (fun z => chartSympForm M p0 z (bas i) (bas j))
        (fderiv ℝ (fun z => chartSympForm M p0 z (bas i) (bas j)) z0) (ψ (t0, y0)) := by
      rw [hψ_eq_z0]
      have hcd_ij : ContDiffAt ℝ ∞ (fun z => chartSympForm M p0 z (bas i) (bas j)) z0 := by
        have h1 : ContDiffAt ℝ ∞ (fun z => chartSympForm M p0 z (bas i)) z0 :=
          ((contDiffOn_chartSympForm M p0).contDiffAt
            ((isOpen_extChartAt_target p0).mem_nhds (mem_extChartAt_target p0))).clm_apply
            contDiffAt_const
        exact h1.clm_apply contDiffAt_const
      exact (hcd_ij.differentiableAt (by exact_mod_cast le_top)).hasFDerivAt
    have hBij : HasDerivAt (fun s => chartSympForm M p0 (ψ (s, y0)) (bas i) (bas j))
        (fderiv ℝ (chartSympForm M p0) z0 X0 (bas i) (bas j)) t0 := by
      have hc : HasDerivAt (fun s => chartSympForm M p0 (ψ (s, y0)) (bas i) (bas j))
          (fderiv ℝ (fun z => chartSympForm M p0 z (bas i) (bas j)) z0 X0) t0 := by
        simpa [Function.comp_def] using hBij_at.comp_hasDerivAt t0 hz_deriv
      rwa [fderiv_chartSympForm_eval M p0 (mem_extChartAt_target p0) X0 (bas i) (bas j)] at hc
    have hmul := (hci.mul hcj).mul hBij
    rw [hψ_eq_z0] at hmul
    exact hmul
  have hsum_deriv : HasDerivAt
      (fun s => ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        (bas.equivFun (fderiv ℝ ψ (s, y0) (0, u)) i *
          bas.equivFun (fderiv ℝ ψ (s, y0) (0, w)) j) *
          chartSympForm M p0 (ψ (s, y0)) (bas i) (bas j))
      (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        ((bas.equivFun (DX U0) i * bas.equivFun W0 j +
            bas.equivFun U0 i * bas.equivFun (DX W0) j) *
          chartSympForm M p0 z0 (bas i) (bas j) +
          (bas.equivFun U0 i * bas.equivFun W0 j) *
            fderiv ℝ (chartSympForm M p0) z0 X0 (bas i) (bas j))) t0 :=
    HasDerivAt.sum fun i _ => HasDerivAt.sum fun j _ => hterm_deriv i j
  have hbilin_expand : ∀ (B : E →L[ℝ] E →L[ℝ] ℝ) (a b : E),
      B a b = ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        (bas.equivFun a i * bas.equivFun b j) * B (bas i) (bas j) := by
    intro B a b
    conv_lhs => rw [← bas.sum_equivFun a]
    rw [map_sum, ContinuousLinearMap.coe_sum', Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
    conv_lhs => rw [← bas.sum_equivFun b]
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul]
    ring
  have hfun_eq : (fun s => chartSympForm M p0 (ψ (s, y0))
        (fderiv ℝ ψ (s, y0) (0, u)) (fderiv ℝ ψ (s, y0) (0, w))) =
      (fun s => ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        (bas.equivFun (fderiv ℝ ψ (s, y0) (0, u)) i *
          bas.equivFun (fderiv ℝ ψ (s, y0) (0, w)) j) *
          chartSympForm M p0 (ψ (s, y0)) (bas i) (bas j)) :=
    funext fun s => hbilin_expand (chartSympForm M p0 (ψ (s, y0))) _ _
  have hval_zero :
      (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        ((bas.equivFun (DX U0) i * bas.equivFun W0 j +
            bas.equivFun U0 i * bas.equivFun (DX W0) j) *
          chartSympForm M p0 z0 (bas i) (bas j) +
          (bas.equivFun U0 i * bas.equivFun W0 j) *
            fderiv ℝ (chartSympForm M p0) z0 X0 (bas i) (bas j))) = 0 := by
    have hsplit :
        (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
          ((bas.equivFun (DX U0) i * bas.equivFun W0 j +
              bas.equivFun U0 i * bas.equivFun (DX W0) j) *
            chartSympForm M p0 z0 (bas i) (bas j) +
            (bas.equivFun U0 i * bas.equivFun W0 j) *
              fderiv ℝ (chartSympForm M p0) z0 X0 (bas i) (bas j))) =
        chartSympForm M p0 z0 (DX U0) W0 + chartSympForm M p0 z0 U0 (DX W0) +
        fderiv ℝ (chartSympForm M p0) z0 X0 U0 W0 := by
      rw [hbilin_expand (chartSympForm M p0 z0) (DX U0) W0,
        hbilin_expand (chartSympForm M p0 z0) U0 (DX W0),
        hbilin_expand (fderiv ℝ (chartSympForm M p0) z0 X0) U0 W0]
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hsplit]
    have hlie := lie_deriv_chartSympForm_eq_zero M (vertexHamiltonian σ v) p0 t0
      (mem_extChartAt_target p0) U0 W0
    dsimp only at hlie
    linarith
  rw [← hfun_eq, hval_zero] at hsum_deriv
  exact hsum_deriv.congr_of_eventuallyEq hg_ev

/-- Consequently, `mfderiv (D.phi t) x` is injective at every `(t, x) : ℝ × X`. -/
theorem phi_mfderiv_injective {M : GW.ClosedSymplectic E X} {n : ℕ}
    {σ : AN.FloerHamiltonianSimplex M.symp n} {v : Fin (n + 1)}
    (D : VertexFlowData σ v) (t : ℝ) (x : X) :
    Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (D.phi t) x) := by
  refine (injective_iff_map_eq_zero _).mpr fun u hu => ?_
  apply M.symp.nondegenerate x u
  intro w
  rw [← D.phi_symplectic t x u w, hu, map_zero, LinearMap.zero_apply]

/-- And since `E` is finite-dimensional, `mfderiv (D.phi t) x` is bijective. -/
theorem phi_mfderiv_bijective {M : GW.ClosedSymplectic E X} {n : ℕ}
    {σ : AN.FloerHamiltonianSimplex M.symp n} {v : Fin (n + 1)}
    (D : VertexFlowData σ v) (t : ℝ) (x : X) :
    Function.Bijective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (D.phi t) x) := by
  haveI : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, E) x) := ‹FiniteDimensional ℝ E›
  exact ⟨D.phi_mfderiv_injective t x,
    LinearMap.injective_iff_surjective.mp (D.phi_mfderiv_injective t x)⟩

end VertexFlowData

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyCylGapRigid
end
