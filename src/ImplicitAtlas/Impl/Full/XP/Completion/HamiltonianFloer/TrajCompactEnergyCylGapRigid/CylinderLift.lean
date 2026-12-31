import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyCylGapRigid.OrbitTube

/-!
# Smoothness, orbit-frame lift, and energy identities for autonomous vertex Floer cylinders

Establishes:
1. Smoothness of `U (t, s) = u (t, s)` and `w (τ, s) = u (2π τ, s)` from `ContMDiffOn` on `ℂ \ {0}`.
2. Pointwise nonnegativity and vanishing criterion for `AN.floerEnergyDensity`.
3. Lifting an `N`-close autonomous Floer cylinder to a `C²` strip `f : ℝ × ℝ → Metric.ball y₀ r₁`
   with `f (0, s) = Ψ (f (1, s))`, proving:
   - `2π · dens(2π τ, s) = chartSympForm M x₀ (f (τ, s)) (∂_s f) (∂_τ f)`,
   - `(c₁ / (2π)²) · ‖∂_τ f‖² ≤ dens(2π τ, s)`.
-/

noncomputable section

open scoped Classical Manifold Topology ContDiff
open Set Filter

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1200000

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyCylGapRigid

open ImplicitAtlas.Full ImplicitAtlas.Full.HF
open ImplicitAtlas.Full.HF.TrajCompactSplit
open ImplicitAtlas.Full.HF.TrajCompactEnergyCylGapSplit
open ImplicitAtlas.Impl.Full.MC.GradientFlowExistence
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.GlobalFlow

attribute [local instance 2000] t2_normed

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]

omit [FiniteDimensional ℝ E] in
/-- Smoothness on `ℝ × ℝ` from `ContMDiffOn` on `ℂ \ {0}` via `z = exp (s + i t)`. -/
theorem contMDiff_cylinder_lift {M : GW.ClosedSymplectic E X} {u : AN.Cylinder → X}
    (hu : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (fun z : ℂ => u (AN.Cylinder.ofC z)) ({0}ᶜ)) :
    letI := M.symp.manifold
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ (fun q : ℝ × ℝ => u ((q.1 : AN.AngleCircle), q.2)) := by
  letI := M.symp.manifold
  let g : ℝ × ℝ → ℂ := fun q => Complex.exp ((q.2 : ℂ) + (q.1 : ℂ) * Complex.I)
  have hg_cd : ContDiff ℝ ∞ g := by
    have hre : ContDiff ℝ ∞ (fun q : ℝ × ℝ => (q.2 : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp contDiff_snd
    have him : ContDiff ℝ ∞ (fun q : ℝ × ℝ => (q.1 : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp contDiff_fst
    exact Complex.contDiff_exp.comp (hre.add (him.mul contDiff_const))
  have hcomp : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ (fun q : ℝ × ℝ => u (AN.Cylinder.ofC (g q))) :=
    hu.comp_contMDiff hg_cd.contMDiff fun q => Complex.exp_ne_zero _
  have hfun : (fun q : ℝ × ℝ => u (AN.Cylinder.ofC (g q))) =
      fun q : ℝ × ℝ => u ((q.1 : AN.AngleCircle), q.2) := by
    funext q
    have hcoord : AN.Cylinder.coord ((q.1 : AN.AngleCircle), q.2) = g q := AN.Cylinder.coord_mk q.1 q.2
    rw [← hcoord, AN.Cylinder.ofC_coord]
  rwa [← hfun]

/-- Pointwise Floer energy density identities for an autonomous vertex Floer cylinder. -/
theorem autonomous_density_identities {M : GW.ClosedSymplectic E X} {n : ℕ}
    {σ : AN.FloerHamiltonianSimplex M.symp n} {v : Fin (n + 1)}
    {u : AN.Cylinder → X} (hu : IsAutonomousVertexFloerCylinder σ v u) (t s : ℝ) :
    let U : ℝ × ℝ → X := fun q => u ((q.1 : AN.AngleCircle), q.2)
    let x := U (t, s)
    let J := (σ.almostComplex (AN.FloerSimplex.vertex v)).endo x
    let vs := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s' => U (t, s')) s (1 : ℝ)
    let vt := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t' => U (t', s)) t (1 : ℝ) -
      (1 / (2 * Real.pi)) • AN.hamiltonianField M.symp
        (fun y => σ.hamiltonian (AN.FloerSimplex.vertex v) y ((t / (2 * Real.pi) : ℝ) : AN.FloerTime)) x
    let dens := AN.floerEnergyDensity σ (fun _ => AN.FloerSimplex.vertex v) U t s
    J vs = vt ∧ dens = M.symp.omega x vs vt ∧ dens = M.symp.omega x vs (J vs) ∧
      dens = M.symp.omega x vt (J vt) ∧ 0 ≤ dens := by
  intro U x J vs vt dens
  have hJ : J vs = vt := by
    have h := hu.2 t s
    dsimp only [U, x, J, vs, vt] at h ⊢
    exact eq_sub_of_add_eq h
  have h1 : M.symp.omega x vt (J vt) = M.symp.omega x vs (J vs) := by
    rw [← hJ, (σ.almostComplex (AN.FloerSimplex.vertex v)).sq x vs, map_neg,
      M.symp.skew x (J vs) vs, neg_neg]
  have hd_vs : dens = M.symp.omega x vs (J vs) := by
    dsimp only [dens, AN.floerEnergyDensity]
    change (M.symp.omega x vs (J vs) + M.symp.omega x vt (J vt)) / 2 = M.symp.omega x vs (J vs)
    rw [h1]; ring
  have hd_vt : dens = M.symp.omega x vt (J vt) := hd_vs.trans h1.symm
  have hd_pair : dens = M.symp.omega x vs vt := by rw [hd_vs, hJ]
  have hnn : 0 ≤ dens := by
    rw [hd_vs]
    by_cases h0 : vs = 0
    · rw [h0, map_zero, LinearMap.zero_apply]
    · exact (σ.tame (AN.FloerSimplex.vertex v) x vs h0).le
  exact ⟨hJ, hd_pair, hd_vs, hd_vt, hnn⟩

omit [FiniteDimensional ℝ E] in
/-- Chain rule for `τ' ↦ D.phi τ' (c₀.symm (f (τ', s)))`: splits into the Hamiltonian field plus
the flow pushforward of `∂_τ f`. -/
theorem mfderiv_phi_comp_time {M : GW.ClosedSymplectic E X} {n : ℕ}
    {σ : AN.FloerHamiltonianSimplex M.symp n} {v : Fin (n + 1)}
    (D : VertexFlowData σ v) (x0 : X) {U : Set ℝ} (hU : IsOpen U)
    {f : ℝ × ℝ → E} (hf_cd : ContDiffOn ℝ 2 f (U ×ˢ univ))
    {τ s : ℝ} (hτ : τ ∈ U) (hy : f (τ, s) ∈ (extChartAt 𝓘(ℝ, E) x0).target) :
    letI := M.symp.manifold
    let c0 := extChartAt 𝓘(ℝ, E) x0
    let y := f (τ, s)
    let p := D.phi τ (c0.symm y)
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun τ' => D.phi τ' (c0.symm (f (τ', s)))) τ (1 : ℝ) =
      AN.hamiltonianField M.symp
        (fun z => σ.hamiltonian (AN.FloerSimplex.vertex v) z (τ : AN.FloerTime)) p +
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (D.phi τ) (c0.symm y) (psi x0 y (fderiv ℝ f (τ, s) (1, 0))) := by
  letI := M.symp.manifold
  set c0 := extChartAt 𝓘(ℝ, E) x0
  set y := f (τ, s)
  set p := D.phi τ (c0.symm y)
  set cp := extChartAt 𝓘(ℝ, E) p
  have hf_at : ContDiffAt ℝ 2 f (τ, s) :=
    hf_cd.contDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hτ, mem_univ s⟩)
  have hfτ_at : HasDerivAt (fun τ' => f (τ', s)) (fderiv ℝ f (τ, s) (1, 0)) τ := by
    simpa [Function.comp_def] using
      (hf_at.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt τ
        (hasDerivAt_prod_mk (hasDerivAt_id τ) (hasDerivAt_const τ s))
  have hc0s_cd : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c0.symm y :=
    (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) x0).contMDiffAt
      ((isOpen_extChartAt_target x0).mem_nhds hy)
  have hc0s_at : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) c0.symm y :=
    hc0s_cd.mdifferentiableAt (by exact_mod_cast le_top)
  have hcf_at : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun τ' => c0.symm (f (τ', s))) τ :=
    hc0s_at.comp τ hfτ_at.differentiableAt.mdifferentiableAt
  have hF_at : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (fun q : ℝ × X => D.phi q.1 q.2) (τ, c0.symm y) :=
    D.phi_smooth.contMDiffAt.mdifferentiableAt (by exact_mod_cast le_top)
  have hcp_at : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) cp p :=
    (contMDiffAt_extChartAt' (I := 𝓘(ℝ, E)) (n := ∞) (mem_chart_source E p)).mdifferentiableAt
      (by exact_mod_cast le_top)
  -- Helper: recover `mfderiv γ τ 1` from `deriv (cp ∘ γ) τ` via `psi p (cp p)`
  have hrecover : ∀ (γ : ℝ → X), γ τ = p → MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ τ →
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ τ (1 : ℝ) = psi p (cp p) (deriv (cp ∘ γ) τ) := by
    intro γ hγp hγ_md
    have hcomp := mfderiv_comp τ (hγp.symm ▸ hcp_at) hγ_md
    have hderiv_eq : deriv (cp ∘ γ) τ = mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (cp ∘ γ) τ (1 : ℝ) := by
      rw [mfderiv_eq_fderiv]
      change deriv (cp ∘ γ) τ = fderiv ℝ (cp ∘ γ) τ (1 : ℝ)
      exact fderiv_deriv.symm
    rw [hderiv_eq, hcomp]
    change _ = psi p (cp p) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) cp (γ τ) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ τ (1 : ℝ)))
    have hsub : ∀ (q : X) (hq : q = p) (V : TangentSpace 𝓘(ℝ, E) q),
        V = psi p (cp p) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) cp q V) := by
      rintro _ rfl V
      rw [mfderiv_chart p p (mem_chart_source E p)]
      have hpc := psi_coord p (cp p) (mem_extChartAt_target p) V
      rw [cp.left_inv (mem_extChartAt_source p)] at hpc
      exact hpc.symm
    exact hsub (γ τ) hγp (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ τ (1 : ℝ))
  -- Differentiate `Fc (τ', z) = cp (D.phi τ' (c0.symm z))` in Euclidean space
  let Fc : ℝ × E → E := fun q => cp (D.phi q.1 (c0.symm q.2))
  have hFc_cd : ContDiffAt ℝ ∞ Fc (τ, y) := by
    have h_in : ContMDiffAt 𝓘(ℝ, ℝ × E) 𝓘(ℝ, E) ∞ (fun q : ℝ × E => D.phi q.1 (c0.symm q.2)) (τ, y) :=
      D.phi_smooth.contMDiffAt.comp (τ, y)
        (contDiffAt_fst.contMDiffAt.prod_mk (hc0s_cd.comp (τ, y) contDiffAt_snd.contMDiffAt))
    have hcp_cd : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ cp p :=
      contMDiffAt_extChartAt' (I := 𝓘(ℝ, E)) (n := ∞) (mem_chart_source E p)
    exact contMDiffAt_iff_contDiffAt.mp (hcp_cd.comp (τ, y) h_in)
  have hFc_diff : HasFDerivAt Fc (fderiv ℝ Fc (τ, y)) (τ, y) :=
    (hFc_cd.differentiableAt (by exact_mod_cast le_top)).hasFDerivAt
  have hγ1_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun τ' => D.phi τ' (c0.symm (f (τ', s)))) τ :=
    hF_at.comp τ (mdifferentiableAt_id.prod_mk hcf_at)
  have hγ2_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun τ' => D.phi τ' (c0.symm y)) τ :=
    hF_at.comp τ (mdifferentiableAt_id.prod_mk mdifferentiableAt_const)
  have hd1 : deriv (cp ∘ fun τ' => D.phi τ' (c0.symm (f (τ', s)))) τ =
      fderiv ℝ Fc (τ, y) (1, fderiv ℝ f (τ, s) (1, 0)) := by
    have h := hFc_diff.comp_hasDerivAt τ (hasDerivAt_prod_mk (hasDerivAt_id τ) hfτ_at)
    exact h.deriv
  have hd2 : deriv (cp ∘ fun τ' => D.phi τ' (c0.symm y)) τ =
      fderiv ℝ Fc (τ, y) (1, 0) := by
    have h := hFc_diff.comp_hasDerivAt τ (hasDerivAt_prod_mk (hasDerivAt_id τ) (hasDerivAt_const τ y))
    exact h.deriv
  have hd3 : fderiv ℝ (fun z => cp (D.phi τ (c0.symm z))) y (fderiv ℝ f (τ, s) (1, 0)) =
      fderiv ℝ Fc (τ, y) (0, fderiv ℝ f (τ, s) (1, 0)) := by
    have hinr : HasFDerivAt (fun z : E => (τ, z)) (ContinuousLinearMap.inr ℝ ℝ E) y :=
      (hasFDerivAt_const τ y).prod (hasFDerivAt_id y)
    change fderiv ℝ (Fc ∘ fun z => (τ, z)) y (fderiv ℝ f (τ, s) (1, 0)) = _
    rw [(hFc_diff.comp y hinr).fderiv]
    rfl
  change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun τ' => D.phi τ' (c0.symm (f (τ', s)))) τ (1 : ℝ) = _
  rw [hrecover (fun τ' => D.phi τ' (c0.symm (f (τ', s)))) rfl hγ1_md, hd1]
  have hsplit : ((1 : ℝ), fderiv ℝ f (τ, s) (1, 0)) = ((1 : ℝ), (0 : E)) + ((0 : ℝ), fderiv ℝ f (τ, s) (1, 0)) := by
    apply Prod.ext <;> simp
  rw [hsplit, map_add, map_add, ← hd2, ← hd3]
  congr 1
  · rw [← hrecover (fun τ' => D.phi τ' (c0.symm y)) rfl hγ2_md]
    exact (D.phi_solves (c0.symm y) τ).2
  · exact psi_fderiv_chart_comp (M := M) (D.phi_slice_smooth τ) x0 p hy (mem_extChartAt_source p)
      (fderiv ℝ f (τ, s) (1, 0))

omit [FiniteDimensional ℝ E] in
private lemma omega_congr_pt {M : GW.ClosedSymplectic E X} {p q : X} (h : p = q)
    (v w : E) : M.symp.omega p v w = M.symp.omega q v w := by
  subst h; rfl

omit [FiniteDimensional ℝ E] in
private lemma omega_J_congr_pt {M : GW.ClosedSymplectic E X} {n : ℕ}
    {σ : AN.FloerHamiltonianSimplex M.symp n} {v : Fin (n + 1)}
    {p q : X} (h : p = q) (V : E) :
    let J := σ.almostComplex (AN.FloerSimplex.vertex v)
    M.symp.omega p V (J.endo p V) = M.symp.omega q V (J.endo q V) := by
  subst h; rfl

/-- Pullback of an `N`-close autonomous Floer cylinder into `OrbitTubeData` with exact symplectic
energy density identity and quadratic coercivity lower bound. -/
theorem cylinder_lift_properties {M : GW.ClosedSymplectic E X} {n : ℕ}
    {σ : AN.FloerHamiltonianSimplex M.symp n} {v : Fin (n + 1)}
    (D : VertexFlowData σ v) (γ0 : UncappedOrbit σ v)
    (T : OrbitTubeData D (γ0.loop 0))
    {u : AN.Cylinder → X} (hu : IsAutonomousVertexFloerCylinder σ v u)
    (hclose : ∀ (t : AN.AngleCircle) (s : ℝ), (u (t, s), γ0.angleLoop t) ∈ T.N) :
    let x0 := γ0.loop 0
    let c0 := extChartAt 𝓘(ℝ, E) x0
    let U : ℝ × ℝ → X := fun q => u ((q.1 : AN.AngleCircle), q.2)
    ∃ f : ℝ × ℝ → E,
      ContDiffOn ℝ 2 f (T.U ×ˢ univ) ∧
      (∀ τ ∈ T.U, ∀ s : ℝ, f (τ, s) ∈ Metric.ball (c0 x0) T.r1) ∧
      (∀ s : ℝ, f (0, s) = c0 (D.phi 1 (c0.symm (f (1, s))))) ∧
      (∀ τ ∈ T.U, ∀ s : ℝ,
        2 * Real.pi * AN.floerEnergyDensity σ (fun _ => AN.FloerSimplex.vertex v) U
          (2 * Real.pi * τ) s =
        chartSympForm M x0 (f (τ, s)) (fderiv ℝ f (τ, s) (0, 1)) (fderiv ℝ f (τ, s) (1, 0))) ∧
      (∀ τ ∈ Icc (0 : ℝ) 1, ∀ s : ℝ,
        T.c1 / (2 * Real.pi) ^ 2 * ‖fderiv ℝ f (τ, s) (1, 0)‖ ^ 2 ≤
          AN.floerEnergyDensity σ (fun _ => AN.FloerSimplex.vertex v) U (2 * Real.pi * τ) s) := by
  letI := M.symp.manifold
  let x0 := γ0.loop 0
  let c0 := extChartAt 𝓘(ℝ, E) x0
  let y0 := c0 x0
  let U : ℝ × ℝ → X := fun q => u ((q.1 : AN.AngleCircle), q.2)
  let w : ℝ × ℝ → X := fun q => U (2 * Real.pi * q.1, q.2)
  have hU_cd : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ U := contMDiff_cylinder_lift (M := M) hu.1
  have hw_cd : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ w :=
    hU_cd.comp ((contDiff_const.mul contDiff_fst).prod contDiff_snd).contMDiff
  have hw_close : ∀ τ ∈ T.U, ∀ s : ℝ, (w (τ, s), D.phi τ x0) ∈ T.N := fun τ _ s => by
    rw [← D.uncappedOrbit_angleLoop_eq_phi γ0 τ]
    exact hclose ((2 * Real.pi * τ : ℝ) : AN.AngleCircle) s
  obtain ⟨f, hf_cd, hf_ball, hf_eq⟩ := T.lift w hw_cd hw_close
  have hball_tgt : Metric.ball y0 T.r1 ⊆ c0.target :=
    (Metric.ball_subset_ball T.hr1_lt.le).trans T.hball0
  have hbdry : ∀ s : ℝ, f (0, s) = c0 (D.phi 1 (c0.symm (f (1, s)))) := by
    intro s
    have h0U : (0 : ℝ) ∈ T.U := T.hIcc_sub ⟨le_rfl, zero_le_one⟩
    have h1U : (1 : ℝ) ∈ T.U := T.hIcc_sub ⟨zero_le_one, le_rfl⟩
    have hw01 : w (1, s) = w (0, s) := by
      dsimp only [w, U]
      rw [mul_one, mul_zero, AddCircle.coe_period (2 * Real.pi), QuotientAddGroup.mk_zero]
    have h1 : D.phi 1 (c0.symm (f (1, s))) = c0.symm (f (0, s)) := by
      rw [hf_eq 1 h1U s, hw01, ← hf_eq 0 h0U s, D.phi_zero]
    rw [h1, c0.right_inv (hball_tgt (hf_ball 0 h0U s))]
  -- Compute spatial and time derivatives of `U` in terms of `f`
  have hderivs : ∀ τ ∈ T.U, ∀ s : ℝ,
      let y := f (τ, s)
      let vs := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s' => U (2 * Real.pi * τ, s')) s (1 : ℝ)
      let vt := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t' => U (t', s)) (2 * Real.pi * τ) (1 : ℝ) -
        (1 / (2 * Real.pi)) • AN.hamiltonianField M.symp
          (fun z => σ.hamiltonian (AN.FloerSimplex.vertex v) z
            ((2 * Real.pi * τ / (2 * Real.pi) : ℝ) : AN.FloerTime)) (U (2 * Real.pi * τ, s))
      vs = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (D.phi τ) (c0.symm y) (psi x0 y (fderiv ℝ f (τ, s) (0, 1))) ∧
      vt = (1 / (2 * Real.pi)) •
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (D.phi τ) (c0.symm y) (psi x0 y (fderiv ℝ f (τ, s) (1, 0))) := by
    intro τ hτ s
    set y := f (τ, s)
    have hy : y ∈ c0.target := hball_tgt (hf_ball τ hτ s)
    have hf_at : ContDiffAt ℝ 2 f (τ, s) :=
      hf_cd.contDiffAt ((T.hU_open.prod isOpen_univ).mem_nhds ⟨hτ, mem_univ s⟩)
    have hc0s_at : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) c0.symm y :=
      ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) x0).contMDiffAt
        ((isOpen_extChartAt_target x0).mem_nhds hy)).mdifferentiableAt (by exact_mod_cast le_top)
    constructor
    · have hfs : HasDerivAt (fun s' => f (τ, s')) (fderiv ℝ f (τ, s) (0, 1)) s := by
        simpa [Function.comp_def] using
          (hf_at.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s
            (hasDerivAt_prod_mk (hasDerivAt_const s τ) (hasDerivAt_id s))
      have heq_s : (fun s' => U (2 * Real.pi * τ, s')) = fun s' => D.phi τ (c0.symm (f (τ, s'))) :=
        funext fun s' => (hf_eq τ hτ s').symm
      rw [heq_s]
      have h1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (D.phi τ) (c0.symm y) :=
        (D.phi_slice_smooth τ).contMDiffAt.mdifferentiableAt (by exact_mod_cast le_top)
      have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s' => c0.symm (f (τ, s'))) s :=
        hc0s_at.comp s hfs.differentiableAt.mdifferentiableAt
      change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (D.phi τ ∘ fun s' => c0.symm (f (τ, s'))) s (1 : ℝ) = _
      rw [mfderiv_comp s h1 h2]
      change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (D.phi τ) (c0.symm y)
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s' => c0.symm (f (τ, s'))) s (1 : ℝ)) = _
      congr 1
      change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (c0.symm ∘ fun s' => f (τ, s')) s (1 : ℝ) = _
      rw [mfderiv_comp s hc0s_at hfs.differentiableAt.mdifferentiableAt]
      change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c0.symm y
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s' => f (τ, s')) s (1 : ℝ)) = _
      rw [mfderiv_eq_fderiv, hfs.hasFDerivAt.fderiv]
      change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c0.symm y ((1 : ℝ) • fderiv ℝ f (τ, s) (0, 1)) = _
      rw [one_smul]; rfl
    · have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      have hev_τ : (fun τ' => D.phi τ' (c0.symm (f (τ', s)))) =ᶠ[𝓝 τ] fun τ' => w (τ', s) :=
        Filter.eventuallyEq_of_mem (T.hU_open.mem_nhds hτ) fun τ' hτ' => hf_eq τ' hτ' s
      have hw_τ : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun τ' => w (τ', s)) τ (1 : ℝ) =
          (2 * Real.pi) • mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t' => U (t', s)) (2 * Real.pi * τ) (1 : ℝ) := by
        have hUt : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t' => U (t', s)) (2 * Real.pi * τ) :=
          (hU_cd.comp (contDiff_id.prod contDiff_const).contMDiff).contMDiffAt.mdifferentiableAt
            (by exact_mod_cast le_top)
        have hmul : HasDerivAt (fun τ' : ℝ => 2 * Real.pi * τ') (2 * Real.pi) τ := by
          simpa using (hasDerivAt_id τ).const_mul (2 * Real.pi)
        change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ((fun t' => U (t', s)) ∘ fun τ' => 2 * Real.pi * τ') τ (1 : ℝ) = _
        rw [mfderiv_comp τ hUt hmul.differentiableAt.mdifferentiableAt]
        change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t' => U (t', s)) (2 * Real.pi * τ)
            (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun τ' => 2 * Real.pi * τ') τ (1 : ℝ)) = _
        rw [mfderiv_eq_fderiv, hmul.hasFDerivAt.fderiv]
        change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t' => U (t', s)) (2 * Real.pi * τ) ((1 : ℝ) • (2 * Real.pi)) = _
        rw [one_smul]
        simpa using map_smul
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t' => U (t', s)) (2 * Real.pi * τ)) (2 * Real.pi) (1 : ℝ)
      have hLHS : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun τ' => w (τ', s)) τ (1 : ℝ) =
          AN.hamiltonianField M.symp
            (fun z => σ.hamiltonian (AN.FloerSimplex.vertex v) z (τ : AN.FloerTime))
            (D.phi τ (c0.symm y)) +
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (D.phi τ) (c0.symm y) (psi x0 y (fderiv ℝ f (τ, s) (1, 0))) := by
        rw [← Filter.EventuallyEq.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, E)) hev_τ]
        exact mfderiv_phi_comp_time D x0 T.hU_open hf_cd hτ hy
      rw [hw_τ] at hLHS
      have htime : (2 * Real.pi * τ / (2 * Real.pi) : ℝ) = τ := by field_simp
      have hpt : U (2 * Real.pi * τ, s) = D.phi τ (c0.symm y) := (hf_eq τ hτ s).symm
      rw [htime, hpt]
      have hsub := congrArg (fun Z : TangentSpace 𝓘(ℝ, E) (D.phi τ (c0.symm y)) =>
        (1 / (2 * Real.pi)) • (Z - AN.hamiltonianField M.symp
          (fun z => σ.hamiltonian (AN.FloerSimplex.vertex v) z (τ : AN.FloerTime))
          (D.phi τ (c0.symm y)))) hLHS
      dsimp only at hsub
      rw [smul_sub, smul_smul, one_div_mul_cancel h2pi_ne, one_smul, add_sub_cancel_left] at hsub
      exact hsub
  refine ⟨f, hf_cd, hf_ball, hbdry, ?_, ?_⟩
  · intro τ hτ s
    obtain ⟨_, hd_pair, _, _, _⟩ := autonomous_density_identities hu (2 * Real.pi * τ) s
    obtain ⟨hvs, hvt⟩ := hderivs τ hτ s
    have hpt : U (2 * Real.pi * τ, s) = D.phi τ (c0.symm (f (τ, s))) := (hf_eq τ hτ s).symm
    have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    rw [hd_pair, hvs, hvt, map_smul, smul_eq_mul, ← mul_assoc, mul_one_div_cancel h2pi_ne, one_mul]
    rw [omega_congr_pt hpt]
    have hsymp := D.phi_symplectic τ (c0.symm (f (τ, s)))
      (psi x0 (f (τ, s)) (fderiv ℝ f (τ, s) (0, 1)))
      (psi x0 (f (τ, s)) (fderiv ℝ f (τ, s) (1, 0)))
    rw [chartSympForm_apply]
    exact hsymp
  · intro τ hτ s
    have hτU : τ ∈ T.U := T.hIcc_sub hτ
    obtain ⟨_, _, _, hd_vt, _⟩ := autonomous_density_identities hu (2 * Real.pi * τ) s
    obtain ⟨_, hvt⟩ := hderivs τ hτU s
    have hpt : U (2 * Real.pi * τ, s) = D.phi τ (c0.symm (f (τ, s))) := (hf_eq τ hτU s).symm
    rw [hd_vt, hvt]
    have hco := T.hcoercive τ hτ (f (τ, s)) (Metric.ball_subset_closedBall (hf_ball τ hτU s))
      (fderiv ℝ f (τ, s) (1, 0))
    have hscale :
        M.symp.omega (U (2 * Real.pi * τ, s))
          ((1 / (2 * Real.pi)) • mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (D.phi τ) (c0.symm (f (τ, s)))
            (psi x0 (f (τ, s)) (fderiv ℝ f (τ, s) (1, 0))))
          ((σ.almostComplex (AN.FloerSimplex.vertex v)).endo (U (2 * Real.pi * τ, s))
            ((1 / (2 * Real.pi)) • mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (D.phi τ) (c0.symm (f (τ, s)))
              (psi x0 (f (τ, s)) (fderiv ℝ f (τ, s) (1, 0))))) =
        (1 / (2 * Real.pi)) ^ 2 *
          M.symp.omega (D.phi τ (c0.symm (f (τ, s))))
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (D.phi τ) (c0.symm (f (τ, s)))
              (psi x0 (f (τ, s)) (fderiv ℝ f (τ, s) (1, 0))))
            ((σ.almostComplex (AN.FloerSimplex.vertex v)).endo (D.phi τ (c0.symm (f (τ, s))))
              (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (D.phi τ) (c0.symm (f (τ, s)))
                (psi x0 (f (τ, s)) (fderiv ℝ f (τ, s) (1, 0))))) := by
      rw [omega_J_congr_pt (σ := σ) (v := v) hpt]
      simp only [map_smul, LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul]
      ring
    rw [hscale]
    have hpos : 0 ≤ (1 / (2 * Real.pi)) ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hco hpos
    calc T.c1 / (2 * Real.pi) ^ 2 * ‖fderiv ℝ f (τ, s) (1, 0)‖ ^ 2
        = (1 / (2 * Real.pi)) ^ 2 * (T.c1 * ‖fderiv ℝ f (τ, s) (1, 0)‖ ^ 2) := by ring
      _ ≤ _ := hmul

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyCylGapRigid
end
