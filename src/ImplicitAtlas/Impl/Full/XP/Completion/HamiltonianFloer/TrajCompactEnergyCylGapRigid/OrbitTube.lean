import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyCylGapRigid.OrbitCoercivity

/-!
# Local IFT tubular neighborhood and smooth orbit-frame pullback

For a fixed point `x₀` of the vertex time-one flow `D.phi 1`, uses the inverse function theorem
on `(τ, y) ↦ (τ, D.phi τ (c₀.symm y))` and compactness of `[0, 1]` to construct an open
neighborhood `N` of `Set.diagonal X` and an open neighborhood `U` of `[0, 1]` such that every
smooth map `w : ℝ × ℝ → X` staying `N`-close to `D.phi τ x₀` lifts uniquely to a `C²` map
`f : ℝ × ℝ → Metric.ball y₀ r₁` satisfying `D.phi τ (c₀.symm (f (τ, s))) = w (τ, s)`.
-/

noncomputable section

open scoped Classical Manifold Topology ContDiff
open Set Filter

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1500000

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyCylGapRigid

open ImplicitAtlas.Full ImplicitAtlas.Full.HF
open ImplicitAtlas.Impl.Full.MC.GradientFlowExistence
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.GlobalFlow

attribute [local instance 2000] t2_normed

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]

/-- Local IFT data at a single time `τ₀ : ℝ` along `D.phi · x₀`. -/
structure LocalFlowPatch {M : GW.ClosedSymplectic E X} {n : ℕ}
    {σ : AN.FloerHamiltonianSimplex M.symp n} {v : Fin (n + 1)}
    (D : VertexFlowData σ v) (x0 : X) (τ0 : ℝ) where
  p : X
  e : PartialHomeomorph (ℝ × E) (ℝ × E)
  δ : ℝ
  ρ : ℝ
  hδ : 0 < δ
  hρ : 0 < ρ
  hsrc : Ioo (τ0 - δ) (τ0 + δ) ×ˢ Metric.ball (extChartAt 𝓘(ℝ, E) x0 x0) ρ ⊆ e.source
  hdom : ∀ q ∈ e.source, q.2 ∈ (extChartAt 𝓘(ℝ, E) x0).target ∧
    D.phi q.1 ((extChartAt 𝓘(ℝ, E) x0).symm q.2) ∈ (extChartAt 𝓘(ℝ, E) p).source
  heq : ∀ q ∈ e.source, e q = (q.1, extChartAt 𝓘(ℝ, E) p (D.phi q.1 ((extChartAt 𝓘(ℝ, E) x0).symm q.2)))
  hsymm_cd : ContDiffOn ℝ 2 e.symm e.target

/-- Build a `LocalFlowPatch` at any `τ₀ : ℝ` via the inverse function theorem. -/
theorem exists_localFlowPatch {M : GW.ClosedSymplectic E X} {n : ℕ}
    {σ : AN.FloerHamiltonianSimplex M.symp n} {v : Fin (n + 1)}
    (D : VertexFlowData σ v) (x0 : X) (τ0 : ℝ) :
    Nonempty (LocalFlowPatch D x0 τ0) := by
  letI := M.symp.manifold
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  set c0 := extChartAt 𝓘(ℝ, E) x0
  set y0 := c0 x0
  set p := D.phi τ0 x0
  set cp := extChartAt 𝓘(ℝ, E) p
  set G : ℝ × E → ℝ × E := fun q => (q.1, cp (D.phi q.1 (c0.symm q.2)))
  have hmem0 : D.phi τ0 (c0.symm y0) ∈ cp.source := by
    rw [c0.left_inv (mem_extChartAt_source x0)]
    exact mem_extChartAt_source p
  have hopen_dom : IsOpen {q : ℝ × E | q.2 ∈ c0.target ∧ D.phi q.1 (c0.symm q.2) ∈ cp.source} := by
    have h1 : IsOpen (univ ×ˢ c0.target : Set (ℝ × E)) :=
      isOpen_univ.prod (isOpen_extChartAt_target (I := 𝓘(ℝ, E)) x0)
    have h2 : ContinuousOn (fun q : ℝ × E => D.phi q.1 (c0.symm q.2)) (univ ×ˢ c0.target) :=
      D.phi_smooth.continuous.comp_continuousOn
        (continuousOn_fst.prod ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) x0).continuousOn.comp
          continuousOn_snd fun _ hq => hq.2))
    convert h2.isOpen_inter_preimage h1 (isOpen_extChartAt_source (I := 𝓘(ℝ, E)) p) using 1
    ext q; simp [c0, cp]
  have hG_cd : ContDiffAt ℝ ∞ G (τ0, y0) := by
    have hc0s_at : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c0.symm y0 :=
      (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) x0).contMDiffAt
        ((isOpen_extChartAt_target x0).mem_nhds (mem_extChartAt_target x0))
    have h_inner : ContMDiffAt 𝓘(ℝ, ℝ × E) 𝓘(ℝ, E) ∞
        (fun q : ℝ × E => D.phi q.1 (c0.symm q.2)) (τ0, y0) :=
      D.phi_smooth.contMDiffAt.comp (τ0, y0)
        (contDiffAt_fst.contMDiffAt.prod_mk (hc0s_at.comp (τ0, y0) contDiffAt_snd.contMDiffAt))
    have hcp_at : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ cp (D.phi τ0 (c0.symm y0)) :=
      contMDiffAt_extChartAt' (I := 𝓘(ℝ, E)) (n := ∞) (by rwa [← extChartAt_source 𝓘(ℝ, E)])
    exact contDiffAt_fst.prod (contMDiffAt_iff_contDiffAt.mp (hcp_at.comp (τ0, y0) h_inner))
  set DG := fderiv ℝ G (τ0, y0)
  set v0 : E := (DG (1, 0)).2
  set A : E →L[ℝ] E := (ContinuousLinearMap.snd ℝ ℝ E).comp (DG.comp (ContinuousLinearMap.inr ℝ ℝ E))
  have hA_eq : ∀ ξ : E, A ξ = fderiv ℝ (fun y => cp (D.phi τ0 (c0.symm y))) y0 ξ := by
    intro ξ
    have hG_diff : DifferentiableAt ℝ G (τ0, y0) := hG_cd.differentiableAt (by exact_mod_cast le_top)
    have hinr : HasFDerivAt (fun y : E => (τ0, y)) (ContinuousLinearMap.inr ℝ ℝ E) y0 :=
      (hasFDerivAt_const τ0 y0).prod (hasFDerivAt_id y0)
    have hc := (ContinuousLinearMap.snd ℝ ℝ E).hasFDerivAt.comp (τ0, y0) hG_diff.hasFDerivAt
    change A ξ = fderiv ℝ ((ContinuousLinearMap.snd ℝ ℝ E ∘ G) ∘ fun y => (τ0, y)) y0 ξ
    rw [(hc.comp y0 hinr).fderiv]; rfl
  have hA_inj : Function.Injective A := by
    refine (injective_iff_map_eq_zero _).mpr fun ξ hξ => ?_
    have h1 := psi_fderiv_chart_comp (M := M) (D.phi_slice_smooth τ0) x0 p
      (mem_extChartAt_target x0) hmem0 ξ
    change psi p (cp (D.phi τ0 (c0.symm y0)))
        (fderiv ℝ (fun y => cp (D.phi τ0 (c0.symm y))) y0 ξ) = _ at h1
    rw [← hA_eq ξ, hξ, map_zero] at h1
    have h2 : psi x0 y0 ξ = 0 := D.phi_mfderiv_injective τ0 (c0.symm y0)
      (h1.symm.trans (map_zero _).symm)
    exact psi_injective x0 y0 (mem_extChartAt_target x0) (h2.trans (map_zero _).symm)
  have hA_bij : Function.Bijective A := ⟨hA_inj, LinearMap.injective_iff_surjective.mp hA_inj⟩
  let Ae : E ≃L[ℝ] E := (LinearEquiv.ofBijective A.toLinearMap hA_bij).toContinuousLinearEquiv
  let Ge : (ℝ × E) ≃L[ℝ] (ℝ × E) :=
    { toFun := fun q => (q.1, q.1 • v0 + Ae q.2)
      map_add' := fun a b => by
        apply Prod.ext
        · rfl
        · change (a.1 + b.1) • v0 + Ae (a.2 + b.2) = (a.1 • v0 + Ae a.2) + (b.1 • v0 + Ae b.2)
          rw [add_smul, map_add]; abel
      map_smul' := fun r a => by ext <;> simp [smul_smul, smul_add, map_smul]
      invFun := fun q => (q.1, Ae.symm (q.2 - q.1 • v0))
      left_inv := fun q => by ext <;> simp
      right_inv := fun q => by ext <;> simp
      continuous_toFun := continuous_fst.prod_mk ((continuous_fst.smul continuous_const).add
        (Ae.continuous.comp continuous_snd))
      continuous_invFun := continuous_fst.prod_mk (Ae.symm.continuous.comp
        (continuous_snd.sub (continuous_fst.smul continuous_const))) }
  have hGe_eq : (Ge : (ℝ × E) →L[ℝ] (ℝ × E)) = DG := by
    have hG_diff : DifferentiableAt ℝ G (τ0, y0) := hG_cd.differentiableAt (by exact_mod_cast le_top)
    have hfst_d : (ContinuousLinearMap.fst ℝ ℝ E).comp DG = ContinuousLinearMap.fst ℝ ℝ E :=
      ((ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt.comp (τ0, y0) hG_diff.hasFDerivAt).unique
        hasFDerivAt_fst
    refine ContinuousLinearMap.ext fun q => Prod.ext ?_ ?_
    · simpa [Ge, ContinuousLinearMap.comp_apply] using (congrArg (fun L : (ℝ × E) →L[ℝ] ℝ => L q) hfst_d).symm
    · have hq : q = q.1 • ((1 : ℝ), (0 : E)) + ((0 : ℝ), q.2) := by
        apply Prod.ext <;> simp
      change q.1 • v0 + Ae q.2 = (DG q).2
      conv_rhs => rw [hq, map_add, map_smul]
      simp [Ae, A, v0]
  have hG_sfd : HasStrictFDerivAt G (Ge : (ℝ × E) →L[ℝ] (ℝ × E)) (τ0, y0) := by
    rw [hGe_eq]; exact hG_cd.hasStrictFDerivAt (by exact_mod_cast le_top)
  let e0 := hG_sfd.toPartialHomeomorph G
  have h0_src : (τ0, y0) ∈ e0.source := hG_sfd.mem_toPartialHomeomorph_source
  have he0_coe : (e0 : ℝ × E → ℝ × E) = G := hG_sfd.toPartialHomeomorph_coe
  have hsymm_cd0 : ContDiffAt ℝ 2 e0.symm (G (τ0, y0)) := by
    have h0_tgt : G (τ0, y0) ∈ e0.target := by rw [← he0_coe]; exact e0.map_source h0_src
    have hleft : e0.symm (G (τ0, y0)) = (τ0, y0) := by rw [← he0_coe]; exact e0.left_inv h0_src
    have hD : HasFDerivAt e0 (Ge : (ℝ × E) →L[ℝ] (ℝ × E)) (e0.symm (G (τ0, y0))) := by
      rw [hleft, he0_coe]; exact hG_sfd.hasFDerivAt
    have hcd : ContDiffAt ℝ 2 e0 (e0.symm (G (τ0, y0))) := by
      rw [hleft, he0_coe]; exact hG_cd.of_le (WithTop.coe_le_coe.mpr le_top)
    exact e0.contDiffAt_symm h0_tgt hD hcd
  obtain ⟨T_cd, hT_sub, hT_open, hT_mem⟩ :=
    mem_nhds_iff.mp (hsymm_cd0.eventually (by simp))
  let S : Set (ℝ × E) :=
    (e0.source ∩ {q : ℝ × E | q.2 ∈ c0.target ∧ D.phi q.1 (c0.symm q.2) ∈ cp.source}) ∩
    (e0.source ∩ e0 ⁻¹' (e0.target ∩ T_cd))
  have hS_open : IsOpen S :=
    (e0.open_source.inter hopen_dom).inter
      (e0.continuousOn.isOpen_inter_preimage e0.open_source (e0.open_target.inter hT_open))
  have h0_S : (τ0, y0) ∈ S :=
    ⟨⟨h0_src, mem_extChartAt_target x0, hmem0⟩,
     ⟨h0_src, by rw [mem_preimage]; exact ⟨e0.map_source h0_src, by rwa [he0_coe]⟩⟩⟩
  let e : PartialHomeomorph (ℝ × E) (ℝ × E) := e0.restrOpen S hS_open
  obtain ⟨ε, hε_pos, hball_e⟩ := Metric.isOpen_iff.mp e.open_source (τ0, y0) ⟨h0_src, h0_S⟩
  refine ⟨{
    p := p
    e := e
    δ := ε / 2
    ρ := ε / 2
    hδ := half_pos hε_pos
    hρ := half_pos hε_pos
    hsrc := fun q hq => hball_e <| by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩,
        lt_trans (Metric.mem_ball.mp hq.2) (half_lt_self hε_pos)⟩
    hdom := fun q hq => hq.2.1.2
    heq := fun _ _ => rfl
    hsymm_cd := fun z hz => by
      have hz_T : z ∈ T_cd := by
        have h1 := hz.2; rw [mem_preimage] at h1
        have h2 := h1.2.2; rw [mem_preimage, e0.right_inv hz.1] at h2
        exact h2.2
      have hcd_z : ContDiffAt ℝ 2 e0.symm z := hT_sub hz_T
      exact hcd_z.contDiffWithinAt
  }⟩

/-- Packaged tubular neighborhood, pullback lift, and coercivity data around a fixed point `x0`. -/
structure OrbitTubeData {M : GW.ClosedSymplectic E X} {n : ℕ}
    {σ : AN.FloerHamiltonianSimplex M.symp n} {v : Fin (n + 1)}
    (D : VertexFlowData σ v) (x0 : X) where
  r0 : ℝ
  r1 : ℝ
  hr0 : 0 < r0
  hr1 : 0 < r1
  hr1_lt : r1 < r0
  hball0 : Metric.ball (extChartAt 𝓘(ℝ, E) x0 x0) r0 ⊆ (extChartAt 𝓘(ℝ, E) x0).target
  hPsi_cd : ContDiffOn ℝ ∞ (fun y => extChartAt 𝓘(ℝ, E) x0 (D.phi 1 ((extChartAt 𝓘(ℝ, E) x0).symm y)))
    (Metric.ball (extChartAt 𝓘(ℝ, E) x0 x0) r1)
  hPsi_cont : ContinuousOn (fun y => extChartAt 𝓘(ℝ, E) x0 (D.phi 1 ((extChartAt 𝓘(ℝ, E) x0).symm y)))
    (Metric.closedBall (extChartAt 𝓘(ℝ, E) x0 x0) r1)
  hPsi_maps : MapsTo (fun y => extChartAt 𝓘(ℝ, E) x0 (D.phi 1 ((extChartAt 𝓘(ℝ, E) x0).symm y)))
    (Metric.closedBall (extChartAt 𝓘(ℝ, E) x0 x0) r1)
    (Metric.ball (extChartAt 𝓘(ℝ, E) x0 x0) r0)
  hPsi_symp : ∀ y ∈ Metric.ball (extChartAt 𝓘(ℝ, E) x0 x0) r1, ∀ u w,
    let Ψ := fun z => extChartAt 𝓘(ℝ, E) x0 (D.phi 1 ((extChartAt 𝓘(ℝ, E) x0).symm z))
    chartSympForm M x0 (Ψ y) (fderiv ℝ Ψ y u) (fderiv ℝ Ψ y w) = chartSympForm M x0 y u w
  hPsi_unique : ∀ y ∈ Metric.closedBall (extChartAt 𝓘(ℝ, E) x0 x0) r1,
    extChartAt 𝓘(ℝ, E) x0 (D.phi 1 ((extChartAt 𝓘(ℝ, E) x0).symm y)) = y →
    y = extChartAt 𝓘(ℝ, E) x0 x0
  U : Set ℝ
  hU_open : IsOpen U
  hIcc_sub : Icc (0 : ℝ) 1 ⊆ U
  N : Set (X × X)
  hN_open : IsOpen N
  hN_diag : Set.diagonal X ⊆ N
  lift : ∀ (w : ℝ × ℝ → X), ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ w →
    (∀ τ ∈ U, ∀ s : ℝ, (w (τ, s), D.phi τ x0) ∈ N) →
    ∃ f : ℝ × ℝ → E, ContDiffOn ℝ 2 f (U ×ˢ univ) ∧
      (∀ τ ∈ U, ∀ s : ℝ, f (τ, s) ∈ Metric.ball (extChartAt 𝓘(ℝ, E) x0 x0) r1) ∧
      (∀ τ ∈ U, ∀ s : ℝ, D.phi τ ((extChartAt 𝓘(ℝ, E) x0).symm (f (τ, s))) = w (τ, s))
  c1 : ℝ
  hc1 : 0 < c1
  hcoercive : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ y ∈ Metric.closedBall (extChartAt 𝓘(ℝ, E) x0 x0) r1,
    ∀ ξ : E, c1 * ‖ξ‖ ^ 2 ≤
      letI := M.symp.manifold
      let p := D.phi τ ((extChartAt 𝓘(ℝ, E) x0).symm y)
      let V := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (D.phi τ) ((extChartAt 𝓘(ℝ, E) x0).symm y) (psi x0 y ξ)
      M.symp.omega p V ((σ.almostComplex (AN.FloerSimplex.vertex v)).endo p V)

/-- Construct `OrbitTubeData` around any fixed point `x0` of `D.phi 1`. -/
theorem exists_orbitTubeData {M : GW.ClosedSymplectic E X} {n : ℕ}
    {σ : AN.FloerHamiltonianSimplex M.symp n} {v : Fin (n + 1)}
    (D : VertexFlowData σ v) (x0 : X) (hx0 : D.phi 1 x0 = x0) :
    Nonempty (OrbitTubeData D x0) := by
  letI := M.symp.manifold
  letI := M.compact
  letI := M.hausdorff
  set c0 := extChartAt 𝓘(ℝ, E) x0
  set y0 := c0 x0
  set Ψ : E → E := fun y => c0 (D.phi 1 (c0.symm y))
  -- Step 1: Finite cover of `[0, 1]` by IFT patches `P τ0`
  let P : ∀ τ0 : ℝ, LocalFlowPatch D x0 τ0 := fun τ0 => Classical.choice (exists_localFlowPatch D x0 τ0)
  have hcover1 : Icc (0 : ℝ) 1 ⊆ ⋃ τ0 ∈ Icc (0 : ℝ) 1, Ioo (τ0 - (P τ0).δ) (τ0 + (P τ0).δ) :=
    fun τ hτ => mem_biUnion hτ ⟨by linarith [(P τ).hδ], by linarith [(P τ).hδ]⟩
  obtain ⟨s1, _hs1_sub, hs1_fin, hs1_cov⟩ := isCompact_Icc.elim_finite_subcover_image
    (fun τ0 _ => isOpen_Ioo) hcover1
  -- Step 2: Choose `r0 > 0` and `r1 ∈ (0, r0)` respecting all patches, `Ψ`, and isolated fixed point
  obtain ⟨r0, hr0, hball0⟩ := Metric.isOpen_iff.mp (isOpen_extChartAt_target x0) y0 (mem_extChartAt_target x0)
  have hΨ_cont0 : ContinuousAt (fun y => D.phi 1 (c0.symm y)) y0 :=
    (D.phi_slice_smooth 1).continuous.continuousAt.comp
      ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) x0).continuousOn.continuousAt
        ((isOpen_extChartAt_target x0).mem_nhds (mem_extChartAt_target x0)))
  have hΨ_val0 : D.phi 1 (c0.symm y0) = x0 := by
    rw [c0.left_inv (mem_extChartAt_source x0), hx0]
  have hΨ_mem_src : {y : E | D.phi 1 (c0.symm y) ∈ c0.source} ∈ 𝓝 y0 :=
    hΨ_cont0.preimage_mem_nhds (by rw [hΨ_val0]; exact (isOpen_extChartAt_source x0).mem_nhds (mem_extChartAt_source x0))
  have hΨ_at : ContinuousAt Ψ y0 := by
    have hc0_at : ContinuousAt c0 (D.phi 1 (c0.symm y0)) := by
      rw [hΨ_val0]; exact (contMDiffAt_extChartAt' (I := 𝓘(ℝ, E)) (n := ∞) (mem_chart_source E x0)).continuousAt
    exact ContinuousAt.comp (g := c0) (f := fun y => D.phi 1 (c0.symm y)) hc0_at hΨ_cont0
  have hΨ_ball0 : {y : E | Ψ y ∈ Metric.ball y0 r0} ∈ 𝓝 y0 :=
    hΨ_at.preimage_mem_nhds (by
      have : Ψ y0 = y0 := by dsimp [Ψ]; rw [hΨ_val0]
      rw [this]; exact Metric.ball_mem_nhds y0 hr0)
  have hfix_nhds : {y : E | D.phi 1 (c0.symm y) = c0.symm y → c0.symm y = x0} ∈ 𝓝 y0 := by
    have hloc := local_fixed_discrete D.F D.regular x0 (by rw [← D.phi_one]; exact hx0)
    have hloc' : ∀ᶠ z in 𝓝 x0, D.phi 1 z = z → z = x0 := by
      filter_upwards [hloc] with z hz hfz; exact hz (by rwa [← D.phi_one])
    have hc0s_cont : ContinuousAt c0.symm y0 :=
      (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) x0).continuousOn.continuousAt
        ((isOpen_extChartAt_target x0).mem_nhds (mem_extChartAt_target x0))
    exact hc0s_cont.preimage_mem_nhds (by rwa [c0.left_inv (mem_extChartAt_source x0)])
  have hall_nhds : ({y : E | y ∈ Metric.ball y0 r0} ∩
      {y : E | D.phi 1 (c0.symm y) ∈ c0.source} ∩
      {y : E | Ψ y ∈ Metric.ball y0 r0} ∩
      {y : E | D.phi 1 (c0.symm y) = c0.symm y → c0.symm y = x0} ∩
      ⋂ τ0 ∈ s1, Metric.ball y0 (P τ0).ρ) ∈ 𝓝 y0 := by
    refine Filter.inter_mem (Filter.inter_mem (Filter.inter_mem (Filter.inter_mem
      (Metric.ball_mem_nhds y0 hr0) hΨ_mem_src) hΨ_ball0) hfix_nhds) ?_
    exact (Filter.biInter_mem hs1_fin).mpr fun τ0 _ => Metric.ball_mem_nhds y0 (P τ0).hρ
  obtain ⟨r1', hr1'_pos, hr1'_sub⟩ := Metric.mem_nhds_iff.mp hall_nhds
  let r1 : ℝ := min (r1' / 2) (r0 / 2)
  have hr1 : 0 < r1 := lt_min (half_pos hr1'_pos) (half_pos hr0)
  have hr1_lt : r1 < r0 := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr0)
  have hcb_sub_r1' : Metric.closedBall y0 r1 ⊆ Metric.ball y0 r1' :=
    (Metric.closedBall_subset_closedBall (min_le_left _ _)).trans
      (Metric.closedBall_subset_ball (half_lt_self hr1'_pos))
  have hcb_ball0 : Metric.closedBall y0 r1 ⊆ Metric.ball y0 r0 :=
    Metric.closedBall_subset_ball hr1_lt
  have hcb_tgt : Metric.closedBall y0 r1 ⊆ c0.target := hcb_ball0.trans hball0
  have hPsi_cd_r1' : ContDiffOn ℝ ∞ Ψ (Metric.ball y0 r1') := by
    intro y hy
    have hmem_src : D.phi 1 (c0.symm y) ∈ c0.source := (hr1'_sub hy).1.1.1.2
    have hmem_tgt : y ∈ c0.target := hball0 (hr1'_sub hy).1.1.1.1
    have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun z => D.phi 1 (c0.symm z)) y :=
      (D.phi_slice_smooth 1).contMDiffAt.comp y
        ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) x0).contMDiffAt
          ((isOpen_extChartAt_target x0).mem_nhds hmem_tgt))
    have h2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c0 (D.phi 1 (c0.symm y)) :=
      contMDiffAt_extChartAt' (I := 𝓘(ℝ, E)) (n := ∞) (by rwa [← extChartAt_source 𝓘(ℝ, E)])
    exact (contMDiffAt_iff_contDiffAt.mp (h2.comp y h1)).contDiffWithinAt
  have hPsi_cd : ContDiffOn ℝ ∞ Ψ (Metric.ball y0 r1) :=
    hPsi_cd_r1'.mono (Metric.ball_subset_closedBall.trans hcb_sub_r1')
  have hPsi_cont : ContinuousOn Ψ (Metric.closedBall y0 r1) :=
    hPsi_cd_r1'.continuousOn.mono hcb_sub_r1'
  have hPsi_maps : MapsTo Ψ (Metric.closedBall y0 r1) (Metric.ball y0 r0) :=
    fun y hy => (hr1'_sub (hcb_sub_r1' hy)).1.1.2
  have hPsi_symp : ∀ y ∈ Metric.ball y0 r1, ∀ u w,
      chartSympForm M x0 (Ψ y) (fderiv ℝ Ψ y u) (fderiv ℝ Ψ y w) = chartSympForm M x0 y u w := by
    intro y hy u w
    have hy' := hcb_sub_r1' (Metric.ball_subset_closedBall hy)
    have hy_tgt : y ∈ c0.target := hball0 (hr1'_sub hy').1.1.1.1
    have hphi_src : D.phi 1 (c0.symm y) ∈ c0.source := (hr1'_sub hy').1.1.1.2
    rw [chartSympForm_apply, chartSympForm_apply, c0.left_inv hphi_src,
      psi_fderiv_chart_comp (M := M) (D.phi_slice_smooth 1) x0 x0 hy_tgt hphi_src u,
      psi_fderiv_chart_comp (M := M) (D.phi_slice_smooth 1) x0 x0 hy_tgt hphi_src w]
    exact D.phi_symplectic 1 (c0.symm y) (psi x0 y u) (psi x0 y w)
  have hPsi_unique : ∀ y ∈ Metric.closedBall y0 r1, Ψ y = y → y = y0 := by
    intro y hy hEq
    have hy' := hcb_sub_r1' hy
    have hphi_src : D.phi 1 (c0.symm y) ∈ c0.source := (hr1'_sub hy').1.1.1.2
    have hsym_src : c0.symm y ∈ c0.source := c0.map_target (hcb_tgt hy)
    have hfix_y : D.phi 1 (c0.symm y) = c0.symm y := by
      apply c0.injOn hphi_src hsym_src
      change Ψ y = c0 (c0.symm y)
      rw [hEq, c0.right_inv (hcb_tgt hy)]
    have hxeq : c0.symm y = x0 := (hr1'_sub hy').1.2 hfix_y
    have := congrArg c0 hxeq
    simpa [y0, c0.right_inv (hcb_tgt hy)] using this
  -- Step 3: For each `τ ∈ [0, 1]`, build open neighborhoods `J'_τ ∋ τ` and `W'_τ ⊆ W_τ ∋ D.phi τ x0`
  have hpatch_for : ∀ τ ∈ Icc (0 : ℝ) 1,
      ∃ (τ0 : ℝ), τ0 ∈ s1 ∧ τ ∈ Ioo (τ0 - (P τ0).δ) (τ0 + (P τ0).δ) := by
    intro τ hτ
    have hmem := hs1_cov hτ
    simp only [mem_iUnion, exists_prop] at hmem
    exact hmem
  have hlocal_box : ∀ τ ∈ Icc (0 : ℝ) 1,
      ∃ (τ0 : ℝ) (J J' : Set ℝ) (W W' : Set X),
        τ0 ∈ s1 ∧ IsOpen J ∧ IsOpen J' ∧ IsOpen W ∧ IsOpen W' ∧
        τ ∈ J' ∧ J' ⊆ J ∧ J ⊆ Ioo (τ0 - (P τ0).δ) (τ0 + (P τ0).δ) ∧
        D.phi τ x0 ∈ W' ∧ closure W' ⊆ W ∧ W ⊆ (extChartAt 𝓘(ℝ, E) (P τ0).p).source ∧
        (∀ τ' ∈ J', D.phi τ' x0 ∈ W') ∧
        ∀ τ' ∈ J, ∀ x ∈ W,
          (τ', extChartAt 𝓘(ℝ, E) (P τ0).p x) ∈ (P τ0).e.target ∧
          ((P τ0).e.symm (τ', extChartAt 𝓘(ℝ, E) (P τ0).p x)).2 ∈ Metric.ball y0 r1 := by
    intro τ hτ
    obtain ⟨τ0, hτ0_s1, hτ_Ioo⟩ := hpatch_for τ hτ
    let pt := P τ0
    set cp := extChartAt 𝓘(ℝ, E) pt.p
    have hρ_sub : Metric.ball y0 r1 ⊆ Metric.ball y0 pt.ρ := by
      intro y hy
      have hy' := hcb_sub_r1' (Metric.ball_subset_closedBall hy)
      exact mem_iInter₂.mp (hr1'_sub hy').2 τ0 hτ0_s1
    have hmem_src : (τ, y0) ∈ pt.e.source :=
      pt.hsrc ⟨hτ_Ioo, hρ_sub (Metric.mem_ball_self hr1)⟩
    have hphi_src : D.phi τ x0 ∈ cp.source := by
      have h := (pt.hdom (τ, y0) hmem_src).2
      rwa [c0.left_inv (mem_extChartAt_source x0)] at h
    have he_val : pt.e (τ, y0) = (τ, cp (D.phi τ x0)) := by
      have h := pt.heq (τ, y0) hmem_src
      rwa [c0.left_inv (mem_extChartAt_source x0)] at h
    have hmem_tgt : (τ, cp (D.phi τ x0)) ∈ pt.e.target := by
      rw [← he_val]; exact pt.e.map_source hmem_src
    have hsymm_val : (pt.e.symm (τ, cp (D.phi τ x0))).2 = y0 := by
      rw [← he_val, pt.e.left_inv hmem_src]
    let Qset : Set (ℝ × X) :=
      {q : ℝ × X | q.1 ∈ Ioo (τ0 - pt.δ) (τ0 + pt.δ) ∧ q.2 ∈ cp.source ∧
        (q.1, cp q.2) ∈ pt.e.target ∧ (pt.e.symm (q.1, cp q.2)).2 ∈ Metric.ball y0 r1}
    have hQ_open : IsOpen Qset := by
      have h1 : IsOpen (Ioo (τ0 - pt.δ) (τ0 + pt.δ) ×ˢ cp.source : Set (ℝ × X)) :=
        isOpen_Ioo.prod (isOpen_extChartAt_source pt.p)
      have hmap_cont : ContinuousOn (fun q : ℝ × X => (q.1, cp q.2))
          (Ioo (τ0 - pt.δ) (τ0 + pt.δ) ×ˢ cp.source) :=
        continuousOn_fst.prod ((contMDiffOn_extChartAt (I := 𝓘(ℝ, E)) (n := ∞) (x := pt.p)).continuousOn.comp
          continuousOn_snd fun _ hq => by have := hq.2; rwa [← extChartAt_source 𝓘(ℝ, E)])
      have h2 : IsOpen {q : ℝ × X | q ∈ Ioo (τ0 - pt.δ) (τ0 + pt.δ) ×ˢ cp.source ∧
          (q.1, cp q.2) ∈ pt.e.target} :=
        hmap_cont.isOpen_inter_preimage h1 pt.e.open_target
      have hsymm_cont : ContinuousOn (fun q : ℝ × X => (pt.e.symm (q.1, cp q.2)).2)
          {q : ℝ × X | q ∈ Ioo (τ0 - pt.δ) (τ0 + pt.δ) ×ˢ cp.source ∧ (q.1, cp q.2) ∈ pt.e.target} :=
        continuous_snd.comp_continuousOn
          (pt.e.symm.continuousOn.comp (hmap_cont.mono fun _ hq => hq.1) fun _ hq => hq.2)
      have h3 := hsymm_cont.isOpen_inter_preimage h2 (Metric.isOpen_ball (x := y0) (ε := r1))
      convert h3 using 1
      ext q; simp [Qset, mem_prod, and_assoc]
    have hQ_mem : (τ, D.phi τ x0) ∈ Qset :=
      ⟨hτ_Ioo, hphi_src, hmem_tgt, by rw [hsymm_val]; exact Metric.mem_ball_self hr1⟩
    obtain ⟨J, W, hJ_open, hW_open, hτ_J, hx_W, hJW_sub⟩ :=
      isOpen_prod_iff.mp hQ_open τ (D.phi τ x0) hQ_mem
    have hW_sub_cp : W ⊆ cp.source := fun x hx => (@hJW_sub (τ, x) ⟨hτ_J, hx⟩).2.1
    set z0 := cp (D.phi τ x0)
    have hopen_E : IsOpen (cp.target ∩ cp.symm ⁻¹' W) :=
      (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) pt.p).continuousOn.isOpen_inter_preimage
        (isOpen_extChartAt_target pt.p) hW_open
    have hz0_E : z0 ∈ cp.target ∩ cp.symm ⁻¹' W :=
      ⟨cp.map_source hphi_src, by rw [mem_preimage, cp.left_inv hphi_src]; exact hx_W⟩
    obtain ⟨ρ0, hρ0, hball_E⟩ := Metric.isOpen_iff.mp hopen_E z0 hz0_E
    let W' : Set X := cp.source ∩ cp ⁻¹' Metric.ball z0 (ρ0 / 2)
    have hW'_open : IsOpen W' :=
      ((contMDiffOn_extChartAt (I := 𝓘(ℝ, E)) (n := ∞) (x := pt.p)).continuousOn.mono
        (by rw [extChartAt_source])).isOpen_inter_preimage
        (isOpen_extChartAt_source pt.p) Metric.isOpen_ball
    have hx_W' : D.phi τ x0 ∈ W' := ⟨hphi_src, Metric.mem_ball_self (half_pos hρ0)⟩
    have hcl_W' : closure W' ⊆ W := by
      have hcb_sub : Metric.closedBall z0 (ρ0 / 2) ⊆ cp.target ∩ cp.symm ⁻¹' W :=
        (Metric.closedBall_subset_ball (half_lt_self hρ0)).trans hball_E
      have hK_compact : IsCompact (cp.symm '' Metric.closedBall z0 (ρ0 / 2)) :=
        (isCompact_closedBall z0 (ρ0 / 2)).image_of_continuousOn
          ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) pt.p).continuousOn.mono
            fun z hz => (hcb_sub hz).1)
      have hW'_sub_K : W' ⊆ cp.symm '' Metric.closedBall z0 (ρ0 / 2) := fun x hx =>
        ⟨cp x, Metric.ball_subset_closedBall hx.2, cp.left_inv hx.1⟩
      have hK_sub_W : cp.symm '' Metric.closedBall z0 (ρ0 / 2) ⊆ W := by
        rintro _ ⟨z, hz, rfl⟩; exact (hcb_sub hz).2
      exact (closure_minimal hW'_sub_K hK_compact.isClosed).trans hK_sub_W
    let J' : Set ℝ := J ∩ (fun τ' => D.phi τ' x0) ⁻¹' W'
    have hJ'_open : IsOpen J' :=
      hJ_open.inter ((D.phi_smooth.continuous.comp
        (continuous_id.prod_mk continuous_const)).isOpen_preimage W' hW'_open)
    refine ⟨τ0, J, J', W, W', hτ0_s1, hJ_open, hJ'_open, hW_open, hW'_open,
      ⟨hτ_J, hx_W'⟩, inter_subset_left, fun τ' hτ' => (@hJW_sub (τ', D.phi τ x0) ⟨hτ', hx_W⟩).1,
      hx_W', hcl_W', hW_sub_cp, fun τ' hτ' => hτ'.2,
      fun τ' hτ' x hx => ⟨(@hJW_sub (τ', x) ⟨hτ', hx⟩).2.2.1, (@hJW_sub (τ', x) ⟨hτ', hx⟩).2.2.2⟩⟩
  -- Step 4: Finite subcover of `[0, 1]` by the refined boxes `J'_τ`
  choose τ0of Jof J'of Wof W'of hbox using fun τ : Icc (0 : ℝ) 1 => hlocal_box τ.1 τ.2
  have hcover2 : Icc (0 : ℝ) 1 ⊆ ⋃ τ : Icc (0 : ℝ) 1, J'of τ :=
    fun τ hτ => mem_iUnion.mpr ⟨⟨τ, hτ⟩, (hbox ⟨τ, hτ⟩).2.2.2.2.2.1⟩
  obtain ⟨t, ht_cov⟩ := isCompact_Icc.elim_finite_subcover (fun τ : Icc (0 : ℝ) 1 => J'of τ)
    (fun τ => (hbox τ).2.2.1) hcover2
  let U : Set ℝ := ⋃ k ∈ t, J'of k
  let Mset : Icc (0 : ℝ) 1 → Set (X × X) := fun k =>
    (Wof k ×ˢ Wof k) ∪ ((closure (W'of k))ᶜ ×ˢ (closure (W'of k))ᶜ)
  let N : Set (X × X) := ⋂ k ∈ t, Mset k
  have hU_open : IsOpen U := isOpen_biUnion fun k _ => (hbox k).2.2.1
  have hN_open : IsOpen N :=
    t.finite_toSet.isOpen_biInter fun k _ =>
      ((hbox k).2.2.2.1.prod (hbox k).2.2.2.1).union (isClosed_closure.isOpen_compl.prod isClosed_closure.isOpen_compl)
  have hN_diag : Set.diagonal X ⊆ N := by
    intro q hq
    rcases q with ⟨a, b⟩
    have hab : a = b := hq
    subst hab
    refine mem_iInter₂.mpr fun k _ => ?_
    by_cases ha : a ∈ closure (W'of k)
    · exact Or.inl ⟨(hbox k).2.2.2.2.2.2.2.2.2.1 ha, (hbox k).2.2.2.2.2.2.2.2.2.1 ha⟩
    · exact Or.inr ⟨ha, ha⟩
  -- Step 5: Obtain coercivity constant `c1 > 0`
  obtain ⟨c1, hc1, hcoercive⟩ := exists_orbit_coercivity D x0 hr1 hcb_tgt
  -- Step 6: Build `lift`
  refine ⟨{
    r0 := r0
    r1 := r1
    hr0 := hr0
    hr1 := hr1
    hr1_lt := hr1_lt
    hball0 := hball0
    hPsi_cd := hPsi_cd
    hPsi_cont := hPsi_cont
    hPsi_maps := hPsi_maps
    hPsi_symp := hPsi_symp
    hPsi_unique := hPsi_unique
    U := U
    hU_open := hU_open
    hIcc_sub := ht_cov
    N := N
    hN_open := hN_open
    hN_diag := hN_diag
    lift := fun w hw_smooth hw_close => by
      -- First prove uniqueness of preimage in `Metric.ball y0 r1` for every `τ ∈ U`
      have hunique : ∀ τ ∈ U, ∀ y1 ∈ Metric.ball y0 r1, ∀ y2 ∈ Metric.ball y0 r1,
          D.phi τ (c0.symm y1) = D.phi τ (c0.symm y2) → y1 = y2 := by
        intro τ hτ y1 hy1 y2 hy2 heq
        obtain ⟨k, _, hτk⟩ := mem_iUnion₂.mp hτ
        have hτ0_s1 : τ0of k ∈ s1 := (hbox k).1
        have hτ_Ioo : τ ∈ Ioo (τ0of k - (P (τ0of k)).δ) (τ0of k + (P (τ0of k)).δ) :=
          (hbox k).2.2.2.2.2.2.2.1 ((hbox k).2.2.2.2.2.2.1 hτk)
        have hρ_sub : Metric.ball y0 r1 ⊆ Metric.ball y0 (P (τ0of k)).ρ := fun y hy =>
          mem_iInter₂.mp (hr1'_sub (hcb_sub_r1' (Metric.ball_subset_closedBall hy))).2 (τ0of k) hτ0_s1
        have h1_src : (τ, y1) ∈ (P (τ0of k)).e.source := (P (τ0of k)).hsrc ⟨hτ_Ioo, hρ_sub hy1⟩
        have h2_src : (τ, y2) ∈ (P (τ0of k)).e.source := (P (τ0of k)).hsrc ⟨hτ_Ioo, hρ_sub hy2⟩
        have he_eq : (P (τ0of k)).e (τ, y1) = (P (τ0of k)).e (τ, y2) := by
          rw [(P (τ0of k)).heq (τ, y1) h1_src, (P (τ0of k)).heq (τ, y2) h2_src, heq]
        exact congrArg Prod.snd ((P (τ0of k)).e.injOn h1_src h2_src he_eq)
      -- Existence on each patch `k ∈ t`
      have hpatch_lift : ∀ k ∈ t, ∀ τ ∈ J'of k, ∀ s : ℝ,
          let pt := P (τ0of k)
          let cp := extChartAt 𝓘(ℝ, E) pt.p
          let y := (pt.e.symm (τ, cp (w (τ, s)))).2
          w (τ, s) ∈ Wof k ∧ y ∈ Metric.ball y0 r1 ∧ D.phi τ (c0.symm y) = w (τ, s) := by
        intro k hk τ hτ s
        have hτU : τ ∈ U := mem_biUnion hk hτ
        have hclose_k : (w (τ, s), D.phi τ x0) ∈ Mset k :=
          mem_iInter₂.mp (hw_close τ hτU s) k hk
        have hphi_W' : D.phi τ x0 ∈ W'of k := (hbox k).2.2.2.2.2.2.2.2.2.2.2.1 τ hτ
        have hw_W : w (τ, s) ∈ Wof k := by
          rcases hclose_k with h1 | h2
          · exact h1.1
          · exact (h2.2 (subset_closure hphi_W')).elim
        have hτJ : τ ∈ Jof k := (hbox k).2.2.2.2.2.2.1 hτ
        have hbox_res := (hbox k).2.2.2.2.2.2.2.2.2.2.2.2 τ hτJ (w (τ, s)) hw_W
        let pt := P (τ0of k)
        let cp := extChartAt 𝓘(ℝ, E) pt.p
        have hw_src : w (τ, s) ∈ cp.source := (hbox k).2.2.2.2.2.2.2.2.2.2.1 hw_W
        have htgt : (τ, cp (w (τ, s))) ∈ pt.e.target := hbox_res.1
        have hsymm_src : pt.e.symm (τ, cp (w (τ, s))) ∈ pt.e.source := pt.e.map_target htgt
        have hright : pt.e (pt.e.symm (τ, cp (w (τ, s)))) = (τ, cp (w (τ, s))) := pt.e.right_inv htgt
        have he_exp := pt.heq (pt.e.symm (τ, cp (w (τ, s)))) hsymm_src
        have hfst : (pt.e.symm (τ, cp (w (τ, s)))).1 = τ := by
          have := congrArg Prod.fst (he_exp.symm.trans hright)
          exact this
        have hsnd : cp (D.phi τ (c0.symm (pt.e.symm (τ, cp (w (τ, s)))).2)) = cp (w (τ, s)) := by
          have := congrArg Prod.snd (he_exp.symm.trans hright)
          rwa [hfst] at this
        have hphi_cp_src : D.phi τ (c0.symm (pt.e.symm (τ, cp (w (τ, s)))).2) ∈ cp.source := by
          have := (pt.hdom (pt.e.symm (τ, cp (w (τ, s)))) hsymm_src).2
          rwa [hfst] at this
        exact ⟨hw_W, hbox_res.2, cp.injOn hphi_cp_src hw_src hsnd⟩
      -- Define global `f : ℝ × ℝ → E` using existence on `U ×ˢ univ`
      have hex : ∀ q : ℝ × ℝ, q.1 ∈ U →
          ∃ y ∈ Metric.ball y0 r1, D.phi q.1 (c0.symm y) = w q := by
        intro q hq
        obtain ⟨k, hk, hqk⟩ := mem_iUnion₂.mp hq
        have h := hpatch_lift k hk q.1 hqk q.2
        exact ⟨_, h.2.1, h.2.2⟩
      let f : ℝ × ℝ → E := fun q =>
        if hq : q.1 ∈ U then Classical.choose (hex q hq) else y0
      have hf_ball : ∀ τ ∈ U, ∀ s : ℝ, f (τ, s) ∈ Metric.ball y0 r1 := fun τ hτ s => by
        dsimp only [f]; rw [dif_pos hτ]; exact (Classical.choose_spec (hex (τ, s) hτ)).1
      have hf_eq : ∀ τ ∈ U, ∀ s : ℝ, D.phi τ (c0.symm (f (τ, s))) = w (τ, s) := fun τ hτ s => by
        dsimp only [f]; rw [dif_pos hτ]; exact (Classical.choose_spec (hex (τ, s) hτ)).2
      refine ⟨f, ?_, hf_ball, hf_eq⟩
      -- Prove `ContDiffOn ℝ 2 f (U ×ˢ univ)` by agreeing with the smooth patch lift on each `J'of k ×ˢ univ`
      intro q hq
      obtain ⟨k, hk, hqk⟩ := mem_iUnion₂.mp hq.1
      let pt := P (τ0of k)
      let cp := extChartAt 𝓘(ℝ, E) pt.p
      let fk : ℝ × ℝ → E := fun r => (pt.e.symm (r.1, cp (w r))).2
      have hagree : f =ᶠ[𝓝 q] fk := by
        have hnhds : J'of k ×ˢ (univ : Set ℝ) ∈ 𝓝 q :=
          ((hbox k).2.2.1.prod isOpen_univ).mem_nhds ⟨hqk, mem_univ q.2⟩
        filter_upwards [hnhds] with r hr
        have hrU : r.1 ∈ U := mem_biUnion hk hr.1
        have hpl := hpatch_lift k hk r.1 hr.1 r.2
        exact hunique r.1 hrU (f r) (hf_ball r.1 hrU r.2) (fk r) hpl.2.1
          ((hf_eq r.1 hrU r.2).trans hpl.2.2.symm)
      have hfk_cd : ContDiffAt ℝ 2 fk q := by
        have hpl := hpatch_lift k hk q.1 hqk q.2
        have hw_src : w q ∈ cp.source := (hbox k).2.2.2.2.2.2.2.2.2.2.1 hpl.1
        have hcp_w : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ (fun r => cp (w r)) q :=
          (contMDiffAt_extChartAt' (I := 𝓘(ℝ, E)) (n := ∞)
            (by rwa [← extChartAt_source 𝓘(ℝ, E)])).comp q hw_smooth.contMDiffAt
        have hpair_cd : ContDiffAt ℝ 2 (fun r : ℝ × ℝ => (r.1, cp (w r))) q :=
          (contDiffAt_fst.prod (contMDiffAt_iff_contDiffAt.mp hcp_w)).of_le (WithTop.coe_le_coe.mpr le_top)
        have hbox_res := (hbox k).2.2.2.2.2.2.2.2.2.2.2.2 q.1 ((hbox k).2.2.2.2.2.2.1 hqk) (w q) hpl.1
        have hsymm_at : ContDiffAt ℝ 2 pt.e.symm (q.1, cp (w q)) :=
          pt.hsymm_cd.contDiffAt (pt.e.open_target.mem_nhds hbox_res.1)
        exact contDiffAt_snd.comp q (hsymm_at.comp q hpair_cd) |> fun h => by
          simpa [fk] using h
      exact (hfk_cd.congr_of_eventuallyEq hagree).contDiffWithinAt
    c1 := c1
    hc1 := hc1
    hcoercive := hcoercive
  }⟩

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyCylGapRigid
end
