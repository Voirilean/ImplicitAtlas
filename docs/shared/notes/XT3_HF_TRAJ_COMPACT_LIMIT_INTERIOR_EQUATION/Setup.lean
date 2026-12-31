import ImplicitAtlas.Specs.Full.HF.TrajCompactLimitInteriorSplit
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.Limit.Holo
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitBreaking.Bubble
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitBreaking.Cylinder

/-!
# Cylinder Coordinate Continuity, Local Holomorphic Inverses, and Parameter Compactness

Basic primitives for `TrajCompactLimitInteriorEquationStep`:
* openness and continuity of `AN.FloerCylinderTree.cylinder` on `AN.cylinderDomain`;
* holomorphic local inverse of `liftC` via `Complex.log`;
* sequential compactness of `GT.T_param` via its continuous section into `GT.X_big`.
-/

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 300000

noncomputable section

open scoped Classical Manifold Topology ContDiff ENNReal NNReal
open Set Filter

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitInteriorEquation

open ImplicitAtlas.Full ImplicitAtlas.Full.HF ImplicitAtlas.Full.HF.HamiltonianFloerSplit
open ImplicitAtlas.Full.HF.TrajectoriesSplit ImplicitAtlas.Full.HF.TrajCompactSplit
open ImplicitAtlas.Full.HF.TrajCompactLimitSplit
open ImplicitAtlas.Full.HF.TrajCompactLimitInteriorSplit
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitBreaking

section CylinderHelpers

variable {k : ℕ} (T : AN.FloerCylinderTree k)

theorem isOpen_cylinderDomain (i : Fin k) (c : T.Branch) :
    IsOpen (AN.cylinderDomain T.main T.negEnd T.posEnd i c) := by
  unfold AN.cylinderDomain
  split_ifs
  · exact ((Set.finite_singleton _).insert _).isClosed.isOpen_compl
  · exact isOpen_univ

theorem liftC_contMDiff (i : Fin k) :
    ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (liftC T i) := by
  intro w
  obtain ⟨hc, ha⟩ := liftC_analytic T i w
  refine contMDiffAt_iff.mpr ⟨hc, ?_⟩
  exact (ha.contDiffAt (n := ω)).contDiffWithinAt

/-- Local holomorphic inverse `χ` of `liftC T i` near any `x₀ ∈ mainOpen T i`, mapping `x₀` to
`w₀ = s₀ + i t₀_r`. -/
theorem exists_liftC_local_inv (i : Fin k) {x₀ : AN.RiemannSphere}
    (hx₀ : x₀ ∈ mainOpen T i) :
    ∃ (w₀ : ℂ) (χ : AN.RiemannSphere → ℂ),
      liftC T i w₀ = x₀ ∧
      χ x₀ = w₀ ∧
      ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω χ x₀ ∧
      (∀ᶠ x in 𝓝 x₀, liftC T i (χ x) = x) ∧
      (∀ᶠ x in 𝓝 x₀, T.cylinder i (T.main i) x = (((χ x).im : AN.AngleCircle), (χ x).re)) := by
  obtain ⟨t₀_r, ht₀_r⟩ := QuotientAddGroup.mk_surjective (T.cylinder i (T.main i) x₀).1
  let s₀ : ℝ := (T.cylinder i (T.main i) x₀).2
  let w₀ : ℂ := ⟨s₀, t₀_r⟩
  have hlift0 : liftC T i w₀ = x₀ := by
    have h1 : T.cylinder i (T.main i) (liftC T i w₀) = T.cylinder i (T.main i) x₀ := by
      rw [liftC_cyl]
      exact Prod.ext ht₀_r rfl
    exact congrArg Subtype.val ((T.mainEquiv i).injective
      (a₁ := ⟨liftC T i w₀, (mem_mainOpen T i _).mp (liftC_mem T i w₀)⟩)
      (a₂ := ⟨x₀, (mem_mainOpen T i _).mp hx₀⟩) h1)
  let χ : AN.RiemannSphere → ℂ := fun x => Complex.log (mainZ T i x / Complex.exp w₀) + w₀
  have hZ_at : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (mainZ T i) x₀ :=
    (T.cylinder_holomorphic i (T.main i) (T.main_piece i)).mdifferentiableAt
      ((isOpen_mainOpen T i).mem_nhds hx₀)
  have hZ_smooth : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (mainZ T i) x₀ := by
    have h1 : MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (mainZ T i) (mainOpen T i) :=
      T.cylinder_holomorphic i (T.main i) (T.main_piece i)
    set e := chartAt ℂ x₀
    have hU : IsOpen (e.target ∩ e.symm ⁻¹' mainOpen T i) :=
      e.symm.isOpen_inter_preimage (isOpen_mainOpen T i)
    have hmem : e x₀ ∈ e.target ∩ e.symm ⁻¹' mainOpen T i :=
      ⟨e.map_source (mem_chart_source ℂ x₀), by
        rw [mem_preimage, e.left_inv (mem_chart_source ℂ x₀)]; exact hx₀⟩
    have hdiff : DifferentiableOn ℂ (mainZ T i ∘ e.symm) (e.target ∩ e.symm ⁻¹' mainOpen T i) := by
      intro z hz
      have h2 := h1.mdifferentiableAt ((isOpen_mainOpen T i).mem_nhds hz.2)
      have h3 := ((contMDiffOn_chart_symm (I := 𝓘(ℂ, ℂ)) (n := 1) (x := x₀)).mdifferentiableOn
        le_rfl).mdifferentiableAt (e.open_target.mem_nhds hz.1)
      exact (h2.comp z h3).differentiableAt.differentiableWithinAt
    have hana : AnalyticAt ℂ (mainZ T i ∘ e.symm) (e x₀) :=
      hdiff.analyticAt (hU.mem_nhds hmem)
    refine contMDiffAt_iff.mpr ⟨hZ_at.continuousAt, ?_⟩
    simpa [extChartAt, e] using (hana.contDiffAt (n := ω)).contDiffWithinAt
  have hdiv0 : mainZ T i x₀ / Complex.exp w₀ = 1 := by
    rw [← hlift0, liftC_exp, div_self (Complex.exp_ne_zero _)]
  have hχ0 : χ x₀ = w₀ := by
    simp [χ, hdiv0]
  have hlog : ContDiffAt ℂ ω (fun z : ℂ => Complex.log (z / Complex.exp w₀) + w₀) (mainZ T i x₀) := by
    have hd : ContDiffAt ℂ ω (fun z : ℂ => z / Complex.exp w₀) (mainZ T i x₀) :=
      contDiffAt_id.div_const _
    have hslit : mainZ T i x₀ / Complex.exp w₀ ∈ Complex.slitPlane := by
      rw [hdiv0]; exact Complex.one_mem_slitPlane
    have hdiff_log : DifferentiableOn ℂ Complex.log Complex.slitPlane :=
      fun z hz => (Complex.differentiableAt_log hz).differentiableWithinAt
    have hcl : ContDiffAt ℂ ω Complex.log (mainZ T i x₀ / Complex.exp w₀) :=
      (hdiff_log.analyticAt (Complex.isOpen_slitPlane.mem_nhds hslit)).contDiffAt
    exact (hcl.comp (mainZ T i x₀) hd).add contDiffAt_const
  have hχ_smooth : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω χ x₀ :=
    hlog.contMDiffAt.comp x₀ hZ_smooth
  have hev_lift : ∀ᶠ x in 𝓝 x₀, liftC T i (χ x) = x := by
    filter_upwards [(isOpen_mainOpen T i).mem_nhds hx₀] with x hx
    have hne : mainZ T i x / Complex.exp w₀ ≠ 0 :=
      div_ne_zero (AN.Cylinder.coord_ne_zero _) (Complex.exp_ne_zero _)
    have hexp : Complex.exp (χ x) = mainZ T i x := by
      simp only [χ, Complex.exp_add, Complex.exp_log hne,
        div_mul_cancel₀ _ (Complex.exp_ne_zero _)]
    have hmain : mainInv T i (Complex.exp (χ x)) = liftC T i (χ x) := by
      rw [← liftC_exp T i (χ x), mainInv_left T i (liftC_mem T i (χ x))]
    rw [← hmain, hexp, mainInv_left T i hx]
  refine ⟨w₀, χ, hlift0, hχ0, hχ_smooth, hev_lift, ?_⟩
  filter_upwards [hev_lift] with x hx
  conv_lhs => rw [← hx]
  exact liftC_cyl T i (χ x)

theorem continuousOn_cylinder (i : Fin k) (c : T.Branch) (hc : T.pieceOf c = i) :
    ContinuousOn (T.cylinder i c) (AN.cylinderDomain T.main T.negEnd T.posEnd i c) := by
  by_cases hcm : c = T.main i
  · subst hcm
    intro x₀ hx₀
    obtain ⟨_, χ, _, _, hχ_sm, _, hcyl⟩ := exists_liftC_local_inv T i hx₀
    have hcont : ContinuousAt (fun x => (((χ x).im : AN.AngleCircle), (χ x).re)) x₀ := by
      have hχc : ContinuousAt χ x₀ := hχ_sm.continuousAt
      have h1 : ContinuousAt (fun x => ((χ x).im : AN.AngleCircle)) x₀ :=
        (continuous_quotient_mk' : Continuous (fun r : ℝ => (r : AN.AngleCircle))).continuousAt.comp
          (Complex.continuous_im.continuousAt.comp hχc)
      have h2 : ContinuousAt (fun x => (χ x).re) x₀ :=
        Complex.continuous_re.continuousAt.comp hχc
      exact h1.tendsto.prod_mk_nhds h2.tendsto
    exact (hcont.congr (hcyl.mono fun x hx => hx.symm)).continuousWithinAt
  · have hconst : T.cylinder i c = fun _ => T.cylinder i c default :=
      funext fun x => bubble_coord T i c hc hcm x default
    rw [hconst]
    exact continuousOn_const

end CylinderHelpers

section ParamCompact

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {n : ℕ}
  {σ : AN.FloerHamiltonianSimplex M.symp n}

/-- Any sequence in `GT.T_param` admits a convergent subsequence, using the continuous section
into the compact finite-dimensional manifold `GT.X_big`. -/
theorem seqCompact_T_param (GT : FloerGraphTarget σ) (x₀ : X) (θ : ℕ → GT.T_param) :
    ∃ (θ₀ : GT.T_param) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (θ ∘ φ) atTop (𝓝 θ₀) := by
  haveI : CompactSpace GT.X_big := GT.M_big.compact
  haveI : FirstCountableTopology GT.X_big := by
    refine ⟨fun y => ?_⟩
    rw [← (chartAt GT.E_big y).symm_map_nhds_eq (mem_chart_source GT.E_big y)]
    haveI : (𝓝 (chartAt GT.E_big y y)).IsCountablyGenerated :=
      Metric.nhds_basis_ball_inv_nat_succ.isCountablyGenerated
    exact Filter.map.isCountablyGenerated _ _
  let y : ℕ → GT.X_big := fun m => GT.mkPoint x₀ (0 : AN.AngleCircle) 0 (θ m)
  obtain ⟨y₀, -, φ, hφ, hy⟩ := isCompact_univ.tendsto_subseq (fun m => mem_univ (y m))
  refine ⟨GT.projParam y₀, φ, hφ, ?_⟩
  have h1 := (GT.projParam_cont.continuousAt.tendsto).comp hy
  exact h1.congr fun m => GT.projParam_mkPoint x₀ 0 0 (θ (φ m))

end ParamCompact

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitInteriorEquation
end
