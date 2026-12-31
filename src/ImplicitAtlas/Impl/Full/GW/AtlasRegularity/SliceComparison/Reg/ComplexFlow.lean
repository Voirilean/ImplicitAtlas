import ImplicitAtlas.Impl.Full.DM.StableComponents.Basic
import ImplicitAtlas.Impl.Full.DM.AutomorphismFlow.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Gluing.Model.Stable

/-!
# Jointly smooth complex 1-parameter automorphism flows (`ComplexFlow`)

Provides:
1. `contMDiff_scaleExp`: joint `C^ω` smoothness of `(w, x) ↦ scaleMap (exp w) x` on `ℂ × RiemannSphere`.
2. `exists_joint_flow_genusOne`: on a compact connected genus-1 Riemann surface with infinite
   automorphism group, `AutomorphismFlow.automorphismFlow` gives a jointly `C^ω` 1-parameter
   group `Ψ : ℂ → M ≃ₘ^ω M` with nonzero derivative at any point `x₀`.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Filter Set Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.DM.Impl.StableComponents
open ImplicitAtlas.Full.DM.Impl.AutomorphismFlow
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Reg

open scoped Classical in
private theorem chartAt_sphere_coe (z : ℂ) :
    chartAt ℂ (OnePoint.some z : AN.RiemannSphere) = AN.RiemannSphere.chart0 := by
  change (if (OnePoint.some z : AN.RiemannSphere) = OnePoint.infty then
    AN.RiemannSphere.chartInf else AN.RiemannSphere.chart0) = _
  rw [if_neg (OnePoint.coe_ne_infty z)]

open scoped Classical in
private theorem chartAt_sphere_infty :
    chartAt ℂ (OnePoint.infty : AN.RiemannSphere) = AN.RiemannSphere.chartInf := by
  change (if (OnePoint.infty : AN.RiemannSphere) = OnePoint.infty then
    AN.RiemannSphere.chartInf else AN.RiemannSphere.chart0) = _
  rw [if_pos rfl]

/-- Joint `C^ω` smoothness of `(w, x) ↦ scaleMap (exp w) x` on `ℂ × RiemannSphere`. -/
theorem contMDiff_scaleExp :
    ContMDiff (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) 𝓘(ℂ, ℂ) ω
      (fun q : ℂ × AN.RiemannSphere => scaleMap (Complex.exp q.1) q.2) := by
  intro ⟨w₀, x₀⟩
  induction x₀ using OnePoint.rec with
  | coe z₀ =>
    have hcont : ContinuousAt (fun q : ℂ × AN.RiemannSphere => scaleMap (Complex.exp q.1) q.2)
        (w₀, OnePoint.some z₀) := by
      have hev : (fun q : ℂ × AN.RiemannSphere => scaleMap (Complex.exp q.1) q.2)
          =ᶠ[𝓝 (w₀, OnePoint.some z₀)]
          fun q => OnePoint.some (Complex.exp q.1 * AN.RiemannSphere.toC q.2) := by
        filter_upwards [prod_mem_nhds univ_mem
          (OnePoint.isOpen_range_coe.mem_nhds ⟨z₀, rfl⟩)] with q hq
        obtain ⟨z, hz⟩ := hq.2
        rw [← hz]; exact scaleMap_coe _ _
      refine ContinuousAt.congr ?_ hev.symm
      have htoC : ContinuousAt AN.RiemannSphere.toC (OnePoint.some z₀) := by
        have hc := (chartAt ℂ (OnePoint.some z₀ : AN.RiemannSphere)).continuousAt
          (mem_chart_source ℂ _)
        rwa [chartAt_sphere_coe] at hc
      have hcomp : ContinuousAt (fun q : ℂ × AN.RiemannSphere => AN.RiemannSphere.toC q.2)
          (w₀, OnePoint.some z₀) :=
        ContinuousAt.comp (g := AN.RiemannSphere.toC) (f := Prod.snd) htoC
          continuous_snd.continuousAt
      exact OnePoint.continuous_coe.continuousAt.comp
        ((Complex.continuous_exp.continuousAt.comp
            (continuous_fst.continuousAt (x := (w₀, OnePoint.some z₀)))).mul hcomp)
    rw [contMDiffAt_iff]
    refine ⟨hcont, ?_⟩
    rw [show Set.range ((𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) : ℂ × ℂ → ℂ × ℂ) = Set.univ by
      ext ⟨a, b⟩; simp [modelWithCornersSelf], contDiffWithinAt_univ]
    have hpt : (extChartAt (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) (w₀, OnePoint.some z₀)) (w₀, OnePoint.some z₀) =
        (w₀, z₀) := by
      simp [extChartAt, chartAt_sphere_coe, AN.RiemannSphere.chart0_apply]
    rw [hpt]
    have hcd : ContDiffAt ℂ ω (fun p : ℂ × ℂ => Complex.exp p.1 * p.2) (w₀, z₀) :=
      (Complex.contDiff_exp.comp contDiff_fst).contDiffAt.mul contDiffAt_snd
    refine hcd.congr_of_eventuallyEq ?_
    filter_upwards with ⟨w, z⟩
    simp only [Function.comp_apply, extChartAt_prod, PartialEquiv.prod_symm, PartialEquiv.prod_coe,
      extChartAt_coe, chartAt_sphere_coe, scaleMap_coe, modelWithCornersSelf_coe, id_eq]
    have h1 : (extChartAt 𝓘(ℂ, ℂ) w₀).symm w = w := rfl
    have h2 : (extChartAt 𝓘(ℂ, ℂ) (OnePoint.some z₀ : AN.RiemannSphere)).symm z = OnePoint.some z := by
      simp [extChartAt, chartAt_sphere_coe, AN.RiemannSphere.chart0_symm_apply]
    rw [h1, h2, scaleMap_coe, AN.RiemannSphere.chart0_apply, AN.RiemannSphere.toC_coe]
  | infty =>
    have hinv_cont : ContinuousAt
        (fun q : ℂ × AN.RiemannSphere =>
          AN.RiemannSphere.inv (scaleMap (Complex.exp q.1) (AN.RiemannSphere.inv q.2)))
        (w₀, OnePoint.some 0) := by
      have hev : (fun q : ℂ × AN.RiemannSphere =>
          AN.RiemannSphere.inv (scaleMap (Complex.exp q.1) (AN.RiemannSphere.inv q.2)))
          =ᶠ[𝓝 (w₀, OnePoint.some 0)]
          fun q => OnePoint.some ((Complex.exp q.1)⁻¹ * AN.RiemannSphere.toC q.2) := by
        filter_upwards [prod_mem_nhds univ_mem
          (OnePoint.isOpen_range_coe.mem_nhds ⟨0, rfl⟩)] with q hq
        obtain ⟨z, hz⟩ := hq.2
        rw [← hz]
        by_cases hz0 : z = 0
        · subst hz0
          rw [AN.RiemannSphere.inv_coe, if_pos rfl, scaleMap_infty, AN.RiemannSphere.inv_infty]
          show OnePoint.some 0 = OnePoint.some ((Complex.exp q.1)⁻¹ * 0)
          rw [mul_zero]
        · rw [AN.RiemannSphere.inv_coe, if_neg hz0, scaleMap_coe, AN.RiemannSphere.inv_coe,
            if_neg (mul_ne_zero (Complex.exp_ne_zero _) (inv_ne_zero hz0)),
            mul_inv, inv_inv]; rfl
      refine ContinuousAt.congr ?_ hev.symm
      have htoC : ContinuousAt AN.RiemannSphere.toC (OnePoint.some 0) := by
        have hc := (chartAt ℂ (OnePoint.some 0 : AN.RiemannSphere)).continuousAt
          (mem_chart_source ℂ _)
        rwa [chartAt_sphere_coe] at hc
      have hcomp : ContinuousAt (fun q : ℂ × AN.RiemannSphere => AN.RiemannSphere.toC q.2)
          (w₀, OnePoint.some 0) :=
        ContinuousAt.comp (g := AN.RiemannSphere.toC) (f := Prod.snd) htoC
          continuous_snd.continuousAt
      exact OnePoint.continuous_coe.continuousAt.comp
        (((Complex.continuous_exp.continuousAt.comp
            (continuous_fst.continuousAt (x := (w₀, OnePoint.some 0)))).inv₀
          (Complex.exp_ne_zero _)).mul hcomp)
    have hcont : ContinuousAt (fun q : ℂ × AN.RiemannSphere => scaleMap (Complex.exp q.1) q.2)
        (w₀, OnePoint.infty) := by
      have heq : (fun q : ℂ × AN.RiemannSphere => scaleMap (Complex.exp q.1) q.2) =
          fun q => AN.RiemannSphere.inv
            (AN.RiemannSphere.inv (scaleMap (Complex.exp q.1)
              (AN.RiemannSphere.inv (AN.RiemannSphere.inv q.2)))) := by
        funext ⟨w, x⟩; simp [AN.RiemannSphere.inv_inv]
      rw [heq]
      have hinv_c : Continuous AN.RiemannSphere.inv := AN.RiemannSphere.invHomeo.continuous
      have h1 : ContinuousAt (fun q : ℂ × AN.RiemannSphere => (q.1, AN.RiemannSphere.inv q.2))
          (w₀, OnePoint.infty) :=
        (continuous_fst.prod_mk (hinv_c.comp continuous_snd)).continuousAt
      have h2 : ContinuousAt
          (fun q : ℂ × AN.RiemannSphere =>
            AN.RiemannSphere.inv (scaleMap (Complex.exp q.1) (AN.RiemannSphere.inv q.2)))
          (w₀, AN.RiemannSphere.inv OnePoint.infty) := by
        simpa [AN.RiemannSphere.inv_infty] using hinv_cont
      exact hinv_c.continuousAt.comp (ContinuousAt.comp
        (g := fun q : ℂ × AN.RiemannSphere =>
          AN.RiemannSphere.inv (scaleMap (Complex.exp q.1) (AN.RiemannSphere.inv q.2)))
        (f := fun q : ℂ × AN.RiemannSphere => (q.1, AN.RiemannSphere.inv q.2)) h2 h1)
    rw [contMDiffAt_iff]
    refine ⟨hcont, ?_⟩
    rw [show Set.range ((𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) : ℂ × ℂ → ℂ × ℂ) = Set.univ by
      ext ⟨a, b⟩; simp [modelWithCornersSelf], contDiffWithinAt_univ]
    have hpt : (extChartAt (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) (w₀, (OnePoint.infty : AN.RiemannSphere)))
        (w₀, (OnePoint.infty : AN.RiemannSphere)) = (w₀, 0) := by
      simp [extChartAt, chartAt_sphere_infty, AN.RiemannSphere.chartInf_apply]
    rw [hpt]
    have hcd : ContDiffAt ℂ ω (fun p : ℂ × ℂ => (Complex.exp p.1)⁻¹ * p.2) (w₀, 0) :=
      ((Complex.contDiff_exp.comp contDiff_fst).contDiffAt.inv (Complex.exp_ne_zero _)).mul
        contDiffAt_snd
    refine hcd.congr_of_eventuallyEq ?_
    filter_upwards with ⟨w, z⟩
    simp only [Function.comp_apply, extChartAt_prod, PartialEquiv.prod_symm, PartialEquiv.prod_coe,
      extChartAt_coe, chartAt_sphere_infty, scaleMap_infty, modelWithCornersSelf_coe, id_eq,
      AN.RiemannSphere.chartInf_apply]
    have h1 : (extChartAt 𝓘(ℂ, ℂ) w₀).symm w = w := rfl
    have h2 : (extChartAt 𝓘(ℂ, ℂ) (OnePoint.infty : AN.RiemannSphere)).symm z =
        AN.RiemannSphere.inv (OnePoint.some z) := by
      simp [extChartAt, chartAt_sphere_infty, AN.RiemannSphere.chartInf_symm_apply]
    rw [h1, h2]
    exact toC_inv_scaleMap_inv z

/-- On a genus-1 compact connected Riemann surface with infinite automorphism group,
`automorphismFlow` produces a jointly `C^ω` 1-parameter group `Ψ : ℂ → M ≃ₘ^ω M` with
nonzero velocity at any point `x₀ : M`. -/
theorem exists_joint_flow_genusOne (M : Type) [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]
    (hg : Module.finrank ℚ (VFC.HQ 1 M) / 2 = 1)
    (hinf : Set.Infinite {e : M ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ M | ∀ s ∈ (∅ : Finset M), e s = s})
    (x₀ : M) :
    ∃ Ψ : ℂ → M ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ M,
      (∀ x, Ψ 0 x = x) ∧
      ContMDiff (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) 𝓘(ℂ, ℂ) ω (fun q : ℂ × M => Ψ q.1 q.2) ∧
      mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun w : ℂ => Ψ w x₀) 0 (1 : ℂ) ≠ 0 := by
  have hfr : Module.finrank ℚ (VFC.HQ 1 M) ≠ 0 := by omega
  obtain ⟨Φ, _, hΦsm, hΦt, hΦ0, hΦadd, _, t_ne, x_ne, hne⟩ :=
    automorphismFlow M ∅ (Or.inr hfr) hinf
  let Ψ : ℂ → M ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ M := fun w =>
    { toFun := Φ w
      invFun := Φ (-w)
      left_inv := fun x => by rw [← hΦadd, neg_add_cancel, hΦ0]
      right_inv := fun x => by rw [← hΦadd, add_neg_cancel, hΦ0]
      contMDiff_toFun := hΦsm w
      contMDiff_invFun := hΦsm (-w) }
  have hderiv_ne : ∀ x : M, mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun w : ℂ => Φ w x) 0 (1 : ℂ) ≠ 0 := by
    intro x h0
    have hconst : ∀ w : ℂ, Φ w x = x := by
      have hderiv_all : ∀ w : ℂ, mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun s : ℂ => Φ s x) w = 0 := by
        intro w
        have hcomp : (fun s : ℂ => Φ s x) = (Φ w) ∘ (fun s : ℂ => Φ (s - w) x) := by
          funext s; simp only [Function.comp_apply, ← hΦadd, add_sub_cancel]
        have hmd1 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (Φ w) (Φ (w - w) x) :=
          (hΦsm w).mdifferentiableAt (by simp)
        have hmd2 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun s : ℂ => Φ (s - w) x) w :=
          ((hΦt x).comp (contMDiff_id.sub contMDiff_const)).mdifferentiableAt (by simp)
        have hchain : mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun s : ℂ => Φ s x) w =
            (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (Φ w) (Φ (w - w) x)).comp
              (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun s : ℂ => Φ (s - w) x) w) := by
          rw [hcomp]; exact mfderiv_comp w hmd1 hmd2
        have hshift : mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun s : ℂ => Φ (s - w) x) w = 0 := by
          have hmd_sub : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun s : ℂ => s - w) w :=
            mdifferentiableAt_iff_differentiableAt.mpr
              (differentiableAt_id.sub (differentiableAt_const w))
          have hmc := mfderiv_comp (f := fun s : ℂ => s - w) (g := fun s : ℂ => Φ s x) w
            ((hΦt x).mdifferentiableAt (by simp)) hmd_sub
          change mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ((fun s : ℂ => Φ s x) ∘ (fun s : ℂ => s - w)) w = 0
          rw [hmc]
          have hL0 : mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun s : ℂ => Φ s x) (w - w) = 0 := by
            rw [sub_self]
            apply ContinuousLinearMap.ext; intro u
            let uc : ℂ := u
            have hu : u = uc • (1 : ℂ) := by simp [uc]
            rw [hu, map_smul, h0, smul_zero]; rfl
          rw [hL0, ContinuousLinearMap.zero_comp]
        rw [hchain, hshift, ContinuousLinearMap.comp_zero]
      have hloc : IsLocallyConstant (fun w : ℂ => Φ w x) := by
        rw [IsLocallyConstant.iff_eventually_eq]
        intro w
        have hchart : ∀ᶠ s in 𝓝 w, Φ s x ∈ (chartAt ℂ (Φ w x)).source :=
          (hΦt x).continuous.continuousAt.preimage_mem_nhds
            ((chartAt ℂ (Φ w x)).open_source.mem_nhds (mem_chart_source ℂ _))
        obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hchart
        have hfd : ∀ s ∈ Metric.ball w r, HasDerivAt (fun u => chartAt ℂ (Φ w x) (Φ u x)) 0 s := by
          intro s hs
          have h1 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (chartAt ℂ (Φ w x)) (Φ s x) :=
            ((contMDiffOn_chart (I := 𝓘(ℂ, ℂ)) (n := ω) (x := Φ w x)).contMDiffAt
              ((chartAt ℂ (Φ w x)).open_source.mem_nhds (hball s hs))).mdifferentiableAt (by simp)
          have h2 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun u => Φ u x) s :=
            (hΦt x).mdifferentiableAt (by simp)
          have hcomp := mfderiv_comp s h1 h2
          rw [hderiv_all s, ContinuousLinearMap.comp_zero] at hcomp
          have hdiff : DifferentiableAt ℂ (fun u => chartAt ℂ (Φ w x) (Φ u x)) s :=
            mdifferentiableAt_iff_differentiableAt.mp (h1.comp s h2)
          have hzero : fderiv ℂ (fun u => chartAt ℂ (Φ w x) (Φ u x)) s = 0 := by
            rw [← mfderiv_eq_fderiv]; exact hcomp
          have := hdiff.hasDerivAt
          rwa [← fderiv_deriv, hzero, ContinuousLinearMap.zero_apply] at this
        filter_upwards [Metric.ball_mem_nhds w hr] with s hs
        have heq := (convex_ball w r).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
          (fun u hu => ((hfd u hu).hasFDerivAt.restrictScalars ℝ).differentiableAt.differentiableWithinAt)
          (fun u hu => by
            rw [fderivWithin_of_isOpen Metric.isOpen_ball hu,
              ((hfd u hu).hasFDerivAt.restrictScalars ℝ).fderiv]
            ext v; simp)
          hs (Metric.mem_ball_self hr)
        exact (chartAt ℂ (Φ w x)).injOn (hball s hs) (mem_chart_source ℂ _) heq
      intro w
      rw [hloc.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ w) (mem_univ 0), hΦ0 x]
    have hfin := finite_fixing M {x} (by rw [hg, Finset.card_singleton]; omega)
    have hne_orbit : Set.Infinite (Set.range (fun w : ℂ => Ψ w)) := by
      by_contra hfin_r
      rw [Set.not_infinite] at hfin_r
      have hfin_orb : (Set.range (fun w : ℂ => Φ w x_ne)).Finite :=
        (hfin_r.image (fun e => e x_ne)).subset (by rintro _ ⟨w, rfl⟩; exact ⟨Ψ w, ⟨w, rfl⟩, rfl⟩)
      have hconn : IsConnected (Set.range (fun w : ℂ => Φ w x_ne)) := by
        rw [← Set.image_univ]
        exact isConnected_univ.image _ (hΦt x_ne).continuous.continuousOn
      have hcl1 : IsClosed ({x_ne} : Set M) := isClosed_singleton
      have hcl2 : IsClosed (Set.range (fun w : ℂ => Φ w x_ne) \ {x_ne}) :=
        (hfin_orb.subset diff_subset).isClosed
      have hcover : Set.range (fun w : ℂ => Φ w x_ne) ⊆
          {x_ne} ∪ (Set.range (fun w : ℂ => Φ w x_ne) \ {x_ne}) := fun y hy => by
        by_cases h : y = x_ne
        · exact Or.inl h
        · exact Or.inr ⟨hy, h⟩
      have hdisj : Set.range (fun w : ℂ => Φ w x_ne) ∩
          ({x_ne} ∩ (Set.range (fun w : ℂ => Φ w x_ne) \ {x_ne})) = ∅ := by
        ext y; simp
      rcases isPreconnected_iff_subset_of_disjoint_closed.mp hconn.isPreconnected
          _ _ hcl1 hcl2 hcover hdisj with h1 | h2
      · exact hne (h1 ⟨t_ne, rfl⟩)
      · exact (h2 ⟨0, hΦ0 x_ne⟩).2 rfl
    exact hne_orbit (hfin.subset (by
      rintro _ ⟨w, rfl⟩ s hs; rw [Finset.mem_singleton.mp hs]; exact hconst w))
  have hjoint : ContMDiff (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) 𝓘(ℂ, ℂ) ω (fun q : ℂ × M => Ψ q.1 q.2) := by
    intro ⟨w₀, y₀⟩
    let g : ℂ → ℂ := fun s => chartAt ℂ y₀ (Φ s y₀)
    have hg_cd : ContDiffAt ℂ ω g 0 := by
      have h1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (chartAt ℂ y₀) (Φ 0 y₀) := by
        rw [hΦ0]
        exact (contMDiffOn_chart (I := 𝓘(ℂ, ℂ)) (n := ω) (x := y₀)).contMDiffAt
          ((chartAt ℂ y₀).open_source.mem_nhds (mem_chart_source ℂ y₀))
      exact contMDiffAt_iff_contDiffAt.mp (h1.comp 0 (hΦt y₀ 0))
    have hg_dne : deriv g 0 ≠ 0 := by
      have hdg : deriv g 0 = mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun s : ℂ => Φ s y₀) 0 (1 : ℂ) := by
        rw [mfderiv, if_pos ((hΦt y₀ 0).mdifferentiableAt (by simp))]
        simp only [writtenInExtChartAt, extChartAt_self_eq, PartialEquiv.refl_symm,
          PartialEquiv.refl_coe, id_eq, modelWithCornersSelf_coe, range_id, fderivWithin_univ,
          extChartAt_coe, hΦ0]
        exact fderiv_deriv.symm
      rw [hdg]; exact hderiv_ne y₀
    have hsf : HasStrictFDerivAt g (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv g 0)) 0 :=
      (hg_cd.hasStrictDerivAt (by simp)).hasStrictFDerivAt
    let eL : ℂ ≃L[ℂ] ℂ := ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 (deriv g 0) hg_dne)
    have hsf' : HasStrictFDerivAt g (eL : ℂ →L[ℂ] ℂ) 0 := by
      have heq : ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv g 0) = (eL : ℂ →L[ℂ] ℂ) := by
        apply ContinuousLinearMap.ext; intro z; simp [eL, mul_comm]
      exact heq ▸ hsf
    let inv_g := hsf'.localInverse g eL 0
    have hinv_cd : ContDiffAt ℂ ω inv_g (g 0) := hg_cd.to_localInverse hsf'.hasFDerivAt (by simp)
    have hinv_eq : ∀ᶠ z in 𝓝 (g 0), g (inv_g z) = z := hsf'.eventually_right_inverse
    have hg0 : g 0 = chartAt ℂ y₀ y₀ := by simp [g, hΦ0]
    let ψ : M → ℂ := fun y => inv_g (chartAt ℂ y₀ y)
    have hψ_sm : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω ψ y₀ := by
      have hc : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (chartAt ℂ y₀) y₀ :=
        (contMDiffOn_chart (I := 𝓘(ℂ, ℂ)) (n := ω) (x := y₀)).contMDiffAt
          ((chartAt ℂ y₀).open_source.mem_nhds (mem_chart_source ℂ y₀))
      exact (contMDiffAt_iff_contDiffAt.mpr (hg0 ▸ hinv_cd)).comp y₀ hc
    have hψ_inv : ∀ᶠ y in 𝓝 y₀, Φ (ψ y) y₀ = y := by
      have hsrc1 : ∀ᶠ y in 𝓝 y₀, y ∈ (chartAt ℂ y₀).source :=
        (chartAt ℂ y₀).open_source.mem_nhds (mem_chart_source ℂ y₀)
      have hsrc2 : ∀ᶠ y in 𝓝 y₀, Φ (ψ y) y₀ ∈ (chartAt ℂ y₀).source := by
        have hψ0 : ψ y₀ = 0 := by
          dsimp only [ψ]; rw [← hg0]; exact hsf'.localInverse_apply_image
        have hcont : ContinuousAt (fun y => Φ (ψ y) y₀) y₀ :=
          (hΦt y₀ (ψ y₀)).continuousAt.comp hψ_sm.continuousAt
        have hval : Φ (ψ y₀) y₀ = y₀ := by rw [hψ0, hΦ0]
        have hmem : Φ (ψ y₀) y₀ ∈ (chartAt ℂ y₀).source := hval.symm ▸ mem_chart_source ℂ y₀
        exact hcont.preimage_mem_nhds ((chartAt ℂ y₀).open_source.mem_nhds hmem)
      have hrinv : ∀ᶠ y in 𝓝 y₀, g (ψ y) = chartAt ℂ y₀ y :=
        ((chartAt ℂ y₀).continuousAt (mem_chart_source ℂ y₀)).eventually (hg0 ▸ hinv_eq)
      filter_upwards [hsrc1, hsrc2, hrinv] with y hy1 hy2 hy3
      exact (chartAt ℂ y₀).injOn hy2 hy1 hy3
    have hev : (fun q : ℂ × M => Ψ q.1 q.2) =ᶠ[𝓝 (w₀, y₀)] fun q => Φ (q.1 + ψ q.2) y₀ := by
      filter_upwards [prod_mem_nhds univ_mem hψ_inv] with ⟨w, y⟩ ⟨_, hy⟩
      change Φ w y = Φ (w + ψ y) y₀
      rw [hΦadd, hy]
    refine ContMDiffAt.congr_of_eventuallyEq ?_ hev
    have h2 : ContMDiffAt (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) 𝓘(ℂ, ℂ) ω
        (fun q : ℂ × M => ψ q.2) (w₀, y₀) :=
      ContMDiffAt.comp (f := Prod.snd) (g := ψ) (w₀, y₀) hψ_sm contMDiffAt_snd
    have hsum : ContMDiffAt (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) 𝓘(ℂ, ℂ) ω
        (fun q : ℂ × M => q.1 + ψ q.2) (w₀, y₀) :=
      contMDiffAt_fst.add h2
    exact (hΦt y₀ _).comp (w₀, y₀) hsum
  exact ⟨Ψ, hΦ0, hjoint, hderiv_ne x₀⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Reg
