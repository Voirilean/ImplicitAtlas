import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Nonempty.Track.PertTermSmooth

/-!
# Chart-Level Perturbed Cauchy–Riemann PDE for Thickened Maps

Proves `thickened_chart_pde`: pulling back a thickened map `r` along `trivs i₀` into a smooth
chart `c` on `X` yields a smooth map `v_r` solving
`∂_y v_r - chartJ J c (v_r z) ∂_x v_r = rhsChart ... (z, v_r z)` on `ball 0 R₁`.
-/

noncomputable section
open Set Filter Metric
open scoped Topology Manifold ContDiff Classical Real
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.FibreChart
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.ChartPDE
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Nonempty.Track.PatchPullback
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Nonempty.Track.HolomorphicCompare
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Nonempty.Track.LocalTrivSmooth
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Nonempty.Track.PertTermSmooth

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Nonempty.Track.ThickenedChartPDE

variable {g n : ℕ} {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : ClosedSymplectic E X}
  {atlas : ThickeningAtlas} {J : TameJ M} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}

set_option maxHeartbeats 800000 in
/-- Pulling back a thickened map `r` along `trivs i₀` into a smooth chart `c` on `X` yields a
smooth map `v_r` solving `∂_y v_r - chartJ J c (v_r z) ∂_x v_r = rhsChart ... (z, v_r z)`
on `ball 0 R₁`. -/
theorem thickened_chart_pde
    {a : StableThickened J β α} (pd : ∀ i : ι, PatchData α a i) (i₀ : ι)
    {p_i : ∀ i : ι, (pd i).Q.T} (trivs : ∀ i : ι, LocalFibreTriv (pd i).Q (pd i).b₀ (p_i i))
    (c : PartialHomeomorph X E)
    (hc : letI := J.ac.manifold; c ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X)
    (r : StableThickened J β α)
    (b_i : ∀ i : ι, (pd i).Q.B)
    (hb_U : ∀ i : ι, b_i i ∈ (trivs i).U_B)
    (hb_tgt : ∀ i : ι, b_i i ∈ (pd i).f.target)
    (hb_cb : ∀ i : ι, b_i i ∈ (chartAt (BaseModel g (n + (α i).r)) (pd i).b₀).source)
    (κ_i : ∀ i : ι, MarkedCurve.Iso r.val.domain
      (dropAux (n := n) (r := (α i).r) ((pd i).Q.obj (b_i i)).val))
    (hκ_i : ∀ i x, (pd i).u (r.val.φ i x) = ((pd i).Q.realise (b_i i) ((κ_i i).hom x)).val)
    (hφ_src : ∀ i x, r.val.φ i x ∈ (pd i).u.source)
    {R₁ : ℝ} (hR₁_le : R₁ ≤ (trivs i₀).R)
    (hmaps_c : ∀ (z : ℂ) (hz : z ∈ ball (0 : ℂ) R₁),
      r.val.u (domPt pd i₀ (trivs i₀) r (b_i i₀) (hb_U i₀) (κ_i i₀) z
        (Metric.ball_subset_ball hR₁_le hz)) ∈ c.source)
    (hmaps_i : ∀ (i : ι) (z : ℂ) (hz : z ∈ ball (0 : ℂ) R₁),
      (pd i).u (r.val.φ i (domPt pd i₀ (trivs i₀) r (b_i i₀) (hb_U i₀) (κ_i i₀) z
        (Metric.ball_subset_ball hR₁_le hz))) ∈ (trivs i).W_T) :
    let v_r : ℂ → E := fun z =>
      if hz : z ∈ ball (0 : ℂ) (trivs i₀).R then
        c (r.val.u (domPt pd i₀ (trivs i₀) r (b_i i₀) (hb_U i₀) (κ_i i₀) z hz))
      else 0
    let g_i : ∀ i : ι, ℂ → ℂ := fun i z =>
      if hz : z ∈ ball (0 : ℂ) (trivs i₀).R then
        (trivs i).coord ((pd i).u (r.val.φ i (domPt pd i₀ (trivs i₀) r (b_i i₀) (hb_U i₀) (κ_i i₀) z hz)))
      else 0
    let F_r : ℂ × E → E := rhsChart pd trivs c b_i g_i r.val.param
    ContDiffOn ℝ ∞ v_r (ball 0 R₁) ∧
    ContDiffOn ℝ ∞ F_r (ball 0 R₁ ×ˢ c.target) ∧
    (∀ z ∈ ball (0 : ℂ) R₁,
      fderiv ℝ v_r z Complex.I - chartJ J c (v_r z) (fderiv ℝ v_r z 1) = F_r (z, v_r z)) ∧
    (∃ η₀ : ℂ → r.val.domain.curve.surface.carrier,
      (∀ (z : ℂ) (hz : z ∈ ball (0 : ℂ) (trivs i₀).R),
        r.val.domain.curve.ν (η₀ z) = domPt pd i₀ (trivs i₀) r (b_i i₀) (hb_U i₀) (κ_i i₀) z hz) ∧
      ∀ z ∈ ball (0 : ℂ) R₁,
        fderiv ℝ v_r z =
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (r.val.u (r.val.domain.curve.ν (η₀ z)))).comp
            ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (r.val.u ∘ r.val.domain.curve.ν) (η₀ z)).comp
              (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) η₀ z)) ∧
        Function.Surjective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) η₀ z)) := by
  letI := J.ac.manifold
  letI : FiniteDimensional ℝ E := J.ac.finite
  let v_r : ℂ → E := fun z =>
    if hz : z ∈ ball (0 : ℂ) (trivs i₀).R then
      c (r.val.u (domPt pd i₀ (trivs i₀) r (b_i i₀) (hb_U i₀) (κ_i i₀) z hz))
    else 0
  let g_i : ∀ i : ι, ℂ → ℂ := fun i z =>
    if hz : z ∈ ball (0 : ℂ) (trivs i₀).R then
      (trivs i).coord ((pd i).u (r.val.φ i (domPt pd i₀ (trivs i₀) r (b_i i₀) (hb_U i₀) (κ_i i₀) z hz)))
    else 0
  -- Obtain holomorphic lift η₀ and holomorphicity of each g_i
  have htr : ∀ i : ι, DifferentiableOn ℂ (g_i i) (ball (0 : ℂ) R₁) := fun i =>
    (transition_holomorphic pd i₀ i (trivs i₀) (trivs i) r (hb_U i₀) (hb_U i) (κ_i i₀) (κ_i i)
      (hκ_i i) hR₁_le (hmaps_i i)).1
  obtain ⟨_, η₀, hη₀_hol, hη₀_surj, hη₀_ν⟩ :=
    transition_holomorphic pd i₀ i₀ (trivs i₀) (trivs i₀) r (hb_U i₀) (hb_U i₀) (κ_i i₀) (κ_i i₀)
      (hκ_i i₀) hR₁_le (hmaps_i i₀)
  -- Smoothness of v_r
  have hη₀_real : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ η₀ (ball (0 : ℂ) R₁) := by
    intro z hz
    have h1 := (contMDiffAt_iff.mp (hη₀_hol.contMDiffAt (isOpen_ball.mem_nhds
      (Metric.ball_subset_ball hR₁_le hz)))).2
    have h2 : ContDiffAt ℝ ∞ (writtenInExtChartAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) z η₀) z := by
      have hc : ContDiffAt ℂ ω (writtenInExtChartAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) z η₀) z := by
        simpa [modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ,
          extChartAt_model_space_eq_id] using h1
      exact (hc.of_le (by simp)).restrict_scalars ℝ
    exact (contMDiffAt_iff.mpr ⟨(hη₀_hol.contMDiffAt (isOpen_ball.mem_nhds
      (Metric.ball_subset_ball hR₁_le hz))).continuousAt, by
      simpa [modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ,
        extChartAt_model_space_eq_id] using h2.contDiffWithinAt⟩).contMDiffWithinAt
  have hc_sm : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c c.source := contMDiffOn_of_mem_maximalAtlas hc
  let v' : ℂ → E := fun z => c (r.val.u (r.val.domain.curve.ν (η₀ z)))
  have hv_eq : ∀ z ∈ ball (0 : ℂ) R₁, v_r z = v' z := fun z hz => by
    have hz' : z ∈ ball (0 : ℂ) (trivs i₀).R := Metric.ball_subset_ball hR₁_le hz
    simp only [v_r, v', dif_pos hz', hη₀_ν z hz']
  have hv'_maps : Set.MapsTo (fun z => r.val.u (r.val.domain.curve.ν (η₀ z))) (ball 0 R₁) c.source :=
    fun z hz => by dsimp only; rw [hη₀_ν z (Metric.ball_subset_ball hR₁_le hz)]; exact hmaps_c z hz
  have hv_sm : ContDiffOn ℝ ∞ v_r (ball 0 R₁) :=
    (contMDiffOn_iff_contDiffOn.mp (hc_sm.comp (r.val.smooth.comp_contMDiffOn hη₀_real) hv'_maps)).congr
      hv_eq
  -- Smoothness of F_r = rhsChart
  have hF_sm : ContDiffOn ℝ ∞ (rhsChart pd trivs c b_i g_i r.val.param) (ball 0 R₁ ×ˢ c.target) := by
    unfold rhsChart
    refine ContDiffOn.sum fun i _ => ?_
    have hgi_cd : ContDiffOn ℝ ∞ (g_i i) (ball 0 R₁) :=
      ((htr i).contDiffOn isOpen_ball).restrict_scalars ℝ
    have hdgi_cd : ContDiffOn ℝ ∞ (deriv (g_i i)) (ball 0 R₁) :=
      (((htr i).contDiffOn isOpen_ball (n := ω)).deriv_of_isOpen isOpen_ball (m := ∞) (by simp)).restrict_scalars ℝ
    have harg : ContDiffOn ℝ ∞
        (fun q : ℂ × E => ((chartAt (BaseModel g (n + (α i).r)) (pd i).b₀) (b_i i),
          g_i i q.1, deriv (g_i i) q.1, q.2)) (ball 0 R₁ ×ˢ c.target) :=
      contDiffOn_const.prod ((hgi_cd.comp contDiffOn_fst (fun q hq => hq.1)).prod
        ((hdgi_cd.comp contDiffOn_fst (fun q hq => hq.1)).prod contDiffOn_snd))
    refine (pertTerm_contDiffOn pd i (trivs i) c hc (r.val.param i)).comp harg ?_
    intro q hq
    have hz' : q.1 ∈ ball (0 : ℂ) (trivs i₀).R := Metric.ball_subset_ball hR₁_le hq.1
    refine ⟨⟨(chartAt (BaseModel g (n + (α i).r)) (pd i).b₀).map_source (hb_cb i), ?_⟩, ?_, trivial, hq.2⟩
    · simp only [mem_preimage, (chartAt (BaseModel g (n + (α i).r)) (pd i).b₀).left_inv (hb_cb i)]
      exact ⟨hb_U i, hb_tgt i⟩
    · simp only [g_i, dif_pos hz']
      exact (trivs i).W_T_coord _ (hmaps_i i q.1 hq.1)
  -- Chain rule for fderiv ℝ v_r
  have hfderiv_eq : ∀ z ∈ ball (0 : ℂ) R₁,
      fderiv ℝ v_r z =
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (r.val.u (r.val.domain.curve.ν (η₀ z)))).comp
          ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (r.val.u ∘ r.val.domain.curve.ν) (η₀ z)).comp
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) η₀ z)) := by
    intro z hz
    have hev : v_r =ᶠ[𝓝 z] v' := Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) hv_eq
    rw [hev.fderiv_eq, ← mfderiv_eq_fderiv]
    have hmd_η : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) η₀ z :=
      (hη₀_real.mdifferentiableOn (by simp)).mdifferentiableAt (isOpen_ball.mem_nhds hz)
    have hmd_u : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (r.val.u ∘ r.val.domain.curve.ν) (η₀ z) :=
      r.val.smooth.mdifferentiableAt (by simp)
    have hmd_c : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) c (r.val.u (r.val.domain.curve.ν (η₀ z))) :=
      (hc_sm.mdifferentiableOn (by simp)).mdifferentiableAt (c.open_source.mem_nhds (hv'_maps hz))
    change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (c ∘ (r.val.u ∘ r.val.domain.curve.ν) ∘ η₀) z = _
    rw [mfderiv_comp z hmd_c (hmd_u.comp z hmd_η), mfderiv_comp z hmd_u hmd_η]
    rfl
  refine ⟨hv_sm, hF_sm, ?_, ⟨η₀, hη₀_ν, fun z hz => ⟨hfderiv_eq z hz, hη₀_surj z (Metric.ball_subset_ball hR₁_le hz)⟩⟩⟩
  -- Pointwise PDE verification
  intro z hz
  have hz' : z ∈ ball (0 : ℂ) (trivs i₀).R := Metric.ball_subset_ball hR₁_le hz
  have hmem_src : r.val.u (r.val.domain.curve.ν (η₀ z)) ∈ c.source := hv'_maps hz
  have hv_val : v_r z = c (r.val.u (r.val.domain.curve.ν (η₀ z))) := hv_eq z hz
  have hsymm_v : c.symm (v_r z) = r.val.u (r.val.domain.curve.ν (η₀ z)) := by
    rw [hv_val, c.left_inv hmem_src]
  have hη₀_at : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω η₀ z :=
    hη₀_hol.contMDiffAt (isOpen_ball.mem_nhds hz')
  have hdη₀_I : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) η₀ z (Complex.I : ℂ) =
      r.val.domain.curve.surface.j (η₀ z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) η₀ z (1 : ℂ)) := by
    have hcd : ContDiffAt ℂ ω (writtenInExtChartAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) z η₀) z := by
      have h := (contMDiffAt_iff.mp hη₀_at).2
      simpa [modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ,
        extChartAt_model_space_eq_id] using h
    have hdc := hcd.differentiableAt (by simp)
    have hmd_r : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) η₀ z :=
      (hη₀_real.mdifferentiableOn (by simp)).mdifferentiableAt (isOpen_ball.mem_nhds hz)
    have hmf : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) η₀ z =
        (fderiv ℂ (writtenInExtChartAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) z η₀) z).restrictScalars ℝ := by
      rw [mfderiv, if_pos hmd_r]
      simpa [modelWithCornersSelf_coe, range_id, fderivWithin_univ,
        extChartAt_model_space_eq_id] using (hdc.hasFDerivAt.restrictScalars ℝ).fderiv
    have h1 := congrArg (fun L : ℂ →L[ℝ] ℂ => L Complex.I) hmf
    have h2 := congrArg (fun L : ℂ →L[ℝ] ℂ => L (1 : ℂ)) hmf
    dsimp only at h1 h2
    let vI : ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) η₀ z (Complex.I : ℂ)
    let v1 : ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) η₀ z (1 : ℂ)
    change vI = Complex.I • v1
    change vI = _ at h1
    change v1 = _ at h2
    rw [h1, h2]
    change (fderiv ℂ (writtenInExtChartAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) z η₀) z) (Complex.I : ℂ) =
      Complex.I • (fderiv ℂ (writtenInExtChartAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) z η₀) z) (1 : ℂ)
    have hI : (Complex.I : ℂ) = Complex.I • (1 : ℂ) := by simp
    conv_lhs => rw [hI]
    exact map_smul _ Complex.I (1 : ℂ)
  -- Evaluate r.val.equation at (η₀ z, mfderiv η₀ z 1)
  have heq_pt : normalizedDbar J r.val.domain.curve.surface r.val.domain.curve.ν r.val.u
      (η₀ z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) η₀ z (1 : ℂ)) +
      ∑ i : ι, (α i).pulledForm r.val.domain r.val.u (r.val.φ i) (r.val.param i)
        (η₀ z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) η₀ z (1 : ℂ)) = 0 := by
    have h := congrFun (congrFun r.val.equation (η₀ z)) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) η₀ z (1 : ℂ))
    simpa [GW.residual, ThickeningDatum.pulled, Finset.sum_apply] using h
  let du : TangentSpace 𝓘(ℝ, ℂ) (η₀ z) →L[ℝ] TangentSpace 𝓘(ℝ, E) (r.val.u (r.val.domain.curve.ν (η₀ z))) :=
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (r.val.u ∘ r.val.domain.curve.ν) (η₀ z)
  let dη1 := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) η₀ z (1 : ℂ)
  let dηI := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) η₀ z (Complex.I : ℂ)
  let S_lam := ∑ i : ι, (α i).pulledForm r.val.domain r.val.u (r.val.φ i) (r.val.param i) (η₀ z) dη1
  have hcr : du dηI - J.ac.endo (r.val.u (r.val.domain.curve.ν (η₀ z))) (du dη1) =
      (2 : ℝ) • J.ac.endo (r.val.u (r.val.domain.curve.ν (η₀ z))) S_lam := by
    have h1 : (1 / 2 : ℝ) • (du dη1 + J.ac.endo (r.val.u (r.val.domain.curve.ν (η₀ z))) (du dηI)) +
        S_lam = 0 := by
      simpa [normalizedDbar, curveDbar, AN.antilinearPart, hdη₀_I, du, dη1, dηI, S_lam] using heq_pt
    have h2 : du dη1 + J.ac.endo (r.val.u (r.val.domain.curve.ν (η₀ z))) (du dηI) = -((2 : ℝ) • S_lam) := by
      have h3 := congrArg (fun v => (2 : ℝ) • v) h1
      simp only [smul_add, smul_smul, smul_zero] at h3
      norm_num at h3
      exact eq_neg_of_add_eq_zero_left h3
    have h3 := congrArg (J.ac.endo (r.val.u (r.val.domain.curve.ν (η₀ z)))) h2
    rw [map_add, J.ac.sq, map_neg, map_smul] at h3
    have h4 := congrArg Neg.neg h3
    simp only [neg_add, neg_neg] at h4
    rw [sub_eq_add_neg, add_comm]
    exact h4
  -- Push forward hcr by mfderiv c
  have hcomp_s : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm (v_r z) ∘L
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (r.val.u (r.val.domain.curve.ν (η₀ z))) =
      ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) (r.val.u (r.val.domain.curve.ν (η₀ z)))) := by
    have hmd_c : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) c (r.val.u (r.val.domain.curve.ν (η₀ z))) :=
      (hc_sm.mdifferentiableOn (by simp)).mdifferentiableAt (c.open_source.mem_nhds hmem_src)
    have hmd_cs : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm (c (r.val.u (r.val.domain.curve.ν (η₀ z)))) :=
      ((contMDiffOn_symm_of_mem_maximalAtlas hc).mdifferentiableOn (by simp)).mdifferentiableAt
        (c.open_target.mem_nhds (c.map_source hmem_src))
    have hev : (c.symm ∘ c) =ᶠ[𝓝 (r.val.u (r.val.domain.curve.ν (η₀ z)))] id :=
      Filter.eventually_of_mem (c.open_source.mem_nhds hmem_src) (fun x hx => c.left_inv hx)
    rw [hv_val, ← mfderiv_comp (r.val.u (r.val.domain.curve.ν (η₀ z))) hmd_cs hmd_c]
    simpa [mfderiv_id] using hev.mfderiv_eq (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E))
  have hJ_push : ∀ w : TangentSpace 𝓘(ℝ, E) (r.val.u (r.val.domain.curve.ν (η₀ z))),
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (r.val.u (r.val.domain.curve.ν (η₀ z)))
        (J.ac.endo (r.val.u (r.val.domain.curve.ν (η₀ z))) w) =
      chartJ J c (v_r z) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (r.val.u (r.val.domain.curve.ν (η₀ z))) w) := by
    intro w
    change _ = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (c.symm (v_r z))
      (J.ac.endo (c.symm (v_r z))
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm (v_r z)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (r.val.u (r.val.domain.curve.ν (η₀ z))) w)))
    have hcancel := congrArg (fun L : TangentSpace 𝓘(ℝ, E) _ →L[ℝ] _ => L w) hcomp_s
    change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm (v_r z)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (r.val.u (r.val.domain.curve.ν (η₀ z))) w) = w at hcancel
    rw [hcancel]
    have hsymm_v' : c.symm (v_r z) = r.val.u (r.val.domain.curve.ν (η₀ z)) := hsymm_v
    revert hsymm_v'
    generalize c.symm (v_r z) = x_pt
    rintro rfl
    rfl
  have hlhs : fderiv ℝ v_r z Complex.I - chartJ J c (v_r z) (fderiv ℝ v_r z 1) =
      (2 : ℝ) • chartJ J c (v_r z)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (r.val.u (r.val.domain.curve.ν (η₀ z))) S_lam) := by
    have hfdI := congrArg (fun L : ℂ →L[ℝ] E => L Complex.I) (hfderiv_eq z hz)
    have hfd1 := congrArg (fun L : ℂ →L[ℝ] E => L 1) (hfderiv_eq z hz)
    dsimp only at hfdI hfd1
    rw [hfdI, hfd1]
    let dI : E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (r.val.u (r.val.domain.curve.ν (η₀ z))) (du dηI)
    let d1 : E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (r.val.u (r.val.domain.curve.ν (η₀ z))) (du dη1)
    have hsub : dI - chartJ J c (v_r z) d1 =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (r.val.u (r.val.domain.curve.ν (η₀ z)))
          (du dηI - J.ac.endo (r.val.u (r.val.domain.curve.ν (η₀ z))) (du dη1)) := by
      rw [map_sub, hJ_push (du dη1)]
    change dI - chartJ J c (v_r z) d1 = _
    rw [hsub, hcr, map_smul, hJ_push S_lam]
  rw [hlhs]
  simp only [S_lam, map_sum, Finset.smul_sum, rhsChart]
  refine Finset.sum_congr rfl fun i _ => ?_
  -- Match i-th pulledForm term with pertTerm
  have hcb_inv : (chartAt (BaseModel g (n + (α i).r)) (pd i).b₀).symm
      ((chartAt (BaseModel g (n + (α i).r)) (pd i).b₀) (b_i i)) = b_i i :=
    (chartAt (BaseModel g (n + (α i).r)) (pd i).b₀).left_inv (hb_cb i)
  have hφ_ev : (fun w => r.val.φ i (r.val.domain.curve.ν (η₀ w))) =ᶠ[𝓝 z]
      (fun w => (pd i).u.symm ((trivs i).Φ (b_i i, g_i i w))) := by
    refine Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw => ?_
    have hw' : w ∈ ball (0 : ℂ) (trivs i₀).R := Metric.ball_subset_ball hR₁_le hw
    dsimp only
    rw [hη₀_ν w hw']
    have hwt := hmaps_i i w hw
    have hproj_w : (pd i).Q.F.proj ((pd i).u (r.val.φ i (domPt pd i₀ (trivs i₀) r (b_i i₀) (hb_U i₀) (κ_i i₀) w hw'))) = b_i i := by
      rw [hκ_i i]
      exact ((pd i).Q.realise (b_i i) ((κ_i i).hom _)).property
    have hΦ_eq : (trivs i).Φ (b_i i, g_i i w) =
        (pd i).u (r.val.φ i (domPt pd i₀ (trivs i₀) r (b_i i₀) (hb_U i₀) (κ_i i₀) w hw')) := by
      simp only [g_i, dif_pos hw']
      rw [← hproj_w, (trivs i).Φ_coord _ hwt]
    rw [hΦ_eq, (pd i).u.left_inv (hφ_src i _)]
  have hpt_eq : r.val.φ i (r.val.domain.curve.ν (η₀ z)) = (pd i).u.symm ((trivs i).Φ (b_i i, g_i i z)) :=
    hφ_ev.eq_of_nhds
  let IT := 𝓘(ℝ, TotalModel g (n + (α i).r))
  have hmd_φ : MDifferentiableAt 𝓘(ℝ, ℂ) IT (fun ζ => r.val.φ i (r.val.domain.curve.ν ζ)) (η₀ z) :=
    (r.val.identifies i).contMDiff_comp.mdifferentiableAt (by simp)
  have hmd_η : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) η₀ z :=
    (hη₀_real.mdifferentiableOn (by simp)).mdifferentiableAt (isOpen_ball.mem_nhds hz)
  have hmd_gi : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (g_i i) z := by
    have hd := ((htr i).differentiableAt (isOpen_ball.mem_nhds hz)).restrictScalars ℝ
    exact hd.mdifferentiableAt
  have hgi_mem : g_i i z ∈ ball (0 : ℂ) (trivs i).R := by
    simp only [g_i, dif_pos hz']; exact (trivs i).W_T_coord _ (hmaps_i i z hz)
  have hmd_uΦ : MDifferentiableAt 𝓘(ℝ, ℂ) IT (fun w => (pd i).u.symm ((trivs i).Φ (b_i i, w))) (g_i i z) := by
    have hΦ_sm : ContMDiffAt 𝓘(ℝ, ℂ) IT ∞ (fun w => (trivs i).Φ (b_i i, w)) (g_i i z) :=
      ((LocalFibreTriv.Φ_contMDiffOn_real (trivs i)).comp (contMDiffOn_const.prod_mk contMDiffOn_id)
        (fun w hw => ⟨hb_U i, hw⟩)).contMDiffAt (isOpen_ball.mem_nhds hgi_mem)
    have hqtgt : (trivs i).Φ (b_i i, g_i i z) ∈ (pd i).u.target := by
      rw [(pd i).hu_tgt, mem_preimage, (trivs i).Φ_proj _ (hb_U i) _ hgi_mem]; exact hb_tgt i
    have hus_sm : MDifferentiableAt IT IT (pd i).u.symm ((trivs i).Φ (b_i i, g_i i z)) :=
      ((pd i).hu_symm_smooth.mdifferentiableOn (by simp)).mdifferentiableAt
        ((pd i).u.open_target.mem_nhds hqtgt)
    exact hus_sm.comp (g_i i z) (hΦ_sm.mdifferentiableAt (by simp))
  have hv_eq : mfderiv 𝓘(ℝ, ℂ) IT (fun ζ => r.val.φ i (r.val.domain.curve.ν ζ)) (η₀ z) dη1 =
      mfderiv 𝓘(ℝ, ℂ) IT (fun w => (pd i).u.symm ((trivs i).Φ (b_i i, w))) (g_i i z) (deriv (g_i i) z : ℂ) := by
    have h1 : mfderiv 𝓘(ℝ, ℂ) IT ((fun ζ => r.val.φ i (r.val.domain.curve.ν ζ)) ∘ η₀) z =
        mfderiv 𝓘(ℝ, ℂ) IT ((fun w => (pd i).u.symm ((trivs i).Φ (b_i i, w))) ∘ g_i i) z :=
      hφ_ev.mfderiv_eq (I := 𝓘(ℝ, ℂ)) (I' := IT)
    rw [mfderiv_comp z hmd_φ hmd_η, mfderiv_comp z hmd_uΦ hmd_gi] at h1
    have h2 := congrArg (fun L : TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] _ => L (1 : ℂ)) h1
    have hdg : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (g_i i) z (1 : ℂ) = (deriv (g_i i) z : ℂ) := by
      rw [mfderiv_eq_fderiv]
      have hd := (htr i).differentiableAt (isOpen_ball.mem_nhds hz)
      have hfd := (hd.hasFDerivAt.restrictScalars ℝ).fderiv
      rw [hfd]
      change fderiv ℂ (g_i i) z (1 : ℂ) = deriv (g_i i) z
      rw [hd.hasDerivAt.hasFDerivAt.fderiv]
      simp [ContinuousLinearMap.smulRight_apply]
    change mfderiv 𝓘(ℝ, ℂ) IT (fun ζ => r.val.φ i (r.val.domain.curve.ν ζ)) (η₀ z) dη1 =
      mfderiv 𝓘(ℝ, ℂ) IT (fun w => (pd i).u.symm ((trivs i).Φ (b_i i, w))) (g_i i z)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (g_i i) z (1 : ℂ)) at h2
    rw [hdg] at h2
    exact h2
  have hreg : (pd i).u.symm ((trivs i).Φ (b_i i, g_i i z)) ∈ (α i).family.regular :=
    PatchData.u_symm_mem_regular (pd i) (trivs i) ((trivs i).Φ_mem _ (hb_U i) _ hgi_mem)
      (by rw [(pd i).hu_tgt, mem_preimage, (trivs i).Φ_proj _ (hb_U i) _ hgi_mem]; exact hb_tgt i)
  have hvert := PatchData.u_symm_Φ_deriv_vertical (pd i) (trivs i) (hb_U i) (hb_tgt i) hgi_mem (deriv (g_i i) z)
  let dgi : ℂ := deriv (g_i i) z
  have hpert_aux : ∀ (b_cur : (pd i).Q.B) (x_cur : X),
      b_cur = b_i i → x_cur = r.val.u (r.val.domain.curve.ν (η₀ z)) →
      (if h : (pd i).u.symm ((trivs i).Φ (b_cur, g_i i z)) ∈ (α i).family.regular ∧
          mfderiv 𝓘(ℝ, ℂ) IT (fun w => (pd i).u.symm ((trivs i).Φ (b_cur, w))) (g_i i z) dgi ∈
            (α i).family.vertical ((pd i).u.symm ((trivs i).Φ (b_cur, g_i i z))) then
        (2 : ℝ) • chartJ J c (v_r z)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c x_cur
            ((α i).lam (r.val.param i) ((α i).family.atRegular _ h.1) x_cur ⟨_, h.2⟩))
       else 0) =
      (2 : ℝ) • chartJ J c (v_r z)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (r.val.u (r.val.domain.curve.ν (η₀ z)))
          ((α i).lam (r.val.param i)
            ((α i).family.atRegular ((pd i).u.symm ((trivs i).Φ (b_i i, g_i i z))) hreg)
            (r.val.u (r.val.domain.curve.ν (η₀ z)))
            ⟨mfderiv 𝓘(ℝ, ℂ) IT (fun w => (pd i).u.symm ((trivs i).Φ (b_i i, w))) (g_i i z)
              dgi, hvert⟩)) := by
    rintro _ _ rfl rfl
    rw [dif_pos ⟨hreg, hvert⟩]
  have hpert_eq : pertTerm pd i (trivs i) c (r.val.param i)
      ((chartAt (BaseModel g (n + (α i).r)) (pd i).b₀) (b_i i), g_i i z, dgi, v_r z) =
      (2 : ℝ) • chartJ J c (v_r z)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (r.val.u (r.val.domain.curve.ν (η₀ z)))
          ((α i).lam (r.val.param i)
            ((α i).family.atRegular ((pd i).u.symm ((trivs i).Φ (b_i i, g_i i z))) hreg)
            (r.val.u (r.val.domain.curve.ν (η₀ z)))
            ⟨mfderiv 𝓘(ℝ, ℂ) IT (fun w => (pd i).u.symm ((trivs i).Φ (b_i i, w))) (g_i i z)
              dgi, hvert⟩)) :=
    hpert_aux _ _ hcb_inv hsymm_v
  change (2 : ℝ) • chartJ J c (v_r z)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (r.val.u (r.val.domain.curve.ν (η₀ z)))
        ((α i).pulledForm r.val.domain r.val.u (r.val.φ i) (r.val.param i) (η₀ z) dη1)) =
    pertTerm pd i (trivs i) c (r.val.param i)
      ((chartAt (BaseModel g (n + (α i).r)) (pd i).b₀) (b_i i), g_i i z, dgi, v_r z)
  rw [hpert_eq]
  unfold ThickeningDatum.pulledForm
  dsimp only
  have hreg' : r.val.φ i (r.val.domain.curve.ν (η₀ z)) ∈ (α i).family.regular := hpt_eq.symm ▸ hreg
  have hvert' : mfderiv 𝓘(ℝ, ℂ) IT (fun ζ => r.val.φ i (r.val.domain.curve.ν ζ)) (η₀ z) dη1 ∈
      (α i).family.vertical (r.val.φ i (r.val.domain.curve.ν (η₀ z))) := by
    rw [hv_eq, hpt_eq]; exact hvert
  rw [dif_pos ⟨hreg', hvert'⟩]
  have hlam_eq : ∀ (p₁ p₂ : (α i).C)
      (h₁ : p₁ ∈ (α i).family.regular) (h₂ : p₂ ∈ (α i).family.regular)
      (v₁ v₂ : TotalModel g (n + (α i).r))
      (hv₁ : v₁ ∈ (α i).family.vertical p₁) (hv₂ : v₂ ∈ (α i).family.vertical p₂),
      p₁ = p₂ → v₁ = v₂ →
      (α i).lam (r.val.param i) ((α i).family.atRegular p₁ h₁)
        (r.val.u (r.val.domain.curve.ν (η₀ z))) ⟨v₁, hv₁⟩ =
      (α i).lam (r.val.param i) ((α i).family.atRegular p₂ h₂)
        (r.val.u (r.val.domain.curve.ν (η₀ z))) ⟨v₂, hv₂⟩ := by
    rintro p₁ _ h₁ h₂ v₁ _ hv₁ hv₂ rfl rfl
    rfl
  exact congrArg (fun w => (2 : ℝ) • chartJ J c (v_r z)
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (r.val.u (r.val.domain.curve.ν (η₀ z))) w))
    (hlam_eq _ _ hreg' hreg _ _ hvert' hvert hpt_eq hv_eq)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Nonempty.Track.ThickenedChartPDE
end
