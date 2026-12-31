import ImplicitAtlas.Specs.Full.GW.SliceHomeoBwdStages
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.FibreChart

/-!
# Chart-Level J-Holomorphic PDE and Hausdorff-to-C⁰ Convergence

Expresses `J` in a smooth chart `c : PartialHomeomorph X E`, proves smoothness and `J² = -1` of
`chartJ J c`, pulls back a `J`-holomorphic map `u : Q.F.fibre b → X` along a `LocalFibreTriv` into
`c` to satisfy `∂_y v - chartJ J c (v z) ∂_x v = 0`, and proves that Hausdorff-close graphs in
`Q.T × X` yield uniform `C⁰`-closeness of chart representatives on compact subdiscs.
-/

noncomputable section
open Set Filter Metric
open scoped Topology Manifold ContDiff Classical
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.FibreChart

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.ChartPDE

section ChartJ

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : ClosedSymplectic E X}

/-- The almost-complex structure `J` expressed in a smooth chart `c : PartialHomeomorph X E`. -/
def chartJ (J : TameJ M) (c : PartialHomeomorph X E) (y : E) : E →L[ℝ] E :=
  (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (c.symm y)).comp
    ((J.ac.endo (c.symm y)).comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm y))

lemma chartJ_sq (J : TameJ M) (c : PartialHomeomorph X E)
    (hc : letI := J.ac.manifold; c ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X)
    {y : E} (hy : y ∈ c.target) (w : E) :
    chartJ J c y (chartJ J c y w) = -w := by
  letI := J.ac.manifold
  have hc_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) c (c.symm y) :=
    ((contMDiffOn_of_mem_maximalAtlas hc).mdifferentiableOn (by simp)).mdifferentiableAt
      (c.open_source.mem_nhds (c.map_target hy))
  have hcs_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm y :=
    ((contMDiffOn_symm_of_mem_maximalAtlas hc).mdifferentiableOn (by simp)).mdifferentiableAt
      (c.open_target.mem_nhds hy)
  have hcomp_s : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm y ∘L mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (c.symm y) =
      ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) (c.symm y)) := by
    have hev : (c.symm ∘ c) =ᶠ[𝓝 (c.symm y)] id :=
      Filter.eventually_of_mem (c.open_source.mem_nhds (c.map_target hy)) (fun x hx => c.left_inv hx)
    have h1 := mfderiv_comp (c.symm y) (by simpa [c.right_inv hy] using hcs_md) hc_md
    rw [c.right_inv hy] at h1
    rw [← h1]
    simpa [mfderiv_id] using hev.mfderiv_eq (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E))
  have hcomp_t : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (c.symm y) ∘L mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm y =
      ContinuousLinearMap.id ℝ E := by
    have hev : (c ∘ c.symm) =ᶠ[𝓝 y] id :=
      Filter.eventually_of_mem (c.open_target.mem_nhds hy) (fun z hz => c.right_inv hz)
    rw [← mfderiv_comp y hc_md hcs_md]
    simpa [mfderiv_id] using hev.mfderiv_eq (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E))
  change (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (c.symm y))
    (J.ac.endo (c.symm y)
      ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm y ∘L mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (c.symm y))
        (J.ac.endo (c.symm y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm y w)))) = -w
  rw [hcomp_s]
  change (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (c.symm y))
    (J.ac.endo (c.symm y) (J.ac.endo (c.symm y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm y w))) = -w
  rw [J.ac.sq, map_neg]
  have h1 := congrArg (fun L : E →L[ℝ] E => L w) hcomp_t
  simpa using congrArg Neg.neg h1

lemma chartJ_contDiffOn (J : TameJ M) (c : PartialHomeomorph X E)
    (hc : letI := J.ac.manifold; c ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X) :
    ContDiffOn ℝ ∞ (chartJ J c) c.target := by
  letI := J.ac.manifold
  letI : FiniteDimensional ℝ E := J.ac.finite
  have hcs_smooth : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c.symm c.target :=
    contMDiffOn_symm_of_mem_maximalAtlas hc
  have hc_smooth : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c c.source :=
    contMDiffOn_of_mem_maximalAtlas hc
  have hvec : ∀ w : E, ContDiffOn ℝ ∞ (fun y => chartJ J c y w) c.target := by
    intro w
    let F_J : TangentBundle 𝓘(ℝ, E) X → TangentBundle 𝓘(ℝ, E) X :=
      fun v => ⟨v.1, J.ac.endo v.1 v.2⟩
    have h1 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
        (fun y : E => (⟨y, w⟩ : TangentBundle 𝓘(ℝ, E) E)) c.target := by
      intro y₀ hy₀
      let v₀ : TangentBundle 𝓘(ℝ, E) E := ⟨y₀, w⟩
      have hch := contMDiffOn_chart_symm (I := 𝓘(ℝ, E).tangent) (x := v₀) (n := ∞)
      have hpair : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E × E) ∞ (fun y : E => (y, w)) c.target :=
        (contDiffOn_id.prod contDiffOn_const).contMDiffOn
      have hcomp := (hch.comp hpair (fun y _ => by
        simp [chartAt, FiberBundle.chartedSpace_chartAt, TangentBundle.trivializationAt_target])) y₀ hy₀
      have htriv_symm : ∀ y : E,
          (⟨y, w⟩ : TangentBundle 𝓘(ℝ, E) E) =
            (chartAt (ModelProd E E) v₀).symm (y, w) := fun y => by
        have h1 : (trivializationAt E (TangentSpace 𝓘(ℝ, E)) v₀.proj).toPartialHomeomorph
            (⟨y, w⟩ : TangentBundle 𝓘(ℝ, E) E) = (y, w) := by
          simp [TangentBundle.trivializationAt_apply]
        have h2 := (trivializationAt E (TangentSpace 𝓘(ℝ, E)) v₀.proj).left_inv
          (x := (⟨y, w⟩ : TangentBundle 𝓘(ℝ, E) E))
          (by simp [TangentBundle.trivializationAt_source])
        rw [h1] at h2
        simpa [chartAt, FiberBundle.chartedSpace_chartAt] using h2.symm
      refine hcomp.congr (fun y _ => htriv_symm y) (htriv_symm y₀)
    have h2 : ContMDiffOn 𝓘(ℝ, E).tangent 𝓘(ℝ, E).tangent ∞
        (tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm) (Bundle.TotalSpace.proj ⁻¹' c.target) :=
      (hcs_smooth.contMDiffOn_tangentMapWithin (by simp) c.open_target.uniqueMDiffOn).congr
        (fun v hv => by
          simp only [tangentMap, tangentMapWithin]
          congr 1
          rw [mfderivWithin_eq_mfderiv (c.open_target.uniqueMDiffWithinAt hv)
            ((hcs_smooth.mdifferentiableOn (by simp)).mdifferentiableAt (c.open_target.mem_nhds hv))])
    have h3 : ContMDiff 𝓘(ℝ, E).tangent 𝓘(ℝ, E).tangent ∞ F_J := J.smooth
    have h4 : ContMDiffOn 𝓘(ℝ, E).tangent 𝓘(ℝ, E).tangent ∞
        (tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E) c) (Bundle.TotalSpace.proj ⁻¹' c.source) :=
      (hc_smooth.contMDiffOn_tangentMapWithin (by simp) c.open_source.uniqueMDiffOn).congr
        (fun v hv => by
          simp only [tangentMap, tangentMapWithin]
          congr 1
          rw [mfderivWithin_eq_mfderiv (c.open_source.uniqueMDiffWithinAt hv)
            ((hc_smooth.mdifferentiableOn (by simp)).mdifferentiableAt (c.open_source.mem_nhds hv))])
    have h5 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
        (fun y : E => tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E) c
          (F_J (tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm ⟨y, w⟩))) c.target :=
      h4.comp (h3.comp_contMDiffOn (h2.comp h1 (fun y hy => hy)))
        (fun y hy => c.map_target hy)
    have h7 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun y : E => chartJ J c y w) c.target := by
      intro y₀ hy₀
      let g : E → TangentBundle 𝓘(ℝ, E) E := fun y =>
        tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E) c (F_J (tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm ⟨y, w⟩))
      have hch := contMDiffOn_chart (I := 𝓘(ℝ, E).tangent) (x := g y₀) (n := ∞)
      have hsnd : ContMDiffOn 𝓘(ℝ, E × E) 𝓘(ℝ, E) ∞ (Prod.snd : E × E → E) Set.univ :=
        contDiffOn_snd.contMDiffOn
      have hcomp := (hsnd.comp (hch.comp h5 (fun y _ => by
        show g y ∈ (chartAt (ModelProd E E) (g y₀)).source
        simp [chartAt, FiberBundle.chartedSpace_chartAt, TangentBundle.trivializationAt_source]))
        (fun _ _ => Set.mem_univ _)) y₀ hy₀
      have htriv_snd : ∀ v : TangentBundle 𝓘(ℝ, E) E,
          (chartAt (ModelProd E E) (g y₀) v).2 = v.2 := fun v => by
        change (trivializationAt E (TangentSpace 𝓘(ℝ, E)) (g y₀).1 v).2 = v.2
        simp [TangentBundle.trivializationAt_apply, tangentCoordChange_def,
          extChartAt, chartAt_self_eq, fderivWithin_univ, fderiv_id']
      refine hcomp.congr (fun y _ => ?_) ?_
      · change chartJ J c y w = (chartAt (ModelProd E E) (g y₀) (g y)).2
        rw [htriv_snd]
        rfl
      · change chartJ J c y₀ w = (chartAt (ModelProd E E) (g y₀) (g y₀)).2
        rw [htriv_snd]
        rfl
    exact contMDiffOn_iff_contDiffOn.mp h7
  let b := Module.finBasis ℝ E
  have hsum : ∀ y, chartJ J c y =
      ∑ i, (b.coord i).toContinuousLinearMap.smulRight (chartJ J c y (b i)) := by
    intro y
    ext v
    simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
      LinearMap.coe_toContinuousLinearMap', ← map_smul, ← map_sum]
    congr 1
    exact (b.sum_repr v).symm
  rw [show chartJ J c = fun y =>
      ∑ i, ContinuousLinearMap.smulRightL ℝ E E (b.coord i).toContinuousLinearMap
        (chartJ J c y (b i)) from funext hsum]
  exact ContDiffOn.sum fun i _ =>
    (ContinuousLinearMap.smulRightL ℝ E E (b.coord i).toContinuousLinearMap).contDiff.comp_contDiffOn
      (hvec (b i))

end ChartJ

section PullbackPDE

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : ClosedSymplectic E X}

private lemma contMDiffOn_real_of_hol {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    {f : ℂ → S} {s : Set ℂ} (hs : IsOpen s) (hf : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f s) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f s := by
  intro z₀ hz₀
  have hat : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f z₀ := hf.contMDiffAt (hs.mem_nhds hz₀)
  have hcd : ContDiffAt ℂ ω (writtenInExtChartAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) z₀ f) z₀ := by
    have h := (contMDiffAt_iff.mp hat).2
    simpa [modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ, extChartAt_model_space_eq_id]
      using h
  have hcdr : ContDiffAt ℝ ∞ (writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) z₀ f) z₀ :=
    (hcd.of_le (by simp)).restrict_scalars ℝ
  exact (contMDiffAt_iff.mpr ⟨hat.continuousAt, by
    simpa [modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ, extChartAt_model_space_eq_id]
      using hcdr.contDiffWithinAt⟩).contMDiffWithinAt

private lemma mfderiv_hol_mul_I {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    {f : ℂ → S} {z₀ : ℂ} (hf : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f z₀) (w : ℂ) :
    (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z₀ (show TangentSpace 𝓘(ℝ, ℂ) z₀ from Complex.I * w)) =
      Complex.I * (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z₀ (show TangentSpace 𝓘(ℝ, ℂ) z₀ from w)) := by
  have hcd : ContDiffAt ℂ ω (writtenInExtChartAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) z₀ f) z₀ := by
    have h := (contMDiffAt_iff.mp hf).2
    simpa [modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ, extChartAt_model_space_eq_id]
      using h
  have hdiff_c : DifferentiableAt ℂ (writtenInExtChartAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) z₀ f) z₀ :=
    hcd.differentiableAt (by simp)
  have hmd_r : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z₀ := by
    refine ⟨hf.continuousAt.continuousWithinAt, ?_⟩
    simpa [modelWithCornersSelf_coe, range_id, extChartAt_model_space_eq_id] using
      (hdiff_c.restrictScalars ℝ).differentiableWithinAt
  let L : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z₀
  have hmf : L = (fderiv ℂ (writtenInExtChartAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) z₀ f) z₀).restrictScalars ℝ := by
    change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z₀ = _
    rw [mfderiv, if_pos hmd_r]
    simpa [modelWithCornersSelf_coe, range_id, fderivWithin_univ, extChartAt_model_space_eq_id] using
      (hdiff_c.hasFDerivAt.restrictScalars ℝ).fderiv
  have h1 : L (Complex.I * w) =
      (fderiv ℂ (writtenInExtChartAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) z₀ f) z₀).restrictScalars ℝ (Complex.I * w) :=
    congrArg (fun T : ℂ →L[ℝ] ℂ => T (Complex.I * w)) hmf
  have h2 : L w =
      (fderiv ℂ (writtenInExtChartAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) z₀ f) z₀).restrictScalars ℝ w :=
    congrArg (fun T : ℂ →L[ℝ] ℂ => T w) hmf
  change L (Complex.I * w) = Complex.I * L w
  rw [h1, h2]
  change fderiv ℂ (writtenInExtChartAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) z₀ f) z₀ (Complex.I • w) =
    Complex.I • fderiv ℂ (writtenInExtChartAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) z₀ f) z₀ w
  exact map_smul _ Complex.I w

/-- Pullback of a `J`-holomorphic map `u : Q.F.fibre b → X` along `triv.Φ (b, ·)` into a smooth
chart `c` is smooth and satisfies `∂_y v - chartJ J c (v z) ∂_x v = 0` on `ball 0 R₁`. -/
lemma jhol_chart_pde {g k : ℕ} {Q : CurvePatch g k} (hQ : CurvePatchHolomorphic Q)
    (J : TameJ M) {b₀ : Q.B} {p : Q.T} (triv : LocalFibreTriv Q b₀ p)
    {b : Q.B} (hb : b ∈ triv.U_B) {R₁ : ℝ} (hR₁_le : R₁ ≤ triv.R)
    (c : PartialHomeomorph X E)
    (hc : letI := J.ac.manifold; c ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X)
    (u : Q.F.fibre b → X)
    (hu : IsHolomorphicOnNormalization J (Q.geom.norm b).surface (Q.geom.norm b).ν u)
    (hmaps : ∀ (z : ℂ) (hz : z ∈ ball (0 : ℂ) R₁),
      u ⟨triv.Φ (b, z), triv.Φ_proj b hb z (Metric.ball_subset_ball hR₁_le hz)⟩ ∈ c.source) :
    let v : ℂ → E := fun z =>
      if hz : z ∈ ball (0 : ℂ) triv.R then
        c (u ⟨triv.Φ (b, z), triv.Φ_proj b hb z hz⟩)
      else 0
    ContDiffOn ℝ ∞ v (ball 0 R₁) ∧
    (∀ z ∈ ball (0 : ℂ) R₁,
      fderiv ℝ v z Complex.I - chartJ J c (v z) (fderiv ℝ v z 1) = 0) ∧
    (∃ ψ : ℂ → (Q.geom.norm b).surface.carrier,
      (∀ z ∈ ball (0 : ℂ) triv.R, ((Q.geom.norm b).ν (ψ z)).val = triv.Φ (b, z)) ∧
      ∀ z ∈ ball (0 : ℂ) R₁,
        fderiv ℝ v z =
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (u ((Q.geom.norm b).ν (ψ z)))).comp
            ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (u ∘ (Q.geom.norm b).ν) (ψ z)).comp
              (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ z)) ∧
        Function.Surjective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ z)) := by
  letI := J.ac.manifold
  obtain ⟨ψ, hψ_val, hψ_hol, hψ_surj⟩ := triv.lift_norm_hol hQ hb
  let N := Q.geom.norm b
  let v : ℂ → E := fun z =>
    if hz : z ∈ ball (0 : ℂ) triv.R then
      c (u ⟨triv.Φ (b, z), triv.Φ_proj b hb z hz⟩)
    else 0
  let v' : ℂ → E := fun z => c (u (N.ν (ψ z)))
  have hv_eq : ∀ z ∈ ball (0 : ℂ) R₁, v z = v' z := fun z hz => by
    have hz' : z ∈ ball (0 : ℂ) triv.R := Metric.ball_subset_ball hR₁_le hz
    simp only [v, v', dif_pos hz']
    congr 2
    exact (Subtype.ext (hψ_val z hz')).symm
  have hψ_real : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ (ball 0 R₁) :=
    contMDiffOn_real_of_hol isOpen_ball (hψ_hol.mono (Metric.ball_subset_ball hR₁_le))
  have hc_smooth : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c c.source :=
    contMDiffOn_of_mem_maximalAtlas hc
  have hv'_maps : Set.MapsTo (fun z => u (N.ν (ψ z))) (ball 0 R₁) c.source := fun z hz => by
    have hz' : z ∈ ball (0 : ℂ) triv.R := Metric.ball_subset_ball hR₁_le hz
    have hsub : N.ν (ψ z) = ⟨triv.Φ (b, z), triv.Φ_proj b hb z hz'⟩ := Subtype.ext (hψ_val z hz')
    dsimp only
    rw [hsub]
    exact hmaps z hz
  have hv'_smooth : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ v' (ball 0 R₁) :=
    hc_smooth.comp (hu.1.comp_contMDiffOn hψ_real) hv'_maps
  have hv_smooth : ContDiffOn ℝ ∞ v (ball 0 R₁) :=
    (contMDiffOn_iff_contDiffOn.mp hv'_smooth).congr hv_eq
  have hfderiv_eq : ∀ z ∈ ball (0 : ℂ) R₁,
      fderiv ℝ v z =
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (u (N.ν (ψ z)))).comp
          ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (u ∘ N.ν) (ψ z)).comp
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ z)) := by
    intro z hz
    have hev : v =ᶠ[𝓝 z] v' := Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) hv_eq
    rw [hev.fderiv_eq, ← mfderiv_eq_fderiv]
    have hmd_ψ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ z :=
      (hψ_real.mdifferentiableOn (by simp)).mdifferentiableAt (isOpen_ball.mem_nhds hz)
    have hmd_u : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (u ∘ N.ν) (ψ z) :=
      hu.1.mdifferentiableAt (by simp)
    have hmd_c : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) c (u (N.ν (ψ z))) :=
      (hc_smooth.mdifferentiableOn (by simp)).mdifferentiableAt (c.open_source.mem_nhds (hv'_maps hz))
    change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (c ∘ (u ∘ N.ν) ∘ ψ) z = _
    rw [mfderiv_comp z hmd_c (hmd_u.comp z hmd_ψ), mfderiv_comp z hmd_u hmd_ψ]
    rfl
  refine ⟨hv_smooth, ?_, ⟨ψ, hψ_val, fun z hz => ⟨hfderiv_eq z hz, hψ_surj z (Metric.ball_subset_ball hR₁_le hz)⟩⟩⟩
  intro z hz
  have hz' : z ∈ ball (0 : ℂ) triv.R := Metric.ball_subset_ball hR₁_le hz
  have hmem_src : u (N.ν (ψ z)) ∈ c.source := hv'_maps hz
  have hv_val : v z = c (u (N.ν (ψ z))) := hv_eq z hz
  have hsymm_v : c.symm (v z) = u (N.ν (ψ z)) := by rw [hv_val, c.left_inv hmem_src]
  have hψ_at : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω ψ z := hψ_hol.contMDiffAt (isOpen_ball.mem_nhds hz')
  let e1 : TangentSpace 𝓘(ℝ, ℂ) z := (1 : ℂ)
  let eI : TangentSpace 𝓘(ℝ, ℂ) z := Complex.I
  have hdψ_I : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ z eI =
      N.surface.j (ψ z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ z e1) := by
    have h := mfderiv_hol_mul_I hψ_at (1 : ℂ)
    simpa [AN.NormalizingSurface.j, e1, eI] using h
  have hdbar := hu.2 (ψ z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ z e1)
  unfold normalizedDbar curveDbar AN.antilinearPart at hdbar
  let du : TangentSpace 𝓘(ℝ, ℂ) (ψ z) →L[ℝ] TangentSpace 𝓘(ℝ, E) (u ((Q.geom.norm b).ν (ψ z))) :=
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (u ∘ (Q.geom.norm b).ν) (ψ z)
  have hsum0 : du (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ z e1) +
      J.ac.endo (u ((Q.geom.norm b).ν (ψ z))) (du (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ z eI)) = 0 := by
    rw [hdψ_I]
    exact (smul_eq_zero.mp hdbar).resolve_left (by norm_num)
  have hJeq : du (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ z eI) =
      J.ac.endo (u ((Q.geom.norm b).ν (ψ z))) (du (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ z e1)) := by
    have h1 := congrArg (J.ac.endo (u ((Q.geom.norm b).ν (ψ z)))) hsum0
    rw [map_add, J.ac.sq, map_zero] at h1
    exact (sub_eq_zero.mp (by simpa [sub_eq_add_neg] using h1)).symm
  have hcomp_s : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm (v z) ∘L
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (u ((Q.geom.norm b).ν (ψ z))) =
      ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) (u ((Q.geom.norm b).ν (ψ z)))) := by
    have hmd_c : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) c (u ((Q.geom.norm b).ν (ψ z))) :=
      (hc_smooth.mdifferentiableOn (by simp)).mdifferentiableAt (c.open_source.mem_nhds hmem_src)
    have hmd_cs : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm (c (u ((Q.geom.norm b).ν (ψ z)))) :=
      ((contMDiffOn_symm_of_mem_maximalAtlas hc).mdifferentiableOn (by simp)).mdifferentiableAt
        (c.open_target.mem_nhds (c.map_source hmem_src))
    have hev : (c.symm ∘ c) =ᶠ[𝓝 (u ((Q.geom.norm b).ν (ψ z)))] id :=
      Filter.eventually_of_mem (c.open_source.mem_nhds hmem_src) (fun x hx => c.left_inv hx)
    rw [hv_val, ← mfderiv_comp (u ((Q.geom.norm b).ν (ψ z))) hmd_cs hmd_c]
    simpa [mfderiv_id] using hev.mfderiv_eq (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E))
  have hfdI : fderiv ℝ v z Complex.I =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (u ((Q.geom.norm b).ν (ψ z)))
        (du (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ z eI)) :=
    congrArg (fun L : ℂ →L[ℝ] E => L Complex.I) (hfderiv_eq z hz)
  have hfd1 : fderiv ℝ v z 1 =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (u ((Q.geom.norm b).ν (ψ z)))
        (du (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ z e1)) :=
    congrArg (fun L : ℂ →L[ℝ] E => L 1) (hfderiv_eq z hz)
  have hgoal : fderiv ℝ v z Complex.I - chartJ J c (v z) (fderiv ℝ v z 1) = 0 := by
    rw [hfdI, hfd1]
    change (show E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (u ((Q.geom.norm b).ν (ψ z)))
        (du (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ z eI))) -
      (show E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (c.symm (v z))
        (J.ac.endo (c.symm (v z))
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm (v z)
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (u ((Q.geom.norm b).ν (ψ z)))
              (du (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ z e1)))))) = 0
    have hcancel : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm (v z)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (u ((Q.geom.norm b).ν (ψ z)))
          (du (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ z e1))) =
        du (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ z e1) :=
      congrArg (fun L : TangentSpace 𝓘(ℝ, E) (u ((Q.geom.norm b).ν (ψ z))) →L[ℝ] _ =>
        L (du (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ z e1))) hcomp_s
    rw [hcancel]
    have hJstep : (show E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (c.symm (v z))
        (J.ac.endo (c.symm (v z)) (du (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ z e1)))) =
      (show E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (u ((Q.geom.norm b).ν (ψ z)))
        (J.ac.endo (u ((Q.geom.norm b).ν (ψ z))) (du (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ z e1)))) := by
      have hsymm_v' : c.symm (v z) = u ((Q.geom.norm b).ν (ψ z)) := hsymm_v
      revert hsymm_v'
      generalize c.symm (v z) = x_pt
      rintro rfl
      rfl
    rw [hJstep, ← hJeq, sub_self]
  exact hgoal

end PullbackPDE

section HausdorffToC0

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [ChartedSpace E X]

/-- Continuity of `u : Q.F.fibre b → X` from smoothness on the compact normalization. -/
lemma continuous_fibre_of_isSmooth {g k : ℕ} {Q : CurvePatch g k} {b : Q.B}
    {u : Q.F.fibre b → X} (hu : (Q.geom.norm b).IsSmooth 𝓘(ℝ, E) u) : Continuous u := by
  letI : T2Space Q.T := Q.geom.total_hausdorff
  let N := Q.geom.norm b
  rw [continuous_iff_isClosed]
  intro s hs
  have heq : u ⁻¹' s = N.ν '' ((u ∘ N.ν) ⁻¹' s) := by
    ext w
    constructor
    · intro hw; obtain ⟨z, rfl⟩ := N.onto w; exact ⟨z, hw, rfl⟩
    · rintro ⟨z, hz, rfl⟩; exact hz
  rw [heq]
  exact (((hs.preimage hu.continuous).isCompact).image N.continuous).isClosed

omit [NormedSpace ℝ E] [ChartedSpace E X] in
/-- Hausdorff-close graphs in `Q.T × X` imply uniform `C⁰`-closeness of chart representatives on
a compact subdisc `closedBall 0 r ⊆ ball 0 triv.R`. -/
lemma hausdorff_implies_c0_close {g k : ℕ} {Q : CurvePatch g k} [CompactSpace X]
    (gm : AN.GraphMetric Q.T X) {b₀ : Q.B} {p : Q.T} (triv : LocalFibreTriv Q b₀ p)
    (c : PartialHomeomorph X E)
    (u₀ : Q.F.fibre b₀ → X) (hu₀ : Continuous u₀)
    {r : ℝ} (hr_pos : 0 < r) (hr_lt : r < triv.R)
    (hmaps₀ : ∀ (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) r),
      u₀ ⟨triv.Φ (b₀, z), triv.Φ_proj b₀ triv.b₀_mem z (closedBall_subset_ball hr_lt hz)⟩ ∈ c.source)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (U_B' : Set Q.B) (hU_sub : U_B' ⊆ triv.U_B), IsOpen U_B' ∧ b₀ ∈ U_B' ∧
      ∃ δ : ℝ, 0 < δ ∧
        ∀ (b : Q.B) (hb : b ∈ U_B') (u : Q.F.fibre b → X),
          gm.hausdorffEdist (Set.range fun w : Q.F.fibre b => (w.1, u w))
            (Set.range fun w : Q.F.fibre b₀ => (w.1, u₀ w)) < ENNReal.ofReal δ →
          ∀ (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) r),
            u ⟨triv.Φ (b, z), triv.Φ_proj b (hU_sub hb) z (closedBall_subset_ball hr_lt hz)⟩ ∈ c.source ∧
            ‖c (u ⟨triv.Φ (b, z), triv.Φ_proj b (hU_sub hb) z (closedBall_subset_ball hr_lt hz)⟩) -
             c (u₀ ⟨triv.Φ (b₀, z), triv.Φ_proj b₀ triv.b₀_mem z (closedBall_subset_ball hr_lt hz)⟩)‖ < ε := by
  have htop : gm.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      @instTopologicalSpaceProd Q.T X _ _ := gm.compatible
  have hisOpen_gm : ∀ {S : Set (Q.T × X)},
      @IsOpen (Q.T × X) (@instTopologicalSpaceProd Q.T X _ _) S →
      @IsOpen (Q.T × X) gm.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace S := by
    intro S hS; rwa [htop]
  have hisOpen_prod_of_gm : ∀ {S : Set (Q.T × X)},
      @IsOpen (Q.T × X) gm.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace S →
      @IsOpen (Q.T × X) (@instTopologicalSpaceProd Q.T X _ _) S := by
    intro S hS; rwa [← htop]
  let K : Set ℂ := closedBall (0 : ℂ) r
  have hK_sub : K ⊆ ball (0 : ℂ) triv.R := closedBall_subset_ball hr_lt
  let f₀ : ℂ → X := fun z =>
    if hz : z ∈ ball (0 : ℂ) triv.R then
      u₀ ⟨triv.Φ (b₀, z), triv.Φ_proj b₀ triv.b₀_mem z hz⟩
    else u₀ ⟨p, triv.Φ_center ▸ triv.Φ_proj b₀ triv.b₀_mem 0 (mem_ball_self triv.R_pos)⟩
  have hf₀_cont : ContinuousOn f₀ K := by
    have h1 : ContinuousOn (fun z : ℂ => triv.Φ (b₀, z)) K :=
      triv.Φ_cont.comp (continuousOn_const.prod continuousOn_id) (fun z hz => ⟨triv.b₀_mem, hK_sub hz⟩)
    have h2 : Continuous (fun z : K =>
        (⟨triv.Φ (b₀, z.1), triv.Φ_proj b₀ triv.b₀_mem z.1 (hK_sub z.2)⟩ : Q.F.fibre b₀)) :=
      Continuous.subtype_mk (continuousOn_iff_continuous_restrict.mp h1) _
    have h3 : Continuous (fun z : K => u₀ ⟨triv.Φ (b₀, z.1), triv.Φ_proj b₀ triv.b₀_mem z.1 (hK_sub z.2)⟩) :=
      hu₀.comp h2
    rw [continuousOn_iff_continuous_restrict]
    have hf₀_res : K.restrict f₀ =
        fun z : K => u₀ ⟨triv.Φ (b₀, z.1), triv.Φ_proj b₀ triv.b₀_mem z.1 (hK_sub z.2)⟩ :=
      funext fun z => by dsimp only [Set.restrict, f₀]; exact dif_pos (hK_sub z.2)
    rw [hf₀_res]
    exact h3
  have hloc : ∀ z ∈ K,
      ∃ (U_z : Set Q.B) (B_z : Set ℂ) (δ_z : ℝ),
        IsOpen U_z ∧ b₀ ∈ U_z ∧ U_z ⊆ triv.U_B ∧ IsOpen B_z ∧ z ∈ B_z ∧ 0 < δ_z ∧
        ∀ (b : Q.B) (hb : b ∈ U_z) (u : Q.F.fibre b → X),
          gm.hausdorffEdist (Set.range fun w : Q.F.fibre b => (w.1, u w))
            (Set.range fun w : Q.F.fibre b₀ => (w.1, u₀ w)) < ENNReal.ofReal δ_z →
          ∀ (z' : ℂ) (hz' : z' ∈ B_z ∩ K),
            ∃ (hb' : b ∈ triv.U_B),
              u ⟨triv.Φ (b, z'), triv.Φ_proj b hb' z' (hK_sub hz'.2)⟩ ∈ c.source ∧
              ‖c (u ⟨triv.Φ (b, z'), triv.Φ_proj b hb' z' (hK_sub hz'.2)⟩) - c (f₀ z')‖ < ε := by
    intro z hz
    let p_z : Q.T := triv.Φ (b₀, z)
    let x_z : X := f₀ z
    have hx_z_src : x_z ∈ c.source := by simpa [x_z, f₀, dif_pos (hK_sub hz)] using hmaps₀ z hz
    let W_X : Set X := c.source ∩ c ⁻¹' ball (c x_z) (ε / 2)
    have hWX_open : IsOpen W_X := c.continuousOn.isOpen_inter_preimage c.open_source isOpen_ball
    letI : MetricSpace (Q.T × X) := gm.metric
    obtain ⟨δ₁, hδ₁_pos, hball₁⟩ :=
      Metric.isOpen_iff.mp (hisOpen_gm (triv.W_T_open.prod hWX_open)) (p_z, x_z)
        ⟨triv.Φ_mem b₀ triv.b₀_mem z (hK_sub hz), hx_z_src, mem_ball_self (half_pos hε)⟩
    have hpre_open : IsOpen ((fun w : Q.F.fibre b₀ => (w.1, u₀ w)) ⁻¹'
        Metric.ball (p_z, x_z) (δ₁ / 2)) :=
      (continuous_subtype_val.prod_mk hu₀).isOpen_preimage _ (hisOpen_prod_of_gm isOpen_ball)
    obtain ⟨N_z, hNz_open, hNz_eq⟩ := isOpen_induced_iff.mp hpre_open
    have hpz_Nz : p_z ∈ N_z := by
      have hmem : (⟨p_z, triv.Φ_proj b₀ triv.b₀_mem z (hK_sub hz)⟩ : Q.F.fibre b₀) ∈
          (Subtype.val : Q.F.fibre b₀ → Q.T) ⁻¹' N_z := by
        rw [hNz_eq, mem_preimage, mem_ball]
        have hfx : u₀ ⟨p_z, triv.Φ_proj b₀ triv.b₀_mem z (hK_sub hz)⟩ = x_z := by
          change u₀ ⟨triv.Φ (b₀, z), triv.Φ_proj b₀ triv.b₀_mem z (hK_sub hz)⟩ = f₀ z
          dsimp only [f₀]; rw [dif_pos (hK_sub hz)]
        rw [hfx, dist_self]; exact half_pos hδ₁_pos
      exact hmem
    have hcover : ∀ x : X, ∃ r_x > 0, Metric.ball (p_z, x) (2 * r_x) ⊆ N_z ×ˢ Set.univ := fun x => by
      obtain ⟨r_x, hr_x, hsub⟩ :=
        Metric.isOpen_iff.mp (hisOpen_gm (hNz_open.prod isOpen_univ)) (p_z, x) ⟨hpz_Nz, trivial⟩
      exact ⟨r_x / 2, half_pos hr_x, by simpa [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using hsub⟩
    choose r_x hr_x_pos hr_x_sub using hcover
    have hX_open : ∀ x : X, IsOpen ((fun y : X => (p_z, y)) ⁻¹' Metric.ball (p_z, x) (r_x x)) := fun x => by
      letI : TopologicalSpace (Q.T × X) := @instTopologicalSpaceProd Q.T X _ _
      exact (continuous_const.prod_mk continuous_id).isOpen_preimage _ (hisOpen_prod_of_gm isOpen_ball)
    obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover
      (fun x : X => (fun y : X => (p_z, y)) ⁻¹' Metric.ball (p_z, x) (r_x x)) hX_open
      (fun x _ => Set.mem_iUnion.mpr ⟨x, mem_ball_self (hr_x_pos x)⟩)
    let O_tube : Set (Q.T × X) := ⋃ x ∈ F, Metric.ball (p_z, x) (r_x x)
    have hO_open : @IsOpen (Q.T × X) (@instTopologicalSpaceProd Q.T X _ _) O_tube :=
      hisOpen_prod_of_gm (@isOpen_biUnion _ _ gm.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
        _ _ fun x _ => isOpen_ball)
    have hO_sub : ({p_z} : Set Q.T) ×ˢ (Set.univ : Set X) ⊆ O_tube := by
      rintro ⟨q, y⟩ ⟨hq, _⟩
      rw [Set.mem_singleton_iff] at hq; subst hq
      obtain ⟨x, hxF, hxy⟩ := Set.mem_iUnion₂.mp (hF (Set.mem_univ y))
      exact Set.mem_iUnion₂.mpr ⟨x, hxF, hxy⟩
    obtain ⟨N'_z, V_X, hN'z_open, _, hpz_N'z, hVX_univ, hN'z_tube⟩ :=
      @generalized_tube_lemma Q.T X _ _ {p_z} isCompact_singleton Set.univ isCompact_univ
        O_tube hO_open hO_sub
    have hF_ne : F.Nonempty := by
      by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
      have := hF (Set.mem_univ x_z); simp [h] at this
    let η_z : ℝ := F.inf' hF_ne r_x
    have hη_pos : 0 < η_z := (Finset.lt_inf'_iff hF_ne).mpr fun x _ => hr_x_pos x
    have hΦ_open : IsOpen ((triv.U_B ×ˢ ball (0 : ℂ) triv.R) ∩ triv.Φ ⁻¹' N'_z) :=
      triv.Φ_cont.isOpen_inter_preimage (triv.U_B_open.prod isOpen_ball) hN'z_open
    obtain ⟨U_z, B₁, hUz_open, hB₁_open, hb₀_Uz, hz_B₁, hUB_sub⟩ :=
      isOpen_prod_iff.mp hΦ_open b₀ z ⟨⟨triv.b₀_mem, hK_sub hz⟩, hpz_N'z rfl⟩
    have hcf₀_cont : ContinuousOn (fun z' => c (f₀ z')) K :=
      c.continuousOn.comp hf₀_cont (fun z' hz' => by
        dsimp only [f₀]; rw [dif_pos (hK_sub hz')]; exact hmaps₀ z' hz')
    obtain ⟨B₂, hB₂_open, hB₂_eq⟩ := isOpen_induced_iff.mp
      ((continuousOn_iff_continuous_restrict.mp hcf₀_cont).isOpen_preimage
        (ball (c x_z) (ε / 2)) isOpen_ball)
    have hz_B₂ : z ∈ B₂ := by
      have : (⟨z, hz⟩ : K) ∈ (Subtype.val : K → ℂ) ⁻¹' B₂ := by
        rw [hB₂_eq, mem_preimage, mem_ball]
        change dist (c (f₀ z)) (c x_z) < ε / 2
        rw [dist_self]; exact half_pos hε
      exact this
    let δ_z : ℝ := min η_z (δ₁ / 2)
    refine ⟨U_z, B₁ ∩ B₂, δ_z, hUz_open, hb₀_Uz,
      fun b hb => (hUB_sub (show (b, z) ∈ U_z ×ˢ B₁ from ⟨hb, hz_B₁⟩)).1.1,
      hB₁_open.inter hB₂_open, ⟨hz_B₁, hz_B₂⟩, lt_min hη_pos (half_pos hδ₁_pos), ?_⟩
    intro b hb u hhd z' ⟨hz'B, hz'K⟩
    have hbU : b ∈ triv.U_B := (hUB_sub (show (b, z') ∈ U_z ×ˢ B₁ from ⟨hb, hz'B.1⟩)).1.1
    refine ⟨hbU, ?_⟩
    let q₁ : Q.T := triv.Φ (b, z')
    let x₁ : X := u ⟨q₁, triv.Φ_proj b hbU z' (hK_sub hz'K)⟩
    have hmem_graph : (q₁, x₁) ∈ Set.range fun w : Q.F.fibre b => (w.1, u w) :=
      ⟨⟨q₁, triv.Φ_proj b hbU z' (hK_sub hz'K)⟩, rfl⟩
    have hinf_lt : EMetric.infEdist (q₁, x₁) (Set.range fun w : Q.F.fibre b₀ => (w.1, u₀ w)) <
        ENNReal.ofReal δ_z :=
      lt_of_le_of_lt (EMetric.infEdist_le_hausdorffEdist_of_mem hmem_graph) hhd
    obtain ⟨q₂, ⟨w, rfl⟩, hdist_lt⟩ := EMetric.infEdist_lt_iff.mp hinf_lt
    have hdist_r : dist (q₁, x₁) (w.1, u₀ w) < δ_z := by
      rwa [edist_dist, ENNReal.ofReal_lt_ofReal_iff (lt_min hη_pos (half_pos hδ₁_pos))] at hdist_lt
    obtain ⟨x_c, hxc_F, hxc_ball⟩ :=
      Set.mem_iUnion₂.mp (hN'z_tube (show (q₁, x₁) ∈ N'_z ×ˢ V_X from
        ⟨(hUB_sub (show (b, z') ∈ U_z ×ˢ B₁ from ⟨hb, hz'B.1⟩)).2,
         hVX_univ (Set.mem_univ x₁)⟩))
    have hw_Nz : w.1 ∈ N_z := by
      have hdist_c : dist (w.1, u₀ w) (p_z, x_c) < 2 * r_x x_c := by
        have h2 : dist (w.1, u₀ w) (q₁, x₁) < r_x x_c := by
          rw [dist_comm]
          exact lt_of_lt_of_le hdist_r (le_trans (min_le_left _ _) (Finset.inf'_le _ hxc_F))
        calc dist (w.1, u₀ w) (p_z, x_c)
            ≤ dist (w.1, u₀ w) (q₁, x₁) + dist (q₁, x₁) (p_z, x_c) := dist_triangle _ _ _
          _ < r_x x_c + r_x x_c := add_lt_add h2 hxc_ball
          _ = 2 * r_x x_c := by ring
      exact (hr_x_sub x_c hdist_c).1
    have hw_ball : dist (w.1, u₀ w) (p_z, x_z) < δ₁ / 2 := by
      have : w ∈ (Subtype.val : Q.F.fibre b₀ → Q.T) ⁻¹' N_z := hw_Nz
      rwa [hNz_eq, mem_preimage, mem_ball] at this
    have hq₁_ball : dist (q₁, x₁) (p_z, x_z) < δ₁ := by
      calc dist (q₁, x₁) (p_z, x_z)
          ≤ dist (q₁, x₁) (w.1, u₀ w) + dist (w.1, u₀ w) (p_z, x_z) := dist_triangle _ _ _
        _ < δ₁ / 2 + δ₁ / 2 := add_lt_add (lt_of_lt_of_le hdist_r (min_le_right _ _)) hw_ball
        _ = δ₁ := add_halves δ₁
    have hx₁_WX : x₁ ∈ W_X := (hball₁ hq₁_ball).2
    have hfz'_ball : dist (c (f₀ z')) (c x_z) < ε / 2 := by
      have : (⟨z', hz'K⟩ : K) ∈ (Subtype.val : K → ℂ) ⁻¹' B₂ := hz'B.2
      rwa [hB₂_eq, mem_preimage, mem_ball] at this
    refine ⟨hx₁_WX.1, ?_⟩
    rw [← dist_eq_norm]
    calc dist (c x₁) (c (f₀ z'))
        ≤ dist (c x₁) (c x_z) + dist (c x_z) (c (f₀ z')) := dist_triangle _ _ _
      _ = dist (c x₁) (c x_z) + dist (c (f₀ z')) (c x_z) := by rw [dist_comm (c x_z)]
      _ < ε / 2 + ε / 2 := add_lt_add hx₁_WX.2 hfz'_ball
      _ = ε := add_halves ε
  choose U_z B_z δ_z hUz_open hb₀_Uz hUz_sub hBz_open hz_Bz hδz_pos hstep using
    fun z : K => hloc z.1 z.2
  obtain ⟨S_fin, hS_cov⟩ := (isCompact_closedBall (0 : ℂ) r).elim_finite_subcover
    (fun z : K => B_z z) (fun z => hBz_open z)
    (fun z hz => Set.mem_iUnion.mpr ⟨⟨z, hz⟩, hz_Bz ⟨z, hz⟩⟩)
  have hS_ne : S_fin.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
    have := hS_cov (mem_closedBall_self (le_of_lt hr_pos)); simp [h] at this
  let U_B' : Set Q.B := triv.U_B ∩ ⋂ z ∈ S_fin, U_z z
  let δ : ℝ := S_fin.inf' hS_ne δ_z
  refine ⟨U_B', inter_subset_left, triv.U_B_open.inter (isOpen_biInter_finset fun z _ => hUz_open z),
    ⟨triv.b₀_mem, Set.mem_iInter₂.mpr fun z _ => hb₀_Uz z⟩,
    δ, (Finset.lt_inf'_iff hS_ne).mpr fun z _ => hδz_pos z, ?_⟩
  intro b hb u hhd z' hz'K
  obtain ⟨z, hzS, hz'Bz⟩ := Set.mem_iUnion₂.mp (hS_cov hz'K)
  have hhd_z : gm.hausdorffEdist (Set.range fun w : Q.F.fibre b => (w.1, u w))
      (Set.range fun w : Q.F.fibre b₀ => (w.1, u₀ w)) < ENNReal.ofReal (δ_z z) :=
    lt_of_lt_of_le hhd (ENNReal.ofReal_le_ofReal (Finset.inf'_le _ hzS))
  obtain ⟨hb', hsrc, hnorm⟩ := hstep z b (Set.mem_iInter₂.mp hb.2 z hzS) u hhd_z z' ⟨hz'Bz, hz'K⟩
  dsimp only [f₀] at hnorm
  rw [dif_pos (hK_sub hz'K)] at hnorm
  exact ⟨hsrc, hnorm⟩

end HausdorffToC0

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.ChartPDE
end
